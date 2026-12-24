import Nunatak.Engine.Proof.Wire.Runs
/-! # One step of the engine keeps the runs in order -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
variable {F : Field₂} {M : EtaMac} {L : ℕ} {C : Code F M L} {c : Corruption} {Fpr : PairKey → Sid → Seed F M}
  {keys : Party → PairKey}

theorem leaves_ite {Q α : Type} {R : Q → Type} {P : α → Prop} {b : Prop} [Decidable b] {p p' : Prog Q R α}
    (h : b → Leaves P p) (h' : ¬ b → Leaves P p') : Leaves P (if b then p else p') := by
  split
  · exact h ‹_›
  · exact h' ‹_›
/-- The answer holds a body. -/
def Sends {β : Type} (y : Option (Option β × Bool)) : Prop := ∃ b d, y = some (some b, d)
/-- What a step keeps and how it moves the views. -/
structure Stepped (C : Code F M L) (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
    (z : RState F M) (st : RandState F M) (z' : RState F M) (st' : RandState F M) (i : ℕ) (out : Prop) : Prop where
  good : Good C c Fpr keys z' st'
  live : z'.slips = [] → z.slips = []
  forger : z.forgerKeys ⊆ z'.forgerKeys
  grows : Grows st st'
  moved : Moved z z' i out
theorem Stepped.of_ext {z z' : RState F M} {st st' : RandState F M} (g : Good C c Fpr keys z st) (e : Ext z st z' st') (i : ℕ) :
    Stepped C c Fpr keys z st z' st' i False := ⟨g.ext e, e.live, e.forger, e.grows, .of_eq (vw_runs e.runs) i⟩
theorem Stepped.around {z₀ z z' z₁ : RState F M} {s₀ st st' s₁ : RandState F M} {i out} (a : Ext z₀ s₀ z st)
    (m : Stepped C c Fpr keys z st z' st' i out) (b : Ext z' st' z₁ s₁) : Stepped C c Fpr keys z₀ s₀ z₁ s₁ i out :=
  ⟨m.good.ext b, fun l => a.live (m.live (b.live l)), fun _ h => b.forger (m.forger (a.forger h)),
    (a.grows.trans m.grows).trans b.grows, m.moved.runs a.runs b.runs⟩
theorem Stepped.iff {z z' : RState F M} {st st' : RandState F M} {i out out'} (m : Stepped C c Fpr keys z st z' st' i out)
    (e : out ↔ out') : Stepped C c Fpr keys z st z' st' i out' := propext e ▸ m
theorem not_sends_none {β : Type} : False ↔ Sends (none : Option (Option β × Bool)) := by simp [Sends]
theorem not_sends_empty {β : Type} (d : Bool) : False ↔ Sends (some ((none : Option β), d)) := by simp [Sends]
theorem ext_drop (z : RState F M) (st : RandState F M) (p : Party) (plan : Plan) (b : Prop) [Decidable b] :
    Ext z st (if b then z else z.drop p plan) st := by
  split
  · exact .refl ..
  · exact .of_eq rfl rfl rfl rfl rfl rfl rfl

/-! ## A signer's exchange -/
theorem send_spec (C : Code F M L) (I : Inputs F M) (P : Part F M) (st : RunState F M) (ok : I.rq.plan.Ok) :
    Leaves (fun r => r.2 = { st with mine := st.mine ++ [r.1] } ∧ Lawful C I.rq.plan I.me st.mine r.1) (I.send P st) :=
  leaves_seq (C.sends I P st ok) fun _ h => ⟨rfl, h⟩
/-- What taking a body does to the exchange. -/
def Took (C : Code F M L) (p : Plan) (i : Signer) (st : RunState F M) (b : Body F)
    (r : Option (Option (Body F) × Bool) × RunState F M) : Prop :=
  r.2.part = st.part ∧ (r.2.theirs = st.theirs ∨ r.2.theirs = st.theirs ++ [b]) ∧
  ((¬ Sends r.1 ∧ r.2.mine = st.mine ∧ (r.2.failed = true ∨ st.mine.filterMap (·.fin) ≠ [])) ∨
   (Sends r.1 ∧ st.mine.filterMap (·.fin) = [] ∧ r.2.theirs = st.theirs ++ [b] ∧
     ∃ out, r.2.mine = st.mine ++ [out] ∧ Lawful C p i st.mine out))
theorem take_spec (C : Code F M L) (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) (ok : I.rq.plan.Ok) :
    Leaves (Took C I.rq.plan I.me st b) (I.take P st b) := by
  unfold Inputs.take
  refine leaves_any _ fun acc => ?_
  split
  · dsimp only
    split
    · rename_i h; exact ⟨rfl, .inr rfl, .inl ⟨by simp [Sends], rfl, .inr h⟩⟩
    · rename_i h
      refine leaves_seq (send_spec C I P _ ok) fun ⟨out, st'⟩ ⟨e, law⟩ => ?_
      dsimp only at e law ⊢
      split
      · exact ⟨rfl, .inr rfl, .inl ⟨by simp [Sends], rfl, .inl rfl⟩⟩
      · subst e; exact ⟨rfl, .inr rfl, .inr ⟨⟨_, _, rfl⟩, not_not.1 h, rfl, out, rfl, law⟩⟩
  · exact ⟨rfl, .inl rfl, .inl ⟨by simp [Sends], rfl, .inl rfl⟩⟩
theorem law_append {p : Plan} {i : Signer} {bs : List (Body F)} {b : Body F}
    (h : ∀ j (hj : j < bs.length), Lawful C p i (bs.take j) bs[j]) (hb : Lawful C p i bs b) :
    ∀ j (hj : j < (bs ++ [b]).length), Lawful C p i ((bs ++ [b]).take j) (bs ++ [b])[j] := fun j hj => by
  by_cases e : j < bs.length
  · rw [List.getElem_append_left e, List.take_append_of_le_length e.le]; exact h j e
  · have : j = bs.length := by simp at hj; omega
    subst this; simpa using hb
/-- A run that fails. -/
theorem Good.failed {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) : Stepped C c Fpr keys z st (z.setRun i { r with st := { r.st with failed := true } }) st i False := by
  have hr := List.mem_of_getElem? hi
  have o := g.run r hr
  refine ⟨g.setRun hi rfl rfl (fun _ => rfl) List.prefix_rfl
    ⟨o.ok, o.honest, o.named, o.gs, o.part, o.empty, o.le, fun _ h => by simp at h, o.law⟩
    fun l => ⟨((g.live l).2.2 r hr).names, ((g.live l).2.2 r hr).bodies⟩, id, fun _ h => h, .refl _, ?_⟩
  exact Moved.state hi { r.st with failed := true } r.done List.prefix_rfl (by simp) (by simp) (.inl ⟨id, rfl⟩)
theorem Good.failRun {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) : Stepped C c Fpr keys z st (z.failRun i r) st i False :=
  (g.failed hi).around (.refl ..) (ext_drop ..)

section Engine
variable [EarlyRule] {W : World} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair} {A : Mat} {piece' : Party → ModPair}
/-- A run takes a body: from a corrupt signer, or the next body of the other signer's run. -/
theorem takeBody_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) (b : Body F) (src : z.slips = [] → ¬ c.At r.plan.roles (roleOf (1 - r.me)) →
      ∃ r' ∈ z.runs, r'.sid = r.sid ∧ r'.me = 1 - r.me ∧ r.st.theirs ++ [b] <+: r'.st.mine) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i (Sends y.1))
      (z.takeBody (Hook.random W c a s piece Fpr keys) A c piece' i r b st) := by
  have hr := List.mem_of_getElem? hi
  have o := g.run r hr
  have still := (Stepped.of_ext g (.refl ..) i).iff (not_sends_none (β := Body F))
  unfold RState.takeBody
  split
  swap; · exact still
  rename_i rq sd P e1 e2 e3
  split
  swap; · exact still
  rename_i lv
  refine leaves_seq (seedsZ_ext st (g.names hr e1 e2)) fun ⟨seed, z1, st1⟩ ⟨x1, _⟩ => ?_
  dsimp only at x1 ⊢
  refine leaves_seq (run_still (take_spec C _ P r.st b (by show rq.plan.Ok; rw [request_plan e1]; exact o.ok)) st1)
    fun ⟨⟨out, st'⟩, st2⟩ ⟨tk, e⟩ => ?_
  dsimp only at e ⊢; subst e
  obtain ⟨tp, tt, tm⟩ := tk
  dsimp only [Run.inputs] at tp tt tm
  rw [request_plan e1] at tm
  generalize hz : ((z1.slip .coin _).slip .dealerRel _).slip .signerRel _ = z2
  have x2 : Ext z st z2 st2 := hz ▸ x1.trans (((ext_slip ..).trans (ext_slip ..)).trans (ext_slip ..))
  generalize (decide (st'.delivered ∧ ¬ st'.failed = true)) = d
  have g2 := g.ext x2
  have hi2 : z2.runs[i]? = some r := x2.runs ▸ hi
  have pt : r.st.part.isSome := by simp [e3]
  have pre : r.st.theirs <+: st'.theirs := by rcases tt with e | e <;> rw [e]; exact List.prefix_append _ _
  have cap : st'.theirs.length ≤ r.st.theirs.length + 1 := by rcases tt with e | e <;> simp [e]
  have main : Stepped C c Fpr keys z2 st2 (z2.setRun i { r with st := st', done := d }) st2 i (Sends out) := by
    have nf : r.st.failed = false := by simpa using lv.1
    refine ⟨g2.setRun hi2 rfl rfl (fun _ => rfl) ?_ ⟨o.ok, o.honest, o.named, o.gs.trans (by rw [tp]), fun _ => o.part pt,
      fun h => by simp [tp, e3] at h, ?_, ?_, ?_⟩ fun l => ⟨((g2.live l).2.2 r (x2.runs ▸ hr)).names, fun h => ?_⟩,
      id, fun _ h => h, .refl _, Moved.state hi2 st' d pre cap (fun _ => by simp [lv.1, lv.2]) ?_⟩
    · rcases tm with ⟨-, e, -⟩ | ⟨-, -, -, x, e, -⟩ <;> simp [e]
    · have := o.le; have := pre.length_le
      rcases tm with ⟨-, e, -⟩ | ⟨-, f, t, x, e, -⟩
      · simp only [e]; omega
      · have := o.sync pt nf f; simp [e, t]; omega
    · rcases tm with ⟨-, e, h | h⟩ | ⟨-, f, t, x, e, -⟩
      · intro _ h'; simp [h] at h'
      · intro _ _ h'; exact absurd (e ▸ h') h
      · have := o.sync pt nf f; intro _ _ _; simp [e, t]; omega
    · rcases tm with ⟨-, e, -⟩ | ⟨-, -, -, x, e, law⟩
      · simpa only [e] using o.law
      · simpa only [e] using law_append o.law law
    · rcases tt with e | e
      · simpa only [e] using ((g2.live l).2.2 r (x2.runs ▸ hr)).bodies h
      · rw [x2.runs]; exact .inr (by simpa only [e] using src (x2.live l) h)
    · rcases tm with ⟨n, e, -⟩ | ⟨n, f, t, x, e, -⟩
      · exact .inl ⟨n, e⟩
      · obtain ⟨gs, hg⟩ := Option.isSome_iff_exists.1 (o.gs.trans pt)
        exact .inr ⟨n, by simp [view_of e2 hg], ⟨x, e⟩, by have := o.sync pt nf f; simp [t]; omega⟩
  rcases out with _ | o'
  · exact main.around x2 (ext_drop ..)
  have sn : Sends (some o') ↔ Sends (some (o'.1.map (z2.seen c rq (Run.inputs F M A r rq sd seed)), o'.2)) := by
    obtain ⟨_ | x, d⟩ := o' <;> simp [Sends]
  dsimp only
  split
  · split
    · refine Stepped.iff (Stepped.around x2 main ?_) sn; exact .of_eq rfl rfl rfl rfl rfl rfl rfl
    · refine Stepped.iff (Stepped.around x2 main ?_) sn; exact .of_eq rfl rfl rfl rfl rfl rfl rfl
  · exact (main.around x2 (.refl ..)).iff sn
theorem ora_still (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun r => st = r.2) ((Hook.random W c a s piece Fpr keys).ora y st) :=
  leaves_map (leaves_mono (leaves_true _) fun _ _ => rfl)
theorem oracle_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (y : W.Q ⊕ Call F M) (i : ℕ) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i False)
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inl y) (z, st)) := by
  have chk : ∀ z' : RState F M, Ext z' st (z'.keyCheck st.hiddenKeys) st := fun z' => ext_slip ..
  have add : ∀ k, Ext z st (({ z with forgerKeys := z.forgerKeys ++ [k] } : RState F M).keyCheck st.hiddenKeys) st := fun k =>
    ext_check rfl rfl rfl (fun _ h => List.mem_append_left _ h) (.refl _) fun _ _ n => n
  rcases y with y | y
  · exact fun _ => .of_ext g (chk z) i
  cases y with
  | sid rq => exact fun sd => .of_ext g ((ext_named z st rq sd).1.trans (chk _)) i
  | digest k _ _ => exact fun _ => .of_ext g (add k) i
  | mac k _ => exact fun _ => .of_ext g (add k) i
  | coin => exact fun _ => .of_ext g (chk z) i
  | weights => exact fun _ => .of_ext g (chk z) i
theorem Good.appended {z z' : RState F M} {st st' : RandState F M} (g : Good C c Fpr keys z st) (e : Ext z st z' st') {r : Run F M}
    (ok : RunOk C c r) (nv : r.gs = none)
    (lv : z'.slips = [] → RunLive c Fpr keys z' st' r ∧ ∀ x ∈ z'.runs, x.own ≠ r.own) (i : ℕ) :
    Stepped C c Fpr keys z st { z' with runs := z'.runs ++ [r] } st' i False :=
  ⟨(g.ext e).append ok lv, e.live, e.forger, e.grows,
    .of_eq (fun j => (vw_append z' (view_none nv) j).trans (vw_runs e.runs j)) i⟩
theorem sign_ext (x : Protocol.Ask M) (z : RState F M) (st : RandState F M) :
    Leaves (fun r => Ext z st z r.2) ((Hook.random W c a s piece Fpr keys).sign x st) :=
  leaves_map (leaves_mono (leaves_true _) fun _ _ => .of_eq rfl rfl rfl rfl rfl rfl rfl)
theorem apart_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (x : RAsk F M) (hx : apart x) (i : ℕ) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i False)
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr x) (z, st)) := by
  have still := Stepped.of_ext g (.refl ..) i
  cases x with
  | part | body | relay | spoil | view => cases hx
  | start plan =>
    simp only [engine]
    split
    swap; · exact still
    rename_i h
    intro n
    have e : Ext z st ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan) st :=
      (ext_slip ..).trans (.of_eq rfl rfl rfl rfl rfl rfl rfl)
    refine g.appended e ⟨h.2.1, h.1, by simp, rfl, by simp, by simp, by simp, by simp, by simp⟩ rfl (fun l => ?_) i
    refine ⟨⟨by simp, fun _ => .inl rfl⟩, fun x hx e' => (slip_live l).1 ⟨x, e.runs ▸ hx, e'⟩⟩
  | join plan n₁ =>
    simp only [engine]
    split
    swap; · exact still
    rename_i h
    refine leaves_any _ fun n => leaves_seq (ora_still _ st) fun ⟨sd, st0⟩ e0 => ?_
    dsimp only at e0 ⊢; subst e0
    have nm := ext_named (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) st ⟨plan, n₁, n⟩ sd
    refine leaves_seq (seedsZ_ext st fun _ => nm.2) fun ⟨seed, z1, st1⟩ ⟨x1, kr⟩ => ?_
    have e := ((ext_slip ..).trans nm.1).trans x1
    refine g.appended e ⟨h.2.1, h.1, by simp, rfl, by simp, by simp, by simp, by simp, by simp⟩ rfl (fun l => ?_) i
    refine ⟨⟨fun sd' e' => ?_, fun _ => .inl rfl⟩, fun x hx e' => (slip_live (nm.1.live (x1.live l))).1 ⟨x, e.runs ▸ hx, e'⟩⟩
    cases e'; exact ⟨⟨_, rfl, x1.names nm.2⟩, kr⟩
  | adopt j n₂ =>
    simp only [engine]
    split
    swap; · exact still
    rename_i r hj
    split
    swap; · exact still
    rename_i h
    refine leaves_seq (ora_still _ st) fun ⟨sd, st0⟩ e0 => ?_
    dsimp only at e0 ⊢; subst e0
    have nm := ext_named z st ⟨r.plan, r.own, n₂⟩ sd
    refine leaves_seq (seedsZ_ext st fun _ => nm.2) fun ⟨seed, z1, st1⟩ ⟨x1, kr⟩ => ?_
    have e := nm.1.trans x1
    have o := g.run r (List.mem_of_getElem? hj)
    have ns : r.sid = none := by have := o.named; rw [h.2] at this; simpa using this
    have np : r.st.part = none := by have := o.part; rw [ns] at this; simpa using this
    have ng : r.gs = none := by have := o.gs; rw [np] at this; simpa using this
    have hj1 : z1.runs[j]? = some r := e.runs ▸ hj
    refine ⟨(g.ext e).setRun hj1 rfl rfl (fun n => absurd (o.empty np).1 n) List.prefix_rfl
      ⟨o.ok, o.honest, by simp, o.gs, by simp, o.empty, o.le, o.sync, o.law⟩ fun l => ⟨fun sd' e' => ?_, fun _ => .inl (o.empty np).2⟩,
      e.live, e.forger, e.grows, .of_eq (fun j' => ?_) i⟩
    · cases e'; exact ⟨⟨_, by simp [Run.request, h.1], x1.names nm.2⟩, kr⟩
    · rw [vw_set hj1, ← vw_runs e.runs]
      split
      · subst j'; simp only [vw, hj1, Option.bind_some, view_none ng]; exact view_none ng
      · rfl
  | deal rq t₁ t₂ =>
    simp only [engine]
    split
    swap; · exact still
    refine leaves_seq (ora_still _ st) fun ⟨sd, st0⟩ e0 => ?_
    dsimp only at e0 ⊢; subst e0
    have nm := ext_named z st rq sd
    refine leaves_seq (seedsZ_ext st fun _ => nm.2) fun ⟨seed, z1, st1⟩ ⟨x1, _⟩ => ?_
    have e := nm.1.trans x1
    dsimp only; split
    · refine leaves_seq (run_still (leaves_true _) st1) fun ⟨out, st2⟩ ⟨_, e'⟩ => ?_
      dsimp only at e'; subst e'
      refine Stepped.of_ext g (e.trans ?_) i; exact .of_eq rfl rfl rfl rfl rfl rfl rfl
    · exact .of_ext g e i
  | sign x =>
    cases x <;> first | exact still | exact leaves_map (leaves_mono (sign_ext _ z st) fun _ e => .of_ext g e i)
  | onlineKey j =>
    simp only [engine]
    split
    swap; · exact still
    rename_i r hj
    split
    swap; · exact still
    rename_i rq sd e1 e2
    exact leaves_seq (seedsZ_ext st (g.names (List.mem_of_getElem? hj) e1 e2)) fun _ h => .of_ext g h.1 i
theorem spoil_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (i : ℕ) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i False)
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr (.spoil i)) (z, st)) := by
  have still := Stepped.of_ext g (.refl ..) i
  simp only [engine]
  split
  swap; · exact still
  split
  · exact g.failRun ‹_›
  · exact still
theorem body_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (i : ℕ) (b : Body F) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i (Sends y.1))
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr (.body i b)) (z, st)) := by
  have still := (Stepped.of_ext g (.refl ..) i).iff (not_sends_none (β := Body F))
  simp only [engine]
  split
  swap; · exact still
  rename_i r hi
  split
  swap; · exact still
  rename_i rq e1
  split
  swap; · exact still
  rename_i h
  exact takeBody_step g hi b fun _ h' => absurd (request_plan e1 ▸ h) h'
theorem relay_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (i : ℕ) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i (Sends y.1))
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr (.relay i)) (z, st)) := by
  have still := (Stepped.of_ext g (.refl ..) i).iff (not_sends_none (β := Body F))
  simp only [engine]
  split
  swap; · exact still
  rename_i r hi
  split
  swap; · exact still
  rename_i rq sd e1 e2
  split
  · exact still
  split
  swap; · exact still
  rename_i r' hf
  split
  swap; · exact still
  rename_i b hb
  split
  swap; · exact (g.failRun hi).iff not_sends_none
  refine takeBody_step g hi b fun l h => ?_
  have hr' := List.mem_of_find?_eq_some hf
  have p := List.find?_some hf
  simp only [decide_eq_true_eq] at p
  refine ⟨r', hr', p.2.trans e2.symm, p.1, ?_⟩
  have pre : r.st.theirs <+: r'.st.mine := by
    rcases ((g.live l).2.2 r (List.mem_of_getElem? hi)).bodies h with e | ⟨y, hy, q1, q2, q3⟩
    · rw [e]; exact List.nil_prefix
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      obtain ⟨j', hj'⟩ := List.getElem?_of_mem hr'
      have := (g.one l hj hj' (q1.trans e2) p.2).2 (q2.trans p.1.symm)
      subst this; rw [hj] at hj'; cases hj'; exact q3
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have : r.st.theirs ++ [r'.st.mine[r.st.theirs.length]] = r'.st.mine.take (r.st.theirs.length + 1) := by
    rw [List.take_add_one, ← List.prefix_iff_eq_take.1 pre, hb]; rfl
  rw [this]; exact List.take_prefix _ _
theorem part_step {z : RState F M} {st : RandState F M} (g : Good C c Fpr keys z st) (i : ℕ) (x : Part F M) (mac : B32) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i (Sends y.1))
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr (.part i x mac)) (z, st)) := by
  have still := (Stepped.of_ext g (.refl ..) i).iff (not_sends_none (β := Body F))
  simp only [engine]
  split
  swap; · exact still
  rename_i r hi
  have hr := List.mem_of_getElem? hi
  have o := g.run r hr
  split
  swap; · exact still
  rename_i rq sd e1 e2
  refine leaves_ite (fun h => ?_) fun _ => still
  refine leaves_seq (seedsZ_ext st (g.names hr e1 e2)) fun ⟨seed, z1, st1⟩ ⟨x1, _⟩ => ?_
  dsimp only at x1 ⊢
  refine leaves_seq (run_still (leaves_true _) st1) fun ⟨mac', st2⟩ ⟨_, e⟩ => ?_
  dsimp only at e ⊢; subst e
  generalize hz : z1.slip .part _ = z2
  have x2 : Ext z st z2 st2 := hz ▸ x1.trans (ext_slip ..)
  have g2 := g.ext x2
  have hi2 : z2.runs[i]? = some r := x2.runs ▸ hi
  have ng : r.gs = none := by have := o.gs; rw [h.1] at this; simpa using this
  obtain ⟨em, et⟩ := o.empty h.1
  refine leaves_ite (fun _ => ?_) fun _ => ((g2.failed hi2).around x2 (.refl ..)).iff not_sends_none
  refine leaves_seq (run_still (leaves_true _) st2) fun ⟨gs, st3⟩ ⟨_, e⟩ => ?_
  dsimp only at e ⊢; subst e
  have main : ∀ (P : Part F M) (bs : List (Body F)) (out : Prop), (out ↔ bs ≠ []) → bs.length + r.me.val = 1 →
      (∀ j (hj : j < bs.length), Lawful C r.plan r.me (bs.take j) bs[j]) → Stepped C c Fpr keys z st
      (z2.setRun i { r with st := { r.st with part := some P, mine := bs }, gs := some gs }) st3 i out := by
    intro P bs out ho cnt law
    refine Stepped.around x2 (z' := z2.setRun i { r with st := { r.st with part := some P, mine := bs }, gs := some gs })
      ⟨g2.setRun hi2 rfl rfl (fun _ => rfl) (by simp [em]) ⟨o.ok, o.honest, o.named, rfl, fun _ => by simp [e2],
      by simp, by simp [et, cnt], fun _ _ _ => by simp [et, cnt], law⟩
      fun l => ⟨((g2.live l).2.2 r (x2.runs ▸ hr)).names, fun _ => .inl et⟩, id, fun _ h => h, .refl _, ?_⟩ (.refl ..)
    have vv := view_of (r := { r with st := { r.st with part := some P, mine := bs }, gs := some gs }) e2 rfl
    refine Moved.set hi2 (fun v hv => by rw [view_none ng] at hv; cases hv) (fun v' hv n hn => ?_) fun q => ?_
    · rw [vv] at hv; cases hv
      exact .inr ⟨ho.2 (List.ne_nil_of_length_pos (by simp at hn; omega)), by simp at hn ⊢; omega⟩
    · exact ⟨_, vv, by simp [et, cnt], ho.1 q, fun v hv => by simp [view_none ng] at hv, by simp [et]⟩
  refine leaves_ite (fun m0 => ?_) fun m0 => ?_
  · refine leaves_seq (run_still (send_spec C _ _ _ (by show rq.plan.Ok; rw [request_plan e1]; exact o.ok)) st3)
      fun ⟨⟨out, st'⟩, st4⟩ ⟨⟨e', law⟩, e⟩ => ?_
    dsimp only [Run.inputs] at e e' law ⊢; subst e e'
    rw [request_plan e1, em] at law
    refine main _ _ _ (by simp [Sends]) (by simp [em, m0]) ?_
    simpa only [em] using law_append (bs := []) (by simp) law
  · have m1 : r.me.val = 1 := by
      have := r.me.2; have : r.me.val ≠ 0 := fun e => m0 (by first | exact e | exact Fin.ext e); omega
    exact main _ _ _ (by simp [Sends, em]) (by simp [em, m1]) o.law
end Engine
end Nunatak.Engine.Wire
