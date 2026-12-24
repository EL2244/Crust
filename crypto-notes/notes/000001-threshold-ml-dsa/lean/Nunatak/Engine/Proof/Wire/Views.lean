import Nunatak.Engine.Proof.Wire.Hybrid
/-! # Facts on the views of links, and the laws of the calls below the hosts -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {C : Code F M L} {c : Corruption} {Fpr : PairKey → Sid → Seed F M}
  {keys : Party → PairKey} {z : RState F M} {st : RandState F M}

theorem vw_some {i : ℕ} {v : View F} (h : vw z i = some v) : ∃ r, z.runs[i]? = some r ∧ r.view = some v :=
  Option.bind_eq_some_iff.1 h
theorem Good.le (g : Good C c Fpr keys z st) {i v} (h : vw z i = some v) : v.mine.length + v.me.val ≤ v.theirs.length + 1 := by
  obtain ⟨r, hr, e⟩ := vw_some h
  obtain ⟨-, -, a, -, b, d, -⟩ := view_some e
  rw [a, b, d]; exact (g.run r (List.mem_of_getElem? hr)).le
theorem Good.law (g : Good C c Fpr keys z st) {i v} (h : vw z i = some v) (j) (hj : j < v.mine.length) :
    Lawful C v.plan v.me (v.mine.take j) v.mine[j] := by
  obtain ⟨r, hr, e⟩ := vw_some h
  obtain ⟨-, -, a, p, b, -⟩ := view_some e
  simp only [a, p, b] at hj ⊢; exact (g.run r (List.mem_of_getElem? hr)).law j hj
theorem Good.vw_one (g : Good C c Fpr keys z st) (l : z.slips = []) {i j v v'} (h : vw z i = some v) (h' : vw z j = some v')
    (e : v.sid = v'.sid) : v.plan = v'.plan ∧ (v.me = v'.me → i = j) := by
  obtain ⟨r, hr, x⟩ := vw_some h
  obtain ⟨r', hr', x'⟩ := vw_some h'
  obtain ⟨s, -, a, p, -⟩ := view_some x
  obtain ⟨s', -, a', p', -⟩ := view_some x'
  rw [a, a', p, p']; exact g.one l hr hr' s (e ▸ s')
theorem Good.vw_bodies (g : Good C c Fpr keys z st) (l : z.slips = []) {i j v v'} (h : vw z i = some v) (nf : ¬ Foe c v)
    (h' : vw z j = some v') (e : v'.sid = v.sid) (m : v'.me = 1 - v.me) : v.theirs <+: v'.mine := by
  obtain ⟨r, hr, x⟩ := vw_some h
  obtain ⟨r', hr', x'⟩ := vw_some h'
  obtain ⟨s, -, a, p, -, b, -⟩ := view_some x
  obtain ⟨s', -, a', -, b', -⟩ := view_some x'
  rw [b, b']
  rcases ((g.live l).2.2 r (List.mem_of_getElem? hr)).bodies (by simpa only [Foe, a, p] using nf) with q | ⟨y, hy, q1, q2, q3⟩
  · rw [q]; exact List.nil_prefix
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    have := (g.one l hk hr' (q1.trans s) (e ▸ s')).2 (by rw [q2, ← a', m, a])
    subst this; rw [hk] at hr'; cases hr'; exact q3
theorem Good.hidden (g : Good C c Fpr keys z st) {i v} (h : vw z i = some v) : hiddenKey c (v.plan.roles 0) ↔ ¬ Foe c v := by
  obtain ⟨r, hr, x⟩ := vw_some h
  obtain ⟨-, -, a, p, -⟩ := view_some x
  have hn : ¬ c.At v.plan.roles (roleOf v.me) := by rw [a, p]; exact (g.run r (List.mem_of_getElem? hr)).honest
  unfold Foe hiddenKey Corruption.At Corruption.role at *
  have key : ∀ (x : Role) (i : Signer), x ≠ roleOf i → (x = 0 ↔ x ≠ roleOf (1 - i)) := by decide
  by_cases act : c.active = true
  · simp only [act, true_and, forall_const] at hn ⊢
    exact (eq_comm.trans (Equiv.symm_apply_eq _).symm).trans (key _ _ hn)
  · simp [act]
theorem Good.keyRead (g : Good C c Fpr keys z st) (l : z.slips = []) {i v} (h : vw z i = some v) :
    KeyRead c Fpr keys z st v.plan.roles v.sid ∧ ∃ rq, (rq, v.sid) ∈ z.names ∧ rq.plan = v.plan := by
  obtain ⟨r, hr, x⟩ := vw_some h
  obtain ⟨s, -, -, p, -⟩ := view_some x
  obtain ⟨⟨rq, e, m⟩, k⟩ := ((g.live l).2.2 r (List.mem_of_getElem? hr)).names _ s
  exact ⟨p ▸ k, rq, m, (request_plan e).trans p.symm⟩
theorem Good.keyAt (g : Good C c Fpr keys z st) (l : z.slips = []) {i v} (h : vw z i = some v) (nf : ¬ Foe c v) :
    (v.plan.roles 0, v.sid) ∈ st.readSeeds ∧ KeyAt z.names st (v.plan.roles 0, v.sid) (xk st v) ∧
      ∃ sd, st.seeds (v.plan.roles 0, v.sid) = some sd ∧ xk st v = sd.exchangeMac := by
  obtain ⟨k, rq, m, p⟩ := g.keyRead l h
  have rd := k.1 ((g.hidden h).2 nf)
  obtain ⟨sd, e⟩ := ((g.live l).1.noted.has _ rd).1
  have : xk st v = sd.exchangeMac := by simp [xk, e]
  refine ⟨rd, ⟨sd, rq, e, m, ?_⟩, sd, e, this⟩
  rw [this, p]; simp [keysOf, pieceLackedBy]
theorem Good.xk_hidden (g : Good C c Fpr keys z st) (l : z.slips = []) {i v} (h : vw z i = some v) (nf : ¬ Foe c v) :
    xk st v ∉ z.forgerKeys := fun m =>
  (g.live l).1.apart _ m ((g.live l).1.noted.mem _ (g.keyAt l h nf).1 _ (g.keyAt l h nf).2.1)
theorem Good.xk_one (g : Good C c Fpr keys z st) (l : z.slips = []) {i j v v'} (h : vw z i = some v) (nf : ¬ Foe c v)
    (h' : vw z j = some v') (nf' : ¬ Foe c v') (e : xk st v = xk st v') : v.sid = v'.sid :=
  congrArg Prod.snd ((g.live l).1.noted.apart (g.live l).1.nodup _ (g.keyAt l h nf).1 _ (g.keyAt l h' nf').1 _
    (g.keyAt l h nf).2.1 (e ▸ (g.keyAt l h' nf').2.1))
theorem Later.foe {v v' : View F} (h : Later v v') : Foe c v' ↔ Foe c v := by unfold Foe; rw [h.plan, h.me]
theorem Good.xk_later (g : Good C c Fpr keys z st) (l : z.slips = []) {i v v'} (h : vw z i = some v) (nf : ¬ Foe c v)
    (lt : Later v v') {st' : RandState F M} (gr : Grows st st') : xk st' v' = xk st v := by
  obtain ⟨sd, e, e'⟩ := (g.keyAt l h nf).2.2
  simp [xk, lt.plan, lt.sid, gr.seeds _ _ e, e]
/-- The link as it stood before its body `n` was sent. -/
def before (v : View F) (n : ℕ) : View F := { v with mine := v.mine.take n, theirs := v.theirs.take (n + v.me.val), live := true }
theorem Later.before {v v' : View F} (h : Later v v') {n : ℕ} (h1 : n ≤ v.mine.length) (h2 : n + v.me.val ≤ v.theirs.length) :
    before v' n = before v n := by
  have a : v'.mine.take n = v.mine.take n := by rw [List.prefix_iff_eq_take.1 h.mine, List.take_take, Nat.min_eq_left h1]
  have b : v'.theirs.take (n + v.me.val) = v.theirs.take (n + v.me.val) := by
    rw [List.prefix_iff_eq_take.1 h.theirs, List.take_take, Nat.min_eq_left h2]
  simp only [Wire.before, h.sid, h.me, h.plan, h.gs, a, b]
/-- What a step that sends shows of the run's last body. -/
theorem Moved.last {z' : RState F M} {i : ℕ} {out : Prop} (m : Moved z z' i out) (o : out) {w : View F} {b : Body F}
    (e : (vw z' i).bind View.last = some (w, b)) : ∃ v', vw z' i = some v' ∧ ∃ (hn : w.mine.length < v'.mine.length),
      w.mine.length + 1 = v'.mine.length ∧ v'.mine[w.mine.length] = b ∧ w.mine = v'.mine.take w.mine.length ∧
      w.sid = v'.sid ∧ w.me = v'.me ∧ w.plan = v'.plan ∧ C.transcript w = C.transcript (before v' w.mine.length) ∧
      (∀ v, vw z i = some v → v.mine.length ≤ w.mine.length) ∧
      w.mine.length ≤ ((vw z i).map (·.theirs.length)).getD 0 + 1 := by
  obtain ⟨v', h, c1, c2, c3, c4⟩ := m.new o
  rw [h, Option.bind_some] at e
  obtain ⟨rfl, e2⟩ := last_eq e
  have ln : v'.mine.length = v'.mine.dropLast.length + 1 := by rw [e2]; simp
  have tk : v'.mine.dropLast = v'.mine.take v'.mine.dropLast.length := List.prefix_iff_eq_take.1 (List.dropLast_prefix _)
  refine ⟨v', h, by dsimp only; omega, ln.symm, ?_, tk, rfl, rfl, rfl, ?_, fun v hv => by have := c3 v hv; dsimp only; omega,
    by dsimp only; omega⟩
  · simp only [List.getElem_eq_iff]; nth_rw 1 [e2]; simp
  · simp only [Code.transcript, before, ← tk]
    rw [List.take_of_length_le (by omega)]

/-! ## The calls below -/
theorem coupled_same {γ α β : Type} {Rel : α → β → Prop} {ε : ℝ≥0∞} (p : PMF γ) {f : γ → PMF α} {f' : γ → PMF β}
    (h : ∀ a ∈ p.support, Coupled Rel 1 ε (f a) (f' a)) : Coupled Rel 1 ε (p.bind f) (p.bind f') := fun φ φ' h1 h2 => by
  rw [mean_bind, mean_bind, one_mul, ← mean_add_const]
  exact mean_mono _ fun a ha => by simpa using h a ha φ φ' h1 h2
section Laws
variable {υ α β : Type} {g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)}
/-- Tables of pads and of the link's oracles. -/
abbrev PadTab (L : ℕ) := Tab fun _ : PadIx => Fin L → Fin 256
abbrev HashTab := Tab Hash.Reply
theorem law_hash (y : Hash) (f : y.Reply → P₂ W F M L α) (TP : PadTab L) (TH : HashTab) (e : υ) :
    lawWith (base L g) (hash₂ y >>= f) (TP, TH, e) = (ro Hash.ν y TH).bind fun r => lawWith (base L g) (f r.1) (TP, r.2, e) := by
  refine (lawWith_call_seq _ _ _ _).trans ?_
  unfold base; erw [both_inl, both_inr, PMF.map_comp, PMF.bind_map]; rfl
theorem law_pad (p nm i j) (f : (Fin L → Fin 256) → P₂ W F M L α) (TP : PadTab L) (TH : HashTab) (e : υ) :
    lawWith (base L g) (pad₂ p nm i j >>= f) (TP, TH, e) =
      (ro (fun _ => unif (Fin L → Fin 256)) (p, nm, i, j) TP).bind fun r => lawWith (base L g) (f r.1) (r.2, TH, e) := by
  refine (lawWith_call_seq _ _ _ _).trans ?_
  unfold base; erw [both_inr, PMF.bind_map]; rfl
theorem law_lift (p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) β) (f : β → P₂ W F M L α) (TP : PadTab L) (TH : HashTab)
    (e : υ) : lawWith (base L g) (p.via lift₂ >>= f) (TP, TH, e) =
      (lawWith g p e).bind fun r => lawWith (base L g) (f r.1) (TP, TH, r.2) := by
  have : p.via (lift₂ (L := L)) = (p.via fun y => call (R := Two _ Hash.Reply) (Sum.inl y)).via
      fun y => call (R := R₂ W F M L) (Sum.inl y) := by rw [via_via]; rfl
  rw [lawWith_seq, this, lawWith_via_inl, lawWith_via_inl, PMF.map_comp, PMF.bind_map]; rfl
/-- The second table holds the first. -/
def Holds {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Holds.refl {Z : Type} {V : Z → Type} (T : Tab V) : Holds T T := fun _ _ h => h
theorem Holds.trans {Z : Type} {V : Z → Type} {a b d : Tab V} (h : Holds a b) (h' : Holds b d) : Holds a d :=
  fun y v e => h' y v (h y v e)
theorem ro_facts {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {y : Z} {T : Tab V} {r : V y × Tab V}
    (hr : r ∈ (ro ν y T).support) : Holds T r.2 ∧ r.2 y = some r.1 ∧ ∀ x, x ≠ y → r.2 x = T x := by
  obtain ⟨e, h⟩ := mem_ro ν hr
  refine ⟨fun x v hx => ?_, by rw [e]; simp, fun x hx => by rw [e, update_of_ne hx]⟩
  by_cases q : x = y
  · subst q; rw [e, ← h v hx]; simp
  · rw [e, update_of_ne q, hx]
end Laws

/-! ## The games between keep the engine in order -/
section Keeps
variable [EarlyRule] {Fw : PairKey → Sid → Record F M L} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
theorem part_step' {A : Mat} {piece' : Party → ModPair} (g : Good C c Fpr keys z st) (i : ℕ) (x : Part F M) (mac : B32) :
    Leaves (fun y => Stepped C c Fpr keys z st y.2.1 y.2.2 i (Sends y.1) ∧ (Sends y.1 → vw z i = none))
      (engine (Hook.random W c a s piece Fpr keys) A c piece' (.inr (.part i x mac)) (z, st)) := by
  rcases h : vw z i with _ | v
  · exact leaves_mono (part_step g i x mac) fun _ q => ⟨q, fun _ => rfl⟩
  obtain ⟨r, hr, e⟩ := vw_some h
  have o := g.run r (List.mem_of_getElem? hr)
  have np : r.st.part ≠ none := by have := o.gs; rw [(view_some e).2.1] at this; intro q; simp [q] at this
  have still : Stepped C c Fpr keys z st z st i (Sends (none : Option (Option (Body F) × Bool))) ∧
      (Sends (none : Option (Option (Body F) × Bool)) → some v = none) :=
    ⟨(Stepped.of_ext g (.refl ..) i).iff not_sends_none, fun q => (not_sends_none.2 q).elim⟩
  simp only [engine, hr]
  split
  · exact leaves_ite (fun q => absurd q.1 np) fun _ => still
  · exact still
theorem ext_noteKey (z : RState F M) (st : RandState F M) (k : B32) : Ext z st (noteKey z st k) st :=
  ext_check rfl rfl rfl (fun _ h => List.mem_append_left _ h) (.refl _) fun _ _ n => n
theorem mid_keeps (recv send) (x) (t : Shown × U F M) (g : Good C c (seeds Fw) keys t.2.1 t.2.2) :
    Leaves (fun r => Good C c (seeds Fw) keys r.2.2.1 r.2.2.2 ∧ (r.2.2.1.slips = [] → t.2.1.slips = []))
      (mid (W := W) C c Fw a s piece keys recv send x t) := by
  obtain ⟨S, z, st⟩ := t
  have rp : ∀ i r, Good C c (seeds Fw) keys r.2.1 r.2.2 ∧ (r.2.1.slips = [] → z.slips = []) →
      Leaves (fun r => Good C c (seeds Fw) keys r.2.2.1 r.2.2.2 ∧ (r.2.2.1.slips = [] → z.slips = []))
        (reply (W := W) C c Fw keys send i S r) := fun i r h => by
    unfold reply; split
    · exact leaves_ite (fun _ => leaves_map (leaves_mono (leaves_true _) fun _ _ => h))
        fun _ => leaves_map (leaves_mono (leaves_true _) fun _ _ => h)
    · exact h
  have sp : ∀ i, Leaves (fun r => Good C c (seeds Fw) keys r.2.2.1 r.2.2.2 ∧ (r.2.2.1.slips = [] → z.slips = []))
      (spoilt (W := W) c Fw a s piece keys i S (z, st)) := fun i =>
    leaves_map (leaves_via (leaves_mono (spoil_step g i) fun _ h => ⟨h.good, h.live⟩) _)
  rcases x with y | (⟨sd, T⟩ | ⟨k, i, x⟩) | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact leaves_map (leaves_via (leaves_mono (oracle_step g y 0) fun _ h => ⟨h.good, h.live⟩) _)
  · exact fun _ => ⟨g, id⟩
  · exact fun _ => ⟨g.ext (ext_noteKey ..), (ext_noteKey z st k).live⟩
  · exact leaves_map (leaves_via (leaves_mono (apart_step g y hy 0) fun _ h => ⟨h.good, h.live⟩) _)
  · exact leaves_seq (leaves_via (part_step g i x mac) _) fun r h => rp i r ⟨h.good, h.live⟩
  simp only [mid]; split
  swap; · exact ⟨g, id⟩
  refine leaves_ite (fun _ => ?_) fun _ => ⟨g, id⟩
  unfold onBytes
  refine leaves_ite (fun _ => leaves_any _ fun o => ?_) fun _ => leaves_any _ fun _ => leaves_ite (fun _ => ?_) fun _ => sp i
  · cases o
    · exact sp i
    · exact leaves_seq (leaves_via (body_step g i _) _) fun r h => rp i r ⟨h.good, h.live⟩
  · exact leaves_seq (leaves_via (relay_step g i) _) fun r h => rp i r ⟨h.good, h.live⟩
/-- A state in order in which a slip came. -/
def Slipped (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey) {X : Type}
    (t : (Shown × U F M) × X) : Prop := Good C c (seeds Fw) keys t.1.2.1 t.1.2.2 ∧ t.1.2.1.slips ≠ []
theorem mid_stays {X : Type} (G : (y : Q₂ W F M) → X → PMF (R₂ W F M L y × X)) (recv send) (x) (t : (Shown × U F M) × X)
    (b : Slipped C c Fw keys t) : ∀ r ∈ (under G (mid C c Fw a s piece keys recv send) x t).support, Slipped C c Fw keys r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := lawWith_leaves (mid_keeps recv send x t.1 b.1) _ w hw
  exact ⟨this.1, fun l => b.2 (this.2 l)⟩
end Keeps
end Nunatak.Engine.Wire
