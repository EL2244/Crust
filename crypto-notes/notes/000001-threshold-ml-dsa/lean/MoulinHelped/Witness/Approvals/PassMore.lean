import MoulinHelped.Proof.Approvals.GateReply
import MoulinHelped.Proof.Approvals.WireReply
import MoulinHelped.Witness.Approvals.PassWire
noncomputable section
namespace MoulinHelped.Approvals.Wit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G}

def Names (n : Bytes) : Prop := n = [] ∨ n.length = 64
def Fine (τ : Trace G) : Prop := Names τ.r.name ∧ (¬ τ.makes → τ.r.name = τ.parts.getD 5 [])
def Synced (τ : Trace G) (l : Link G) : Prop := l.task.attempts = 0 → l.isOpen → l.n ≠ 0 → τ.digest = l.digest
structure More (d : Hosts G) (z : St G) : Prop where
  dg : ∀ (c : ℕ) τ l, d.traces[c]? = some τ → z.1.links[c]? = some l → Synced τ l
  grants : ∀ g ∈ d.grants, Names g.r.name
  traces : ∀ τ ∈ d.traces, Fine τ
  old : ∀ e ∈ d.disk, Names e.2.origin
  recs : ∀ x ∈ z.1.stored, ∃ r, (x.1, r) ∈ d.disk ∧ r.name = x.2.1 ∧ r.rho = x.2.2.1.rho ∧ r.t = x.2.2.1.t
theorem More.keep (m : More d z) (e : d'.disk = d.disk) (r : z'.1.stored = z.1.stored) (g : ∀ x ∈ d'.grants, x ∈ d.grants ∨ Names x.r.name)
    (t : ∀ τ ∈ d'.traces, Fine τ) (u : ∀ (c : ℕ) τ l, d'.traces[c]? = some τ → z'.1.links[c]? = some l → Synced τ l) : More d' z' :=
  ⟨u, fun x a => (g x a).elim (m.grants x) id, t, e ▸ m.old, e ▸ r ▸ m.recs⟩
theorem More.saw (m : More d z) (l) : More (d.saw l) z := m.keep rfl rfl (fun _ => .inl) m.traces m.dg
theorem More.dg_at (m : More d z) (c : ℕ) (t : ∀ c' ≠ c, d'.traces[c']? = d.traces[c']? ∧ z'.1.links[c']? = z.1.links[c']?)
    (n : ∀ τ l, d'.traces[c]? = some τ → z'.1.links[c]? = some l → Synced τ l) (c' : ℕ) τ l (a : d'.traces[c']? = some τ)
    (b : z'.1.links[c']? = some l) : Synced τ l :=
  if e : c' = c then n τ l (e ▸ a) (e ▸ b) else m.dg c' τ l ((t c' e).1 ▸ a) ((t c' e).2 ▸ b)
theorem More.closed (m : More d z) {c} (v : Closed c z.1 z'.1) (r : z'.1.stored = z.1.stored) : More d z' := by
  refine m.keep rfl r (fun _ => .inl) m.traces (v.elim (fun v => v ▸ m.dg) fun ⟨l, a, b⟩ => m.dg_at c
    (fun c' e => ⟨rfl, by rw [b, List.getElem?_set_ne e.symm]⟩) fun τ l' _ b' => ?_)
  rw [b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1] at b'; cases b'
  exact fun _ u => by simp at u
theorem disk_name (g : Good k o h d z) {e} (m : e ∈ d.disk) : e.2.name.length = 64 := let ⟨_, _, r⟩ := (g.filed e m).name; r.length

theorem word_more (w : OperatorCall G) : Wp k o h (w.answer k) d z fun _ d' _ => More d z → More d' z := by
  cases w with
  | key hh roster =>
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify]
    refine ⟨fun _ m => m.keep rfl rfl (fun x a => ?_) m.traces m.dg, fun _ m => m.saw _⟩
    rcases List.mem_cons.1 a with rfl | a
    exacts [.inr (.inl rfl), .inl (List.mem_filter.1 a).1]
  | approve hh f m =>
    simp only [OperatorCall.answer, wp_bind, wp_certified, wp_need, wp_modify]
    exact ⟨fun u => wp_own (fun l m => (m.saw _).saw _) fun e l _ _ m => m.keep rfl rfl (fun _ => .inl) m.traces m.dg, fun _ m => m.saw _⟩
  | vouch hh r =>
    simp only [OperatorCall.answer, wp_bind, wp_holding, wp_modify]
    exact wp_own (fun l m => m.saw _) fun e l _ _ m => m.keep rfl rfl (fun _ => .inl) m.traces m.dg
  | withdraw hh m =>
    simp only [OperatorCall.answer, wp_modify]
    exact fun m => m.keep rfl rfl (fun _ => .inl) m.traces m.dg
  | reshare hh joins f old new runs =>
    have fin (d₁ : Hosts G) (r : Report) (y a) (u : r.name.length = 64) (m : More d₁ z) :
        More { d₁ with grants := .replicate runs ⟨hh, joins, r, y, a⟩ ++ d₁.grants } z :=
      m.keep rfl rfl (fun x a => (List.mem_append.1 a).symm.imp id fun a => by rw [List.eq_of_mem_replicate a]; exact .inr u) m.traces m.dg
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_certified, wp_need]
    refine ⟨fun u => ?_, fun _ m => ((m.saw _).saw _).saw _⟩
    have n : f.1.name.length = 64 := (of_decide_eq_true u.1).1.2.1
    cases joins
    · simp only [Bool.false_eq_true, if_false, wp_bind, wp_map, wp_modify]
      exact wp_own (fun l m => (((m.saw _).saw _).saw _).saw _) fun e l u _ m => fin _ _ _ _ (u.2.2.1 ▸ n) ((((m.saw _).saw _).saw _).saw _)
    · simp only [if_true, wp_bind, wp_get, wp_need]
      refine ⟨fun _ => ?_, fun _ m => ((m.saw _).saw _).saw _⟩
      split
      · simp only [wp_bind, wp_keyHash, wp_need, wp_pure, wp_modify]
        exact ⟨fun _ m => fin _ _ _ _ n (((((m.saw _).saw _).saw _).saw _).saw _), fun _ m => ((((m.saw _).saw _).saw _).saw _).saw _⟩
      · simp only [wp_bind, wp_pure, wp_modify]
        exact fun m => fin _ _ _ _ n (((m.saw _).saw _).saw _)
  | restart hh =>
    simp only [OperatorCall.answer, wp_modify]
    refine fun m => m.keep rfl rfl (fun _ a => .inl (List.mem_filter.1 a).1) (fun τ a => ?_) fun c τ l a b => ?_
    · obtain ⟨τ₀, a₀, rfl⟩ := List.mem_map.1 a; exact m.traces τ₀ a₀
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at a
      obtain ⟨τ, a, rfl⟩ := a
      exact m.dg c τ l a b

variable {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
  (i : I z) (g : Good k o h d z) (m : More d z)
include hs i m
theorem roster_more (ρ data) : Wp k o h (act k (.committee ρ data)) d z fun _ d' z' => More d' z' := by
  simp only [act, wp_bind, wp_pass, wp_hashed, wp_modify, wp_pure, id]
  intro y z' mk; obtain ⟨-, -, b, -⟩ := hs _ _ _ _ i mk
  have r := same_roster ρ data _ _ _ mk
  cases y <;> exact m.keep rfl r (fun _ => .inl) m.traces (b ▸ m.dg)
theorem stop_more (c) : Wp k o h (act k (.abort c)) d z fun _ d' z' => More d' z' := by
  simp only [act, wp_bind, wp_pass, wp_get, wp_need]
  exact ⟨fun _ y z' mk => m.closed (hs _ _ _ _ i mk).2.2 (same_stop (k := k) c _ _ _ mk), fun _ => m⟩
include hI g
theorem wave_more (c data) : Wp k o h (act k (.sign c data)) d z fun _ d' z' => More d' z' := by
  simp only [act, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 m
  rename_i τ a b m' x e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only [wp_bind, wp_need, wp_ite, wp_set, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => m⟩
  all_goals
    intro y z' mk
    obtain ⟨i', -, -, -, u⟩ := hs _ _ _ _ i mk
    have r := same_wave (k := k) c data _ _ _ mk
    rcases u with ⟨rfl, u, v⟩ | ⟨sm, l, l', a', b', m'', x', hl, hd, hl', bt, e3, e4, e5, bg⟩
    · exact m.keep rfl r (fun _ => .inl) m.traces (u ▸ m.dg)
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 sm
    refine m.keep rfl r (fun _ => .inl) (fun τ' a => ?_) (m.dg_at d.traces.length
      (fun c' ne => ⟨append_ne ne, hl' ▸ append_ne (g.traces.1 ▸ ne)⟩) fun τ' l₁ a b => ?_)
    · rcases List.mem_append.1 a with a | a
      exacts [m.traces _ a, List.mem_singleton.1 a ▸ m.traces _ (List.mem_of_getElem? e1)]
    · rw [hl', g.traces.1] at b
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at b
      subst b
      exact fun u => (batch_tries ((hI z i).links l (List.mem_of_getElem? hl)).1 (by revert bt; cases l.task <;> simp) (e5 ▸ u)).elim
omit hI
theorem start_more (j data) : Wp k o h (act k (.start j data)) d z fun _ d' z' => More d' z' := by
  simp only [act, starting, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 m
  rename_i v kind K roster seats name more e
  simp only [wp_bind, wp_need]
  refine ⟨fun _ => ?_, fun _ => m⟩
  split
  swap; · exact wp_failure.2 m
  rename_i r er
  generalize en : (if kind = 3 then more.headD [] else roster) = new at *
  generalize ej : decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) = joins at *
  generalize eg : (if kind = 2 ∨ kind = 4 then none else d.grants.find? _) = gr at *
  have nm : Names r.name := by
    cases joins
    · obtain ⟨e', b1, rfl⟩ := Option.map_eq_some_iff.1 er
      exact .inr (disk_name g (read_some (Option.filter_eq_some_iff.1 b1).1).1)
    · obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 er
      split_ifs at eg
      exact m.grants x (List.mem_of_find?_eq_some eg)
  have tail (l : List Bytes) (u : kind ≠ 1 → r.name = name) y z' (mk : Makes k o h (.start j data) z y z') : match y with
      | some _ => More { d.saw l with
          grants := gr.elim d.grants d.grants.erase, spent := gr.toList.map (j, ·) ++ d.spent, traces := d.traces ++
            [⟨j, v :: [kind] :: K :: roster :: seats :: name :: more, r, new, decide (kind = 1), joins, 0, [], true⟩] } z'
      | none => More (d.saw l) z' := by
    obtain ⟨-, c, w⟩ := hs _ _ _ _ i mk
    have rc := (begun_start j data _ _ _ mk).1
    rcases w with ⟨rfl, w⟩ | ⟨sm, L, hl, -, -, e3⟩
    · exact m.keep rfl rc (fun _ => .inl) m.traces (w ▸ m.dg)
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 sm
    refine m.keep rfl rc (fun x a => .inl ?_) (fun τ a => ?_) (m.dg_at d.traces.length
      (fun c' ne => ⟨append_ne ne, hl ▸ append_ne (g.traces.1 ▸ ne)⟩) fun τ' l₁ a b => ?_)
    · cases gr; exacts [a, List.erase_subset a]
    · rcases List.mem_append.1 a with a | a
      exacts [m.traces _ a, List.mem_singleton.1 a ▸ ⟨nm, fun n => u (by simpa using n)⟩]
    · rw [hl, g.traces.1] at b
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at b
      subst b
      exact fun _ _ n => (n e3).elim
  simp only [wp_ite, wp_bind, wp_keyHash, wp_need, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun _ => ⟨fun u y z' mk => ?_, fun _ => m.saw _⟩, fun k1 y z' mk => ?_⟩
  · have := tail [keyIn o h r, imageIn o r] (fun _ => u.2.1) y z' mk
    cases y <;> exact this
  · have := tail [] (fun u => (k1 u).elim) y z' mk
    cases y <;> exact this
omit hs i g m
variable (o h) in
def Held.replied (d : Hosts G) (c : ℕ) (τ : Trace G) (common private' : Bytes) (stores : Bool) : Hosts G :=
  let τ' := τ.next h common private'; let d₁ : Hosts G := { d.saw (τ.inputs h common) with traces := d.traces.set c τ' }
  if stores then { d₁.saw [keyIn o h τ'.r, imageIn o τ'.r] with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: d.disk } else d₁
theorem respond_iff {c : ℕ} {τ common private'} {P} (e : d.traces[c]? = some τ) (lv : τ.live)
    (free : τ.stores → d.read k (k.host τ.party) τ.new = none) : Wp k o h (act k (.reply c common private')) d z P ↔
      ∀ y z', Makes k o h (.reply c common private') z y z' → P y (Held.replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
  have fin : Wp k o h (do
      let y ← pass (.reply c common private') id
      if τ.stores ∧ 1 < y.length then
        let τ' := τ.next h common private'
        let _ ← τ'.r.keyHash
        modify fun s => { s with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: s.disk }
      pure y) { d.saw (τ.inputs h common) with traces := d.traces.set c (τ.next h common private') } z P ↔ ∀ y z',
        Makes k o h (.reply c common private') z y z' → P y (Held.replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
    simp only [wp_bind, wp_pass, id]
    refine forall₃_congr fun y z' mk => ?_
    cases y with
    | none => simp [Held.replied]
    | some y =>
      by_cases a : τ.stores ∧ 1 < y.length
      · simp only [if_pos a, wp_bind, wp_keyHash, wp_modify, wp_pure, Held.replied]
        rw [if_pos (by simpa using a)]; rfl
      · simp only [if_neg a, wp_pure, Held.replied]
        rw [if_neg (by simpa using a)]
  rw [← fin]
  simp only [act, respond, wp_bind, wp_get, e, wp_need, lv, true_implies, not_true, false_implies, and_true]
  rw [wp_ite, and_iff_right fun u => (u.2 (free u.1)).elim, forall_prop_of_true fun u => u.2 (free u.1)]
  by_cases n : τ.n = 0
  · rw [if_pos n]; simp only [wp_bind, wp_hashed, wp_modify, wp_ite, Trace.next, Trace.inputs, if_pos n, lv]; exact Iff.rfl
  · rw [if_neg n]; simp only [wp_bind, wp_hashed, wp_modify, wp_pure, wp_ite, Trace.next, Trace.inputs, if_neg n, lv]; exact Iff.rfl
theorem after_tries (t : Task G) : t.afterCommit.attempts = t.attempts := by unfold Task.afterCommit; split <;> rfl
theorem next_fine {τ : Trace G} {common private'} (f : Fine τ) : Fine (τ.next h common private') := by
  have : (τ.next h common private').r.name = τ.r.name := by simp only [Trace.next]; split_ifs <;> rfl
  exact ⟨this ▸ f.1, this ▸ f.2⟩
include hI hs i g m
theorem reply_more (c common private') : Wp k o h (act k (.reply c common private')) d z fun _ d' z' =>
    Good k o h d' z' → More d' z' := by
  rcases e : d.traces[c]? with _ | τ
  · simp only [act, respond, wp_bind, wp_get, e, wp_failure]; exact fun _ => m
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have fine (τ') (f : Fine τ') : ∀ x ∈ d.traces.set c τ', Fine x := fun x a => (List.mem_or_eq_of_mem_set a).elim (m.traces x) (· ▸ f)
  have fτ := m.traces τ (List.mem_of_getElem? e)
  by_cases lv : τ.live
  swap; · simp only [act, respond, wp_bind, wp_get, e, wp_need]; exact ⟨fun u => (lv u).elim, fun _ _ => m⟩
  by_cases free : τ.stores → d.read k (k.host τ.party) τ.new = none
  swap
  · simp only [act, respond, wp_bind, wp_get, e, wp_need]
    refine ⟨fun _ => ?_, fun u => (u lv).elim⟩
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun u => (u (Classical.not_imp.1 free)).elim⟩
    simp only [wp_bind, wp_set, wp_failure]
    refine fun _ => m.keep rfl rfl (fun _ => .inl) (fine _ fτ) (m.dg_at c (fun c' n => ⟨List.getElem?_set_ne n.symm, rfl⟩) fun _ l a b => ?_)
    rw [List.getElem?_set_self lt] at a; cases a
    exact m.dg c τ l e b
  refine (respond_iff e lv free).2 fun y z' mk g' => ?_
  obtain ⟨-, -, -, -, u⟩ := hs _ _ _ _ i mk
  have gn := gain_reply (k := k) c common private' _ _ _ mk
  have dgs {d' : Hosts G} (t : d'.traces = d.traces.set c (τ.next h common private')) {l'} (t' : z'.1.links = z.1.links.set c l')
      (u : Synced (τ.next h common private') l') := m.dg_at (d' := d') (z' := z') c
    (fun c' n => by simp [t, t', List.getElem?_set_ne n.symm]) fun _ _ a b => by
      rw [t, List.getElem?_set_self lt] at a; rw [t', List.getElem?_set_self (g.traces.1 ▸ lt)] at b; cases a; cases b; exact u
  rcases u with ⟨rfl, u, v, cl⟩ | ⟨l, l', x, b, hl, op, ct, rfl, hl', e1, e2, e3n, -, tr, er, ed, -, -, st⟩
  · obtain ⟨l, hl, T⟩ := g.link e
    have : z'.1.links = z.1.links.set c { l with isOpen := false } := by
      rcases v with v | ⟨l₁, a, v⟩
      · have := cl l (v ▸ hl); rw [v, ← this]
        obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hl
        exact (List.set_getElem_self a).symm
      · rw [hl] at a; cases a; exact v
    simp only [Held.replied]; rw [if_neg (by simp)]
    exact m.keep rfl (gn.resolve_right fun w => by rw [u] at w; exact lt_irrefl _ w.1) (fun _ => .inl) (fine _ (next_fine fτ))
      (dgs rfl this fun _ a => by simp at a)
  have e3 : l'.task.attempts = l.task.attempts := e3n.elim (fun u => by rw [u.1]) fun u => by rw [u.2.1, after_tries]
  have T := g.traces.2 c τ l e hl
  have rd := (hI z i).links l (List.mem_of_getElem? hl)
  have dg (t : l.task.attempts = 0) : (τ.next h common private').digest = l'.digest := by
    have n := T.count t op
    obtain ⟨μ, hm, ed⟩ := ed
    obtain rfl := hm (tr t)
    rw [ed, er]; simp only [Trace.next, n, T.parts, viewed]
    split_ifs with n0
    exacts [rfl, by rw [m.dg c τ l e hl t op n0]]
  by_cases sto : τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length
  · simp only [Held.replied, decide_eq_true sto, if_true] at g' ⊢
    have st' := (T.stores rd op).1 sto.1
    rw [if_pos ⟨st', by simpa using sto.2⟩] at st
    obtain ⟨key, pb, -⟩ := st
    refine ⟨dgs rfl hl' fun t _ _ => dg (e3 ▸ t), m.grants, fine _ (next_fine fτ), fun x a => ?_, fun x a => ?_⟩
    · rcases List.mem_cons.1 a with rfl | a
      exacts [(next_fine fτ).1, m.old x a]
    have old (a : x ∈ z.1.stored) := (m.recs x a).imp fun r v => And.intro (List.mem_cons_of_mem (τ.party, (⟨τ.new, (τ.next h common private').digest,
      (τ.next h common private').r.rho, (τ.next h common private').r.t, (τ.next h common private').r.name⟩ : Report)) v.1) v.2
    rcases gn with v | ⟨-, l₁, y, keys, v₁, v₂, v₃⟩
    · exact old (v ▸ a)
    rcases List.mem_cons.1 (v₃ ▸ a) with rfl | a
    swap; · exact old a
    rw [hl', List.getElem?_set_self (g.traces.1 ▸ lt)] at v₁; cases v₁
    have dk := g'.disk
    rw [pb] at v₂ dk; cases v₂
    obtain ⟨⟨-, w⟩, -⟩ := List.forall₂_cons.1 dk
    exact ⟨_, (e1.trans T.seat.symm) ▸ List.mem_cons_self, dg (Wire.stores_late st').1, w⟩
  · simp only [Held.replied, decide_eq_false sto, Bool.false_eq_true, if_false]
    rw [if_neg fun u => sto ⟨(T.stores rd op).2 u.1, b, rfl, u.2⟩] at st
    exact m.keep rfl (gn.resolve_right fun w => by rw [st] at w; exact lt_irrefl _ w.1) (fun _ => .inl) (fine _ (next_fine fτ))
      (dgs rfl hl' fun t _ _ => dg (e3 ▸ t))
end MoulinHelped.Approvals.Wit.Pass
