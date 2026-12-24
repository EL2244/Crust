import LedgerRules.StatefulSync
/-! An INTACT sender on a chain with finality gives the rule (Inv.rule) and the step (Inv.stepAt). One channel; a plan is (id, number). -/
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List
abbrev Bl := List (Nat × Nat)
def nums (c : List Bl) : List Nat := c.flatten.map (·.2)
/-- c: the best chain, oldest first; F: the sender's final prefix; ps: every approval that is mined or can still be -/
structure Sn where (c : List Bl) (F : Nat) (ps : Bl)
def Sn.firm (s : Sn) (fin : Nat) : List Bl := s.c.take (s.c.length - fin)
/-- INTACT: one copy draws; its busy test covers every approval above F that is mined or alive (draw); F moves only up, over final numbers (settle);
    a plan is forgotten only when no chain can hold it again (kill). Network: blocks change within depth fin, the chain does not shrink, a plan is mined once (ext). -/
inductive Mv (g fin : Nat) : Sn → Sn → Prop
  | draw {s busy i id} : next g s.F busy = some i → (∀ p ∈ s.ps, s.F < p.2 → busy p.2 = true) → Mv g fin s { s with ps := (id, i) :: s.ps }
  | settle {s F} : s.F ≤ F → (∀ m, s.F < m → m ≤ F → m ∈ nums (s.firm fin)) → Mv g fin s { s with F }
  | kill {s ps} : ps ⊆ s.ps → s.c.flatten ⊆ ps → Mv g fin s { s with ps }
  | ext {s k old new} : s.c = k ++ old → old.length ≤ fin → old.length ≤ new.length → new.flatten ⊆ s.ps → (k ++ new).flatten.Nodup → Mv g fin s { s with c := k ++ new }
inductive Run (g fin : Nat) (s : Sn) : Sn → Prop
  | nil : Run g fin s s
  | snoc {t u} : Run g fin s t → Mv g fin t u → Run g fin s u
def Ord (g : Nat) (c : List Bl) : Prop := ∀ a b r, c = a ++ b :: r → ∀ p ∈ b, ∀ m, m ≠ 0 → m + g ≤ p.2 → m ∈ nums a
structure Inv (g fin : Nat) (s : Sn) : Prop where
  low : ∀ m, m ≠ 0 → m ≤ s.F → m ∈ nums (s.firm fin)
  cap : ∀ p ∈ s.ps, p.2 ≠ 0 ∧ p.2 ≤ s.F + g
  ord : Ord g s.c
  sub : s.c.flatten ⊆ s.ps
  nd : s.c.flatten.Nodup
  inj : ∀ p ∈ s.ps, ∀ q ∈ s.ps, p.2 = q.2 → p = q
variable {g fin : Nat} {s t : Sn}
theorem nums_app (a b : List Bl) : nums (a ++ b) = nums a ++ nums b := by simp [nums]
theorem nums_pre {a b : List Bl} (h : a <+: b) : nums a ⊆ nums b := by obtain ⟨r, rfl⟩ := h; rw [nums_app]; exact subset_append_left _ _
theorem firm_k {k old} (e : s.c = k ++ old) (l : old.length ≤ fin) : s.firm fin <+: k := by
  rw [Sn.firm, e, take_append_of_le_length (by simp; omega)]; exact take_prefix _ _
theorem Mv.mono (h : Mv g fin s t) : s.F ≤ t.F ∧ s.firm fin <+: t.firm fin := by
  cases h with
  | draw | kill => exact ⟨Nat.le_refl _, prefix_rfl⟩
  | settle a => exact ⟨a, prefix_rfl⟩
  | ext e l n => exact ⟨Nat.le_refl _, prefix_take_iff.2 ⟨(firm_k e l).trans (prefix_append _ _), by simp [Sn.firm, e]; omega⟩⟩
theorem Run.mono (h : Run g fin s t) : s.F ≤ t.F ∧ s.firm fin <+: t.firm fin := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, prefix_rfl⟩
  | snoc _ m i => exact ⟨Nat.le_trans i.1 m.mono.1, i.2.trans m.mono.2⟩
theorem Inv.step (I : Inv g fin s) (h : Mv g fin s t) : Inv g fin t := by
  have mo := h.mono
  cases h with
  | draw a b =>
    have r := next_rule a
    have f : ∀ p ∈ s.ps, p.2 ≠ _ := fun p m e => by have := b p m (e ▸ r.1); rw [e, r.2.2] at this; cases this
    refine ⟨I.low, forall_mem_cons.2 ⟨⟨by dsimp only; omega, r.2.1⟩, I.cap⟩, I.ord, subset_cons_of_subset _ I.sub, I.nd, fun p m q n e => ?_⟩
    rcases mem_cons.1 m with rfl | m <;> rcases mem_cons.1 n with rfl | n
    · rfl
    · exact absurd e.symm (f q n)
    · exact absurd e (f p m)
    · exact I.inj p m q n e
  | settle a b => exact ⟨fun m z l => if k : m ≤ s.F then I.low m z k else b m (by omega) l, fun p m => ⟨(I.cap p m).1, by have := (I.cap p m).2; dsimp only; omega⟩, I.ord, I.sub, I.nd, I.inj⟩
  | kill a b => exact ⟨I.low, fun p m => I.cap p (a m), I.ord, b, I.nd, fun p m q n => I.inj p (a m) q (a n)⟩
  | @ext k old new e l n u d =>
    refine ⟨fun m z y => nums_pre mo.2 (I.low m z y), I.cap, fun a b r q p i m z y => ?_, fun p m => ?_, d, I.inj⟩
    · rcases append_eq_append_iff.1 q with ⟨w, rfl, v⟩ | ⟨w, rfl, v⟩
      · have := (I.cap p (u (mem_flatten.2 ⟨b, by simp [v], i⟩))).2
        exact nums_pre ((firm_k e l).trans (prefix_append _ _)) (I.low m z (by omega))
      · cases w with
        | nil => have := (I.cap p (u (mem_flatten.2 ⟨b, by rw [show new = b :: r from v.symm]; exact mem_cons_self, i⟩))).2
                 exact nums_pre (by simpa using firm_k e l) (I.low m z (by omega))
        | cons x w => obtain ⟨rfl, -⟩ := cons.inj v; exact I.ord a b (w ++ old) (by simp [e]) p i m z y
    · rw [flatten_append] at m; exact (mem_append.1 m).elim (fun m => I.sub (by rw [e, flatten_append]; exact mem_append_left _ m)) (u ·)
theorem Inv.run (I : Inv g fin s) (h : Run g fin s t) : Inv g fin t := by induction h with | nil => exact I | snoc _ m i => exact i.step m
/-- the channel's start: any chain without its numbers -/
theorem Inv.init {c : List Bl} (e : c.flatten = []) : Inv g fin ⟨c, 0, []⟩ :=
  ⟨fun _ a b => by dsimp only at b; omega, nofun, fun a b r q p i => by have : p ∈ c.flatten := mem_flatten.2 ⟨b, by simp [show c = _ from q], i⟩; simp [e] at this,
    by simp [e], by simp [e], nofun⟩
/-- no tag twice on a chain -/
theorem Inv.once (I : Inv g fin s) : (nums s.c).Nodup := pairwise_map.2 (I.nd.imp_of_mem fun a b n e => n (I.inj _ (I.sub a) _ (I.sub b) e))
variable {W : Type} {N : Nat} {Good : Ep W → Nat → Got W → Prop}
/-- a table shows exactly the numbers of its blocks (complete tables; only holders of the key make rows that open to a leaf) -/
def Shows (Good : Ep W → Nat → Got W → Prop) (ts : List (Ep W × List Bl)) : Prop := ∀ y ∈ ts, ∀ j, (∃ x, Good y.1 j x) ↔ j ∈ nums y.2
theorem rule_of : ∀ (ts : List (Ep W × List Bl)) (pre : List Bl) (D : Nat → Prop), Shows Good ts → Ord g (pre ++ ts.flatMap (·.2)) →
    (∀ j ∈ nums (ts.flatMap (·.2)), j ≠ 0 ∧ j + 2 * g ≤ N) → (∀ m ∈ nums pre, D m) → Rule g N Good D (ts.map (·.1))
  | [], _, _, _, _, _, _ => trivial
  | y :: ts, pre, D, S, O, B, d => by
    rw [flatMap_cons] at O B; rw [nums_app] at B; have s := S y mem_cons_self
    refine ⟨fun j x u => ?_, rule_of ts (pre ++ y.2) _ (fun z m => S z (mem_cons_of_mem _ m)) (by rwa [append_assoc]) (fun j m => B j (mem_append_right _ m)) fun m k => ?_⟩
    · have a := (s j).1 ⟨x, u⟩
      refine ⟨B j (mem_append_left _ a), fun m z l => ?_⟩
      obtain ⟨p, a1, rfl⟩ := mem_map.1 a; obtain ⟨b, a2, i⟩ := mem_flatten.1 a1; obtain ⟨v, w, e⟩ := append_of_mem a2
      have := O (pre ++ v) b (w ++ ts.flatMap (·.2)) (by simp [e]) p i m z l
      rw [nums_app] at this
      exact (mem_append.1 this).imp (d m) fun k => (s m).2 (nums_pre ⟨_, e.symm⟩ k)
    · rw [nums_app] at k; exact (mem_append.1 k).imp (d m) (s m).2
/-- the rule on every reachable chain, for tables from any point r at or below the point h that the reader has done -/
theorem Inv.rule (I : Inv g fin s) (nb : s.F + 3 * g ≤ N) {ts r h} (S : Shows Good ts) (e : ts.flatMap (·.2) = s.c.drop r) (l : r ≤ h) :
    Rule g N Good (· ∈ nums (s.c.take h)) (ts.map (·.1)) :=
  rule_of ts (s.c.take r) _ S (by rw [e, take_append_drop]; exact I.ord) (fun j m => by
    rw [e] at m; obtain ⟨p, a, rfl⟩ := mem_map.1 m; obtain ⟨b, a, i⟩ := mem_flatten.1 a
    have := I.cap p (I.sub (mem_flatten.2 ⟨b, mem_of_mem_drop a, i⟩)); omega) fun m k => nums_pre (take_prefix_take_left l) k
/-- the step. The reader's counter n was met on the chain of u (or is 0), it last held the chain of v and had found what lies below h there;
    now the chain is t's. h: the fork point, or a post's last = length - fin (firm_kept). -/
theorem Inv.stepAt {u v : Sn} (I : Inv g fin u) (a : Run g fin u v) (b : Run g fin v t) (nb : t.F + 3 * g ≤ N) {n h} (seen : n = 0 ∨ n ∈ nums u.c)
    (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h) (done : ∀ m ∈ nums (v.c.take h), m ≤ n) : Step g N (· ∈ nums (t.c.take h)) n := by
  have c : n ≤ u.F + g := seen.elim (by omega) fun m => by obtain ⟨p, m1, rfl⟩ := mem_map.1 m; exact (I.cap p (I.sub m1)).2
  have := a.mono.1; have := b.mono.1; rw [same]
  exact ⟨done, fun m z l => nums_pre (take_prefix_take_left lo) ((I.run a).low m z (by omega)), by omega⟩
theorem firm_kept (b : Run g fin s t) : t.c.take (s.c.length - fin) = s.c.take (s.c.length - fin) := by
  have := prefix_iff_eq_take.1 (b.mono.2.trans (take_prefix _ _)); simpa [Sn.firm] using this.symm
/-- every entry mined at or above h is found by sync (At, Good: ctrI) -/
theorem intact_finds [DecidableEq W] {o : Ops W} {P X au vr ga on At} (C : Ctr o P X au vr ga on At g N Good) {c0 u v} (z : flatten c0 = []) (r0 : Run g fin ⟨c0, 0, []⟩ u)
    (a : Run g fin u v) (b : Run g fin v t) (nb : t.F + 3 * g ≤ N) {n h r ts st} (seen : n = 0 ∨ n ∈ nums u.c) (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h)
    (done : ∀ m ∈ nums (v.c.take h), m ≤ n) (S : Shows Good ts) (e : ts.flatMap (·.2) = t.c.drop r) (l : r ≤ h) (A : At st.1 n)
    {y i x} (m : y ∈ ts) (G : Good y.1 i x) (up : i ∈ nums (t.c.drop h)) : x ∈ (sync o P X ga au vr on (ts.map (·.1)) st).2 := by
  have I := (Inv.init z).run r0; have J := (I.run a).run b; have R := J.rule nb S e l; have O := J.once
  obtain ⟨p, q, rfl⟩ := append_of_mem m
  rw [map_append, map_cons] at R ⊢
  refine C.sync A (I.stepAt a b nb seen lo same done) R G (fun k => ?_) fun w k0 x' G' => ?_
  · rw [← take_append_drop h t.c, nums_app] at O; exact (nodup_append.1 O).2.2 _ k _ up rfl
  · obtain ⟨w, k, rfl⟩ := mem_map.1 k0
    rw [← take_append_drop r t.c, ← e, flatMap_append, flatMap_cons, nums_app, nums_app, nums_app] at O
    obtain ⟨f, k1, rfl⟩ := mem_map.1 ((S w (mem_append_left _ k) i).1 ⟨x', G'⟩); obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1
    exact (nodup_append.1 (nodup_append.1 O).2.1).2.2 _ (mem_map.2 ⟨f, mem_flatten.2 ⟨bl, mem_flatMap.2 ⟨w, k, k2⟩, k3⟩, rfl⟩) _ (mem_append_left _ ((S y m _).1 ⟨x, G⟩)) rfl
theorem Ctr.after [DecidableEq W] {o : Ops W} {P X au vr ga on At} (C : Ctr o P X au vr ga on At g N Good) : ∀ {es s n D}, At s.1 n → Step g N D n → Rule g N Good D es →
    ∃ m, At (PaymentProtocol.sync o P X ga au vr on es s).1 m ∧ (m = n ∨ ∃ r ∈ es, ∃ x, Good r m x) ∧ ∀ j, (D j ∨ ∃ r ∈ es, ∃ x, Good r j x) → j ≤ m
  | [], _, n, _, h, S, _ => ⟨n, h, .inl rfl, fun j k => k.elim (S.1 j) nofun⟩
  | r :: es, s, n, _, h, S, R => by
    obtain ⟨m, a, S', -⟩ := C.epoch (Nat.le_succ_of_le (Ep.le _)) h S R
    obtain ⟨m', a', -, c, -⟩ := C.run (fun j x u => (R.1 j x u).1.2) (r.fu + 1) s n h S.2.2
    cases C.fn a a'
    obtain ⟨k, b, d, e⟩ := Ctr.after C (es := es) a S' R.2
    refine ⟨k, b, d.elim (fun t => t ▸ c.imp_right (⟨r, mem_cons_self, ·⟩)) fun ⟨w, u, v⟩ => .inr ⟨w, mem_cons_of_mem _ u, v⟩, fun j q => e j ?_⟩
    rcases q with q | ⟨w, u, v⟩; exact .inl (.inl q)
    rcases mem_cons.1 u with rfl | u; exact .inl (.inr v); exact .inr ⟨w, u, v⟩
/-- the reader's premises (seen, done) hold again after the sync, on the new chain -/
theorem intact_again [DecidableEq W] {o : Ops W} {P X au vr ga on At} (C : Ctr o P X au vr ga on At g N Good) {u v} (I : Inv g fin u)
    (a : Run g fin u v) (b : Run g fin v t) (nb : t.F + 3 * g ≤ N) {n h r ts st} (seen : n = 0 ∨ n ∈ nums u.c) (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h)
    (done : ∀ m ∈ nums (v.c.take h), m ≤ n) (S : Shows Good ts) (e : ts.flatMap (·.2) = t.c.drop r) (l : r ≤ h) (A : At st.1 n) :
    ∃ m, At (sync o P X ga au vr on (ts.map (·.1)) st).1 m ∧ (m = n ∨ m ∈ nums t.c) ∧ ∀ j ∈ nums t.c, j ≤ m := by
  obtain ⟨m, p, q, w⟩ := C.after A (I.stepAt a b nb seen lo same done) (((I.run a).run b).rule nb S e l)
  have k j : (∃ y ∈ ts.map (·.1), ∃ x, Good y j x) ↔ j ∈ nums (t.c.drop r) := by
    rw [← e]; constructor
    · rintro ⟨_, m0, x⟩; obtain ⟨y, m1, rfl⟩ := mem_map.1 m0; obtain ⟨f, k1, e1⟩ := mem_map.1 ((S y m1 j).1 x); obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1
      exact mem_map.2 ⟨f, mem_flatten.2 ⟨bl, mem_flatMap.2 ⟨y, m1, k2⟩, k3⟩, e1⟩
    · intro m0; obtain ⟨f, k1, e1⟩ := mem_map.1 m0; obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1; obtain ⟨y, m1, k4⟩ := mem_flatMap.1 k2
      exact ⟨_, mem_map_of_mem m1, (S y m1 j).2 (mem_map.2 ⟨f, mem_flatten.2 ⟨bl, k4, k3⟩, e1⟩)⟩
  have sp : nums t.c = nums (t.c.take r) ++ nums (t.c.drop r) := by rw [← nums_app, take_append_drop]
  exact ⟨m, p, q.imp_right fun x => sp ▸ mem_append_right _ ((k m).1 x), fun j x => w j ((mem_append.1 (sp ▸ x)).imp (nums_pre (take_prefix_take_left l) ·) (k j).2)⟩
/-- the machine runs: two draws, mined out of order after a reorg, settled -/
example : Run 2 1 ⟨[], 0, []⟩ ⟨[[(1, 2)], [(0, 1)], []], 2, [(1, 2), (0, 1)]⟩ :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.draw (busy := fun _ => false) (id := 0) (i := 1) rfl nofun)) (.draw (busy := (· == 1)) (id := 1) (i := 2) rfl (by decide)))
    (.ext (k := []) (old := []) (new := [[(0, 1)]]) rfl (by decide) (by decide) (by decide) (by decide)))
    (.ext (k := []) (old := [[(0, 1)]]) (new := [[(1, 2)], [(0, 1)], []]) rfl (by decide) (by decide) (by decide) (by decide)))
    (.settle (F := 2) (by decide) fun m a b => by dsimp only at a; obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
                                                  all_goals decide)
/-- The plans that the reader misses, modeled on numbers alone with one table per block. old lists the numbers met before; their rows are repeats, and are read. -/
def missed (g : Nat) : Nat → List Nat → List Bl → Bl
  | _, _, [] => [] | n, old, b :: c => b.filter (fun p => !(win g n).contains p.2 && !old.contains p.2) ++ missed g (((b.map (·.2)).filter (win g n).contains).foldl max n) (old ++ b.map (·.2)) c
#print axioms intact_finds
#print axioms intact_again
#print axioms Inv.once
#print axioms firm_kept
end LedgerRules.ChainCircuits.PaymentProtocol
