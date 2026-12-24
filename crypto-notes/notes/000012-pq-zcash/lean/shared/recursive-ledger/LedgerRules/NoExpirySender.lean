import LedgerRules.IntactSenderRule
/-! The INTACT sender with no expiry. The network may mine any approval ever given, at any time, if no input is spent twice. One channel; plans of other channels carry number 0. -/
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List
/-- txid, the user's act, number, grounds (notes or a lane id) -/
structure Pl where (id act num : Nat) (ins : List Nat) deriving DecidableEq
/-- best chain, oldest first; final prefix; every approval (ghost); the disk: kept plans and acts closed as paid -/
structure Sx where (c : List (List Pl)) (F : Nat) (all bk : List Pl) (paid : List Nat)
def Pl.meets (p : Pl) (ins : List Nat) : Bool := p.ins.any ins.contains
def Sx.firm (s : Sx) (fin : Nat) : List Pl := (s.c.take (s.c.length - fin)).flatten
/-- dead: another plan spent one of its inputs, and that is final -/
def Sx.dead (s : Sx) (fin : Nat) (p : Pl) : Bool := (s.firm fin).any fun q => q != p && q.meets p.ins
/-- a number is busy if a kept plan holds it that these inputs do not meet -/
def Sx.busy (s : Sx) (ins : List Nat) (i : Nat) : Bool := s.bk.any fun q => q.num == i && !q.meets ins
/-- the number of a plan met, if all its holders are met; else the least free one -/
def Sx.pick (s : Sx) (g : Nat) (ins : List Nat) : Option Nat := ((s.bk.map (·.num)).find? fun i => s.F < i && !s.busy ins i) <|> next g s.F (s.busy ins)
def spent (c : List (List Pl)) : List Nat := c.flatten.flatMap (·.ins)
inductive Mx (g fin : Nat) : Sx → Sx → Prop
  | draw {s p} : p.ins ≠ [] → (p.num = 0 ∨ s.F < p.num ∧ p.num ≤ s.F + g ∧ s.busy p.ins p.num = false) → p.act ∉ s.paid → (∀ q ∈ s.bk, q.act = p.act → q.meets p.ins = true) →
      Mx g fin s { s with all := p :: s.all, bk := p :: s.bk }
  | settle {s F} : s.F ≤ F → (∀ m, s.F < m → m ≤ F → ∃ p ∈ s.firm fin, p.num = m) → Mx g fin s { s with F }
  | kill {s bk paid} : bk ⊆ s.bk → s.paid ⊆ paid → (∀ a ∈ paid, a ∈ s.paid ∨ ∃ q ∈ s.firm fin, q.act = a) →
      (∀ q ∈ s.bk, q ∈ bk ∨ s.dead fin q = true ∨ q ∈ s.firm fin ∧ q.num ≤ s.F ∧ q.act ∈ paid) → Mx g fin s { s with bk, paid }
  | ext {s k old new} : s.c = k ++ old → old.length ≤ fin → old.length ≤ new.length → new.flatten ⊆ s.all → (spent (k ++ new)).Nodup → Mx g fin s { s with c := k ++ new }
inductive Rx (g fin : Nat) (s : Sx) : Sx → Prop
  | nil : Rx g fin s s
  | snoc {t u} : Rx g fin s t → Mx g fin t u → Rx g fin s u
/-- what the channel's reader sees -/
def blk (b : List Pl) : Bl := (b.filter (·.num != 0)).map fun p => (p.id, p.num)
def Sx.see (s : Sx) : Sn := ⟨s.c.map blk, s.F, (s.c.map blk).flatten⟩
structure Ix (g fin : Nat) (s : Sx) : Prop where
  low : ∀ m, m ≠ 0 → m ≤ s.F → ∃ p ∈ s.firm fin, p.num = m
  cap : ∀ p ∈ s.all, p.ins ≠ [] ∧ p.num ≤ s.F + g
  ord : ∀ a b r, s.c = a ++ b :: r → ∀ p ∈ b, ∀ m, m ≠ 0 → m + g ≤ p.num → ∃ q ∈ a.flatten, q.num = m
  sub : s.c.flatten ⊆ s.all ∧ s.bk ⊆ s.all
  val : (spent s.c).Nodup
  disk : ∀ p ∈ s.all, p ∈ s.bk ∨ s.dead fin p = true ∨ p ∈ s.firm fin ∧ p.num ≤ s.F ∧ p.act ∈ s.paid
  pair : ∀ p ∈ s.all, ∀ q ∈ s.all, p.num = q.num ∧ p.num ≠ 0 ∨ p.act = q.act → p = q ∨ p.meets q.ins = true ∨ s.dead fin p = true ∨ s.dead fin q = true
  paid : ∀ a ∈ s.paid, ∃ q ∈ s.firm fin, q.act = a
variable {g fin : Nat} {s t : Sx} {p q : Pl}
theorem meets_iff {l} : p.meets l = true ↔ ∃ x ∈ p.ins, x ∈ l := by simp [Pl.meets]
theorem meets_symm (h : p.meets q.ins = true) : q.meets p.ins = true := let ⟨x, a, b⟩ := meets_iff.1 h; meets_iff.2 ⟨x, b, a⟩
theorem flat_pre {α} {a b : List (List α)} (h : a <+: b) : a.flatten ⊆ b.flatten := by obtain ⟨r, rfl⟩ := h; rw [flatten_append]; exact subset_append_left _ _
theorem take_k {α} {c k old : List α} (e : c = k ++ old) (l : old.length ≤ fin) : c.take (c.length - fin) <+: k := by
  rw [e, take_append_of_le_length (by simp; omega)]; exact take_prefix _ _
theorem Mx.mono (h : Mx g fin s t) : s.F ≤ t.F ∧ s.c.take (s.c.length - fin) <+: t.c.take (t.c.length - fin) := by
  cases h with
  | draw | kill => exact ⟨Nat.le_refl _, prefix_rfl⟩
  | settle a => exact ⟨a, prefix_rfl⟩
  | ext e l n => exact ⟨Nat.le_refl _, prefix_take_iff.2 ⟨(take_k e l).trans (prefix_append _ _), by simp [e]; omega⟩⟩
theorem Rx.mono (h : Rx g fin s t) : s.F ≤ t.F ∧ s.c.take (s.c.length - fin) <+: t.c.take (t.c.length - fin) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, prefix_rfl⟩
  | snoc _ m i => exact ⟨Nat.le_trans i.1 m.mono.1, i.2.trans m.mono.2⟩
theorem dead_mono (h : s.firm fin ⊆ t.firm fin) (d : s.dead fin p = true) : t.dead fin p = true := let ⟨q, a, b⟩ := any_eq_true.1 d; any_eq_true.2 ⟨q, h a, b⟩
theorem Ix.pick (I : Ix g fin s) {ins i} (h : s.pick g ins = some i) : s.F < i ∧ i ≤ s.F + g ∧ s.busy ins i = false := by
  unfold Sx.pick at h
  cases e : find? _ _ <;> rw [e] at h
  · exact next_rule h
  · cases h
    obtain ⟨q, m, rfl⟩ := mem_map.1 (mem_of_find?_eq_some e)
    have := find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨this.1, (I.cap q (I.sub.2 m)).2, this.2⟩
theorem Ix.step (I : Ix g fin s) (h : Mx g fin s t) : Ix g fin t := by
  have mo : s.firm fin ⊆ t.firm fin := flat_pre h.mono.2
  cases h with
  | @draw p a b c d =>
    have f : ∀ q ∈ s.all, q.num = p.num ∧ p.num ≠ 0 ∨ q.act = p.act → q.meets p.ins = true ∨ s.dead fin q = true := fun q m e => by
      obtain k | k | ⟨_, k, u⟩ := I.disk q m
      · exact .inl (e.elim (fun e => by simpa [e.1] using any_eq_false.1 (b.resolve_left e.2).2.2 q k) (d q k))
      · exact .inr k
      · exact (e.elim (fun e => by have := (b.resolve_left e.2).1; omega) fun e => c (e ▸ u)).elim
    refine ⟨I.low, forall_mem_cons.2 ⟨⟨a, b.elim (by dsimp only; omega) (·.2.1)⟩, I.cap⟩, I.ord, ⟨subset_cons_of_subset _ I.sub.1, cons_subset_cons _ I.sub.2⟩, I.val,
      forall_mem_cons.2 ⟨.inl (.head _), fun q m => (I.disk q m).imp_left (.tail _)⟩, fun x m y n e => ?_, I.paid⟩
    rcases mem_cons.1 m with rfl | m1 <;> rcases mem_cons.1 n with rfl | n1
    · exact .inl rfl
    · exact .inr ((f y n1 (e.imp (·.imp_left .symm) .symm)).imp meets_symm .inr)
    · exact .inr ((f x m1 (e.imp_left fun ⟨a, b⟩ => ⟨a, a ▸ b⟩)).imp_right .inl)
    · exact I.pair x m1 y n1 e
  | settle a b => exact ⟨fun m z l => if k : m ≤ s.F then I.low m z k else b m (by omega) l, fun p m => (I.cap p m).imp_right (by dsimp only; omega), I.ord, I.sub, I.val,
      fun p m => (I.disk p m).imp_right (·.imp_right (·.imp_right (·.imp_left (Nat.le_trans · a)))), I.pair, I.paid⟩
  | kill a b c d => exact ⟨I.low, I.cap, I.ord, ⟨I.sub.1, a.trans I.sub.2⟩, I.val, fun p m => (I.disk p m).elim (d p) fun k => .inr (k.imp_right (·.imp_right (·.imp_right (b ·)))), I.pair,
      fun x m => (c x m).elim (I.paid x) id⟩
  | @ext k old new e l n u d =>
    have lo {x m} (i : x ∈ new.flatten) (z : m ≠ 0) (y : m + g ≤ x.num) : ∃ q ∈ k.flatten, q.num = m :=
      (I.low m z (by have := (I.cap x (u i)).2; omega)).imp fun _ v => ⟨flat_pre (take_k e l) v.1, v.2⟩
    refine ⟨fun m z y => (I.low m z y).imp fun _ v => ⟨mo v.1, v.2⟩, I.cap, fun a b r q x i m z y => ?_, ⟨fun x m => ?_, I.sub.2⟩, d, fun x m => (I.disk x m).imp_right (·.imp (dead_mono mo) (·.imp_left (mo ·))),
      fun x m y n e => (I.pair x m y n e).imp_right (·.imp_right (·.imp (dead_mono mo) (dead_mono mo))), fun x m => (I.paid x m).imp fun _ v => ⟨mo v.1, v.2⟩⟩
    · rcases append_eq_append_iff.1 q with ⟨w, rfl, v⟩ | ⟨w, rfl, v⟩
      · exact (lo (mem_flatten.2 ⟨b, by simp [v], i⟩) z y).imp fun _ v => ⟨flat_pre (prefix_append _ _) v.1, v.2⟩
      · cases w with
        | nil => simpa using lo (mem_flatten.2 ⟨b, by rw [show new = b :: r from v.symm]; exact .head _, i⟩) z y
        | cons _ w => obtain ⟨rfl, -⟩ := cons.inj v; exact I.ord a b (w ++ old) (by simp [e]) x i m z y
    · rw [flatten_append] at m; exact (mem_append.1 m).elim (fun m => I.sub.1 (by rw [e, flatten_append]; exact mem_append_left _ m)) (u ·)
theorem Ix.run (I : Ix g fin s) (h : Rx g fin s t) : Ix g fin t := by induction h with | nil => exact I | snoc _ m i => exact i.step m
theorem Ix.init {c} (e : flatten c = []) : Ix g fin ⟨c, 0, [], [], []⟩ :=
  ⟨fun _ a b => by dsimp only at b; omega, nofun, fun a b r q p i => by have : p ∈ c.flatten := mem_flatten.2 ⟨b, by simp [show c = _ from q], i⟩; simp [e] at this,
    by simp [e], by simp [spent, e], nofun, nofun, nofun⟩
theorem apart {c} (v : (spent c).Nodup) : c.flatten.Pairwise fun p q => p.meets q.ins = false :=
  (pairwise_flatMap.1 v).2.imp fun h => Bool.eq_false_iff.2 fun m => let ⟨x, a, b⟩ := meets_iff.1 m; h x a x b rfl
theorem pw_or {α} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (m : a ∈ l) (n : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction h with
  | nil => cases m
  | cons t _ i => exact (mem_cons.1 m).elim (fun e => (mem_cons.1 n).imp (e.trans ·.symm) fun n => .inl (e ▸ t b n)) fun m => (mem_cons.1 n).elim (fun e => .inr (.inr (e ▸ t a m))) (i m)
theorem one_of {c} (v : (spent c).Nodup) (a : p ∈ c.flatten) (b : q ∈ c.flatten) (m : p.meets q.ins = true) : p = q :=
  (pw_or (apart v) a b).resolve_right (·.elim (by rw [m]; nofun) (by rw [meets_symm m]; nofun))
theorem Ix.out (I : Ix g fin s) (d : s.dead fin p = true) : p ∉ s.c.flatten := fun m =>
  let ⟨_, a, b⟩ := any_eq_true.1 d; bne_iff_ne.1 (Bool.and_eq_true_iff.1 b).1 (one_of I.val (flat_pre (take_prefix _ _) a) m (Bool.and_eq_true_iff.1 b).2)
/-- SHOW: a plan called dead is on no later chain; an act closed as paid has a plan on every later chain -/
theorem Ix.shown (I : Ix g fin s) (h : Rx g fin s t) : (∀ p, s.dead fin p = true → p ∉ t.c.flatten) ∧ ∀ a ∈ s.paid, ∃ q ∈ t.c.flatten, q.act = a :=
  ⟨fun _ d => (I.run h).out (dead_mono (flat_pre h.mono.2) d), fun a m => (I.paid a m).imp fun _ v => ⟨flat_pre (h.mono.2.trans (take_prefix _ _)) v.1, v.2⟩⟩
/-- ONCE: no act and no number twice on a chain -/
theorem Ix.once (I : Ix g fin s) : s.c.flatten.Pairwise fun p q => p.act ≠ q.act ∧ (p.num = q.num → p.num = 0) := (apart I.val).imp_of_mem fun {p q} a b n => by
  have k (e : p.num = q.num ∧ p.num ≠ 0 ∨ p.act = q.act) : False := by
    obtain rfl | m | d | d := I.pair p (I.sub.1 a) q (I.sub.1 b) e
    · obtain ⟨x, m⟩ := exists_mem_of_ne_nil _ (I.cap p (I.sub.1 a)).1; rw [meets_iff.2 ⟨x, m, m⟩] at n; cases n
    · rw [m] at n; cases n
    · exact I.out d a
    · exact I.out d b
  exact ⟨fun e => k (.inr e), fun e => Classical.not_not.1 fun z => k (.inl ⟨e, z⟩)⟩
theorem blk_flat (c) : (map blk c).flatten = blk c.flatten := by induction c <;> simp_all [blk]
theorem mem_see {c m} : m ∈ nums (map blk c) ↔ m ≠ 0 ∧ ∃ p ∈ c.flatten, p.num = m := by
  rw [nums, blk_flat]; simp only [blk, map_map, mem_map, mem_filter, bne_iff_ne, Function.comp_def]
  exact ⟨fun ⟨p, a, e⟩ => ⟨e ▸ a.2, p, a.1, e⟩, fun ⟨z, p, a, e⟩ => ⟨p, ⟨a, e ▸ z⟩, e⟩⟩
theorem Ix.see (I : Ix g fin s) : Inv g fin s.see := by
  have nd : (nums s.see.c).Nodup := by
    rw [nums, Sx.see, blk_flat, blk, map_map]; exact pairwise_map.2 ((I.once.filter _).imp_of_mem fun a _ h e => bne_iff_ne.1 (mem_filter.1 a).2 (h.2 e))
  refine ⟨fun m z l => ?_, fun p m => ?_, fun a b r e p i m z l => ?_, Subset.refl _, (pairwise_map.1 nd).imp fun n e => n (congrArg _ e),
    fun p m q n e => (pw_or (pairwise_map.1 nd) m n).resolve_right (·.elim (· e) (· e.symm))⟩
  · rw [Sn.firm, Sx.see, length_map, ← map_take]; exact mem_see.2 ⟨z, I.low m z l⟩
  · obtain ⟨z, q, u, e⟩ := mem_see.1 (mem_map_of_mem (f := (·.2)) m); exact ⟨z, e ▸ (I.cap q (I.sub.1 u)).2⟩
  · obtain ⟨a, _, e1, rfl, u⟩ := map_eq_append_iff.1 e; obtain ⟨b, r1, rfl, rfl, -⟩ := map_eq_cons_iff.1 u
    obtain ⟨p, i1, rfl⟩ := mem_map.1 i; exact mem_see.2 ⟨z, I.ord a b r1 e1 p (mem_filter.1 i1).1 m z l⟩
/-- all that the reader theorems use of three moments -/
structure Tri (g fin : Nat) (a b c : Sn) : Prop where (u : Inv g fin a) (v : Inv g fin b) (t : Inv g fin c) (le : a.F ≤ b.F ∧ b.F ≤ c.F)
theorem Ix.tri {u} (I : Ix g fin u) (a : Rx g fin u s) (b : Rx g fin s t) : Tri g fin u.see s.see t.see := ⟨I.see, (I.run a).see, ((I.run a).run b).see, a.mono.1, b.mono.1⟩
theorem Rx.kept (b : Rx g fin s t) : t.see.c.take (s.see.c.length - fin) = s.see.c.take (s.see.c.length - fin) := by
  have := prefix_iff_eq_take.1 (b.mono.2.trans (take_prefix _ _))
  simp only [Sx.see, length_map, ← map_take]; simpa using congrArg (map blk) this.symm
section
variable {W : Type} {N : Nat} {Good : Ep W → Nat → Got W → Prop}
theorem Tri.stepAt {u v t : Sn} (T : Tri g fin u v t) (nb : t.F + 3 * g ≤ N) {n h} (seen : n = 0 ∨ n ∈ nums u.c)
    (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h) (done : ∀ m ∈ nums (v.c.take h), m ≤ n) : Step g N (· ∈ nums (t.c.take h)) n := by
  have c : n ≤ u.F + g := seen.elim (by omega) fun m => by obtain ⟨p, m1, rfl⟩ := mem_map.1 m; exact (T.u.cap p (T.u.sub m1)).2
  have := T.le; rw [same]
  exact ⟨done, fun m z l => nums_pre (take_prefix_take_left lo) (T.v.low m z (by omega)), by omega⟩
theorem Tri.finds [DecidableEq W] {o : Ops W} {P X au vr ga on At} (C : Ctr o P X au vr ga on At g N Good) {u v t : Sn}
    (T : Tri g fin u v t) (nb : t.F + 3 * g ≤ N) {n h r ts st} (seen : n = 0 ∨ n ∈ nums u.c) (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h)
    (done : ∀ m ∈ nums (v.c.take h), m ≤ n) (S : Shows Good ts) (e : ts.flatMap (·.2) = t.c.drop r) (l : r ≤ h) (A : At st.1 n)
    {y i x} (m : y ∈ ts) (G : Good y.1 i x) (up : i ∈ nums (t.c.drop h)) : x ∈ (sync o P X ga au vr on (ts.map (·.1)) st).2 := by
  have J := T.t; have R := J.rule nb S e l; have O := J.once
  obtain ⟨p, q, rfl⟩ := append_of_mem m
  rw [map_append, map_cons] at R ⊢
  refine C.sync A (T.stepAt nb seen lo same done) R G (fun k => ?_) fun w k0 x' G' => ?_
  · rw [← take_append_drop h t.c, nums_app] at O; exact (nodup_append.1 O).2.2 _ k _ up rfl
  · obtain ⟨w, k, rfl⟩ := mem_map.1 k0
    rw [← take_append_drop r t.c, ← e, flatMap_append, flatMap_cons, nums_app, nums_app, nums_app] at O
    obtain ⟨f, k1, rfl⟩ := mem_map.1 ((S w (mem_append_left _ k) i).1 ⟨x', G'⟩); obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1
    exact (nodup_append.1 (nodup_append.1 O).2.1).2.2 _ (mem_map.2 ⟨f, mem_flatten.2 ⟨bl, mem_flatMap.2 ⟨w, k, k2⟩, k3⟩, rfl⟩) _ (mem_append_left _ ((S y m _).1 ⟨x, G⟩)) rfl
theorem Tri.again [DecidableEq W] {o : Ops W} {P X au vr ga on At} (C : Ctr o P X au vr ga on At g N Good) {u v t : Sn}
    (T : Tri g fin u v t) (nb : t.F + 3 * g ≤ N) {n h r ts st} (seen : n = 0 ∨ n ∈ nums u.c) (lo : v.c.length - fin ≤ h) (same : t.c.take h = v.c.take h)
    (done : ∀ m ∈ nums (v.c.take h), m ≤ n) (S : Shows Good ts) (e : ts.flatMap (·.2) = t.c.drop r) (l : r ≤ h) (A : At st.1 n) :
    ∃ m, At (sync o P X ga au vr on (ts.map (·.1)) st).1 m ∧ (m = n ∨ m ∈ nums t.c) ∧ ∀ j ∈ nums t.c, j ≤ m := by
  obtain ⟨m, p, q, w⟩ := C.after A (T.stepAt nb seen lo same done) (T.t.rule nb S e l)
  have k j : (∃ y ∈ ts.map (·.1), ∃ x, Good y j x) ↔ j ∈ nums (t.c.drop r) := by
    rw [← e]; constructor
    · rintro ⟨_, m0, x⟩; obtain ⟨y, m1, rfl⟩ := mem_map.1 m0; obtain ⟨f, k1, e1⟩ := mem_map.1 ((S y m1 j).1 x); obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1
      exact mem_map.2 ⟨f, mem_flatten.2 ⟨bl, mem_flatMap.2 ⟨y, m1, k2⟩, k3⟩, e1⟩
    · intro m0; obtain ⟨f, k1, e1⟩ := mem_map.1 m0; obtain ⟨bl, k2, k3⟩ := mem_flatten.1 k1; obtain ⟨y, m1, k4⟩ := mem_flatMap.1 k2
      exact ⟨_, mem_map_of_mem m1, (S y m1 j).2 (mem_map.2 ⟨f, mem_flatten.2 ⟨bl, k4, k3⟩, e1⟩)⟩
  have sp : nums t.c = nums (t.c.take r) ++ nums (t.c.drop r) := by rw [← nums_app, take_append_drop]
  exact ⟨m, p, q.imp_right fun x => sp ▸ mem_append_right _ ((k m).1 x), fun j x => w j ((mem_append.1 (sp ▸ x)).imp (nums_pre (take_prefix_take_left l) ·) (k j).2)⟩
end
/-- LIVE, resend: a kept plan whose inputs are unspent can be mined in the next block -/
theorem Ix.resend (I : Ix g fin s) (m : p ∈ s.all) (n : p.ins.Nodup) (u : ∀ x ∈ p.ins, x ∉ spent s.c) : Mx g fin s { s with c := s.c ++ [[p]] } :=
  .ext (old := []) (append_nil _).symm (Nat.zero_le _) (Nat.zero_le _) (by simpa using m) (by
    simp only [spent, flatten_append, flatMap_append, flatten_cons, flatten_nil, append_nil, flatMap_singleton]; exact nodup_append.2 ⟨I.val, n, fun a b c d e => u c d (e ▸ b)⟩)
/-- after fin quiet blocks a plan is mined, dead, or has all its inputs -/
theorem quiet (z : s.c.flatten ⊆ s.firm fin) : p ∈ s.c.flatten ∨ s.dead fin p = true ∨ ∀ x ∈ p.ins, x ∉ spent s.c :=
  (Classical.em _).imp_right fun n => Classical.or_iff_not_imp_left.2 fun d x m u => let ⟨q, a, b⟩ := mem_flatMap.1 u
    d (any_eq_true.2 ⟨q, z a, Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun e => n (e ▸ a), meets_iff.2 ⟨x, b, m⟩⟩⟩)
theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih => cases l with
    | nil => exact .nil
    | cons a l => rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp, ih _ (h ▸ Nat.lt_succ_of_le (length_filter_le ..)) _ rfl⟩
/-- LIVE, replace: quiet chain, dead plans dropped, F settled, act a on no chain. With a free ground x and one input of each kept plan on F + 1 or of act a, a plan gets a number
    and can be mined at once. It voids the plans that it meets. -/
theorem Ix.replace (I : Ix g fin s) (g0 : 0 < g) (z : s.c.flatten ⊆ s.firm fin) (k : ∀ q ∈ s.bk, s.dead fin q = false) {a x} (id) (f : ∀ q ∈ s.c.flatten, q.num ≠ s.F + 1 ∧ q.act ≠ a) (u : x ∉ spent s.c) :
    let ins := (x :: (s.bk.filter fun q => q.num == s.F + 1 || q.act == a).filterMap (·.ins.head?)).eraseDups
    ∃ i, s.pick g ins = some i ∧ Rx g fin s { s with c := s.c ++ [[⟨id, a, i, ins⟩]], all := ⟨id, a, i, ins⟩ :: s.all, bk := ⟨id, a, i, ins⟩ :: s.bk } := by
  intro ins
  have mt q (m : q ∈ s.bk) (e : q.num = s.F + 1 ∨ q.act = a) : q.meets ins = true := by
    obtain ⟨y, l, v⟩ := exists_cons_of_ne_nil (I.cap q (I.sub.2 m)).1
    exact meets_iff.2 ⟨y, v ▸ .head _, mem_eraseDups.2 (.tail _ (mem_filterMap.2 ⟨q, mem_filter.2 ⟨m, by simpa using e⟩, by rw [v]; rfl⟩))⟩
  obtain ⟨i, e⟩ : ∃ i, s.pick g ins = some i := by
    unfold Sx.pick; cases find? _ _; rotate_left; exact ⟨_, rfl⟩
    exact Option.isSome_iff_exists.1 (find?_isSome.2 ⟨s.F + 1, mem_map.2 ⟨0, mem_range.2 g0, rfl⟩, by simpa [Sx.busy] using fun q m e => mt q m (.inl e)⟩)
  have d : Mx g fin s _ := .draw (p := ⟨id, a, i, ins⟩) (ne_nil_of_mem (mem_eraseDups.2 (.head _))) (.inr (I.pick e))
    (fun m => let ⟨q, b, c⟩ := I.paid a m; (f q (flat_pre (take_prefix _ _) b)).2 c) fun q m e => mt q m (.inr e)
  refine ⟨i, e, .snoc (.snoc .nil d) ((I.step d).resend (.head _) (nodup_eraseDups _) fun y m => ?_)⟩
  rcases mem_cons.1 (mem_eraseDups.1 m) with rfl | m1; exact u
  obtain ⟨q, m, v⟩ := mem_filterMap.1 m1; obtain ⟨m, w⟩ := mem_filter.1 m
  exact (((quiet z).resolve_left fun n => by simp [f q n] at w).resolve_left (by rw [k q m]; nofun)) y (mem_of_mem_head? v)
/-- SWEEP, after the disk is lost. On a quiet chain a plan that spends all unspent grounds, for an act and under a number that the chain does not show, is a move of the intact sender;
    once it is final the disk can be read off the chain. -/
theorem Ix.sweep (I : Ix g fin s) (z : s.c.flatten ⊆ s.firm fin) {F} (f : s.F ≤ F ∧ ∀ m, s.F < m → m ≤ F → ∃ q ∈ s.firm fin, q.num = m) (w : p.ins ≠ [] ∧ F < p.num ∧ p.num ≤ F + g)
    (n : ∀ q ∈ s.c.flatten, q.num ≠ p.num ∧ q.act ≠ p.act) (a : ∀ q ∈ s.all, ∀ x ∈ q.ins, x ∉ spent s.c → x ∈ p.ins) :
    Rx g fin s { s with F, all := p :: s.all, bk := p :: s.bk.filter (!s.dead fin ·) } ∧
    ∀ t : Sx, s.firm fin ⊆ t.firm fin → p ∈ t.firm fin → ∀ q ∈ s.all, q ∈ t.firm fin ∨ t.dead fin q = true := by
  have k q (m : q ∈ s.all) : q ∈ s.c.flatten ∨ s.dead fin q = true ∨ q.meets p.ins = true := (quiet z).imp_right (·.imp_right fun u =>
    let ⟨x, v⟩ := exists_mem_of_ne_nil _ (I.cap q m).1; meets_iff.2 ⟨x, v, a q m x v (u x v)⟩)
  have b q (m : q ∈ s.bk.filter (!s.dead fin ·)) (e : q.num = p.num ∨ q.act = p.act) : q.meets p.ins = true :=
    ((k q (I.sub.2 (mem_filter.1 m).1)).resolve_left fun u => e.elim (n q u).1 (n q u).2).resolve_left (by simpa using (mem_filter.1 m).2)
  refine ⟨.snoc (.snoc (.snoc .nil (.kill (paid := s.paid) (fun _ m => (mem_filter.1 m).1) (Subset.refl _) (fun _ => .inl) fun q m => by cases e : s.dead fin q <;> simp [m, e])) (.settle f.1 f.2))
    (.draw w.1 (.inr ⟨w.2.1, w.2.2, by simpa [Sx.busy] using fun q m d e => b q (mem_filter.2 ⟨m, by simp [d]⟩) (.inl e)⟩)
      (fun m => let ⟨q, u, e⟩ := I.paid _ m; (n q (flat_pre (take_prefix _ _) u)).2 e) fun q m e => b q m (.inr e)), fun t h m q u => ?_⟩
  obtain v | v | v := k q u
  · exact .inl (h (z v))
  · exact .inr (dead_mono h v)
  · exact (Decidable.em (p = q)).imp (fun e : p = q => e ▸ m) fun e => any_eq_true.2 ⟨p, m, Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 e, meets_symm v⟩⟩
end LedgerRules.ChainCircuits.PaymentProtocol
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Ix.sweep
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Ix.once
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Ix.shown
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Ix.tri
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Tri.finds
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Tri.again
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.Ix.replace
