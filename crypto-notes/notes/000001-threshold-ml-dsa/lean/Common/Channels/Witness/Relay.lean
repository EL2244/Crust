import Common.Channels.Statement
import Common.Laws
/-! # An honest coordinator: sums arrive, and a check passes just when the shares sum to zero

The streams and the hash are any fixed functions here, and both parties of a pair read one stream. The last claim is a
control: on two different views the pads need not cancel. -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Suite
variable {Id : Type} [LinearOrder Id] {ρ : Rounds Id} {Γ : Suite ρ} (f : Γ.Input → Γ.Stream)
  (G : ρ.Cx → Id → Γ.Rnd → Γ.Fp × Γ.W)
/-- The primitives as fixed functions. -/
def answers : (y : Γ.Prim) → y.Ans | .stream _ x => f x | .G c j r => G c j r | .key .. => ()
variable {M β : Type} [AddCommGroup M]
/-- The zero-share of party `i`. -/
def pad (read : Γ.Stream → M) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (S : Finset Id) (i : Id) : M :=
  ∑ j ∈ S.erase i, if i < j then read (f (l, i, j, v)) else -read (f (l, j, i, v))

theorem fixed_bind {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw d h ih => show d.bind _ = (d.bind _).bind _; rw [PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x h ih => exact ih _
theorem fixed_map {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V α} {a} (h : fixed g p = .pure a) (k : α → β) :
    fixed g (k <$> p) = .pure (k a) := by
  rw [← bind_pure_comp, fixed_bind, h, PMF.pure_bind]; rfl
theorem fixed_mapM {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : α → Prog Z V β) (v : α → β)
    (h : ∀ a, fixed g (p a) = .pure (v a)) (l : List α) : fixed g (l.mapM p) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
theorem sum_sort (S : Finset Id) (x : Id → M) : ((S.sort (· ≤ ·)).map x).sum = ∑ j ∈ S, x j := by
  rw [((S.sort_perm_toList _).map x).sum_eq, Finset.sum_map_toList]
theorem zeroShare_eq (read : Γ.Stream → M) (l v S i) :
    fixed (answers f G) (zeroShare i read l v S) = .pure (pad f read l v S i) := by
  rw [zeroShare, fixed_map _ (fixed_mapM _ _ (fun j => if i < j then read (f (l, min i j, max i j, v))
    else -read (f (l, min i j, max i j, v))) (fun _ => rfl) _), sum_sort]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  split_ifs with h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right (not_lt.1 h), max_eq_left (not_lt.1 h)]
theorem pads_cancel (read : Γ.Stream → M) (l v) (S : Finset Id) : ∑ i ∈ S, pad f read l v S i = 0 := by
  have e (i) : pad f read l v S i = ∑ j ∈ S, (if i < j then read (f (l, i, j, v)) else 0) -
      ∑ j ∈ S, if j < i then read (f (l, j, i, v)) else 0 := by
    rw [← sum_sub_distrib, pad, ← sum_erase S (a := i) (by simp)]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]
theorem tagged_true (i) (l : Id → Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) :
    fixed (answers f G) (tagged i l v fun j => (f (l j, j, i, v)).2.2) = .pure True := by
  rw [tagged, fixed_map _ (fixed_mapM _ _ (fun j => (f (l j, j, i, v)).2.2) (fun _ => rfl) _)]
  exact congrArg _ (eq_true rfl)

variable (a : ρ.At) (n : ℕ)
/-- **Sums arrive.** If all parties of `S` send on one view, their messages sum to the sum of their values. -/
theorem sums (x : Id → ρ.V) (ha : ∀ i ∈ a.2, ρ.Member i a) : ∃ m : Id → ρ.V, ∑ i ∈ a.2, m i = ∑ i ∈ a.2, x i ∧
    ∀ i ∈ a.2, (fixed (answers f G) (emit i n .none (.init Γ) (.send a (x i)))).map Prod.fst = .pure (.padded (m i)) := by
  refine ⟨fun i => x i + pad f (·.1) .pad (a, []) a.2 i, by rw [sum_add_distrib, pads_cancel, add_zero], fun i hi => ?_⟩
  rw [emit, if_pos ⟨ha i hi, id⟩, fixed_map _ (zeroShare_eq f G ..), PMF.pure_map]; rfl
variable (δ : Id → ρ.D) (r : Id → Γ.Rnd)
/-- The commitment of party `i` with the opening `r i`. -/
def com (i : Id) : Γ.Com :=
  ((G (ρ.ctx a.1) i (r i)).1, (G (ρ.ctx a.1) i (r i)).2 + Γ.enc (δ i + pad f (·.2.1) .check (a, []) a.2 i))
/-- The coordinator lists the commitments, and then the openings, with the tags that the senders made for `i`. -/
def first (i : Id) : Γ.Proof := .commitments a (com f G a δ r) fun j => (f (.commitment (com f G a δ r j), j, i, a, [])).2.2
def second (i : Id) : Γ.Proof :=
  .openings a r fun j => (f (.opening (r j), j, i, a, [.inl (listOf a.2 (com f G a δ r))])).2.2
/-- The state of party `i` after its commitment. -/
def vowed (i : Id) : Γ.Local := (Local.init Γ).vow n a (com f G a δ r i) (r i)
/-- A party makes this commitment when it draws `r i`. -/
theorem commits (i) (hi : ρ.Member i a) : fixed (answers f G) (emit i n .none (.init Γ) (.commit a (δ i))) =
    (unif Γ.Rnd).bind fun u => let c := com f G a δ (fun _ => u) i
      .pure (.commitment c (listOf (a.2.erase i) fun j => (f (.commitment c, i, j, a, [])).2.2), (Local.init Γ).vow n a c u) := by
  rw [emit, if_pos ⟨hi, id⟩, fixed_bind, zeroShare_eq, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  show fixed _ (tagsTo i _ _ _ >>= _) = _
  rw [fixed_bind, tagsTo, fixed_mapM _ _ (fun j => (f (.commitment (com f G a δ (fun _ => u) i), i, j, a, [])).2.2)
    (fun _ => rfl), PMF.pure_bind]
  rfl
/-- The list of commitments passes its tests. -/
theorem accepts (i) : ∀ x ∈ (fixed (answers f G) (hear i (vowed f G a n δ r i) (first f G a δ r i))).support, x.1 := by
  have o : (vowed f G a n δ r i).own a = some ([], com f G a δ r i, r i) := update_self ..
  rw [first, hear, o]
  dsimp only
  rw [if_neg (by simp [vowed, Local.vow, Local.init]), fixed_bind, tagged_true, PMF.pure_bind]
  intro x hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  exact ⟨trivial, rfl⟩
/-- **A check passes just when the shares sum to zero.** -/
theorem checks (i) (hi : ρ.Member i a) : ∀ x ∈ (fixed (answers f G) (hear i ((vowed f G a n δ r i).after i n
    (first f G a δ r i) (.release a : Act ρ ρ.V ρ.D)) (second f G a δ r i))).support, (x.1 ↔ ∑ j ∈ a.2, δ j = 0) := by
  have o : (vowed f G a n δ r i).own a = some ([], com f G a δ r i, r i) := update_self ..
  have b : ((vowed f G a n δ r i).after i n (first f G a δ r i) (.release a : Act ρ ρ.V ρ.D)).basis i a r =
      some ([], com f G a δ r) := by
    rw [Local.basis, if_neg (Nat.not_lt.2 (by convert hi.2))]
    simp [Local.after, first, o]
  have d : ¬ ((vowed f G a n δ r i).after i n (first f G a δ r i) (.release a : Act ρ ρ.V ρ.D)).dead a := by
    simp only [Local.after, first, o]; exact id
  rw [second, hear, b]
  dsimp only
  rw [if_neg d, fixed_bind, List.nil_append, tagged_true, PMF.pure_bind, fixed_bind,
    fixed_mapM _ _ (fun j => some (δ j + pad f (·.2.1) .check (a, []) a.2 j)) fun j => by
      show PMF.pure _ = _
      simp [answers, com, Γ.dec_enc], PMF.pure_bind]
  intro x hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  simp only [true_and, List.map_map, comp_def, Option.getD_some, sum_sort, sum_add_distrib, pads_cancel, add_zero]
  simp
/-- **Control.** If two parties hold different views, some streams leave any value in the sum of their pads. -/
theorem split_views {i j : Id} (h : i < j) {v v' : Γ.View} (hv : v ≠ v') (y : ρ.V) :
    ∃ f : Γ.Input → Γ.Stream, pad f (·.1) .pad v {i, j} i + pad f (·.1) .pad v' {i, j} j = y := by
  refine ⟨fun x => if x.2.2.2 = v then (y, 0, default) else (0, 0, default), ?_⟩
  rw [pad, pad, erase_insert (by simpa using h.ne), pair_comm, erase_insert (by simpa using h.ne')]
  simp [h, h.not_gt, hv.symm]
end Common.Channels.Witness
