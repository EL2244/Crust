import Refine.LargeEngine.Proof.Wedged.Shapes
/-! The blocks of rows, and the draws of the groups in one sequence. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {p : Pool} {me : ℕ}

/-- Place k names a block: the own row of dealer k, or from n on row k - n of the own deals. -/
def Picks (p : Pool) (me k : ℕ) : Prop := k % p.t.n.val ≠ me ∧ p.Deals (if k < p.t.n.val then k else me)
def blockAt (n me k : ℕ) : ℕ × ℕ := if k < n then (k, me) else (me, k - n)
theorem blocks_eq (p : Pool) (me : ℕ) : p.blocks me = ((List.range (2 * p.t.n.val)).filter (Picks p me)).map (blockAt p.t.n.val me) := by
  rw [Pool.blocks, two_mul, List.range_add, List.filter_append, List.map_append, List.filter_map, List.map_map]
  congr 1
  · rw [List.filter_congr (q := fun k => decide (Picks p me k)) fun k hk => by
      simp only [Picks, Nat.mod_eq_of_lt (List.mem_range.1 hk), if_pos (List.mem_range.1 hk)]]
    exact List.map_congr_left fun k hk => by rw [blockAt, if_pos (List.mem_range.1 (List.mem_of_mem_filter hk))]
  · rw [List.filter_congr (q := (fun k => decide (Picks p me k)) ∘ (p.t.n.val + ·)) fun k hk => by
      simp [Picks, Nat.mod_eq_of_lt (List.mem_range.1 hk)]]
    exact List.map_congr_left fun k _ => by simp [blockAt]
theorem blocks_mem {y : ℕ × ℕ} (h : y ∈ p.blocks me) (hme : me < p.t.n.val) :
    y.1 < p.t.n.val ∧ y.2 < p.t.n.val ∧ p.Deals y.1 ∧ (y.1 ≠ me ∧ y.2 = me ∨ y.1 = me ∧ y.2 ≠ me) := by
  simp only [Pool.blocks, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨k, ⟨a, b, c⟩, rfl⟩ | ⟨k, ⟨a, b, c⟩, rfl⟩
  exacts [⟨a, hme, c, .inl ⟨b, rfl⟩⟩, ⟨hme, a, c, .inr ⟨rfl, b⟩⟩]
theorem blocks_nodup (p : Pool) (me : ℕ) : (p.blocks me).Nodup := by
  refine List.Nodup.append ((List.nodup_range.filter _).map fun _ _ e => (Prod.mk.inj e).1)
    ((List.nodup_range.filter _).map fun _ _ e => (Prod.mk.inj e).2) ?_
  simp [List.disjoint_left]
  omega
theorem blocks_length (p : Pool) (me : ℕ) : (p.blocks me).length ≤ 2 * p.t.n.val := by
  rw [blocks_eq, List.length_map]; exact (List.length_filter_le ..).trans List.length_range.le
theorem blocks_inj {i j : ℕ} (hi : i < (p.blocks me).length) (hj : j < (p.blocks me).length) :
    (p.blocks me).getD i (0, 0) = (p.blocks me).getD j (0, 0) ↔ i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, (blocks_nodup p me).getElem_inj_iff]

/-- A dealer draws one plane, and another member none. -/
def Step (p : Pool) (count j : ℕ) (s : Source) (v : List ℕ) (s' : Source) : Prop :=
  if p.Deals j then drawPlane p.ρ (bitsOf p.ρ) count s = some (v, s') else v = [] ∧ s' = s
theorem trio_steps {count a b c : ℕ} {s : Source} {y} (h : p.drawTrio count [a, b, c] s = some y) : y.1.length = 3 ∧
    ∃ S : ℕ → Source, S 0 = s ∧ S 3 = y.2 ∧ ∀ m < 3, Step p count ([a, b, c].getD m 0) (S m) (y.1.getD m []) (S (m + 1)) := by
  have one {j : ℕ} {x z : List (List ℕ) × Source} (h : (if p.Deals j then (fun y => (x.1 ++ [y.1], y.2)) <$> drawPlane p.ρ (bitsOf p.ρ) count x.2
      else some (x.1 ++ [[]], x.2)) = some z) : ∃ v, z.1 = x.1 ++ [v] ∧ Step p count j x.2 v z.2 := by
    unfold Step
    split at h <;> rename_i d
    · obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, rfl, by rwa [if_pos d]⟩
    · cases h
      exact ⟨_, rfl, by simp [d]⟩
  simp only [Pool.drawTrio, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x1, h1, x2, h2, x3, h3, rfl⟩ := h
  obtain ⟨v1, e1, s1⟩ := one (x := ([], s)) h1
  obtain ⟨v2, e2, s2⟩ := one h2
  obtain ⟨v3, e3, s3⟩ := one h3
  rw [e3, e2, e1]
  refine ⟨rfl, fun m => [s, x1.2, x2.2, x3.2].getD m s, rfl, rfl, fun m hm => ?_⟩
  interval_cases m
  exacts [s1, s2, s3]
theorem sum_getD {α : Type} (l : List α) (f : α → ℤ) (d : α) : (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; rfl
/-- Member number x of all groups in turn, and the two others of its group. -/
def member (G : List (List ℕ)) (x : ℕ) : ℕ × ℕ × ℕ := let g := G.getD (x / 3) []
  (g.getD (x % 3) 0, g.getD (if x % 3 = 0 then 1 else 0) 0, g.getD (if x % 3 = 2 then 1 else 2) 0)
theorem member_facts {n x j a b : ℕ} (hme : me < n) (hx : x / 3 < (groupsOf n me).length) (h : member (groupsOf n me) x = (j, a, b)) :
    j < n ∧ a < b ∧ b < n ∧ j ≠ a ∧ j ≠ b ∧ (me = j ∨ me = a ∨ me = b) ∧ ((groupsOf n me).getD (x / 3) []).erase j = [a, b] := by
  obtain ⟨a, b, c, e, h'⟩ := group_shape hme (List.getElem_mem hx)
  cases h
  simp only [List.getD_eq_getElem _ _ hx, e]
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with z | z | z <;> simp [z, List.erase_cons, show a ≠ b by omega, show a ≠ c by omega, show b ≠ c by omega] <;> omega
theorem shared_eq {n : ℕ} (hme : me < n) {V : List (List (List ℕ))} (hl : V.length = (groupsOf n me).length) (h3 : ∀ v ∈ V, v.length = 3)
    (j a b i : ℕ) : shared ((groupsOf n me).zip V) j a b i = ∑ x ∈ range (3 * V.length),
      if member (groupsOf n me) x = (j, a, b) then ((((V.getD (x / 3) []).getD (x % 3) []).getD i 0 : ℕ) : ℤ) else 0 := by
  rw [shared, sum_getD _ _ ([], []), List.length_zip, ← hl, min_self, mul_comm, sum_blocks]
  refine sum_congr rfl fun g hg => ?_
  have hg := mem_range.1 hg
  obtain ⟨u, v, w, e, -⟩ := group_shape hme (List.getElem_mem (hl ▸ hg))
  have lv := h3 _ (List.getElem_mem hg)
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zip, sum_getD _ _ (0, []), List.length_zip, lv, e]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  obtain ⟨⟨j', a', b'⟩, ey⟩ : ∃ y, member (groupsOf n me) (g * 3 + m) = y := ⟨_, rfl⟩
  have f := (member_facts hme (by rw [block_div _ hm]; omega) ey).2.2.2.2.2.2
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zip, block_div _ hm, block_mod _ hm, List.getD_eq_getElem _ _ hg,
    List.getD_eq_getElem _ [] (lv ▸ hm)]
  rw [block_div _ hm, List.getD_eq_getElem _ _ (hl ▸ hg), e] at f
  have e1 : (member (groupsOf n me) (g * 3 + m)).1 = [u, v, w][m] := by
    simp only [member, block_div _ hm, block_mod _ hm, List.getD_eq_getElem _ _ (hl ▸ hg), e]
    exact List.getD_eq_getElem _ _ hm
  rw [ey] at e1 ⊢
  dsimp only at e1 ⊢
  rw [← e1]
  refine if_congr ⟨fun ⟨c, d⟩ => ?_, fun c => by cases c; exact ⟨rfl, f⟩⟩ rfl rfl
  subst c
  rw [d] at f
  cases f; rfl

end Refine.LargeEngine.Proof.Wedge
