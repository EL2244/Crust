import Ml87.Glaze.Joined.Proof.Engine.Main
import Ml87.Glaze.SmallPool.Statement.Session
-- At the constants of ML-DSA-87.
/-! # A pool of either family: outputs, links, runs, and the pool by kinds -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Cell Results Heard Var Task)

namespace Pool
variable {G : ℕ} (q : Pool G) {S : Setup} (cells : Fin 192 → Cell → Fp)
theorem held_getD (t) {β : Type} [Zero β] (e : Form → β) {k : ℕ} (hk : k < 4 * G) :
    ((q.held cells t).map e).getD (2 * k) 0 = e (q.E cells t k) ∧ ((q.held cells t).map e).getD (2 * k + 1) 0 = e (-q.plain k) := by
  have a : 2 * k < 2 * (4 * G) := by omega
  have b : 2 * k + 1 < 2 * (4 * G) := by omega
  simp only [held, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, List.getElem?_range b, Option.map_some, Option.getD_some,
    Nat.mul_mod_right, Nat.mul_div_cancel_left k two_pos, if_true, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, one_ne_zero, if_false, and_self]
theorem length_links (t lam) : (q.links cells t lam).length = 4 * G := by simp [links]
theorem length_held (t) : (q.held cells t).length = 8 * G := by simp only [held, List.length_map, List.length_range]; omega
/-- The formula of a link. -/
theorem link_form (t) (lam : Columns) (rest : List Fp) {g : ℕ} (hg : g < G) (j : Fin 4) : (q.links cells t (columns lam ++ rest))[4 * g + j]? =
    some ((q.held cells t).getD (2 * (4 * g + j) + 1) 0 + ∑ p : Fin 4, up (lam p j) • (q.held cells t).getD (2 * (4 * g + p)) 0) := by
  have lt (p : Fin 4) : 4 * g + p < 4 * G := by omega
  have id' {k} : (q.held cells t).getD k 0 = ((q.held cells t).map id).getD k 0 := by rw [List.map_id]
  simp only [id', (held_getD q cells t id (lt _)).1, (held_getD q cells t id (lt _)).2, id]
  rw [links, List.getElem?_map, List.getElem?_range (lt j), Option.map_some, sub_eq_neg_add, ← Fin.sum_univ_eq_sum_range (fun p => (columns lam ++ rest).getD (4 * p + (4 * g + j) % 4) 0 •
    q.E cells t ((4 * g + j) / 4 * 4 + p)), show (4 * g + j.val) % 4 = j by omega, show (4 * g + j.val) / 4 * 4 = 4 * g by omega]
  simp only [columns_getD]
theorem link_value (t) (e : Form →ₗ[Fp] Fp) (lam : Columns) (rest : List Fp) {g : ℕ} (hg : g < G) (j : Fin 4) :
    down (((q.links cells t (columns lam ++ rest)).map e).getD (4 * g + j) 0) = linkOf lam (quartetAt ((q.held cells t).map e) g).1 (quartetAt ((q.held cells t).map e) g).2 j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, link_form q cells t lam rest hg]
  simp only [Option.map_some, Option.getD_some, linkOf, quartetAt, getD_map_zero, down_eq, map_add, map_sum, map_smul, smul_eq_mul, map_mul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, up_eq, RingEquiv.apply_symm_apply, mul_comm]
theorem links_in (t) (e : Form →ₗ[Fp] Fp) (lam : Columns) (rest : List Fp) : linksIn ((q.links cells t (columns lam ++ rest)).map e) G =
    (List.range G).map fun g => linkOf lam (quartetAt ((q.held cells t).map e) g).1 (quartetAt ((q.held cells t).map e) g).2 :=
  List.map_congr_left fun _ hg => funext fun j => link_value q cells t e lam rest (List.mem_range.1 hg) j
theorem fold_rounds (m : ℕ) : ∀ (vs : List (List Fp)) t (h : Heard S) seen,
    ∃ h' seen', vs.foldl Place.hear (q.rounds cells (m + vs.length) t, h, seen) = (q.rounds cells m (t ++ vs), h', seen')
  | [], _, h, seen => ⟨h, seen, by rw [List.append_nil]; rfl⟩
  | v :: vs, t, _, _ => by rw [List.append_cons]; exact fold_rounds m vs _ _ _
theorem rounds_lists : ∀ m t, (q.rounds (S := S) cells m t).Lists false
  | 0, _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩⟩
  | m + 1, _ => ⟨rfl, rfl, fun _ => rounds_lists m _⟩
theorem rounds_within {ok : Form → Prop} (link : ∀ t lam, ∀ f ∈ q.links cells t lam, ok f) (len : ℕ → ℕ) (N₀ : ℕ) (hl : ∀ t, t.length < N₀ → (q.opens cells t).length = len t.length ∧ ∀ f ∈ q.opens cells t, ok f) :
    ∀ m t N, t.length + m ≤ N₀ → ∑ i ∈ range m, len (t.length + i) + 4 * G ≤ N → (q.rounds (S := S) cells m t).Within ok N
  | 0, t, N, _, hN => ⟨Nat.zero_le _, nofun, fun _ => ⟨Nat.zero_le _, nofun, fun h => ⟨by simpa [links] using hN, link t h.v, fun _ => trivial⟩⟩⟩
  | m + 1, t, N, h, hN => by
    rw [sum_range_succ', add_zero] at hN
    obtain ⟨a, b⟩ := hl t (by omega)
    refine ⟨by omega, b, fun _ => rounds_within link len N₀ hl m _ _ (by rw [List.length_append, List.length_singleton]; omega) ?_⟩
    simp only [List.length_append, List.length_singleton, add_assoc, add_comm 1]
    omega
/-- **A run** that gives outputs: the links come last, and the earlier opened values are those of the rounds. -/
theorem ran : ∀ (m : ℕ) (t : List (List Fp)) (h₀ last : Heard S) seen out, (q.rounds cells m t).Ran h₀ seen (some out) last →
    ∃ u lam vals seen₀, u.length = t.length + m ∧ t <+: u ∧ 4 * G ≤ vals.length ∧ out = ⟨vals.drop (4 * G), q.held cells u⟩ ∧ seen = seen₀ ++ (q.links cells u lam).zip vals ∧
      (∀ s, t.length ≤ s → s < u.length → (q.opens cells (u.take s)).length ≤ (u.getD s []).length) ∧
      ∀ e : Form → Fp, (∀ y ∈ seen₀, y.2 = e y.1) ↔ ∀ s, t.length ≤ s → s < u.length → ∀ y ∈ (q.opens cells (u.take s)).zip (u.getD s []), y.2 = e y.1
  | 0, t, _, _, _, _, ⟨_, _, _, _, _, rfl, _, _, lam, _, _, rfl, _, _, vals, _, len, rfl, rfl, e, _⟩ =>
    ⟨t, lam, vals, [], rfl, List.prefix_refl _, by simpa [links] using len, Option.some.inj e, by simp, fun _ a b => by omega, fun e => iff_of_true (by simp) fun _ a b => by omega⟩
  | m + 1, t, _, last, _, out, ⟨_, _, vals, rest, len, rfl, h⟩ => by
    obtain ⟨u, lam, vs, seen₀, l, ⟨w, rfl⟩, h0, h1, rfl, h2, h3⟩ := ran m _ _ last rest out h
    simp only [List.length_append, List.length_singleton] at l h2 h3
    have a : (t ++ [vals] ++ w).take t.length = t := by rw [List.append_assoc, List.take_left]
    have b : (t ++ [vals] ++ w).getD t.length [] = vals := by simp [List.getD_eq_getElem?_getD]
    refine ⟨_, lam, vs, _ ++ seen₀, by simp only [List.length_append, List.length_singleton]; omega, ⟨[vals] ++ w, (List.append_assoc ..).symm⟩, h0, h1, (List.append_assoc ..).symm,
      fun s c d => ?_, fun e => ?_⟩
    · rcases c.eq_or_lt with rfl | c
      · rwa [a, b]
      · exact h2 s c (by simpa only [List.length_append, List.length_singleton] using d)
    · rw [List.forall_mem_append, h3 e]
      simp only [List.length_append, List.length_singleton]
      refine ⟨fun ⟨x, y⟩ s c d => ?_, fun x => ⟨by have := x _ le_rfl (by omega); rwa [a, b] at this, fun s c => x s (by omega)⟩⟩
      rcases c.eq_or_lt with rfl | c
      · rwa [a, b]
      · exact y s c d
end Pool

/-! ## By kinds -/
theorem zip_take' {α β : Type} : ∀ (l : List α) (m : List β), (l.take m.length).zip m = l.zip m
  | [], _ => by simp
  | _ :: _, [] => rfl
  | a :: l, b :: m => congrArg ((a, b) :: ·) (zip_take' l m)
theorem kinds_rounds (r : Request) {S : Setup} (cells) : ∀ m (h : List (List Fp)), h.length + m = r.R → (byKinds r).rounds (S := S) cells m h =
    r.rounds cells (r.plan.drop h.length) ((r.plan.zip h).foldl (fun t y => Request.note y.1 y.2 t) 0)
  | 0, h, e => by rw [List.drop_eq_nil_of_le (by rw [length_plan]; omega)]; rfl
  | m + 1, h, e => by
    have lt : h.length < r.plan.length := by rw [length_plan]; omega
    rw [List.drop_eq_getElem_cons lt, Request.rounds, Pool.rounds]
    congr 1
    · simp only [byKinds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    · funext y
      rw [kinds_rounds r cells m _ (by rw [List.length_append, List.length_singleton]; omega), List.length_append, List.length_singleton]
      congr 1
      conv_lhs => rw [← List.take_append_drop h.length r.plan, List.zip_append (by rw [List.length_take]; omega), List.drop_eq_getElem_cons lt, List.foldl_append]
      rw [zip_take', List.zip_cons_cons, List.zip_nil_right]; rfl
theorem kinds : Kinds := fun r ok G => by
  unfold Pool.layout Request.layout
  congr 1
  funext cells _
  by_cases o : ok
  swap; · rw [if_neg o, if_neg fun q => o q.1]
  rw [if_pos o, Request.program]
  refine if_congr ⟨fun q k hk s hs => q.2 _ ⟨k, hk, s, hs, rfl⟩, fun q => ⟨o, fun _ ⟨k, hk, s, hs, e⟩ => e ▸ q k hk s hs⟩⟩ ((kinds_rounds r cells _ [] (zero_add _)).trans (by simp)) rfl

end Glaze.Game.Joined.OnEngine.Squares
