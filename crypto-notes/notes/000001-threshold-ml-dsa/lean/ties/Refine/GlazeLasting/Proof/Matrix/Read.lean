import Refine.GlazeLasting.Proof.Matrix.Group
import Refine.MoulinUnaided.Proof.ToolsToss
/-! # The matrix of a toss -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze (Flow Runs loop_div)
open MoulinUnaided.Wire (calls coinOf coin_stream)
open moulin_core (Xof wordOfFour)

theorem fold_all (p : ℕ → Prop) : ∀ l : List ℕ, l.foldlM (fun _ i => if p i then some () else none) () = if ∀ i ∈ l, p i then some () else none
  | [] => by simp
  | a :: l => by rw [List.foldlM_cons]; by_cases c : p a <;> simp [c, fold_all p l]
theorem mapM_all {α} (f : ℕ → Option α) (d : α) : ∀ l : List ℕ, l.mapM f = if ∀ i ∈ l, (f i).isSome then some (l.map fun i => (f i).getD d) else none
  | [] => by simp
  | a :: l => by rw [List.mapM_cons, mapM_all f d l]; cases h : f a <;> simp [h]; split <;> simp
theorem four_new [moulin_core.Ext] (a b c d : Flow) : moulin_core.hash.Four.new (Array.make 4#usize [moulin_core.hash.opened 136#usize a, moulin_core.hash.opened 136#usize b,
    moulin_core.hash.opened 136#usize c, moulin_core.hash.opened 136#usize d]) ⦃ f => f.lanes 0 = a ∧ f.lanes 1 = b ∧ f.lanes 2 = c ∧ f.lanes 3 = d ⦄ := by
  simp only [moulin_core.hash.Four.new, lift, bind_tc_ok, moulin_core.hash.Four.join, Array.val_to_slice, Array.make_val]
  rw [if_pos ⟨le_rfl, by simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩⟩]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
theorem read_runs [Ext] (t) (n : Usize) (hn : n.val ≤ 16384) : Runs (matrix.Matrix.read t n) (read (coinOf t) n.val) fun m G => Is m n.val G := by
  have := usize_big; have := masks_val
  set F : ℕ → Flow := fun r => (coinOf t).stream calls 0 r with hF
  unfold matrix.Matrix.read matrix.Matrix.read_loop0
  refine Runs.step ?_; step with starts_spec as ⟨st, hs⟩
  refine Runs.step ?_; step as ⟨c, hc⟩
  refine Runs.step ?_; step as ⟨g, hg⟩
  refine Runs.step ?_; step as ⟨m, hm⟩
  have hm : m.val = 12 := by omega
  have run := Runs.index_loop (fun (iter1, g1, words1) => matrix.Matrix.read_loop0.body t n st iter1 g1 words1)
    (fun _ i => if ∀ l < 4, (drawn (F (4 * i + l)) n.val).isSome then some () else none)
    (fun k (s : alloc.vec.Vec I16 × Std.Array U64 68#usize) _ => s.1.val.length = n.val * 48 ∧ ∀ r < 4 * k, ∀ c < n.val, s.1.val[n.val * r + c]!.val = ((drawn (F r) n.val).getD [])[c]!)
    (fun g _ => g.val.length = n.val * 48 ∧ ∀ r < 48, ∀ c < n.val, g.val[n.val * r + c]!.val = ((drawn (F r) n.val).getD [])[c]!)
    0#usize m (g, Array.repeat 68#usize 0#u64) () (by simp) ⟨by rw [hg, List.length_replicate, hc, masks_val, mul_comm], by simp⟩ ?_ ?_
  · rw [fold_all, hm] at run
    rw [read, mapM_all _ []]
    split at run
    · next all =>
      have all r (h : r < 48) : (drawn (F r) n.val).isSome := by
        have := all (r / 4) (by simp; omega) (r % 4) (by omega); rwa [Nat.div_add_mod] at this
      rw [if_pos fun r h => all r (List.mem_range.1 h)]
      refine spec_bind run fun g ⟨lg, I⟩ => (spec_ok _).2 ?_
      have rows : ∀ x ∈ (List.range 48).map fun r => (drawn (F r) n.val).getD [], x.length = n.val ∧ ∀ a ∈ x, |a| ≤ 733 := fun x m => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 m
        obtain ⟨T, le⟩ := kept_of_row (all r (List.mem_range.1 hr))
        rw [row_kept _ _ le]
        exact ⟨by simpa using le, fun a m => kept_le a (List.mem_of_mem_take m)⟩
      have fl := flat_length _ fun x m => (rows x m).1
      refine ⟨⟨rfl, hn⟩, ⟨by simp, rows⟩, List.ext_getElem (by rw [fl]; simpa using lg) fun i h1 h2 => ?_⟩
      have h1' : i < n.val * 48 := by simpa [lg] using h1
      have p : 0 < n.val := by by_contra z; rw [show n.val = 0 by omega] at h1'; omega
      have q : i / n.val < 48 := Nat.div_lt_of_lt_mul h1'
      have a := I _ q _ (Nat.mod_lt i p)
      have b := flat_row _ (i / n.val) (fun x m => (rows x m).1) (by simpa using q)
      rw [getElem!_pos (List.map _ _) _ (by simpa using q), List.getElem_map, List.getElem_range] at b
      have z := Nat.div_add_mod i n.val; have := Nat.mod_lt i p
      rw [← b, z, getElem!_pos g.val i (by omega), getElem!_pos _ _ (by rw [List.length_take, List.length_drop, fl]; simp; omega), List.getElem_take, List.getElem_drop] at a
      simpa [z] using a
    · next some =>
      rw [if_neg fun all => some fun i h l hl => all _ (by simp at h ⊢; omega)]
      simp only [Runs] at run ⊢
      rw [run]; simp
  · intro i it it' ⟨g, words⟩ _ _ hi e ⟨lg, I⟩
    dsimp only at lg I
    simp only [matrix.Matrix.read_loop0.body, e, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r, hr⟩
    rw [coin_stream t ⟨by simp, by omega⟩, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r1, h1⟩
    rw [coin_stream t ⟨by simp, by omega⟩, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r2, h2⟩
    rw [coin_stream t ⟨by simp, by omega⟩, bind_tc_ok]
    refine Runs.step ?_; step as ⟨r3, h3⟩
    rw [coin_stream t ⟨by simp, by omega⟩, bind_tc_ok]
    refine Runs.step ?_; step with four_new as ⟨four, f0, f1, f2, f3⟩
    refine Runs.step ?_; step as ⟨left, hl⟩
    rw [h3] at f3; rw [h2] at f2; rw [h1] at f1; rw [hr] at f0 f1 f2 f3
    have G := group (n := n) (r := r) hs hn (by omega) (f := fun l => F (4 * i.val + l)) (g₀ := g.val) (s := (g, words, four, Array.repeat 4#usize 0#usize, left))
      ⟨⟨lg, fun l h => by interval_cases l <;> simp [kept], fun l h c _ z => by simp [kept] at z, by simp [hl], fun _ _ => rfl⟩, fun l h => by
        funext x
        simp only [Xof.past, Nat.mul_zero, Nat.zero_add]
        interval_cases l
        exacts [congrFun f0 x, congrFun f1 x, congrFun f2 x, congrFun f3 x]⟩
    have e' : (if ∀ l < 4, (drawn (F (4 * i.val + l)) n.val).isSome then some () else none) =
      (if ∀ l < 4, (drawn (F (4 * i.val + l)) n.val).isSome then some () else none).map id := by simp
    rw [e']
    refine Runs.map G fun ⟨g', w'⟩ _ _ ⟨a, b, c⟩ => (spec_ok _).2 ⟨_, rfl, a, fun q hq x hx => ?_⟩
    dsimp only at b c ⊢
    by_cases o : q < 4 * i.val
    · have : n.val * (q + 1) ≤ n.val * r.val := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      rw [b _ (by omega), I q o x hx]
    · have := c (q - 4 * i.val) (by omega) x hx
      rwa [hr, show 4 * i.val + (q - 4 * i.val) = q by omega] at this
  · intro it it' ⟨g, words⟩ _ e I
    simp only [matrix.Matrix.read_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [hm] using I⟩
end Refine.GlazeLasting.Matrix
