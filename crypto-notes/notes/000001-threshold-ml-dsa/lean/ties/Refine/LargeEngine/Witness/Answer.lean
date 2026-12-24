import Refine.LargeEngine.Witness.Step
import Refine.LargeEngine.Proof.Relay
/-! # A round of the coordinator that answers all holders -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program (Plan Code)
open seed_engine (Abort)
open Common (Bytes)
open Proof

/-! ## Readers on texts of zeros, one for each holder -/
def noughts (K : ℕ) (m : ℕ → ℕ) : List Bits := (List.range K).map fun j => List.replicate (m j) false
/-- F reads texts with these lengths. It takes at most N bits of each, whatever follows, and put gives its result from what is left. -/
def Uses {α σ : Type} (put : α → (ℕ → ℕ) → σ) (F : (ℕ → ℕ) → Except Abort σ) (N : ℕ) : Prop :=
  ∃ n : ℕ → ℕ, (∀ j, n j ≤ N) ∧ ∃ a, ∀ m, F (n + m) = .ok (put a m)
section
variable {α β σ τ ι : Type} {put : α → (ℕ → ℕ) → σ} {put' : β → (ℕ → ℕ) → τ} {F : (ℕ → ℕ) → Except Abort σ} {N M : ℕ}
theorem Uses.none (a : α) : Uses put (fun m => pure (put a m)) N := ⟨0, fun _ => Nat.zero_le _, a, fun _ => by simp [pure, Except.pure]⟩
theorem Uses.mono (h : Uses put F N) (k : N ≤ M) : Uses put F M := h.imp fun _ h => ⟨fun j => (h.1 j).trans k, h.2⟩
theorem Uses.bind {g : σ → Except Abort τ} (h : Uses put F N) (k : ∀ a, Uses put' (fun m => g (put a m)) M) :
    Uses put' (fun m => F m >>= g) (N + M) := by
  obtain ⟨n, hn, a, e⟩ := h
  obtain ⟨m, hm, b, e'⟩ := k a
  exact ⟨n + m, fun j => Nat.add_le_add (hn j) (hm j), b, fun j => by simp only [add_assoc, e]; exact e' j⟩
theorem Uses.map {g : σ → τ} (h : Uses put F N) (k : ∀ a, ∃ b, ∀ m, g (put a m) = put' b m) : Uses put' (fun m => g <$> F m) N := by
  obtain ⟨n, hn, a, e⟩ := h
  obtain ⟨b, e'⟩ := k a
  exact ⟨n, hn, b, fun m => by simp only [e, ← e']; rfl⟩
theorem Uses.fold {g : σ → ι → Except Abort σ} (n : ι → ℕ) : ∀ (L : List ι), (∀ a, ∀ x ∈ L, Uses put (fun m => g (put a m) x) (n x)) →
    ∀ a, Uses put (fun m => L.foldlM g (put a m)) (L.map n).sum
  | [], _, a => .none a
  | x :: L, k, a => .bind (k a x (by simp)) (fold n L fun a y hy => k a y (by simp [hy]))
theorem Eats.turn {f : Bits → Except Abort (α × Bits)} {g : α × Bits → β × Bits} (h : Eats f N) (k : ∀ a, ∃ b, ∀ l, g (a, l) = (b, l)) :
    Eats (fun l => g <$> f l) N := by
  obtain ⟨n, hn, a, e⟩ := h
  obtain ⟨b, e'⟩ := k a
  exact ⟨n, hn, b, fun m => by simp only [e, ← e']; rfl⟩
theorem uses_holders {K : ℕ} {f : α → ℕ → Bits → Except Abort (α × Bits)} (h : ∀ a j, Eats (f a j) N) (a : α) :
    Uses (fun (a : α) m => (a, noughts K m)) (fun m => byHolder K f (a, noughts K m)) (K * N) := by
  refine (Uses.fold (put := fun (a : α) m => (a, noughts K m)) (fun _ => N) _ (fun a j hj => ?_) a).mono (by simp)
  obtain ⟨n, hn, b, e⟩ := h a j
  have hj := List.mem_range.1 hj
  refine ⟨Pi.single j n, fun i => by rw [Pi.single_apply]; split <;> omega, b, fun m => ?_⟩
  have : (noughts K (Pi.single j n + m)).set j (List.replicate (m j) false) = noughts K m :=
    List.ext_getElem (by simp [noughts]) fun i _ _ => by by_cases c : j = i <;> simp [noughts, c]
  simp [e, this, show (noughts K (Pi.single j n + m))[j]? = some (List.replicate (n + m j) false) by simp [noughts, hj]]
end

/-! ## The round Deal -/
/-- The table with these slices and corrections. -/
def table (K : ℕ) (a : List Bits × List (List Vector)) (m : ℕ → ℕ) : Table := ⟨noughts K m, a.1, a.2⟩
variable {d : Desk}
theorem uses_pool (hP : Formed d.plan) (h : OnBits d.plan) (a) {k : ℕ} (hk : k < d.plan.pools.val.length) :
    Uses (table d.plan.terms.n.val) (fun m => d.pool (table d.plan.terms.n.val a m) k) (2 ^ 23 * (poolAt d.plan k).2.val) := by
  have small := hP.terms.small
  have bit : ∀ x ∈ partsOf (poolAt d.plan k).1, x.1 = .Bit := by
    have := h.2.1 _ (Build.poolAt_lt hk ▸ List.getElem_mem hk : poolAt d.plan k ∈ _)
    revert this
    cases (poolAt d.plan k).1 <;> simp +contextual [partsOf, ringOf]
  have parts := Uses.fold (put := fun (a : List Vector) m => (a, noughts d.plan.terms.n.val m)) (g := d.merged k)
    (fun _ => 2 ^ 22 * (poolAt d.plan k).2.val) (partsOf (poolAt d.plan k).1) (fun z x hx => by
      obtain ⟨ρ, _ | κ⟩ := x
      · exact Uses.none (put := fun (a : List Vector) m => (a, noughts d.plan.terms.n.val m)) (z ++ [none])
      obtain rfl : ρ = .Bit := bit _ hx
      unfold Desk.merged
      dsimp only
      refine Uses.mono (Uses.map (uses_holders (K := d.plan.terms.n.val) (N := 2 ^ 14 * (poolAt d.plan k).2.val) (fun g j => ?_) _)
        fun _ => by dsimp only; exact ⟨_, fun _ => rfl⟩) (by nlinarith)
      unfold Merging.take
      dsimp only
      split
      · exact .none g
      split
      · rename_i c; simp [Merging.OnGroups, h.2.2] at c
      refine Eats.mono (Eats.turn (eats_grid ..) fun _ => by dsimp only; exact ⟨_, fun _ => rfl⟩) ?_
      have a : groupCount d.plan.terms .Bit (poolAt d.plan k).2.val ≤ (poolAt d.plan k).2.val := by
        refine Nat.div_le_of_le_mul ?_
        have := (hP.pools.2 k hk).2.1
        have : 1 ≤ (d.plan.terms.n.val - d.plan.terms.f.val) * coords .Bit := by simp only [coords]; omega
        have := Nat.mul_le_mul_right ((poolAt d.plan k).2.val - 1) this
        rw [show (poolAt d.plan k).2.val = (poolAt d.plan k).2.val - 1 + 1 by omega, Nat.mul_succ]
        omega
      rw [List.length_map]
      refine (Nat.mul_le_mul ((List.length_filter_le ..).trans (show _ ≤ 2 ^ 11 from ?_)) (show _ ≤ 8 * (poolAt d.plan k).2.val from ?_)).trans
        (by omega)
      · simp only [List.length_range, Frame.others, coords]; omega
      · simp only [Pool.words, Pool.groups, coords, bitsOf]; omega) []
  unfold Desk.pool
  dsimp only [table]
  refine Uses.mono (Uses.bind parts (M := 0) fun x => ?_) ?_
  · dsimp only
    split <;> exact ⟨0, fun _ => le_rfl, (_, _), fun _ => by rw [zero_add]; dsimp only [Desk.handed, table]; rfl⟩
  · cases (poolAt d.plan k).1 <;> simp [partsOf] <;> omega
theorem uses_chosen (hP : Formed d.plan) (h : OnBits d.plan) (a) {i : ℕ} (hi : i < d.plan.nodes.val.length) :
    Uses (table d.plan.terms.n.val) (fun m => d.chosen (table d.plan.terms.n.val a m) i) (2 ^ 19 * (nodeAt d.plan i).count.val) := by
  have small := hP.terms.small
  unfold Desk.chosen
  dsimp only [table]
  refine Uses.mono (Uses.map (uses_holders (K := d.plan.terms.n.val) (N := 2 ^ 11 * (nodeAt d.plan i).count.val) (fun g j => ?_) _)
    fun _ => by dsimp only [Desk.handed, table]; exact ⟨(_, _), fun _ => rfl⟩) (by nlinarith)
  unfold LargeEngine.chosen
  refine ((eats_grid ..).map fun x => spread (scatter _ _ x) _ 0 g).mono ?_
  have := (dealtBy_ok hP hi j).2.2
  rw [h.1 _ (Build.nodeAt_mem hi), List.length_map, List.length_range]
  exact Nat.mul_le_mul (by simp only [coords]; omega) (by simp only [bitsOf]; omega)

/-- Some messages pass all tests of the coordinator in its first round. -/
theorem answered [Fact Words64] {P : Plan} (hP : Formed P) (bits : OnBits P) (low : mass P < 2 ^ 18) (rid : Bytes) :
    ∃ (m : Slice (alloc.vec.Vec U8)) (y : _), m.val.length = P.terms.n.val ∧ (∀ b ∈ m.val, b.val.length < 2 ^ 48) ∧
      Desk.answer ⟨P, rid, 1, []⟩ (owned m.val) = .ok y := by
  have small := hP.terms.small
  let d : Desk := ⟨P, rid, 1, []⟩
  let K := P.terms.n.val
  have chosen := fun a => (Uses.fold _ (chosenAt P) (fun a _ h => uses_chosen (d := d) hP bits a (List.mem_range.1 (List.mem_filter.1 h).1)) a).map
    (put' := fun a m => (table K a m, ([] : Bits))) (g := (·, [])) fun a => ⟨a, fun _ => rfl⟩
  obtain ⟨n, hn, a, e⟩ := (Uses.fold _ (List.range P.pools.val.length) (fun a _ h => uses_pool (d := d) hP bits a (List.mem_range.1 h))
    (List.replicate K [], [])).bind (g := fun z => (·, ([] : Bits)) <$> (chosenAt P).foldlM d.chosen z) chosen
  have le : ∀ j, n j ≤ 2 ^ 42 := fun j => by
    have a := nodes_sum P (l := chosenAt P) (List.nodup_range.filter _) fun _ k => List.mem_range.1 (List.mem_filter.1 k).1
    have b : ((List.range P.pools.val.length).map fun k => (poolAt P k).2.val).sum ≤ (P.pools.val.map fun x => x.2.val + 1).sum :=
      List.Forall₂.sum_le_sum (List.forall₂_iff_get.2 ⟨by simp, fun i _ k => by simp [Build.poolAt_lt (show i < _ by simpa using k)]⟩)
    have := hn j
    rw [List.sum_map_mul_left, List.sum_map_mul_left] at this
    unfold mass at *
    dsimp only [d] at this
    omega
  let len (j : ℕ) := 32 * (K - 1) + (n j + 7) / 8
  have lt : ∀ j, len j < 2 ^ 48 := fun j => by have := le j; simp only [len, K]; omega
  have v : ∀ j, (LargeEngine.vec (List.replicate (len j) 0#u8)).val = List.replicate (len j) 0#u8 := fun j =>
    Build.vec_val (by have := lt j; simp; omega)
  have all := Build.vec_val (l := (List.range K).map fun j => LargeEngine.vec (List.replicate (len j) 0#u8)) (by simp [K]; omega)
  obtain ⟨m, em⟩ : ∃ m : Slice _, m.val = _ := ⟨_, (deref_val _).trans all⟩
  have own : owned m.val = (List.range K).map fun j => zeros (len j) := by simp [em, owned, v, zeros, bytes, byte]
  have texts : ((owned m.val).map fun b => textOf (b.drop (32 * (K - 1)))) = noughts K (n + fun j => 8 * ((n j + 7) / 8) - n j) := by
    rw [own, List.map_map]
    exact List.map_congr_left fun j _ => by simpa [zeros, len] using zero_text (n j)
  have heads : ∃ x, d.heads .Deal (owned m.val) = .ok (x, 32 * (K - 1)) :=
    ⟨_, by rw [Desk.heads, if_pos (.inl (by simp [d])), macSums, if_pos (by simp [own, zeros, len])]; rfl⟩
  obtain ⟨x, ex⟩ := heads
  have read : d.read .Deal ⟨noughts K (n + fun j => 8 * ((n j + 7) / 8) - n j), List.replicate K [], []⟩ =
      .ok (table K a fun j => 8 * ((n j + 7) / 8) - n j, []) := by
    rw [Desk.read, if_pos rfl]; exact e _
  refine ⟨m, ?_⟩
  simp only [exists_and_left]
  refine ⟨by simp [em, K], fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 (em ▸ hb); rw [v, List.length_replicate]; exact lt j, ?_⟩
  show ∃ y, d.answer _ = _
  unfold Desk.answer
  dsimp only
  rw [show stage d.plan d.round = .Deal from stage_deal.2 rfl, ex]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (by simp [own, zeros, len]), texts, read]
  dsimp only
  rw [if_neg (by
    rintro ⟨l, hl, c⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    exact c ⟨by simp; omega, fun _ c => (List.mem_replicate.1 c).2⟩)]
  exact ⟨_, rfl⟩

end Refine.LargeEngine.Reached
