import Refine.SeedEngineFirm.Proof.Honest.Account.Coins
/-! # The steps that shadows and holders share -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
variable {ι : Type}

/-- Weights, levels and the end on the digests h₀, h and e. -/
def core (s : Shape) (y : Book) (x₀ : ℕ → Vec) (kept : ℕ → ℕ → Vec) (x : ℕ → Vec) (shadow : Bool) (h₀ : Bytes) (h : ℕ → Bytes) (e : Bytes)
    (f : ℕ → Vec → Bytes) : Tried Bytes := do
  let first ← weighed y h₀ x₀
  let c ← (List.range s.levels).foldlM (fun c l => folded s l (kept l) (h l) c) first
  deltas s x shadow e f c
/-- All coins of an account. -/
structure Luck where
  w : Wts
  z : ℕ → Six fun R => R
  θ : Six fun R => R
def Luck.Of (κ : Luck) (s : Shape) (d : List ℕ × List ℕ × List ℕ) (h₀ : Bytes) (h : ℕ → Bytes) (e : Bytes) : Prop :=
  weights d (coinsAfter h₀) = some κ.w ∧ (∀ l < s.levels, (coins (l < s.blocks[·]!.length) true (h l)).run = some (.ok (κ.z l))) ∧
    (coins (fun i => i ∈ s.rings ∧ s.blocks[i]! ≠ []) false e).run = some (.ok κ.θ)
/-- The claims after n levels, the terms of Δ, and the vector of one of six values. -/
def after (s : Shape) (kept : ℕ → ℕ → Vec) (z : ℕ → Six fun R => R) (n : ℕ) (c : Six Check.Parts) : Six Check.Parts :=
  two (fun C i p z => levels C s.blocks[i]! (fun l => C.values (kept l i)) z n p) c (fam z)
def gaps (κ : Luck) (s : Shape) (y : Book) (x₀ : ℕ → Vec) (kept : ℕ → ℕ → Vec) (x : ℕ → Vec) (shadow : Bool) : Six fun R => R :=
  two (fun C i p θ => gap p ((C.values (x i)).getD 0 0) shadow θ) (after s kept κ.z s.levels (first y κ.w (sixOf x₀))) κ.θ
def vecAt (a : Six fun R => R) (i : ℕ) : Vec := (asList (two (δ := fun _ => Vec) (fun C _ a _ => C.wrap [a]) a a))[i]!
instance : Inhabited (Six fun R => R) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

theorem after_succ (s : Shape) (kept z n c) : after s kept z (n + 1) c = two (fun C i p z => if n < s.blocks[i]!.length then
    p.next C (s.blocks[i]!)[n]! false (C.values (kept n i)) z else p) (after s kept z n c) (z n) := by
  simp only [after, two, levels_succ, fam]
theorem levels_ok {s : Shape} {kept : ℕ → ℕ → Vec} {h : ℕ → Bytes} {n c c'} :
    ((List.range n).foldlM (fun c l => folded s l (kept l) (h l) c) c).run = some (.ok c') ↔
      ∃ z, (∀ l < n, (coins (l < s.blocks[·]!.length) true (h l)).run = some (.ok (z l))) ∧ c' = after s kept z n c := by
  rw [loop_ok fun c l => folded_eq s l (kept l) (h l) c]
  refine exists_congr fun z => and_congr_right' (iff_of_eq (congrArg _ ?_))
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_concat, ih, after_succ]

/-- The shape has the blocks of these sizes, and lists some of the six rings in order. -/
def Shaped (s : Shape) (y : Book) : Prop := s.blocks = y.blocks ∧ s.inputs = y.shorts :: y.sizes.map (·[2]!) ∧ ∃ p, s.rings = (List.range 6).filter p
theorem shaped {s y} (h : shapeOf y = some s) : Shaped s y := by
  unfold shapeOf at h
  dsimp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, fun i => decide (0 < (y.sizes[i]!)[0]!), rfl⟩
theorem le_levels (s : Shape) (i : ℕ) : s.blocks[i]!.length ≤ s.levels := by
  by_cases h : i < s.blocks.length
  · rw [getElem!_pos s.blocks i h]
    exact List.le_max_of_le (List.mem_map_of_mem (List.getElem_mem h)) le_rfl
  · simp [getElem!_neg s.blocks i h, default]
theorem Shaped.blocks {s y} (h : Shaped s y) {i : ℕ} (hi : i < 6) : s.blocks[i]! = blocksFor (y.sizes[i]!)[1]! := by
  rw [h.1]; interval_cases i <;> rfl
theorem Shaped.ends {s y} (h : Shaped s y) (o : y.Ok) (c : y.Closed) {w : Wts} (hw : w.Fit y) (x kept z) :
    Both (fun _ i p _ => Long (if s.blocks[i]! = [] then 0 else 1) p) (after s kept z s.levels (first y w x)) x := by
  have one {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (hi : i < 6) {p : Check.Parts R} (a : Long (wide (y.sizes[i]!)[1]!) p) (kept z) :
      Long (if s.blocks[i]! = [] then 0 else 1) (levels C s.blocks[i]! kept z s.levels p) := by
    have := le_levels s i
    rw [h.blocks hi] at this ⊢
    exact levels_end a _ _ this
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := first_long o c hw x
  exact ⟨one _ 0 (by omega) a1.1 _ _, one _ 1 (by omega) a2.1 _ _, one _ 2 (by omega) a3.1 _ _, one _ 3 (by omega) a4.1 _ _, one _ 4 (by omega) a5.1 _ _,
    one _ 5 (by omega) a6.1 _ _⟩
theorem flat_rings {s : Shape} {y} (h : Shaped s y) (g : ℕ → Bytes) : s.rings.flatMap g = ((List.range 6).map fun i => if i ∈ s.rings then g i else []).flatten := by
  obtain ⟨-, -, p, e⟩ := h
  rw [List.map_congr_left (g := fun i => if p i then g i else []) fun i hi => by simp [e, List.mem_range.1 hi], e]
  induction List.range 6 with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem core_ok {s y} (hs : Shaped s y) (o : y.Ok) (c : y.Closed) {x₀ kept x shadow h₀ h e f out} : (core s y x₀ kept x shadow h₀ h e f).run = some (.ok out) ↔
    ∃ κ : Luck, κ.Of s (dims y) h₀ h e ∧ out = s.rings.flatMap fun i => f i (vecAt (gaps κ s y x₀ kept x shadow) i) := by
  have busy {w} (hw : weights (dims y) (coinsAfter h₀) = some w) (z) : Both (fun _ i p _ => p.xw = [] ↔ s.blocks[i]! = [])
      (after s kept z s.levels (first y w (sixOf x₀))) (after s kept z s.levels (first y w (sixOf x₀))) := by
    have one {R : Type} {p : Check.Parts R} {P : Prop} [Decidable P] (a : Long (if P then 0 else 1) p) : p.xw = [] ↔ P := by
      rw [← List.length_eq_zero_iff, a.2.1]; split_ifs <;> simp [*]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs.ends o c (weights_fit hw) (sixOf x₀) kept z
    exact ⟨one a1, one a2, one a3, one a4, one a5, one a6⟩
  simp only [core, bind_ok, weighed_ok, levels_ok, flat_rings hs]
  constructor
  · rintro ⟨_, ⟨w, h1, rfl⟩, _, ⟨z, h2, rfl⟩, h3⟩
    simp only [deltas_eq _ _ _ _ _ _ (busy h1 z), map_ok] at h3
    obtain ⟨_, ⟨θ, h3, rfl⟩, rfl⟩ := h3
    exact ⟨⟨w, z, θ⟩, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨κ, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨_, ⟨_, h1, rfl⟩, _, ⟨_, h2, rfl⟩, ?_⟩
    simp only [deltas_eq _ _ _ _ _ _ (busy h1 _), map_ok]
    exact ⟨_, ⟨_, h3, rfl⟩, rfl⟩

/-- **Δ is linear** in the entries of a book, the values x₀ and the kept values. -/
theorem BookIn.gaps [Nonempty ι] {S : (ι → Fs) → Prop} {M : Six fun R => (ι → R) → Prop} {y : ι → Book} (h : BookIn S M y) (L : Mods S M) (κ s)
    {x₀ : ι → ℕ → Vec} {kept : ι → ℕ → ℕ → Vec} (x) {shadow : ι → Bool} (h₀ : Both (fun C i M _ => M fun l => (C.values (x₀ l i)).getD 0 0) M M)
    (hk : Both (fun C i M _ => ∀ n < s.blocks[i]!.length, ∀ a, M fun l => (C.values (kept l n i)).getD a 0) M M)
    (hs : Both (fun _ _ M _ => ∀ a, M fun l => if shadow l then a else 0) M M) :
    Both (fun _ _ M a => M a) M (fam fun l => gaps κ s (y l) (x₀ l) (kept l) x (shadow l)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.first L κ.w (x := fun l => sixOf (x₀ l)) h₀
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := L.six
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hk
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hs
  exact ⟨(a1.levels b1 _ _ c1 _ _).gap b1 _ _ (d1 _), (a2.levels b2 _ _ c2 _ _).gap b2 _ _ (d2 _), (a3.levels b3 _ _ c3 _ _).gap b3 _ _ (d3 _),
    (a4.levels b4 _ _ c4 _ _).gap b4 _ _ (d4 _), (a5.levels b5 _ _ c5 _ _).gap b5 _ _ (d5 _), (a6.levels b6 _ _ c6 _ _).gap b6 _ _ (d6 _)⟩

/-- The digest number i of a tail, and the rings and counts of the values that it lists. -/
def digestAt (tail : Bytes) (i : ℕ) : Bytes := (tail.drop (67 + 64 * i)).take 64
def listing (s : Shape) : List (Ring × ℕ) := s.rings.flatMap fun i => [(accountRings[i]!, if s.blocks[i]! = [] then 0 else 1), (accountRings[i]!, 1)]
theorem answered_ok {aes b k kid case tail p a} : (answered aes b k kid case tail p).run = some (.ok a) ↔ ∃ s, shapeOf p.book = some s ∧
    p.owner = ownerOf (some k) ∧ tail.length = s.tail + 4627 ∧ (tail.drop 1).take 2 = (s.head 0).drop 1 ∧ ∃ sm, signedBy b kid case tail = .ok (p.j, sm) ∧
    p.j ≠ k.me.val ∧ (tail.drop 3).take 64 = rowsName p ∧ ∃ listed, vectorsIn (listing s) (tail.drop (67 + 64 * (s.levels + 3))) = some listed ∧
    let μ := maskOf aes k p.j (digestAt tail 0) s.asks
    (core s (p.book.enter (μ 0).ss (sixOf fun i => μ (1 + i))) (s.last μ) (s.kept μ) (fun i => listed[2 * s.rings.idxOf i]!) false (digestAt tail 1)
      (fun l => digestAt tail (2 + l)) (digestAt tail (s.levels + 2)) fun i y => encode 2 accountRings[i]! ((y.add listed[2 * s.rings.idxOf i + 1]!).add
        (veilOf aes k p.j sm (s.rings.map (accountRings[·]!)) (s.rings.idxOf i)))).run = some (.ok a) := by
  unfold answered
  simp only [bind_ok, lift_ok, lift_run, guard_ok, core, Option.filter_eq_some_iff, decide_eq_true_eq, not_or, not_not, Prod.exists, and_assoc]
  refine exists_congr fun s => and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ⟨?_, ?_⟩)))
  · rintro ⟨_, sm, h, rfl, e⟩
    exact ⟨sm, h, e⟩
  · rintro ⟨sm, h, e⟩
    exact ⟨_, sm, h, rfl, e⟩

end Refine.SeedEngineFirm.Honest.Account
