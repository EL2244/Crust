import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Statement
import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Step
import Refine.MoulinSealedBound.Moves.Witness.Main
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Draws
/-! # The state of the code depends on the tables -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes)
open Refine.Moulin (Tables Rest upper Point)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread)
open scoped ENNReal
open Refine.Moulin (keyHashAt)

theorem start_refused {S : MoulinMajority.Setup} (o pk i p parts s) (key : MoulinMajority.KeyInfo) (b m m') {R k n nm} (h : MoulinMajority.Sealed.OnBytes.Moves.Making.shape (G := S) parts m m' = some (.reshare R k n, nm))
    (ne : parts.getD 7 [] ≠ Hop.eval o (MoulinMajority.Sealed.OnBytes.Moves.Making.keyHash (G := S) key)) : Hop.eval o (MoulinMajority.Sealed.OnBytes.Moves.Making.startOn pk i p parts s (some key) b m m') = .copy p p := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.Making.startOn
  rw [h]
  split_ifs
  · exact (Hop.eval_map ..).trans (if_neg fun c => ne c.1)
  · rfl
theorem again_one {G : Setup} {T : Site} {X : Tables} {i : Party G} {s : Store G} {x z} (h : Moves.step (old T) X s.2.pk i s.2.seed s.1.2 {} x = some z) : again T X i s [x] = some z.2 := by
  simp only [again, Option.bind_some, coded, h, Option.map_some]
theorem needsCalls_holds : NeedsCalls := fun G T K ρ redo seeds S key n hS inj ok h => by
  let key₀ := key.down; let pk := publicKeys (gear K G) seeds
  have ok₀ : (MoulinMajority.Task.reshare (G := G.static ∅) S key₀ n).Ok := (MoulinMajority.Adaptive.up_ok _).1 ok
  obtain ⟨i, hi⟩ := ok₀.2.2.2.2.2
  let table (v : Bytes → Dig) : Refine.Moulin.Drawn := fun | .inr (.hash y) => v y | z => (Point.dist z).support_nonempty.some
  let input (m : ℕ) : Bytes := MoulinMajority.encode [MoulinMajority.label "cohort", (old T).bytes (G := G.static ∅) pk m]
  let d₁ := table fun y => if y = input n then fun _ => 1 else fun _ => 0
  let d₂ := table fun _ _ => 2
  let X₁ := tablesOf K ρ d₁; let X₂ := tablesOf K ρ d₂
  let named : Bytes := List.replicate 64 0
  have apart (j : Party G) (e : List.ofFn (X₁.hashOf "cohort" [(old T).bytes (G := G.static ∅) pk (G.committee j)]) = List.ofFn (X₁.hashOf "cohort" [(old T).bytes (G := G.static ∅) pk n])) :
      G.committee j = n := by
    have e : (if input (G.committee j) = input n then (fun _ => 1 : Dig) else fun _ => 0) = if input n = input n then fun _ => 1 else fun _ => 0 := List.ofFn_injective e
    rw [if_pos rfl] at e
    split_ifs at e with c
    · exact congrArg Subtype.val (MoulinMajority.Sealed.OnBytes.Moves.Making.cohort_inj (G := G.static ∅) (T := old T) (pk := pk) (fun j => hS.sized.key _) inj
        (a₁ := ⟨G.committee j, mem_image_of_mem _ (mem_univ j)⟩) (a₂ := ⟨n, mem_image.2 ⟨i, mem_univ _, (mem_filter.1 hi).2⟩⟩) (congrArg MoulinMajority.Fun.hash c))
    · exact absurd (congrFun e 0) (by decide)
  obtain ⟨y, w₁, s, b, u, e₁, -, -, p₁⟩ := (Moves.starts (G.static ∅) (old T) X₁ seeds 0 S key₀ n named i 0 0 hS.old ok₀ inj apart (List.length_replicate ..)).1 hi
  let M₁ := Moves.Start.machine (G := G.static ∅) (old T) X₁ seeds i 0; let M₂ := Moves.Start.machine (G := G.static ∅) (old T) X₂ seeds i 0
  obtain ⟨sl, dc⟩ := Moves.Start.short (M := M₁) hS.old.laid.ok ok₀ (List.length_replicate (n := 64) (a := 0)) fun m => X₁.hashOf "cohort" [(old T).bytes (G := G.static ∅) pk m]
  generalize hp : MoulinMajority.Sealed.OnBytes.Moves.Making.written (fun m => List.ofFn (X₁.hashOf "cohort" [(old T).bytes (G := G.static ∅) pk m])) named (keyHashAt X₁ key₀) (.reshare (G := G.static ∅) S key₀ n) = parts at sl dc
  have e₁ : Moves.step (old T) X₁ pk i (seeds i) 0 {} (.inr (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀))) = some (y, w₁) := by rw [← hp]; exact e₁
  have short : Short (G := G) (.inr (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀))) := ⟨sl, fun _ => by rw [Refine.Moulin.part, dc, ← hp]; exact List.length_replicate ..⟩
  obtain ⟨Mv, -, hv⟩ := Moves.moving_holds _ M₂ hS.old
  obtain ⟨w₂, e₂, -, e₃⟩ := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 (Moves.Start.wallet (old T) X₂ seeds i 0) {} {} 0 _ 0 0 (some key₀) short (if_pos (.inl rfl)) ⟨rfl, rfl⟩
    ⟨rfl, .nil, fun _ => .none⟩
  have od : M₂.order {} (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀)) = .copy 0 0 := by
    have rd := MoulinMajority.Sealed.OnBytes.Moves.Making.reads (G.static ∅) (.reshare S key₀ n) (fun m => List.ofFn (X₁.hashOf "cohort" [(old T).bytes (G := G.static ∅) pk m])) named (keyHashAt X₁ key₀) hS.old.laid.ok ok₀
      (List.length_replicate ..)
    have seven : parts.getD 7 [] = keyHashAt X₁ key₀ := by rw [← hp]; rfl
    have one : parts.getD 1 [] = [3] := by rw [← hp]; rfl
    rw [hp] at rd
    rw [Moves.Machine.order, MoulinMajority.Sealed.OnBytes.Moves.Making.order, dc]
    simp only [Option.getD_some, one]
    refine start_refused _ _ _ _ _ _ key₀ _ key₀.committee (G.committee i) (((mem_filter.1 hi).2 : G.committee i = n) ▸ rd) fun e => ?_
    have low (w l) : X₁.hashOf w l ≠ fun _ => 2 := fun u => by
      have u : (if MoulinMajority.encode (MoulinMajority.label w :: l) = input n then (fun _ => 1 : Dig) else fun _ => 0) = fun _ => 2 := u
      split_ifs at u <;> exact absurd (congrFun u 0) (by decide)
    have two : Hop.eval M₂.octet (MoulinMajority.Sealed.OnBytes.Moves.Making.keyHash key₀) = List.ofFn (fun _ => 2 : Dig) :=
      (pure_inj ((Hop.fixed_eval M₂.octet (p := MoulinMajority.Sealed.OnBytes.Moves.Making.keyHash key₀) fun _ _ _ => trivial).symm.trans (Moves.Start.keyed (M := M₂) key₀))).trans rfl
    have e := (seven.symm.trans e).trans two
    rw [keyHashAt] at e
    exact low _ _ (List.ofFn_injective e)
  have p₂ : w₂.2.procs 0 = none := by
    rw [od] at e₃
    have := e₃.procs 0
    generalize w₂.2.procs 0 = q at this
    have z : (M₂.runs (Moves.Start.wallet (old T) X₂ seeds i 0) (MoulinMajority.Sealed.OnBytes.Moves.Desk.step M₂.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire _) {} (.inr (.copy 0 0)))).1.2.procs 0 = none := by
      simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.step, update_eq_self, ite_self]; rfl
    rw [z] at this; cases this; rfl
  have a₁ := h.2 d₁ i 0 0 seeds [.inr (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀))] w₁ (by simpa using short) (again_one (z := (y, w₁)) e₁)
  have a₂ := h.2 d₂ i 0 0 seeds [.inr (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀))] w₂.2 (by simpa using short) (again_one e₂)
  have pl := h.1 i ((0, 0), { seed := seeds i, pk := pk }) [.inr (.open 0 (MoulinMajority.encode parts) 0 0 (some key₀))]
  generalize redo i _ _ = r at a₁ a₂ pl
  cases r with
  | ret z => rw [← pure_inj a₁, pure_inj a₂, p₂] at p₁; cases p₁
  | draw => exact pl
  | ask => exact absurd pl.2.1 (by simp)
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
