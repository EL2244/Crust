import Flurry.Model.BridgeSetup
import Flurry.Model.Proof.Bridge.ListHash
/-! # The model's strings are apart, and the calls of the wrapper of the full game are counted -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
open Nilas (formatted le)
variable {W : Scene} {w : ℕ} (Λ : Lasting)

/-! ## The strings -/
theorem mem_listed {D : Finset (Seat W)} (j : Seat W) : num j ∈ listed D ↔ j ∈ D := by
  have := in_num j
  simp only [listed, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  exact ⟨fun ⟨_, i, hi, e⟩ => num_injective e ▸ hi, fun h => ⟨⟨this.1, by have := this.2; omega⟩, j, h, rfl⟩⟩
theorem listed_small (ok : W.Ok) (D : Finset (Seat W)) : (listed D).length < 256 ∧ ∀ j ∈ listed D, j < 256 := by
  have n : W.L.n ≤ 128 := ok.1.2.2.1
  refine ⟨(List.length_filter_le _ _).trans_lt (by rw [List.length_range']; omega), fun j hj => ?_⟩
  have := (List.mem_range'_1.1 (List.mem_filter.1 hj).1).2
  omega
theorem le_one_inj {i j : ℕ} (hi : i < 256) (hj : j < 256) (e : le 1 i = le 1 j) : i = j := by
  rw [← digits_le 1 i (by omega), ← digits_le 1 j (by omega), e]

theorem apart_of (ok : W.Ok) : Apart W := fun Λ h => by
  have n : W.L.n ≤ 128 := ok.1.2.2.1
  refine ⟨fun r hr r' hr' e => ?_, fun x x' e => ?_, fun r x e => ?_⟩
  · simp only [strings, formatted, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨hD, e⟩ := setBytes_inj (listed_small ok _) (listed_small ok _) e
    obtain ⟨hk, e⟩ := List.append_inj e (by simp)
    obtain ⟨hp, ht⟩ := List.append_inj e (hr.trans hr'.symm)
    have : r.D = r'.D := Finset.ext fun j => by rw [← mem_listed, ← mem_listed, hD]
    have hk' : r.kid = r'.kid := List.ofFn_injective hk
    cases r; cases r'; cases this; cases hk'; cases hp; cases ht; rfl
  · simp only [strings, formatted, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨h1, e⟩ := List.append_inj e (by simp [le_length])
    obtain ⟨h2, e⟩ := List.append_inj e (by simp [le_length])
    have b (j : Seat W) : num j < 256 := by have := (in_num j).2; omega
    exact Prod.ext (num_injective (le_one_inj (b _) (b _) h1)) (Prod.ext (num_injective (le_one_inj (b _) (b _) h2)) e)
  · simp only [strings, formatted, List.cons.injEq, true_and, List.cons_append] at e
    exact absurd e.1 (by decide)

/-! ## The counts -/
/-- A mark of the full game's moves: those of the set-up bear the mark of a vouch. -/
def moveMark (M : Marks) : Upper Λ W → Bool | .core x => M.fn x | _ => M.vouch
/-- The most marked moves that the wrapper sends for a move. -/
def costFull (M : Marks) : Full W → ℕ | .core x => cost M x | _ => M.vouch.toNat

theorem upMove_calls (M : Marks) (x : Call W.G ⊕ ℕ) : (upMove Λ x).Calls (moveMark Λ M) (1 * (upMark M.fn x).toNat) := by
  rcases x with x | κ <;> exact (Prog.Calls.call _).mono (Nat.one_mul _).ge

theorem PCalls.set {σ Q : Type} {R : Q → Type} {o : Q → Bool} (s : σ) (n : ℕ) : PCalls (R := R) o (set s : Act σ R PUnit) n :=
  fun _ => Prog.Calls.pure _ _

theorem relay_calls (M : Marks) (ek₀ : Seat W → Bytes) (x : Full W) :
    PCalls (moveMark Λ M) (relay Λ ek₀ x) (costFull M x) := by
  cases x with
  | core x =>
    refine PCalls.bind0 (PCalls.get 0) fun s => ?_
    split
    · refine PCalls.bind0 (PCalls.test _ 0) fun _ => PCalls.spend (k := cost M x) (.up ?_) le_rfl fun r =>
        PCalls.bind0 (PCalls.set _ 0) fun _ => PCalls.need _ _
      exact (Prog.Calls.via (upMove_calls Λ M) (sim_calls _ M x _)).mono (Nat.one_mul _).le
    · refine PCalls.spend (k := cost M x) (.up ?_) le_rfl fun r => PCalls.need _ _
      cases x <;> first | exact Prog.Calls.call (o := moveMark Λ M) (Setup.Move.core _) | trivial
  | list h vk ek =>
    exact PCalls.bind0 (PCalls.test _ 0) fun _ => PCalls.spend (PCalls.call _) le_rfl fun _ =>
      PCalls.bind0 (PCalls.need _ 0) fun _ => PCalls.bind0 (PCalls.modify _ 0) fun _ => PCalls.pure _ _
  | join i column =>
    refine PCalls.bind0 (PCalls.get 0) fun s => PCalls.bind0 (PCalls.test _ 0) fun _ => ?_
    split
    · refine PCalls.spend (PCalls.call _) le_rfl fun _ => ?_
      split
      · exact PCalls.bind0 (PCalls.modify _ 0) fun _ => PCalls.pure _ _
      · exact PCalls.pure _ _
    · exact PCalls.pure _ _
  | other i m => exact PCalls.spend (PCalls.call _) le_rfl fun _ => PCalls.need _ _

def Memo.first : Memo W := ⟨none, ∅, ∅, ⟨0, fun _ => none⟩⟩
theorem liftFull_eq (𝒪 : Opponent W w) (i) :
    liftFull Λ 𝒪 i = (fun r => handOver Λ r.1) <$> (𝒪 i).serve (fun x => (relay Λ i.2.2 x).run) .first := by
  rw [liftFull, ← bind_pure_comp]; rfl

theorem calls_liftFull (𝒪 : Opponent W w) (i) (M : Marks) {o : Full W → Bool} {k m : ℕ}
    (hk : ∀ x, costFull M x ≤ k * (o x).toNat) (h : (𝒪 i).Calls o m) : (liftFull Λ 𝒪 i).Calls (moveMark Λ M) (k * m) := by
  rw [liftFull_eq]
  exact (Prog.Calls.serve (fun x s => (relay_calls Λ M _ x s).mono (hk x)) h _).map

theorem hash_move : (Setup.Move.isHash : Upper Λ W → Bool) = moveMark Λ .hash := by
  funext x; cases x with
  | core x => cases x <;> rfl
  | _ => rfl

theorem relay_hash (ek₀ : Seat W → Bytes) (s : Memo W) :
    (∀ x, (relay Λ ek₀ (.core (.g x))).run s = (·, s) <$> call (R := Setup.Move.Reply) (Setup.Move.core (.g x))) ∧
    ∀ y, (relay Λ ek₀ (.core (.h y))).run s = (·, s) <$> call (R := Setup.Move.Reply) (Setup.Move.core (.h y)) := by
  obtain ⟨_ | lh, s⟩ := s
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor <;> intro <;>
      simp only [relay, Flurry.act_run_bind, Flurry.get_run, Flurry.test_run, pure_bind, Move.Open, if_true] <;> rfl

theorem countsFull_of (ok : W.Ok) : CountsFull W := by
  intro Λ w 𝒪
  have two : 2 ≤ W.L.n := ok.1.1.trans ok.1.2.1
  refine ⟨fun qS qD v h i => ⟨?_, ?_, ?_⟩, fun i q h => ?_, fun r hF => ?_⟩
  · refine (calls_liftFull Λ 𝒪 i .other (fun x => ?_) (h i).1).of_le fun x => ?_
    · cases x with
      | core x => cases x <;> simp [costFull, Full.mark, cost, Marks.other, Move.isHash] <;> omega
      | _ => simp [costFull, Full.mark, Marks.other]
    · cases x with
      | core x => cases x <;> exact id
      | _ => exact id
  · rw [← Nat.one_mul qD]
    refine (calls_liftFull Λ 𝒪 i .draw (fun x => ?_) (h i).2.1).of_le fun x => ?_
    · cases x with
      | core x => cases x <;> simp [costFull, Full.mark, cost, Marks.draw, Move.isDraw]
      | _ => simp [costFull, Marks.draw]
    · cases x with
      | core x => cases x <;> exact id
      | _ => exact id
  · rw [← Nat.one_mul v]
    refine (calls_liftFull Λ 𝒪 i .shown (fun x => ?_) (h i).2.2).of_le fun x => ?_
    · cases x with
      | core x => cases x <;> simp [costFull, Full.mark, cost, Marks.shown, Move.isReveal]
      | _ => simp [costFull, Marks.shown]
    · cases x with
      | core x => cases x <;> exact id
      | _ => exact id
  · rw [hash_move, ← Nat.one_mul q]
    refine calls_liftFull Λ 𝒪 i .hash (fun x => ?_) h
    cases x with
    | core x => cases x <;> simp [costFull, Full.mark, cost, Marks.hash, Move.isHash]
    | _ => simp [costFull, Marks.hash]
  · have : Nonempty ((Seat W → Bytes) × Memo W) := ⟨fun _ => [], .first⟩
    have := bounds_free (first := fun i : (Rho × Mat) × (Seat W → Bytes) × (Seat W → Bytes) => pure (i, i.2.2, Memo.first))
      (host := fun (x : Full W) (s : (Seat W → Bytes) × Memo W) => (fun r => (r.1, s.1, r.2)) <$> (relay Λ s.1 x).run s.2)
      (last := fun (o : Shown w) _ => pure (handOver (W := W) Λ o))
      (o' := Setup.Move.isHash) (fun x s hx => ?_) (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) hF
    · refine (congrArg ((r.under id 0).Bounds Setup.Move.isHash) (funext fun i => ?_)).mp this
      rw [liftFull_eq, Flurry.around', pure_bind, ← serve_abs (fun s => (i.2.2, s)) (h := fun x => (relay Λ i.2.2 x).run)
        (fun _ _ => rfl), _root_.bind_map_left, ← bind_pure_comp]
    · cases x with
      | core x => cases x with
        | g x => exact ⟨.core (.g x), id, rfl, by rw [(relay_hash Λ _ _).1]; rfl⟩
        | h y => exact ⟨.core (.h y), id, rfl, by rw [(relay_hash Λ _ _).2]; rfl⟩
        | _ => exact absurd hx Bool.false_ne_true
      | _ => exact absurd hx Bool.false_ne_true
    · rw [hash_move]
      refine ((relay_calls Λ .hash s.1 x s.2).mono ?_).map.law
      cases x with
      | core x => cases x <;> first | exact absurd rfl hx | simp [costFull, cost, Marks.hash]
      | _ => simp [costFull, Marks.hash]

end Flurry.Model.Bridge
