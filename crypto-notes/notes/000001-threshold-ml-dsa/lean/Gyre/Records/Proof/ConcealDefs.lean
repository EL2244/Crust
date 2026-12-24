import Gyre.Records.Proof.Split
import Gyre.Records.Proof.InvStep
/-! # The two parts of Conceals -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} (z : Seeds p.N π) (keys : ℕ → Party p → Key)

/-- The inputs at which honest code has a claim on the private table: uniform link keys, the keys of dealers in the batches in
which they dealt, and pad keys whose halves are set. -/
def Mine (s : State p π) (T : Tab₂ p π) : In p π → Prop
  | .kappa k sid i l | .half k sid i l | .tagKey k sid i l | .stream k sid i l =>
    drawn keys sid i l = some k ∧ (s.dealer sid i).isSome
  | x => Private z keys T x
/-- The public table holds such an input. In game 1 only a guess of the adversary puts it there. -/
def Guessed (u : Mem p π × Tab₂ p π) : Prop := ∃ x, Mine z keys u.1.state u.2 x ∧ u.2 (.inl x) ≠ none
variable (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
abbrev hostAt (g : Stage) := under (ro law₂) (host g z keys ω enc Γ H E)
def Mem.start : Mem p π × Tab₂ p π := (⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩, fun _ => none)
abbrev Player (p : Setup) (π : Primitives) := Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π)

/-- One table and game 1 run alike until a guess. -/
def UntilGuess : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) (κ : Keys p) ω (enc : Text p π → Bytes) Γ H E (α : Type)
  (𝒜 : Player p π α) (φ : α → State p π → ℝ≥0∞), Injective enc → z.Apart → (∀ a s, φ a s ≤ 1) →
  mean (lawWith (hostOn z enc Γ H E (keyAt κ)) 𝒜 ((⟨[], [], [], []⟩, .empty), fun _ => none)) (fun r => φ r.1 r.2.1.1) ≤
    mean (lawWith (hostAt z (nth κ) ω enc Γ H E 1) 𝒜 Mem.start) fun r => φ r.1 r.2.1.state + ind (Guessed z (nth κ) r.2)
/-- A guess is rare, over the uniform link keys and the dealers' keys. -/
def GuessRare : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) ω (enc : Text p π → Bytes) Γ H E (α : Type)
  (𝒜 : Player p π α) (Q : ℕ), Injective enc → z.Apart → 𝒜.Calls Sum.isLeft Q →
  (mean (unif (Tag π.seats → Slot π → Key)) fun u => mean (unif (Keys p)) fun κ =>
    mean (lawWith (hostAt { z with uniform := u } (nth κ) ω enc Γ H E 1) 𝒜 Mem.start) fun r =>
      ind (Guessed { z with uniform := u } (nth κ) r.2)) ≤ (4 * Q + 2 * π.slots ^ 2) / 2 ^ 256

theorem table_grows {α : Type} (c : Tabs p π α) {T : Tab₂ p π} {y} (hy : y ∈ (lawWith (ro law₂) c T).support) {w v}
    (e : T w = some v) : y.2 w = some v :=
  lawWith_inv (Inv := fun T => T w = some v) (fun a T h r hr => by
    obtain ⟨e1, e2⟩ := mem_ro _ hr
    by_cases ha : w = a
    · subst ha; simp [e1, e2 v h]
    · simp [e1, ha, h]) _ e y hy
theorem private_kept {x : In p π} (hx : x.Kept) (T T' : Tab₂ p π) : Private z keys T' x ↔ Private z keys T x := by
  cases x <;> first | rfl | exact hx.elim
theorem joined_kept {x : In p π} (hx : x.Kept) (T : Tab₂ p π) :
    joined z keys T x = if Private z keys T x then T (.inr x) else T (.inl x) := by
  cases x <;> first | rfl | exact hx.elim
theorem look_kept (g m) {x : In p π} (hx : x.Kept) (T : Tab₂ p π) :
    (Private z keys T x → look g z keys True m x = priv x) ∧ (¬ Private z keys T x → look g z keys True m x = pub x) := by
  cases x with
  | mask => simp +contextual [look, Private]
  | kappa => simp +contextual [look, Private]
  | _ => exact hx.elim
/-- Honest code in the games, as a reader. -/
def readerAt (g : Stage) (m : Mem p π) : Reader z (Book p.N π × Tab₂ p π) where
  g := under (ro law₂) fun
    | .inl x, b => service p.C True True z x b
    | .inr x, b => (·, b) <$> look g z keys True m x
  bk := Prod.fst
  Val t x v := x.Kept ∧ joined z keys t.2 x = some v
  keeps c t r hr x v hv := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨hv.1, ?_⟩
    have := hv.2
    rw [joined_kept z keys hv.1] at this ⊢
    by_cases h : Private z keys t.2 x
    · rw [if_pos h] at this; rw [if_pos ((private_kept z keys hv.1 _ _).2 h)]; exact table_grows _ hy this
    · rw [if_neg h] at this; rw [if_neg (mt (private_kept z keys hv.1 _ _).1 h)]; exact table_grows _ hy this
  read x t r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine ⟨rfl, fun hx => ?_⟩
    simp only [joined_kept z keys hx]
    by_cases h : Private z keys t.2 x
    · rw [(look_kept z keys g m hx t.2).1 h, priv, lawWith_call] at hw
      obtain ⟨e1, e2⟩ := mem_ro _ hw
      rw [if_pos h, if_pos ((private_kept z keys hx _ _).2 h)]
      exact ⟨⟨hx, by simp [e1]⟩, fun v hv => e2 v hv.2⟩
    · rw [(look_kept z keys g m hx t.2).2 h, pub, lawWith_call] at hw
      obtain ⟨e1, e2⟩ := mem_ro _ hw
      rw [if_neg h, if_neg (mt (private_kept z keys hx _ _).1 h)]
      exact ⟨⟨hx, by simp [e1]⟩, fun v hv => e2 v hv.2⟩
  serve x t r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    dsimp only at hy
    rw [service_shut, lawWith_closed] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact hw
theorem lawWith_inside {α : Type} (g m) (c : Code p π α) (T : Tab₂ p π) : lawWith (ro law₂) (inside g z keys m c) T =
    (lawWith (readerAt z keys g m).g c (m.book, T)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_map]; exact mean_lawWith_serve _ _ _ _ _ φ
/-- The invariant in the games. It does not depend on the game or on the memory that the reader holds. -/
def Sound (u : Mem p π × Tab₂ p π) : Prop := Good (readerAt z keys 1 u.1) enc u.1.state (u.1.book, u.2) ∧
  ∀ (n : ℕ) x, u.1.state.procs[n]? = some x → x.members.isSome → x.out = keys n
end Gyre.Records
