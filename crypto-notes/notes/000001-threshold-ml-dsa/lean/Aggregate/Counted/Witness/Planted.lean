import Aggregate.Counted.Statement.Planted
import Aggregate.Counted.Witness.Trim
/-! # Witnesses for the counted reductions of forms with a digest -/
noncomputable section
namespace Aggregate.Planted.Witness
open Classical Common Cost Form
open Cost.Data (code)
open Forgers (Signs leaves_via)
open Forgers.Witness (cut Within Gives cut_calls cut_sends cut_leaves bind_leaves leaves_each leaves_any cut_served)
variable {X : Setting} {U : ℕ}

/-! ## Claims -/
/-- The player that ends with `y` at once at a key, a salt or a reply of more than `κ` bits. -/
def trim (κ : ℕ) (y : X.Y) (B : Player X U) : Player X U := fun i =>
  if (∀ j, (code (i.1 j)).size ≤ κ) ∧ (code i.2).size ≤ κ then cut κ y (B i) else .ret y
/-- The caps, on keys, salts and replies of at most `κ` bits alone. -/
def CappedShort (κ : ℕ) (B : Player X U) (x : Caps) : Prop := ∀ i, (∀ j, (code (i.1 j)).size ≤ κ) ∧ (code i.2).size ≤ κ →
  Within κ (fun y => (y matches .inl (.inl (.inl _)) | .inl (.inl (.inr (.inl _)))).toNat) (B i) x.q ∧
  Within κ (fun y => (y matches .inl (.inr _)).toNat) (B i) x.r ∧
  Within κ (fun y => y.isRight.toNat) (B i) x.n ∧ Within κ (fun y => true.toNat * (code y).size) (B i) x.t ∧
  Gives κ (fun y => (code y).size ≤ x.o) (B i) ∧ (∀ u, Within κ (fun y => (asks u y).toNat) (B i) x.k) ∧
  Within κ (fun y => (y matches .inl (.inl (.inr (.inr _)))).toNat) (B i) x.g ∧ Within κ (fun y => (signs y).toNat * (code y).size) (B i) x.m
/-- A player that stops at a long key or reply loses nothing, and it meets the caps that the first player keeps on short ones. -/
def Trimmed : Prop := ∀ (X : Setting) κ c s v, X.Fits κ c s v → ∀ U (B : Player X U) y,
  advantage (reader (trim κ y B)).whole.machine = advantage (reader B).whole.machine ∧
    ∀ x, CappedShort κ B x → (code y).size ≤ x.o → Capped (trim κ y B) x
/-- A player that asks for one signature. -/
def once (X : Setting) : Player X 1 := fun _ => .ask (.inl (.inl (.inl (0, [7])))) fun _ => .ret (choice X.someOut)
/-- Control: on an input that fits, a program that answers each move by a pair of zeros, which is no code of a reply, meets no
bound around this player. -/
def Answers : Prop := ∀ (X : Setting) (ρ : Role X) p (pk : X.Γ.PK) first ans last ι κ T, (code pk).size ≤ ι → 1 ≤ κ →
  ¬ Runs ρ p X.Γ.PK (Signs X.Γ) ⟨first, ans, .pair (.pair (.num 0) (.num 0)) (.num 0), last⟩ (once X) ι κ T
/-- Control: the price of a call below counts the calls. A program that asks twice for one move meets no bound with one price. -/
def Counts : Prop := ∀ (X : Setting) (ρ : Role X) (p : Prices) (pk : X.Γ.PK) ι κ T, (code pk).size ≤ ι → 1 ≤ κ →
  ∃ ζ, ∀ first ans c last, ¬ Runs ρ { p with request := ζ } X.Γ.PK (Signs X.Γ)
    ⟨first, ans, .comp c (.pair (.comp .ask (.pair (.num 1) (.num 1))) (.comp .ask (.pair (.num 1) (.num 1)))), last⟩
    (once X) ι κ (T + 1 * ζ)

/-! ## Proofs -/
theorem trimmed : Trimmed := fun X κ c s v fits U B y => ⟨by
  refine congrArg chance (bind_leaves (fun keys hk => congrArg (Prog.bind _) (funext fun T => congrArg (Prog.bind _) (funext fun s₀ =>
    congrArg (Prog.bind · _) (congrArg (Prog.bind · _) ?_)))) (leaves_each fits.keys U))
  have short : (∀ i, (code (pub keys i)).size ≤ κ) ∧ (code s₀).size ≤ κ := ⟨fun i => (le_pair (hk i)).1, fits.short.2.2.2.1.2 _⟩
  change ((((X.said <$> Prog.via _ (trim κ y B (pub keys, s₀))).via _).serve _ _).bind _).serve _ _ =
    ((((X.said <$> Prog.via _ (B (pub keys, s₀))).via _).serve _ _).bind _).serve _ _
  rw [trim, if_pos short, Forgers.Witness.via_map, Forgers.Witness.via_map, Forgers.Witness.via_via, Forgers.Witness.via_via, serve_map, serve_map, Law.map_bind, Law.map_bind]
  refine cut_served _ _ _ (fun x L w => ?_) _ _ _ _
  rcases x with ((x | i | x) | x) | x
  · exact Ladder.leaves_bind (fun _ u => u) (Ladder.leaves_bind (fun _ u => u) (leaves_via (fits.signed _ _)))
  · exact (le_pair (hk i)).2
  · exact leaves_any (fun r => fits.short.2.2.2.1.2 _) _
  · exact leaves_any (fun r => fits.short.2.2.1.2 _) _
  · exact leaves_any (fun r => fits.short.1.2 _) _, fun x h hy i => by
  unfold trim
  split_ifs with k
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h i k
    exact ⟨cut_calls h1, cut_calls h2, cut_calls h3, cut_sends h4, cut_leaves (P := fun y => (code y).size ≤ x.o) hy h5,
      fun u => cut_calls (h6 u), cut_calls h7, cut_sends h8⟩
  · exact ⟨trivial, trivial, trivial, trivial, hy, fun _ => trivial, trivial, trivial⟩⟩
/-- Some path ends, and tolls only add. -/
theorem ends_some {β : Type} {E : Library} {P : β → ℕ → Prop} {κ : ℕ} (hκ : 1 ≤ κ) : ∀ {p : Cost.Run β} {m},
    Ends (Signs X.Γ) E κ P p m → ∃ r m', m ≤ m' ∧ P r m'
  | .ret _, _, h => ⟨_, _, le_rfl, h⟩
  | .draw l _, _, h => let ⟨x, hx⟩ := l.support_nonempty; ends_some hκ (h x hx)
  | .ask (.inl _) _, _, h => by
    obtain ⟨_ | x, e⟩ := h.1
    · contradiction
    · obtain ⟨r, m, u, v⟩ := ends_some hκ (h.2 (.inr x) e none hκ)
      exact ⟨r, m, (Nat.le_add_right _ _).trans u, v⟩
  | .ask (.inr z) _, _, h =>
    let ⟨x, hx⟩ := (E.law z.1 z.2).support_nonempty; let ⟨r, m, u, v⟩ := ends_some hκ (h x hx); ⟨r, m, (Nat.le_add_right _ _).trans u, v⟩
theorem answers : Answers := fun X ρ p pk first ans last ι κ T hι hκ h => by
  obtain ⟨r, m, -, -, -, -, u⟩ := ends_some hκ (h pk hι)
  obtain ⟨_ | f, e⟩ := u.2.1.1
  · cases e
  · exact absurd (Val.num.inj (Val.pair.inj e).1) (by decide)
theorem counts : Counts := fun X ρ p pk ι κ T hι hκ => ⟨T + 1, fun first ans c last h => by
  have e : code (.inr [] : Empty ⊕ Bytes) = .pair (.num 1) (.num 1) := rfl
  obtain ⟨r, m, -, -, -, -, one⟩ := ends_some hκ (h pk hι)
  obtain ⟨r', m', u, v, -⟩ := ends_some hκ ((one.2 (.inr []) e none hκ).2 (.inr []) e none hκ)
  change _ + (T + 1) + (T + 1) ≤ _ at u
  omega⟩
end Aggregate.Planted.Witness
