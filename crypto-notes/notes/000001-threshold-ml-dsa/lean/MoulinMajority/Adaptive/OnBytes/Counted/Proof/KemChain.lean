import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSend
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkRoute
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopJoin
/-! # The certificate of the chain of the solver against ML-KEM -/
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof
open Cost.Data (code)
open MoulinMajority.Counted.Programs (lift joint size_below size_cap size_cut port_tagged CertTo.split Price.at Prices4.at Fees.up)
open MoulinMajority.Counted.Join.Keyed (Top)
open MoulinMajority.Counted.Programs.Part (byTag)
open MoulinMajority.Counted.Forgery (Piece pieceAt pieceOf Tolls far oraWay)
open Adaptive.Code (OraRoutes)
open Counted (Call)
open Chunk (cell_routes size_route routeCode)
export MoulinMajority.Counted.Programs (below pieces counted)
variable {G : Setup} {k : Kit G} {p : Party G × Party G}

/-! ## Fees from the game up, where g pays a permutation, t a call of a hash and ζ a call of the game -/
section
variable (π g t ζ : ℕ)
def gameFees : Fees := ⟨ζ + 2 ^ 15, 0, (2 ^ 35 + 2 ^ 20 * g), 2 ^ 30 + 32 * π + t⟩
def ringFees : Fees := (ringPrices.at π (gameFees π g t ζ)).up
def underSafe : Fees := ⟨(ringFees π g t ζ).move + 2 ^ 29 + 8 * π, 0, (ringFees π g t ζ).sec + 2 ^ 15, 2 ^ 30 + 32 * π + t⟩
def safeFees : Fees := (safePrices.at π (underSafe π g t ζ)).up
def underCore : Fees :=
  ⟨2 ^ 29 + 2 ^ 14 + 16 * π + t, (safeFees π g t ζ).show + 2 ^ 39, (safeFees π g t ζ).sec + 2 ^ 32, (safeFees π g t ζ).ora + 2 ^ 30 + 32 * π⟩
def wireFees : Fees := vaultPrices.at π (corePrices.at π (underCore π g t ζ)).up
variable (k)
def moveBill : ℕ := wirePrice.at π (wireFees π g t ζ) + Counted.width k * placePrice.at π (wireFees π g t ζ) + lift + 84
def startBill (G : Setup) : ℕ := (seatPrice.at π (wireFees π g t ζ) + ringSeat.at π (gameFees π g t ζ)) * (G.n + 1) + 2 ^ 11
end
def fallBits (β M : ℕ) : ℕ := pointBits (2 ^ 20 * (M + 2)) + leakBits β (2 ^ 20 * (M + 2))
theorem sec_up {β b φ} (x : SecretCall G) : (secPort β φ b).fee x + 8 + 2 ^ 20 + 330 ≤ (secPort β φ.up b).fee x := by
  cases x <;> simp only [secPort, port, secFee, Fees.up, lift, Nat.mul_add, Nat.add_mul, Nat.one_mul] <;> omega
theorem low_up {β b φ} (x : StepCall G ⊕ SecretCall G) : (beneathPort β φ b false).fee x + 8 + 2 ^ 20 + 330 ≤ (beneathPort β φ.up b false).fee x := by
  rcases x with ((_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _) | x
  case inr => exact sec_up (β := β) (b := b) x
  all_goals simp only [beneathPort, port, Code.moveFee, Fees.up, lift]; omega
abbrev kemAt : KemZ → ℕ × Val := Sum.elim (Sum.elim (Sum.elim (Sum.elim Empty.elim Empty.elim) pieceAt) (spot 20)) (spot 21)
abbrev kemOf := joint (V' := Parts Circuits.UniformCell) (joint (V' := Parts Circuits.UniformCell)
  (joint (joint (V := Nothing) (V' := Nothing) (fun e => e.elim) fun e => e.elim) pieceOf) fun z => partOf z.2) fun z => partOf z.2
theorem chain_cert (w : WireCert k) (v : VaultCert k false) (c : CoreCert k) (s : SafeCert k) (r : RingCert k p) (idle : RingIdles)
    (o : OraRoutes (G := G) ⟨⟩ ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩) {M : ℕ} (hM : M < 2 ^ 256) : ∃ (Y : Reduction) (a : Code),
    Y.size ≤ 3 * 2 ^ 33 + 2 ^ 28 ∧ a.size ≤ 2 ^ 14 ∧ ∀ E β π [Lends E G k β π] g [Tolls E g] ζ, ∃ S S',
    Top E 0 Y Call.isOra (topPort β (fallBits β M) 0) (chain k p M noCall noBeneath noSec) (ontoPort E (gamePort ζ) 64 kemAt kemOf)
      (twice' S (counting' (2 ^ 280) S')) hostKeys any shortKey (sized 2) (moveBill k π g (far β g) ζ) (startBill π g (far β g) ζ G) (2 ^ 11) 0 ∧
    (∀ j s t, S j s t → Seen s.2.2.1 t.snd.snd.fst) ∧ Peeks E (2 ^ 280) S' a := by
  obtain ⟨M₁, z₁, w⟩ := w
  obtain ⟨M₂, z₂, v⟩ := v
  obtain ⟨M₃, z₃, c⟩ := c
  obtain ⟨M₄, z₄, s⟩ := s
  obtain ⟨a, za, M₅, z₅, r⟩ := r
  obtain ⟨ci, idle, zi⟩ := idle
  obtain ⟨co, o, zo⟩ := o
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 20 * (M + 2) < 2 ^ 290 := by omega
  have n₅ : 2 ^ 280 < 2 ^ 290 := by omega
  refine ⟨below (below (below (below (M₁.limited' M (.num 0)) M₂) ((pieces M₃ .id co).limited' (2 ^ 20 * (M + 2)) bySide))
    ((pieces M₄ .id (routeCode 20)).limited' (2 ^ 20 * (M + 2)) (byTag secReplies))) ((pieces M₅ .id (routeCode 21)).limited' (2 ^ 280) ci),
    a, ?_, za, fun E β π L g _ ζ => ?_⟩
  · have a₁ := size_cap (M := M₁) (c := .num 0) n₁ (by decide)
    have a₃ := size_cap (M := pieces M₃ .id co) n₃ size_none.2.2
    have a₄ := size_cap (M := pieces M₄ .id (routeCode 20)) n₃ (size_none.2.1.trans (by norm_num))
    have a₅ := size_cap (M := pieces M₅ .id (routeCode 21)) n₅ (zi.trans (by norm_num))
    have b₃ := size_cut (M := M₃) (c := .id) (by decide) zo
    have b₄ := size_cut (M := M₄) (c := .id) (by decide) (size_route (tag := 20) (by decide))
    have b₅ := size_cut (M := M₅) (c := .id) (by decide) (size_route (tag := 21) (by decide))
    have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
    exact (step (step (step (step le_rfl)))).trans (by omega)
  have big := L.large
  obtain ⟨t, ht⟩ : ∃ t, far β g = t := ⟨_, rfl⟩
  have wide : 2 ^ 10 ≤ fallBits β M := by unfold fallBits pointBits; omega
  obtain ⟨S₅, r, peeks⟩ := r E β π 0 nofun (gameFees π g t ζ) _ 0 n₅
  obtain ⟨_, s, seen⟩ := s E β π 0 nofun (underSafe π g t ζ) _ (2 ^ 10 + 14) n₃ (fallBits β M) (Nat.le_add_left ..)
  obtain ⟨_, c⟩ := c E β π 0 nofun (underCore π g t ζ) _ (2 ^ 10 + 44) n₃ (fallBits β M) _ (Nat.le_add_right ..) le_rfl
  obtain ⟨_, v⟩ := v E β π 0 nofun (corePrices.at π (underCore π g t ζ)).up 0 (2 ^ 10 + 74) (by norm_num) Win any (fallBits β M)
  obtain ⟨_, w⟩ := w E β π 0 nofun (wireFees π g t ζ) _ (2 ^ 10 + 90) n₁ Win any (fallBits β M)
  have route (tag) (h : tag < 256) {f f'} (e : 2 ^ 35 + 2 ^ 20 * g ≤ f) (e' : 2 ^ 30 + 32 * π + t ≤ f') :=
    cell_routes (E := E) (g := g) (tag := tag) h (β := β) (f := f) (f' := f') e (by omega)
  have r₄ := route 20 (by decide) (f := (underSafe π g t ζ).sec) (f' := (underSafe π g t ζ).ora) (by
    simp only [underSafe, ringFees, ringPrices, gameFees, Fees.up, Prices4.at, Price.at]; omega) le_rfl
  have r₃ := o E β π g t 0 ht.le (underCore π g t ζ).move (by simp only [underCore, MoulinMajority.Counted.Programs.Lin.at]; omega)
  have u₄ := resends_ring (E := E) (G := G) (β := β) (φ := underSafe π g t ζ) (ψ := ringFees π g t ζ) (by simp only [underSafe]; omega) le_rfl
  have u₃ := resends_sec (E := E) (G := G) (β := β) (b := fallBits β M) (φ := underCore π g t ζ) (ψ := safeFees π g t ζ) le_rfl le_rfl
    (by simp only [underCore]; omega)
  have f₅ (x : Flagged G) : 2 ^ 28 ≤ (ringPort β (ringPrices.at π (gameFees π g t ζ))).fee x + 8 ∧
      (ringPort β (ringPrices.at π (gameFees π g t ζ))).fee x + 8 + Nat.size (2 ^ 280) + 32 ≤ (ringPort β (ringFees π g t ζ)).fee x := by
    simp only [ringPort, port, ringFees, ringPrices, Fees.up, Prices4.at, Price.at, lift, Nat.size_pow]; split_ifs <;> omega
  have r₅ := route 21 (by decide) (f := (gameFees π g t ζ).sec) (f' := (gameFees π g t ζ).ora) le_rfl le_rfl
  have u₅ : MoulinMajority.Counted.Programs.Resends E (gamePort (gameFees π g t ζ).move) (gamePort ζ) .id := resends_game
  rw [ht, moveBill, startBill, Nat.add_mul]
  change Cert' _ _ _ _ _ (vaultPort β (wireFees π g t ζ) _) _ _ _ _ _ _ _ _ _ at v
  rw [safeFees] at u₃
  have f₄ := sec_up (G := G) (β := β) (b := fallBits β M) (φ := safePrices.at π (underSafe π g t ζ))
  have f₃ := low_up (G := G) (β := β) (b := fallBits β M) (φ := corePrices.at π (underCore π g t ζ))
  obtain ⟨b, f, s₁, s₅, ψ₂, ψ₃, χ₃, φ₃, ψ₄, χ₄, φ₄, ψ₅, χ₅, φ₅, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, d₁, d₂, d₃, d₄⟩ : ∃ b f s₁ s₅ ψ₂ ψ₃ χ₃ φ₃ ψ₄ χ₄ φ₄ ψ₅ χ₅ φ₅,
      fallBits β M = b ∧ wirePrice.at π (wireFees π g t ζ) + Counted.width k * placePrice.at π (wireFees π g t ζ) = f ∧
      seatPrice.at π (wireFees π g t ζ) * (G.n + 1) = s₁ ∧ ringSeat.at π (gameFees π g t ζ) * (G.n + 1) = s₅ ∧ wireFees π g t ζ = ψ₂ ∧
      (corePrices.at π (underCore π g t ζ)).up = ψ₃ ∧ corePrices.at π (underCore π g t ζ) = χ₃ ∧ underCore π g t ζ = φ₃ ∧
      (safePrices.at π (underSafe π g t ζ)).up = ψ₄ ∧ safePrices.at π (underSafe π g t ζ) = χ₄ ∧ underSafe π g t ζ = φ₄ ∧ ringFees π g t ζ = ψ₅ ∧
      ringPrices.at π (gameFees π g t ζ) = χ₅ ∧ gameFees π g t ζ = φ₅ :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [e₁, e₂] at w
  rw [e₃, d₃] at r
  rw [e₀, e₁, e₂, e₃]
  rw [e₅] at v f₃
  rw [e₈] at u₃ f₄
  rw [e₆] at c f₃
  rw [e₉] at s f₄
  rw [d₃] at f₅
  simp only [e₀, e₄, e₇, d₁, d₂, d₄] at w v c s r u₃ u₄ u₅ r₃ r₄ r₅ f₃ f₄ f₅ wide
  have r' : Cert' _ _ _ _ _ (ringPort β ψ₅) _ _ _ _ _ _ _ _ _ := ((CertTo.split (L := ringM k p) (V' := Parts Circuits.UniformCell)
    (route := Stored.way) (ν := fun z => Stored.Part.law z.2) r u₅ r₅).limited (d := fun x => x.2.idle) (c := ci) fun x v _ ⟨_, e, h, _⟩ =>
      (idle G E β x v (Sum.inl.inj e ▸ h)).le (f₅ x).1).more (fee := (ringPort β ψ₅).fee) (fun x => (f₅ x).2)
      (start' := s₅ + 300) (out' := fun _ => 2 ^ 10 + 14) (by rw [Nat.size_pow]; omega) fun _ => le_rfl
  have s' := counted (U := secPort β ψ₄ b) (d := noSec) (fee := fun x => (secPort β χ₄ b).fee x + 8)
    (CertTo.split (L := safeM k) (V' := Parts Circuits.UniformCell) (route := Stored.way) (ν := fun z => Stored.Part.law z.2) s u₄ r₄) n₃
    (no_sec wide) f₄
  have c' := counted (U := beneathPort β ψ₃ b false) (d := noBeneath) (fee := fun x => (beneathPort β χ₃ b false).fee x + 8)
    (CertTo.split (L := core Solvers.mute) (route := oraWay) (ν := Piece.law) c u₃ r₃) n₃ (no_beneath wide) f₃
  have w' := counted (U := topPort β b (f + lift)) (d := noCall) (c := .num 0) (fee := fun _ => f) w n₁
    (fun x _ h _ => MoulinMajority.Counted.Programs.Part.ev_zero (no_call x h)) fun _ => by simp only [topPort, lift]; omega
  have top : Top E 0 _ Call.isOra (topPort β b 0) _ _ _ _ _ _ _ (f + lift) _ _ _ := ⟨fun _ _ h => h.2.1, w'⟩
  have up := ((top.below v port_tagged le_rfl).below c' port_tagged (by omega)).below s' port_tagged (by omega)
  refine ⟨_, S₅, (up.below r' port_tagged le_rfl).more (by omega) (by omega) (by omega), ?_, peeks⟩
  rintro j s t ⟨_, _, -, -, h⟩
  exact seen _ _ _ _ h.2.2
end MoulinMajority.Adaptive.OnBytes.Code.Solver
