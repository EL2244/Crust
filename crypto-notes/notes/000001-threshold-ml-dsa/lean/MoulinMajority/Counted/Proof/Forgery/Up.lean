import MoulinMajority.Counted.Proof.Forgery.RoomWire
import MoulinMajority.Counted.Proof.Forgery.Ways
import MoulinMajority.Counted.Proof.Programs.LawResend
import MoulinMajority.Counted.Proof.Programs.PlanMore
import MoulinMajority.Counted.Proof.Programs.TopUp
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Resend (resends_move resends_ask)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def shelfOf (t : Val) : Val := t.fst.fst.fst.snd.snd
theorem up_chain (P : UpPrices) {s₁ s₂ s₃ s₄ s₅ s₆ : ℕ} (W : WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : VaultCert k true s₂ P.vault)
    (A : RelayCert k s₃ P.relay P.relayStart P.relaySeat) (S : SimCert k s₄ P.sim P.simEnd) (B : OneCert k s₅ P.one P.oneEnd)
    (C : CoreOfCert k s₆ P.inner P.innerEnd) (O : OraRoutes k P.ora) (F : EvenRoutes k P.whole P.head) {M κ : ℕ} (hM : M < 2 ^ 256)
    (hκ : κ < G.maxKeys) : ∃ Y : Reduction, Y.size ≤ s₁ + 3 * (s₂ + s₃ + s₄ + s₅ + s₆) + 2 ^ 24 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ g₀ [Tolls E g₀] g ζ, far β g₀ ≤ g → near g₀ ≤ ζ → ∀ (low : Lins) u, ∃ R,
      let C (R) (i : _root_.Cost.Rep Mat) := Upper E δ β Y (upChain k M κ) (ontoPort E (askPort β (low.at π g ζ)) 64 upAt upOf) R (sized β) i
        (claimed β) ((P.move low).at π g ζ + P.square * β * β) ((G.n + 1) * (P.seat low).at π g ζ + (P.start low).at π g ζ)
        ((P.last low).at π g ζ + u) u
      C R (fun A w => w = code A) ∧ (∀ j s t, R j s t → (∃ i ≤ 2 ^ 19 * (M + 2),
        namesAt (2 ^ 19 * (M + 2) + 1).size i s.1.1.1.2.2.named (names (shelfOf t)) ∧
        streamsAt (35784 * M) s.1.1.1.2.2.held (streams (shelfOf t))) ∧ t.snd.snd.fst = code (rhoOf s.2.2.2.1, s.2.2.1)) ∧
      ∀ a b, ∃ R', C R' never ∧
        ∀ j s t, R' j s t ↔ R j s t ∧ Since 520 a (names (shelfOf t)) ∧ Since 25600 b (streams (shelfOf t)) := by
  obtain ⟨M₁, z₁, W⟩ := W
  obtain ⟨M₂, z₂, V⟩ := V
  obtain ⟨M₃, z₃, A⟩ := A
  obtain ⟨M₄, z₄, S⟩ := S
  obtain ⟨M₅, z₅, B⟩ := B κ hκ
  obtain ⟨M₆, z₆, C⟩ := C
  obtain ⟨cO, O, zO⟩ := O
  obtain ⟨cF, F, zF⟩ := F
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 19 * (M + 2) < 2 ^ 290 := by omega
  have n₄ : 2 ^ 14 * (M + 2) < 2 ^ 290 := by omega
  have n₅ : 2 ^ 20 * (M + 2) < 2 ^ 290 := by omega
  have n₆ : 2 ^ 21 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨Programs.below (Programs.below (Programs.below (Programs.below (Programs.below (M₁.limited' M no_real.code) M₂)
    ((Programs.pieces M₃ (resends_move k).code cF).limited' (2 ^ 19 * (M + 2)) no_beneath.code))
    (M₄.limited' (2 ^ 14 * (M + 2)) no_move.code)) (M₅.limited' (2 ^ 20 * (M + 2)) no_box.code))
    ((Programs.pieces M₆ (resends_ask k).code cO).limited' (2 ^ 21 * (M + 2)) no_box.code), ?_, fun E β π l δ D g₀ tl g ζ hg hζ low u => ?_⟩
  · have a₁ := size_cap (M := M₁) n₁ ((Sized.out (c := no_real.code)).trans (by norm_num))
    have a₃ := size_cap (M := Programs.pieces M₃ (resends_move k).code cF) n₃ (Sized.out (c := no_beneath.code))
    have a₄ := size_cap (M := M₄) n₄ (Sized.out (c := no_move.code))
    have a₅ := size_cap (M := M₅) n₅ ((Sized.out (c := no_box.code)).trans (by norm_num))
    have a₆ := size_cap (M := Programs.pieces M₆ (resends_ask k).code cO) n₆ ((Sized.out (c := no_box.code)).trans (by norm_num))
    have b₃ := size_cut (M := M₃) ((Sized.out (c := (resends_move k).code)).trans (by norm_num)) zF
    have b₆ := size_cut (M := M₆) ((Sized.out (c := (resends_ask k).code)).trans (by norm_num)) zO
    have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (Programs.below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
    exact (step (step (step (step (step le_rfl))))).trans (by omega)
  have big := l.large
  obtain ⟨ψ₇, d₇⟩ : ∃ φ, low.at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₆, e₆⟩ : ∃ φ, (P.underInner low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₆, d₆⟩ : ∃ φ, (P.overInner low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₅, d₅⟩ : ∃ φ, (P.overOne low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₄, d₄⟩ : ∃ φ, (P.overSim low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨φ₃, e₃⟩ : ∃ φ, (P.underRelay low).at π g ζ = φ := ⟨_, rfl⟩
  obtain ⟨ψ₃, d₃⟩ : ∃ φ, (P.overRelay low).at π g ζ = φ := ⟨_, rfl⟩
  have f₆ : ψ₇.move + 2 ^ 29 + 8 * π ≤ φ₆.move ∧ ψ₇.ora + 2 ^ 29 + 8 * π + P.ora.at π g ζ ≤ φ₆.ora := by
    simp only [← d₇, ← e₆, UpPrices.underInner, Lins.at, Lin.add_at, Lin.plus_at]; omega
  have g₆ : ψ₆ = (P.inner.at π φ₆).up := by rw [← d₆, ← e₆, UpPrices.overInner, Lins.up_at, Prices4.on_at]
  have g₅ : ψ₅ = (P.one.at π ψ₆).up := by rw [← d₅, ← d₆, UpPrices.overOne, Lins.up_at, Prices4.on_at]
  have g₄ : ψ₄ = (P.sim.at π ψ₅).up := by rw [← d₄, ← d₅, UpPrices.overSim, Lins.up_at, Prices4.on_at]
  have f₃ : ψ₄.move + 2 ^ 46 + 32 * π ≤ φ₃.move ∧ P.whole.at π g ζ ≤ φ₃.sec ∧
      ψ₄.ora + 2 ^ 29 + 8 * π + P.head.at π g ζ ≤ φ₃.ora := by
    simp only [← d₄, ← e₃, UpPrices.underRelay, Lins.at, Lin.add_at, Lin.plus_at]; omega
  have g₃ : ψ₃ = (P.relay.at π φ₃).up := by rw [← d₃, ← e₃, UpPrices.overRelay, Lins.up_at, Prices4.on_at]
  have h₁ : max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + lift + 200 ≤ (P.move low).at π g ζ := by
    have := Lin.sup_at (P.wire.on (P.vault.on (P.overRelay low))) (P.wire'.on (P.vault.on (P.overRelay low))) π g ζ
    simp only [Price.on_at, Prices4.on_at, d₃] at this
    simp only [UpPrices.move, Lin.add_at]; omega
  obtain ⟨a₆, b₆⟩ : ∃ n, P.innerEnd.at π φ₆ = n := ⟨_, rfl⟩
  obtain ⟨a₅, b₅⟩ : ∃ n, P.oneEnd.at π ψ₆ = n := ⟨_, rfl⟩
  obtain ⟨a₄, b₄⟩ : ∃ n, P.simEnd.at π ψ₅ = n := ⟨_, rfl⟩
  have h₂ : a₆ + a₅ + a₄ + 2000 ≤ (P.last low).at π g ζ := by
    simp only [← b₆, ← b₅, ← b₄, ← e₆, ← d₆, ← d₅, UpPrices.last, Lin.add_at, Lin.plus_at, Price.on_at]; omega
  have h₃ : P.relaySeat.at π φ₃ * G.n + (P.wireSeat + π) * (G.n + 1) ≤ (G.n + 1) * (P.seat low).at π g ζ := by
    simp only [← e₃, UpPrices.seat, Lin.add_at, Price.on_at, Nat.mul_add, Nat.add_mul, Nat.mul_comm G.n, Nat.one_mul]; omega
  have h₄ : (P.last low).at π g ζ + P.relayStart.at π φ₃ ≤ (P.start low).at π g ζ := by
    simp only [← e₃, UpPrices.start, Lin.plus_at, Price.on_at]; omega
  rw [d₇]
  clear d₇ e₆ d₆ d₅ d₄ e₃ d₃
  obtain ⟨R₆, C, c₆⟩ := C E β π δ (fun _ => D) φ₆ _ u n₆
  obtain ⟨R₅, B⟩ := B E β π δ (fun _ => D) ψ₆ _ (a₆ + u + 14) n₅
  obtain ⟨R₄, S⟩ := S E β π δ (fun _ => D) ψ₅ _ (a₅ + a₆ + u + 20) n₄
  obtain ⟨R₃, A, c₃, A₂⟩ := A E β π δ nofun φ₃ _ (a₄ + a₅ + a₆ + u + 26) n₃ Win (sized β)
  obtain ⟨R₂, V⟩ := V E β π δ nofun ψ₃ 0 (a₄ + a₅ + a₆ + u + 56) (by norm_num) Win (sized β)
  obtain ⟨R₁, W⟩ := W E β π δ nofun (P.vault.at π ψ₃) _ (a₄ + a₅ + a₆ + u + 72) n₁ Win (sized β)
  rw [b₆] at C
  rw [b₅] at B
  rw [b₄] at S
  have C₀ := CertTo.split (L := Reduction.keyFree G.caps) (route := oraWay) (ν := Piece.law) (U := askPort β ψ₇) C
    ((resends_ask k).spec E β π φ₆ (askPort β ψ₇).fee fun x => by simp only [askPort, port]; split_ifs <;> omega)
    (O E β π g₀ g ζ hg (fun _ => hζ) _ (by omega))
  have C' := Programs.counted (U := boxPort β ψ₆) (d := noBox) (fee := fun x => (boxPort β (P.inner.at π φ₆)).fee x + 8) C₀ n₆
    (no_box.spec E β _) fun x => by rw [g₆]; exact box_up β _ x
  have B' := Programs.counted (U := boxPort β ψ₅) (d := noBox) (fee := (boxPort β (P.one.at π ψ₆)).fee) B n₅ (no_box.spec E β _) fun x => by
    rw [g₅]; exact le_trans (by omega) (box_up β _ x)
  have S' := Programs.counted (U := movePort β ψ₄) (d := noMove) (fee := moveFee (P.sim.at π ψ₅)) S n₄ (no_move.spec G E β _) fun x => by
    rw [g₄]; exact le_trans (by omega) (move_up _ x)
  have lower {S i i'} (A : CertTo' E δ M₃ Beneath.isOra (2 ^ 19 * (M + 2)) (marked (relay' k Win) heavier)
      (beneathPort β (P.relay.at π φ₃) true) (asking (movePort β φ₃) (evenPort β φ₃.sec φ₃.ora)) S i (sized β) i' (sized β)
      (P.relayStart.at π φ₃ + P.relaySeat.at π φ₃ * G.n) (fun _ => a₄ + a₅ + a₆ + u + 26 + 16) fun _ => a₄ + a₅ + a₆ + u + 26) :=
    Programs.counted (U := beneathPort β ψ₃ true) (d := noBeneath) (fee := fun x => (beneathPort β (P.relay.at π φ₃) true).fee x + 8)
      (CertTo.split (L := marked (relay' k Win) heavier) (V' := Parts (Fun ⊕ Place)) (route := evenWay) (ν := fun z => Part.law z.2)
        (U := movePort β ψ₄) A ((resends_move k).spec E β π φ₃ (moveFee ψ₄) fun x => by
          rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [moveFee] <;> omega) (F E β π g₀ g ζ hg (fun _ => hζ) _ _ f₃.2.1 (by omega)))
      n₃ (no_beneath.spec G E β _ true) fun x => by rw [g₃]; exact beneath_up β _ true x
  obtain ⟨f, hf⟩ : ∃ f, f = max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + P.square * β * β + lift := ⟨_, rfl⟩
  have W' : Upper E δ β _ _ _ _ (sized β) _ _ f _ _ _ := Programs.counted (U := realPort β ⟨f, 0, 0, 0⟩) (d := noReal)
    (fee := fun _ => max (P.wire.at π (P.vault.at π ψ₃)) (P.wire'.at π (P.vault.at π ψ₃)) + P.square * β * β) W n₁ (no_real.spec G E β _) fun x => by
      simp only [realPort, hf, lift]; omega
  have U := (((Room.stocked l.ok.1 ((W'.below V port_tagged (by omega)).below (lower A) port_tagged (by omega)) (·.2.count)
    Room.relay_starts Room.relay_counts).below S' port_tagged (by omega)).below B'
    port_tagged (by omega)).below C' port_tagged (by omega)
  have e : joint (joint (joint (joint (joint nil nil) fun z : (Fun ⊕ Place) × Part => partOf z.2) nil) nil) pieceOf = upOf := by
    funext z; rcases z with ((((z | z) | z) | z) | z) | z <;> rfl
  refine ⟨_, (U.more (by omega) (by omega) (by omega)).at ?_, ?_, fun a b => ?_⟩
  · rw [← e]; rfl
  · rintro j s t ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨⟨_, _, -, -, h₃⟩, r⟩, -⟩, -⟩, h₆⟩
    have ⟨a, ⟨⟨m, b, d⟩, e⟩, g⟩ := c₃ _ _ _ _ h₃.1 h₃.2.2
    exact ⟨⟨_, h₃.1, a, ⟨⟨m, b.trans r.count, d⟩, e⟩, g⟩, c₆ _ _ _ _ h₆.2.2⟩
  have U' := (((Room.stocked l.ok.1 ((W'.below V port_tagged (by omega)).below (lower ((A₂ a b).void hostKeys)) port_tagged (by omega))
    (·.2.count) Room.relay_starts Room.relay_counts).below
    (S'.void never) port_tagged (by omega)).below (B'.void never) port_tagged (by omega)).below (C'.void never) port_tagged (by omega)
  refine ⟨_, (U'.more (by omega) (by omega) (by omega)).at ?_, fun j s t => ⟨?_, ?_⟩⟩
  · rw [← e]; rfl
  · rintro ⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h, h'⟩, r⟩, h₄⟩, h₅⟩, h₆⟩
    exact ⟨⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h⟩, r⟩, h₄⟩, h₅⟩, h₆⟩, h'⟩
  · rintro ⟨⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h⟩, r⟩, h₄⟩, h₅⟩, h₆⟩, h'⟩
    exact ⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, ⟨⟨_, _, e₄, h₂, h₃, h₃', h, h'⟩, r⟩, h₄⟩, h₅⟩, h₆⟩
end MoulinMajority.Counted.Forgery
