import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopLaw
import MoulinMajority.Adaptive.Counted.Proof.TopEnd
/-! # The certificate of the layers above the ideal signer, and of the whole chain for one key -/
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof
open MoulinMajority.Counted.Join.Keyed (chain ready)
open Cost.Data (code)
open MoulinMajority.Counted.Join (coreAt endAt coreFees chained size_chained piece_law)
open MoulinMajority.Counted.Programs (lift joint Resends Routes size_below size_cap size_cut port_tagged CertTo.split At.left_inj At.right_inj askPort oraPort claimed)
open MoulinMajority.Counted.Programs.Box (onePrices oneLast innerPrices)
open MoulinMajority.Counted.Forgery (Piece pieceAt pieceOf hashTo Tolls far)
open MoulinMajority.Counted.Forgery.Lattice (prices)
open Adaptive.Code (BookCert OneCert OraRoutes EndCert bookPrices bookFees hashFee endPrice note_tagged)
open MoulinMajority.Adaptive.OnBytes.Counted (Call)
open scoped ENNReal MoulinMajority.Adaptive.Counted
variable {G : Setup} {k : Kit G}
namespace Lay
export MoulinMajority.Counted.Programs (below pieces counted Price.at Fees.up)
export MoulinMajority.Counted.Join.Keyed (Top)
end Lay

/-! ## Fees from the book up, where g pays a permutation and t a call of a hash -/
section
variable (π g t : ℕ) (ψ : Fees)
def wholeFee : ℕ := 2 ^ 35 + 2 ^ 20 * g
def actFees : Fees := ⟨actPrice.at π ψ, 0, 0, lookPrice.at π ψ⟩
def cellFees : Fees := ⟨(actFees π ψ).up.move + 2 ^ 46 + 32 * π, 0, wholeFee g, (actFees π ψ).up.ora + 2 ^ 29 + 2 ^ 30 + 40 * π + t⟩
def vaultFees : Fees := vaultPrices.at π (relayPrices.at π (cellFees π g t ψ)).up
variable (k)
def moveBill : ℕ := wirePrice.at π (vaultFees π g t ψ) + Counted.width k * placePrice.at π (vaultFees π g t ψ) + lift + 84
def startBill (G : Setup) (M : ℕ) : ℕ := seatPrice.at π (vaultFees π g t ψ) * (G.n + 1) + (relayStart.at π (cellFees π g t ψ) +
  relaySeat.at π (cellFees π g t ψ) * G.n + pointBits (2 ^ 18 * (M + 2)) / 2 ^ 23) + 1100
end
/-- The bits of the parts that a fall shows. -/
def shownBits (β M : ℕ) : ℕ := pointBits (2 ^ 18 * (M + 2)) + leakBits β (2 ^ 20 * (M + 2))
theorem act_up {β b φ} (x : Act G) : (actPort β φ b).fee x + 2 ^ 20 + 330 ≤ (actPort β φ.up b).fee x := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp only [actPort, port, moveFee, Lay.Fees.up, lift] <;> omega
theorem beneath_up {β b φ ideal} (x : StepCall G ⊕ SecretCall G) :
    (beneathPort β φ b ideal).fee x + 8 + 2 ^ 20 + 330 ≤ (beneathPort β φ.up b ideal).fee x := by
  rcases x with ((_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _) | x
  case inr => cases x <;> simp only [beneathPort, port, secFee, Lay.Fees.up, lift, Nat.mul_add, Nat.add_mul, Nat.one_mul] <;> omega
  all_goals simp only [beneathPort, port, moveFee, Lay.Fees.up, lift]; omega
abbrev upAt := Sum.elim (Sum.elim (Sum.elim (Sum.elim Empty.elim Empty.elim) (spot (Z := Circuits.UniformCell) 20)) Empty.elim) (Empty.elim (C := ℕ × Val))
abbrev upOf := joint (V' := Nothing) (joint (V' := Nothing) (joint (V' := Parts Circuits.UniformCell)
  (joint (V := Nothing) (V' := Nothing) (fun e => e.elim) fun e => e.elim) fun z => partOf z.2) fun e => e.elim) fun e => e.elim
/-- The code of the five layers. -/
def stacked (M : ℕ) (M₁ M₂ M₃ M₄ M₅ : Reduction) (c : Code) : Reduction :=
  Lay.below (Lay.below (Lay.below (Lay.below (M₁.limited' M (.num 0)) M₂) ((Lay.pieces M₃ .id c).limited' (2 ^ 20 * (M + 2)) bySide))
    (M₄.limited' (2 ^ 18 * (M + 2)) (MoulinMajority.Counted.Programs.Part.byTag (moveReplies (num 0))))) M₅
theorem upper_join {E δ β b b' f s₁ s₃ e u all M M₁ M₂ M₃ M₄ M₅ c S₁ S₂ S₃ S₄ S₅ a h} {ψ₂ χ₃ ψ₃ φ₃ χ₄ ψ₄ ψ φ : Fees} (hM : M < 2 ^ 256)
    (w : CertTo' E δ M₁ Call.isOra M (Stored.wired k Win) (topPort β b' f) (atop E (vaultPort β ψ₂ b')) S₁ hostKeys (sized β) hostKeys (sized β) s₁
      (fun _ => e + u + 68 + 16) fun _ => e + u + 68)
    (v : Cert' E δ M₂ Linking.Vault.isOra (vault (G := G) true (Party G → Bytes) Win) (vaultPort β ψ₂ b') (atop E (beneathPort β ψ₃ b' true)) S₂
      hostKeys (sized β) hostKeys (sized β) 16 (fun _ => e + u + 52 + 16) fun _ => e + u + 52)
    (r : CertTo' E δ M₃ Beneath.isOra (2 ^ 20 * (M + 2)) (marked (Stored.guarded k Win) heavier) (beneathPort β χ₃ b' true)
      (asking (actPort β φ₃ b) (cellPort β a h)) S₃ hostKeys (sized β) any (sized β) s₃ (fun _ => e + u + 22 + 16) fun _ => e + u + 22)
    (p : CertTo' E δ M₄ Act.isOra (2 ^ 18 * (M + 2)) (Stored.acts G all) (actPort β χ₄ b) (atop E (notePort β ψ)) S₄ any (sized β) any (output β) 16
      (fun _ => e + (u + 16)) fun _ => u + 16)
    (q : Cert' E δ M₅ Adaptive.Stored.Note.isOra (Adaptive.Stored.book G) (notePort β ψ) (atop E (boxPort β φ)) S₅ any (output β) any (output β) 16
      (fun _ => u + 16) fun _ => u) (send : Resends E (actPort (G := G) β φ₃ b) (actPort β ψ₄ b) .id)
    (route : Routes (V' := Parts Circuits.UniformCell) E (cellPort β a h) Stored.way (spot 20) (fun z => partOf z.2) c)
    (g₃ : ∀ x, (beneathPort (G := G) β χ₃ b' true).fee x + 8 + 2 ^ 20 + 330 ≤ (beneathPort β ψ₃ b' true).fee x)
    (g₄ : ∀ x, (actPort (G := G) β χ₄ b).fee x + 2 ^ 20 + 330 ≤ (actPort β ψ₄ b).fee x) (wide : 2 ^ 10 ≤ b') : ∃ S,
    Lay.Top E δ (stacked M M₁ M₂ M₃ M₄ M₅ c) Call.isOra (topPort β b' 0) (upper k all M) (ontoPort E (boxPort β φ) 64 upAt upOf) S hostKeys (sized β) any
      (output β) (f + lift + 84) (s₁ + s₃ + 1100) (e + 138 + u) u ∧ ∀ j s t, S j s t → ∃ i i', S₃ i i' s.1.1.2.2 t.fst.fst.snd.snd := by
  have p := Lay.counted (U := actPort β ψ₄ b) (d := noAct) (fee := (actPort β χ₄ b).fee) p (by omega) no_act g₄
  have r := CertTo.split (L := marked (Stored.guarded k Win) heavier) (V' := Parts Circuits.UniformCell) (route := Stored.way)
    (ν := fun z => Stored.Part.law z.2) r send route
  have r := Lay.counted (U := beneathPort β ψ₃ b' true) (d := noBeneath) (fee := fun x => (beneathPort β χ₃ b' true).fee x + 8) r (by omega)
    (no_beneath wide) g₃
  have w := Lay.counted (U := topPort β b' (f + lift)) (d := noCall) (c := .num 0) (fee := fun _ => f) w (by omega)
    (fun x _ h _ => MoulinMajority.Counted.Programs.Part.ev_zero (no_call x h)) fun _ => by simp only [topPort, lift]; omega
  have t : Lay.Top E δ _ Call.isOra (topPort β b' 0) _ _ _ _ _ _ _ (f + lift) _ _ _ := ⟨fun _ _ h => h.2.1, w⟩
  have t := (t.below v port_tagged le_rfl).below r port_tagged (by omega)
  refine ⟨_, ((t.below p port_tagged (by omega)).below q note_tagged le_rfl).more (by omega) (by omega) (by omega), ?_⟩
  rintro j s t ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, -, h⟩, -⟩, -⟩
  exact ⟨_, _, h.2.2⟩
theorem upper_cert (w : WireCert k) (v : VaultCert k true) (r : RelayCert k) (a : ActCert (G := G)) (b : BookCert (G := G) ⟨⟩) (c : CellRoutes)
    (all : Bool) {M : ℕ} (hM : M < 2 ^ 256) : ∃ Y : Reduction, Y.size ≤ 3 * 2 ^ 33 + 2 ^ 28 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ g [Tolls E g] φ u, let ψ := bookPrices.at π φ; ∃ S,
    Lay.Top E δ Y Call.isOra (topPort β (shownBits β M) 0) (upper k all M) (ontoPort E (boxPort β φ) 64 upAt upOf) S hostKeys (sized β) any (output β)
      (moveBill k π g (far β g) ψ) (startBill π g (far β g) ψ G M) (endPrice.at π ψ + 138 + u) u ∧
    ∀ j s t, S j s t → Viewed s.1.1.2.2.1.1 s.1.1.2.2.1.2 t.fst.fst.snd.snd.fst := by
  obtain ⟨M₁, z₁, w⟩ := w
  obtain ⟨M₂, z₂, v⟩ := v
  obtain ⟨M₃, z₃, r⟩ := r
  obtain ⟨M₄, z₄, a⟩ := a all
  obtain ⟨M₅, z₅, b⟩ := b
  obtain ⟨c, route, z⟩ := c
  have n₁ : M < 2 ^ 290 := by omega
  have n₃ : 2 ^ 20 * (M + 2) < 2 ^ 290 := by omega
  have n₄ : 2 ^ 18 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨stacked M M₁ M₂ M₃ M₄ M₅ c, ?_, fun E β π L δ D g _ φ u => ?_⟩
  rotate_left
  · intro ψ
    have big := L.large
    obtain ⟨_, b⟩ := b E β π δ (fun _ => D) φ 0 u (by norm_num)
    obtain ⟨_, a⟩ := a E β π δ (fun _ => D) ψ _ (u + 16) n₄
    obtain ⟨_, r, view⟩ := r E β π δ nofun (cellFees π g (far β g) ψ) _ _ n₃ Win (sized β) _ (shownBits β M)
      (Nat.le_add_right ..) (Nat.le_add_left ..)
    obtain ⟨_, v⟩ := v E β π δ nofun (relayPrices.at π (cellFees π g (far β g) ψ)).up 0 _ (by norm_num) Win (sized β) (shownBits β M)
    obtain ⟨_, w⟩ := w E β π δ nofun (vaultFees π g (far β g) ψ) _ _ n₁ Win (sized β) (shownBits β M)
    have send := resends_act (E := E) (G := G) (β := β) (b := pointBits (2 ^ 18 * (M + 2))) (φ := cellFees π g (far β g) ψ) (ψ := (actFees π ψ).up)
      (by simp only [cellFees]; omega) (by simp only [cellFees]; omega)
    have route := route E g β (cellFees π g (far β g) ψ).sec (cellFees π g (far β g) ψ).ora big.1 le_rfl (by simp only [cellFees]; omega)
    have wide : 2 ^ 10 ≤ shownBits β M := by unfold shownBits pointBits; omega
    exact (upper_join hM w v r a b send route beneath_up act_up wide).imp fun _ h => ⟨h.1, fun j s t g => let ⟨_, _, g⟩ := h.2 j s t g; view _ _ _ _ g⟩
  have a₁ := size_cap (M := M₁) (c := .num 0) n₁ (by decide)
  have a₃ := size_cap (M := Lay.pieces M₃ .id c) n₃ size_none.2.2
  have a₄ := size_cap (M := M₄) n₄ size_none.1
  have b₃ := size_cut (M := M₃) (c := .id) (by decide) z
  have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (Lay.below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
  exact (step (step (step (step le_rfl)))).trans (by omega)

variable {I I' Q' α α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞} {β M f start out next : ℕ} {Y Y' : Reduction} {p : List Bool}
/-- What the answers to queries read of the state of the chain, which lies at the path p. -/
def viewAt (p : List Bool) (t : Val) : Val := pair (t.get (p ++ [false, false, false, false, false, true, true, false]))
  (pair (num 0) (pair (t.get (p ++ [false, true, true, false])) (t.get (p ++ [true, true, false, true, true]))))
/-- The certificate of the chain L over the port W, with its answers to queries and the places of its private oracles. -/
def Built (E : Library) (δ : ℝ≥0∞) (β M : ℕ) (Y : Reduction) (L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I' R' α') (W : Port Q' R')
    (rI' : Rep I') (rα' : Rep α') (hash : Bytes → Prog (Q' ⊕ L.Z) (Two R' L.V) Out) (f start out next : ℕ) (p : List Bool) : Prop :=
  ∃ e n S ora o cell g safe key set, Lay.Top E δ Y Call.isOra (topPort β (shownBits β M) 0) L (ontoPort E W 64 e n) S hostKeys (sized β) rI' rα'
    f start out next ∧ (∀ j s t, S j s t → Reads (safe s).1 (safe s).2 (key s).1 (key s).2 (set s) (viewAt p t)) ∧
    Passes L hash ora o cell g safe key set ∧ Injective e ∧ (∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z) ∧
    (∀ z, e (ora z) = pieceAt z ∧ ∀ w, o z (n (ora z) w) = pieceOf z w) ∧ ∀ z, e (cell z) = spot 20 z ∧ ∀ w, g z (n (cell z) w) = partOf z.2 w
theorem built {J γ} [Data J] [Data I'] (w : WireCert k) (v : VaultCert k true) (r : RelayCert k) (a : ActCert (G := G)) (b : BookCert (G := G) ⟨⟩)
    (c : CellRoutes) (one : OneCert (G := G) ⟨⟩ (2 ^ 22) onePrices oneLast) (o : OraRoutes (G := G) ⟨⟩ ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩) {first a₆}
    (core : Adaptive.Code.Each (G := G) ⟨⟩ true (2 ^ 17) fun M E β π δ φ N u => ∃ S,
      CertTo' E δ M IdealSigner.Call.isOra N (coreAt (J := J) G.caps first) (boxPort β (innerPrices.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any
        (output β) (fun i w => w = code i) (claimed β) (Lay.Price.at ⟨a₆, 0, 0, 0, 0, 0⟩ π φ)
        (fun _ => Lay.Price.at ⟨a₆, 0, 0, 0, 0, 0⟩ π φ + u) (fun _ => u) ∧ ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1))
    {out' : Chain.Claim → Chain.State → γ} {first' : I' → _} {ρ a₇ b₇}
    (fin : EndCert (G := G) ⟨⟩ (endAt G.caps out' first') (·.set) ρ Empty.elim (·.elim) (2 ^ 23) prices ⟨a₇, b₇, 0, 0, 0, 0⟩) (all : Bool) {κ}
    (hκ : κ < G.maxKeys) (hM : M < 2 ^ 256) : ∃ Y : Reduction, Y.size ≤ 3 * 2 ^ 33 + 2 ^ 28 + 2 ^ 26 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ g [Tolls E g] u, let ψ := bookFees π (far β g)
    Built E δ β M Y (chain G.caps κ (2 ^ 24 * (M + 2)) (upper k all M) first out' first') (hashTo (big β) (hashFee π (far β g)))
      (fun i w => w = code i) (ρ β) (fun y => call (R := Two _ _) (.inl y)) (moveBill k π g (far β g) ψ + 63)
      (startBill π g (far β g) ψ G M + a₆ + 2 ^ 27) (endPrice.at π ψ + 138 + a₆ + (a₇ + b₇ * π) + u + 2 ^ 21) u [] := by
  obtain ⟨M₀, z₀, U⟩ := upper_cert w v r a b c all hM
  obtain ⟨M₅, z₅, one⟩ := one κ hκ
  obtain ⟨M₆, z₆, core⟩ := core
  obtain ⟨M₇, z₇, fin⟩ := fin
  obtain ⟨c, o, z⟩ := o
  have hN : 2 ^ 24 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨chained _ M₀ M₅ M₆ M₇ c, (size_chained hN _ _ _ _ z).trans (by omega), fun E β π L δ D g _ u => ?_⟩
  obtain ⟨S, h, d⟩ := ready (a₆ := a₆) (a₇ := a₇ + b₇ * π) (u := u) (r := 2 ^ 29 + 2 ^ 14 + 16 * π + far β g) (h := hashFee π (far β g)) hN L.large.2.1
    (U E β π δ D g _) (fun φ u => one E β π δ (fun _ => D) φ _ u hN)
    (fun u => by simpa only [Lay.Price.at, Nat.zero_mul, Nat.add_zero] using core E β π δ (fun _ => D) (coreFees π _ _) _ u hN)
    (by
      obtain ⟨S, h, d, -⟩ := fin E β π δ (fun _ => D) ⟨0, 0, 0, hashFee π (far β g)⟩ _ u hN
      simp only [Lay.Price.at, Nat.zero_mul, Nat.add_zero] at h; exact ⟨S, h, d⟩)
    fun f h => o E β π g _ 0 le_rfl f (by simp only [MoulinMajority.Counted.Programs.Lin.at]; omega)
  refine ⟨_, _, S, _, _, _, _, _, _, _, h, fun j s t h => ?_, passes_chain, At.left_inj ((At.left_inj (At.left_inj (At.left_inj
    (At.right_inj (Chunk.spot_inj 20))))).sumElim MoulinMajority.Counted.Forgery.Laws.pieceAt_inj ?_), ?_, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  · obtain ⟨a, b, i, c⟩ := d j s t h
    exact ⟨i, _, _, c, a, by rw [← b]; rfl⟩
  · rintro (((((z | z) | z) | z) | z) | z) y
    exacts [z.elim, z.elim, Chunk.spot_piece (by norm_num) z y, z.elim, z.elim, z.elim]
  rintro (((((((z | z) | z) | z) | z) | z) | z) | z)
  exacts [z.elim, z.elim, Chunk.spot_law 20 E z, z.elim, z.elim, z.elim, piece_law E (fun u => (L.mat u).1) z, z.elim]
theorem Built.bottom {L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I Counted.Hash α} {σ B h rI rα rI' rα' start' out' hash} {W : Port Q' R'}
    {first : I' → Prog Q' R' (I × σ)} {last : α → σ → Prog Q' R' α'} {S : ℕ → Rep σ}
    (C : Built E δ β M Y L (hashTo B h) rI rα (fun y => call (R := Two Counted.Hash L.V) (.inl y)) f start out next p)
    (C' : Cert' E δ Y' (fun _ => true) (Adaptive.Code.bottom hash first last) (hashTo B h) (atop E W) S rI rα rI' rα' start' (fun _ => out') fun _ => 0)
    (ho : out' ≤ next) (x : Bytes → Q') (g : ∀ y, R' (x y) → Out) (e : hash = fun y => .ask (x y) fun r => .ret (g y r)) :
    Built E δ β M (Lay.below Y Y') (L.comp (Adaptive.Code.bottom hash first last)) W rI' rα'
      (fun y => .ask (.inl (x y)) fun r => .ret (g y r)) (f + 21) (start + start' + 12) (out + 12) 0 (false :: p) := by
  subst e
  obtain ⟨e, n, S, _, _, _, _, _, _, _, a, v, b, c, d, u⟩ := C
  refine ⟨_, _, _, _, _, _, _, _, _, _, a.below C' (fun _ _ h => ⟨_, h.1, by simp [code, Val.fst]⟩) ho, fun _ _ _ ⟨_, _, _, h, _⟩ => v _ _ _ h,
    b.bottom, At.left_inj c, ?_, u⟩
  rintro (z | z)
  exacts [d z, z.elim]
end MoulinMajority.Adaptive.OnBytes.Code
