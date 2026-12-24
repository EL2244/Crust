import GyreHelped.Engine.Proof.Carry.Key.Batches
import GyreHelped.Engine.Proof.Carry.Key.Forms
import GyreHelped.Engine.Proof.Carry.Key.Shape
/-! # The move of a run's key generation for a change of batch 1's clear tape and of the honest holders' keys

For a change `e₁` of batch 1's clear tape and `eK` of the honest holders' keys, four maps of the table compose to one one-to-one
map (`exists_move`): the masks and batch 2 move first, by amounts that read the keys' forms and batch 1's results; then batch 1
moves; then the forms. Each map moves its own takes alone, so what it gives stays under the others (`Moved`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} (sl : Key.Slots L) (π : State p L) (r : Run p)

/-! ## What each read of the cell depends on -/

section Reads
variable {sl π r} {ω ω' : Table p L}
theorem cellHeld_congr {k : ℕ} (h : ∀ x : Proc p 1, x.run = r → x.streams ω' (.inr ()) k = x.streams ω (.inr ()) k) (b : Fin p.M) :
    cellTape sl ω' π r b k = cellTape sl ω π r b k ∧ cellCover sl ω' π r b k = cellCover sl ω π r b k := by
  unfold cellTape cellCover Proc.held
  rw [h _ (cellProc_party sl π r b).2]
  exact ⟨rfl, rfl⟩
theorem dealtValues_congr (h : ∀ i, ω'.key r i = ω.key r i) (h' : ∀ a, ω'.blind r a = ω.blind r a) :
    dealtValues sl ω' r = dealtValues sl ω r := by
  funext a
  rcases a with a | i <;> simp only [dealtValues, h, h']
theorem forms_congr (h : ∀ i, ω'.key r i = ω.key r i) (h' : ∀ a, ω'.blind r a = ω.blind r a)
    (hs : ∀ (x : Proc p 1) a b, x.run = r → x.stream ω' (.inr ()) 0 a (.inl b) = x.stream ω (.inr ()) 0 a (.inl b)) :
    (∀ b, cellForms sl ω' π r b = cellForms sl ω π r b) ∧ ∀ x : Proc p 1, x.run = r → formsSent sl ω' x = formsSent sl ω x := by
  refine ⟨fun b => ?_, fun x hx => ?_⟩
  · have hx := (cellProc_party sl π r b).2
    simp only [cellForms, Proc.forms, hx, dealtValues_congr h h', hs _ _ _ hx]
  · funext b
    simp only [formsSent, hx, dealtValues_congr h h', hs _ _ _ hx]
theorem PairOnly.stream {k : ℕ} (h : PairOnly r k ω ω') (x : Proc p 1) (hx : x.run = r) {k' : ℕ} (h0 : k' ≠ k) (h1 : k' ≠ k + 1) :
    x.stream ω' (.inr ()) k' = x.stream ω (.inr ()) k' := by
  funext a b
  unfold Proc.stream
  split_ifs
  · rfl
  · rfl
  · funext y
    simp only [Table.streams]
    split_ifs
    · exact h.2 _ fun e => by rcases e.2.2 with e | e <;> simp only at e <;> omega
    · rfl
theorem PairOnly.key {k : ℕ} (h : PairOnly r k ω ω') : (∀ i, ω'.key r i = ω.key r i) ∧ ∀ a, ω'.blind r a = ω.blind r a :=
  ⟨fun i => by unfold Table.key; rw [h.1], fun a => by unfold Table.blind; rw [h.1]⟩
theorem PairOnly.off {k : ℕ} (h : PairOnly r k ω ω') : KeyOff r ω' ω :=
  ⟨fun s hs => h.2 s fun e => hs ⟨e.1, e.2.1⟩, fun _ _ _ _ => by rw [h.1], fun _ _ _ _ => by rw [h.1]⟩
theorem keyOff_trans {ω'' : Table p L} (h : KeyOff r ω'' ω') (h' : KeyOff r ω' ω) : KeyOff r ω'' ω :=
  ⟨fun s hs => (h.streams s hs).trans (h'.streams s hs), fun r' i e n => (h.keys r' i e n).trans (h'.keys r' i e n),
    fun r' a e n => (h.blinds r' a e n).trans (h'.blinds r' a e n)⟩
theorem streams_of_stream {x : Proc p 1} {k : ℕ} (h : x.stream ω' (.inr ()) k = x.stream ω (.inr ()) k) :
    x.streams ω' (.inr ()) k = x.streams ω (.inr ()) k := by unfold Proc.streams; rw [h]
theorem keyAgree_stream (h : KeyAgree r ω' ω) (x : Proc p 1) (hx : x.run = r) (k : ℕ) :
    x.stream ω' (.inr ()) k = x.stream ω (.inr ()) k := by
  funext a b
  unfold Proc.stream
  split_ifs
  · rfl
  · rfl
  · funext y
    simp only [Table.streams, hx]
    split_ifs
    · exact h.streams _ _ _ _
    · rfl
end Reads

/-! ## The moved values -/

section Gaps
variable (V : List (Input 1)) (A : Mat) (e₁ : Key.Tape) (eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
/-- Batch 1's result at helper `b` along the view `V`. -/
def cellOne (ω : Table p L) (b : Fin p.M) : Key.Out1 Fq := oneOut V laneZero (cellTape sl ω π r b 1)
/-- The change of batch 1's result in the clear for the change `e₁` of its tape. -/
def oneGap : Key.Out1 Fq := oneOut V 0 (Gyre.Circuit.nth e₁)
/-- Batch 2's inputs at the helpers: their points of the keys and of `Σ̂`. -/
def twoInputs (ω : Table p L) : (Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) × (Fin p.M → Fin 256 → Fin sl.d → Fq) :=
  (fun b => (cellForms sl ω π r b).key, fun b => sl.baseAt A (cellOne sl π r V ω b).s1)
/-- The lane of the change of each product, for batch 2's inputs `θ`. -/
def twoGap (θ : (Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) × (Fin p.M → Fin 256 → Fin sl.d → Fq)) : ℕ → Fq :=
  prodGap sl θ.1 eK θ.2 (sl.baseAt A (oneGap V e₁).s1)
/-- The change of each `σᵢ` by coordinates. -/
def sigmaGap (θ : (Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) × (Fin p.M → Fin 256 → Fin sl.d → Fq)) :
    Fin p.N → Fin 256 → Fin sl.d → Fq :=
  Key.sigmaOf sl p.N fun i s c => twoGap sl V A e₁ eK θ (Key.prodPlace sl.d i s c)
/-- The change of the values that a helper keeps and hands to the holders, at 0. -/
def keptGap (θ : (Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) × (Fin p.M → Fin 256 → Fin sl.d → Fq)) : ℕ → Fq :=
  heldValues (⟨(oneGap V e₁).s1, sigmaGap sl V A e₁ eK θ, 0, fun _ => 0, 0⟩ : KeyOut p L sl)

variable (δ : Ext Fq) (U : Fin p.M → List (Input 1))
/-- **The table `ω₁` is `ω₂` with run `r`'s key generation moved** for the changes `e₁` and `eK`, along batch 1's view `V`, the coin
`δ` of the test of form and batch 2's views `U` with the matrix `A`. -/
structure Moved (ω₂ ω₁ : Table p L) : Prop where
  key : ∀ i, ω₁.key r i = ω₂.key r i + fun e => sl.elt (eK i e)
  forms : ∀ x : Proc p 1, x.run = r → ¬ x.party.Bad → formsSent sl ω₁ x = formsSent sl ω₂ x
  deals : ∀ (x : Proc p 1) j k, x.run = r → j ∉ p.Ch → 1 ≤ k → k < 5 →
    Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d k) (x.streams ω₁ (.inr ()) k) j =
      Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d k) (x.streams ω₂ (.inr ()) k) j
  held : ∀ b ∉ p.Ch, (cellForms sl ω₁ π r b).key = (cellForms sl ω₂ π r b).key + zAt p b • eK ∧
    (∀ l ∈ p.levels, (cellForms sl ω₁ π r b).keyAt l = (cellForms sl ω₂ π r b).keyAt l + formWeight p b (.level l) • eK) ∧
    (cellForms sl ω₁ π r b).shareComb δ = (cellForms sl ω₂ π r b).shareComb δ ∧
    ∀ l ∈ p.levels, (cellForms sl ω₁ π r b).levelComb l δ = (cellForms sl ω₂ π r b).levelComb l δ
  tape₁ : ∀ b ∉ p.Ch, ∀ u < Key.tapeLen, cellTape sl ω₁ π r b 1 u = cellTape sl ω₂ π r b 1 u + zAt p b * Gyre.Circuit.nth e₁ u
  sends₁ : ∀ T : ℕ → Fq[X], (∀ u, (T u).natDegree ≤ p.h) →
    (∀ b ∉ p.Ch, ∀ u < Key.tapeLen, cellTape sl ω₂ π r b 1 u = (T u).eval (helperPt b)) →
    Hide.programShown V <+: (Key.circuit LinearMap.id fun u => toLanes 1 (T u)).opened →
    (Key.circuit LinearMap.id fun u => toLanes 1 (T u) + Key.clear e₁ u).opened =
      (Key.circuit LinearMap.id fun u => toLanes 1 (T u)).opened →
    ∀ b ∉ p.Ch, ∀ W, W <+: V → Hide.sends (cellBatch1 sl ω₂ π r b) (fun i => cellCover sl ω₂ π r b (1 + i)) W =
      Hide.sends (cellBatch1 sl ω₁ π r b) (fun i => cellCover sl ω₁ π r b (1 + i)) W
  tape₃ : p.N * 256 * sl.d + p.N * 256 * sl.d ≤ 2 ^ 24 → ∀ b ∉ p.Ch, ∀ u < p.N * 256 * sl.d,
    cellTape sl ω₁ π r b 3 u = cellTape sl ω₂ π r b 3 u + zAt p b * twoGap sl V A e₁ eK (twoInputs sl π r V A ω₂) u
  sends₂ : ∀ b ∉ p.Ch, ∀ W, W <+: U b →
    Hide.sends (batchTwo sl b ((twoInputs sl π r V A ω₂).1 b) ((twoInputs sl π r V A ω₂).2 b) (cellTape sl ω₂ π r b 3)
        (cellTape sl ω₂ π r b 4)) (fun i => cellCover sl ω₂ π r b (3 + i)) W =
      Hide.sends (batchTwo sl b ((twoInputs sl π r V A ω₂).1 b + zAt p b • eK)
        ((twoInputs sl π r V A ω₂).2 b + zAt p b • sl.baseAt A (oneGap V e₁).s1) (cellTape sl ω₁ π r b 3)
        (cellTape sl ω₁ π r b 4)) (fun i => cellCover sl ω₁ π r b (3 + i)) W
  masks : ∀ (x : Proc p 1) a, x.run = r → x.party = .inl a → a ∉ p.Ch →
    let S := Deal.maskSeeds p.N p.T a.val
    let n := heldCount p.N sl.d
    let Δ := keptGap sl V A e₁ eK (twoInputs sl π r V A ω₂)
    (∀ (w w' : ℕ → Fq), (∀ v < n, w' v = w v + zAt p a * Δ v) →
      ∀ v < n, Deal.masked S (x.maskStreams ω₁) w' v = Deal.masked S (x.maskStreams ω₂) w v) ∧
    (∀ j, Deal.maskSent S (x.maskStreams ω₁) n j = Deal.maskSent S (x.maskStreams ω₂) n j) ∧
    ∀ j got, ∀ v < n, Deal.maskTaken S (x.maskStreams ω₁) j got v =
      Deal.maskTaken S (x.maskStreams ω₂) j got v + zAt p a * Δ v * Bare.vanishing p.Cs' (Layer.point j)

variable {sl π r V A e₁ eK δ U}
/-- A table that agrees with the moved one on the run's key generation is moved too. -/
theorem Moved.of_agree {ω₂ ω' ω₁ : Table p L} (h : Moved sl π r V A e₁ eK δ U ω₂ ω') (ha : KeyAgree r ω₁ ω') :
    Moved sl π r V A e₁ eK δ U ω₂ ω₁ := by
  have st := keyAgree_stream ha
  have hk : ∀ i, ω₁.key r i = ω'.key r i := fun i => funext (ha.keys i)
  have hb : ∀ a, ω₁.blind r a = ω'.blind r a := fun a => funext (ha.blinds a)
  obtain ⟨f1, f2⟩ := forms_congr (sl := sl) (π := π) hk hb fun x a b hx => by rw [st x hx]
  have t : ∀ b k, cellTape sl ω₁ π r b k = cellTape sl ω' π r b k := fun b k =>
    (cellHeld_congr (fun x hx => streams_of_stream (st x hx k)) b).1
  have c : ∀ b k, cellCover sl ω₁ π r b k = cellCover sl ω' π r b k := fun b k =>
    (cellHeld_congr (fun x hx => streams_of_stream (st x hx k)) b).2
  have m : ∀ x : Proc p 1, x.run = r → x.maskStreams ω₁ = x.maskStreams ω' := fun x hx => by
    unfold Proc.maskStreams; rw [st x hx]
  refine ⟨fun i => by rw [hk, h.key], fun x hx hb => by rw [f2 x hx, h.forms x hx hb],
    fun x j k hx hj h1 h5 => by rw [streams_of_stream (st x hx k), h.deals x j k hx hj h1 h5],
    fun b hb => by rw [f1]; exact h.held b hb, fun b hb u hu => by rw [t, h.tape₁ b hb u hu], fun T h1 h2 h3 h4 b hb W hW => ?_,
    fun hc b hb u hu => by rw [t, h.tape₃ hc b hb u hu], fun b hb W hW => by simp only [t, c]; exact h.sends₂ b hb W hW,
    fun x a hx ha hb => by rw [m x hx]; exact h.masks x a hx ha hb⟩
  simp only [cellBatch1, t, c]
  exact h.sends₁ T h1 h2 h3 h4 b hb W hW

variable (sl π r V A e₁ eK δ U)
/-- **The move of the run's key generation is a one-to-one map of the table.** -/
theorem exists_move (hH : Hide.Hides) (hP : HidesProducts) (hp : p.Ok) (hld : L.ℓ * sl.d ≤ 3124) (hE : Hide.EchoBound p.Ch U)
    (hC : Hide.CoinBound p.Ch U) (hA : ∀ j ∉ p.Ch, ∀ W c, W ++ [.coin c] <+: U j → ∃ W₀, W₀ ++ [.echoed] <+: W ∧ 2 ≤ takesIn W₀)
    (hK : ∀ i ∈ p.Cs, eK i = 0) {a₀ : Fin p.M} (ha₀ : a₀ ∉ p.Ch) :
    ∃ Ψ : Table p L ≃ Table p L, ∀ ω, KeyOff r (Ψ ω) ω ∧ Moved sl π r V A e₁ eK δ U ω (Ψ ω) := by
  choose μ hμ using fun θ => exists_mask_shift hp sl hld r (keptGap sl V A e₁ eK θ)
  choose Φ₃ h₃ using fun θ : (Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) × (Fin p.M → Fin 256 → Fin sl.d → Fq) =>
    exists_two sl π r hP hp U hE hC hA θ.1 eK θ.2 (sl.baseAt A (oneGap V e₁).s1)
  obtain ⟨Φ₁, h₁⟩ := exists_one sl π r hH hp V e₁
  obtain ⟨φ, h₀⟩ := exists_forms_shift sl eK a₀ δ hp hld r hK ha₀
  have kμ : ∀ θ ω, (∀ i, (ω + μ θ).key r i = ω.key r i) ∧ ∀ a, (ω + μ θ).blind r a = ω.blind r a := fun θ ω =>
    ⟨fun i => by unfold Table.key; rw [(hμ θ ω).2.1], fun a => by unfold Table.blind; rw [(hμ θ ω).2.1]⟩
  -- the first two maps keep the forms, the keys and batch 1's takes
  have fA : ∀ θ ω, (∀ b, cellForms sl (Φ₃ θ (ω + μ θ)) π r b = cellForms sl ω π r b) ∧
      ∀ x : Proc p 1, x.run = r → formsSent sl (Φ₃ θ (ω + μ θ)) x = formsSent sl ω x := fun θ ω =>
    forms_congr (fun i => ((h₃ θ _).1.key.1 i).trans ((kμ θ ω).1 i)) (fun a => ((h₃ θ _).1.key.2 a).trans ((kμ θ ω).2 a))
      fun x a b hx => by rw [(h₃ θ _).1.stream x hx (by omega) (by omega), (hμ θ ω).2.2.2.1 x a b hx]
  have sA : ∀ θ ω (x : Proc p 1) k, x.run = r → k = 1 ∨ k = 2 →
      x.streams (Φ₃ θ (ω + μ θ)) (.inr ()) k = x.streams ω (.inr ()) k := fun θ ω x k hx hk =>
    streams_of_stream (((h₃ θ _).1.stream x hx (by omega) (by omega)).trans ((hμ θ ω).2.2.1 x k (by omega)))
  have keep : ∀ θ ω, twoInputs sl π r V A (Φ₃ θ (ω + μ θ)) = twoInputs sl π r V A ω := fun θ ω => by
    simp only [twoInputs, cellOne, (fA θ ω).1, fun b => (cellHeld_congr (sl := sl) (π := π) (fun x hx => sA θ ω x 1 hx (.inl rfl)) b).1]
  let Φ := fiberEquiv (twoInputs sl π r V A) (fun θ => (Equiv.addRight (μ θ)).trans (Φ₃ θ)) keep
  refine ⟨Φ.trans (Φ₁.trans (Equiv.addRight φ)), fun ω => ?_⟩
  show KeyOff r (Φ₁ (Φ₃ _ (ω + μ _)) + φ) ω ∧ Moved sl π r V A e₁ eK δ U ω (Φ₁ (Φ₃ _ (ω + μ _)) + φ)
  generalize hθ : twoInputs sl π r V A ω = θ
  obtain ⟨m1, -, m3, -, m5⟩ := hμ θ ω
  obtain ⟨a1, a2, a3, a4⟩ := h₃ θ (ω + μ θ)
  obtain ⟨b1, b2, b3, b4⟩ := h₁ (Φ₃ θ (ω + μ θ))
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h₀ (Φ₁ (Φ₃ θ (ω + μ θ)))
  obtain ⟨fB, fB'⟩ := forms_congr (sl := sl) (π := π) b1.key.1 b1.key.2 fun x a b hx => by rw [b1.stream x hx (by omega) (by omega)]
  have hC' : ∀ k, k ≠ 0 → ∀ b, cellTape sl (Φ₁ (Φ₃ θ (ω + μ θ)) + φ) π r b k = cellTape sl (Φ₁ (Φ₃ θ (ω + μ θ))) π r b k ∧
      cellCover sl (Φ₁ (Φ₃ θ (ω + μ θ)) + φ) π r b k = cellCover sl (Φ₁ (Φ₃ θ (ω + μ θ))) π r b k := fun k hk =>
    cellHeld_congr fun x _ => streams_of_stream (c2 x k hk)
  have hB' : ∀ k, 3 ≤ k → ∀ b, cellTape sl (Φ₁ (Φ₃ θ (ω + μ θ))) π r b k = cellTape sl (Φ₃ θ (ω + μ θ)) π r b k ∧
      cellCover sl (Φ₁ (Φ₃ θ (ω + μ θ))) π r b k = cellCover sl (Φ₃ θ (ω + μ θ)) π r b k := fun k hk =>
    cellHeld_congr fun x hx => streams_of_stream (b1.stream x hx (by omega) (by omega))
  have hA' : ∀ k, k = 1 ∨ k = 2 → ∀ b, cellTape sl (Φ₃ θ (ω + μ θ)) π r b k = cellTape sl ω π r b k ∧
      cellCover sl (Φ₃ θ (ω + μ θ)) π r b k = cellCover sl ω π r b k := fun k hk => cellHeld_congr fun x hx => sA θ ω x k hx hk
  have hM' : ∀ k, k ≠ 0 → ∀ b, cellTape sl (ω + μ θ) π r b k = cellTape sl ω π r b k ∧
      cellCover sl (ω + μ θ) π r b k = cellCover sl ω π r b k := fun k hk => cellHeld_congr fun x _ => streams_of_stream (m3 x k hk)
  refine ⟨keyOff_trans c1 (keyOff_trans b1.off (keyOff_trans a1.off m1)), fun i => ?_, fun x hx hb => ?_,
    fun x j k hx hj k1 k5 => ?_, fun b hb => ?_, fun b hb u hu => ?_, fun T t1 t2 t3 t4 b hb W hW => ?_, fun hc b hb u hu => ?_,
    fun b hb W hW => ?_, fun x a hx ha hb => ?_⟩
  · rw [c4, b1.key.1, a1.key.1, (kμ θ ω).1]
  · rw [c5 x hx hb, fB' x hx, (fA θ ω).2 x hx]
  · rw [streams_of_stream (c2 x k (by omega))]
    by_cases hk : k ≤ 2
    · obtain ⟨i, rfl⟩ : ∃ i, k = 1 + i := ⟨k - 1, by omega⟩
      rw [b2 x j i (by omega) hx hj, sA θ ω x _ hx (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, k = 3 + i := ⟨k - 3, by omega⟩
      rw [streams_of_stream (b1.stream x hx (by omega) (by omega)), a2 x j i (by omega) hx hj,
        streams_of_stream (m3 x _ (by omega))]
  · have := c6 π b hb
    rwa [fB, (fA θ ω).1] at this
  · rw [(hC' 1 (by omega) b).1, b3 b hb u hu, (hA' 1 (.inl rfl) b).1]
  · have := b4 T t1 (fun b hb u hu => by rw [(hA' 1 (.inl rfl) b).1]; exact t2 b hb u hu) t3 t4 b hb W hW
    refine Eq.trans ?_ (this.trans ?_)
    · refine (sends_pair_covers sl π r hp ω _ b W (fun k hk => ((hA' k hk b).2).symm)).trans ?_
      simp only [cellBatch1, (hA' 1 (.inl rfl) b).1, (hA' 2 (.inr rfl) b).1]
    · simp only [cellBatch1, (hC' 1 (by omega) b).1, (hC' 2 (by omega) b).1, fun i => (hC' (1 + i) (by omega) b).2]
  · rw [(hC' 3 (by omega) b).1, (hB' 3 le_rfl b).1, a3 hc b hb u hu, (hM' 3 (by omega) b).1, hθ]; rfl
  · have := a4 b hb W hW
    simp only [(hM' 3 (by omega) b).1, (hM' 4 (by omega) b).1, fun i => (hM' (3 + i) (by omega) b).2] at this
    simp only [hθ, (hC' 3 (by omega) b).1, (hC' 4 (by omega) b).1, fun i => (hC' (3 + i) (by omega) b).2, (hB' 3 le_rfl b).1,
      (hB' 4 (by omega) b).1, fun i => (hB' (3 + i) (by omega) b).2]
    exact this
  · have e : x.maskStreams (Φ₁ (Φ₃ θ (ω + μ θ)) + φ) = x.maskStreams (ω + μ θ) := by
      rw [c3 x hx]
      unfold Proc.maskStreams
      rw [b1.stream x hx (by omega) (by omega), a1.stream x hx (by omega) (by omega)]
    rw [e, hθ]
    exact m5 x a hx ha hb
end Gaps
end GyreHelped.Engine.KeyLink
