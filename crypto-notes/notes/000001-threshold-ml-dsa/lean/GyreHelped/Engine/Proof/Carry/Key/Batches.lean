import GyreHelped.Engine.Proof.Carry.Key.One
import GyreHelped.Engine.Proof.Carry.Key.Counts
import GyreHelped.Engine.Proof.Carry.Key.Products
/-! # The moves of batch 1 and of batch 2, as maps of the table

Hides moves batch 1's tapes and covers for a change of its clear tape, and `HidesProducts` moves batch 2's for a change of its
inputs. Each lifts to the table (`lift_pair`). A batch sends what it sends on the places that its takes fill, so what the honest
helpers send on the cell's tapes is kept (`exists_one`, `exists_two`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- Batch 1's circuit as a program. -/
def keyProgram : Hide.Program 1 where
  Out S := Option (Key.Out1 S)
  mapOut f := Option.map (Key.Out1.map f)
  circ pub τ := Key.circuit pub τ
  n := Key.tapeLen
  nC := Key.showLen
theorem keyProgram_natural : keyProgram.Natural :=
  ⟨fun f pub τ => (Key.natural.1 f pub τ).symm, fun pub τ τ₁ h => Key.counts.2.1 pub τ τ₁ h⟩

theorem filled_zero {g : Geometry} (hg : g.Ok) : filled g 0 = 0 := by
  unfold filled
  rw [Nat.le_zero.1 (SignLift.dealings_le hg 0).1, mul_zero]

variable (sl : Key.Slots L) (π : State p L) (r : Run p)

/-- A batch on the takes `k` and `k + 1` sends on the cell's tapes what it sends on the places that the takes fill. -/
theorem sends_pair (hp : p.Ok) {α : Type} (ω : Table p L) {b : Fin p.M} (hb : b ∉ p.Ch) (k : ℕ) {n nC : ℕ}
    (hn : (keyCount p.N sl.d k).random = n) (hnC : (keyCount p.N sl.d k).cover = nC) (c : (ℕ → Fq) → Circ 1 Fq α)
    (hc : ∀ τ τ₁, (∀ u < n, τ u = τ₁ u) → c τ = c τ₁) (ha : ∀ τ, (c τ).Asks nC)
    (hd : ∀ τ τ', Deals (keyCount p.N sl.d) 5 (fun _ _ => True) (batch (Key.geo p.M p.h) (pubAt b) n nC τ τ' (c τ)) k)
    (W : List (Input 1)) :
    Hide.sends (batch (Key.geo p.M p.h) (pubAt b) n nC
        (cellTape sl ω π r b k) (cellTape sl ω π r b (k + 1)) (c (cellTape sl ω π r b k))) (fun i => cellCover sl ω π r b (k + i)) W =
      Hide.sends (batch (Key.geo p.M p.h) (pubAt b) n nC
        ((cellPair sl ω π r k).1 b) ((cellPair sl ω π r k).2.1 b) (c ((cellPair sl ω π r k).1 b))) ((cellPair sl ω π r k).2.2 b) W := by
  subst hn hnC
  have le := fun n => KeyProd.le_filled (geo_ok hp) n
  have t0 : ∀ u < (keyCount p.N sl.d k).random, cellTape sl ω π r b k u = (cellPair sl ω π r k).1 b u := fun u hu =>
    (if_pos ⟨hb, hu.trans_le (le _)⟩).symm
  refine SignLift.batch_sends _ _ _ _ List.prefix_rfl (keyCount p.N sl.d (k + 1)) (fun cnt h => ((hd _ _).dealings W h).1)
    (fun _ => ⟨hc _ _ t0, ha _, t0, fun u hu => ?_⟩) fun _ => ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact (if_pos ⟨hb, by omega, hu.trans_le (le _)⟩).symm
  · exact (if_pos ⟨hb, hu.trans_le (le _)⟩).symm
  · exact (if_pos ⟨hb, by omega, hu.trans_le (le _)⟩).symm

/-- Batch 1 reads the covers of its two takes alone. -/
theorem sends_pair_covers (hp : p.Ok) (ω ω' : Table p L) (b : Fin p.M) (W : List (Input 1))
    (h : ∀ k, k = 1 ∨ k = 2 → cellCover sl ω π r b k = cellCover sl ω' π r b k) :
    Hide.sends (cellBatch1 sl ω π r b) (fun i => cellCover sl ω π r b (1 + i)) W =
      Hide.sends (cellBatch1 sl ω π r b) (fun i => cellCover sl ω' π r b (1 + i)) W :=
  SignLift.batch_sends _ _ _ _ List.prefix_rfl (keyCount p.N sl.d 2)
    (fun _ hc => ((deals_batch1 p.N sl.d p.M p.h _ (cap := 5) (by omega) (fin := fun _ _ => True) _ _ fun _ => trivial).dealings W hc).1)
    (fun _ => ⟨rfl, Key.counts.1 _ _, fun _ _ => rfl, fun u _ => by rw [h 1 (.inl rfl)]⟩)
    fun _ => ⟨fun _ _ => rfl, fun u _ => by rw [h 2 (.inr rfl)]⟩

/-- **Batch 1's move** for a change `e₁` of its clear tape, along the view `V`. -/
theorem exists_one (hH : Hide.Hides) (hp : p.Ok) (V : List (Input 1)) (e₁ : Key.Tape) :
    ∃ Φ : Table p L ≃ Table p L, ∀ ω, PairOnly r 1 ω (Φ ω) ∧
      (∀ (x : Proc p 1) j i, i < 2 → x.run = r → j ∉ p.Ch →
        Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (1 + i)) (x.streams (Φ ω) (.inr ()) (1 + i)) j =
          Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (1 + i)) (x.streams ω (.inr ()) (1 + i)) j) ∧
      (∀ b ∉ p.Ch, ∀ u < Key.tapeLen, cellTape sl (Φ ω) π r b 1 u = cellTape sl ω π r b 1 u + zAt p b * Gyre.Circuit.nth e₁ u) ∧
      ∀ T : ℕ → Fq[X], (∀ u, (T u).natDegree ≤ p.h) → (∀ b ∉ p.Ch, ∀ u < Key.tapeLen, cellTape sl ω π r b 1 u = (T u).eval (helperPt b)) →
        Hide.programShown V <+: (Key.circuit LinearMap.id fun u => toLanes 1 (T u)).opened →
        (Key.circuit LinearMap.id fun u => toLanes 1 (T u) + Key.clear e₁ u).opened =
          (Key.circuit LinearMap.id fun u => toLanes 1 (T u)).opened →
        ∀ b ∉ p.Ch, ∀ W, W <+: V → Hide.sends (cellBatch1 sl ω π r b) (fun i => cellCover sl ω π r b (1 + i)) W =
          Hide.sends (cellBatch1 sl (Φ ω) π r b) (fun i => cellCover sl (Φ ω) π r b (1 + i)) W := by
  have hg := geo_ok hp
  have hC := Key.card_C' p hp
  have he : ∀ u, Key.tapeLen ≤ u → Key.clear e₁ u = 0 := fun u hu => by
    funext s; simp [Key.clear, Gyre.Circuit.nth, show ¬ u < Key.tapeLen by omega]
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := hH (Key.geo p.M p.h) p.Ch p.C' keyProgram V (Key.clear e₁) hg subset_union_left hC
    keyProgram_natural (fun pub τ => Key.counts.1 pub τ) he
  have cnt : ∀ k (f : Deal.Count → ℕ), f ⟨0, 0⟩ = 0 → filled (Key.geo p.M p.h)
      (f ((Hide.dealings (keyProgram.skeleton (Key.geo p.M p.h)) V).getD k ⟨0, 0⟩)) ≤
        filled (Key.geo p.M p.h) (f (keyCount p.N sl.d (k + 1))) := fun k f hf => by
    rcases (batch1Skel_dealings p sl.d V k).1 with e | e <;>
      rw [show Hide.dealings (keyProgram.skeleton (Key.geo p.M p.h)) V = Hide.dealings (batch1Skel p) V from rfl, e]
    rw [hf, filled_zero hg]; exact Nat.zero_le _
  have lz : ∀ u, (Deal.lift p.C' (Key.clear e₁ u)) = Deal.lift p.C' fun _ : Fin 1 => Gyre.Circuit.nth e₁ u := fun u => rfl
  have mv : ∀ x, TapeMove (Key.geo p.M p.h) p.Ch p.C' (keyCount p.N sl.d 1) (keyCount p.N sl.d 2) x (Ψ x) := fun x => by
    obtain ⟨T', l', z', e'⟩ := h2 x
    refine ⟨fun u => ⟨Deal.lift p.C' (Key.clear e₁ u), ⟨?_, ?_⟩, fun j => by rw [h1]; rfl⟩,
      fun u => ⟨T' u, l' u, fun j => by rw [e']; rfl⟩, h3 x, fun j u hu => ?_, fun j u hu => ?_,
      fun j u hu => h4 x 0 u ((cnt 0 (·.cover) rfl).trans hu) j, fun j u hu => h4 x 1 u ((cnt 1 (·.cover) rfl).trans hu) j,
      fun j k u hk => h4 x k u ?_ j⟩
    · exact (Deal.lift_holds p.M 1 p.C' _ hg.2.2.2 (by omega)).1.trans (by simp [Geometry.D₀, hC])
    · exact (Deal.lift_holds p.M 1 p.C' _ hg.2.2.2 (by omega)).2.1
    · rw [h1, Pi.add_apply, Pi.add_apply, lz, Key.liftOne p hp,
        show Gyre.Circuit.nth e₁ u = 0 from congrFun (he u ((KeyProd.le_filled hg _).trans hu)) 0, mul_zero, add_zero]
    · rw [e', Pi.add_apply, Pi.add_apply, z' u ((cnt 1 (·.random) rfl).trans hu), eval_zero, add_zero]
    · rw [show Hide.dealings (keyProgram.skeleton (Key.geo p.M p.h)) V = Hide.dealings (batch1Skel p) V from rfl,
        (batch1Skel_dealings p sl.d V k).2 hk]
      exact (filled_zero hg).le.trans (Nat.zero_le _)
  obtain ⟨Φ, hΦ⟩ := lift_pair hp sl π r (k := 1) (by omega) (fun i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [keyCount, Key.tapeLen, Key.showLen]
    · exact SignLift.checkCounts_le 1 _) Ψ mv
  have trunc := fun ω b hb W => sends_pair sl π r hp ω (b := b) hb 1 (n := Key.tapeLen) (nC := Key.showLen) rfl rfl
    (Key.circuit (pubAt b)) (Key.counts.2.1 _) (Key.counts.1 _)
    (fun τ τ' => deals_batch1 p.N sl.d p.M p.h _ (by omega) τ τ' fun _ => trivial) W
  refine ⟨Φ, fun ω => ⟨(hΦ ω).2.1, (hΦ ω).2.2, fun b hb u hu => ?_, fun T hT hf hs ho b hb W hW => ?_⟩⟩
  · have hu' : u < filled (Key.geo p.M p.h) (keyCount p.N sl.d 1).random := hu.trans_le (KeyProd.le_filled hg _)
    have e := congrFun (congrFun (congrArg Prod.fst (hΦ ω).1) b) u
    rw [h1, Pi.add_apply, Pi.add_apply, lz, Key.liftOne p hp] at e
    simpa only [cellPair, if_pos (And.intro hb hu'), zAt] using e
  · refine (trunc ω b hb W).trans (Eq.trans ?_ (trunc (Φ ω) b hb W).symm)
    rw [(hΦ ω).1]
    exact (h5 (cellPair sl ω π r 1) T (fun u => (hT u).trans (by simp [Geometry.D₀]))
      (fun j hj u hu => (if_pos ⟨hj, hu.trans_le (KeyProd.le_filled hg _)⟩).trans (hf j hj u hu)) hs ho b hb W hW).2

/-- **Batch 2's move** for the points `K` and `B` of its inputs and their changes, along the views `U`. -/
theorem exists_two (hH : HidesProducts) (hp : p.Ok) (U : Fin p.M → List (Input 1)) (hE : Hide.EchoBound p.Ch U)
    (hC : Hide.CoinBound p.Ch U) (hA : ∀ j ∉ p.Ch, ∀ W c, W ++ [.coin c] <+: U j → ∃ W₀, W₀ ++ [.echoed] <+: W ∧ 2 ≤ takesIn W₀)
    (K : Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
    (B : Fin p.M → Fin 256 → Fin sl.d → Fq) (ΔB : Fin 256 → Fin sl.d → Fq) :
    ∃ Φ : Table p L ≃ Table p L, ∀ ω, PairOnly r 3 ω (Φ ω) ∧
      (∀ (x : Proc p 1) j i, i < 2 → x.run = r → j ∉ p.Ch →
        Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (3 + i)) (x.streams (Φ ω) (.inr ()) (3 + i)) j =
          Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (3 + i)) (x.streams ω (.inr ()) (3 + i)) j) ∧
      (p.N * 256 * sl.d + p.N * 256 * sl.d ≤ 2 ^ 24 → ∀ b ∉ p.Ch, ∀ u < p.N * 256 * sl.d,
        cellTape sl (Φ ω) π r b 3 u = cellTape sl ω π r b 3 u + zAt p b * prodGap sl K ΔK B ΔB u) ∧
      ∀ b ∉ p.Ch, ∀ W, W <+: U b →
        Hide.sends (batchTwo sl b (K b) (B b) (cellTape sl ω π r b 3) (cellTape sl ω π r b 4))
            (fun i => cellCover sl ω π r b (3 + i)) W =
          Hide.sends (batchTwo sl b (K b + zAt p b • ΔK) (B b + zAt p b • ΔB) (cellTape sl (Φ ω) π r b 3)
            (cellTape sl (Φ ω) π r b 4)) (fun i => cellCover sl (Φ ω) π r b (3 + i)) W := by
  by_cases hcap : p.N * 256 * sl.d + p.N * 256 * sl.d ≤ 2 ^ 24
  swap
  · refine ⟨Equiv.refl _, fun ω => ⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ _ => rfl, fun h => absurd h hcap, fun b hb W hW => ?_⟩⟩
    simp only [batchTwo, batch, if_pos (not_le.1 hcap), Hide.sends, Shape.run_stop]
  have hg := geo_ok hp
  obtain ⟨Ψ, h1, h2, h3⟩ := hH p L sl U K ΔK B ΔB hp hE hC hA
  obtain ⟨Φ, hΦ⟩ := lift_pair hp sl π r (k := 3) (by omega) (fun i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hcap.trans (by norm_num)
    · exact SignLift.checkCounts_le 1 _) Ψ h2
  have trunc := fun ω b hb K B W => sends_pair sl π r hp ω (b := b) hb 3 (n := p.N * 256 * sl.d) (nC := p.N * 256 * sl.d) rfl rfl
    (Key.products (pubAt b) sl p.N K B)
    (Key.counts.2.2.2 _ L sl p.N K B) (Key.counts.2.2.1 _ L sl p.N K B)
    (fun τ τ' => deals_batch2 p.N p.M p.h _ sl K B τ τ' fun _ => trivial) W
  refine ⟨Φ, fun ω => ⟨(hΦ ω).2.1, (hΦ ω).2.2, fun _ b hb u hu => ?_, fun b hb W hW => ?_⟩⟩
  · have hu' : u < filled (Key.geo p.M p.h) (keyCount p.N sl.d 3).random := hu.trans_le (KeyProd.le_filled hg _)
    have e := congrFun (congrFun (congrArg Prod.fst (hΦ ω).1) b) u
    rw [h1, Pi.add_apply, Pi.add_apply] at e
    simpa only [cellPair, if_pos (And.intro hb hu')] using e
  · refine (trunc ω b hb _ _ W).trans (Eq.trans ?_ (trunc (Φ ω) b hb _ _ W).symm)
    rw [(hΦ ω).1]
    exact h3 (cellPair sl ω π r 3) b hb W hW
end GyreHelped.Engine.KeyLink
