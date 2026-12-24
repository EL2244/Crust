import LargeTables.Proof.Wire.Ends.Real.Defs
import LargeTables.Proof.Wire.Turns

/-! # The points of a party, item by item -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
open LargeTables.Wire.Sums
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {t : Stock R} {s : State R} {T : Cells R} {j : p.Party}

/-- The points of an attempt with these values. -/
def attemptAt (C' : Finset p.Party) (x₁ : Vec 5 (R.σ → R.short.P)) (x₂ : Vec 6 (R.σ → R.short.P)) (u : Fin 256 → R.short.P) (μ : Vec 5 Fq)
    (b : Fin p.T → R.K) (y : p.Party → AttemptPoints R) (j : p.Party) : AttemptPoints R :=
  { x₁ := fun i => R.short.fill univ C' (x₁ i) (fun l => (y l).x₁ i) j, x₂ := fun i => R.short.fill univ C' (x₂ i) (fun l => (y l).x₂ i) j
    u := fun k => R.short.fill {R.base} C' (fun _ => u k) (fun l => (y l).u k) j, μ := bundled (R := R) C' μ (y · |>.μ) j
    blind := fun i => R.ptsK.fill R.slotK C' (b i) (fun l => (y l).blind i) j }
/-- The points of a kit with these values. -/
def kitAt (C' : Finset p.Party) (rho z : R.long.P) (bit : Fin 128 → R.K) (y : p.Party → KitPoints R) (j : p.Party) : KitPoints R :=
  { rho := R.long.fill {R.base} C' (fun _ => rho) (y · |>.rho) j, cover := R.long.fill {R.base} C' (fun _ => z) (y · |>.cover) j
    bit := fun b => R.ptsK.fill R.slotK C' (bit b) (fun l => (y l).bit b) j }
theorem attemptAt_mem (hR : R.Ok) {c : p.Party} (hc : c ∈ C') (x₁ x₂ u μ b x₁' x₂' u' μ' b') (y : p.Party → AttemptPoints R) :
    attemptAt C' x₁ x₂ u μ b y c = attemptAt C' x₁' x₂' u' μ' b' y c := by
  simp only [attemptAt, fill_mem _ _ hc, bundled_pick _ _ hc, Points.fill_mem hR.slotK _ _ hc]
theorem kitAt_mem (hR : R.Ok) {c : p.Party} (hc : c ∈ C') (rho z bit rho' z' bit') (y : p.Party → KitPoints R) :
    kitAt C' rho z bit y c = kitAt C' rho' z' bit' y c := by
  simp only [kitAt, fill_mem _ _ hc, Points.fill_mem hR.slotK _ _ hc]
theorem keyPoints_mem {c : p.Party} (hc : c ∈ C') (s s' : Pair) (y : p.Party → KeyPoints R) : keyPoints C' s y c = keyPoints C' s' y c := by
  simp only [keyPoints, fill_mem _ _ hc, bundled_pick _ _ hc]

variable (K : Kept g C C' key s) (P : Points C' key t s T)
include K P
theorem attempt_facts (hR : R.Ok) {a : Name} (h : s.desk.book.mark j (.attempt a) ≠ none) : ∃ at' x₁ x₂ u y seen b,
    s.named (.attempt a) = some (.attempt a at' x₁ x₂ u y, seen) ∧ T (.blind a) = some b ∧ s.shared ∧ let X := cutNonces seen s.vault.nonces
    let pts := attemptAt C' (x₁ X) (x₂ X) (u key.2 X) (s.vault.masks a) b y
    (t.desk.mine j).attempt a = pts j ∧ (t.desk.mine j).places a = some at' ∧
      ∀ c ∈ C', (s.desk.mine c).attempt a = pts c ∧ (s.desk.mine c).places a = some at' := by
  obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 (K.marks j _ h)
  obtain ⟨i, -, -, -, sh, o⟩ := K.named _ m seen e
  obtain ⟨d, hd, -, w⟩ := P.named _ m seen e
  cases m with
  | attempt a' at' x₁ x₂ u y =>
    obtain rfl : a' = a := by simpa [Named.item] using i
    refine ⟨at', x₁, x₂, u, y, seen, d.1, e, hd, sh, ?_, ?_, fun c hc => ⟨?_, ?_⟩⟩
    · simpa [item, only, Named.learn, attemptAt, cutVault] using congrArg (·.attempt a') (w j h)
    · simpa [item, only, Named.learn] using congrArg (·.places a') (w j h)
    · refine Eq.trans ?_ (attemptAt_mem hR hc (x₁ 0) (x₂ 0) (u 0 0) 0 0 _ _ _ _ _ y)
      simpa [only, Named.learn, attemptAt] using congrArg (·.attempt a') (o c)
    · simpa [only, Named.learn] using congrArg (·.places a') (o c)
  | kit => simp [Named.item] at i
  | coin => simp [Named.item] at i
theorem kit_facts (hR : R.Ok) {κ : Name} (h : s.desk.book.mark j (.kit κ) ≠ none) : ∃ lane rho y seen, ∃ z : LinearMap.ker R.long.tr,
    s.named (.kit κ) = some (.kit κ lane rho y, seen) ∧ T (.cover κ) = some z ∧
    let pts := kitAt C' (rho (cutKits seen s.vault.kits)) z (fun b => if (s.vault.kits κ).Passes b.val then 1 else 0) y
    (t.desk.mine j).kit κ = pts j ∧ (t.desk.mine j).lane κ = lane ∧ ∀ c ∈ C', (s.desk.mine c).kit κ = pts c ∧ (s.desk.mine c).lane κ = lane := by
  obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 (K.marks j _ h)
  obtain ⟨i, -, se, -, -, o⟩ := K.named _ m seen e
  obtain ⟨d, hd, -, w⟩ := P.named _ m seen e
  cases m with
  | kit κ' lane rho y =>
    obtain rfl : κ' = κ := by simpa [Named.item] using i
    refine ⟨lane, rho, y, seen, d.2, e, hd, ?_, ?_, fun c hc => ⟨?_, ?_⟩⟩
    · simpa [item, only, Named.learn, cutVault, cutKits, se, kitAt] using congrArg (·.kit κ') (w j h)
    · simpa [item, only, Named.learn] using congrArg (·.lane κ') (w j h)
    · refine Eq.trans ?_ (kitAt_mem hR hc (rho fun _ => ⟨0, 0, 0⟩) 0 (fun b => if (⟨0, 0, 0⟩ : Kit).Passes b.val then 1 else 0) _ _ _ y)
      simpa [only, Named.learn, kitAt] using congrArg (·.kit κ') (o c)
    · simpa [only, Named.learn] using congrArg (·.lane κ') (o c)
  | attempt => simp [Named.item] at i
  | coin => simp [Named.item] at i
theorem coin_facts (hR : R.Ok) {n : Name} (h : s.desk.book.mark j (.coin n) ≠ none) :
    (t.desk.mine j).coin n = R.ptsK.fill R.slotK C' (R.enc (s.vault.coins n)) (fun c => (s.desk.mine c).coin n) j := by
  obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 (K.marks j _ h)
  obtain ⟨i, -, -, -, -, o⟩ := K.named _ m seen e
  obtain ⟨d, -, -, w⟩ := P.named _ m seen e
  cases m with
  | coin n' y =>
    obtain rfl : n' = n := by simpa [Named.item] using i
    have a : (t.desk.mine j).coin n' = R.ptsK.fill R.slotK C' (R.enc (s.vault.coins n')) y j := by
      simpa [item, only, Named.learn, cutVault] using congrArg (·.coin n') (w j h)
    rw [a]
    refine congrFun (Points.fill_congr _ _ _ fun c hc => ?_) j
    have b := congrArg (·.coin n') (o c)
    simp only [only, Named.learn, if_true, update_self] at b
    rw [b, Points.fill_mem hR.slotK _ _ hc]
  | attempt => simp [Named.item] at i
  | kit => simp [Named.item] at i
omit K in
theorem key_facts (h : s.shared) : ∃ y, (t.desk.mine j).key = keyPoints C' key.2 y j ∧ ∀ c ∈ C', (s.desk.mine c).key = keyPoints C' key.2 y c := by
  obtain ⟨y, e⟩ := P.key h
  exact ⟨y, (e j).1, fun c hc => (e c).2.trans (keyPoints_mem hc ..)⟩

end LargeTables.Wire.Ends.Real
