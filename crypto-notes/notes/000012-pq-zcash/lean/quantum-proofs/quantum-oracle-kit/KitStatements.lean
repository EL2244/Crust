import OracleKit.Halting
import OracleKit.Resample
import OracleKit.Commit
import OracleKit.TwoLayers
import OracleKit.Budgets
import OracleKit.Calls
import OracleKit.WalkRun
import OracleKit.LinkRun
import OracleKit.ClassicClosed
import OracleKit.ClassicBad
import OracleKit.Widen
import OracleKit.PartyHiding
import OracleKit.PartyBad
import OracleKit.ClassicAtomic
/-! The lemmas. The definitions are in OracleKit/Model.lean, Notions.lean, Derived.lean, ViewDefs.lean, QueryList.lean, Runs.lean, PartyDefs.lean and WideDefs.lean, which takes the Fourier transform four from Round.lean. -/
open Finset Classical Matrix DepthBound OracleKit
open scoped BigOperators
noncomputable section
namespace KitResults
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

section runs
variable [Inhabited M] [Inhabited C] {D : ℕ}

/-! ### K1 and K2 -/
section
variable {Ω Z : Type} [Fintype Ω] [Fintype Z] (μ : OracleKit.Dist Ω)
/-- K1: the distance, and the events, which may depend on the whole sample ω. -/
theorem k1 (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (depth : ∀ ω, (P ω).Depth D) (E : Ω → C → St Y M n T → Prop) :
    let Δ := √(μ.mean fun ω => (P ω).gap (HL ω) (HR ω) (H' ω))
    Δ ≤ 2 * √(min D T * μ.mean fun ω => (P ω).hits (HR ω) (H' ω) (S ω)) ∧
    Near (μ.mean fun ω => (P ω).pr (HL ω) (H' ω) (E ω)) (μ.mean fun ω => (P ω).pr (HR ω) (H' ω) (E ω)) Δ :=
  ⟨k1_dist μ P HL HR H' S agree depth, k1_events μ P HL HR H' E⟩
/-- K1: the sum of the α_s, when world R depends only on z. -/
theorem k1_hidden (z : Ω → Z) (P : Z → Prog X Y M C n T) (HR H' : Z → X → Y) (S : Ω → Finset X) (e : Z → ℝ)
    (e0 : ∀ a, 0 ≤ e a) (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e a * μ.pr (z · = a)) :
    (μ.mean fun ω => (P (z ω)).hits (HR (z ω)) (H' (z ω)) (S ω)) ≤ T * μ.mean fun ω => e (z ω) :=
  k1_alpha μ z P HR H' S e e0 hid
theorem k1_classical (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (cl : ∀ ω, (P ω).Classic) (E : Ω → C → St Y M n T → Prop) :
    |(μ.mean fun ω => (P ω).pr (HL ω) (H' ω) (E ω)) - μ.mean fun ω => (P ω).pr (HR ω) (H' ω) (E ω)|
      ≤ μ.mean fun ω => (P ω).hits (HR ω) (H' ω) (S ω) := k1_classic μ P HL HR H' S agree cl E
/-- K2. -/
theorem k2 (μ : OracleKit.Dist Z) (P : Z → Prog X Y M C n T) (H' : Z → X → Y) {g : ℕ} (Tg : Z → X → Y → Prop) (e : Z → ℝ)
    (e0 : ∀ a, 0 ≤ e a) (thin : ∀ a x, Thin (Tg a x) (e a)) (out : Z → C → St Y M n T → Fin g → X) :
    let win := μ.mean fun a => 𝔼 H, (P a).pr H (H' a) fun l w => ∃ i, Tg a (out a l w i) (H (out a l w i))
    ((∀ a, (P a).Depth D) → win ≤ (2 * √(min D T * T) + √g) ^ 2 * μ.mean e) ∧
    ((∀ a, (P a).Classic) → win ≤ (T + g) * μ.mean e) :=
  ⟨fun d => OracleKit.k2 μ P H' d Tg e e0 thin out, fun c => k2_classic μ P H' c Tg e e0 thin out⟩
/-- S4 for K1: mine marks the attacker's rounds. -/
theorem k1_parties (P : Ω → Prog X Y M C n T) (HL HR H' : Ω → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR ω x) (mine : Ω → Cfg X Y M C n T → Prop) {rA rC : Ω → Cfg X Y M C n T → ℕ} {DA DC : ℕ}
    (numA : ∀ ω, (P ω).Numbers (mine ω) (rA ω) DA) (numC : ∀ ω, (P ω).Numbers (¬ mine ω ·) (rC ω) DC) :
    √(μ.mean fun ω => (P ω).gap (HL ω) (HR ω) (H' ω))
      ≤ 2 * √(DA * μ.mean fun ω => (P ω).hitsBy (mine ω) (HR ω) (H' ω) (S ω))
        + 2 * √(DC * μ.mean fun ω => (P ω).hitsBy (¬ mine ω ·) (HR ω) (H' ω) (S ω)) :=
  OracleKit.k1_parties μ P HL HR H' S agree mine numA numC
theorem k1_hidden_party (z : Ω → Z) (P : Z → Prog X Y M C n T) (HR H' : Z → X → Y) (S : Ω → Finset X) (e : Z → ℝ)
    (e0 : ∀ a, 0 ≤ e a) (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e a * μ.pr (z · = a))
    (who : Z → Cfg X Y M C n T → Prop) {t : ℝ} (le : ∀ a, (P a).asked (who a) (HR a) (H' a) ≤ t) :
    (μ.mean fun ω => (P (z ω)).hitsBy (who (z ω)) (HR (z ω)) (H' (z ω)) (S ω)) ≤ t * μ.mean fun ω => e (z ω) :=
  k1_alpha_by μ z P HR H' S e e0 hid who le
/-- S4 for K2. -/
theorem k2_parties (μ : OracleKit.Dist Z) (P : Z → Prog X Y M C n T) (H' : Z → X → Y) {g : ℕ}
    (Tg : Z → X → Y → Prop) (e : Z → ℝ) (e0 : ∀ a, 0 ≤ e a) (thin : ∀ a x, Thin (Tg a x) (e a))
    (out : Z → C → St Y M n T → Fin g → X) (mine : Z → Cfg X Y M C n T → Prop) {rA rC : Z → Cfg X Y M C n T → ℕ}
    {DA DC TA l : ℕ} (numA : ∀ a, (P a).Numbers (mine a) (rA a) DA) (numC : ∀ a, (P a).Numbers (¬ mine a ·) (rC a) DC)
    (inA : ∀ a H, (P a).asked (mine a) H (H' a) ≤ TA) (inC : ∀ a H, (P a).asked (¬ mine a ·) H (H' a) ≤ l) :
    (μ.mean fun a => 𝔼 H, (P a).pr H (H' a) fun l w => ∃ i, Tg a (out a l w i) (H (out a l w i)))
      ≤ (2 * √(DA * TA) + 2 * √(DC * l) + √g) ^ 2 * μ.mean e :=
  OracleKit.k2_parties μ P H' Tg e e0 thin out mine numA numC inA inC
end

/-! ### K3 -/
section
variable (P : Prog X Y M C n T) {N : ℕ} {p : ℝ} (E : C → St Y M n T → (X → Y) → Prop)
/-- K3, for Closes at times that the attacker chooses. -/
theorem k3 (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (coined : P.Coined p) (p0 : 0 ≤ p) :
    let Δ := 2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)
    Near (P.prL E) (P.prR E) Δ ∧ (4 * T * p ≤ 1 → P.dist ≤ Δ) :=
  ⟨OracleKit.k3 P legal depth closes coined p0 E, k3_dist P legal depth closes coined p0⟩
/-- (E) for the two worlds. -/
theorem k3_distance : Near (P.prL E) (P.prR E) P.dist := k3_events P E
/-- Evaluating α and β. -/
theorem k3_views {W : Type} (w : C → (X → Y) → W) {e : ℝ} (e0 : 0 ≤ e) (r : ℕ) :
    (P.Hidden w e → P.alpha ≤ T * e) ∧ (P.Unguessed w r e → P.beta r ≤ T * e) ∧
    (P.All (fun c o => ∀ Z, o = .close Z → c.closes = r → c.rounds = 0) .start → P.beta r = 0) :=
  ⟨alpha_le P w e0, beta_le P w e0, beta_zero P⟩
/-- K3b. -/
theorem k3b (plain : P.Plain) (coined : P.Coined p) (p0 : 0 ≤ p) :
    |P.prL E - P.prF fun l w H _ => E l w H| ≤ 2 * √(T * p) + P.prF (fun _ _ _ ov => ov) ∧
    √(P.prL E) ≤ 2 * √(T * p) + √((P.prF fun l w H _ => E l w H) + P.prF fun _ _ _ ov => ov) :=
  OracleKit.k3b P plain coined p0 E
/-- K3 and K3b for a classical attacker. -/
theorem k3_classical (cl : P.Classic) (coined : P.Coined p) (p0 : 0 ≤ p) :
    (P.Legal → |P.prL E - P.prR E| ≤ P.alpha + P.betaList + T * p) ∧
    (P.Plain → |P.prL E - P.prF fun l w H _ => E l w H| ≤ T * p + P.prF fun _ _ _ ov => ov) :=
  ⟨fun l => k3_classic P cl l coined p0 E, fun l => k3b_classic P cl l coined p0 E⟩
/-- K3c: p pays for the coined Closes and for the runs. -/
theorem k3c (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (paid : Paid P .start p) (p0 : 0 ≤ p) :
    let Δ := 2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)
    Near (P.prL E) (P.prR E) Δ ∧ (4 * T * p ≤ 1 → P.dist ≤ Δ) :=
  ⟨near_of_small P (k3c_dist P legal depth closes paid p0) E, k3c_dist P legal depth closes paid p0⟩
theorem k3c_classical (cl : P.Classic) (legal : P.Legal) (paid : PaidList P .start p) :
    |P.prL E - P.prR E| ≤ P.alpha + P.betaList + T * p := k3c_classic P cl legal paid E
theorem run_mass (l : ℕ) {p : ℕ → ℝ} (p0 : ∀ j, 0 ≤ p j) : runMass l p ≤ (∑ j ∈ range l, √(p j)) ^ 2 := runMass_le l p0
/-- S2: P is the run and P₀ the ideal run, and both agree with P' until it halts. -/
theorem halting {bad : C → Prop} {P₀ P' : Prog X Y M C n T} (h : Halts bad P P') (h₀ : Halts bad P₀ P') {Δ : ℝ}
    (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) :
    |P.prL E - P₀.prR E| ≤ Δ + P'.prR (fun l _ _ => bad l) ∧ √(P.prL E) ≤ Δ + √(P₀.prR E + P'.prR fun l _ _ => bad l) :=
  OracleKit.halting h h₀ near E
/-- S2 for any ideal law p₀ that covers world R of P' outside bad. -/
theorem halting_ideal {bad : C → Prop} {P' : Prog X Y M C n T} (h : Halts bad P P')
    (p₀ : (C → St Y M n T → (X → Y) → Prop) → ℝ) (cover : ∀ E, (P'.prR fun l w H => E l w H ∧ ¬ bad l) ≤ p₀ E)
    (compl : ∀ E, (p₀ fun l w H => ¬ E l w H) = 1 - p₀ E) {Δ : ℝ} (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) :
    |P.prL E - p₀ E| ≤ Δ + P'.prR (fun l _ _ => bad l) ∧ √(P.prL E) ≤ Δ + √(p₀ E + P'.prR fun l _ _ => bad l) :=
  OracleKit.halting_ideal h p₀ cover compl near E
/-- S2: the second bound, with the one event "E or bad". -/
theorem halting_union {bad : C → Prop} {P' : Prog X Y M C n T} (h : Halts bad P P') {Δ : ℝ}
    (near : ∀ E, Near (P'.prL E) (P'.prR E) Δ) : √(P.prL E) ≤ Δ + √(P'.prR fun l w H => E l w H ∨ bad l) :=
  OracleKit.halting_union h near E
/-- S2: α for the halted run P' comes from the rounds marked who in the ideal run P. Under the hypothesis on e in P, the
rounds of a party with t inputs meet Cl ∖ Rel with probability at most t e. -/
theorem halting_party {bad : C → Prop} {P' : Prog X Y M C n T} (who : Cfg X Y M C n T → Prop) :
    (Halts bad P P' → P'.Misses who → P'.alpha ≤ P.alphaBy who) ∧
    ∀ {W : Type} (w : C → (X → Y) → W) (e t : ℝ), 0 ≤ e → P.HiddenFrom w who e → 𝔼 H', P.inputs H' who ≤ t →
      P.alphaBy who ≤ t * e :=
  ⟨fun h m => halts_alphaBy h m, fun w _ _ e0 h f => alphaBy_le P w who e0 h f⟩
/-- S2: halting lowers α and β and keeps the conditions of K3. -/
theorem halting_lowers {bad : C → Prop} {P' : Prog X Y M C n T} (h : Halts bad P P') (p0 : 0 ≤ p) :
    P'.alpha ≤ P.alpha ∧ (∀ r, P'.beta r ≤ P.beta r) ∧ (P.Legal → P'.Legal) ∧ (P.Depth D → P'.Depth D) ∧
    (P.Closes N → P'.Closes N) ∧ (P.Coined p → P'.Coined p) := halts_lower h p0
/-- S2: if only the rounds marked who can meet Cl ∖ Rel, the first term of K3 and K3c has their depth DA and budget TA. -/
theorem k3_one_party {who : Cfg X Y M C n T → Prop} {r : Cfg X Y M C n T → ℕ} {DA : ℕ} (miss : P.Misses who) :
    (P.Legal → P.Numbers who r DA → P.Closes N → Paid P .start p → 0 ≤ p →
      Near (P.prL E) (P.prR E) (2 * √(DA * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p))) ∧
    (0 ≤ p → P.Coined p → Paid P .start p) ∧
    ∀ {W : Type} (w : C → (X → Y) → W) (e TA : ℝ), 0 ≤ e → P.HiddenFrom w who e → 𝔼 H', P.inputs H' who ≤ TA →
      P.alpha ≤ TA * e :=
  ⟨fun l k c d p0 => k3_party P l k miss c d p0 E, paid_of_coined P, fun w _ _ e0 h f => alpha_le_from P w who e0 miss h f⟩
end

/-! ### K3a and K5. The run depends on the rows f in any way, and closed calls are answered from G f. -/
section
variable {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] {U : ℕ} (row : K × Ms ↪ X)
  (P : (Fin U → Ms → Y) → Prog X Y M C n T) (G : (Fin U → Ms → Y) → X → Y)
theorem k3a (E : (Fin U → K) → (X → Y) → C → St Y M n T → Prop) :
    let L := 𝔼 k, 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E k H)
    let R := 𝔼 k, 𝔼 H, 𝔼 H', (P (rows row k H')).pr H (G (rows row k H')) (E k (merge (rowSet row k) H' H))
    ((∀ f, (P f).Depth D) → Near L R (2 * √(min D T * T * U / Fintype.card K))) ∧
    ((∀ f, (P f).Classic) → |L - R| ≤ T * U / Fintype.card K) :=
  ⟨fun d => OracleKit.k3a row P G d E, fun c => k3a_classic row P G c E⟩
omit [Inhabited M] [Inhabited C] in
/-- The rows of H' are independent random functions unless two keys collide. -/
theorem k3a_rows (F : (Fin U → Ms → Y) → ℝ) (F0 : ∀ f, 0 ≤ F f) (F1 : ∀ f, F f ≤ 1) :
    |(𝔼 k : Fin U → K, 𝔼 H', F (rows row k H')) - 𝔼 f, F f| ≤ U ^ 2 / (2 * Fintype.card K) := k3a_ideal row F F0 F1
theorem k5 (E : (Fin U → Ms → Y) → C → St Y M n T → Prop) (lists : 0 < Fintype.card K / U) :
    |(𝔼 k, 𝔼 H, (P (rows row k H)).pr H (G (rows row k H)) (E (rows row k H))) - 𝔼 f, 𝔼 H, (P f).pr H (G f) (E f)|
      ≤ 4 * T ^ 2 / (Fintype.card K / U : ℕ) + U ^ 2 / (2 * Fintype.card K) := OracleKit.k5 row P G E lists
end

/-! ### K4 for a run. H' is any fixed table. -/
section
variable (P : Prog X Y M C n T) (H' : X → Y) (Bad : C → DB X Y → Prop)
/-- Compressing H does not change the run, and a step acts on the compressed state as S O S. -/
theorem compressed_run (E : C → St Y M n T → Prop) : P.cpr H' (fun l w _ => E l w) = 𝔼 H, P.pr H H' E ∧
    ∀ (c : Cfg X Y M C n T) o e, (c.next o e).camp H' = c.cstep H' o e (c.camp H') :=
  ⟨cpr_view P H' E, fun c o e => camp_next c H' o e⟩
variable (start : ¬ Bad default fun _ => none)
include start
theorem k4b (depth : P.Depth D) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ s ∈ range D, √(P.leak H' Bad s) + √(P.eta H' Bad) :=
  OracleKit.k4b P H' Bad start depth
/-- K4c, at any depth and width. -/
theorem k4c (δ : ℕ → ℝ) (δ0 : ∀ s, 0 ≤ δ s)
    (flip : ∀ s l Γ x, Γ x = none → entries Γ < s → s ≤ T → Thin (Flips (Bad l) Γ x) (δ s)) :
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ ∑ s ∈ Icc 1 T, √(6 * δ s) + √(P.eta H' Bad) := OracleKit.k4c P H' Bad start δ δ0 flip
theorem k4c_classical (cl : P.Classic) (δ : ℕ → ℝ) (δ0 : ∀ s, 0 ≤ δ s)
    (flip : ∀ s l Γ x, Γ x = none → entries Γ < s → s ≤ T → ¬ Bad l Γ → Thin (Flips (Bad l) Γ x) (δ s)) :
    P.badList H' Bad ≤ P.etaList H' Bad + ∑ s ∈ Icc 1 T, δ s := k4c_classic P H' Bad cl start δ δ0 flip
/-- K4d, with components ι and classes Fin h. -/
theorem k4d {ι : Type} [Fintype ι] {h : ℕ} (comp : X → ι) (cls : X → Fin h) (B : C → ι → DB X Y → Prop)
    (union : ∀ l Γ, Bad l Γ ↔ ∃ i, B l i Γ) (reads : ∀ l i, Reads (B l i) (comp · = i))
    (a : ι → Fin h → ℝ) (a0 : ∀ i j, 0 ≤ a i j) {s : ℝ} (s0 : 0 ≤ s) (le : ∀ i, ∑ j, a i j ≤ s)
    (blk : ∀ l i j (A : Finset X) χ, (∀ x ∈ A, comp x = i ∧ cls x = j) →
      Lk (B l i) (block A χ) (fun Γ => ¬ B l i Γ ∧ Room T A Γ) √(#A * a i j)) (depth : P.Depth D) :
    ∑ s ∈ range D, √(P.leak H' Bad s) ≤ √(D * T * s) ∧
    √(P.cpr H' fun l _ Γ => Bad l Γ) ≤ √(min D T * T * s) + √(P.eta H' Bad) :=
  OracleKit.k4d P H' Bad comp cls B union reads a a0 s0 le blk start depth
/-- (F*) in K4d, for at most ρ roots that the label names. -/
theorem walks_in_run {Dg ι : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : C → Finset ι) {ρ L m : ℕ}
    (few : ∀ a, #(R a) ≤ ρ) (nxt : C → ι → List X → Option (Dg × Finset X)) {Link : X → Prop}
    (bd : ∀ a r, (Walk.mk dig (nxt a r)).Bounded Link L m) (g : C → ι → List X → Prop)
    (hB : ∀ a Γ, Bad a Γ ↔ Collide dig (fun x x' => Link x ∧ Link x') Γ ∨
      ∃ r ∈ R a, ∃ l, (Walk.mk dig (nxt a r)).Finds Γ l ∧ nxt a r l = none ∧ g a r l) (depth : P.Depth D) :
    √(P.cpr H' fun a _ Γ => Bad a Γ)
      ≤ √(min D T * T * (12 * T * p + ρ * (6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * p))) + √(P.eta H' Bad) :=
  OracleKit.walks_in_run P H' flat p0 R few nxt bd g Bad hB start depth
/-- S4: mine marks the attacker's rounds. -/
theorem budgets (mine : Cfg X Y M C n T → Prop) {rA rC : Cfg X Y M C n T → ℕ} {DA DC : ℕ} {TA l s : ℝ}
    (numA : P.Numbers mine rA DA) (numC : P.Numbers (¬ mine ·) rC DC)
    (inA : P.inputs H' mine ≤ TA) (inC : P.inputs H' (¬ mine ·) ≤ l) (s0 : 0 ≤ s)
    (blk : ∀ a A χ, Lk (Bad a) (block A χ) (fun Γ => ¬ Bad a Γ ∧ Room T A Γ) √(#A * s)) :
    √(P.cpr H' fun a _ Γ => Bad a Γ) ≤ √(DA * TA * s) + √(DC * l * s) + √(P.eta H' Bad) :=
  k4d_budgets P H' Bad mine numA numC inA inC s0 blk start
/-- S4, with K4c for the attacker and K4d for the challenger, whose inputs cnt counts. -/
theorem budgets_mixed (mine : Cfg X Y M C n T → Prop) {cnt rC : Cfg X Y M C n T → ℕ} {TA DC l : ℕ} {s : ℝ}
    (counts : P.Counts mine cnt TA l) (numC : P.Numbers (¬ mine ·) rC DC) (δ : ℕ → ℝ) (δ0 : ∀ k, 0 ≤ δ k)
    (flip : ∀ k a Γ x, Γ x = none → entries Γ < k + l → k ≤ TA → Thin (Flips (Bad a) Γ x) (δ k)) (s0 : 0 ≤ s)
    (blk : ∀ a A χ, Lk (Bad a) (block A χ) (fun Γ => ¬ Bad a Γ ∧ Room T A Γ) √(#A * s)) :
    √(P.cpr H' fun a _ Γ => Bad a Γ) ≤ ∑ k ∈ Icc 1 TA, √(6 * δ k) + √(DC * l * s) + √(P.eta H' Bad) :=
  k4_mixed H' Bad P mine counts numC δ δ0 flip s0 blk start
omit start
/-- A bound for each H' gives the bound in world R. -/
theorem world_R {a : ℝ} (a0 : 0 ≤ a) (E : C → St Y M n T → DB X Y → Prop) (h : ∀ H', √(P.cpr H' E) ≤ a + √(P.eta H' Bad)) :
    √(𝔼 H', P.cpr H' E) ≤ a + √(𝔼 H', P.eta H' Bad) := mean_bad P Bad a0 E h
/-- (W) and (F) in K4d, with the prices of S7(iv): Bad is a collision, or g z for an entry z. -/
theorem links_in_run {Dg : Type} {h m μ : ℕ} (k : Links X Y Dg h) {R : X → X → Prop} (bd : k.Bounded R m μ) {p γ : ℝ}
    (flat : Flat k.dig p) (p0 : 0 ≤ p) (g : C → X → DB X Y → Prop) (ε : Fin h → ℝ) (ε0 : ∀ j, 0 ≤ ε j)
    (thin : ∀ a z Γ, Thin (fun y => g a z (Function.update Γ z (some y))) (ε (k.cls z)))
    (kind : (p ≤ 1 / 2 ^ 11 ∧ (∀ a, k.Local (g a)) ∧ γ = 13 * m * μ) ∨ ((∀ a, k.Full (g a)) ∧ γ = 24 * μ)) (depth : P.Depth D) :
    let Bad := fun a Γ => Collide k.dig R Γ ∨ ∃ z, g a z Γ
    √(P.cpr H' fun a _ Γ => Bad a Γ) ≤ √(min D T * T * ∑ j, (12 * T * p + 6 * ε j + γ * T * p)) + √(P.eta H' Bad) :=
  OracleKit.links_in_run P H' k bd flat p0 g ε ε0 thin kind depth
/-- (F*) in K4d, for roots in cells: the walk from the input z finds l, and the entry at z lies in J a z l. -/
theorem walks_from_cells {Dg : Type} {dig : Y → Dg} {p ε : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (ε0 : 0 ≤ ε) {L m : ℕ}
    (nxt : C → X → List X → Option (Dg × Finset X)) {Link : X → Prop} (bd : ∀ a z, (Walk.mk dig (nxt a z)).Bounded Link L m)
    (J : C → X → List X → Y → Prop) (thin : ∀ a z l, Thin (J a z l) ε)
    (hB : ∀ a Γ, Bad a Γ ↔ Collide dig (fun x x' => Link x ∧ Link x') Γ ∨
      ∃ z, ¬ Link z ∧ ∃ l, (Walk.mk dig (nxt a z)).Finds Γ l ∧ nxt a z l = none ∧ In (J a z l) (Γ z)) (depth : P.Depth D) :
    √(P.cpr H' fun a _ Γ => Bad a Γ)
      ≤ √(min D T * T * (12 * T * p + 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * T * p + 6 * ε)) + √(P.eta H' Bad) :=
  OracleKit.walks_from_cells P H' flat p0 ε0 nxt bd J thin Bad hB depth
theorem collision_in_database {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop)
    (depth : P.Depth D) : P.cpr H' (fun _ _ => Collide dig R) ≤ min (12 * D * T ^ 2 * p) (8 / 3 * T ^ 3 * p) :=
  collision_bound P H' flat p0 R depth
theorem collision_in_list (cl : P.Classic) {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p)
    (R : X → X → Prop) : P.badList H' (fun _ => Collide dig R) ≤ T ^ 2 * p / 2 := collision_classic P H' cl flat p0 R
/-- K4e in a run. -/
theorem read_out (log : C → St Y M n T → Finset (X × Y)) {l : ℕ}
    (logged : P.Ends (fun c => ∀ w, #(log c.lab w) ≤ l ∧ ∀ H, c.ψ H H' w ≠ 0 → ∀ q ∈ log c.lab w, H q.1 = q.2) .start)
    (win Bad : C → St Y M n T → DB X Y → Prop)
    (imp : ∀ a w Γ, win a w Γ → (∀ q ∈ log a w, Γ q.1 = some q.2) → Bad a w Γ) :
    P.cpr H' win ≤ P.cpr H' Bad + 2 * l / Fintype.card Y := OracleKit.read_out P H' log logged win Bad imp
/-- A collision of the oracle itself, with two queries left to check it. -/
theorem collision_in_oracle {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p)
    (P : Prog X Y M (Finset (X × Y)) n T) (plain : P.Plain) (depth : P.Depth D) (j : Fin n) (out : St Y M n T → X × X) :
    𝔼 H, P.pr H H' (fun _ w => w.1 + 2 ≤ T ∧ (out w).1 ≠ (out w).2 ∧ dig (H (out w).1) = dig (H (out w).2))
      ≤ min (12 * (D + 2) * T ^ 2 * p) (8 / 3 * T ^ 3 * p) + 4 / Fintype.card Y :=
  find_collision H' flat p0 P plain depth j out
end

/-! ### Cells of different widths. The run P sees only π x (H x), and widen π P is a run against H. -/
section
variable {Z : Type} [Fintype Z] [AddCommGroup Z] (π : X → Y →+ Z) (P : Prog X Z M C n T)
/-- Events of the label, Cl and the registers, and inputs in a set that Cl and Rel give, have the same probabilities. -/
theorem widths (H H' : X → Y) (E : C → Finset X → St Z M n T → Prop) (S : Finset X → Finset X → Finset X) :
    ((P.widen π).leaves fun c => wt (fun w => E c.lab c.cl (down w)) (c.ψ H H'))
      = (P.leaves fun c => wt (E c.lab c.cl) (c.ψ (narrow π H) (narrow π H'))) ∧
    ((P.widen π).nodes fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ H H'))
      = P.nodes fun c o => wt (o.Hits (S c.cl c.rel)) (c.ψ (narrow π H) (narrow π H')) :=
  ⟨widen_leaves π P H H' E, widen_hits π P H H' S⟩
theorem widths_fit {N : ℕ} {p : ℝ} : (P.Depth D → (P.widen π).Depth D) ∧ (P.Legal → (P.widen π).Legal) ∧
    (P.Closes N → (P.widen π).Closes N) ∧ (0 ≤ p → P.Coined p → (P.widen π).Coined p) ∧ (P.Plain → (P.widen π).Plain) :=
  widen_fits π P
omit [Inhabited M] [Inhabited C] in
/-- The cut values are uniform on the ranges and independent. -/
theorem widths_uniform (f : (X → Z) → ℝ) : 𝔼 H, f (narrow π H) = 𝔼 G : ∀ x, (π x).range, f fun x => G x := narrow_mean π f
/-- K2 for an oracle with a range for each point. -/
theorem k2_widths (H' : X → Y) {g : ℕ} (depth : P.Depth D) (Tg : X → Z → Prop) {e : ℝ} (e0 : 0 ≤ e)
    (thin : ∀ x, Thin (fun z : (π x).range => Tg x z) e) (out : C → St Z M n T → Fin g → X) :
    𝔼 G : ∀ x, (π x).range, P.pr (fun x => G x) (narrow π H') (fun l w => ∃ i, Tg (out l w i) (G (out l w i)))
      ≤ (2 * √(min D T * T) + √g) ^ 2 * e := k2_narrow π P H' depth Tg e0 thin out
end
end runs

/-- K4e, given any event E of the registers. -/
theorem k4e {W : Type} [Fintype W] (ψ : (X → Y) → W → ℂ) (log : W → Finset (X × Y)) {l : ℕ} (size : ∀ w, #(log w) ≤ l)
    (logged : ∀ H w, ψ H w ≠ 0 → ∀ q ∈ log w, H q.1 = q.2) (E : W → Prop) :
    compressed ψ (fun w Γ => E w ∧ ∃ q ∈ log w, Γ q.1 ≠ some q.2)
      ≤ 2 * l / Fintype.card Y * compressed ψ fun w _ => E w := OracleKit.k4e ψ log size logged E
/-- K4e for calls that read part of a cell: call i finds the value at x i in a set of density q i. -/
theorem k4e_part {W ι : Type} [Fintype W] (ψ : (X → Y) → W → ℂ) (log : W → Finset ι) (x : ι → X) (J : ι → Y → Prop) (q : ι → ℝ)
    (thin : ∀ i, Thin (J i) (q i)) {b : ℝ} (size : ∀ w, ∑ i ∈ log w, q i ≤ b)
    (logged : ∀ H w, ψ H w ≠ 0 → ∀ i ∈ log w, J i (H (x i))) (E : W → Prop) :
    compressed ψ (fun w Γ => E w ∧ ∃ i ∈ log w, ¬ In (J i) (Γ (x i))) ≤ 2 * b * compressed ψ fun w _ => E w :=
  OracleKit.k4e_part ψ log x J q thin size logged E
/-- Below an open call that returned y, whatever follows, the state vanishes unless the oracle gave y. -/
theorem call_logged (c : Cfg X Y M C n T) (x : X) (j : Fin n) (k : Y → Prog X Y M C n T) (r : Y → Cfg X Y M C n T → Prop)
    (h : ∀ y c', (∀ H H', c'.ψ H H' ≠ 0 → merge c.rel H' H x = y) → r y c') :
    ∀ a b, (k (b - a)).Ends (r (b - a))
      (((c.next (.read Y (·.2.2 j)) a).next (.round fun _ i => if i = j then some x else none) true).next (.read Y (·.2.2 j)) b) :=
  fun a b => ((asked_sure c x j a b).ends _).mono (h _)

/-! ### Cells and blocks -/
theorem k4a (χ : AddChar Y ℂ) {L : Y → Prop} {q : ℝ} (t : Thin L q) :
    Lk (In L) (cellU χ) (¬ In L ·) √(6 * q) ∧ Lk (¬ In L ·) (cellU χ) (In L) √(6 * q) ∧
    Lk (In L) (cellU χ)ᴴ (¬ In L ·) √(6 * q) ∧ Lk (¬ In L ·) (cellU χ)ᴴ (In L) √(6 * q) ∧
    Lk (In L) swap (¬ In L ·) √(2 * q) ∧
    Lk (In L) (Matrix.of fun v w => if v = w then 0 else cellU χ v w) (In L) (6 * q) := OracleKit.k4a χ t

variable {Dg ι : Type} [Fintype ι] {A : Finset X} (χ : X → AddChar Y ℂ) {Γ₀ : DB X Y} {p q : ℝ} {G : DB X Y → Prop}
/-- (U). -/
theorem one_cell {x : X} (hx : x ∈ A) {L : Y → Prop} (t : Thin L q) :
    Lk (fun Γ => In L (Γ x)) (block A χ) (fun Γ => ¬ In L (Γ x)) √(6 * q) := OracleKit.one_cell χ hx t
/-- (L). -/
theorem few_cells {E : DB X Y → Prop} {R : Finset X} (sub : R ⊆ A) (q0 : 0 ≤ q)
    (reads : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → (∀ x ∈ R, Γ x = Γ' x) → E Γ → E Γ')
    (flip : ∀ x ∈ R, ∀ Γ, Off A Γ₀ Γ → Thin (Flips E Γ x) q) :
    Lk E (block A χ) (fun Γ => ¬ E Γ ∧ Off A Γ₀ Γ) √(6 * #R ^ 2 * q) := OracleKit.few_cells χ sub q0 reads flip
/-- (C). -/
theorem collisions {dig : Y → Dg} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop) (T : ℕ) :
    Lk (Collide dig R) (block A χ) (fun Γ => ¬ Collide dig R Γ ∧ Room T A Γ) √(#A * (12 * T * p)) :=
  OracleKit.collisions χ flat p0 R T
/-- From classes and components to a whole block, as S4 asks. -/
theorem whole_block {h T : ℕ} (comp : X → ι) (cls : X → Fin h) (B : ι → DB X Y → Prop)
    (reads : ∀ i, Reads (B i) (comp · = i)) (a : ι → Fin h → ℝ) (a0 : ∀ i j, 0 ≤ a i j) {s : ℝ} (s0 : 0 ≤ s)
    (le : ∀ i, ∑ j, a i j ≤ s)
    (blk : ∀ i j (A : Finset X) χ, (∀ x ∈ A, comp x = i ∧ cls x = j) →
      Lk (B i) (block A χ) (fun Γ => ¬ B i Γ ∧ Room T A Γ) √(#A * a i j)) :
    Lk (∃ i, B i ·) (block A χ) (fun Γ => (¬ ∃ i, B i Γ) ∧ Room T A Γ) √(#A * s) := classes χ comp cls B reads a a0 s0 le blk
/-- (W). -/
theorem links_defaults (s : Slots X Y Dg ι) (flat : Flat s.dig p) (p0 : 0 ≤ p) (small : p ≤ 1 / 2 ^ 11) (sub : ∀ b, s.El b ⊆ A)
    (pat : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → s.Q Γ → s.Q Γ' → s.Same Γ Γ' → G Γ → G Γ') :
    Lk (fun Γ => G Γ ∧ s.Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (∑ b, √(13 * #(s.El b) * p)) :=
  OracleKit.links_defaults χ s flat p0 small sub pat
/-- (F). -/
theorem full_openings (s : Slots X Y Dg ι) (flat : Flat s.dig p) (p0 : 0 ≤ p) (sub : ∀ b, s.El b ⊆ A)
    (full : ∀ Γ, Off A Γ₀ Γ → s.Q Γ → G Γ → ∀ b, ∃ x, s.Fills Γ b x)
    (pat : ∀ Γ Γ', Off A Γ₀ Γ → Off A Γ₀ Γ' → s.Q Γ → s.Q Γ' → s.SameCells Γ Γ' → G Γ → G Γ') :
    let σ := 6 * p * ∑ b, (#(s.El b) : ℝ)
    Lk (fun Γ => G Γ ∧ s.Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ s.Q Γ) ∧ Off A Γ₀ Γ) (min (√σ + σ) √(4 * σ)) :=
  OracleKit.full_openings χ s flat p0 sub full pat rfl
/-- (F*), for a set g of complete walks. -/
theorem walks (k : Walk X Y Dg) (flat : Flat k.dig p) (p0 : 0 ≤ p) {Link : X → Prop} {L m : ℕ} (bd : k.Bounded Link L m)
    (g : List X → Prop) :
    let G := fun Γ => ∃ l, k.Finds Γ l ∧ k.nxt l = none ∧ g l
    let Q := fun Γ => ¬ Collide k.dig (fun x x' => Link x ∧ Link x') Γ
    let σ := 6 * m * #A * p
    Lk (fun Γ => G Γ ∧ Q Γ) (block A χ) (fun Γ => ¬ G Γ ∧ Q Γ) (√σ + √L * σ) :=
  OracleKit.walks χ k flat p0 bd g (fun _ => Iff.rfl) (fun _ => Iff.rfl) rfl
/-- The squares of the three bounds. -/
theorem squares (El : ι → Finset X) (sub : ∀ b, El b ⊆ A) (p0 : 0 ≤ p) {L m T : ℕ} (le : #A ≤ T) :
    (∑ b, √(13 * #(El b) * p)) ^ 2 ≤ 13 * Fintype.card ι * (∑ b, (#(El b) : ℝ)) * p ∧
    ∑ b, (#(El b) : ℝ) ≤ Fintype.card ι * #A ∧ (Pairwise (fun b b' => Disjoint (El b) (El b')) → ∑ b, (#(El b) : ℝ) ≤ #A) ∧
    (√(6 * m * #A * p) + √L * (6 * m * #A * p)) ^ 2 ≤ 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * #A * p :=
  have a := link_squares El sub p0
  ⟨a.1, a.2.1, a.2.2, walk_square p0 le⟩
/-- S7(iv). Bad is a collision, or g z for an entry z. An entry in A makes g z true with density ε, and g z for an entry outside A costs γ #A p outside collisions. -/
theorem class_price {dig : Y → Dg} {ε γ : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (R : X → X → Prop)
    (g : X → DB X Y → Prop) (entry : ∀ z Γ, g z Γ → Γ z ≠ none) (T : ℕ)
    (self : ∀ Γ₀, ∀ z ∈ A, ∃ J, Thin J ε ∧ ∀ Γ, Off A Γ₀ Γ → ¬ Collide dig R Γ → (g z Γ ↔ In J (Γ z)))
    (link : ∀ Γ₀, ∀ z ∉ A, Lk (fun Γ => g z Γ ∧ ¬ Collide dig R Γ) (block A χ)
      (fun Γ => (¬ g z Γ ∧ ¬ Collide dig R Γ) ∧ Off A Γ₀ Γ) √(γ * #A * p)) :
    Lk (fun Γ => Collide dig R Γ ∨ ∃ z, g z Γ) (block A χ) (fun Γ => ¬ (Collide dig R Γ ∨ ∃ z, g z Γ) ∧ Room T A Γ)
      √(#A * (12 * T * p + 6 * ε + γ * T * p)) := OracleKit.class_price flat p0 ε0 γ0 R g entry χ T self link

end KitResults
