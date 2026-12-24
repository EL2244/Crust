import Rime.Counted.Proof.Sums.Ask
import Rime.Counted.Proof.Sums.Host
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}

def sumsRates (ρ : Row) : Rates :=
  { op := { a := 395000, op := 1 }, req := reqPrice ρ, call := { a := 400, call := 1 }, big := { a := 4400, big := 2, bit := 915 }
    bit₀ := 1, bit₁ := 1 }
abbrev spotted : Code := .comp .snd (.comp .snd .fst)
abbrev forward : Code := .comp .ask (.pair (.num 1) (.pair (.num 0) spotted))
theorem cell_made (x : Caps) : Made 300 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ (θ : Ghost x) φ a j (y : Dig × Fin x.ρ.n × Seed) s t, above a j s t →
    Cost.Ex E δ (beneath θ φ) (pair (code y) t) (reads Share.side true s.cells (.commit y.1 y.2.1 y.2.2)) (exact (α := Dig × Masked.Wraps x.ρ)) c
           (4100 + 2 * φ.big + 915 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E δ θ φ a j y s t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    have : Has (both (sized 514) (both (sized 4) (sized 386))) y (code y) := ⟨⟨rfl, Small.out y.1⟩, party_of y.2.1, rfl, Small.out y.2.2⟩
    exact within (Ex.recode exRead fun z => Ev.codes (ev_fst z.ok.1) (ev_snd' z.ok.2)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem point_made (x : Caps) : Made 800 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ (θ : Ghost x) φ a j z s t, above a j s t → Few (x := x) 10 (.s z) →
    (code (Ora.s (T := x.T) z)).size ≤ φ.β + 2 ^ 23 → Cost.Ex E δ (beneath θ φ) (pair (code (Dealt.Call.s (T := x.T) z)) t)
      (reads Share.side true s.cells z) exact c (oraFee θ ((sumsRates x.ρ).at φ) (.s z) - 100) := by
  refine ⟨Cost.pick (.comp .fst spotted) [forward, forward, forward, forward, forward, .comp (cell_made x).code (.pair (.comp .snd spotted) .snd),
    forward, forward] 0, fun E δ θ φ a j z s t h f l => ?_, Sized.out.trans (by decide +kernel)⟩
  have e : (code (Ora.s (T := x.T) z)).size = (code z).size + 4 := by
    change Nat.size 2 + 1 + (code z).size + 1 = _; simp only [sz]; omega
  have g := side_s (E := E) (δ := δ) (θ := θ) (φ := φ) (v := pair (code (Dealt.Call.s (T := x.T) z)) t) (z := z) (c := spotted) (m := 5)
    (s := (code z).size) ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, f⟩, le_rfl⟩ (by omega)
  have s3 : Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 7 = 3 := by decide
  have fee : oraFee θ ((sumsRates x.ρ).at φ) (.s z) = (if Heavy (x := x) (.s z) then 4400 + 2 * φ.big + 915 * φ.bit else 400 + φ.call) +
      ((code z).size + 4) + ((code z).size + 4) * φ.bit := by
    simp only [oraFee, back, e, sumsRates, Rates.at, Price.at]; split_ifs <;> ring
  rw [fee]
  cases z with
  | commit g' i d =>
    exact within (Ex.pick (k := 5) (m := 7) (by rfl) (by rfl) (((cell_made x).spec E δ θ φ a j (g', i, d) s t h).after (k := 9) (by rfl)))
      (by simp only [Heavy, if_true, s3]; omega)
  | _ => exact within (Ex.pick (m := 7) (by rfl) (by rfl) g) (by simp only [Heavy, if_true, Bool.false_eq_true, if_false, s3, sz]; omega)
abbrev ansCode (x : Caps) : Code := Cost.pick (.comp .fst (.comp .snd .fst))
  [.id, .id, (point_made x).code, .comp .ask (.pair (.num 0) (.pair (.num 0) spotted))] 0
theorem hosted_made (x : Caps) : Made 104000 fun c => ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] θ a j [Fact (j < 2 ^ 290)] z s p t,
    ¬ Dealt.Call.isOra z → (dealtPort θ ((sumsRates x.ρ).at φ)).call z (.inl p) → above a j s t →
    Cost.Ex E δ (beneath θ φ) (pair p t) (Share.host (W := x.W) x.U z s) (both ((dealtPort θ ((sumsRates x.ρ).at φ)).reply z) (above a (j + 1))) c
           ((dealtPort θ ((sumsRates x.ρ).at φ)).fee z) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.id, (boxTries_made x).code, bare (boxDeal_made x).code, bare (boxLoad_made x).code,
    bare (name_made x).code, bare (requested_made x).code] 0, fun E φ L δ _ θ a j _ z s p t hz hc ht => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨_, ⟨⟩, ⟨⟨rfl, -⟩, hc⟩, -⟩ := hc
  have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
  have s3 : Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 := by decide
  cases z with
  | s y => exact absurd rfl hz
  | f y => exact absurd rfl hz
  | tries =>
    exact within (Ex.pick (k := 1) (m := 3) (by rfl) (by rfl) ((boxTries_made x).spec E δ θ φ a j s _ t ht))
      (by simp only [dealtPort, port, sumsRates, Rates.at, Price.at, sz]; omega)
  | deal y =>
    exact within (Ex.pick (k := 2) (m := 3) (by rfl) (by rfl) (((boxDeal_made x).spec E δ θ φ a j y s t ht).after (k := 5) (by rfl)))
      (by simp only [dealtPort, port, sumsRates, Rates.at, Price.at, sz]; omega)
  | load i y k =>
    exact within (Ex.pick (k := 3) (m := 3) (by rfl) (by rfl) (((boxLoad_made x).spec E δ θ φ a j (i, y, k) s t hc ht).after (k := 5) (by rfl)))
      (by simp only [dealtPort, port, sumsRates, Rates.at, Price.at, s3]; omega)
  | name g vs =>
    have e : Share.host (W := x.W) x.U (.name g vs) s = pure ((), named s g vs) := by dsimp only [Share.host, named]; cases s.img <;> rfl
    rw [e]
    exact within (Ex.pick (k := 4) (m := 3) (by rfl) (by rfl) ((ret ((name_made x).spec E a j (g, vs) s t ht)).after (k := 5) (by rfl)))
      (by simp only [dealtPort, port, sumsRates, Rates.at, Price.at, s3]; omega)
  | request i l free y =>
    rw [host_request]
    have low : 212000000 ≤ (reqPrice x.ρ).at φ := by simp only [reqPrice, Price.at]; omega
    exact within (Ex.pick (k := 5) (m := 3) (by rfl) (by rfl) (((requested_made x).spec E φ δ θ a j (i, l, free, y) s t ht
      (le_pair hc.2).2).after (k := 5) (by rfl))) (by simp only [dealtPort, port, sumsRates, Rates.at, s3]; omega)
theorem above_since (a : Val) : (fun (j _ : ℕ) (s : Above x.ρ x.W) t => above (num 0) j s t ∧ Library.Tables.Since 400 a t.fst.snd) = fun j _ => above a j := by
  funext j _ s t
  exact propext ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.1, h.1.1.2.1.2.2.2⟩, h.2⟩, h.1.2.2⟩⟩
theorem begun_made (x : Caps) : Made 600 fun c => ∀ E φ [Lends E x φ] δ (θ : Ghost x) i,
    Cost.Ex E δ (beneath θ φ) (code i) ((Share.toSums (W := x.W) x.U).first i) (both (dealtIn x) (above (num 0) 0)) c 8000 := by
  apply Exists.intro; refine ⟨fun E φ L δ θ i => ?_, ?_⟩
  · have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩; have : Fact (0 < 2 ^ 290) := ⟨by positivity⟩
    have := (bytes_fixed 32).spec E δ _ _ (beneath θ φ)
    dsimp only [Share.toSums]
    apply within
    · apply next inferInstance; intro k
      exact ret (c := .comp (.pair .id (.pair (.num 0) (.pair .fst (.pair .snd (.num 0))))) .fst) (m := 11) ⟨_, _, rfl, ⟨rfl, front_zero,
        ⟨rfl, Small.out i.1⟩, rfl, rfl, fun _ => get_zero _, rfl, fun _ => (get_zero _).symm ▸ ⟨rfl, rfl⟩, Blank.out (r := tallyAt 0) (x := []),
        fun _ => get_zero _, Blank.out (x := [])⟩, le_rfl⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem sumsCert (x : Caps) : SumsCert x 106000 (sumsRates x.ρ) { a := 8000, β := 13 } := by
  refine ⟨⟨(begun_made x).code, ansCode x, (hosted_made x).code, .comp (.pair (.comp format_made.code (.pair .fst (.comp .fst .snd)))
    (.comp .fst (.comp .snd .snd))) .fst⟩, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans
      (by decide +kernel), fun E φ L δ g N u hN => ⟨fun j _ => above (num 0) j, ?_⟩⟩
  have := g rfl; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
  intro C
  suffices H : ∀ θ a, C θ (fun j _ => above a j) never never by
    refine ⟨fun θ => ⟨fun i w e => ?_, (H θ _).ans, (H θ _).host, (H θ _).last⟩, fun _ _ _ _ _ h => h.1.1, fun θ a => above_since a ▸ H θ a⟩
    exact e ▸ ((begun_made x).spec E φ δ θ i).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [Price.at]; omega⟩
  refine fun θ a => ⟨fun _ _ h => h.elim, fun j hj z v s t _ hz hc hs => ?_, fun j hj z v s t _ hz hc hs => ?_, fun j hj o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, ⟨⟨rfl, -⟩, hc⟩, -⟩ := hc
    cases z with
    | s y =>
      have low : 400 ≤ oraFee θ ((sumsRates x.ρ).at φ) (.s y) := by
        simp only [oraFee, sumsRates, Rates.at, Price.at]; split_ifs <;> omega
      exact (Ex.pick (k := 2) (m := 5) (by rfl) (by rfl) ((point_made x).spec E 0 θ φ a j y s t hs hc.1 hc.2)).out.left _
        fun a b g ⟨h1, h2⟩ => ⟨h1, rfl, h2.trans (by simp only [dealtPort, port, sz]; omega)⟩
    | f y =>
      have e : (code (Ora.f (T := x.T) y)).size = (code y).size + 4 := by
        change Nat.size 3 + 1 + (code y).size + 1 = _; rw [show Nat.size 3 = 2 by decide]; omega
      have l : (code y).size + 4 ≤ φ.β + 2 ^ 23 := e ▸ hc
      refine (Ex.pick (k := 3) (m := 5) (by rfl) (by rfl) (fips_ex (θ := θ) (y := y) (c := spotted) (m := 5) (b := (code y).size)
        ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (by omega))).out.left _ fun a b g ⟨h1, h2⟩ => ⟨h1, rfl, h2.trans ?_⟩
      simp only [dealtPort, port, oraFee, back, Heavy, Bool.false_eq_true, if_false, e, sumsRates, Rates.at, Price.at, show Nat.size 3 = 2 by decide]; ring_nf; omega
    | _ => cases hz
  · have : Fact (j < 2 ^ 290) := ⟨hj.trans hN⟩
    exact ((hosted_made x).spec E φ δ θ a j z s v t hz hc hs).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by omega⟩
  · obtain ⟨⟨rfl, -⟩, l⟩ := ha
    simp only [Signing.size_two] at l
    have w : wd φ.β ≤ 258 := wd_eq _ ▸ Nat.succ_le_succ (Nat.size_le.2 L.long.2)
    have h1 := (ev_fst (E := E) (v := code o) (r := exact) (x := o.1) rfl).via (⟨_, 3, rfl, rfl, le_rfl⟩ : Ev E (code o) o.2.1 exact (.comp .fst .snd) 3)
      fun p q e e' => format_made.spec E φ.β o.1 o.2.1 p q e e' (by omega)
    have h2 := codePair (h := h1) (h' := (⟨_, 5, rfl, ⟨rfl, show (code o.2.2.1).size ≤ φ.β by omega⟩, le_rfl⟩ :
      Ev E (code o) o.2.2.1 (sized φ.β) (.comp .fst (.comp .snd .snd)) 5))
    have h3 := h2.as (r' := claimed φ) fun _ p => ⟨sized_le (by omega) p, h1.bound.trans (by omega)⟩
    exact (ret (δ := δ) (J := beneath θ φ) (h3.inRound (s := t))).out.mono fun y z g ⟨h, l⟩ => ⟨h, by simp only [Price.at]; omega⟩
end Rime.Counted.Sums
