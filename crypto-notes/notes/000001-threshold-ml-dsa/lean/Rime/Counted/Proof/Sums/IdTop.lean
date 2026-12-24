import Cost.Proof.StepPick
import Rime.Counted.Proof.Plan
import Rime.Counted.Proof.Sums.IdSign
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
open Rime.Core Rime.Core.Many
open Rime.Counted.Library.Programs (atop)
variable {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

theorem cnt_of (h : m < 2 ^ 300) : cnt m (num m) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 h)⟩
theorem party_of [Fact (n ≤ 5)] (i : Fin n) : sized 4 i (code i) := ⟨rfl, party_size i⟩
theorem bind_made (x : Caps) : Made 21000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] φ δ j [Fact (j < 2 ^ 290)]
    (y : ℕ × Fin x.ρ.n × Masked.Wraps x.ρ) s p t, both cnt (both (sized 4) exact) y p → relay j s t →
    Cost.Ex E δ (atop E (corePort x φ)) (pair p t) (s.contents[y.1]?.elim (pure (none, s)) fun z => bindOn (s, y.1, y.2.1, z.1) y.2.2) (after j) c
           (178001000 + x.ρ.K * (φ.op + 3512800)) := by
  apply Exists.intro; refine ⟨fun E _ φ δ j _ y s p t g h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ p := ⟨g⟩
    refine (Ex.caseOption (fun o : Option (Content x.ρ x.W × ℕ) => o.elim (pure (none, s)) fun z => bindOn (s, y.1, y.2.1, z.1) y.2.2)
      inferInstance (Ex.pure (h := Ev.into inferInstance)) fun z => Ex.from (((inferInstance : Ev E _ (s, y.1, y.2.1, z.a.1) _ _ _)).two
        (inferInstance : Ev E _ y.2.2 _ _ _)) fun _ ⟨t', u, e, q, q'⟩ => e ▸ (bindOn_made x).spec E φ δ j _ _ t' u q q').mono (fun _ _ => id) ?_
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem sign_made (x : Caps) : Made 26000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] φ δ [Gauss E x δ φ] j [Fact (j < 2 ^ 290)]
    (y : ℕ × Fin x.ρ.n × (Fin x.ρ.K → Option Out)) s p t, both cnt (both (sized 4) exact) y p → relay j s t →
    Cost.Ex E δ (atop E (corePort x φ)) (pair p t) (s.contents[y.1]?.elim (pure (none, s)) fun z => signOn (s, y.1, y.2.1, z.1) z.2 y.2.2)
           (both signed (relay (j + 1))) c (180930000 + x.ρ.K * (φ.op + 10641300)) := by
  apply Exists.intro; refine ⟨fun E _ φ δ _ j _ y s p t g h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ p := ⟨g⟩
    have h1 : Ev E (pair p t) y.2.2 (table (maybe (sized 2050))) _ _ :=
      ((inferInstance : Ev E _ y.2.2 exact _ _).as fun _ e => ⟨_, e.trans (code_listed _), fun i => code_maybe fun o _ => ⟨rfl, Small.out o⟩⟩).load
        fun z => ev_id z.ok
    refine (Ex.caseOption (fun o : Option (Content x.ρ x.W × ℕ) => o.elim (pure (none, s)) fun z => signOn (s, y.1, y.2.1, z.1) z.2 y.2.2)
      inferInstance (Ex.pure (h := bothOf (c := .num 0) ⟨_, 1, rfl, ⟨rfl, fun _ e => by cases e⟩, le_rfl⟩ (Ev.into inferInstance)))
      fun z => Ex.from (((inferInstance : Ev E _ (s, y.1, y.2.1, z.a.1) _ _ _)).two (bothOf (inferInstance : Ev E _ z.a.2 _ _ _) h1.inRound))
        fun _ ⟨t', u, e, q, q'⟩ => e ▸ (signOn_made x).spec E φ δ j _ (z.a.2, y.2.2) t' u q q').mono (fun _ _ => id) ?_
    norm_num [show Nat.size 244 = 8 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev bare (c : Code) : Code := .comp c (.pair (.comp .snd .fst) .snd)
def idealRates (ρ : Row) : Rates :=
  { op := { a := 5491000, op := 1 }, req := { a := 180931000 + 10641300 * ρ.K, op := ρ.K }, call := { a := 80, call := 1 }
    big := { big := 1 }, bit₀ := 1, bit₁ := 1 }
theorem relayed_made (x : Caps) : Made 52000 fun c => ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] j [Fact (j < 2 ^ 290)] z s p t,
    ¬ Sums.Call.isOra z → (sumsPort x ((idealRates x.ρ).at φ)).call z (.inl p) → relay j s t →
    Cost.Ex E δ (atop E (corePort x φ)) (pair p t) ((toIdeal (W := x.W) x.U).host z s)
           (both ((sumsPort x ((idealRates x.ρ).at φ)).reply z) (relay (j + 1))) c ((sumsPort x ((idealRates x.ρ).at φ)).fee z) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.id, (tries_made x).code, bare (deal_made x).code, bare (load_made x).code, bare (start_made x).code,
    bare (bind_made x).code, bare (sign_made x).code] 0, fun E φ L δ _ j _ z s p t hz hc ht => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨_, ⟨⟩, ⟨⟨rfl, -⟩, hc⟩, -⟩ := hc
  have := capped L; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
  have s3 : Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 := by decide
  cases z with
  | f y => exact absurd rfl hz
  | tries =>
    exact (Ex.pick (k := 1) (m := 3) (by rfl) (by rfl) (Ex.pure (h := (tries_made x).spec E j s _ t ht))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, sz]; omega)
  | deal y =>
    exact (Ex.pick (k := 2) (m := 3) (by rfl) (by rfl) (((deal_made x).spec E φ δ j y s t ht).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, sz]; omega)
  | load i y =>
    exact (Ex.pick (k := 3) (m := 3) (by rfl) (by rfl) ((Ex.pure (h := (load_made x).spec E j (i, y) s (code (i, y)) t
      ⟨party_of i, rfl, hc⟩ ht)).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, s3]; omega)
  | start S y =>
    exact (Ex.pick (k := 4) (m := 3) (by rfl) (by rfl) ((Ex.pure (h := (start_made x).spec E j (S, y) s (code (S, y)) t
      ⟨⟨rfl, Small.out S⟩, rfl, Small.out y⟩ ht)).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, s3]; omega)
  | bind m i y =>
    rw [host_bind]
    exact (Ex.pick (k := 5) (m := 3) (by rfl) (by rfl) (((bind_made x).spec E φ δ j (m, i, y) s (code (m, i, y)) t
      ⟨cnt_of hc, party_of i, rfl⟩ ht).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, s3, mul_add]; omega)
  | sign m i y =>
    rw [host_sign]
    exact (Ex.pick (k := 6) (m := 3) (by rfl) (by rfl) (((sign_made x).spec E φ δ j (m, i, y) s (code (m, i, y)) t
      ⟨cnt_of hc, party_of i, rfl⟩ ht).after (k := 5) (by rfl))).mono (fun _ _ => id)
      (by simp only [sumsPort, port, idealRates, Rates.at, Price.at, s3, mul_add]; omega)
theorem idealCert (x : Caps) : IdealCert x 124000 (idealRates x.ρ) { a := 450010 } := by
  refine ⟨⟨.pair .id (.pair (Fix.fin_made (n := 63) (by decide) (count x.G)).code (.num 0)), .comp .ask .fst, (relayed_made x).code, .fst⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel),
    fun E φ L δ g N u hN => ⟨fun j _ => relay j, fun i w e => ?_, fun j hj z v s t _ hz hc hs => ?_, fun j hj z v s t _ hz hc hs => ?_,
      fun j hj o w s t _ ha hs => .ret ⟨ha, by simp only; omega⟩⟩⟩
  · have := g rfl; have : Fact (0 < 2 ^ 290) := ⟨by positivity⟩
    refine (((Fix.exCount (v := w) (G := x.G)).out.maps _ _).right' _).mono ?_
    rintro _ _ k ⟨_, ⟨r, y, ⟨h1, h2⟩, rfl, rfl⟩, rfl⟩
    exact ⟨e, 0, ⟨h1, ⟨rfl, Nat.le_succ 1⟩, ⟨rfl, Nat.le_succ 1⟩, Blank.out (x := (fun _ => none, [], 0))⟩, by simp only [Price.at, Nat.size_zero]; omega⟩
  · obtain ⟨_, ⟨⟩, ⟨⟨rfl, l⟩, -⟩, o⟩ := hc
    cases z with
    | f y =>
      have h := ask_core (E := E) (δ := 0) (x := x) (φ := φ) (z := .f y) (ev_fst (v := pair (code (0, y)) t) ⟨rfl, le_rfl⟩) ⟨_, rfl, ⟨⟨rfl, l⟩, trivial⟩, o⟩
      refine h.out.left _ fun a b g ⟨h1, h2⟩ => ⟨h1, rfl, h2.trans ?_⟩
      change 1 + (1 + (code y).size + 1) + _ + 1 ≤ _
      simp only [sumsPort, corePort, port, idealRates, Rates.at, Price.at, add_mul, one_mul]; omega
    | _ => cases hz
  · have := g rfl; have : Fact (j < 2 ^ 290) := ⟨hj.trans hN⟩
    exact ((relayed_made x).spec E φ δ j z s v t hz hc hs).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by omega⟩
end Rime.Counted.Sums
