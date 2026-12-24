import Quantum.Proof.BaseFormTop
import Rime.Counted.Proof.Claims.Lend
import Rime.Counted.Proof.Laws.On
import Rime.Counted.Proof.Library.LimitCore
import Rime.Counted.Proof.Library.SoundTermGame
open Common Cost Rime.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif sample)
open Rime.Shake (Hash Signs)
open Cost.Data (code)
open Rime.Counted.Library.Programs.Part (close_draw odds_near)
open scoped ENNReal
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} [∀ z, _root_.Cost.Data (R z)] [∀ z, _root_.Cost.Data (R' z)] {ρ ρ' : ℕ} {ε : ℝ≥0∞} {e : ℝ}

theorem close_via {p p' : Prog Q R α} (h : Close ρ ε p p') (small : ∀ z (r : R z), (code r).size ≤ ρ) (f : (z : Q) → Prog Q' R' (R z)) :
    Close ρ' ε (p.via f) (p'.via f) := fun σ g s _ φ hφ => by
  rw [lawWith_via, lawWith_via]; exact h σ _ s (fun z _ r _ => small z r.1) φ hφ
theorem lazy_near {p p' : Prog Q R Bool} (h : Close ρ ε p p') (small : ∀ z (r : R z), (code r).size ≤ ρ) (ν : (z : Q) → PMF (R z))
    (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) : (lazy ν p (fun _ => none) true).toReal ≤ (lazy ν p' (fun _ => none) true).toReal + e := by
  refine toReal_near (PMF.coe_le_one _ _) ?_ he h0
  rw [Quantum.lazy_apply, Quantum.lazy_apply]
  exact h _ _ _ (fun z _ r _ => small z r.1) _ fun r => by split_ifs <;> simp
theorem cca_close {K : Kem} {A A' : K.EK × K.CT × Key → Prog K.CT (fun _ => Option Key) Bool} (h : ∀ i, Close ρ ε (A i) (A' i))
    (r : ∀ o : Option Key, (code o).size ≤ ρ) (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) : cca K A ≤ cca K A' + 2 * e := by
  have one (real : Bool) := close_draw (ρ := 0) (Q := Empty) (R := Nothing) (unif Dig) fun d => close_draw (unif Key) fun m =>
    close_draw (unif Key) fun u => close_via (h ((K.gen d).1, (K.enc (K.gen d).1 m).1, if real then (K.enc (K.gen d).1 m).2 else u))
      (fun _ => r) fun y => pure (if y = (K.enc (K.gen d).1 m).1 then none else some (K.dec (K.gen d).2 y))
  unfold cca
  exact abs_near (odds_near (one true) he h0) (odds_near (one true).symm he h0) (odds_near (one false) he h0) (odds_near (one false).symm he h0)
variable {x : Caps} {D : Val → PMF ℤ} (H : Hyps x D) (he : ε ≤ .ofReal e) (h0 : 0 ≤ e)
include H
theorem plain_near {A A' : B 2592 → Prog _ (Signs x.L Bytes) (Option (Signed × Bytes))}
    (h : ∀ i, (code i).size ≤ 2 ^ 18 → Close (2 ^ 23) 0 (A i) (A' i)) :
    (Shake.Plain.plain x.S).chance A ≤ (Shake.Plain.plain x.S).chance A' := by
  obtain ⟨⟨i, -⟩, hash, sign, -⟩ := fits x D H.met
  refine (chance_near (ρ := 2 ^ 23) (ε := 0) (e := 0) (Shake.law x.L) _ _ _ (fun _ => True) (fun _ => True) (fun y _ => h y (i y))
    (fun _ _ => ⟨trivial, trivial⟩) ?_ zero_le le_rfl).trans_eq (add_zero _)
  rintro (z | ⟨y, rnd⟩) s T - r hr
  · exact ⟨trivial, hash z _⟩
  · refine ⟨trivial, ?_⟩
    obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((lazyT_map ..).subst (motive := fun p : PMF _ => r ∈ p.support) hr)
    exact leaves_of_path (sign _ _ _ _) k hk
include he h0
theorem cca_near {A A' : B 1568 × B 1568 × Key → Prog _ Decaps Bool} (h : ∀ i, (code i).size ≤ 2 ^ 18 → Close (2 ^ 23) ε (A i) (A' i)) :
    cca x.k.kem A ≤ cca x.k.kem A' + 2 * e :=
  let ⟨⟨_, i, _⟩, _, _, r, _⟩ := fits x D H.met; cca_close (K := x.k.kem) (fun z => h z (i z)) r he h0
theorem prf_near {A A' : Prog Use Use.Ans Bool} (h : Close (2 ^ 23) ε A A') : prf x.W₀.prf A ≤ prf x.W₀.prf A' + 2 * e := by
  obtain ⟨-, -, -, -, r, -⟩ := fits x D H.met
  have one := close_draw (ρ := 0) (Q := Empty) (R := Nothing) (unif Key) fun K => close_via h r fun u => pure (x.W₀.prf.use K u)
  exact abs_near (odds_near one he h0) (odds_near one.symm he h0) (lazy_near h r _ he h0) (lazy_near h.symm r _ he h0)
theorem four_near {A A' : Prog Use Use.Ans Bool} (h : Close (2 ^ 23) ε A A') :
    prf x.W₀.prf (fourBytes A) ≤ prf x.W₀.prf (fourBytes A') + 2 * e :=
  prf_near H he h0 (close_via h (fits x D H.met).2.2.2.2.1 _)
theorem held_near {A A' : Prog Use Use.Ans Bool} (w : Laws.Within Counters A) (h : Close (2 ^ 23) ε A A') :
    prf x.W₀.prf A ≤ prf x.W₀.prf (fourBytes A') + 2 * e := by
  have a := Laws.Within.alike (g := call) (g' := fun u => if Counters u then call u else pure (Prf.use (fun _ _ _ _ => 0) 0 u))
    (fun _ c => (if_pos c).symm) w
  have v (p : Prog Use Use.Ans Bool) : p.via call = p := by
    induction p with
    | ret => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  rw [v] at a
  exact prf_near H he h0 (Close.left a (close_via h (fits x D H.met).2.2.2.2.1 _))
omit H
theorem mlwe_near {A A' : Mat × Vec 6 Fq → Prog Empty Nothing Bool} (h : ∀ i, (code i).size ≤ 2 ^ 18 → Close ρ ε (A i) (A' i))
    (χ : PMF Pair) : mlweAt χ A ≤ mlweAt χ A' + 2 * e := by
  have all (i : Mat × Vec 6 Fq) := h i (size_matVec i)
  have one (l : PMF Pair) := close_draw (unif Mat) fun M => close_draw l fun s => all (M, Common.image M s)
  have two := close_draw (unif (Mat × Vec 6 Fq)) all
  exact abs_near (odds_near (one _) he h0) (odds_near (one _).symm he h0) (odds_near two he h0) (odds_near two.symm he h0)
theorem target_near {A A' : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) Solution}
    (h : ∀ i, (code i).size ≤ 2 ^ 18 → Close (2 ^ 23) ε (A i) (A' i)) : selfTarget A ≤ selfTarget A' + e :=
  Close.Pr (ρ := 2 ^ 23) (close_draw _ fun i => (h i (size_matVec i)).bind _) (by norm_num) he h0
end Rime.Counted
