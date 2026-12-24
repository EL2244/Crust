import Frm.SumStd
import Frm.PreMain
import Frm.PreGameAbs
namespace Frm.Sum
open Skel Skel.Dist Comp Classical
variable {Pt Pb Pp In X M Out Out' HX HY : Type}

/-- The scheme whose key and states hold masks from μ beside their values, with the algorithm fin on these states. -/
def padTwo (F : Pre.Two X Pb Pp In Out HX HY) (μ : Dist M) (fin : X × M → Pp → X × M → In → Prog HX HY Out') :
    Pre.Two (X × M) Pb Pp In Out' HX HY where
  gen := both F.gen μ
  pub k := F.pub k.1
  pre k := (F.pre k.1).bind fun z => μ.map fun m => (z.1, z.2, m)
  fin := fin
  leaf g k := (F.leaf g k.1, k.2)

def stripP (s : Pre.PSt Pt Pp (X × M)) : Pre.PSt Pt Pp X :=
  ⟨s.k.1, s.given, fun g => (s.slot g).map fun z => (z.1, z.2.1, z.2.2.1), s.handed⟩
def overP (s : Pre.PSt Pt Pp (X × M)) (u : Nat → M) : Nat → M
  | 0 => s.k.2
  | g + 1 => match s.slot g with | some z => z.2.2.2 | none => u (g + 1)

/-- **Masks drawn at the start are masks drawn with their records**, for presignatures with a public part. -/
theorem pre_masks (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) {μ : Dist M} (hμ : μ.mass = 1) (m0 : M)
    (fin : X × M → Pp → X × M → In → Prog HX HY Out') :
    Le 0 (withMask (Pre.preSrc F mk n) (each μ m0 (n + 1)) beside) (Pre.preSrc (padTwo F μ fin) mk n) := by
  unfold Pre.preSrc
  refine mask_kernel (σ := Pre.PSt Pt Pp X) (σ' := Pre.PSt Pt Pp (X × M)) _ _ overP stripP (fun G => ?_) ?_ ?_
  · simp only [padTwo, both, E_bind, E_map]
    rw [E_comm]
    refine E_congr _ fun k => (each_resample hμ m0 (Nat.succ_pos n) _).trans (E_congr _ fun m => E_congr _ fun u => ?_)
    congr 2; funext g; cases g <;> simp [overP, setAt]
  · rintro s ⟨i, _ | g⟩ G F hf <;> simp only [E_pure] <;> refine Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) (hf _ s)
    · by_cases c : i ∈ s.given <;> simp [padTwo, stripP, c, beside, overP]
    · by_cases c : (g, i) ∈ s.handed <;> cases e : s.slot g <;> simp [stripP, c, beside, overP, e]
  · rintro s (_ | i | ⟨g, W⟩ | ⟨g, i⟩) G F hf
    · simp only [E_pure]; exact hf _ s
    · simp only [E_pure]; exact hf _ { s with given := i :: s.given }
    · by_cases c : g < n ∧ s.slot g = none
      · have c' : g < n ∧ (stripP s).slot g = none := ⟨c.1, by simp [stripP, c.2]⟩
        simp only [if_pos c, if_pos c', E_map, padTwo, E_bind]
        rw [E_comm]
        refine E_mono _ fun x => ?_
        rw [each_resample hμ m0 (Nat.succ_lt_succ c.1)]
        refine E_mono _ fun m => Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_))
          (hf _ { s with slot := put s.slot g (some (W, x.1, x.2, m)) })
        congr 3
        · funext k; cases k with
          | zero => rfl
          | succ k => by_cases e : k = g
                      · subst e; simp [overP, put, c.2]
                      · simp [overP, put, e, setAt]
        · simp only [stripP]; congr 1; funext k; by_cases e : k = g <;> simp [put, e]
      · have c' : ¬ (g < n ∧ (stripP s).slot g = none) := fun z => c ⟨z.1, by simpa [stripP] using z.2⟩
        simp only [if_neg c, if_neg c', E_pure]; exact hf _ s
    · have c' : (∃ z, (stripP s).slot g = some z ∧ i ∈ z.1) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by
        cases e : s.slot g <;> simp [stripP, e]
      simp only [c']
      split
      · simp only [E_pure]; exact hf _ { s with handed := (g, i) :: s.handed }
      · simp only [E_pure]; exact hf _ s

end Frm.Sum
