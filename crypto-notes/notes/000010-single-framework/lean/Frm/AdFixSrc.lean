import Frm.AdDef
import Frm.KeyEager
import Frm.PreDef
import Frm.SigDef
namespace Frm.Ad
open Skel Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In Sl X O Out HX HY A C : Type}

/-- The key, all presignatures, and who has been given what. -/
structure Early (Pt X V : Type) where
  k : X
  tbl : Nat → V
  given : List Pt := []
  ws : Nat → Option (List Pt) := fun _ => none
  handed : List (Nat × Pt) := []

/-- **The standard source with all n presignatures drawn at the start.** The call new only names the set. -/
noncomputable def stdEarly (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Src Pt Pb X (SA Pt) (Pb ⊕ Bool) where
  σ := Early Pt X X
  init := gen.bind fun k => (prodF (fun _ => D k) (fun _ => k) (List.range n)).map fun t => { k := k, tbl := t }
  hon s q := .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (pub s.k, s.k) else none
    | g + 1 => if (g, q.1) ∈ s.handed then (s.ws g).map fun W => (mk W, s.tbl g) else none, s)
  adv s q := .pure <| match q with
    | .pub => (.inl (pub s.k), s)
    | .give i => (.inr true, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.ws g = none then (.inr true, { s with ws := put s.ws g (some W) }) else (.inr false, s)
    | .hand g i => if ∃ W, s.ws g = some W ∧ i ∈ W then (.inr true, { s with handed := (g, i) :: s.handed }) else (.inr false, s)
def stdVal (s : Early Pt X X) : Nat → X | 0 => s.k | g + 1 => s.tbl g

/-- **The source with public presignatures, all drawn at the start.** The call new names the set and shows the public part. -/
noncomputable def preEarly (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) : Src Pt Pb X (SA Pt) (Pre.SC Pb Pp) where
  σ := Early Pt X (Option (Pp × X))
  init := F.gen.bind fun k => (prodF (fun g => (F.pre (F.leaf g k)).map some) (fun _ => none) (List.range n)).map fun t => { k := k, tbl := t }
  hon s q := .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (F.pub s.k, s.k) else none
    | g + 1 => if (g, q.1) ∈ s.handed then (s.ws g).bind fun W => (s.tbl g).map fun z => (mk W z.1, z.2) else none, s)
  adv s q := .pure <| match q with
    | .pub => (.pub (F.pub s.k), s)
    | .give i => (.bit true, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.ws g = none then (.part ((s.tbl g).map (·.1)), { s with ws := put s.ws g (some W) }) else (.part none, s)
    | .hand g i => if ∃ W, s.ws g = some W ∧ i ∈ W then (.bit true, { s with handed := (g, i) :: s.handed }) else (.bit false, s)
def preVal (s : Early Pt X (Option (Pp × X))) : Nat → X | 0 => s.k | g + 1 => ((s.tbl g).map (·.2)).getD s.k

def sigVal {K : Type} [Lean.Grind.CommRing K] [Mod K X] (s : Sig.SSt Pt X) : Nat → X | 0 => s.x | g + 1 => s.ks.getD g 0

theorem stdEarly_fixed (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Fixed (stdEarly gen pub D mk n) stdVal := by
  refine ⟨fun s ⟨i, g⟩ r h => ?_, fun s a r h => ?_⟩
  · cases supp_pure h
    refine ⟨rfl, fun z e => ?_⟩
    cases g <;> simp only at e <;> split at e
    · cases e; rfl
    · cases e
    · obtain ⟨W, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    · cases e
  · cases supp_pure h
    cases a <;> simp only <;> (try split) <;> funext g <;> cases g <;> rfl
theorem preEarly_fixed (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) : Fixed (preEarly F mk n) preVal := by
  refine ⟨fun s ⟨i, g⟩ r h => ?_, fun s a r h => ?_⟩
  · cases supp_pure h
    refine ⟨rfl, fun z e => ?_⟩
    cases g <;> simp only at e <;> split at e
    · cases e; rfl
    · cases e
    · obtain ⟨W, _, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
      simp only [preVal, hy]; rfl
    · cases e
  · cases supp_pure h
    cases a <;> simp only <;> (try split) <;> funext g <;> cases g <;> rfl

theorem le_of_fill {σ σ' τ H B : Type} {i : Dist σ} {i' : Dist σ'} {h : Step σ H B} {h' : Step σ' H B} {a : Step σ A C} {a' : Step σ' A C}
    (κ : σ' → Dist τ) (fill : σ' → τ → σ) (init : ∀ G, i.E G = i'.E fun s => (κ s).E fun t => G (fill s t))
    (hon : ∀ s q (G : B × σ → Rat) (F : B × σ' → Rat), (∀ b s, (κ s).E (fun t => G (b, fill s t)) ≤ F (b, s)) →
      (κ s).E (fun t => (h (fill s t) q).E G) ≤ (h' s q).E F)
    (adv : ∀ s q (G : C × σ → Rat) (F : C × σ' → Rat), (∀ b s, (κ s).E (fun t => G (b, fill s t)) ≤ F (b, s)) →
      (κ s).E (fun t => (a (fill s t) q).E G) ≤ (a' s q).E F) : Le 0 ⟨σ, i, h, a⟩ ⟨σ', i', h', a'⟩ := by
  refine Key.of_kernel (R := ⟨σ, i, h, a⟩) (R' := ⟨σ', i', h', a'⟩) (fun s => (κ s).map (fill s)) (fun G => ?_) fun s q G F hf => ?_
  · simp only [E_map]; exact init G
  · simp only [E_map] at hf ⊢
    cases q with
    | inl q => simp only [E_map]; exact hon s q _ _ fun b s => hf _ s
    | inr q => simp only [E_map]; exact adv s q _ _ fun b s => hf _ s

section
variable (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat)
noncomputable def stdFill (s : SSt Pt X) (t : Nat → X) : Early Pt X X :=
  ⟨s.k, fun g => ((s.slot g).map (·.2)).getD (t g), s.given, fun g => (s.slot g).map (·.1), s.handed⟩
noncomputable def stdKer (s : SSt Pt X) : Dist (Nat → X) :=
  prodF (fun g => if s.slot g = none then D s.k else .pure s.k) (fun _ => s.k) (List.range n)
/-- Drawing the presignatures at the start shows no more than drawing each when it is called for. -/
theorem stdEarly_le : Le 0 (stdEarly gen pub D mk n) (stdSrc gen pub D mk n) := by
  refine le_of_fill (σ := Early Pt X X) (σ' := SSt Pt X) (stdKer D n) stdFill (fun G => ?_) (fun s q G F hf => ?_) fun s q G F hf => ?_
  · simp only [stdEarly, stdSrc, E_bind, E_map, stdKer, if_true]; rfl
  · rcases q with ⟨i, _ | g⟩
    · simp only [stdEarly, stdSrc, E_map, E_pure]; exact hf _ s
    · simp only [stdEarly, stdSrc, E_map, E_pure]
      refine Rat.le_trans (le_of_eq' (E_congr _ fun t => ?_)) (hf _ s)
      simp only [stdFill]; cases s.slot g <;> rfl
  · rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · simp only [stdEarly, stdSrc, E_map, E_pure]; exact hf _ s
    · simp only [stdEarly, stdSrc, E_map, E_pure]; exact hf _ { s with given := i :: s.given }
    · simp only [stdEarly, stdSrc, E_map, E_pure, stdFill, Option.map_eq_none_iff]
      by_cases c : g < n ∧ s.slot g = none
      · simp only [c, and_self, if_true, E_map]
        rw [stdKer, prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) s.k, if_pos c.2]
        refine E_mono _ fun x => Rat.le_trans (le_of_eq' ?_) (hf _ { s with slot := put s.slot g (some (W, x)) })
        have e : (fun j => if put s.slot g (some (W, x)) j = none then D s.k else Dist.pure s.k) =
            setAt (fun j => if s.slot j = none then D s.k else Dist.pure s.k) g (.pure s.k) := by
          funext j; unfold put setAt; split <;> simp
        simp only [stdKer, e]
        refine E_congr _ fun t => ?_
        simp only [stdFill, put_map (Option.map (·.1)) s.slot]
        congr 3; funext j; unfold put setAt
        split
        · next h => rw [h, c.2]; rfl
        · rfl
      · simp only [c, if_false, E_pure]; exact hf _ s
    · have e : (∃ W, (s.slot g).map (·.1) = some W ∧ i ∈ W) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by cases s.slot g <;> simp
      simp only [stdEarly, stdSrc, E_map, E_pure, stdFill, e]
      split
      · rw [E_pure]; exact hf _ { s with handed := (g, i) :: s.handed }
      · rw [E_pure]; exact hf _ s
end

section
variable (F : Pre.Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat)
noncomputable def preFill (s : Pre.PSt Pt Pp X) (t : Nat → Option (Pp × X)) : Early Pt X (Option (Pp × X)) :=
  ⟨s.k, fun g => ((s.slot g).map fun z => some z.2).getD (t g), s.given, fun g => (s.slot g).map (·.1), s.handed⟩
noncomputable def preKer (s : Pre.PSt Pt Pp X) : Dist (Nat → Option (Pp × X)) :=
  prodF (fun g => if s.slot g = none then (F.pre (F.leaf g s.k)).map some else .pure none) (fun _ => none) (List.range n)
theorem preEarly_le : Le 0 (preEarly F mk n) (Pre.preSrc F mk n) := by
  refine le_of_fill (σ := Early Pt X (Option (Pp × X))) (σ' := Pre.PSt Pt Pp X) (preKer F n) preFill (fun G => ?_) (fun s q G Φ hf => ?_) fun s q G Φ hf => ?_
  · simp only [preEarly, Pre.preSrc, E_bind, E_map, preKer, if_true]; rfl
  · rcases q with ⟨i, _ | g⟩
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; exact hf _ s
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]
      refine Rat.le_trans (le_of_eq' (E_congr _ fun t => ?_)) (hf _ s)
      simp only [preFill]; cases s.slot g <;> rfl
  · rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; exact hf _ s
    · simp only [preEarly, Pre.preSrc, E_map, E_pure]; exact hf _ { s with given := i :: s.given }
    · simp only [preEarly, Pre.preSrc, E_map, E_pure, preFill, Option.map_eq_none_iff]
      by_cases c : g < n ∧ s.slot g = none
      · simp only [c, and_self, if_true, E_map]
        rw [preKer, prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) none, if_pos c.2, E_map]
        refine E_mono _ fun x => Rat.le_trans (le_of_eq' ?_) (hf _ { s with slot := put s.slot g (some (W, x)) })
        have e : (fun j => if put s.slot g (some (W, x)) j = none then (F.pre (F.leaf j s.k)).map some else Dist.pure none) =
            setAt (fun j => if s.slot j = none then (F.pre (F.leaf j s.k)).map some else Dist.pure none) g (.pure none) := by
          funext j; unfold put setAt; split <;> simp
        simp only [preKer, e]
        refine E_congr _ fun t => ?_
        simp only [preFill, put_map (Option.map (·.1)) s.slot, setAt_self]
        congr 3; funext j; unfold put setAt
        split
        · next h => rw [h, c.2]; rfl
        · rfl
      · simp only [c, if_false, E_pure]; exact hf _ s
    · have e : (∃ W, (s.slot g).map (·.1) = some W ∧ i ∈ W) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by cases s.slot g <;> simp
      simp only [preEarly, Pre.preSrc, E_map, E_pure, preFill, e]
      split
      · rw [E_pure]; exact hf _ { s with handed := (g, i) :: s.handed }
      · rw [E_pure]; exact hf _ s
end

theorem sigSrc_fixed {K Y : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (sh : Nat → Bool) (n : Nat) :
    Fixed (Sig.src (Pt := Pt) S sh n) (sigVal (K := K)) := by
  refine ⟨fun s ⟨i, g⟩ r h => ?_, fun s a r h => ?_⟩
  · cases supp_pure h
    refine ⟨rfl, fun z e => ?_⟩
    cases g <;> simp only at e <;> split at e <;> cases e <;> rfl
  · cases supp_pure h
    cases a <;> simp only <;> (try split) <;> funext g <;> cases g <;> rfl

/-- A scheme reduction on a source holds on every source below it. -/
theorem ideal_of_le {A₂ C₂ : Type} {ε : Rat} {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {x0 : X} {uY : List HY} {S S' : Src Pt Pb X A C}
    (h : Le 0 S' S) {I : Res (SH Pt In HX) (SB Pb HY) A₂ C₂} {τ} (h' : Realizes ε (ideal Γ P x0 uY S) τ I) :
    Realizes ε (ideal Γ P x0 uY S') τ I := Le.zero_trans ((h.parL (oracle uY)).proto _) h'

end Frm.Ad
