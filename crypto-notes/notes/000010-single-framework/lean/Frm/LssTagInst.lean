import Frm.LssTagFit
import Frm.DlTop
namespace Frm.Tag
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl

theorem prodF_mix {J Ev : Type} [DecidableEq J] {k : Dist Ev} (e₀ : J → Ev) (m : J → Ev → Ev → Ev) (h0 : ∀ j x, m j x x = x)
    (hk : ∀ j G, k.E G = k.E fun a => k.E fun b => G (m j a b)) (u : List J) : ∀ G, (prodF (fun _ => k) e₀ u).E G =
      (prodF (fun _ => k) e₀ u).E fun a => (prodF (fun _ => k) e₀ u).E fun b => G fun j => m j (a j) (b j) := by
  induction u with
  | nil => intro G; simp only [prodF, E_pure, h0]
  | cons j u ih =>
    intro G
    have e : ∀ (a w : J → Ev) x y, (fun i => m i (setAt a j x i) (setAt w j y i)) = setAt (fun i => m i (a i) (w i)) j (m j x y) :=
      fun a w x y => funext fun i => by
        by_cases h : i = j
        · subst h; simp only [setAt_self]
        · simp only [setAt_ne _ _ h]
    simp only [prodF, E_bind, E_map, e]
    rw [hk j]
    refine E_congr _ fun x => ?_
    rw [E_comm (prodF (fun _ => k) e₀ u)]
    exact E_congr _ fun y => ih _

variable {Pt R F Z I O : Type} [Field F] [Mod F O] {lam : Nat}
/-- The tag of a vector e is a • e, in lam coordinates. -/
def linear (F : Type) [Field F] [Mod F O] (lam : Nat) (ix : Z → I) (ms : Z → R → O) : Code Z I (R → O) (Nat → F) (Fin lam → R → O) :=
  ⟨ix, ms, fun a e t k => Mod.smul (a t) (e k)⟩
theorem keyLaw_split (cor : Pt → Bool) (all : List Pt) {uK : List F} (hK : uK ≠ []) (G) :
    (Mac.keyLaw all uK lam).E G = (Mac.keyLaw all uK lam).E fun a => (Mac.keyLaw all uK lam).E fun ω => G (mixK cor a ω) := by
  simp only [Mac.keyLaw, E_map]
  rw [prodF_mix _ (fun j a b i => if (cor j || cor i) = true then a i else b i) (fun _ _ => by simp only [ite_self])
    fun j => Mac.prodF_split (fun _ => iid_mass (mass_unif hK) lam) _ (fun i => cor j || cor i) all]
  refine E_congr _ fun a => E_congr _ fun b => congrArg G (funext fun j => funext fun i => ?_)
  simp only [mixK, Bool.or_eq_true]; split <;> rfl
theorem ring_neg (a b : F) : b + -b = 0 ∧ (a + -b = 0 → a = b) := by grind
theorem other_le {Ω : Dist (Keys Pt (Nat → F))} {ε : Rat} (hG : Mac.Guess Ω lam ε) (j k : Pt) {e e' : R → O} (y : Fin lam → R → O)
    (ne : e ≠ e') : Ω.Pr (fun ω => decide (@Add.add (Fin lam → R → O) (Mod.toAdd (K := F)) (fun (t : Fin lam) r => Mod.smul (ω j k t) (e' r))
      (neg F fun (t : Fin lam) r => Mod.smul (ω j k t) (e r)) = y)) ≤ ε := by
  obtain ⟨r, hr⟩ : ∃ r, e r ≠ e' r := Classical.byContradiction fun no =>
    ne (funext fun r => Classical.byContradiction fun z => no ⟨r, z⟩)
  have hd : e' r + neg F (e r) ≠ 0 := fun z => hr (add_cancel (K := F) (c := neg F (e r)) ((add_neg _).trans z.symm))
  let a : Nat → F := fun t => if x : ∃ s, ∃ h : t < lam, Mod.smul s (e' r + neg F (e r)) = y ⟨t, h⟩ r then choose x else 0
  refine Rat.le_trans (E_mono _ fun ω => Mac.ind_imp fun h t ht => ?_) (hG j k a)
  have h1 : Mod.smul (ω j k t) (e' r + neg F (e r)) = y ⟨t, ht⟩ r := by
    rw [← h, Mod.smul_add, neg, ← Mod.mul_smul, CommSemiring.mul_comm, Mod.mul_smul]; rfl
  have x : ∃ s, ∃ h : t < lam, Mod.smul s (e' r + neg F (e r)) = y ⟨t, h⟩ r := ⟨_, ht, h1⟩
  simp only [a, dif_pos x]
  obtain ⟨_, z⟩ := choose_spec x
  rcases Mac.free_field (ω j k t + -choose x) (e' r + neg F (e r)) (by
    rw [Mod.add_smul, h1, ← z, ← Mod.add_smul, (ring_neg 0 _).1, Mod.zero_smul]) with w | w
  · exact (ring_neg _ _).2 w
  · exact absurd w hd
/-- Lists of all parties, field elements and tags, and a nonzero vector. -/
structure Full (F : Type) [Field F] [Mod F O] (all : List Pt) (uK : List F) (w : List (Fin lam → R → O)) : Prop where
  pts : all.Nodup ∧ ∀ i, i ∈ all
  fld : uK.Nodup ∧ ∀ a, a ∈ uK
  tgs : w.Nodup ∧ ∀ y, y ∈ w
  big : ∃ e : R → O, e ≠ fun _ => 0
/-- **Uniform keys and values over a finite field are sound with |K|^(-lam)**, for vectors in a finite nonzero module. -/
theorem sound_field (cor : Pt → Bool) {all : List Pt} {uK : List F} {w : List (Fin lam → R → O)} (h : Full F all uK w) {ix : Z → I}
    {ms : Z → R → O} (inj : ∀ x y, ix x = ix y → ms x = ms y → x = y) (j₀ : Pt) :
    Sound F (linear F lam ix ms) cor (unif w) (Mac.keyLaw all uK lam) (((uK.length : Rat)⁻¹) ^ lam) := by
  have hK := List.ne_nil_of_mem (h.fld.2 0)
  have hG := Mac.guess_unif h.pts.1 h.pts.2 h.fld.1 lam
  have fl : Flat F (unif w) := flat_unif w h.tgs.1 h.tgs.2
  refine ⟨inj, keyLaw_split cor all hK, fl, fun j k e e' y ne => other_le hG j k y ne, fun y => ?_⟩
  obtain ⟨e, he⟩ := h.big
  let m := fun ω : Keys Pt (Nat → F) => @Add.add (Fin lam → R → O) (Mod.toAdd (K := F)) (fun (t : Fin lam) r => Mod.smul (ω j₀ j₀ t) (e r))
    (neg F fun (t : Fin lam) (r : R) => Mod.smul (ω j₀ j₀ t) (0 : O))
  have e1 : (unif w).Pr (fun b => decide (b = y)) =
      (Mac.keyLaw all uK lam).E fun ω => (unif w).E fun b => ind (decide (@Add.add (Fin lam → R → O) (Mod.toAdd (K := F)) (m ω) b = y)) := by
    refine Eq.trans ?_ (E_congr _ fun ω => fl.shift (m ω) fun b => ind (decide (b = y))).symm
    rw [E_const, Mac.keyLaw_mass all hK, Rat.one_mul]; rfl
  rw [e1, E_comm]
  refine E_le_const _ (Rat.pow_nonneg (natInv_nonneg _)) fun b _ => Rat.le_trans (E_mono _ fun ω => Mac.ind_imp fun z => ?_)
    (other_le hG j₀ j₀ (@Add.add (Fin lam → R → O) (Mod.toAdd (K := F)) y (neg F b)) (Ne.symm he))
  exact move_left (K := F) (z.symm.trans (Mod.add_comm (K := F) _ _))

variable {Pb L X A C : Type} [Mod F X] {all : List Pt} {uK : List F}
section layers
variable {w : List (Fin lam → R → O)} (S : Par Pt R F) (B : BoxPar Pt X O)
/-- **Openings with tags from dealt keys**, unchecked for the requests outside V, on a source of shares Y. -/
noncomputable def opens (all : List Pt) (uK : List F) (w : List (Fin lam → R → O)) (V : Req Pt L X O → Prop) (Y : Src Pt Pb (R → X) A C) :=
  (withMacs B.cor (partiesV S B V) (openShape Pt R L X O)).on
    (Y.par (macs F (linear F lam Prod.fst Prod.snd) B.cor (unif w) (Mac.keyLaw all uK lam)))
variable (h : Full F all uK w) (j₀ : Pt) (n : Nat)
include h j₀
/-- **They are within n |K|^(-lam) of the openings on ideal tags**, for n deliveries. -/
theorem opens_le (V : Req Pt L X O → Prop) (Y : Src Pt Pb (R → X) A C) :
    LeB ((openShape Pt R L X O).cost _) n (n * ((uK.length : Rat)⁻¹) ^ lam) (opens S B all uK w V Y)
      ((sim F (linear F lam Prod.fst Prod.snd) B.cor (unif w) (Mac.keyLaw all uK lam) (openShape Pt R L X O) A C).on (engineV S B V Y)) :=
  macs_le (sound_field B.cor h (fun _ _ => Prod.ext) j₀) (Rat.pow_nonneg (natInv_nonneg _)) (fits_open S B V) Y n
end layers

section dealer
variable {w : List (Fin lam → Pt → O)} {f : Nat} {pt inv : Pt → F} {bad : List Pt} (B : BoxPar Pt X O) {u : List X}
  {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (h : Full F all uK w) (j₀ : Pt) (n : Nat)
include h j₀
/-- **Shamir openings from uniform dealt values alone**: shares, keys and one-time values from a dealer that does not read the
corrupt set realize F_open with error n |K|^(-lam) for n deliveries. Lists are taken for requests in V, among 2f + 1 parties. -/
theorem opens_ordinary (hn : u.Nodup) (hm : ∀ x, x ∈ u) (V : Req Pt L X O → Prop) (few : Few f pt inv bad B.cor)
    (hQ : ∀ r, V r → Big (2 * f + 1) r.W) (hL : Linear F B) :
    LeB ((openShape Pt Pt L X O).cost _) n (n * ((uK.length : Rat)⁻¹) ^ lam + 0)
      (opens (sham f pt inv []) B all uK w V (ordinary f pt inv B.cor u Z))
      ((sim F (linear F lam Prod.fst Prod.snd) B.cor (unif w) (Mac.keyLaw all uK lam) (openShape Pt Pt L X O) _ _).on
        (((((simO F f B.cor u Z.born).left _ _).right _ _).comp (simV (sham f pt inv bad) B.cor V A C)).on ((box B).on Y))) :=
  (opens_le _ B h j₀ n V _).trans (Le.simu _ (mixed_ordinary hn hm Z B V few hQ hL))
end dealer

end Frm.Tag
