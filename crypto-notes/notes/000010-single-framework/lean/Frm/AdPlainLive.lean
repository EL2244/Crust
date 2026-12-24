import Frm.StdCost
import Frm.AdPlain
import Frm.RunMore
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb In Sl X O HX HY H B A C α : Type} {fit : List Pt → Prop}

/-- R answers every call in every state, except a corruption that fit does not allow. cor is the corrupt set of a state. -/
structure RunsBy (fit : List Pt → Prop) (R : Res (H ⊕ Pt) (B ⊕ Unit) A C) (cor : R.σ → List Pt) : Prop where
  init : R.init.mass = 1 ∧ ∀ s, R.init.Supp s → cor s = []
  hon : ∀ s q, (R.hon s (.inl q)).mass = 1 ∧ ∀ r, (R.hon s (.inl q)).Supp r → cor r.2 = cor s ∧ ∃ b, r.1 = .inl b
  fall : ∀ s i, fit (i :: cor s) → (R.hon s (.inr i)).mass = 1 ∧ ∀ r, (R.hon s (.inr i)).Supp r → cor r.2 = i :: cor s
  adv : ∀ s q, (R.adv s q).mass = 1 ∧ ∀ r, (R.adv s q).Supp r → cor r.2 = cor s
def Runs (fit : List Pt → Prop) (R : Res (H ⊕ Pt) (B ⊕ Unit) A C) : Prop := ∃ cor, RunsBy fit R cor

abbrev okU {Q : Type} : (Q ⊕ Pt) ⊕ HX → Prop := fun q => ∀ i, q ≠ .inl (.inr i)
abbrev shU {Q D : Type} : (Q ⊕ Pt) ⊕ HX → (D ⊕ Unit) ⊕ HY → Prop := sides (fun _ a => ∃ b, a = .inl b) anyA
theorem tot_up {Q D : Type} {p : Prog (Q ⊕ HX) (D ⊕ HY) α} (h : Tot (Sum.elim any any) (sides anyA anyA) p fun _ => True) :
    Tot okU shU (up (Pt := Pt) p) fun _ => True := by
  induction p with
  | ret x => trivial
  | coin d k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
  | ask q k ih =>
    cases q with
    | inl q =>
      simp only [up]
      refine ⟨fun _ e => (nomatch e), fun a ha => ?_⟩
      rcases a with (b | _) | _
      · exact ih _ (h.2 (.inl b) trivial)
      · obtain ⟨_, e⟩ := ha; cases e
      · exact ha.elim
    | inr x =>
      simp only [up]
      refine ⟨fun _ e => (nomatch e), fun a ha => ?_⟩
      rcases a with _ | y
      · exact ha.elim
      · exact ih _ (h.2 (.inr y) trivial)
/-- Code of the parties that passes each corruption on to the layer below and otherwise makes calls that are answered. -/
theorem Runs.on {uY : List HY} (hY : uY ≠ []) {R : Res (H ⊕ Pt) (B ⊕ Unit) A C} (h : Runs fit R) {H' B' N D : Type}
    (π : Proto (H' ⊕ Pt) (B' ⊕ Unit) N D ((H ⊕ Pt) ⊕ HX) ((B ⊕ Unit) ⊕ HY))
    (hh : ∀ t q, Tot okU shU (π.hon t (.inl q)) fun r => ∃ b, r.1 = .inl b)
    (hf : ∀ t i, ∃ r, π.hon t (.inr i) = .ask (.inl (.inr i)) fun _ => .ret r)
    (hn : ∀ t q, Tot okU shU (π.net t q) fun _ => True) : Runs fit (π.on (R.par (oracle uY))) := by
  obtain ⟨cor, h⟩ := h
  have low : ∀ c (s : (R.par (oracle (HX := HX) uY)).σ) q, cor s.1 = c → okU q → ((R.par (oracle uY)).hon s q).mass = 1 ∧
      ∀ r, ((R.par (oracle uY)).hon s q).Supp r → cor r.2.1 = c ∧ shU q r.1 := fun c s q e o => by
    rcases q with (q | i) | x
    · exact ⟨(Unif.map_mass _ _).trans (h.hon _ q).1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨((h.hon _ q).2 y hy).1.trans e, ((h.hon _ q).2 y hy).2⟩⟩
    · exact absurd rfl (o i)
    · exact ⟨(Unif.map_mass _ _).trans (Std.lazy_mass hY _ x), fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨e, trivial⟩⟩
  refine ⟨fun s => cor s.2.1, ⟨(Unif.map_mass _ _).trans (mass_bind_supp h.init.1 fun _ _ => (Unif.map_mass _ _).trans (mass_pure _)),
    fun s hs => ?_⟩, fun s q => ?_, fun s i f => ?_, fun s q => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map hs; obtain ⟨z, hz, hy⟩ := supp_bind hy; obtain ⟨_, _, rfl⟩ := supp_map hy; exact h.init.2 z hz
  · have := (hh s.1 q).run (I := fun t : R.σ × Table HX HY => cor t.1 = cor s.2.1) (low _) rfl
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact (this.2 y hy).symm⟩
  · obtain ⟨r0, e⟩ := hf s.1 i
    have k := h.fall s.2.1 i f
    show (((π.hon s.1 (.inr i)).run (R.par (oracle uY)).hon s.2).map fun r => (r.1.1, (r.1.2, r.2))).mass = 1 ∧
      ∀ r, (((π.hon s.1 (.inr i)).run (R.par (oracle uY)).hon s.2).map fun r => (r.1.1, (r.1.2, r.2))).Supp r → _
    rw [e]
    refine ⟨(Unif.map_mass _ _).trans (mass_bind_supp ((Unif.map_mass _ _).trans k.1) fun _ _ => mass_pure _), fun r hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, hy⟩ := supp_bind hy; obtain ⟨w, hw, rfl⟩ := supp_map hz
    cases supp_pure hy; exact k.2 w hw
  · rcases q with n | a | x
    · have := (hn s.1 n).run (I := fun t : R.σ × Table HX HY => cor t.1 = cor s.2.1) (low _) rfl
      exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans this.1), fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy; exact (this.2 z hz).2⟩
    · exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (h.adv _ a).1), fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy; exact (h.adv _ a).2 z hz⟩
    · exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (Std.lazy_mass hY _ x)), fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy; rfl⟩
theorem tot_hon (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (t q) : TotP ((run Γ P).hon t q) := by
  cases q with
  | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun _ _ => trivial
  | approve a => trivial
  | key i => exact ⟨trivial, fun _ _ => trivial⟩
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
  {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A C}
include hY
/-- **Under adaptive corruptions the scheme stops only where its MPC layer stops.** -/
theorem schemeA_runs (h : Runs fit R) : Runs fit (schemeA Γ ok uY R) :=
  h.on hY (runA Γ ok) (fun t q => (tot_up (tot_hon Γ (pol ok t.2) t.1 q)).map fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun t q => by
    cases q with
    | inl x =>
      refine (tot_up ?_).map fun _ _ => trivial
      simp only [run]; split
      · trivial
      · exact (tot_party ..).map fun _ _ => trivial
    | inr i => trivial

end Frm.Ad

namespace Frm.Ad
open Comp
/-- R starts and answers every call, in every state, with probability 1. -/
structure Whole {H B A C : Type} (R : Res H B A C) : Prop where
  init : R.init.mass = 1
  hon : ∀ s q, (R.hon s q).mass = 1
  adv : ∀ s q, (R.adv s q).mass = 1
end Frm.Ad
