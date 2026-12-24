import Frm.GatLive
namespace Frm.Mac
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat)

/-- A delivery costs 1. -/
abbrev one {Q : Type} : Q → Nat := fun _ => 1
abbrev TotM {α : Type} (P : Prog (MH Pt R L X O) (MB Pt R K Pb X) α) (p : α → Prop) : Prop :=
  Tot (Sum.elim (Sum.elim any any) any) (sides (sides anyA anyA) anyA) P p
theorem tot_paH (s : Nat × (Pt → St Pt R Pb L X O)) (q) : TotM (paH S B s q) fun r => True ∧ s.1 ≤ r.2.1 := by
  refine Tot.map (R := fun _ => True) ?_ fun _ _ => ⟨trivial, Nat.le_refl _⟩
  cases q with
  | info i g => exact (tot_read1 _ i g).left.left.map fun _ _ => trivial
  | opn i r =>
    simp only [onCall]; split
    · refine (tot_readAll i _ _).left.left.bind fun x _ => ?_
      split
      · exact ((tot_call _).bind fun _ _ => tot_call _).inR.map fun _ _ => trivial
      · trivial
    · trivial
  | get i r => trivial
theorem tot_paN (s : Nat × (Pt → St Pt R Pb L X O)) (q) (h : 1 ≤ s.1) : TotM (paN S B lam s q) fun r => s.1 - 1 ≤ r.2.1 := by
  unfold paN
  rw [if_neg (by omega)]; split
  · exact Nat.le_refl _
  · refine Tot.map (R := fun _ => True) ?_ fun _ _ => Nat.le_refl _
    refine (tot_call _).inR.left.bind fun α _ => ?_
    split
    · exact (tot_check _ _).inR.map fun _ _ => trivial
    · trivial

section
variable {Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C} {okA : A → Prop} {c : A → Nat} {n : Nat}
  (l : Live Y (Sum.elim any any) (sides anyA anyA) okA c n)
include l
/-- **MAC openings with the cap n answer n deliveries**, and otherwise stop only where the source of shares stops. -/
theorem engine_live : Live (engine (L := L) S B lam n Y) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim one (Sum.elim c free)) n :=
  (l.par (tags_live B.cor n)).onCap (parties S B lam n) Prod.fst (Nat.le_refl n) (fun t q _ => tot_paH S B t q)
    fun t q _ h => tot_paN S B lam t q h
end

variable {Z : Src Pt Pb X A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Live Z any anyA okA c n) (cor : Pt → Bool) (x0 : X)
  {Ω : Dist (Keys Pt K)} (hΩ : Ω.mass = 1)
include l hΩ
/-- The dealing with MACs and with coins drawn at the start stops only where its source stops. -/
theorem dealt_live {D : Dist (Fix Pt R K X)} (hD : D.mass = 1) :
    Live (dealt S cor x0 Ω D Z) (Sum.elim any any) (sides anyA anyA) (Sum.elim any okA) (Sum.elim free c) n := by
  obtain ⟨I, h⟩ := l
  refine ⟨fun s m => I s.2 m, fun s => h.mono s.2,
    mass_bind_supp hD fun _ _ => mass_bind_supp h.mass fun _ _ => (Unif.map_mass _ _).trans hΩ, fun s hs => ?_,
    fun m s q i _ => ?_, fun m s q i o k => ?_⟩
  · obtain ⟨_, _, hs⟩ := supp_bind hs; obtain ⟨z, hz, hs⟩ := supp_bind hs; obtain ⟨y, _, rfl⟩ := supp_map hs; exact h.init z hz
  · rcases q with q | j
    · have := (tot_read1 s.1.2.1 q.1 q.2).run (I := fun s => I s m) (h.hon m) i
      refine ⟨(Unif.map_mass _ _).trans this.1, fun r hr => ?_⟩
      obtain ⟨y, hy, rfl⟩ := supp_map hr
      split <;> exact ⟨(this.2 y hy).2, trivial⟩
    · exact ⟨mass_pure _, fun r hr => by rw [supp_pure hr]; exact ⟨i, trivial⟩⟩
  · rcases q with _ | a
    · exact ⟨mass_pure _, fun r hr => by rw [supp_pure hr]; exact i⟩
    · have := h.adv m s.2 a i o k
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact this.2 y hy⟩
omit l hΩ [Mod K X] [Mod K O]
theorem keyLaw_mass (all : List Pt) {uK : List K} (h : uK ≠ []) (lam : Nat) : (keyLaw all uK lam).mass = 1 :=
  (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => prodF_mass _ (fun _ => iid_mass (mass_unif h) lam) all) all)
theorem Vs.alLaw_mass (all : List Pt) {uK : List K} (h : uK ≠ []) (lam : Nat) : (Vs.alLaw all uK lam).mass = 1 :=
  (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => iid_mass (mass_unif h) lam) all)
end Frm.Mac

namespace Frm.Mac.Vs
open Skel Skel.Dist Comp Classical Lean.Grind
variable {Pt K Pb X A C : Type}

/-- A resource drawn from a family of live resources is live. -/
theorem mix_live {W H B : Type} {d : Dist W} (hd : d.mass = 1) {R : W → Res H B A C} {okH sh okA c n}
    (l : ∀ ω, Comp.Live (R ω) okH sh okA c n) : Comp.Live (mix d R) okH sh okA c n := by
  have h := fun ω => choose_spec (l ω)
  refine ⟨fun s m => choose (l s.1) s.2 m, fun s => (h s.1).mono s.2,
    mass_bind_supp hd fun ω _ => (Unif.map_mass _ _).trans (h ω).mass, fun s hs => ?_, fun m s q i o => ?_, fun m s q i o k => ?_⟩
  · obtain ⟨ω, _, hs⟩ := supp_bind hs; obtain ⟨y, hy, rfl⟩ := supp_map hs; exact (h ω).init y hy
  · have := (h s.1).hon m s.2 q i o
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact this.2 y hy⟩
  · have := (h s.1).adv m s.2 q i o k
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact this.2 y hy⟩
variable [CommRing K] [Mod K X] {lam : Nat} {okA : A → Prop} {c : A → Nat} {n : Nat}
/-- The source with MAC values stops only where the source stops. -/
theorem macSrc_live (α : Al Pt K) (β : Be Pt X lam) {Z : Src Pt Pb X A C} (l : Comp.Live Z any anyA okA c n) :
    Comp.Live (macSrc α β Z) any anyA okA c n := by
  obtain ⟨I, h⟩ := l
  refine ⟨I, h.mono, h.mass, h.init, fun m s q i _ => ?_, h.adv⟩
  have := h.hon m s q i trivial
  exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨(this.2 y hy).1, trivial⟩⟩
end Frm.Mac.Vs
