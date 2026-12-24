import Frm.RunMore
import Frm.EvTwo
import Frm.LssBare
import Frm.QuoLss
import Frm.AdV
namespace Comp
open Skel Skel.Dist Skel.Prog
variable {H B A C H' B' N D A₂ C₂ α : Type} {R : Res H B A C} {okH : H → Prop} {sh : H → B → Prop} {okA : A → Prop} {c : A → Nat}
  {n : Nat}

theorem Tot.left {Q X Q₂ X₂ : Type} {ok : Q → Prop} {sh : Q → X → Prop} {ok₂ : Q₂ → Prop} {sh₂ : Q₂ → X₂ → Prop} {P : Prog Q X α} {R}
    (h : Tot ok sh P R) : Tot (Sum.elim ok ok₂) (sides sh sh₂) (inL P) R := by
  induction P with
  | ret x => exact h
  | ask q k ih =>
    simp only [Comp.inL]
    exact ⟨h.1, fun a ha => by cases a with | inl y => exact ih y (h.2 y ha) | inr _ => exact ha.elim⟩
  | coin d k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
/-- Fewer calls and higher costs. -/
theorem Live.weaken (h : Live R okH sh okA c n) {okA' : A → Prop} {c' : A → Nat} (hq : ∀ q, okA' q → okA q ∧ c q ≤ c' q) :
    Live R okH sh okA' c' n := by
  obtain ⟨I, h⟩ := h
  refine ⟨I, h.mono, h.mass, h.init, h.hon, fun m s q i o l => ?_⟩
  have := h.adv m s q i (hq q o).1 (Nat.le_trans (hq q o).2 l)
  exact ⟨this.1, fun r hr => h.mono _ _ _ (this.2 r hr) (Nat.sub_le_sub_left (hq q o).2 m)⟩
/-- A protocol with a counter that starts at n or above and that an activation q lowers by at most cN q. -/
theorem Live.onCap (h : Live R okH sh okA c n) (π : Proto H' B' N D H B) (cnt : π.τ → Nat) (h0 : n ≤ cnt π.t0) {okH' : H' → Prop}
    {sh' : H' → B' → Prop} {okN : N → Prop} {cN : N → Nat}
    (hh : ∀ t q, okH' q → Tot okH sh (π.hon t q) fun r => sh' q r.1 ∧ cnt t ≤ cnt r.2)
    (hn : ∀ t q, okN q → cN q ≤ cnt t → Tot okH sh (π.net t q) fun r => cnt t - cN q ≤ cnt r.2) :
    Live (π.on R) okH' sh' (Sum.elim okN okA) (Sum.elim cN c) n := by
  obtain ⟨I, h⟩ := h
  refine ⟨fun s m => I s.2 m ∧ m ≤ cnt s.1, fun s m m' i l => ⟨h.mono s.2 m m' i.1 l, Nat.le_trans l i.2⟩,
    (Unif.map_mass _ _).trans h.mass, fun s hs => ?_, fun m s q i o => ?_, fun m s q i o l => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map hs; exact ⟨h.init y hy, h0⟩
  · have := (hh s.1 q o).run (I := fun s => I s m) (h.hon m) i.1
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
      obtain ⟨y, hy, rfl⟩ := supp_map hr
      exact ⟨⟨(this.2 y hy).2, Nat.le_trans i.2 (this.2 y hy).1.2⟩, (this.2 y hy).1.1⟩⟩
  · cases q with
    | inl q =>
      have := (hn s.1 q o (Nat.le_trans l i.2)).run (I := fun s => I s m) (h.hon m) i.1
      exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans this.1), fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy
        exact ⟨h.mono _ _ _ (this.2 z hz).2 (Nat.sub_le _ _), Nat.le_trans (Nat.sub_le_sub_right i.2 _) (this.2 z hz).1⟩⟩
    | inr q =>
      have := h.adv m s.2 q i.1 o l
      exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by
        obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨this.2 y hy, Nat.le_trans (Nat.sub_le _ _) i.2⟩⟩

/-- T makes only the calls okH and okA, its coins have mass 1, and the costs of its calls add up to at most n. -/
def Within (okH : H → Prop) (okA : A → Prop) (c : A → Nat) (n : Nat) (T : Prog (H ⊕ A) (B ⊕ C) α) : Prop :=
  Tot (Sum.elim okH okA) (fun _ _ => True) T (fun _ => True) ∧ Budget (Sum.elim (fun _ => 0) c) T n
/-- **A live resource does not stop** under a distinguisher that keeps to the calls and the budget. -/
theorem Live.out_mass (h : Live R okH sh okA c n) {T : Prog (H ⊕ A) (B ⊕ C) α} (hT : Within okH okA c n T) :
    (T.out R.sys).mass = 1 := by
  obtain ⟨I, h⟩ := h
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) m s, I s m → Within okH okA c m T → (T.run R.sys.step s).mass = 1 := fun T => by
    induction T with
    | ret x => exact fun _ _ _ _ => mass_pure _
    | coin d k ih => exact fun m s i w => mass_bind_supp w.1.1 fun b hb => ih b m s i ⟨w.1.2 b hb, w.2 b hb⟩
    | ask q k ih =>
      intro m s i w
      cases q with
      | inl q =>
        have := h.hon m s q i w.1.1
        exact mass_bind_supp ((Unif.map_mass _ _).trans this.1) fun r hr => by
          obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ih _ m _ (this.2 y hy).1 ⟨w.1.2 _ trivial, w.2.2 _⟩
      | inr q =>
        have := h.adv m s q i w.1.1 w.2.1
        exact mass_bind_supp ((Unif.map_mass _ _).trans this.1) fun r hr => by
          obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ih _ _ _ (this.2 y hy) ⟨w.1.2 _ trivial, w.2.2 _⟩
  exact (Unif.map_mass _ _).trans (mass_bind_supp h.mass fun s hs => key T n s (h.init s hs) hT)
/-- **A realization by a live resource is two-sided** for distinguishers that keep to the calls and the budget. -/
theorem Live.two_sided (h : Live R okH sh okA c n) {δ : Rat} {S : Simu A C A₂ C₂} {I : Res H B A₂ C₂} (hR : Realizes δ R S I)
    {T : Prog (H ⊕ A) (B ⊕ C) Bool} (hT : Within okH okA c n T) :
    Frm.Ev.pr R T ≤ Frm.Ev.pr I (S.absorb T) + δ ∧ Frm.Ev.pr I (S.absorb T) ≤ Frm.Ev.pr R T + δ :=
  Frm.Ev.two_sided hR (h.out_mass hT)
end Comp

namespace Frm
open Comp
variable {H B A C : Type} {R : Res H B A C}
/-- R answers every call at both interfaces. -/
def Answers (R : Res H B A C) : Prop := Live R any anyA any (fun _ => 0) 0
theorem Answers.of {okH sh okA c n} (h : Live R okH sh okA c n) (h1 : ∀ q, okH q) (h2 : ∀ q, okA q ∧ c q = 0) : Answers R :=
  let ⟨I, l⟩ := h
  ⟨I, l.mono, l.mass, fun s i => l.mono _ _ _ (l.init s i) n.zero_le,
    fun m s q i _ => ⟨(l.hon m s q i (h1 q)).1, fun r hr => ⟨((l.hon m s q i (h1 q)).2 r hr).1, trivial⟩⟩,
    fun m s q i _ _ => by have := l.adv m s q i (h2 q).1 ((h2 q).2 ▸ Nat.zero_le m); rwa [(h2 q).2] at this⟩
theorem Answers.at (h : Answers R) (n : Nat) : Live R any anyA any (fun _ => 0) n :=
  let ⟨I, l⟩ := h
  ⟨fun s _ => I s 0, fun _ _ _ i _ => i, l.mass, l.init, fun _ => l.hon 0, fun _ s q i o _ => l.adv 0 s q i o (Nat.le_refl 0)⟩
end Frm

namespace Frm.Lss
open Skel Comp Lean.Grind
variable {Pt R K Pb L X O A C Z : Type}

/-- No cost. -/
abbrev free {Q : Type} : Q → Nat := fun _ => 0
theorem tags_live (cor : Pt → Bool) (n : Nat) : Live (tags cor Z) any anyA any free n :=
  Live.plain (mass_pure _) (fun _ q => by cases q <;> exact mass_pure _) (fun _ _ => mass_pure _) n
theorem tot_call {Q Y : Type} (q : Q) : Tot any anyA (call q : Prog Q Y Y) fun _ => True := Tot.call trivial
theorem tot_check (x : Pt → Z) : ∀ l, Tot any anyA (checkEach x l) fun _ => True
  | [] => trivial
  | _ :: l => ⟨trivial, fun b _ => by dsimp only; split; exact tot_check x l; trivial⟩
variable [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O)
theorem tot_paH (s : Pt → St Pt R Pb L X O) (q) : Tot (Sum.elim any any) (sides anyA anyA) (paH S B s q) fun _ => True := by
  refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
  cases q with
  | info i g => exact (tot_read1 _ i g).left.map fun _ _ => trivial
  | opn i r =>
    simp only [onCall]; split
    · refine (tot_readAll i _ _).left.bind fun x _ => ?_
      split
      · exact (tot_call _).inR.map fun _ _ => trivial
      · trivial
    · trivial
  | get i r => trivial
omit [Mod K X] in
theorem tot_paN (s : Pt → St Pt R Pb L X O) (q) : Tot (Sum.elim any any) (sides anyA anyA) (paN S B s q) fun _ => True := by
  unfold paN; split
  · trivial
  · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
    unfold onList; split
    · exact (tot_check _ _).inR.map fun _ _ => trivial
    · trivial

section
variable {Y : Src Pt Pb (R → X) A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Live Y any anyA okA c n)
include l
/-- **Openings on a linear sharing stop only where the source of shares stops.** -/
theorem engine_live : Live (engine (L := L) S B Y) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  (l.par (tags_live B.cor n)).on (parties S B) (fun t q _ => tot_paH S B t q) fun t q _ => tot_paN S B t q
/-- The same with delivery by quorums. -/
theorem _root_.Frm.Quo.engine_live (quo : List Pt → List Pt → Prop) :
    Live (Quo.engine (L := L) S B quo Y) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  (l.par (tags_live B.cor n)).on (Quo.parties S B quo) (fun t q _ => tot_paH S B t q) fun t ⟨i, r, V, e⟩ _ => by
    show Tot _ _ (Quo.take Pb S B quo t (i, r, V, e)) _
    simp only [Quo.take]; split
    · exact (tot_check _ _).inR.map fun _ _ => trivial
    · trivial
end

/-- The adversary reads a share. -/
def DN.Reads : DN Pt X → Prop | .set .. => False | .peek .. => True
variable {Z : Src Pt Pb X A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Live Z any anyA okA c n)
include l
/-- **The dealing stops only at a choice of a sharing**, or where its source stops. -/
theorem deal_live (cor : Pt → Bool) (x0 : X) :
    Live ((deal S cor x0).on Z) any anyA (Sum.elim DN.Reads okA) (Sum.elim free c) n :=
  l.on (deal S cor x0) (fun t q _ => (tot_read1 _ _ _).map fun _ _ => trivial) fun t q o => by
    cases q with
    | set => exact o.elim
    | peek g j => simp only [deal]; split <;> trivial
end Frm.Lss
