import Frm.AdPadMac
import Frm.AdPadJoint
namespace Frm.Ad.Pad
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Mv (Guess Fresh cancel pot_le E_plus)
open Frm.Ad.Sum (Par Done)
variable {K Pt Pb L N X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat}
/-- Admissible maps are linear and read records below m. -/
def Below (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (m : Nat) : Prop :=
  ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ g ∈ G, g < m
theorem fn_ext {G φ} (h : Lin K G (φ : (Nat → X) → O) ∧ ∀ g ∈ G, g < m) (u : Fin m → X) (a : K) (v : Nat → X) :
    φ (ext K fun g => u g + smul a (v g)) = φ (ext K u) + smul a (φ v) := by
  rw [← h.1.lin]; exact h.1.reads _ _ fun g hg => by simp only [ext, h.2 g hg, dite_true]
theorem fn_cut {G φ} (h : Lin K G (φ : (Nat → X) → O) ∧ ∀ g ∈ G, g < m) (v : Nat → X) : φ (ext K fun g : Fin m => v g) = φ v :=
  h.1.reads _ _ fun g hg => by simp only [ext, h.2 g hg, dite_true]

variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)]
variable {B : BoxPar Pt X O} (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)) (fit : List Pt → Prop)
  {S : Src Pt Pb X A C} {val : S.σ → Nat → X} (hS : Fixed S val) (d : Nat)
abbrev Q' (B : BoxPar Pt X O) (L A : Type) := (BH Pt L X O ⊕ Pt) ⊕ ((Sum.IA (Rq L B) ⊕ MA Pt L X O A) ⊕ Unit)
abbrev D' (B : BoxPar Pt X O) (m : Nat) (K Pb L C : Type) :=
  (BB Pb O ⊕ Unit) ⊕ ((Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ MC m K Pt L X O C) ⊕ List Pt)
variable (val) in
noncomputable def stp (strict : List Pt) (α : Pt → K) : Step (List Pt × MS L O S m) (Q' B L A) (D' B m K Pb L C) := fun s q =>
  match q with
  | .inl (.inl h) => (hon B S m s.1 s.2 h).map fun r => (.inl (.inl r.1), (s.1, r.2))
  | .inl (.inr i) => if fit (i :: s.1) then .pure (.inl (.inr ()), (i :: s.1, s.2)) else .zero
  | .inr (.inl (.inl .log)) => .pure (.inr (.inl (.inl (.log (adm B (Mac.Vs.names s.2.b))))), s)
  | .inr (.inl (.inl (.look l))) =>
      .pure (.inr (.inl (.inl (.val (if Done P s.1 (adm B (Mac.Vs.names s.2.b)) l then some (P.φ l (vals S val m s.2)) else none)))), s)
  | .inr (.inl (.inr a)) => (adv B S val m d strict α s.1 s.2 a).map fun r => (.inr (.inl (.inr r.1)), (s.1, r.2))
  | .inr (.inr _) => .pure (.inr (.inr s.1), s)
include hS in
theorem stp_supp {st} {α : Pt → K} {s q r} (h : (stp P fit val d st α s q).Supp r) : (∀ j ∈ s.1, j ∈ r.2.1) ∧ s.2.n ≤ r.2.2.n := by
  rcases q with (q | i) | (((_ | l) | a) | _) <;> simp only [stp] at h
  · obtain ⟨y, hy, rfl⟩ := supp_map h; exact ⟨fun _ x => x, Nat.le_of_eq (hon_supp hS hy).2.1.symm⟩
  · split at h
    · cases supp_pure h; exact ⟨fun _ x => List.mem_cons_of_mem _ x, Nat.le_refl _⟩
    · obtain ⟨_, x, _⟩ := h; cases x
  · cases supp_pure h; exact ⟨fun _ x => x, Nat.le_refl _⟩
  · cases supp_pure h; exact ⟨fun _ x => x, Nat.le_refl _⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map h; exact ⟨fun _ x => x, (adv_supp hS hy).2.1⟩
  · cases supp_pure h; exact ⟨fun _ x => x, Nat.le_refl _⟩

variable (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X))
theorem out_sys (strict : List Pt) {β : Type} (T : Prog (Q' B L A) (D' B m K Pb L C) β) (g : β → Rat) :
    (T.out (sums P fit (host B m d hS DK DM strict)).sys).E g = S.init.E fun σ => DM.E fun M => DK.E fun α =>
      (T.run (stp P fit val d strict α) ([], { M := M, s := σ })).E fun r => g r.1 := by
  rw [Comp.E_out]
  have i : ∀ G : List Pt × (Pt → K) × MS L O S m → Rat, (sums P fit (host B m d hS DK DM strict)).sys.init.E G =
      S.init.E fun σ => DK.E fun α => DM.E fun M => G ([], α, { M := M, s := σ }) := fun G => by
    show ((S.init.bind fun s => DK.bind fun α => DM.map fun M => ((α, { M := M, s := s }) : (Pt → K) × MS L O S m)).map
      fun s => (([] : List Pt), s)).E G = _
    simp only [E_bind, E_map]
  refine (i _).trans (E_congr _ fun σ => (E_comm _ _ _).trans (E_congr _ fun M => E_congr _ fun α => ?_))
  exact Prog.run_map (st := stp P fit val d strict α) (st' := (sums P fit (host B m d hS DK DM strict)).sys.step)
    (fun s => (s.1, α, s.2)) (fun s q G => by
      rcases q with (q | i) | (((_ | l) | a) | _)
      · show ((((hon B S m s.1 s.2 q).map fun r => (r.1, (α, r.2))).map fun r => ((.inl r.1 : _ ⊕ Unit), (s.1, r.2))).map
          fun r => ((.inl r.1 : D' B m K Pb L C), r.2)).E G = _
        simp only [stp, E_map]
      · show ((if fit (i :: s.1) then Dist.pure ((.inr () : BB Pb O ⊕ Unit), (i :: s.1, α, s.2)) else .zero).map
          fun r => ((.inl r.1 : D' B m K Pb L C), r.2)).E G = _
        simp only [stp, E_map]; split <;> simp only [E_pure, E_zero_dist]
      · exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans (E_pure _ _).symm))
      · exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans (E_pure _ _).symm))
      · show (((((adv B S val m d strict α s.1 s.2 a).map fun r => (r.1, (α, r.2))).map
          fun r => ((.inr r.1 : Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ _), r.2)).map fun r => ((.inl r.1 : _ ⊕ List Pt), (s.1, r.2))).map
          fun r => ((.inr r.1 : D' B m K Pb L C), r.2)).E G = _
        simp only [stp, E_map]
      · exact (E_map _ _ _).trans ((E_pure _ _).trans (E_pure _ _).symm)) T ([], { M := M, s := σ }) _
include hS in
theorem keys_all (hL : Below K B m) {u : Dist K} {ε : Rat} (hu : Guess O u ε) (h1 : DK.mass = 1) {Ps : List Pt} (hP : ∀ j, j ∈ Ps)
    (hK : Fresh DK u Ps) : Le (d * ε) (sums P fit (host B m d hS DK DM [])) (sums P fit (host B m d hS DK DM Ps)) := fun β T g hg => by
  have n : 0 ≤ d * ε := Rat.mul_nonneg Rat.natCast_nonneg hu.1
  have pn : ∀ k : Nat, 0 ≤ ((d - k : Nat) : Rat) * ε := fun _ => Rat.mul_nonneg Rat.natCast_nonneg hu.1
  rw [out_sys, out_sys]
  refine Rat.le_trans (E_mono _ fun σ => ?_) (E_plus _ n fun _ _ => Rat.le_refl)
  refine Rat.le_trans (E_mono _ fun M => ?_) (E_plus _ n fun _ _ => Rat.le_refl)
  have e : ∀ a b : Pt → K, mrg [] a b = b := fun a b => funext fun j => if_neg List.not_mem_nil
  have fb : ∀ (s : MS L O S m) k {r : Req Pt L X O}, B.adm r.G r.fn → ∀ a : K,
      r.fn (ext K (beta S val m a s k)) = r.fn (ext K (s.M · k)) + smul (-a) (r.fn (val s.s)) := fun _ _ _ h a => fn_ext (hL _ _ h) _ _ _
  have := until_each h1 (fun k => hK k (hP k)) (stp P fit val d []) (stp P fit val d Ps) (·.1) (fun s => ((d - s.2.n : Nat) : Rat) * ε)
    (fun _ => pn _) (fun s q a b h => ?_) (fun s q => ?_) T g hg ([], { M := M, s := σ }) fun _ => 0
  · simpa only [e, Nat.sub_zero] using this
  · rcases q with (q | i) | (((_ | l) | (⟨j, r, y, t⟩ | j | _ | _)) | _) <;> try rfl
    · simp only [stp, adv]
      split
      · next c =>
        have tru : ∀ a : K, (t = smul a y + (r.fn (ext K (s.2.M · j)) + smul (-a) (r.fn (val s.2.s))) ∧ y = r.fn (val s.2.s)) ↔
            (t = r.fn (ext K (s.2.M · j)) ∧ y = r.fn (val s.2.s)) := fun a =>
          ⟨fun x => ⟨by rw [x.1, x.2, cancel], x.2⟩, fun x => ⟨by rw [x.1, x.2, cancel], x.2⟩⟩
        simp only [fb _ _ c.2.2.2.2, hP j, forall_const, tru]
      · rfl
    · simp only [stp, adv]
      split
      · next c => rw [h j c]
      · rfl
  · by_cases c : ∃ k r y t, q = .inr (.inl (.inr (.dlv k r y t))) ∧ Can B d s.2.n s.1 (Mac.Vs.names s.2.b) k r
    · obtain ⟨k, r, y, t, rfl, c⟩ := c
      have lt : ((d - s.2.n : Nat) : Rat) = ((d - (s.2.n + 1) : Nat) : Rat) + 1 := by
        have := c.2.2.2.1; rw [show d - s.2.n = d - (s.2.n + 1) + 1 by omega]; simp [Rat.natCast_add]
      have nn := pn (s.2.n + 1)
      refine ⟨fun a => decide (y ≠ r.fn (val s.2.s) ∧ t = smul (a k) y + (r.fn (ext K (s.2.M · k)) + smul (-a k) (r.fn (val s.2.s)))), ε,
        fun a x => ?_, fun a => ?_, by rw [lt]; grind, fun a w hw => ?_⟩
      · simp only [stp, adv, if_pos c, fb _ _ c.2.2.2.2, hP k, forall_const, List.not_mem_nil, false_implies, and_true]
        simp only [decide_eq_false_iff_not] at x
        congr 2
        exact propext ⟨fun v => ⟨v, Classical.byContradiction fun n => x ⟨n, v⟩⟩, fun v => v.1⟩
      · unfold Pr
        rw [hK k (hP k)]
        refine E_le_const _ hu.1 fun b _ => ?_
        simp only [mrg, c.1, if_false, put_self]
        by_cases e : y = r.fn (val s.2.s)
        · simp only [e, ne_eq, not_true_eq_false, false_and, decide_false, ind_false, E_zero]; exact hu.1
        · simp only [ne_eq, e, not_false_eq_true, true_and]; exact hu.2 _ _ _ _ e
      · refine ⟨(stp_supp P fit hS d hw).1, ?_⟩
        simp only [stp, adv, if_pos c] at hw
        obtain ⟨v, hv, rfl⟩ := supp_map hw
        have : v.2.n = s.2.n + 1 := by split at hv <;> (obtain rfl := supp_pure hv; rfl)
        dsimp only; rw [this, lt]; grind
    · refine ⟨fun _ => false, 0, fun a _ => ?_, fun _ => by unfold Pr; simp only [ind_false, E_zero]; exact Rat.le_refl, pn _,
        fun a w hw => ⟨(stp_supp P fit hS d hw).1, by have := pot_le d hu.1 (stp_supp P fit hS d hw).2; grind⟩⟩
      rcases q with (q | i) | (((_ | l) | (⟨j, r, y, t⟩ | _ | _ | _)) | _) <;> try rfl
      simp only [stp, adv]
      rw [if_neg fun x => c ⟨j, r, y, t, rfl, x⟩, if_neg fun x => c ⟨j, r, y, t, rfl, x⟩]

end Frm.Ad.Pad
