import Model.AS.Defs
import Model.SKC.LiC
/-! The store with labels keeps the rows of tie. -/
namespace E2E.AS.Li
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AK
open E2E.SKC (TP)
open E2E.SKC.Li (tieC TE t_boxI t_expose all_supp bud_fail)
variable {K : Kem1} {α : Type} {s : AK.LSt K}

def tieX : BQX K → Nat | .q x => SKC.Li.isTie x | _ => 0
abbrev X0 (T : XP K α) : Prop := Budget tieX T 0
theorem x_ask {q} {f : BAX K → XP K α} (h : tieX q = 0) (hf : ∀ a, X0 (f a)) : X0 (.ask q f) :=
  ⟨Nat.le_of_eq h, fun a => by rw [h]; exact hf a⟩
theorem x_low {q} {f : BA K → XP K α} (h : tieX q = 0) (hf : ∀ a, X0 (f a)) : X0 (AK.low q f) :=
  x_ask h fun a => by cases a <;> first | exact hf _ | exact bud_fail _ _
theorem x_lowH {q} {f : Nat → XP K α} (h : tieX q = 0) (hf : ∀ a, X0 (f a)) : X0 (lowH q f) :=
  x_low h fun a => by cases a <;> first | exact hf _ | exact bud_fail _ _
theorem x_lowB {q} {f : Big → XP K α} (h : SKC.Li.isTie q = 0) (hf : ∀ a, X0 (f a)) : X0 (lowB q f) :=
  x_low h fun a => by cases a <;> first | exact hf _ | exact bud_fail _ _
theorem x_named {f : List (KN K) → XP K α} (hf : ∀ l, X0 (f l)) : X0 (named s f) :=
  x_ask rfl fun a => by cases a <;> first | exact hf _ | exact bud_fail _ _
theorem x_own {j} {f : AK.LSt K → Big → XP K α} (hf : ∀ t b, X0 (f t b)) : X0 (own s j f) := fun _ _ => hf _ _
theorem x_ite {p : Prop} {i : Decidable p} {a b : XP K α} (ha : X0 a) (hb : X0 b) : X0 (@ite _ p i a b) := by split <;> assumption
theorem x_half {u d} {f : AK.LSt K → Bytes → XP K α} (hf : ∀ t b, X0 (f t b)) : X0 (halfL s u d f) := x_ite (hf _ _) (x_own fun _ _ => hf _ _)
theorem x_ownAll (l) {f : AK.LSt K → Bytes → XP K α} (hf : ∀ t b, X0 (f t b)) : X0 (AK.ownAll l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _
  | cons j l ih => exact x_own fun _ _ => ih fun _ _ => hf _ _
theorem x_label (l) {f : AK.LSt K → XP K α} (hf : ∀ t, X0 (f t)) : X0 (labelL l s f) := by
  induction l generalizing s with
  | nil => exact hf _
  | cons n l ih => exact x_ite (x_ownAll _ fun _ _ => ih) ih
theorem x_send (l) {f : XP K α} (hf : X0 f) : X0 (sendL l f) := by
  induction l with
  | nil => exact hf
  | cons e l ih => exact x_lowB rfl fun _ => ih
theorem x_corruption (p) : X0 (corruption0 s p) := x_ask rfl fun a => x_ask rfl fun b => x_named fun l => by
  split
  · exact x_label _ fun _ => trivial
  · exact bud_fail _ _
theorem x_key (v d) : X0 (boxL s (.adv (.key v d))) := by
  have pad : ∀ (t : AK.LSt K) (b : Big), X0 (K := K) (lowH .pad fun h => .ret (BAA.adv (K := K) b h, t)) := fun _ _ => x_lowH rfl fun _ => trivial
  simp only [boxL]; split
  · refine x_named fun l => x_ite (x_lowH rfl fun _ => x_low rfl fun y => ?_) (x_ite (x_lowB rfl (pad _)) ?_)
    · split
      · exact x_own fun _ _ => trivial
      · exact bud_fail _ _
    · split
      · exact x_own fun _ _ => pad _ _
      · exact x_own pad
  · exact x_ite (x_own pad) (x_lowB rfl (pad _))
theorem x_adv (c) : Budget tieX (boxL s (.adv c)) 1 := by
  cases c with
  | key v d => exact (x_key v d).mono (Nat.zero_le _)
  | pub c =>
    refine ⟨by show SKC.Li.isTie _ ≤ 1; unfold SKC.Li.isTie; split <;> omega, fun a => ?_⟩
    cases a with
    | a x => cases x <;> first | exact bud_fail _ _ | exact Budget.mono (x_lowH (K := K) rfl fun _ => trivial) (Nat.zero_le _)
    | _ => exact bud_fail _ _
theorem x_box (q : BQ K) (hq : SKC.Li.isTie q = 0) : X0 (boxL s (.q q)) := by
  cases q with
  | tell h => trivial
  | enc sv tk i j p =>
    simp only [boxL]
    refine x_named fun _ => ?_
    refine x_low rfl fun _ => ?_
    refine x_ask rfl fun _ => ?_
    refine x_ask rfl fun _ => ?_
    split
    · trivial
    · exact bud_fail _ _
  | encTo sv tk i j e =>
    simp only [boxL]
    refine x_named fun _ => ?_
    refine x_own fun _ _ => ?_
    refine x_low rfl fun _ => ?_
    split
    · trivial
    · exact bud_fail _ _
  | dec p ct =>
    refine x_lowH rfl fun _ => x_ask rfl fun _ => ?_
    split
    · trivial
    · trivial
    · exact bud_fail _ _
  | pair a b i j cx lo hi =>
    simp only [boxL]
    generalize look s.memo _ = o
    cases o with
    | some m => exact x_lowH (by split <;> split <;> rfl) fun _ => trivial
    | none =>
      refine x_half fun _ _ => x_half fun _ _ => x_ite (x_lowH rfl fun _ => trivial) ?_
      generalize List.find? _ _ = o
      cases o with
      | some e => exact x_named fun _ => x_lowH rfl fun _ => trivial
      | none => exact x_lowH rfl fun _ => trivial
  | vkey th i w l => exact x_low rfl fun _ => x_send _ trivial
  | _ => exact x_low hq fun _ => trivial

theorem not_supp_zero {a : α} : ¬ (Dist.zero : Dist α).Supp a := fun ⟨_, h⟩ => nomatch h
variable {cd : Codec} {nk cm : Nat} {x : SB K}
theorem kx_keep {q : BQX K} (hq : tieX q = 0) {r} (hr : (kx (boxI cd true) nk cm x q).Supp r) : TE x.1 r.2.1 := by
  obtain ⟨u, hu, rfl⟩ := supp_map hr
  have go : ∀ {T : KP K (BA K × ISt K)} {k : KX K} {v : BAX K × ISt K × KX K}, SK.All (fun r => TE x.1 r.2) T →
      ((T.run (kemX K nk cm) k).map fun r => (BAX.a r.1.1, r.1.2, r.2)).Supp v → TE x.1 v.2.1 := fun a h => by
    obtain ⟨w, hw, rfl⟩ := supp_map h; exact all_supp a hw
  have same := TE.refl x.1
  cases q with
  | q y =>
    have a := t_boxI cd x.1 y hq
    cases y with
    | enc sv tk i j p =>
      simp only [boxX] at hu; split at hu
      · exact absurd hu not_supp_zero
      · exact go a hu
    | _ => obtain ⟨w, hw, rfl⟩ := supp_map hu; exact all_supp a hw
  | pad => exact go (T := x.1.give _) same hu
  | give v => exact go (T := x.1.give _) same hu
  | dup h => exact go (T := x.1.give _) same hu
  | «open» h => refine go ?_ hu; refine t_expose same _ fun _ g => ?_; exact g
  | plant sv tk i j e m =>
    simp only [boxX] at hu; split at hu
    · exact absurd hu not_supp_zero
    · split at hu
      · exact go (T := ISt.again _ _) same hu
      · refine go ?_ hu; exact same
  | trees => rw [supp_pure hu]; exact same
  | log => rw [supp_pure hu]; exact same
  | key p =>
    simp only [boxX, withKey] at hu; split at hu
    · rw [supp_pure hu]; exact same
    · split at hu
      · exact absurd hu not_supp_zero
      · obtain ⟨_, _, h⟩ := supp_bind hu; rw [supp_pure h]; exact same
theorem run_keep {T : XP K α} (h : X0 T) {r} (hr : (T.run (kx (boxI cd true) nk cm) x).Supp r) : TE x.1 r.2.1 := by
  induction T generalizing x with
  | ret a => rw [supp_pure hr]; exact TE.refl _
  | coin d k ih => obtain ⟨b, hb, hr⟩ := supp_bind hr; exact ih b (h b hb) hr
  | ask q k ih =>
    obtain ⟨u, hu, hr⟩ := supp_bind hr
    have a := kx_keep (Nat.le_zero.1 h.1) hu
    have b := ih u.1 ((h.2 u.1).mono (Nat.sub_le ..)) hr
    exact fun p => (b p).trans (a p)
theorem kst_keep {q : BQ K} (hq : SKC.Li.isTie q = 0) {r} (hr : (kst K cd nk cm x q).Supp r) : TE x.1 r.2.1 := by
  obtain ⟨u, hu, hr⟩ := supp_bind hr
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  dsimp only at hr
  split at hr
  · rw [supp_pure hr]; exact run_keep (x_box q hq) hv
  · exact absurd hr not_supp_zero
attribute [local irreducible] unifT in
theorem kst_tie (cd nk cm) (x : SB K) (p : TP) (F : BA K × SB K → Rat) : (kst K cd nk cm x (.ro (tieC p))).E F =
    match look x.1.ro (tieC p) with
    | some b => F (.big b, x)
    | none => (unifT Big).E fun b => if b.y ∈ x.1.seen then 0 else
        F (.big b, ({ x.1 with ro := (tieC p, b) :: x.1.ro, seen := b.y :: x.1.seen }, x.2)) := by
  simp only [kst, ks, ksA, boxL, AK.low, run, kx, boxX, E_bind, E_map, E_pure, boxI]
  unfold ISt.call tieC
  cases e : look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) with
  | some b => simp only [run, E_pure]; rfl
  | none =>
    simp only [run, E_bind]
    refine E_congr _ fun b => ?_
    split
    · exact E_run_fail _ _ _
    · simp only [run, E_pure]; rfl

end E2E.AS.Li
