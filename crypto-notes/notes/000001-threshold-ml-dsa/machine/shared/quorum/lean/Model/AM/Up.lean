import Model.AM.UProj
import Model.AM.BPass
import Model.AM.View
import Model.PE.CoreC
import Model.PP.CoreMove
/-! Good and Struct at a set give them at each wider set. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (mem_hon)
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.out Par.conv Par.test Par.send Par.Form view Par.step

def GoodKB (R : Par) (ω : Om) (t : RunSt) (c0 : List Common) : Prop := if R.pk then PP.Good R ω t c0 else PE.Good R ω t c0
/-- The places outside D read in (ω', t') what they read in (ω, t). -/
def Seen (R : Par) (D : Id → Bool) (ω : Om) (t : RunSt) (ω' : Om) (t' : RunSt) : Prop :=
  ∀ j ∈ R.places, D j = false → (withC R D).viewAt ω' t' j = R.viewAt ω t j ∧ t'.tr j = t.tr j ∧ (t'.join j).isSome = (t.join j).isSome
theorem interp_sub {F : Type} [Field F] {pt : Id → F} {d : Nat} {H H' : List Id} {s s' : Id → F} (c : Cons pt d H s) (sub : H' ⊆ H)
    (a : Distinct pt H) (a' : Distinct pt H') (l : d + 1 ≤ H.length) (l' : d + 1 ≤ H'.length) (e : ∀ j ∈ H', s' j = s j) (y : F) :
    interp pt H' s' y = interp pt H s y := by
  obtain ⟨g, h1, h2⟩ := c
  rw [interp_congr h2, interp_poly a h1 l, interp_congr fun j hj => (e j hj).trans (h2 j (sub hj)), interp_poly a' h1 l']
variable {R : Par} {D : Id → Bool} {ω ω' : Om} {t t' : RunSt} {c : List Common}
theorem trueOnP_wc (a : Nat → Nat → FP) (b : Nat → FP) : PP.TrueOn (withC R D) c a b = PP.TrueOn R c a b := by
  have e : PP.thru (withC R D) a = PP.thru R a := rfl
  unfold PP.TrueOn; rw [(wc_lay c).1, wc_task, wc_kap, e]
theorem trueOn_wc (a : Val → FP) : PE.TrueOn (withC R D) c a = PE.TrueOn R c a := rfl

theorem hon_in (hs : ∀ j ∈ R.places, D j = false → R.C j = false) {l : List Id} (hl : l ⊆ R.places) : (withC R D).hon l ⊆ R.hon l :=
  fun j z => mem_hon.2 ⟨(mem_hon.1 z).1, hs j (hl (mem_hon.1 z).1) (mem_hon.1 z).2⟩
section
variable (h : R.Ok) (ok : (withC R D).Ok) (hs : ∀ j ∈ R.places, D j = false → R.C j = false) (v : Seen R D ω t ω' t')
include h ok hs v
theorem goodP_up (k : R.pk) (g : PP.Good R ω t c) : PP.Good (withC R D) ω' t' c := by
  have at' : ∀ {l j}, l ⊆ R.places → j ∈ (withC R D).hon l → PP.atS (withC R D) ω' t' j = PP.atS R ω t j ∧
      PP.atW (withC R D) ω' t' j = PP.atW R ω t j ∧ PP.atQ (withC R D) ω' t' j = PP.atQ R ω t j := fun hl hj => by
    have := v _ (hl (mem_hon.1 hj).1) (mem_hon.1 hj).2
    unfold PP.atS PP.atW PP.atQ
    rw [this.1, this.2.1, wc_onS, wc_onW, wc_onQ]; exact ⟨rfl, rfl, rfl⟩
  have p := fun j => at' (j := j) fun _ x => x
  have s := fun j => at' (j := j) (FB.S_places R)
  have e1 : PP.secS (withC R D) ω' t' = PP.secS R ω t := funext fun x => funext fun y => by
    unfold PP.secS
    rw [wc_task, wc_kap, wc_places]
    split
    · rename_i z
      exact interp_sub (g.consS x z.1) (hon_in hs fun _ x => x) (PP.distH h k).1 (PP.distH ok k).1 (PP.hon_sizes h k).2.1
        (PP.hon_sizes ok k).2.1 (fun j hj => by rw [(p j hj).1]) _
    · rfl
  have e2 : PP.secW (withC R D) ω' t' = PP.secW R ω t := funext fun x => by
    unfold PP.secW
    rw [wc_task, wc_S]
    split
    · rename_i z
      exact interp_sub (g.consW x z) (hon_in hs (FB.S_places R)) (PP.distH h k).2.1 (PP.distH ok k).2.1 (PP.hon_sizes h k).2.2.1
        (PP.hon_sizes ok k).2.2.1 (fun j hj => by rw [(s j hj).2.1]) _
    · rfl
  exact ⟨fun x hx => ((g.consS x hx).subset (hon_in hs fun _ x => x)).congr fun j hj => by rw [(p j hj).1],
    fun x hx => ((g.consW x hx).subset (hon_in hs (FB.S_places R))).congr fun j hj => by rw [(s j hj).2.1],
    fun x hx => ((g.consQ x hx).subset (hon_in hs (FB.S_places R))).congr fun j hj => by rw [(s j hj).2.2],
    by rw [trueOnP_wc, e1, e2]; exact g.rel⟩
theorem goodE_up (k : ¬ R.pk) (g : PE.Good R ω t c) : PE.Good (withC R D) ω' t' c := by
  have : PE.Plain R := .of_ok h k
  have : PE.Plain (withC R D) := .of_ok ok k
  have hP := (lt_P_q (Nat.le_refl 256)).1
  have r : ∀ x, PE.rcvH (withC R D) x ⊆ PE.rcvH R x := fun x => by
    cases x
    · exact hon_in hs fun _ z => FB.S_places R (FB.D_subS R z)
    · exact hon_in hs (FB.S_places R)
  have s : ∀ x j, j ∈ PE.rcvH (withC R D) x → PE.shAtP (withC R D) ω' t' j = PE.shAtP R ω t j ∧
      PE.shAtQ (withC R D) ω' t' j = PE.shAtQ R ω t j := fun x j hj => by
    have m := mem_hon.1 (FB.rcvH_places x hj)
    have := v j m.1 m.2
    unfold PE.shAtP PE.shAtQ
    rw [this.1, this.2.1, wc_shP, wc_shQ]; exact ⟨rfl, rfl⟩
  have e : PE.secP (withC R D) ω' t' = PE.secP R ω t := funext fun x => by
    unfold PE.secP
    by_cases z : PE.InP R x
    · rw [if_pos z, if_pos (show PE.InP (withC R D) x by cases x <;> exact z)]
      exact interp_sub (g.consP x z) (r x) (PE.rcvH_facts h hP x).1 (PE.rcvH_facts ok hP x).1 (PE.rcvH_facts h hP x).2.1
        (PE.rcvH_facts ok hP x).2.1 (fun j hj => by rw [(s x j hj).1]) _
    · rw [if_neg z, if_neg (show ¬ PE.InP (withC R D) x by cases x <;> exact z)]
  exact ⟨fun x hx => ((g.consP x (by cases x <;> exact hx)).subset (r x)).congr fun j hj => by rw [(s x j hj).1],
    fun x hx => ((g.consQ x (by cases x <;> exact hx)).subset (r x)).congr fun j hj => by rw [(s x j hj).2],
    by rw [trueOn_wc, e]; exact g.rel⟩
theorem good_in (g : GoodKB R ω t c) : GoodKB (withC R D) ω' t' c := by
  unfold GoodKB at g ⊢
  by_cases k : R.pk
  · rw [if_pos k] at g; rw [if_pos (show (withC R D).pk from k)]; exact goodP_up h ok hs v k g
  · rw [if_neg k] at g; rw [if_neg (show ¬ (withC R D).pk from k)]; exact goodE_up h ok hs v k g
end
variable (ok : (withC R D).Ok) (hs : Sub R.C D) (v : Seen R D ω t ω' t')
include ok hs v
theorem good_up (g : GoodKB R ω t c) : GoodKB (withC R D) ω' t' c := good_in (ok_of_wider hs ok) ok (fun _ _ => hs.false) v g
omit ok in
theorem struct_up (s : StructKB R t c) : StructKB (withC R D) t' c := by
  unfold StructKB at s ⊢
  have jn : ∀ {j}, j ∈ R.places → D j = false → (∃ J, t.join j = some J) → ∃ J, t'.join j = some J := fun a b z =>
    Option.isSome_iff_exists.1 ((v _ a b).2.2.trans (Option.isSome_iff_exists.2 z))
  by_cases k : R.pk
  · rw [if_pos k] at s; rw [if_pos (show (withC R D).pk from k)]
    exact ⟨s.len, fun j hj => jn (mem_hon.1 hj).1 (mem_hon.1 hj).2 (s.joined j (hon_wider hs _ hj)),
      fun j hj => by rw [(v j (mem_hon.1 hj).1 (mem_hon.1 hj).2).2.1]; exact s.coms j (hon_wider hs _ hj), s.tests⟩
  · rw [if_neg k] at s; rw [if_neg (show ¬ (withC R D).pk from k)]
    exact ⟨s.len, fun j hj => jn (FB.S_places R (mem_hon.1 hj).1) (mem_hon.1 hj).2 (s.joined j (hon_wider hs _ hj)),
      fun j hj => by rw [(v j (FB.S_places R (mem_hon.1 hj).1) (mem_hon.1 hj).2).2.1]; exact s.coms j (hon_wider hs _ hj), s.tests⟩
omit ok hs v in
theorem GoodKB.cons (k : R.kind ≠ .reshare) (g : GoodKB R ω t c) : ConsAll R ω t := by
  unfold GoodKB at g; unfold ConsAll; rw [if_neg k]
  split
  · rename_i p; rw [if_pos p] at g; exact ⟨g.consW, g.consQ⟩
  · rename_i p; rw [if_neg p] at g; exact ⟨g.consP, g.consQ⟩
omit ok v in
theorem seen_proj (jn : ∀ j ∈ R.hon R.places, (t.join j).isSome) : Seen R D ω t (wipe D ω) (pT D R ω t) := fun j hj d => by
  obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 (jn j (mem_hon.2 ⟨hj, hs.false d⟩))
  refine ⟨?_, by rw [pT_tr, d]; rfl, by rw [pT_join, d, e]; rfl⟩
  unfold Par.viewAt
  rw [pT_join, d, e]
  exact view_frz hs d

end E2E.AD
