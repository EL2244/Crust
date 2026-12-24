import Model.AX.Fair2
namespace E2E.AX.F
open MM Classical Skel E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {X : Cx} {U : Setup} {h : BH K} {s : RWorld K}

theorem fb_tag {k nm a b th x t} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (getBit (.check k (.echo nm a b th x) 32 t)) h 0 1 1 :=
  fb_getBit (q := .check k (.echo nm a b th x) 32 t) fun hm => ⟨hk hm, rfl⟩
theorem fb_runHash {k rid a b} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (runHash k rid a b) h 0 0 2 :=
  (fb_derive hk rfl).bind fun _ _ _ z => fb_eval z rfl
theorem fb_printed {k st} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (printed k st) h 0 0 2 :=
  (fb_runHash hk).map fun _ _ _ _ => trivial
theorem fb_agrees {k st} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (agrees k st) h 0 1 2 := by
  unfold agrees; split
  · exact (fb_derive hk rfl).bind fun _ _ _ z => ((fb_eval z rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · exact (fb_tag hk).mono fun _ => by omega
  · exact ((fb_runHash hk).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · exact ((fb_eval hk rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
theorem fb_ticketed {k st tk} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (ticketed k st tk) h 0 1 1 := by
  unfold ticketed; split
  · exact fb_tag hk
  · trivial
theorem fb_told {k} (hk : Kd m h k .pair) : FB cd X m md (fun _ _ => True) (told k) h 0 0 1 :=
  ⟨hk, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun a _ => by cases a <;> trivial⟩
section
variable {pk : Id → Nat} {G : List Id} (hl : G.length ≤ 128) (H : ∀ l ∈ G, Kd m h (pk l) .pair)
include hl H
theorem fb_notes {cx me who} : FB cd X m md (fun _ _ => True) (notes pk cx me who G) h 0 0 128 :=
  FB.each' (L := 128) (e := 0) (c := 0) (g := 1) hl fun _ e l x => (fb_eval ((H l x).ext e) rfl).map fun _ _ _ _ => trivial
theorem fb_vouched {f cx me i slots} : FB cd X m md (fun _ _ => True) (vouched pk f cx me i G slots) h 0 128 128 :=
  (FB.each' (L := 128) (e := 0) (c := 1) (g := 1) hl fun _ e l x => fb_tag ((H l x).ext e)).map fun _ _ _ _ => trivial
end
attribute [local irreducible] notes vouched agrees printed ticketed told runHash in
theorem fb_hearOn {c d me name pk x} (H : ∀ l ∈ fellows c me, Kd m h (pk l) .pair) :
    FB cd X m md (fun _ _ => True) (hearOn agrees c d me name pk x) h 0 200 500 := by
  have hl : (fellows c me).length ≤ 128 := Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map]; exact parties_len c)
  have X : ∀ {h'}, Ext h h' → ∀ l ∈ fellows c me, Kd m h' (pk l) .pair := fun e l y => (H l y).ext e
  cases x with
  | row =>
    exact FB.bind (FB.each' (L := 128) (e := 0) (c := 0) (g := 2) hl fun _ e l y => (fb_runHash (X e l y)).map fun _ _ _ _ => trivial)
      fun _ _ e _ => (fb_hashP _).bind fun _ _ e1 _ => (fb_hashP _).bind fun _ _ e2 _ =>
        ((fb_notes hl (X ((e.trans e1).trans e2))).map fun _ _ _ _ => trivial).mono fun _ => by omega
  | accuse st tk =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have k := H _ (Classical.not_not.1 z).2.2.1
    exact (fb_ticketed k).bind fun _ _ e _ => fb_ite (fun _ => trivial) fun _ => (fb_agrees (k.ext e)).bind fun _ _ e1 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_printed (k.ext (e.trans e1))).bind fun _ _ e2 _ => fb_ite (fun _ => trivial) fun _ =>
      (fb_hashP _).bind fun _ _ e3 _ => (fb_hashP _).bind fun _ _ e4 _ =>
        ((fb_notes hl (X ((((e.trans e1).trans e2).trans e3).trans e4))).map fun _ _ _ _ => trivial).mono fun _ => by omega
  | witness i j dg t =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have z := Classical.not_not.1 z
    refine (fb_hashP _).bind fun _ _ e _ => (fb_tag (X e _ z.1)).bind fun _ _ e1 _ => fb_ite (fun _ => trivial) fun _ =>
      ((fb_notes (by split <;> simp) fun l y => ?_).map fun _ _ _ _ => trivial).mono fun _ => by omega
    split at y
    · cases y
    · next ne => exact List.mem_singleton.1 y ▸ X (e.trans e1) _ (z.2.2.resolve_left ne)
  | «show» st slots =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have k := H _ (Classical.not_not.1 z).2.2.1
    exact (fb_hashP _).bind fun _ _ e _ => (fb_hashP _).bind fun _ _ e1 _ => (fb_vouched hl (X (e.trans e1))).bind fun _ _ e2 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_printed (k.ext ((e.trans e1).trans e2))).bind fun _ _ e3 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_agrees (k.ext (((e.trans e1).trans e2).trans e3))).bind fun _ _ e4 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_told (k.ext ((((e.trans e1).trans e2).trans e3).trans e4))).mono fun _ => by omega
  | held i dg slots =>
    exact fb_ite (fun _ => trivial) fun _ => (fb_hashP _).bind fun _ _ e _ =>
      ((fb_vouched hl (X e)).map fun _ _ _ _ => trivial).mono fun _ => by omega
attribute [local irreducible] hearOn in
theorem fb_hear (w : WInv m U h s) {p name x} : FB cd X m md (fun _ _ => True) (rhear U s p name x) h 0 200 500 := by
  unfold rhear rhearBy; split
  · next d e =>
    refine fb_ite (fun _ => fb_hearOn fun l y => ?_) fun _ => trivial
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_filter.1 y).1
    exact w.disk p d (List.mem_of_find?_eq_some e) j hj fun z => of_decide_eq_true (List.mem_filter.1 y).2 (z ▸ rfl)
  · trivial

end E2E.AX.F
