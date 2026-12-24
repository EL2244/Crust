import Model.TP.Fair
namespace E2E.SK.P
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
open E2E.SK.F (wgt pot use use_le al_step wgt_le wake_pot)
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

theorem FB.and {cd : Codec} {m : Prop} {md : Bool} {p : BH K → α → Prop} {q : α → Prop} {T : BP K α} {h e c g}
    (H : FB cd U m md p T h e c g) (A : F.All q T) : FB cd U m md (fun h' x => p h' x ∧ q x) T h e c g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨H, A⟩
  | ask x k ih => exact ⟨H.1, H.2.1, fun a ha => ih a (H.2.2 a ha) (A a)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) (A b)

variable {cd : Codec} {h : BH K}
theorem ok_pair (np : Nat) (named : Bool) (w : WInv False U h s) (q : RCmd K) :
    OK cd U False true (rstep U cap E np named s q) h (255 * use s q) 256 32768 := by
  have a := ok_step (cd := cd) (md := true) (cap := cap) (E := E) np named w q
  cases q with
  | first n ns cts rc =>
    simp only [rstep]; split
    · next P e =>
      have u : use s (.first n ns cts rc) = wgt P := by simp only [use, e, Option.map_some, Option.getD_some]
      have p := w.procs _ (List.mem_of_getElem? e)
      rw [u]
      refine fb_ite (fun _ => w) fun c => (ok_first (L := 255 * wgt P) w p ?_ (by have := wgt_le P; omega)).mono fun _ => by omega
      unfold wgt; split
      · next z => rw [(z.resolve_left fun y => c (.inl y)).resolve_left fun y => c (.inr y)]; exact Nat.le_refl _
      · exact p.cts.1
    · exact w
  | _ => exact a.mono fun _ => by simp [isFirst, RCmd.isMsg, RCmd.isRo, on]
theorem FB.pr {p : BH K → α → Prop} {T : BP K α} {e c g} (H : FB cd U False true p T h e c g) {β : Type} {f : α → BP K β} {n : Nat}
    (le : e ≤ n) (hf : ∀ h' x, p h' x → Budget BQ.isPr (f x) (n - e)) : Budget BQ.isPr (T.bind f) n := by
  induction T generalizing h e c g n with
  | ret x => exact (hf h x H).mono (by omega)
  | ask q k ih =>
    have a := (H.2.1 id).1
    exact ⟨Nat.le_trans a le, fun x => ih x (H.2.2 x False.elim) (by omega) fun h' y z => (hf h' y z).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) le hf
attribute [local irreducible] rstep in
theorem pair_via (cd : Codec) (np : Nat) (named : Bool) (T : Prog (RCmd K) (RAns K) α) {qA : Nat} (hb : Budget RCmd.isKeyed T qA)
    (w : WInv False U h s) : Budget BQ.isPr (T.via (rctrl U cap E np named) s) (255 * (pot s + qA)) := by
  induction T generalizing h s qA with
  | ret x => trivial
  | ask q k ih =>
    have u := use_le (s.wake q) q
    have v := wake_pot s q
    have := hb.1
    exact ((ok_pair (cd := cd) np named (w.wake q) q).and (al_step np named (fun P x => ((w.wake q).procs P x).cs)
      (fun P x => ((w.wake q).procs P x).psk.2.2) q)).pr (by omega)
      fun h' r z => (ih r.1 (hb.2 _) z.1).mono (by have := z.2; omega)
  | coin d k ih => exact fun b x => ih b (hb b x) w

theorem pair_plain (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (E : Env) (T : Prog (RCmd K) (RAns K) α)
    (fin : α → RWorld K → BP K Bool) (hf : ∀ o s, Budget BQ.isCall (fin o s) 0) {qA : Nat} (hb : Budget RCmd.isKeyed T qA) :
    Budget BQ.isPr ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (255 * qA) :=
  have cd : Codec := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩
  Budget.mono ((pair_via (h := []) cd np named T hb ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩).bind
    (m := 0) fun _ => (fb_onlyH (cd := cd) (U := U) (m := False) (md := true) (h := []) (hf _ _)).budgets.1)
    (by show 255 * (0 + 0 + qA) + 0 ≤ _; omega)

end E2E.SK.P
