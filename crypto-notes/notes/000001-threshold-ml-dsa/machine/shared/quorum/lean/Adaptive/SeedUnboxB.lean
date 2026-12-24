import Model.AN.Walk
import Moulin.JUnboxA
/-! The real store over K, with keys kept as seeds, is the real store over the KEM with seeds. -/
namespace Threshold.Moulin.Sd
open Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AN Fields MM Classical
attribute [local irreducible] unifT
variable {L : Kem1} (Z : Seeds L)

abbrev KT := RO.KSt Z.kem.toKem
noncomputable def kT (nk : Nat) : Step (KT Z) (KemQ L.toKem) (RO.KemA L.toKem) := fun k q => match q with
  | .ek p => withKey Z.kem.toKem nk k p fun s x => .pure (.ek x.1, s)
  | .dec p ct => withKey Z.kem.toKem nk k p fun s x => .pure (.key (L.dec (Z.dk x.2) ct), s)
  | .enc _ => .zero
noncomputable def boxRS (cd : Codec) (nk cm : Nat) : Step (BSt L × KT Z) (BQA L) (BAA L) := fun s q => match q with
  | .q x => ((box cd cm s.1 x).run (kT Z nk) s.2).map fun r => (.a r.1.1, r.1.2, r.2)
  | .adv c => (lazy (univ Big) s.1.ro c).map fun r => (.adv r.1 s.1.vals.length, { s.1 with ro := r.2, vals := s.1.vals ++ [[]] }, s.2)
  | .corruption p => withKey Z.kem.toKem nk s.2 p fun t x => (lazy (univ Y) s.1.hedges p).map fun r =>
      (.opened x.1 (Z.dk x.2) (x.2 ++ bytesOf r.1 ++ bytesOf r.1), { s.1 with hedges := r.2 }, t)
def tB (t : BSt L) : BSt Z.kem := ⟨t.τ, t.ro.map fun x => (tC Z x.1, x.2), t.vals, t.hedges, t.cnt⟩
noncomputable def ks (nk : Nat) : Step (KT Z) (KemQ Z.kem.toKem) (RO.KemA Z.kem.toKem) := (kemSys Z.kem.toKem nk 0 true).step
noncomputable def stepS (cd : Codec) (nk cm : Nat) : Step (BSt Z.kem × KT Z) (BQA Z.kem) (BAA Z.kem) := (boxRA Z.kem cd nk cm).step
variable {Z}
section
variable (cd : Codec) (nk cm : Nat) (k : KT Z) (p : Party) (t : BSt L) (u : BSt Z.kem)
theorem kT_ek : kT Z nk k (.ek p) = withKey Z.kem.toKem nk k p fun s x => .pure (.ek x.1, s) := rfl
theorem kT_dec (ct) : kT Z nk k (.dec p ct) = withKey Z.kem.toKem nk k p fun s x => .pure (.key (L.dec (Z.dk x.2) ct), s) := rfl
theorem ks_ek : ks Z nk k (.ek p) = withKey Z.kem.toKem nk k p fun s x => .pure (.ek x.1, s) := rfl
theorem ks_dec (h : k.made = []) (ct) : ks Z nk k (.dec p ct) = withKey Z.kem.toKem nk k p fun s x => .pure (.key (L.dec (Z.dk x.2) ct), s) := by
  obtain ⟨a, b, c, d⟩ := k
  subst h
  unfold ks kemSys withKey
  rfl
theorem rs_q (x) : boxRS Z cd nk cm (t, k) (.q x) = ((box cd cm t x).run (kT Z nk) k).map fun r => (.a r.1.1, r.1.2, r.2) := rfl
theorem rs_adv (c) : boxRS Z cd nk cm (t, k) (.adv c) =
    (lazy (univ Big) t.ro c).map fun r => (.adv r.1 t.vals.length, { t with ro := r.2, vals := t.vals ++ [[]] }, k) := rfl
theorem rs_corruption : boxRS Z cd nk cm (t, k) (.corruption p) = withKey Z.kem.toKem nk k p fun s x => (lazy (univ Y) t.hedges p).map fun r =>
    (.opened x.1 (Z.dk x.2) (x.2 ++ bytesOf r.1 ++ bytesOf r.1), { t with hedges := r.2 }, s) := rfl
noncomputable def corruptionD (s : KT Z) (x : Z.kem.toKem.EK × Z.kem.toKem.DK) : Dist (BAA L × BSt L × KT Z) := (lazy (univ Y) t.hedges p).map fun r =>
  (.opened x.1 (Z.dk x.2) (x.2 ++ bytesOf r.1 ++ bytesOf r.1), { t with hedges := r.2 }, s)
theorem rs_corruptionD : boxRS Z cd nk cm (t, k) (.corruption p) = withKey Z.kem.toKem nk k p (corruptionD p t) := rfl
theorem corruptionD_E (e : L.EK) (x : Bytes) (G) : (corruptionD p t k (e, x)).E G = (lazy (univ Y) t.hedges p).E fun r =>
    G (.opened e (Z.dk x) (x ++ bytesOf r.1 ++ bytesOf r.1), { t with hedges := r.2 }, k) := E_map ..
theorem st_q (x) : stepS Z cd nk cm (u, k) (.q x) =
    (((box cd cm u x).run (ks Z nk) k).map fun r => (r.1.1, r.1.2, r.2)).map fun r => (.a r.1, r.2) := rfl
theorem st_adv (c) : stepS Z cd nk cm (u, k) (.adv c) =
    (lazy (univ Big) u.ro c).map fun r => (.adv r.1 u.vals.length, { u with ro := r.2, vals := u.vals ++ [[]] }, k) := rfl
theorem st_corruption : stepS Z cd nk cm (u, k) (.corruption p) = withKey Z.kem.toKem nk k p fun s x => (lazy (univ Y) u.hedges p).map fun r =>
    (.opened x.1 x.2 (bytesOf r.1), { u with hedges := r.2 }, s) := rfl
end
theorem tK_inj {a b : KCall L} (h : tK Z a = tK Z b) : a = b := by
  cases a <;> cases b <;> first | (cases h; rfl) | cases h
theorem tC_inj {a b : RO.Call L} (h : tC Z a = tC Z b) : a = b := by
  cases a <;> cases b
  · cases h; rfl
  · cases h
  · cases h
  · injection h with h1 h2; rw [h1, tK_inj h2]
theorem len_tK (c : KCall L) : (tK Z c).len = c.len := by cases c <;> rfl
theorem look_tB (t : BSt L) (c : RO.Call L) : look (tB Z t).ro (tC Z c) = look t.ro c := by
  show look (t.ro.map _) _ = _
  induction t.ro with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, look, look, ih]
    by_cases e : x.1 = c
    · rw [if_pos e, if_pos (congrArg _ e)]
    · rw [if_neg e, if_neg fun z => e (tC_inj z)]
theorem with_eq {α β : Type} {nk : Nat} {k : KT Z} (h : k.made = []) (p) {D : KT Z → _ → Dist α} {D' : KT Z → _ → Dist β} {g g'}
    (e : ∀ k x, k.made = [] → (D k x).E g = (D' k x).E g') : (withKey Z.kem.toKem nk k p D).E g = (withKey Z.kem.toKem nk k p D').E g' := by
  unfold withKey
  split
  · exact e _ _ h
  · split
    · rw [E_zero_dist, E_zero_dist]
    · rw [E_bind, E_bind]; exact E_congr _ fun x => e _ x h
variable (nk : Nat) (f : (BA L × BSt L) × KT Z → Rat) (f' : (BA Z.kem × BSt Z.kem) × KT Z → Rat)
def Sn (x : KP L (BA L × BSt L)) (y : KP Z.kem (BA Z.kem × BSt Z.kem)) (k : KT Z) : Prop := (x.run (kT Z nk) k).E f = (y.run (ks Z nk) k).E f'
variable {nk f f'} {k : KT Z}
theorem ro_sn (t : BSt L) (c : RO.Call L) {F G} (hF : ∀ t b, Sn nk f f' (F t b) (G (tB Z t) b) k) :
    Sn nk f f' (roAt t c F) (roAt (tB Z t) (tC Z c) G) k := by
  unfold Sn roAt
  simp only [run, E_bind]
  exact lazy_pair (φ := id) (fun _ => rfl) ((look_tB ..).trans (Option.map_id_apply ..).symm) (fun a _ _ => hF t a)
    fun _ a => hF { t with ro := (c, a) :: t.ro } a
theorem tags_sn (th : Y) (i : E2E.Id) (w : Wt) (l : List (E2E.Id × Nat)) (t : BSt L) {F G} (hF : ∀ t b, Sn nk f f' (F t b) (G (tB Z t) b) k) :
    Sn nk f f' (tagsAt th i w l t F) (tagsAt th i w l (tB Z t) G) k := by
  induction l generalizing t F G with
  | nil => exact hF t []
  | cons x l ih => unfold tagsAt; refine ro_sn t (.key (t.val x.2) (.vtag x.1 i th w)) fun t a => ?_; exact ih t fun t r => hF t _
section
variable (hf : ∀ a t k, k.made = [] → f ((bA Z a, t), k) = f' ((a, tB Z t), k)) (h : k.made = [])
include hf h
theorem ret_sn (t : BSt L) (a : BA Z.kem) : Sn nk f f' (.ret (bA Z a, t)) (.ret (a, tB Z t)) k := by
  unfold Sn; simp only [run, E_pure]; exact hf a t k h
theorem give_sn (t : BSt L) (v : Bytes) : Sn nk f f' (t.give v) ((tB Z t).give v) k :=
  ret_sn hf h { t with vals := t.vals ++ [v] } (.h t.vals.length)
theorem enc_sn (t : BSt L) (sv tk i j e) : Sn nk f f' (encOn t sv tk i j e) (encOn (tB Z t) sv tk i j e) k := by
  unfold encOn; refine ro_sn t (.key (t.val sv) (.coins tk i j e)) fun t b => ?_
  exact ret_sn hf h { t with vals := t.vals ++ [bytesOf (L.encI e (coinsOf b)).2] } (.ct (L.encI e (coinsOf b)).1 t.vals.length)
theorem box_sn (cd : Codec) (cm : Nat) (t : BSt L) (q : BQ L) : Sn nk f f' (box cd cm t q) (box cd cm (tB Z t) (tQ Z q)) k := by
  cases q <;> unfold tQ box
  case hash x => unfold Sn; simp only [run, E_bind, E_pure]; exact E_congr _ fun r => hf (.y r.1) { t with τ := r.2 } k h
  case hedge p => unfold Sn; simp only [run, E_bind]; exact E_congr _ fun r => give_sn (nk := nk) hf h { t with hedges := r.2 } _
  case ek p =>
    unfold Sn; simp only [run, E_bind, kT_ek, kT_dec, ks_ek]
    refine with_eq h p fun k x h => ?_
    rw [E_pure, E_pure]; exact ret_sn (nk := nk) hf h t (.ek x.1)
  case dec p ct =>
    unfold Sn; simp only [run, E_bind, kT_ek, kT_dec, ks_ek]
    rw [ks_dec nk k p h]
    refine with_eq h p fun k x h => ?_
    rw [E_pure, E_pure]; exact give_sn (nk := nk) hf h t _
  case enc sv tk i j p =>
    unfold Sn; simp only [run, E_bind, kT_ek, kT_dec, ks_ek]
    refine with_eq h p fun k x h => ?_
    rw [E_pure, E_pure]
    have e : look (tB Z t).ro (.key ((tB Z t).val sv) (.coins tk i j x.1)) = _ := look_tB t (.key (t.val sv) (.coins tk i j x.1))
    dsimp only
    rw [e, show (tB Z t).cnt p = t.cnt p from rfl]
    split
    · exact enc_sn (nk := nk) hf h ..
    · split
      · rw [E_run_fail, E_run_fail]
      · exact enc_sn (nk := nk) hf h { t with cnt := E2E.upd t.cnt p (t.cnt p + 1) } ..
  case ro c => refine ro_sn t c fun t b => ?_; exact ret_sn hf h t (.big b)
  case derive x c => simp only [len_tK]; refine ro_sn t (.key (t.val x) c) fun t _ => ?_; exact give_sn hf h ..
  case encTo => exact enc_sn hf h ..
  case pair a b i j cx lo hi =>
    refine ro_sn t (.key (t.val a) (.pair i j cx lo hi)) fun t _ => ?_
    refine ro_sn t (.key (t.val b) (.pair j i cx lo hi)) fun t _ => ?_
    exact give_sn hf h ..
  case eval x c => refine ro_sn t (.key (t.val x) c) fun t b => ?_; exact ret_sn hf h t (.big b)
  case check x c n tag => refine ro_sn t (.key (t.val x) c) fun t b => ?_; exact ret_sn hf h t (.bit _)
  case vkey th i w l => refine tags_sn th i w l t fun t _ => ?_; exact give_sn hf h ..
  case «seal» sk th i w m hs => refine ro_sn t (.key (t.val sk) (.stream th i w)) fun t b => ?_; exact ret_sn hf h t (.bytes _)
  case sum => exact ret_sn hf h t (.bit _)
  case mention => exact ret_sn hf h t (.bit _)
  case tell => exact ret_sn hf h t (.bytes _)
end
theorem run_nat (cd : Codec) (nk cm : Nat) {α : Type} (T : AP L α) (g : α → Rat) (t : BSt L) (k : KT Z) (h : k.made = []) :
    (T.run (boxRS Z cd nk cm) (t, k)).E (fun r => g r.1) = ((tA Z T).run (stepS Z cd nk cm) (tB Z t, k)).E fun r => g r.1 := by
  induction T generalizing t k with
  | ret a => simp only [tA, run, E_pure]
  | coin d c ih => simp only [tA, run, E_bind]; exact E_congr _ fun b => ih b t k h
  | ask q c ih =>
    rw [tA, run, run, E_bind, E_bind]
    cases q with
    | q x =>
      rw [tQA, rs_q, st_q, E_map, E_map, E_map]
      refine box_sn (fun a t k h => ?_) h cd cm t x
      exact ih _ t k h
    | adv x =>
      rw [tQA, rs_adv, st_adv, E_map, E_map]
      exact lazy_pair (φ := id) (fun _ => rfl) ((look_tB ..).trans (Option.map_id_apply ..).symm)
        (fun a _ _ => ih _ { t with vals := t.vals ++ [[]] } k h) fun _ a => ih _ { t with ro := (x, a) :: t.ro, vals := t.vals ++ [[]] } k h
    | corruption p =>
      rw [tQA, rs_corruption, st_corruption]
      refine with_eq h p fun k x h => ?_
      rw [E_map, E_map]
      exact E_congr _ fun r => ih _ { t with hedges := r.2 } k h
theorem out_nat (cd : Codec) (nk cm : Nat) {α : Type} (T : AP L α) (g : α → Rat) :
    (T.run (boxRS Z cd nk cm) ({}, {})).E (fun r => g r.1) = ((tA Z T).out (boxRA Z.kem cd nk cm)).E g := by
  refine (run_nat cd nk cm T g {} {} rfl).trans (Eq.symm ?_)
  rw [out, E_map, E_bind]
  exact E_pure ..
end Threshold.Moulin.Sd
