import Model.PH.Keys
import Model.PH.Mild
import Model.PH.RowsR
import Model.PH.FitR
/-! While each session is borne, a batch holds the keys of its stored share. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {α : Type} {U : Setup}

theorem mem_duos {h : Nat} {e} (m : e ∈ duos U s h) : ∃ P d, ∃ w : Fin 128, s.procs[h]? = some P ∧ d ∈ s.disk P.p ∧ some d.name = P.name ∧
    P.hd.kind = .batch ∧ w.val < (U.com P.p.1).N ∧ w ≠ P.p.2 ∧ oldId w ∈ (U.par P.hd).places ∧ oldId w ≠ P.i ∧ e = (P.pk (oldId w), d.pk (oldId w)) := by
  unfold duos at m
  split at m
  case h_2 => cases m
  next P d q =>
  obtain ⟨P', a, b⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨d', f, g⟩ := Option.map_eq_some_iff.1 b
  cases g
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
  obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
  obtain ⟨w, rfl, w1, w2⟩ := fellow j1
  have k := of_decide_eq_true j2
  have n := List.find?_some f
  exact ⟨P, d, w, a, List.mem_of_find?_eq_some f, of_decide_eq_true n, k.1, w1, w2, k.2.1, k.2.2, rfl⟩
theorem duos_len (h : Nat) : (duos U s h).length ≤ 128 := by
  unfold duos
  split
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) (by rw [List.length_map]; exact SK.F.parties_len _))
  · exact Nat.zero_le _
theorem duos_all (l : List Nat) : (l.flatMap (duos U s)).length ≤ 128 * l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := duos_len (U := U) (s := s) a; omega
theorem no_places {R : Par} (h : R.kind = .batch) (i j : Id) : j ∉ keyPlaces R i := by unfold keyPlaces; rw [h]; exact List.not_mem_nil

/-- u is the fingerprint of the key n. -/
def Marked (y : SB K) (n : KN K) (u : Bytes) : Prop := ∃ m v, DerN y n (.run (fun _ => 0) (lo 0 0) (hi 0 0)) m ∧
  ans y.1 m (.rkHash (fun _ => 0) (lo 0 0) (hi 0 0)) = some v ∧ u = v.take 64
theorem easy_mark (k : Nat) : AllQ Easy (stamp (K := K) k) := ((AllQ.getH trivial).bind fun _ => .getBig trivial).map _
theorem post_mark (so : Sound x) (k : Nat) : Post c (stamp k) x fun u y => Marked y (x.1.name k) u :=
  Post.map (P := fun v y => Marked y (x.1.name k) (v.take 64))
    (Post.bindG so (.getH trivial) (post_derive rfl nofun) fun _ _ ⟨_, e, _⟩ _ _ => (post_eval (u := .rkHash ..) trivial).mono
      fun v _ ⟨p1, _, g⟩ => ⟨_, v, e.grow g, p1, rfl⟩) fun _ _ h => h
theorem post_unlike (so : Sound x) {l : List (Nat × Nat)} (h : ∀ e ∈ l, e.1 < x.1.names.length ∧ e.2 < x.1.names.length ∧ x.1.name e.1 = x.1.name e.2) :
    Post c (unlike l) x fun v _ => v = false := by
  refine Post.map (Post.each (I := fun _ v _ => v = false) (fun e => (easy_mark _).bind fun _ => (easy_mark _).map _) (fun _ _ _ _ a _ => a)
    (Grow x) (fun _ _ => Grow.trans) l so (.refl x) fun e m y sy g => ?_) fun bs _ q => ?_
  · obtain ⟨a, b, n⟩ := h e m
    refine Post.bindG sy (easy_mark _) (post_mark sy _) fun u y1 ⟨m1, v1, a1, a2, a3⟩ g1 s1 =>
      Post.map ((post_mark s1 _).and (Post.grow (easy_mark _) s1)) fun u' y2 ⟨⟨m2, v2, b1, b2, b3⟩, g2, _⟩ => decide_eq_false (not_not_intro ?_)
    rw [(g.trans g1).name b, ← n, ← g.name a] at b1
    cases (a1.grow g2).fn b1
    cases (g2.ansv a2).symm.trans b2
    exact a3.trans b3.symm
  · refine List.any_eq_false.2 fun v hv => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hv
    have lt : n < l.length := q.1 ▸ (List.getElem?_eq_some_iff.1 hn).1
    rw [show v = false from q.2 (l[n], v) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem lt, hn⟩))]
    nofun
theorem duos_same (R : RInv c s x σ z) {h : Nat} {e} (m : e ∈ duos c.U s h) :
    e.1 < x.1.names.length ∧ e.2 < x.1.names.length ∧ x.1.name e.1 = x.1.name e.2 := by
  obtain ⟨P, d, w, hP, hd, nm, kb, w1, w2, -, -, rfl⟩ := mem_duos m
  have st := (R.procs P (List.mem_of_getElem? hP)).static
  have B := R.inv.toInv0.base
  have l := st.load
  rw [if_pos ⟨by rw [kb]; nofun, by rw [st.idx, if_neg fun e => by rw [kb] at e; exact nomatch e.1]; exact P.p.2.isLt⟩] at l
  obtain ⟨d0, a1, a2, -, -, -, a3⟩ := l
  rw [a3 _ (no_places kb _ _)]
  exact ⟨(B.keys _ d0 a1 w w1 w2).1, (B.keys _ d hd w w1 w2).1,
    (B.one _ d0 a1 d hd (Option.some.inj (a2.trans nm.symm))).2.2.2 _ w1 fun e => w2 (old_one e)⟩
theorem rplay_or (cap : Caps) (np : Nat) (pr : RWorld K → Prop) (A : RAdv K α) (ev : Env → α → RWorld K → Prop) (g : Env → α → RWorld K → BP K Bool)
    (S : Sys (BQ K) (BA K)) : rplay U cap np false pr A (fun E o s => if ev E o s then .ret true else g E o s) S ≤
      rplay U cap np false pr A (fun E o s => .ret (decide (ev E o s))) S + rplay U cap np false pr (fun E => (A E).bind .ret) g S := by
  have r : ∀ T : Prog (RCmd K) (RAns K) α, T.bind .ret = T := fun T => by
    induction T with
    | ret a => rfl
    | ask q k ih => exact congrArg _ (funext ih)
    | coin d k ih => exact congrArg _ (funext ih)
  unfold rplay rprog Dist.Pr Prog.out
  simp only [r, E_map, E_bind, E_run_bind, ← E_add]
  refine E_mono _ fun E => E_mono _ fun x => E_mono _ fun u => ?_
  have z := E_nonneg ((g E u.1.1 u.1.2).run S.step u.2) fun v => ind_nonneg (id v.1)
  by_cases a : pr u.1.2 <;> by_cases b : ev E u.1.1 u.1.2 <;>
    simp only [a, b, if_true, if_false, run, E_pure, id, decide_true, decide_false] at z ⊢ <;> simp only [ind] at * <;> grind
/-- **The keys cost nothing.** -/
theorem keys_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (hp : np ≤ 2 ^ 120) (A : RAdv K α) (ev : Env → α → RWorld K → Prop)
    (l : α → List Nat) : rplay U cap np false (Borne U) A (orUnkeyed U ev l) (boxESys K cd nk cm) ≤
      rplay U cap np false (Borne U) A (fun E o s => .ret (decide (ev E o s))) (boxESys K cd nk cm) := by
  refine Rat.le_trans (rplay_or cap np _ A ev _ _) (Rat.le_trans (Rat.add_le_add_left.2 (play_zero cd U cap np nk cm hp A _ _
    fun E o s x _ _ R => ?_)) (le_of_eq' (Rat.add_zero _)))
  simp only [En.valL, via, run, E_pure]
  split
  · rw [if_pos (show OnDisk s from fun P m k => let ⟨d, a, b, _⟩ := Ft.loaded R m k; ⟨d, a, b⟩)]
    refine E_le_const _ Rat.le_refl fun r hr => ?_
    rw [post_unlike R.inv.sound (fun e m => let ⟨_, _, a⟩ := List.mem_flatMap.1 m; duos_same R a) r hr]
    exact Rat.le_refl
  · simp only [run, E_pure]; exact Rat.le_refl
open SK.F SK.T in
theorem keys_mild (U : Setup) (ev : Env → α → RWorld K → Prop) (l : α → List Nat) : Mild U (orUnkeyed U ev l) 2 := by
  refine Mild.ite ev (mild_ret fun _ _ _ => true) (Mild.ite (fun _ _ s => OnDisk s) (fun E o s => ?_) (mild_ret fun _ _ _ => true))
  have ln : (((l o).take 128).flatMap (duos U s)).length ≤ 16384 := Nat.le_trans (duos_all _) (by rw [List.length_take]; omega)
  have fb : ∀ cd m md (h : BH K), (∀ e ∈ ((l o).take 128).flatMap (duos U s), Kd m h e.1 .pair ∧ Kd m h e.2 .pair) →
      FB cd U m md (fun _ _ => True) (unlike (((l o).take 128).flatMap (duos U s))) h 0 0 (32768 * 2) := fun cd m md h k =>
    (FB.each' (e := 0) (c := 0) (g := 4) ln fun _ g e he => ((fb_runHash ((k e he).1.ext g)).map fun _ _ _ _ => trivial).bind
      fun _ _ g' (_ : True) => ((fb_runHash (((k e he).2.ext g).ext g')).map fun _ _ _ _ => trivial).map fun _ _ _ (_ : True) => trivial).map
      fun _ _ _ _ => trivial
  refine ⟨(nt_each (fun _ => ((nt_runHash ..).map _).bind fun _ => ((nt_runHash ..).map _).map _) _).map _,
    (ne_each (fun _ => ((ne_runHash ..).map _).bind fun _ => ((ne_runHash ..).map _).map _) _).map _,
    (fb ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩ False true [] fun _ _ => ⟨nofun, nofun⟩).budgets.1,
    fun cd m md h w => fb cd m md h fun e he => ?_⟩
  obtain ⟨_, -, a⟩ := List.mem_flatMap.1 he
  obtain ⟨P, d, u, hP, hd, -, kb, w1, w2, w3, w4, rfl⟩ := mem_duos a
  exact ⟨(w.procs P (List.mem_of_getElem? hP)).pk _ w3 w4 (.inr (no_places kb _ _)),
    w.disk _ d hd u (List.mem_filter.2 ⟨List.mem_finRange u, decide_eq_true w1⟩) w2⟩
end E2E.SR
