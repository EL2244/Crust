import Model.PB.TrAct
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g g1 : G2}

theorem vec_sec (a : Sec) (m : Nat) : a.vec.sec.p m = (if m < 3968 then a.p m else 0) ∧
    a.vec.sec.q m = if m < 1792 then a.q m else 0 := ⟨tab_getD _ _, tab_getD _ _⟩
theorem stored_r (o : Sec) (d : Vec) (m : Nat) :
    (stored .reshare o d).sec.p m = (if m < 3968 then o.p m + d.p.getD m 0 else 0) ∧
    (stored .reshare o d).sec.q m = if m < 1792 then o.q m + d.q.getD m 0 else 0 := by
  have e : stored .reshare o d = ⟨tab 3968 fun n => o.p n + d.p.getD n 0, tab 1792 fun n => o.q n + d.q.getD n 0⟩ := by
    unfold stored; rw [if_neg (by decide)]
  rw [e]; exact ⟨tab_getD _ _, tab_getD _ _⟩
theorem zkey_fit {R : Par} (hR : R.Ok) {t : RunSt} {ka : Sec} (fk : FitS R.f (R.hon R.S) (Par.keyAt t) ka) (z : ∀ m, ka.p m = 0) :
    (∀ m, (R.kappa t).p m = 0) ∧ FitS R.f (R.hon R.S) (fun j => (zkey R t j).sec) .zero := by
  have kp : ∀ m, (R.kappa t).p m = if m < 3968 then ka.p m else 0 := fun m => by
    rw [Par.kappa, (vec_sec _ m).1, (fk.1 m).eq_interp (hon_distP hR) (hon_len hR)]; rfl
  have kq : ∀ m, (R.kappa t).q m = if m < 1792 then ka.q m else 0 := fun m => by
    rw [Par.kappa, (vec_sec _ m).2, (fk.2 m).eq_interp (hon_distQ hR) (hon_len hR)]; rfl
  have fl := fitS_at hR.S_cor (R.hon R.S) (R.kappa t)
  refine ⟨fun m => by rw [kp]; split; exact z m; rfl, fun m => ?_, fun m => ?_⟩
  · by_cases c : m < 3968
    · have := (fk.1 m).sub (fl.1 m)
      rw [kp, if_pos c, show ka.p m - ka.p m = Sec.zero.p m by show _ = 0; grind] at this
      exact this.congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).1, if_pos c]; rfl
    · exact (Fit.const _ _ _ 0).congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).1, if_neg c]
  · by_cases c : m < 1792
    · have := (fk.2 m).sub (fl.2 m)
      rw [kq, if_pos c, show ka.q m - ka.q m = Sec.zero.q m by show _ = 0; grind] at this
      exact this.congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).2, if_pos c]; rfl
    · exact (Fit.const _ _ _ 0).congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).2, if_neg c]
theorem stored_kappa (R : Par) (t : RunSt) (o : Sec) (d : Vec) (C : List Id) (i : Id) :
    (stored .reshare (o.add ((R.kappa t).at C i)) d).sec = (stored .reshare o d).sec.add ((R.kappa t).at C i) := by
  refine Sec.ext' (fun m => ?_) fun m => ?_
  · show _ = _ + (R.kappa t).p m * _
    rw [(stored_r _ d m).1, (stored_r _ d m).1]
    split
    · show o.p m + (R.kappa t).p m * _ + _ = _; grind
    · rename_i c; rw [Par.kappa, (vec_sec _ m).1, if_neg c]; grind
  · show _ = _ + (R.kappa t).q m * _
    rw [(stored_r _ d m).2, (stored_r _ d m).2]
    split
    · show o.q m + (R.kappa t).q m * _ + _ = _; grind
    · rename_i c; rw [Par.kappa, (vec_sec _ m).2, if_neg c]; grind

theorem vis_r (hI : Inv E cap k j (h, g)) (hV : Vis E k h g1) {q} {n : Nat} {x R ω t fx} (A : Acts g g1 q n x)
    (r : g1.s.runs[n]? = some (R, ω, t, fx)) (c : R.kind = .reshare) {y} (sy : (R.stepR ω t x).Supp y) :
    Vis E k ((q, (keep g1.s n (Par.actor x) R ω (y.1, y.2, fx)).1) :: h)
      { g1 with s := (keep g1.s n (Par.actor x) R ω (y.1, y.2, fx)).2 } := by
  have hB := hI.1
  have rg := A.runs ▸ r
  have ok := hB.eng n R ω t fx rg
  have hR := ok_of_run hB rg
  obtain rfl := (hB.fix n R ω t fx rg).1 c
  have hN : ∀ {i cs}, h.Passed n i cs → i ∈ R.hon R.N := fun p => by have := passed_hon hB rg p; rwa [if_pos c] at this
  have stab : (∀ i ∈ R.hon R.places, (t.join i).isSome ∧ t.tr i ≠ []) → R.kappa (nextR R ω t x) = R.kappa t ∧
      ∀ i ∈ R.hon R.N, famR R ω (nextR R ω t x) i = famR R ω t i := fun all => by
    have e := kappa_nextR (ω := ω) (x := x) fun i hi => (all i (hon_S_places hi)).1
    exact ⟨e, fun i hi => by unfold famR; rw [e, outAt_nextR c ok (all i (hon_N_places hi))]⟩
  have old : n ∈ g1.s.lin → RS h g1 n R ω (nextR R ω t x) := fun hn i cs p => by
    obtain ⟨b1, b2, b3⟩ := hV.rs n hn R ω t none r c i cs p
    obtain ⟨s1, s2⟩ := stab (passed_all hB rg p)
    exact ⟨by rw [s2 i (hN p), b1], by rw [s1]; exact b2, by rw [s1]; exact FitS.congr b3 fun i' hi' => by rw [s2 i' hi']⟩
  obtain ⟨y2, sy⟩ := stepR_supp sy
  rcases sy with ⟨np, y1⟩ | ⟨o, cs, f, e, y1, gd⟩
  · rw [keep_np _ _ _ _ _ (y := (y.1, y.2, none)) (y1 ▸ np)]
    refine vis_set hV (t' := y.2) (fx' := none) r rfl (fun _ a _ => a) hV.ka (fun _ a => a) (fun _ => rfl)
      (fun _ _ _ _ f => List.mem_cons_of_mem _ f) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun m i cs _ p => passed_np (y1 ▸ np) p) (fun m hm i p k' d s => ⟨hm, A.stored s⟩) (fun _ _ e => by cases e) fun hn _ => ?_
    rw [y2]
    exact fun i cs p => old hn i cs (passed_np (y1 ▸ np) p)
  · obtain ⟨i, y0, J, rfl, j1, j2, t1, -, -, c1, o1, -⟩ := step_pass e
    obtain ⟨rfl, rfl⟩ := A.rep i y0 rfl
    have all : ∀ i' ∈ R.hon R.places, (t.join i').isSome ∧ t.tr i' ≠ [] := fun i' hi' => by
      have := pass_all ((engOk_rekey (zkey R t)).2 ok) ⟨o, cs, f, e⟩ i' hi'
      rwa [rekey_isSome] at this
    obtain ⟨s1, s2⟩ := stab all
    rw [keep_pass _ _ _ _ _ (y := (y.1, y.2, none)) y1]
    refine vis_set hV (t' := y.2) (fx' := none) r rfl (fun _ a _ => a) hV.ka (fun _ a => a) (fun _ => rfl)
      (fun _ _ _ _ f => List.mem_cons_of_mem _ f) (fun m e => ⟨upd2_run _ _ _ _ e, rfl, rfl, rfl, rfl, rfl⟩)
      (fun m i' cs' e p => (passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)
      (fun m hm i p k' d s => ⟨hm, A.stored s⟩) (fun _ _ e => by cases e) fun hn _ => ?_
    rw [y2]
    have raw : R.outAt ω (nextR R ω t (.reply i y0)) [] = R.outAt ω (rawR R ω t (.reply i y0)).2 cs := by
      unfold nextR; rw [outAt_rekey, outAt_reshare c [] cs]
    have me : o.add ((R.kappa t).at R.cNew i) = famR R ω (nextR R ω t (.reply i y0)) i := by
      unfold famR
      have t2 : (rawR R ω t (.reply i y0)).2.tr i = (Par.rekey t (zkey R t)).tr i ++ [y0] := by unfold rawR; rw [t1, upd_self]
      have e0 : (rawR R ω t (.reply i y0)).2.join i = some J := by unfold rawR; rw [j2, j1]
      have : R.out (view R.C ω i J) i ((rawR R ω t (.reply i y0)).2.tr i) =
          R.outAt ω (rawR R ω t (.reply i y0)).2 (((rawR R ω t (.reply i y0)).2.tr i).map (·.com)) i := by
        unfold Par.out Par.outAt; rw [viewAt_some e0]; simp only [c]
      rw [s1, raw, o1, ← t2, this, outAt_reshare c _ cs]
    intro i' cs' p
    have out : upd2 g1.s.v.out n i (o.add ((R.kappa t).at R.cNew i)) n i' = famR R ω (nextR R ω t (.reply i y0)) i' := by
      by_cases e : i' = i
      · rw [e, upd2_self, me]
      · rw [upd2_ne _ _ fun c => e c.2]
        exact (old hn i' cs' ((passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)).1
    refine ⟨out, ?_⟩
    rcases passed_cons.1 p with ⟨_, _, _, -, e'⟩ | p
    · cases e'
      obtain ⟨ka, fk, z⟩ := key_fit hI hn (par_of_run hB rg) fun i' hi' =>
        (hB.join n R ω t _ rg i').1.1 (all i' (hon_S_places hi')).1
      obtain ⟨z1, z2⟩ := zkey_fit hR (t := t) (FitS.congr fk fun i' hi' => by
        obtain ⟨J', e'⟩ := Option.isSome_iff_exists.1 (all i' (hon_S_places hi')).1
        unfold Par.keyAt; rw [e', ← (hB.join n R ω t _ rg i').2 J' e']; rfl) z
      rw [s1]
      refine ⟨z1, ?_⟩
      have := FitS.add (gd z2) (fitS_at (hR.N_ok c).2.2.2.2 (R.hon R.N) (R.kappa t))
      rw [show Sec.zero.add (R.kappa t) = R.kappa t from Sec.ext' (fun m => by show 0 + _ = _; grind)
        fun m => by show 0 + _ = _; grind] at this
      exact FitS.congr this fun i' _ => by unfold famR; rw [s1, raw, stored_kappa]
    · exact (old hn i' cs' p).2

end E2E.PB.Tr
