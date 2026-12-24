import MoulinUnaided.Proof.Box.WaveBox
import MoulinUnaided.Proof.Box.WaveStep
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
variable {G : Setup} {O : Table} {D : Duo G} {c : ℕ} {a : Request G} {P : Finset (Party G)} {key : StoredShare}

theorem wave_alike {D' : Duo G} (hb : Alike D D') (ht : D'.1.told = D.1.told) (n : Noises G) (r u v) (b : Request G) :
    (D'.known O n r u).wave v b = Known.wave { D.known O n r u with note := D'.1.notes r } v b :=
  wave_agree (hb _).1 fun i _ => ⟨rfl, (hb _).1, congrArg (·.d) (congrFun ht r), (hb _).2.2 r i, rfl, rfl, rfl, rfl⟩
def noted (K : Known) (o : Tn → Option Note) : Known := { K with note := fun i => (o i).getD (K.note i) }
theorem couples_aimed {U : Type} [Fintype U] [Nonempty U] (f : D.Facts O) (h : Led D c a P key) {φ : Tn → Moves U}
    (hφ : ∀ i, Carries (φ i) 0) (out : ∀ i ∉ a.took, φ i = keep) (shows : (unpadAt a (D.1.s.Tagged P a.run ·)).isSome)
    {b : (Tn → U) → Request G} {nt : (Tn → U) → Tn → Option Note} {l} (hr : ∀ w, (b w).run = a.run)
    (hj : ∀ w, (b w).party = a.party)
    (aim : onBox G O (D.1.aim (.batch P key) c a) D.2 = (unif (Tn → U)).map fun w => (D.1.note c (b w) (nt w), l))
    (alike : ∀ m, Alike D (m, l)) (within : ∀ w, ∀ i ∉ a.took, nt w i = none) {o : (Tn → U) → Outcome G}
    (ho : ∀ w, unpadAt (b w) (D.1.s.Tagged P a.run ·) = some (o w))
    (step : ∀ n w, let K := D.known O n a.run (.batch P key); let v := nth n a.run
      unpadAt (K.wave v a) (D.1.s.Tagged P a.run ·) =
        some (lift (noted K (nt (drawn φ v w))) (v.setTry (moved φ v w)) (o (drawn φ v w)))) : Couples O D (.unpad c) := by
  refine couples_moved (f.run_lt h.run) hφ (by simp) (S := fun w => (some (o w).1,
    Duo.set (D.1.note c (b w) (nt w), l) (reset D.1.s c (o w).2.1 (logged D.1.s (o w))))) ?_ fun n w => ?_
  · rw [both_then O (p := D.1.aim (.batch P key) c a) (by
      simp only [Sim.judged, h.led, unpad_eq, Option.isSome_map]; exact if_pos shows), aim]
    refine ext_mean fun F => ?_
    simp only [mean_bind, mean_map]
    refine mean_congr _ fun w _ => ?_
    rw [answer_unpad O (s := (D.1.note c (b w) (nt w)).s) (a := b w) (u := .batch P key)
      (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.wave).1) (hr w ▸ h.run), hr, mean_pure]
    refine congrArg F ((congrArg (fun x => ((settle _ c x).1, Duo.set _ (settle _ c x).2)) (ho w)).trans ?_)
    exact congrArg (fun x => (some (o w).1, Duo.set (D.1.note c (b w) (nt w), l)
      { D.1.s with requests := x, tags := logged D.1.s (o w) })) (List.set_set ..)
  · have st := stays_unpad _ _ (ho (drawn φ (nth n a.run) w))
    have notes (w r) : (D.1.note c (b w) (nt w)).notes r =
        if r = a.run then fun i => (nt w i).getD (D.1.notes r i) else D.1.notes r := by
      simp only [Sim.note, hr, update_apply]
      split_ifs with e
      exacts [e ▸ rfl, rfl]
    rw [answer_unpad O (h.plus n) h.run]
    refine congrArg PMF.pure ((congrArg (settle _ c) (step n w)).trans (congrArg (Prod.mk _) (Eq.symm ?_)))
    refine (plus_frame (D' := Duo.set (D.1.note c (b _) (nt _), l) (reset D.1.s c (o _).2.1 (logged D.1.s (o _))))
      f h rfl rfl (fun r i hi => ?_) (alike _) (st.1.trans (hr _)) (st.2.trans (hj _)) n
      fun i hi => congrArg (fun ψ : Moves U => (ψ _).1) (out i hi)).trans ?_
    · refine (congrFun (notes _ r) i).trans ?_
      split_ifs with e
      · exact congrArg (Option.getD · _) (within _ i (hi.resolve_left (not_not.2 e)))
      · rfl
    · refine congrArg (reset _ c · _) ((wave_alike (alike _) (by rfl) ..).trans ?_)
      exact congrArg (fun x => Known.wave { D.known O n a.run (.batch P key) with note := x } _ _)
        ((notes _ a.run).trans (if_pos rfl))
theorem unpad_cases (a : Request G) (T : Seen G → Prop) : (∃ x, a.out2 = some x ∧ T a.start) ∨
    (∃ L x, a.out2 = none ∧ a.out3 = some (L, x) ∧ T L) ∨ (∃ L x, a.out2 = none ∧ a.out3 = none ∧ a.out4 = some (L, x) ∧ T L) ∨
    unpadAt a T = none ∧ ∀ (K : Known) v, unpadAt (K.wave v a) T = none := by
  obtain ⟨_, _, st, _, _, _, _, _, _, _, _, _, _, _, o2, o3, o4⟩ := a
  rcases o2 with _ | o2
  · rcases o3 with _ | ⟨L, _⟩
    · rcases o4 with _ | ⟨L, _⟩
      · exact .inr (.inr (.inr ⟨rfl, fun _ _ => rfl⟩))
      · exact (Classical.em (T L)).elim (fun h => .inr (.inr (.inl ⟨_, _, rfl, rfl, rfl, h⟩)))
          fun h => .inr (.inr (.inr ⟨if_neg h, fun _ _ => if_neg h⟩))
    · exact (Classical.em (T L)).elim (fun h => .inr (.inl ⟨_, _, rfl, rfl, h⟩))
        fun h => .inr (.inr (.inr ⟨if_neg h, fun _ _ => if_neg h⟩))
  · exact (Classical.em (T st)).elim (fun h => .inl ⟨_, rfl, h⟩) fun h => .inr (.inr (.inr ⟨if_neg h, fun _ _ => if_neg h⟩))
theorem couples_hidden (h : Led D c a P key) (hid : unpadAt a (D.1.s.Tagged P a.run ·) = none)
    (e : ∀ (K : Known) v, unpadAt (K.wave v a) (D.1.s.Tagged P a.run ·) = none) :
    Couples O D (.unpad c) := couples_same fun n => by
  have e' : Sim.judged D.Valid (.unpad c) D.1 = pure (none, D.1) := by
    simp only [Sim.judged, h.led, unpad_eq, Option.isSome_map]
    exact if_neg (by rw [show unpadAt a (D.1.s.Tagged (Run.batch P key).parties a.run ·) = none from hid]; simp)
  rw [answer_unpad O (h.plus n) h.run, fixed_both, e', onBox_pure, PMF.pure_map, PMF.pure_map]
  exact congrArg (fun x => PMF.pure (settle _ c x)) (e ..)

theorem noted_agree {K : Known} {o : Tn → Option Note} (v : Noise) (i : Tn) (h : ∀ t ∈ o i, t.mw = (K.note i).mw ∧
    t.tie = (K.note i).tie ∧ t.sm = (K.note i).sm) : Agree K (noted K o) v (v.setTry v.try) i := by
  cases e : o i with
  | none => exact ⟨rfl, rfl, rfl, rfl, by simp [noted, e], by simp [noted, e], by simp [noted, e], rfl⟩
  | some t => exact ⟨rfl, rfl, rfl, rfl, by simp [noted, e, h t e], by simp [noted, e, h t e], by simp [noted, e, h t e], rfl⟩
theorem note_kept (t : Note) (W gv) : let t' : Note := { t with W := W, gv := gv }
    t'.mw = t.mw ∧ t'.tie = t.tie ∧ t'.sm = t.sm := ⟨rfl, rfl, rfl⟩
theorem try_eq {of r : ℕ} {i : Tn} {τ : Proof.Box.Attempt} (h : (D.holder of).tries.get (blockNo r i) i.2 = some τ) :
    D.try of r i = τ := by simp only [Duo.try, h, Option.getD_some]
theorem Led.room (h : Led D c a P key) (f : D.Facts O) (h2 : a.out2.isSome) :
    (D.holder key.of).tries.mus.length + #a.took ≤ G.N := by
  have has := (f.runs _ _ h.run).batch P key rfl
  have e := (f.keys _ (List.mem_of_getElem? (D.holder_at has.lt))).2.2.2.2.2.2
  have e' : #a.took ≤ D.1.s.hidden := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨a, h.mem, if_pos ⟨⟨_, h.run, h.lead⟩, h2⟩⟩)
  have := f.counts
  omega
def withDigits (z : Fin 256 → Moulin.F) (p : Fin 768 → Fp) : Fin 256 → Moulin.F := fun g => z g + elem (unflat p g)
theorem withDigits_eq (z : Fin 256 → Moulin.F) (p : Fin 768 → Fp) :
    (fun g => z g + elem fun b => p (finProdFinEquiv (g, b))) = withDigits z p :=
  funext fun g => congrArg (z g + elem ·) rfl
theorem out2_eq (K : Known) (v : Noise) {x} (h : a.out2 = some x) :
    (K.wave v a).out2 = some fun i => (x i).map (withDigits · (K.packed a.A i)) := by
  simp only [Known.wave, h, Option.map_some]; rfl
theorem couples_show2 (f : D.Facts O) (h : Led D c a P key) {x} (h2 : a.out2 = some x)
    (ht : D.1.s.Tagged P a.run a.start) : Couples O D (.unpad c) := by
  let K := D.known O 0 a.run (.batch P key)
  have w := h.waved f 0
  have has := (f.runs _ _ h.run).batch P key rfl
  let g (i : Tn) (z : Fin 256 → Moulin.F) (_ : Unit) : (Fin 256 → Moulin.F) × Note := let p := K.packed a.A i
    (withDigits z p, { K.note i with W := a.dw i + (K.note i).mw + p })
  obtain ⟨l, e, hl⟩ := onBox_onTries (G := G) (O := O) x (fun i z => (fun w => let p := pack (enc' 14 w)
      (fun g => z g + elem fun b => p (finProdFinEquiv (g, b)), { K.note i with W := a.dw i + (K.note i).mw + p })) <$>
      under key.of (.use (.commit (blockNo a.run i) i.2 a.m (a.dw i + (K.note i).mw) (shown K.row a.A (K.note i).tie))) 0)
    g (Along D key.of a.run a.took) (fun _ _ => Along.skip) (fun i l z hz hl => by
      have hi := (w.out2 x h2 i).1.1 (Option.isSome_of_mem hz)
      obtain ⟨τ, hτ, st⟩ := (w.out2 x h2 i).2 hi
      obtain ⟨l', e, hl'⟩ := hl.use (O := O) has.lt has.live hi hτ 0 fun t ht hm =>
        gives_next1 ht st (hm.trans_le (h.room f (h2 ▸ rfl))) a.m (a.dw i + (K.note i).mw) (shown K.row a.A (K.note i).tie)
      refine ⟨l', ?_, hl'⟩
      rw [onBox_map, e, PMF.pure_map, ← try_eq hτ, show (key.pk (O (.a key.rho))).A = a.A from w.A.symm]
      simp only [withDigits_eq]
      exact (PMF.map_const ..).symm) D.2 (.zero has.lt)
  refine couples_aimed f h (φ := fun _ => keep) (fun _ => carries_keep) (fun _ _ => rfl) (by simp only [unpadAt, h2, ht]; rfl)
    (b := fun u => { a with out2 := some fun i => ((x i).map (g i · (u i))).map Prod.fst })
    (nt := fun u i => ((x i).map (g i · (u i))).map Prod.snd) (fun _ => rfl) (fun _ => rfl) ?_ hl.alike (fun _ i hi => ?_)
    (o := fun u => (.digits fun i => ((x i).map (g i · (u i))).map Prod.fst, { a with out2 := none }, false))
    (fun _ => if_pos ht) fun n u => ?_
  · simp only [Sim.aim, h2]
    exact (onBox_map ..).trans ((congrArg (PMF.map _) e).trans (PMF.map_comp ..))
  · rw [Option.not_isSome_iff_eq_none.1 fun hs => hi ((w.out2 x h2 i).1.1 hs)]; rfl
  · intro K' v
    have same : Same a { a with out2 := none } := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [unpadAt, out2_eq K' v h2]
    refine (if_pos ht).trans (congrArg some (congrArg₂ (fun m b => (Msg.digits m, b, false)) (funext fun i => ?_) ?_))
    · cases x i <;> rfl
    · refine Eq.trans ?_ (wave_agree (K := K') (n := v) (by rfl) fun i _ => noted_agree v i fun t ht => ?_).symm
      · exact wave_ext rfl rfl rfl (same.tries K' v rfl rfl rfl) rfl (same.out3 K' v v rfl) (same.out4 K' v rfl rfl rfl)
      · cases hx : x i <;> simp only [hx, Option.map_some, Option.map_none, Option.mem_def, reduceCtorEq] at ht
        cases ht; exact note_kept (K.note i) _ _
theorem couples_show3 (f : D.Facts O) (h : Led D c a P key) {L x} (h2 : a.out2 = none) (h3 : a.out3 = some (L, x))
    (ht : D.1.s.Tagged P a.run L) : Couples O D (.unpad c) := by
  let K := D.known O 0 a.run (.batch P key)
  have w := h.waved f 0
  have has := (f.runs _ _ h.run).batch P key rfl
  let base (i : Tn) := (testLine ⟨(K.note i).tie, 0, 0, 0⟩ K.row ((a.picks i).getD 0) a.d.v).base
  let g (i : Tn) (z : Moulin.F) (_ : Unit) : Moulin.F × Note := (z + inF3 (K.gvOn i a) - base i, { K.note i with gv := K.gvOn i a })
  obtain ⟨l, e, hl⟩ := onBox_onTries (G := G) (O := O) x (fun i z =>
      (fun gv => (z + inF3 gv - base i, { K.note i with gv := gv })) <$>
      under key.of (.use (.test (blockNo a.run i) i.2 ((a.picks i).getD 0))) 0)
    g (Along D key.of a.run a.took) (fun _ _ => Along.skip) (fun i l z hz hl => by
      have hi := ((w.out3 _ h3 i).1 (Option.isSome_of_mem hz)).1
      obtain ⟨τ, hτ, st⟩ := (w.shown h2 i hi).2.1 (.inr ⟨_, h3, Option.isSome_of_mem hz⟩)
      obtain ⟨l', e, hl'⟩ := hl.use (O := O) has.lt has.live hi hτ 0 fun t ht _ => gives_next2 ht st ((a.picks i).getD 0)
      refine ⟨l', ?_, hl'⟩
      rw [onBox_map, e, PMF.pure_map, ← try_eq hτ, show (D.holder key.of).cls = _ from (f.runs _ _ h.run).cls]
      exact (PMF.map_const ..).symm) D.2 (.zero has.lt)
  refine couples_aimed f h (φ := fun _ => keep) (fun _ => carries_keep) (fun _ _ => rfl)
    (by simp only [unpadAt, h2, h3, ht]; rfl)
    (b := fun u => { a with out3 := (L, fun i => ((x i).map (g i · (u i))).map Prod.fst) })
    (nt := fun u i => ((x i).map (g i · (u i))).map Prod.snd) (fun _ => rfl) (fun _ => rfl) ?_ hl.alike (fun _ i hi => ?_)
    (o := fun u => (.values fun i => ((x i).map (g i · (u i))).map Prod.fst, { a with out3 := none }, false))
    (fun _ => by simp only [unpadAt, h2, ht, if_true]) fun n u => ?_
  · simp only [Sim.aim, h2, h3]
    exact (onBox_map ..).trans ((congrArg (PMF.map _) e).trans (PMF.map_comp ..))
  · rw [show x i = none from Option.not_isSome_iff_eq_none.1 fun hs => hi ((w.out3 _ h3 i).1 hs).1]; rfl
  · intro K' v
    have same : Same a { a with out3 := none } := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [unpadAt, show (K'.wave v a).out2 = none by simp only [Known.wave, h2, Option.map_none],
      show (K'.wave v a).out3 = some (L, fun i => (x i).map (· + inF3 (K.gvOn i a) - base i)) by
        simp only [Known.wave, h3, Option.map_some]; rfl]
    refine (if_pos ht).trans (congrArg some (congrArg₂ (fun m b => (Msg.values m, b, false)) (funext fun i => ?_) ?_))
    · cases x i <;> rfl
    · refine Eq.trans ?_ (wave_agree (K := K') (n := v) (by rfl) fun i _ => noted_agree v i fun t ht => ?_).symm
      · exact wave_ext rfl rfl rfl (same.tries K' v rfl rfl rfl) (by simp only [Known.wave, h2, Option.map_none]) rfl
          (same.out4 K' v rfl rfl rfl)
      · cases hx : x i <;> simp only [hx, Option.map_some, Option.map_none, Option.mem_def, reduceCtorEq] at ht
        cases ht; exact note_kept (K.note i) _ _
end MoulinUnaided.Box.Waves
