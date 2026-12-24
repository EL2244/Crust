import Model.AX.Fair4
import Model.AX.FairH
namespace E2E.AX.F
open MM Classical Skel E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {X : Cx} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K} {cap : Caps} {E : Env}

theorem admit_spec (w : WInv m U h s) {p hd name} (hp : p.2.val < (U.com p.1).N) (A : RAdmit U s p hd name) :
    SK.F.Shape U p hd (placeOf p hd) ∧ ∀ j ∈ (U.par hd).places, j ≠ placeOf p hd → j ∉ keyPlaces (U.par hd) (placeOf p hd) →
      Kd m h ((((if hd.kind = .keygen then none else rloads s p hd name).map (·.pk)).getD fun _ => 0) j) .pair := by
  obtain ⟨a1, a2, ⟨a3, -, -⟩, a4⟩ := A
  have load : (rloads s p hd name).isSome → hd.kind ≠ .keygen → placeOf p hd = oldId p.2 → ∀ j ∈ hd.S.map oldId, j ≠ placeOf p hd →
      Kd m h ((((if hd.kind = .keygen then none else rloads s p hd name).map (·.pk)).getD fun _ => 0) j) .pair := by
    intro l nk e j hj ne
    obtain ⟨l1, _, d, l2, l3⟩ := loads_spec l
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    rw [e] at ne
    rw [if_neg nk, l3]
    exact w.disk p d l2 j' (mem_parties (l1 ▸ a2 j' hj')) fun x => ne (x ▸ rfl)
  have inS : (rloads s p hd name).isSome → oldId p.2 ∈ hd.S.map oldId := fun l => List.mem_map_of_mem (loads_spec l).2.1
  have ks : hd.kind = .keygen ∨ hd.kind = .batch ∨ hd.kind = .reshare := by cases hd.kind <;> simp
  rcases ks with k | k | k <;> rw [k] at a4
  · have e : placeOf p hd = oldId p.2 := place_old fun x => by rw [k] at x; cases x.1
    have nb : hd.kind ≠ .batch := by rw [k]; exact fun x => nomatch x
    have nr : hd.kind ≠ .reshare := by rw [k]; exact fun x => nomatch x
    refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.2.2.1; omega, fun x => absurd x nb,
      e ▸ places_old U nr ▸ List.mem_map_of_mem ?_, fun _ => ⟨a4.1, a4.2.1, e⟩, fun x => absurd x nr⟩, fun j hj ne c => absurd ?_ c⟩
    · rw [a4.2.1, ← a4.1]; exact mem_parties hp
    · unfold keyPlaces; rw [show (U.par hd).kind = .keygen from k]
      rw [places_old U nr, ← S_eq U nb] at hj
      exact List.mem_filter.2 ⟨hj, decide_eq_true ne⟩
  · have e : placeOf p hd = oldId p.2 := place_old fun x => by rw [k] at x; cases x.1
    have nr : hd.kind ≠ .reshare := by rw [k]; exact fun x => nomatch x
    refine ⟨⟨sorted_len a1, ?_, a1, ?_, fun _ => a4.2.1, e ▸ places_old U nr ▸ inS a4.1, fun x => (by rw [k] at x; cases x),
      fun x => absurd x nr⟩, fun j hj ne _ => ?_⟩
    · unfold Head.W; split
      · next c => have := (a4.2.2.2 c.2).2.2; rw [List.length_take]; omega
      · exact a3
    · have := a4.2.1; omega
    · exact load a4.1 (by rw [k]; exact fun x => nomatch x) e j (places_old U nr ▸ hj) ne
  · have nb : hd.kind ≠ .batch := by rw [k]; exact fun x => nomatch x
    by_cases c : p.1 = hd.newDesc
    · have e : placeOf p hd = newId p.2 := place_new ⟨k, c⟩
      refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.1; omega, fun x => absurd x nb, e ▸ N_sub _ ?_,
        fun x => (by rw [k] at x; cases x), fun _ _ => ⟨c, e⟩⟩, fun j hj ne z => absurd ?_ z⟩
      · rw [show (U.par hd).N = _ from if_pos k, ← c]; exact List.mem_map_of_mem (mem_parties hp)
      · unfold keyPlaces; rw [show (U.par hd).kind = .reshare from k]
        show j ∈ (ite _ _ _ : List Id)
        rw [if_neg (e ▸ new_not_old p.2)]
        exact List.mem_filter.2 ⟨hj, decide_eq_true ne⟩
    · have e : placeOf p hd = oldId p.2 := place_old fun x => c x.2
      have l : (rloads s p hd name).isSome := a4.2.2.resolve_right fun x => c x.1
      have iS : oldId p.2 ∈ (U.par hd).S := S_eq U nb ▸ inS l
      refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.1; omega, fun x => absurd x nb, e ▸ S_sub _ iS,
        fun x => (by rw [k] at x; cases x), fun _ x => absurd (e ▸ iS) x⟩, fun j hj ne z => ?_⟩
      refine load l (by rw [k]; exact fun x => nomatch x) e j (S_old U hd ((List.mem_append.1 hj).resolve_right fun x => z ?_)) ne
      unfold keyPlaces; rw [show (U.par hd).kind = .reshare from k]
      show j ∈ (ite _ _ _ : List Id)
      rw [if_pos (e ▸ iS)]; exact x

theorem admit_at {p hd name} (A : RAdmit U s p hd name) : p = partyAt hd (placeOf p hd) := by
  have old : p.1 = hd.desc → p = partyAt hd (oldId p.2) := fun e => by
    unfold partyAt; rw [dif_pos (show (oldId p.2).val < 128 from p.2.isLt)]; exact Prod.ext e rfl
  by_cases c : hd.kind = .reshare ∧ p.1 = hd.newDesc
  · rw [place_new c]; unfold partyAt
    rw [dif_neg (by simp [newId])]; exact Prod.ext c.2 (Fin.ext (by simp [newId]))
  · rw [place_old c]; refine old ?_
    have a4 := A.2.2.2
    have ks : hd.kind = .keygen ∨ hd.kind = .batch ∨ hd.kind = .reshare := by cases hd.kind <;> simp
    rcases ks with k | k | k <;> rw [k] at a4
    · exact a4.1
    · exact (loads_spec a4.1).1
    · exact (loads_spec (a4.2.2.resolve_right fun x => c ⟨k, x.1⟩)).1
theorem low_kg {p hd i j} (sh : SK.F.Shape U p hd i) (hj : j ∈ keyPlaces (U.par hd) i) (k : hd.kind = .keygen) : i.val < 128 ∧ j.val < 128 := by
  unfold keyPlaces at hj; rw [show (U.par hd).kind = .keygen from k] at hj
  obtain ⟨a, _, e⟩ := List.mem_map.1 (S_old U hd (List.mem_filter.1 hj).1)
  exact ⟨(sh.kg k).2.2 ▸ p.2.isLt, e ▸ a.isLt⟩
theorem ok_hello (w : WInv m U h s) {p hd name per seed} (hp : p.2.val < (U.com p.1).N) (A : RAdmit U s p hd name) (hV : X.V = U)
    (u : p ∉ X.gone) (ky : ∀ j ∈ keyPlaces (U.par hd) (placeOf p hd), (U.par hd).C j = false → partyAt hd j ∈ X.met) :
    OK cd X U m md (rhello U s p hd name per seed) h 510 0 1000 := by
  subst hV
  obtain ⟨sh, pk⟩ := admit_spec w hp A
  unfold rhello
  refine (fb_getEk p).bind fun h1 ek e1 _ => FB.bind (e := 0) (c := 0) (g := 1) (fb_getH (q := .hedge p) fun _ => u)
    fun h2 h0 e2 H => (fb_tree (d := 1) (H.1.kd rfl) rfl (fun hm => ⟨[], by unfold chain; rw [H.1 hm]⟩) u).bind fun h4 dr e4 D =>
      (fb_tree D.1 rfl D.2 u).bind fun h6 sv e6 V => ?_
  refine FB.bind (FB.each (Q := fun (j : Id) h' (y : Id × K.CT × Nat) => y.1 = j ∧ Kd m h' y.2.2 .out ∧ Sent h' sv (hd, name) (placeOf p hd) y)
    (L := 255) (e := 2) (c := 0) (g := 1) (fun _ _ _ _ a e => ⟨a.1, a.2.1.ext e, a.2.2.ext e⟩)
    sh.keyPlaces.1 fun h7 e7 j hj => ?_) fun h7 cts e7 T => ?_
  · have kc := V.1.ext e7
    have ru := fun hm => (V.2.ext e7).up u hm
    refine FB.map (p := fun (h' : BH K) (r : K.CT × Nat) => Kd m h' r.2 .out ∧ Sent h' sv (hd, name) (placeOf p hd) (j, r))
      (fb_ite (fun c => ?_) fun c => ?_)
      fun _ _ _ z => ⟨rfl, z⟩
    · split
      · next e he =>
        exact ((fb_getCt (q := .encTo sv (hd, name) _ j e) fun hm => ⟨kc hm, w.eks _ e he, c, ru hm⟩).imp
          fun _ _ _ z => ⟨z.1.kd rfl, .inr ⟨_, z.2⟩⟩).mono fun _ => ⟨by cases md <;> simp [ke], Nat.le_refl _, Nat.le_refl _⟩
      · exact FB.fail
    · have c := Bool.eq_false_iff.2 c
      exact ((fb_getCt (q := .enc sv (hd, name) _ j _) fun hm => ⟨kc hm, ⟨c, rfl, ky j hj c⟩, ru hm⟩).imp
        fun _ _ _ z => ⟨z.1.kd rfl, .inl ⟨_, z.2⟩⟩).mono fun _ => ⟨by cases md <;> simp [ke], Nat.le_refl _, Nat.le_refl _⟩
  refine FB.mono (e := 0) (c := 0) (g := 1) (FB.map (fb_getBig (q := .eval dr (.nonce ek per)) fun hm =>
    ⟨⟨(D.1.ext e6).ext e7 hm, nofun⟩, fun _ => ((D.2.ext e6).ext e7).up u hm⟩) fun h8 _ e8 _ => ?_) fun _ => by omega
  have x := ((((e1.trans e2).trans e4).trans e6).trans e7).trans e8
  refine ⟨fun Z hX => ?_, (w.ext x).disk, w.eks⟩
  rcases List.mem_append.1 hX with y | y
  · exact (w.ext x).procs Z y
  · rw [List.mem_singleton.1 y]
    refine ⟨sh, ⟨T.1 ▸ sh.keyPlaces.1, fun c hc => ?_, fun j hj => ?_⟩, fun c hc => ?_, (V.1.ext e7).ext e8,
      fun j hj ne z => (pk j hj ne (z.resolve_left Bool.false_ne_true)).ext x, fun z => (nomatch z), fun z => (nomatch z), .inr rfl,
      ⟨Nat.zero_le _, fun _ z => nomatch z⟩, ⟨Nat.zero_le _, fun _ z => (nomatch z), fun z => nomatch z⟩, 
      ⟨rfl, fun _ z => (nomatch z), fun z => absurd rfl z⟩, fun _ z => (nomatch z), admit_at A, (V.2.ext e7).ext e8, fun c hc => ?_⟩
    · obtain ⟨j, hj, z⟩ := T.2.1 c hc; exact z.1 ▸ sh.keyPlaces.2 j hj
    · obtain ⟨c, hc, z⟩ := T.2.2 j hj; exact ⟨c, hc, z.1⟩
    · obtain ⟨j, _, z⟩ := T.2.1 c hc; exact ⟨z.2.1.ext e8, (z.2.2.ext e8).elim (fun ⟨_, y⟩ => ⟨_, y⟩) fun ⟨_, y⟩ => ⟨_, y⟩⟩
    · obtain ⟨j, hj, z⟩ := T.2.1 c hc; exact ⟨fun k => z.1 ▸ low_kg sh hj k, z.2.2.ext e8⟩

/-- The party that acts is not corrupted, the command is no call of the oracle, and a task runs on the claimed parties. -/
def May (X : Cx) (U : Setup) (s : RWorld K) (q : RCmd K) : Prop :=
  (∀ p, partySlot s q = some p → p ∉ X.gone) ∧ (∀ c, q ≠ .ro c) ∧ ∀ p hd name per seed, q = .task p hd name per seed → X.V = U ∧ Keyed U X.met p hd
theorem ok_step (np : Nat) (named : Bool) (w : WInv m U h s) (q : RCmd K) (y : May X U s q) :
    OK cd X U m md (rstep U cap E np named s q) h (510 * q.isMsg) (256 * q.isMsg) (32768 * q.isMsg) := by
  have st : ∀ {n : Nat} {P : RProc K}, s.procs[n]? = some P → partySlot s q = (s.procs[n]?).map (·.p) → P.p ∉ X.gone := fun e z => y.1 _ (by rw [z, e]; rfl)
  have gp : ∀ {n P}, s.procs[n]? = some P → PInv m U h P := fun e => w.procs _ (List.mem_of_getElem? e)
  have lv : ∀ {n P rid}, s.procs[n]? = some P → P.rid = some rid → Live m U h s P := fun e r => ⟨w, gp e, by rw [r]; rfl⟩
  have up : ∀ {T : RP K} {e c g}, OK cd X U m md T h e c g → e ≤ 510 ∧ c ≤ 256 ∧ g ≤ 32768 →
      OK cd X U m md T h (510 * 1) (256 * 1) (32768 * 1) := fun a z => a.mono fun _ => by omega
  cases q with
  | hash x => exact FB.mono (e := 0) (c := 0) (g := 0) ((fb_getY (q := .hash x) fun _ => trivial).map fun _ _ e _ => w.ext e) fun _ => by omega
  | ro x => exact absurd rfl (y.2.1 x)
  | ek p => exact up ((fb_getEk p).map fun _ _ e _ => w.ext e) (by omega)
  | setEk p e =>
    show WInv m U h (ite _ _ _)
    split
    · next c =>
      refine ⟨w.procs, w.disk, fun p' e' x => ?_⟩
      by_cases z : p' = p
      · exact Option.some.inj ((if_pos z).symm.trans x) ▸ c.1
      · exact w.eks p' e' ((if_neg z).symm.trans x)
    · exact w
  | okRun p a => exact w.keep rfl rfl rfl
  | approve p a => exact fb_ite (fun _ => w) fun _ => w.keep rfl rfl rfl
  | withdraw p a => exact w.keep rfl rfl rfl
  | task p hd name per seed =>
    refine fb_ite (fun _ => w) fun c => fb_ite (fun _ => FB.fail) fun _ => ?_
    have c := Classical.not_not.1 c
    obtain ⟨v, -, ky⟩ := y.2.2 _ _ _ _ _ rfl
    have ky : ∀ j ∈ keyPlaces (U.par hd) (placeOf p hd), (U.par hd).C j = false → partyAt hd j ∈ X.met := by
      simpa only [placeOf, decide_eq_true_eq] using ky
    refine fb_ite (fun _ => up (ok_hello w c.1 c.2.2.1 v (y.1 _ rfl) ky) (by omega)) fun _ => ?_
    split
    · exact up (ok_hello (by exact w.keep rfl rfl rfl) c.1 (by exact c.2.2.1) v (y.1 _ rfl) ky) (by omega)
    · exact w
  | drop n =>
    simp only [rstep]; split
    · next P e => refine w.put ?_ rfl rfl rfl; exact (gp e).same same (.inl rfl)
    · exact w
  | copy n =>
    simp only [rstep]; split
    · next P e =>
      refine fb_ite (fun _ => FB.fail) fun _ => ⟨fun Z x => ?_, w.disk, w.eks⟩
      rcases List.mem_append.1 x with y | y
      · exact w.procs Z y
      · exact List.mem_singleton.1 y ▸ gp e
    · exact w
  | first n ns cts rc =>
    simp only [rstep]; split
    · next P e => exact fb_ite (fun _ => w) fun _ => up (ok_first w (gp e) (st e rfl)) (by omega)
    · exact w
  | fin n =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ => exact up (ok_fin (lv e r)) (by omega)
      · exact w
    · exact w
  | handed n tags =>
    simp only [rstep]; split
    · next P e => exact fb_ite (fun _ => w) fun _ => up (ok_handed w (gp e)) (by omega)
    · exact w
  | reply n x sum rc =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ => exact up (ok_run (lv e r) (st e rfl)) (by omega)
      · next r _ =>
        split
        · next k => exact up (ok_keygen (lv e r) k) (by omega)
        · exact up (ok_batch (lv e r)) (by omega)
        · exact up (ok_last (lv e r)) (by omega)
      · exact w
    · exact w
  | request n ms I M =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ _ => exact up (ok_begin (lv e r)) (by omega)
      · exact w
    · exact w
  | «unseal» n t tags => exact ok_inPhase w fun _ _ _ _ _ a _ => up (ok_unseal a) (by omega)
  | phase n t x sum lk => exact ok_inPhase w fun _ _ _ _ _ a hφ => up (ok_online a hφ) (by omega)
  | check n t j ys => exact ok_inPhase w fun _ _ _ _ _ a _ => up (ok_check a) (by omega)
  | free n t j b x => exact ok_inPhase w fun _ _ _ _ _ a hφ => ok_free a hφ
  | hear p name x => exact up ((fb_hear w).map fun _ _ e _ => w.ext e) (by omega)
theorem WInv.wake (w : WInv m U h s) (q : RCmd K) : WInv m U h (s.wake q) := by
  cases q <;> exact w.keep rfl rfl rfl
theorem ok_ctrl (np : Nat) (named : Bool) (w : WInv m U h s) (q : RCmd K) (y : May X U s q) :
    OK cd X U m md (rctrl U cap E np named s q) h (510 * q.isMsg) (256 * q.isMsg) (32768 * q.isMsg) :=
  ok_step np named (w.wake q) q ⟨fun p e => y.1 p (by cases q <;> exact e), y.2⟩
theorem fb_onlyH {α : Type} {T : BP K α} (H : Prog.Budget BQ.isCall T 0) : FB cd X m md (fun _ _ => True) T h 0 0 0 := by
  induction T generalizing h with
  | ret x => trivial
  | ask q k ih =>
    have a := H.1
    cases q <;> first | (exact (Nat.not_succ_le_zero _ a).elim) | skip
    exact ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun x _ =>
      FB.mono (ih x (H.2 x)) fun _ => by omega⟩
  | coin d k ih => exact fun b x => ih b (H b x)

end E2E.AX.F
