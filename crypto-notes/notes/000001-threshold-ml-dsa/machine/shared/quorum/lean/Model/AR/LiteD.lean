import Model.AR.LiteC
namespace E2E.AR.Li
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K} {A : Party → Prop} {e : Party → Option K.EK}

abbrev Wk (A : Party → Prop) (e : Party → Option K.EK) (T : RP K) : Prop := NK A (fun r => r.2.eks = e) T 255
section
variable (he : s.eks = e)
include he
theorem w_receive {n x sum rc k} (hk : ∀ c th, Wk A e (k c th)) : Wk A e (receive U s n P x sum rc k) :=
  (z_getBig rfl).bind fun _ => Z.bind (z_ite (z_ret _) (z_getBit rfl)) fun _ => z_ite he ((z_hashP _).bind fun _ => hk _ _)
theorem w_onOk {n v k} (hk : ∀ v, Wk A e (k v)) : Wk A e (ronOk s n P v k) := by
  cases v with
  | drop => exact he
  | complain j => exact he
  | ok y => exact hk y
theorem w_echo {n th nm sent len x k} (hk : ∀ v, Wk A e (k v)) : Wk A e (echoIn U s n P th nm sent len x k) :=
  (z_checks ..).bind fun _ => z_ite he (w_onOk he hk)
theorem w_spread {n th nm sent x k} (hk : ∀ v, Wk A e (k v)) : Wk A e (spreadIn U s n P th nm sent x k) :=
  (z_checks ..).bind fun _ => z_ite he (w_onOk he hk)
theorem w_last {n x sum rc} : Wk A e (rlast U s n P x sum rc) := by
  refine w_receive he fun _ _ => w_echo he fun _ => ?_
  split
  · exact he
  · exact z_fail
theorem w_unseal {φ tags} : Wk A e (runseal U s P φ tags) :=
  z_ite he ((z_each (fun _ => z_getBit rfl) _).bind fun _ => z_ite he ((z_vtags ..).fin fun _ => he))
attribute [local irreducible] form valV readLong picksOf shut in
theorem w_online {n cs k t φ x sum lk} : Wk A e (ronline U E s n P cs k t φ x sum lk) := by
  unfold ronline
  refine z_ite ((z_getBit rfl).bind fun _ => z_ite he ((z_checks ..).bind fun _ => z_ite he ((z_liftB _).bind fun o => ?_)))
    (z_ite ((z_checks ..).bind fun _ => z_ite he ((z_each (fun _ => (z_liftB _).map _) _).fin fun _ => he)) he)
  cases o with
  | none => exact he
  | some L => exact (z_hashP _).bind fun _ => (z_tags ..).fin fun _ => he
theorem w_check {rid φ j ys} : Wk A e (rcheck U s P rid φ j ys) :=
  z_ite he ((z_each (fun _ => z_ite (z_ret _) ((z_getBig rfl).map _)) _).fin fun _ => he)
attribute [local irreducible] shut in
theorem w_free {n t φ g bit x} : Wk A e (rfree s n P t φ g bit x) :=
  z_ite he (z_ite he (z_ite ((z_each (fun _ => z_liftB _) _).fin fun _ => he) he))
theorem w_inPhase {n t f} (hf : ∀ P rid cs k φ, Wk A e (f P rid cs k φ)) : Wk A e (inPhase s n t f) := by
  unfold inPhase; split
  · split
    · exact z_ite he (hf ..)
    · exact he
  · exact he
attribute [local irreducible] Par.step in
theorem w_first (a : A P.p) {n ns cts rc} : Wk A e (rfirst U cap s n P ns cts rc) := by
  have dec : ∀ c, Z A (getH (K := K) (.dec P.p c)) := fun _ =>
    ⟨fun _ e => by cases e; exact a, Nat.le_refl _, fun a => by cases a <;> first | trivial | exact z_fail⟩
  unfold rfirst
  refine Z.bind ?_ fun u => ?_
  · exact (z_each z_note _).bind fun _ => (z_getBig rfl).bind fun _ => z_ite trivial
      ((z_hashP _).bind fun _ => z_ite z_fail ((z_hashP _).bind fun _ => (z_hashP _).bind fun _ =>
        (z_each (fun _ => (dec _).bind fun _ => (z_getH rfl).map _) _).bind fun _ => (z_each (fun _ => (z_getH rfl).map _) _).map _))
  match u with
  | none => exact he
  | some (rid, th, pk, rk) =>
    refine Z.bind ((z_each (fun _ => z_getH rfl) _).bind fun _ => (z_each (fun _ => (z_getBig rfl).map _) _).bind fun _ =>
      (z_each (fun _ => (z_getBig rfl).map _) _).map _) fun _ => Z.bind ((z_each (fun _ => z_getBig rfl) _).bind fun _ =>
        (z_each (fun _ => z_getBig rfl) _).map _) fun _ => ?_
    dsimp only
    split
    · exact he
    · exact z_fail
theorem w_hello {p hd name per seed} (a : A p) (b : ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2),
    (U.par hd).C j = false → A (partyAt hd j)) : Wk A e (rhello U s p hd name per seed) := by
  unfold rhello
  refine Z.bind (z_getEk a) fun _ => Z.bind (z_getH rfl) fun _ => Z.bind (z_getH rfl) fun _ => Z.bind (z_getH rfl) fun _ =>
    Z.bind (z_each' _ fun j m => Z.map ?_ _) fun _ => (z_getBig rfl).fin fun _ => he
  split
  · split
    · exact z_getCt rfl
    · exact z_fail
  · next c =>
    exact ⟨fun _ e => by cases e; exact b j (by simpa using m) (by simpa using c), Nat.le_refl _,
      fun a => by cases a <;> first | trivial | exact z_fail⟩
variable (nd : (U.par P.hd).places.Nodup)
include nd
theorem w_emit {n rid m hs} : Wk A e (emit U s n P rid m hs) := (z_hashes ..).bind fun _ => (z_wrap _ _ (peers255 nd _ _) _ _).fin fun _ => he
theorem w_write {n rid k d} : Wk A e (rwrite U s n P rid k d) := (z_tags ..).bind fun _ => w_emit (by exact he) (by exact nd)
attribute [local irreducible] form in
theorem w_passed {n rid cs first} : Wk A e (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact z_ite z_fail (w_emit (by exact he) (by exact nd))
  · exact z_ite z_fail ((z_tags ..).bind fun _ => w_emit (by exact he) (by exact nd))
  · split
    · exact w_write he nd
    · exact z_fail
attribute [local irreducible] form valV readLong in
theorem w_keygen {n rid cs x sum rc} : Wk A e (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine z_ite (w_last he) (w_receive he fun c th => z_ite (z_ite he ?_) (z_ite ?_ (z_ite ?_ ?_)))
  · exact (z_tags ..).bind fun _ => w_emit he (by exact nd)
  · exact w_echo he fun _ => (z_each (fun _ => z_getBig rfl) _).bind fun _ => (z_tags ..).bind fun _ => w_emit he (by exact nd)
  · exact w_spread he fun _ => (z_tags ..).bind fun _ => w_emit he (by exact nd)
  · exact w_echo he fun _ => z_ite he (w_write he (by exact nd))
attribute [local irreducible] form valV readLong in
theorem w_batch {n rid cs x sum rc} : Wk A e (rbatch U s n P rid cs x sum rc) :=
  z_ite he (w_receive he fun _ _ => z_ite (w_spread he fun _ => (z_tags ..).bind fun _ => w_emit he (by exact nd)) (w_echo he fun _ => he))
attribute [local irreducible] form in
theorem w_begin {n rid cs k ms I M} : Wk A e (rbegin U E s n P rid cs k ms I M) :=
  z_ite he ((z_liftB _).bind fun _ => (z_hashP _).bind fun _ => (z_hashP _).bind fun _ => (z_tags ..).bind fun _ =>
    (z_vtags ..).bind fun _ => z_vkey (by
      rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) (len255 (List.nodup_append.1 nd).1 _))
      fun _ _ => (z_getBytes rfl).fin fun _ => he)
attribute [local irreducible] Par.step in
theorem w_run {n rid x sum rc} : Wk A e (rrun U cap E s n P rid x sum rc) := by
  unfold rrun
  refine z_ite he (w_receive he fun c th => z_ite he (Z.bind ?_ fun _ => Z.bind ?_ fun _ => Z.bind ?_ fun _ => ?_))
  · unfold newOm
    refine z_ite ((z_getH rfl).bind fun _ => (z_getBig rfl).map _) ?_
    split
    · exact z_ite ((z_each (fun _ => z_getBig rfl) _).map _) trivial
    · trivial
  · cases c.word <;> first | trivial | exact z_ite ((z_getBig rfl).map _) trivial
  · unfold runChecks; split
    · exact z_ite (z_checks ..) trivial
    · trivial
  · dsimp only
    split
    · exact (z_tags ..).bind fun _ => w_emit he (by exact nd)
    · exact w_passed he (by exact nd)
    · exact he
    · exact he
end
theorem w_step (np : Nat) (named : Bool) (q : RCmd K) (pr : ∀ P ∈ s.procs, A P.p ∧ (U.par P.hd).places.Nodup)
    (h1 : ∀ p, q ≠ .ek p) (h2 : ∀ p a, q ≠ .setEk p a) (h3 : ∀ p hd a b c, q = .task p hd a b c → A p ∧
      ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2), (U.par hd).C j = false → A (partyAt hd j)) :
    NK A (fun r => r.2.eks = s.eks) (rstep U cap E np named s q) (255 * q.isMsg) := by
  have at' : ∀ {n : Nat} {P}, s.procs[n]? = some P → A P.p ∧ (U.par P.hd).places.Nodup := fun h => pr _ (List.mem_of_getElem? h)
  cases q with
  | hash x => exact (z_getY rfl).fin fun _ => rfl
  | ro x => exact (z_getBig rfl).fin fun _ => rfl
  | ek p => exact absurd rfl (h1 p)
  | setEk p a => exact absurd rfl (h2 p a)
  | okRun p a => exact rfl
  | approve p a => exact z_ite rfl rfl
  | withdraw p a => exact rfl
  | task p hd name per seed =>
    obtain ⟨a, b⟩ := h3 _ _ _ _ _ rfl
    refine z_ite rfl (z_ite z_fail (z_ite (w_hello rfl a b) ?_))
    split
    · exact w_hello (by rfl) a b
    · exact rfl
  | drop n => simp only [rstep]; split <;> exact rfl
  | copy n =>
    simp only [rstep]; split
    · exact z_ite z_fail rfl
    · exact rfl
  | first n ns cts rc =>
    simp only [rstep]; split
    · next h => exact z_ite rfl (w_first rfl (at' h).1)
    · exact rfl
  | fin n =>
    simp only [rstep]; split
    · next h =>
      split
      · exact z_ite rfl ((z_hashes ..).bind fun _ => (z_wrap _ _ (len255 (at' h).2 _) _ _).fin fun _ => rfl)
      · exact rfl
    · exact rfl
  | handed n tags =>
    simp only [rstep]; split
    · exact z_ite rfl (z_ite rfl ((z_each (fun _ => z_getBit rfl) _).bind fun _ => rfl))
    · exact rfl
  | reply n x sum rc =>
    simp only [rstep]; split
    · next h =>
      split
      · exact w_run rfl (at' h).2
      · split
        · exact w_keygen rfl (at' h).2
        · exact w_batch rfl (at' h).2
        · exact w_last rfl
      · exact rfl
    · exact rfl
  | request n ms I M =>
    simp only [rstep]; split
    · next h =>
      split
      · exact w_begin rfl (at' h).2
      · exact rfl
    · exact rfl
  | «unseal» n t tags => exact w_inPhase rfl fun _ _ _ _ _ => w_unseal rfl
  | phase n t x sum lk => exact w_inPhase rfl fun _ _ _ _ _ => w_online rfl
  | check n t j ys => exact w_inPhase rfl fun _ _ _ _ _ => w_check rfl
  | free n t g bit x => exact w_inPhase rfl fun _ _ _ _ _ => w_free rfl
  | hear p name x => exact (z_hear ..).fin fun _ => rfl

end E2E.AR.Li
