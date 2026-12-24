import Model.PH.Held
import Model.SR.HrC
import Model.SK.Fair2
/-! Runs and phases make no notes. -/
namespace E2E.SR.Hw
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

abbrev NT (T : BP K α) : Prop := AllQ NoNote T
def calm : BQ K → Bool | .eval _ u => !u.isEcho | _ => true
theorem of_calm {q : BQ K} (h : calm q = true) : NoNote q := by
  cases q <;> first | trivial | (intro _ _ _ _ e; subst e; cases h)
theorem nt_fail : NT (Prog.fail : BP K α) := .fail
theorem nt_note (y : Y) : NT (note (K := K) y) := .note trivial
theorem nt_ret (x : α) : NT (.ret x : BP K α) := trivial
theorem nt_ite {c : Prop} [Decidable c] {a b : BP K α} (ha : NT a) (hb : NT b) : NT (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem nt_each {f : α → BP K β} (h : ∀ a, NT (f a)) (l) : NT (RO.each f l) := .each fun a _ => h a
section
variable {q : BQ K} (hq : calm q = true)
include hq
theorem nt_getY : NT (getY q) := .getY (of_calm hq)
theorem nt_getBig : NT (getBig q) := .getBig (of_calm hq)
theorem nt_getH : NT (getH q) := .getH (of_calm hq)
theorem nt_getBit : NT (getBit q) := .getBit (of_calm hq)
theorem nt_getBytes : NT (getBytes q) := .getBytes (of_calm hq)
theorem nt_getCt : NT (getCt q) := .getCt (of_calm hq)
end
theorem nt_getEk (p : Party) : NT (getEk (K := K) p) := .getEk trivial
theorem nt_hashP (c : PCall) : NT (hashP (K := K) c) := .hashP trivial
theorem nt_liftB (T : Prog Bytes Y α) : NT (liftB (K := K) T) := .liftB (fun _ => trivial) T
theorem nt_mk {pk i th l} (h : ∀ x ∈ l, x.1 ≠ Tn.acc) : NT (mkTags (K := K) pk i th l) :=
  .each fun x m => (AllQ.getBig (p := NoNote) (q := .eval _ (.echo ..)) fun _ _ _ _ e => h x m (KCall.echo.inj e).1).map _
theorem nt_tags {th nm x} (h : nm ≠ Tn.acc) : NT (tagsFor U P th nm x) :=
  nt_mk fun _ m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact h
theorem new_tags {R : Par} {J i tr m g} (h : g ∈ R.newTags J i tr m) : g.nm ≠ .acc := fun q => by
  unfold Par.newTags at h
  split at h
  · rename_i e
    split at h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
      dsimp only at q; rw [q] at e; exact hr_lst e
    · cases h
  · cases h
attribute [local irreducible] Par.step Par.send Par.newTags in
theorem run_tags {R : Par} {ω t i x m} (e : (R.step ω t (.reply i x)).1 = .msg m) : ∀ y ∈ ((R.step ω t (.reply i x)).2.tags.take
    ((R.step ω t (.reply i x)).2.tags.length - t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x), y.1 ≠ Tn.acc := fun y hy => by
  obtain ⟨J, _, _, tr, -, -, h⟩ := (SK.F.step_reply R ω t i x).1 m e
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left] at hg
  exact new_tags hg
theorem no_ticket (k rid i l p h ys) : NoNote (K := K) (.eval k (ticketCall rid i l p h ys)) := fun _ _ _ _ e => by
  simp only [noteCall, ticketCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at e
  exact nomatch e.2.2.2.2.1.2
theorem nt_checks (pk i th nm snd e tags) : NT (checks (K := K) pk i th nm snd e tags) := (nt_each (fun _ => nt_getBit rfl) _).map _
theorem nt_hashes (y w G) : NT (tagHashes P y w G) := nt_each (fun _ => (nt_getH rfl).bind fun _ => (nt_getBig rfl).map _) _
theorem nt_wrap (y w G m hs) : NT (wrap P y w G m hs) :=
  (nt_each (fun _ => (nt_getBig rfl).map _) _).bind fun _ => (nt_getH rfl).bind fun _ => (nt_getBytes rfl).map _
theorem nt_emit {n rid m hs} : NT (emit U s n P rid m hs) := (nt_hashes ..).bind fun _ => (nt_wrap ..).map _
theorem nt_receive {n x sum rc k} (hk : ∀ c th, NT (k c th)) : NT (receive U s n P x sum rc k) :=
  (nt_getBig rfl).bind fun _ => (nt_ite (nt_ret _) (nt_getBit rfl)).bind fun _ => nt_ite trivial ((nt_hashP _).bind fun _ => hk _ _)
theorem nt_onOk {n v k} (hk : ∀ v, NT (k v)) : NT (ronOk s n P v k) := by
  cases v with
  | drop => trivial
  | complain j => trivial
  | ok y => exact hk y
theorem nt_echo {n th nm sent len x k} (hk : ∀ v, NT (k v)) : NT (echoIn U s n P th nm sent len x k) :=
  (nt_checks ..).bind fun _ => nt_ite trivial (nt_onOk hk)
theorem nt_spread {n th nm sent x k} (hk : ∀ v, NT (k v)) : NT (spreadIn U s n P th nm sent x k) :=
  (nt_checks ..).bind fun _ => nt_ite trivial (nt_onOk hk)
theorem nt_write {n rid k d} : NT (rwrite U s n P rid k d) := (nt_tags (by nofun)).bind fun _ => nt_emit
attribute [local irreducible] form in
theorem nt_passed {n rid cs first} : NT (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact nt_ite nt_fail nt_emit
  · exact nt_ite nt_fail ((nt_tags (by nofun)).bind fun _ => nt_emit)
  · split
    · exact nt_write
    · exact nt_fail
theorem nt_last {n x sum rc} : NT (rlast U s n P x sum rc) := by
  refine nt_receive fun _ _ => nt_echo fun _ => ?_
  split
  · trivial
  · exact nt_fail
attribute [local irreducible] form valV readLong in
theorem nt_keygen {n rid cs x sum rc} : NT (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine nt_ite nt_last (nt_receive fun c th => nt_ite (nt_ite trivial ?_) (nt_ite ?_ (nt_ite ?_ ?_)))
  · exact (nt_tags (by nofun)).bind fun _ => nt_emit
  · exact nt_echo fun _ => (nt_each (fun _ => nt_getBig rfl) _).bind fun _ => (nt_tags (by nofun)).bind fun _ => nt_emit
  · exact nt_spread fun _ => (nt_tags (by nofun)).bind fun _ => nt_emit
  · exact nt_echo fun _ => nt_ite trivial nt_write
attribute [local irreducible] form valV readLong in
theorem nt_batch {n rid cs x sum rc} : NT (rbatch U s n P rid cs x sum rc) :=
  nt_ite trivial (nt_receive fun _ _ => nt_ite (nt_spread fun _ => (nt_tags (by nofun)).bind fun _ => nt_emit) (nt_echo fun _ => trivial))
theorem nt_vtags (y out G) : NT (vtags P y out G) := nt_each (fun _ => (nt_getBig (by cases out <;> rfl)).map _) _
attribute [local irreducible] form in
theorem nt_begin {n rid cs k ms I M} : NT (rbegin U E s n P rid cs k ms I M) :=
  nt_ite trivial ((nt_liftB _).bind fun _ => (nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_tags (by nofun)).bind fun _ =>
    (nt_vtags ..).bind fun _ => (nt_getH rfl).bind fun _ => (nt_getBytes rfl).map _)
theorem nt_unseal {φ tags} : NT (runseal U s P φ tags) :=
  nt_ite trivial ((nt_each (fun _ => nt_getBit rfl) _).bind fun _ => nt_ite trivial ((nt_vtags ..).map _))
attribute [local irreducible] form valV readLong picksOf shut in
theorem nt_online {n cs k t φ x sum lk} : NT (ronline U E s n P cs k t φ x sum lk) := by
  unfold ronline
  refine nt_ite ((nt_getBit rfl).bind fun _ => nt_ite trivial ((nt_checks ..).bind fun _ => nt_ite trivial ((nt_liftB _).bind fun o => ?_)))
    (nt_ite ((nt_checks ..).bind fun _ => nt_ite trivial ((nt_each (fun _ => (nt_liftB _).map _) _).map _)) trivial)
  cases o with
  | none => trivial
  | some L => exact (nt_hashP _).bind fun _ => (nt_tags (by nofun)).map _
theorem nt_check {rid φ j ys} : NT (rcheck U s P rid φ j ys) :=
  nt_ite trivial ((nt_each (fun _ => nt_ite (nt_ret _) ((AllQ.getBig (no_ticket _ _ _ _ _ _ _)).map _)) _).map _)
attribute [local irreducible] shut in
theorem nt_free {n t φ g bit x} : NT (rfree s n P t φ g bit x) :=
  nt_ite trivial (nt_ite trivial (nt_ite ((nt_each (fun _ => nt_liftB _) _).map _) trivial))
theorem nt_inPhase {n t f} (hf : ∀ P rid cs k φ, NT (f P rid cs k φ)) : NT (inPhase s n t f) := by
  unfold inPhase; split
  · split
    · exact nt_ite trivial (hf ..)
    · trivial
  · trivial
attribute [local irreducible] Par.step in
theorem nt_run {n rid x sum rc} : NT (rrun U cap E s n P rid x sum rc) := by
  unfold rrun
  refine nt_ite trivial (nt_receive fun c th => nt_ite trivial (AllQ.bind ?_ fun _ => AllQ.bind ?_ fun _ => AllQ.bind ?_ fun _ => ?_))
  · unfold newOm
    refine nt_ite ((nt_getH rfl).bind fun _ => (nt_getBig rfl).map _) ?_
    split
    · exact nt_ite ((nt_each (fun _ => nt_getBig rfl) _).map _) trivial
    · trivial
  · cases c.word <;> first | trivial | exact nt_ite ((nt_getBig rfl).map _) trivial
  · unfold runChecks; split
    · exact nt_ite (nt_checks ..) trivial
    · trivial
  · dsimp only
    split
    · next e => exact (nt_mk (run_tags e)).bind fun _ => nt_emit
    · exact nt_passed
    · trivial
    · trivial
attribute [local irreducible] Par.step in
theorem nt_first {n ns cts rc} : NT (rfirst U cap s n P ns cts rc) := by
  unfold rfirst
  refine AllQ.bind ?_ fun u => ?_
  · exact (nt_each nt_note _).bind fun _ => (nt_getBig rfl).bind fun _ => nt_ite trivial
      ((nt_hashP _).bind fun _ => nt_ite nt_fail ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ =>
        (nt_each (fun _ => (nt_getH rfl).bind fun _ => (nt_getH rfl).map _) _).bind fun _ => (nt_each (fun _ => (nt_getH rfl).map _) _).map _))
  match u with
  | none => trivial
  | some (rid, th, pk, rk) =>
    refine AllQ.bind ((nt_each (fun _ => nt_getH rfl) _).bind fun _ => (nt_each (fun _ => (nt_getBig rfl).map _) _).bind fun _ =>
      (nt_each (fun _ => (nt_getBig rfl).map _) _).map _) fun _ => AllQ.bind ((nt_each (fun _ => nt_getBig (by split <;> rfl)) _).bind fun _ =>
        (nt_each (fun _ => nt_getBig (by split <;> rfl)) _).map _) fun _ => ?_
    dsimp only
    split
    · trivial
    · exact nt_fail
theorem nt_hello {p hd name per seed} : NT (rhello U s p hd name per seed) := by
  unfold rhello
  refine AllQ.bind (nt_getEk _) fun _ => AllQ.bind (nt_getH rfl) fun _ => AllQ.bind (nt_getH rfl) fun _ => AllQ.bind (nt_getH rfl) fun _ =>
    AllQ.bind (nt_each (fun j => AllQ.map ?_ _) _) fun _ => (nt_getBig rfl).map _
  split
  · split
    · exact nt_getCt rfl
    · exact nt_fail
  · exact nt_getCt rfl
theorem nt_step (np : Nat) (named : Bool) (q : RCmd K) (hq : q.isHear = false) :
    NT (rstep U cap E np named s q) := by
  cases q with
  | hash x => exact (nt_getY rfl).map _
  | ro x => exact (nt_getBig rfl).map _
  | ek p => exact (nt_getEk _).map _
  | setEk p e => trivial
  | okRun p a => trivial
  | approve p a => exact nt_ite trivial trivial
  | withdraw p a => trivial
  | task p hd name per seed =>
    refine nt_ite trivial (nt_ite nt_fail (nt_ite nt_hello ?_))
    split
    · exact nt_hello
    · trivial
  | drop n => simp only [rstep]; split <;> trivial
  | copy n =>
    simp only [rstep]; split
    · exact nt_ite nt_fail trivial
    · trivial
  | first n ns cts rc =>
    simp only [rstep]; split
    · exact nt_ite trivial nt_first
    · trivial
  | fin n =>
    simp only [rstep]; split
    · split
      · exact nt_ite trivial ((nt_hashes ..).bind fun _ => (nt_wrap ..).map _)
      · trivial
    · trivial
  | handed n tags =>
    simp only [rstep]; split
    · exact nt_ite trivial (nt_ite trivial ((nt_each (fun _ => nt_getBit rfl) _).bind fun _ => trivial))
    · trivial
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · exact nt_run
      · split
        · exact nt_keygen
        · exact nt_batch
        · exact nt_last
      · trivial
    · trivial
  | request n ms I M =>
    simp only [rstep]; split
    · split
      · exact nt_begin
      · trivial
    · trivial
  | «unseal» n t tags => exact nt_inPhase fun _ _ _ _ _ => nt_unseal
  | phase n t x sum lk => exact nt_inPhase fun _ _ _ _ _ => nt_online
  | check n t j ys => exact nt_inPhase fun _ _ _ _ _ => nt_check
  | free n t g bit x => exact nt_inPhase fun _ _ _ _ _ => nt_free
  | hear p name x => cases hq
end E2E.SR.Hw
