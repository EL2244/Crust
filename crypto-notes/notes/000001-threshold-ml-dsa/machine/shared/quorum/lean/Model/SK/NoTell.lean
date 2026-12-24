import Model.RO.Stmt2
namespace E2E.RO
variable {K : Kem1}
def BQ.isTell : BQ K → Nat | .tell _ => 1 | _ => 0
end E2E.RO
namespace E2E.SK.T
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

/-- No branch asks for the bytes of a key. -/
def NT {α : Type} : BP K α → Prop
  | .ret _ => True
  | .ask q k => q.isTell = 0 ∧ ∀ a, NT (k a)
  | .coin _ k => ∀ b, NT (k b)
theorem nt_fail : NT (Prog.fail : BP K α) := fun b => b.elim
theorem NT.bind {T : BP K α} {f : α → BP K β} (h : NT T) (hf : ∀ x, NT (f x)) : NT (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem NT.map {T : BP K α} (h : NT T) (f : α → β) : NT (T.map f) := h.bind fun _ => trivial
theorem nt_note (y : Y) : NT (note (K := K) y) := ⟨rfl, fun _ => trivial⟩
theorem nt_ret (x : α) : NT (.ret x : BP K α) := trivial
theorem nt_ite {c : Prop} [Decidable c] {a b : BP K α} (ha : NT a) (hb : NT b) : NT (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem nt_each {f : α → BP K β} (h : ∀ a, NT (f a)) : ∀ l, NT (RO.each f l)
  | [] => trivial
  | a :: l => (h a).bind fun _ => (nt_each h l).map _
section
variable {q : BQ K} (hq : q.isTell = 0)
include hq
theorem nt_getY : NT (getY q) := ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_getBig : NT (getBig q) := ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_getH : NT (getH q) := ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_getBit : NT (getBit q) := ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_getBytes : NT (getBytes q) := ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
end
theorem nt_getEk (p : Party) : NT (getEk (K := K) p) := ⟨rfl, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_getCt {q : BQ K} (hq : q.isTell = 0) : NT (getCt q) :=
  ⟨hq, fun a => by cases a <;> first | trivial | exact nt_fail⟩
theorem nt_hashP (c : PCall) : NT (hashP (K := K) c) := (nt_getBig rfl).map _
theorem nt_liftB (T : Prog Bytes Y α) : NT (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact (nt_getY rfl).bind ih
  | coin d k ih => exact ih
theorem nt_tags (pk i th l) : NT (mkTags (K := K) pk i th l) := nt_each (fun _ => (nt_getBig rfl).map _) _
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
theorem nt_write {n rid k d} : NT (rwrite U s n P rid k d) := (nt_tags ..).bind fun _ => nt_emit
attribute [local irreducible] form in
theorem nt_passed {n rid cs first} : NT (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact nt_ite nt_fail nt_emit
  · exact nt_ite nt_fail ((nt_tags ..).bind fun _ => nt_emit)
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
  · exact (nt_tags ..).bind fun _ => nt_emit
  · exact nt_echo fun _ => (nt_each (fun _ => nt_getBig rfl) _).bind fun _ => (nt_tags ..).bind fun _ => nt_emit
  · exact nt_spread fun _ => (nt_tags ..).bind fun _ => nt_emit
  · exact nt_echo fun _ => nt_ite trivial nt_write
attribute [local irreducible] form valV readLong in
theorem nt_batch {n rid cs x sum rc} : NT (rbatch U s n P rid cs x sum rc) :=
  nt_ite trivial (nt_receive fun _ _ => nt_ite (nt_spread fun _ => (nt_tags ..).bind fun _ => nt_emit) (nt_echo fun _ => trivial))
theorem nt_vtags (y out G) : NT (vtags P y out G) := nt_each (fun _ => (nt_getBig rfl).map _) _
attribute [local irreducible] form in
theorem nt_begin {n rid cs k ms I M} : NT (rbegin U E s n P rid cs k ms I M) :=
  nt_ite trivial ((nt_liftB _).bind fun _ => (nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_tags ..).bind fun _ =>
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
  | some L => exact (nt_hashP _).bind fun _ => (nt_tags ..).map _
theorem nt_check {rid φ j ys} : NT (rcheck U s P rid φ j ys) :=
  nt_ite trivial ((nt_each (fun _ => nt_ite (nt_ret _) ((nt_getBig rfl).map _)) _).map _)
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
  refine nt_ite trivial (nt_receive fun c th => nt_ite trivial (NT.bind ?_ fun _ => NT.bind ?_ fun _ => NT.bind ?_ fun _ => ?_))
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
    · exact (nt_tags ..).bind fun _ => nt_emit
    · exact nt_passed
    · trivial
    · trivial
attribute [local irreducible] Par.step in
theorem nt_first {n ns cts rc} : NT (rfirst U cap s n P ns cts rc) := by
  unfold rfirst
  refine NT.bind ?_ fun u => ?_
  · exact (nt_each nt_note _).bind fun _ => (nt_getBig rfl).bind fun _ => nt_ite trivial
      ((nt_hashP _).bind fun _ => nt_ite nt_fail ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ =>
        (nt_each (fun _ => (nt_getH rfl).bind fun _ => (nt_getH rfl).map _) _).bind fun _ => (nt_each (fun _ => (nt_getH rfl).map _) _).map _))
  match u with
  | none => trivial
  | some (rid, th, pk, rk) =>
    refine NT.bind ((nt_each (fun _ => nt_getH rfl) _).bind fun _ => (nt_each (fun _ => (nt_getBig rfl).map _) _).bind fun _ =>
      (nt_each (fun _ => (nt_getBig rfl).map _) _).map _) fun _ => NT.bind ((nt_each (fun _ => nt_getBig rfl) _).bind fun _ =>
        (nt_each (fun _ => nt_getBig rfl) _).map _) fun _ => ?_
    dsimp only
    split
    · trivial
    · exact nt_fail
theorem nt_hello {p hd name per seed} : NT (rhello U s p hd name per seed) := by
  unfold rhello
  refine NT.bind (nt_getEk _) fun _ => NT.bind (nt_getH rfl) fun _ => NT.bind (nt_getH rfl) fun _ => NT.bind (nt_getH rfl) fun _ =>
    NT.bind (nt_each (fun j => NT.map ?_ _) _) fun _ => (nt_getBig rfl).map _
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
theorem nt_runHash (k rid a b) : NT (runHash (K := K) k rid a b) := (nt_getH rfl).bind fun _ => nt_getBig rfl
theorem nt_agrees (k st) : NT (agrees (K := K) k st) := by
  unfold agrees; split
  · exact (nt_getH rfl).bind fun _ => (nt_getBig rfl).map _
  · exact nt_getBit rfl
  · exact (nt_runHash ..).map _
  · exact (nt_getBig rfl).map _
theorem nt_ticketed (k st tk) : NT (ticketed (K := K) k st tk) := by
  unfold ticketed; split
  · exact nt_getBit rfl
  · trivial
theorem nt_notes (pk cx me who G) : NT (notes (K := K) pk cx me who G) := nt_each (fun _ => (nt_getBig rfl).map _) _
theorem nt_vouched (pk f cx me i G sl) : NT (vouched (K := K) pk f cx me i G sl) := (nt_each (fun _ => nt_getBit rfl) _).map _
theorem nt_ctrl (np : Nat) (named : Bool) (q : RCmd K) (hq : q.isHear = false) : NT (rctrl U cap E np named s q) := nt_step np named q hq
end E2E.SK.T
