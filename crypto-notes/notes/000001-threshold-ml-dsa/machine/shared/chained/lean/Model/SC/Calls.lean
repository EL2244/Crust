import Model.SK.Enc
namespace E2E.RO
variable {K : Kem1}
def BQ.isNon : BQ K → Nat | .eval _ (.nonce ..) => 1 | _ => 0
end E2E.RO
namespace E2E.SC
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

def NE {α : Type} : BP K α → Prop
  | .ret _ => True
  | .ask q k => q.isNon = 0 ∧ ∀ a, NE (k a)
  | .coin _ k => ∀ b, NE (k b)
theorem ne_fail : NE (Prog.fail : BP K α) := fun b => b.elim
theorem NE.bind {T : BP K α} {f : α → BP K β} (h : NE T) (hf : ∀ x, NE (f x)) : NE (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem NE.map {T : BP K α} (h : NE T) (f : α → β) : NE (T.map f) := h.bind fun _ => trivial
theorem ne_note (y : Y) : NE (note (K := K) y) := ⟨rfl, fun _ => trivial⟩
theorem ne_ret (x : α) : NE (.ret x : BP K α) := trivial
theorem ne_ite {c : Prop} [Decidable c] {a b : BP K α} (ha : NE a) (hb : NE b) : NE (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem ne_each {f : α → BP K β} (h : ∀ a, NE (f a)) : ∀ l, NE (RO.each f l)
  | [] => trivial
  | a :: l => (h a).bind fun _ => (ne_each h l).map _
section
variable {q : BQ K} (hq : q.isNon = 0)
include hq
theorem ne_getY : NE (getY q) := ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_getBig : NE (getBig q) := ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_getH : NE (getH q) := ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_getBit : NE (getBit q) := ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_getBytes : NE (getBytes q) := ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
end
theorem ne_getEk (p : Party) : NE (getEk (K := K) p) := ⟨rfl, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_getCt {q : BQ K} (hq : q.isNon = 0) : NE (getCt q) :=
  ⟨hq, fun a => by cases a <;> first | trivial | exact ne_fail⟩
theorem ne_hashP (c : PCall) : NE (hashP (K := K) c) := (ne_getBig rfl).map _
theorem ne_liftB (T : Prog Bytes Y α) : NE (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact (ne_getY rfl).bind ih
  | coin d k ih => exact ih
theorem ne_tags (pk i th l) : NE (mkTags (K := K) pk i th l) := ne_each (fun _ => (ne_getBig rfl).map _) _
theorem ne_checks (pk i th nm snd e tags) : NE (checks (K := K) pk i th nm snd e tags) := (ne_each (fun _ => ne_getBit rfl) _).map _
theorem ne_hashes (y w G) : NE (tagHashes P y w G) := ne_each (fun _ => (ne_getH rfl).bind fun _ => (ne_getBig rfl).map _) _
theorem ne_wrap (y w G m hs) : NE (wrap P y w G m hs) :=
  (ne_each (fun _ => (ne_getBig rfl).map _) _).bind fun _ => (ne_getH rfl).bind fun _ => (ne_getBytes rfl).map _
theorem ne_emit {n rid m hs} : NE (emit U s n P rid m hs) := (ne_hashes ..).bind fun _ => (ne_wrap ..).map _
theorem ne_receive {n x sum rc k} (hk : ∀ c th, NE (k c th)) : NE (receive U s n P x sum rc k) :=
  (ne_getBig rfl).bind fun _ => (ne_ite (ne_ret _) (ne_getBit rfl)).bind fun _ => ne_ite trivial ((ne_hashP _).bind fun _ => hk _ _)
theorem ne_onOk {n v k} (hk : ∀ v, NE (k v)) : NE (ronOk s n P v k) := by
  cases v with
  | drop => trivial
  | complain j => trivial
  | ok y => exact hk y
theorem ne_echo {n th nm sent len x k} (hk : ∀ v, NE (k v)) : NE (echoIn U s n P th nm sent len x k) :=
  (ne_checks ..).bind fun _ => ne_ite trivial (ne_onOk hk)
theorem ne_spread {n th nm sent x k} (hk : ∀ v, NE (k v)) : NE (spreadIn U s n P th nm sent x k) :=
  (ne_checks ..).bind fun _ => ne_ite trivial (ne_onOk hk)
theorem ne_write {n rid k d} : NE (rwrite U s n P rid k d) := (ne_tags ..).bind fun _ => ne_emit
attribute [local irreducible] form in
theorem ne_passed {n rid cs first} : NE (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact ne_ite ne_fail ne_emit
  · exact ne_ite ne_fail ((ne_tags ..).bind fun _ => ne_emit)
  · split
    · exact ne_write
    · exact ne_fail
theorem ne_last {n x sum rc} : NE (rlast U s n P x sum rc) := by
  refine ne_receive fun _ _ => ne_echo fun _ => ?_
  split
  · trivial
  · exact ne_fail
attribute [local irreducible] form valV readLong in
theorem ne_keygen {n rid cs x sum rc} : NE (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine ne_ite ne_last (ne_receive fun c th => ne_ite (ne_ite trivial ?_) (ne_ite ?_ (ne_ite ?_ ?_)))
  · exact (ne_tags ..).bind fun _ => ne_emit
  · exact ne_echo fun _ => (ne_each (fun _ => ne_getBig rfl) _).bind fun _ => (ne_tags ..).bind fun _ => ne_emit
  · exact ne_spread fun _ => (ne_tags ..).bind fun _ => ne_emit
  · exact ne_echo fun _ => ne_ite trivial ne_write
attribute [local irreducible] valV readLong in
theorem ne_batch {n rid cs x sum rc} : NE (rbatch U s n P rid cs x sum rc) :=
  ne_ite trivial (ne_receive fun _ _ => ne_ite (ne_spread fun _ => (ne_tags ..).bind fun _ => ne_emit) (ne_echo fun _ => trivial))
theorem ne_admits {k nm M} : NE (radmits s P k nm M) := ne_ite ((ne_hashP _).map _) trivial
theorem ne_begin {n rid cs k nm I M} : NE (rbegin U E s n P rid cs k nm I M) :=
  ne_admits.bind fun _ => ne_ite trivial ((ne_liftB _).bind fun _ => (ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ =>
    (ne_tags ..).bind fun _ => (ne_wrap ..).map _)
attribute [local irreducible] form valV readLong in
theorem ne_online {n cs k nm t φ x sum} : NE (ronline U E s n P cs k nm t φ x sum) := by
  unfold ronline
  refine ne_ite trivial (ne_admits.bind fun _ => ne_ite trivial (ne_ite ((ne_getBit rfl).bind fun _ => ne_ite trivial
    (ne_echo fun _ => (ne_liftB _).bind fun o => ?_)) (ne_echo fun _ => (ne_each (fun _ => ne_liftB _) _).map _)))
  cases o with
  | none => trivial
  | some L => exact (ne_hashP _).bind fun _ => (ne_tags ..).map _
theorem ne_free {n t φ j x} : NE (rfree s n P t φ j x) := ne_ite trivial (ne_ite trivial (ne_ite trivial trivial))
attribute [local irreducible] Par.step in
theorem ne_run {n rid x sum rc} : NE (rrun U cap E s n P rid x sum rc) := by
  unfold rrun
  refine ne_ite trivial (ne_receive fun c th => ne_ite trivial (NE.bind ?_ fun _ => NE.bind ?_ fun _ => NE.bind ?_ fun _ => ?_))
  · unfold newOm
    refine ne_ite ((ne_getH rfl).bind fun _ => (ne_getBig rfl).map _) ?_
    split
    · exact ne_ite ((ne_each (fun _ => ne_getBig rfl) _).map _) trivial
    · trivial
  · cases c.word <;> first | trivial | exact ne_ite ((ne_getBig rfl).map _) trivial
  · unfold runChecks; split
    · exact ne_ite (ne_checks ..) trivial
    · trivial
  · dsimp only
    split
    · exact (ne_tags ..).bind fun _ => ne_emit
    · exact ne_passed
    · trivial
    · trivial
attribute [local irreducible] Par.step in
theorem ne_first {n ns cts rc} : NE (rfirst U cap s n P ns cts rc) := by
  unfold rfirst
  refine NE.bind ?_ fun u => ?_
  · exact (ne_each ne_note _).bind fun _ => (ne_getBig rfl).bind fun _ => ne_ite trivial
      ((ne_hashP _).bind fun _ => ne_ite ne_fail ((ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ =>
        (ne_each (fun _ => (ne_getH rfl).bind fun _ => (ne_getH rfl).map _) _).bind fun _ => (ne_each (fun _ => (ne_getH rfl).map _) _).map _))
  match u with
  | none => trivial
  | some (rid, th, pk, rk) =>
    refine NE.bind ((ne_each (fun _ => ne_getH rfl) _).bind fun _ => (ne_each (fun _ => (ne_getBig rfl).map _) _).bind fun _ =>
      (ne_each (fun _ => (ne_getBig rfl).map _) _).map _) fun _ => NE.bind ((ne_each (fun _ => ne_getBig (by split <;> rfl)) _).bind fun _ =>
        (ne_each (fun _ => ne_getBig (by split <;> rfl)) _).map _) fun _ => ?_
    dsimp only
    split
    · trivial
    · exact ne_fail
theorem ne_step (np : Nat) (named : Bool) (q : RCmd K) (hq : ∀ p hd nm per sd, q ≠ .task p hd nm per sd) :
    NE (rstep U cap E np named s q) := by
  cases q with
  | hash x => exact (ne_getY rfl).map _
  | ro x => exact (ne_getBig rfl).map _
  | ek p => exact (ne_getEk _).map _
  | setEk p e => trivial
  | okRun p a => trivial
  | approve p a => exact ne_ite trivial trivial
  | withdraw p a => trivial
  | task p hd name per seed => exact absurd rfl (hq _ _ _ _ _)
  | drop n => simp only [rstep]; split <;> trivial
  | copy n =>
    simp only [rstep]; split
    · exact ne_ite ne_fail trivial
    · trivial
  | first n ns cts rc =>
    simp only [rstep]; split
    · exact ne_ite trivial ne_first
    · trivial
  | fin n =>
    simp only [rstep]; split
    · split
      · exact ne_ite trivial ((ne_hashes ..).bind fun _ => (ne_wrap ..).map _)
      · trivial
    · trivial
  | handed n tags =>
    simp only [rstep]; split
    · exact ne_ite trivial (ne_ite trivial ((ne_each (fun _ => ne_getBit rfl) _).bind fun _ => trivial))
    · trivial
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · exact ne_run
      · split
        · exact ne_keygen
        · exact ne_batch
        · exact ne_last
      · trivial
    · trivial
  | request n I M =>
    simp only [rstep]; split
    · split
      · exact ne_begin
      · trivial
    · trivial
  | phase n t x sum =>
    simp only [rstep]; split
    · split
      · exact ne_ite trivial ne_online
      · trivial
    · trivial
  | free n t j x =>
    simp only [rstep]; split
    · exact ne_ite trivial ne_free
    · trivial

end E2E.SC
