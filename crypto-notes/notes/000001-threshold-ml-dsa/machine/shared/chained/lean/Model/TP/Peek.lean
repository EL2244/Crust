import Model.S2.SharpD
import Model.SK.Enc
namespace E2E.S2.Pk
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO E2E.SK E2E.SK.F
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

abbrev NP0 (T : BP K α) : Prop := Budget isPk T 0
theorem NP0.bind {T : BP K α} {f : α → BP K β} (h : NP0 T) (hf : ∀ x, NP0 (f x)) : NP0 (T.bind f) := Budget.bind h hf
theorem NP0.map {T : BP K α} (h : NP0 T) (f : α → β) : NP0 (T.map f) := h.bind fun _ => trivial
theorem pbud_map {T : BP K α} {n : Nat} (h : Budget isPk T n) (f : α → β) : Budget isPk (T.map f) n :=
  h.bind (m := 0) fun _ => trivial
theorem np_note (y : Y) : NP0 (note (K := K) y) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem np_ret (x : α) : NP0 (.ret x : BP K α) := trivial
theorem np_ite {c : Prop} [Decidable c] {a b : BP K α} (ha : NP0 a) (hb : NP0 b) : NP0 (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem pbud_each {f : α → BP K β} {n : Nat} (h : ∀ a, Budget isPk (f a) n) : ∀ l, Budget isPk (RO.each f l) (n * l.length)
  | [] => trivial
  | a :: l => ((h a).bind fun _ => pbud_map (pbud_each h l) _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem np_each {f : α → BP K β} (h : ∀ a, NP0 (f a)) (l) : NP0 (RO.each f l) := (pbud_each h l).mono (by simp)
section
variable {q : BQ K} (hq : isPk q = 0)
include hq
theorem np_getY : NP0 (getY q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_getBig : NP0 (getBig q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_getH : NP0 (getH q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_getBit : NP0 (getBit q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_getBytes : NP0 (getBytes q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
end
theorem np_getEk (p : Party) : NP0 (getEk (K := K) p) := ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_getCt {q : BQ K} (hq : isPk q = 0) : NP0 (getCt q) :=
  ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem np_hashP (c : PCall) : NP0 (hashP (K := K) c) := (np_getBig rfl).map _
theorem np_liftB (T : Prog Bytes Y α) : NP0 (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact (np_getY rfl).bind ih
  | coin d k ih => exact fun b _ => ih b
theorem np_tags (pk i th l) : NP0 (mkTags (K := K) pk i th l) := np_each (fun _ => (np_getBig rfl).map _) _
theorem np_checks (pk i th nm snd e tags) : NP0 (checks (K := K) pk i th nm snd e tags) := (np_each (fun _ => np_getBit rfl) _).map _
theorem np_hashes (y w G) : NP0 (tagHashes P y w G) := np_each (fun _ => (np_getH rfl).bind fun _ => (np_getBig rfl).map _) _
theorem np_wrap (y w G m hs) : NP0 (wrap P y w G m hs) :=
  (np_each (fun _ => (np_getBig rfl).map _) _).bind fun _ => (np_getH rfl).bind fun _ => (np_getBytes rfl).map _
theorem np_emit {n rid m hs} : NP0 (emit U s n P rid m hs) := (np_hashes ..).bind fun _ => (np_wrap ..).map _
theorem np_receive {n x sum rc k} (hk : ∀ c th, NP0 (k c th)) : NP0 (receive U s n P x sum rc k) :=
  (np_getBig rfl).bind fun _ => (np_ite (np_ret _) (np_getBit rfl)).bind fun _ => np_ite trivial ((np_hashP _).bind fun _ => hk _ _)
theorem np_onOk {n v k} (hk : ∀ v, NP0 (k v)) : NP0 (ronOk s n P v k) := by
  cases v with
  | drop => trivial
  | complain j => trivial
  | ok y => exact hk y
theorem np_echo {n th nm sent len x k} (hk : ∀ v, NP0 (k v)) : NP0 (echoIn U s n P th nm sent len x k) :=
  (np_checks ..).bind fun _ => np_ite trivial (np_onOk hk)
theorem np_spread {n th nm sent x k} (hk : ∀ v, NP0 (k v)) : NP0 (spreadIn U s n P th nm sent x k) :=
  (np_checks ..).bind fun _ => np_ite trivial (np_onOk hk)
theorem np_write {n rid k d} : NP0 (rwrite U s n P rid k d) := (np_tags ..).bind fun _ => np_emit
attribute [local irreducible] form in
theorem np_passed {n rid cs first} : NP0 (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact np_ite (budget_fail _ _) np_emit
  · exact np_ite (budget_fail _ _) ((np_tags ..).bind fun _ => np_emit)
  · split
    · exact np_write
    · exact budget_fail _ _
theorem np_last {n x sum rc} : NP0 (rlast U s n P x sum rc) := by
  refine np_receive fun _ _ => np_echo fun _ => ?_
  split
  · trivial
  · exact budget_fail _ _
attribute [local irreducible] form valV readLong in
theorem np_keygen {n rid cs x sum rc} : NP0 (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine np_ite np_last (np_receive fun c th => np_ite (np_ite trivial ?_) (np_ite ?_ (np_ite ?_ ?_)))
  · exact (np_tags ..).bind fun _ => np_emit
  · exact np_echo fun _ => (np_each (fun _ => np_getBig rfl) _).bind fun _ => (np_tags ..).bind fun _ => np_emit
  · exact np_spread fun _ => (np_tags ..).bind fun _ => np_emit
  · exact np_echo fun _ => np_ite trivial np_write
attribute [local irreducible] valV readLong in
theorem np_batch {n rid cs x sum rc} : NP0 (rbatch U s n P rid cs x sum rc) :=
  np_ite trivial (np_receive fun _ _ => np_ite (np_spread fun _ => (np_tags ..).bind fun _ => np_emit) (np_echo fun _ => trivial))
theorem np_admits {k nm M} : NP0 (radmits s P k nm M) := np_ite ((np_hashP _).map _) trivial
theorem np_begin {n rid cs k nm I M} : NP0 (rbegin U E s n P rid cs k nm I M) :=
  np_admits.bind fun _ => np_ite trivial ((np_liftB _).bind fun _ => (np_hashP _).bind fun _ => (np_hashP _).bind fun _ =>
    (np_tags ..).bind fun _ => (np_wrap ..).map _)
attribute [local irreducible] form valV readLong in
theorem np_online {n cs k nm t φ x sum} : NP0 (ronline U E s n P cs k nm t φ x sum) := by
  unfold ronline
  refine np_ite trivial (np_admits.bind fun _ => np_ite trivial (np_ite ((np_getBit rfl).bind fun _ => np_ite trivial
    (np_echo fun _ => (np_liftB _).bind fun o => ?_)) (np_echo fun _ => (np_each (fun _ => np_liftB _) _).map _)))
  cases o with
  | none => trivial
  | some L => exact (np_hashP _).bind fun _ => (np_tags ..).map _
theorem np_free {n t φ j x} : NP0 (rfree s n P t φ j x) := np_ite trivial (np_ite trivial (np_ite trivial trivial))
attribute [local irreducible] Par.step in
theorem np_run {n rid x sum rc} : NP0 (rrun U cap E s n P rid x sum rc) := by
  unfold rrun
  refine np_ite trivial (np_receive fun c th => np_ite trivial (NP0.bind ?_ fun _ => NP0.bind ?_ fun _ => NP0.bind ?_ fun _ => ?_))
  · unfold newOm
    refine np_ite ((np_getH rfl).bind fun _ => (np_getBig rfl).map _) ?_
    split
    · exact np_ite ((np_each (fun _ => np_getBig rfl) _).map _) trivial
    · trivial
  · cases c.word <;> first | trivial | exact np_ite ((np_getBig rfl).map _) trivial
  · unfold runChecks; split
    · exact np_ite (np_checks ..) trivial
    · trivial
  · dsimp only
    split
    · exact (np_tags ..).bind fun _ => np_emit
    · exact np_passed
    · trivial
    · trivial
attribute [local irreducible] Par.step in
theorem np_first {n ns cts rc} : NP0 (rfirst U cap s n P ns cts rc) := by
  unfold rfirst
  refine NP0.bind ?_ fun u => ?_
  · exact (np_each np_note _).bind fun _ => (np_getBig rfl).bind fun _ => np_ite trivial
      ((np_hashP _).bind fun _ => np_ite (budget_fail _ _) ((np_hashP _).bind fun _ => (np_hashP _).bind fun _ =>
        (np_each (fun _ => (np_getH rfl).bind fun _ => (np_getH rfl).map _) _).bind fun _ => (np_each (fun _ => (np_getH rfl).map _) _).map _))
  match u with
  | none => trivial
  | some (rid, th, pk, rk) =>
    refine NP0.bind ((np_each (fun _ => np_getH rfl) _).bind fun _ => (np_each (fun _ => (np_getBig rfl).map _) _).bind fun _ =>
      (np_each (fun _ => (np_getBig rfl).map _) _).map _) fun _ => NP0.bind ((np_each (fun _ => np_getBig rfl) _).bind fun _ =>
        (np_each (fun _ => np_getBig rfl) _).map _) fun _ => ?_
    dsimp only
    split
    · trivial
    · exact budget_fail _ _
end E2E.S2.Pk
