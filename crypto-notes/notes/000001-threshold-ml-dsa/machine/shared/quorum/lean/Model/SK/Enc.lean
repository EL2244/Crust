import Model.SK.Dec
import Model.SK.Lift
namespace E2E.RO
variable {K : Kem1}
def BQ.isEnc : BQ K → Nat | .enc .. => 1 | _ => 0
def KemQ.isEnc (K : Kem) : KemQ K → Nat | .enc _ => 1 | _ => 0
end E2E.RO
namespace E2E.SK.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

abbrev NE (T : BP K α) : Prop := Budget BQ.isEnc T 0
theorem NE.bind {T : BP K α} {f : α → BP K β} (h : NE T) (hf : ∀ x, NE (f x)) : NE (T.bind f) := Budget.bind h hf
theorem NE.map {T : BP K α} (h : NE T) (f : α → β) : NE (T.map f) := h.bind fun _ => trivial
theorem bud_map {T : BP K α} {n : Nat} (h : Budget BQ.isEnc T n) (f : α → β) : Budget BQ.isEnc (T.map f) n :=
  h.bind (m := 0) fun _ => trivial
theorem ne_note (y : Y) : NE (note (K := K) y) := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem ne_ret (x : α) : NE (.ret x : BP K α) := trivial
theorem ne_ite {c : Prop} [Decidable c] {a b : BP K α} (ha : NE a) (hb : NE b) : NE (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem bud_each {f : α → BP K β} {n : Nat} (h : ∀ a, Budget BQ.isEnc (f a) n) : ∀ l, Budget BQ.isEnc (RO.each f l) (n * l.length)
  | [] => trivial
  | a :: l => ((h a).bind fun _ => bud_map (bud_each h l) _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem ne_each {f : α → BP K β} (h : ∀ a, NE (f a)) (l) : NE (RO.each f l) := (bud_each h l).mono (by simp)
section
variable {q : BQ K} (hq : q.isEnc = 0)
include hq
theorem ne_getY : NE (getY q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem ne_getBig : NE (getBig q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem ne_getH : NE (getH q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem ne_getBit : NE (getBit q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem ne_getBytes : NE (getBytes q) := ⟨Nat.le_of_eq hq, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
end
theorem ne_getEk (p : Party) : NE (getEk (K := K) p) := ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem one_getCt (q : BQ K) : Budget BQ.isEnc (getCt q) 1 :=
  ⟨by cases q <;> first | exact Nat.le_refl _ | exact Nat.zero_le _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem ne_hashP (c : PCall) : NE (hashP (K := K) c) := (ne_getBig rfl).map _
theorem ne_liftB (T : Prog Bytes Y α) : NE (liftB (K := K) T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact (ne_getY rfl).bind ih
  | coin d k ih => exact fun b _ => ih b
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
  · exact ne_ite (budget_fail _ _) ne_emit
  · exact ne_ite (budget_fail _ _) ((ne_tags ..).bind fun _ => ne_emit)
  · split
    · exact ne_write
    · exact budget_fail _ _
theorem ne_last {n x sum rc} : NE (rlast U s n P x sum rc) := by
  refine ne_receive fun _ _ => ne_echo fun _ => ?_
  split
  · trivial
  · exact budget_fail _ _
attribute [local irreducible] form valV readLong in
theorem ne_keygen {n rid cs x sum rc} : NE (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine ne_ite ne_last (ne_receive fun c th => ne_ite (ne_ite trivial ?_) (ne_ite ?_ (ne_ite ?_ ?_)))
  · exact (ne_tags ..).bind fun _ => ne_emit
  · exact ne_echo fun _ => (ne_each (fun _ => ne_getBig rfl) _).bind fun _ => (ne_tags ..).bind fun _ => ne_emit
  · exact ne_spread fun _ => (ne_tags ..).bind fun _ => ne_emit
  · exact ne_echo fun _ => ne_ite trivial ne_write
attribute [local irreducible] form valV readLong in
theorem ne_batch {n rid cs x sum rc} : NE (rbatch U s n P rid cs x sum rc) :=
  ne_ite trivial (ne_receive fun _ _ => ne_ite (ne_spread fun _ => (ne_tags ..).bind fun _ => ne_emit) (ne_echo fun _ => trivial))
theorem ne_vtags (y out G) : NE (vtags P y out G) := ne_each (fun _ => (ne_getBig (by cases out <;> rfl)).map _) _
attribute [local irreducible] form in
theorem ne_begin {n rid cs k ms I M} : NE (rbegin U E s n P rid cs k ms I M) :=
  ne_ite trivial ((ne_liftB _).bind fun _ => (ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ => (ne_tags ..).bind fun _ =>
    (ne_vtags ..).bind fun _ => (ne_getH rfl).bind fun _ => (ne_getBytes rfl).map _)
theorem ne_unseal {φ tags} : NE (runseal U s P φ tags) :=
  ne_ite trivial ((ne_each (fun _ => ne_getBit rfl) _).bind fun _ => ne_ite trivial ((ne_vtags ..).map _))
attribute [local irreducible] form valV readLong picksOf shut in
theorem ne_online {n cs k t φ x sum lk} : NE (ronline U E s n P cs k t φ x sum lk) := by
  unfold ronline
  refine ne_ite ((ne_getBit rfl).bind fun _ => ne_ite trivial ((ne_checks ..).bind fun _ => ne_ite trivial ((ne_liftB _).bind fun o => ?_)))
    (ne_ite ((ne_checks ..).bind fun _ => ne_ite trivial ((ne_each (fun _ => (ne_liftB _).map _) _).map _)) trivial)
  cases o with
  | none => trivial
  | some L => exact (ne_hashP _).bind fun _ => (ne_tags ..).map _
theorem ne_check {rid φ j ys} : NE (rcheck U s P rid φ j ys) :=
  ne_ite trivial ((ne_each (fun _ => ne_ite (ne_ret _) ((ne_getBig rfl).map _)) _).map _)
attribute [local irreducible] shut in
theorem ne_free {n t φ g bit x} : NE (rfree s n P t φ g bit x) :=
  ne_ite trivial (ne_ite trivial (ne_ite ((ne_each (fun _ => ne_liftB _) _).map _) trivial))
theorem ne_inPhase {n t f} (hf : ∀ P rid cs k φ, NE (f P rid cs k φ)) : NE (inPhase s n t f) := by
  unfold inPhase; split
  · split
    · exact ne_ite trivial (hf ..)
    · trivial
  · trivial
theorem ne_runHash (k rid a b) : NE (runHash (K := K) k rid a b) := (ne_getH rfl).bind fun _ => ne_getBig rfl
theorem ne_agrees (k st) : NE (agrees (K := K) k st) := by
  unfold agrees; split
  · exact (ne_getH rfl).bind fun _ => (ne_getBig rfl).map _
  · exact ne_getBit rfl
  · exact (ne_runHash ..).map _
  · exact (ne_getBig rfl).map _
theorem ne_ticketed (k st tk) : NE (ticketed (K := K) k st tk) := by
  unfold ticketed; split
  · exact ne_getBit rfl
  · trivial
theorem ne_notes (pk cx me who G) : NE (notes (K := K) pk cx me who G) := ne_each (fun _ => (ne_getBig rfl).map _) _
theorem ne_vouched (pk f cx me i G sl) : NE (vouched (K := K) pk f cx me i G sl) := (ne_each (fun _ => ne_getBit rfl) _).map _
theorem ne_told (k) : NE (told (K := K) k) := ⟨Nat.le_refl _, fun a => by cases a <;> trivial⟩
theorem ne_hear {p name x} : NE (rhear U s p name x) := by
  unfold rhear rhearBy; split
  · refine ne_ite ?_ trivial
    cases x with
    | row => exact (ne_each (fun _ => (ne_runHash ..).map _) _).bind fun _ => (ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ =>
        (ne_notes ..).map _
    | accuse st tk => exact ne_ite trivial ((ne_ticketed ..).bind fun _ => ne_ite trivial ((ne_agrees ..).bind fun _ => ne_ite trivial
        (((ne_runHash ..).map _).bind fun _ => ne_ite trivial ((ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ => (ne_notes ..).map _))))
    | witness i j dg t => exact ne_ite trivial ((ne_hashP _).bind fun _ => (ne_getBit rfl).bind fun _ => ne_ite trivial ((ne_notes ..).map _))
    | «show» st sl => exact ne_ite trivial ((ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ => (ne_vouched ..).bind fun _ => ne_ite trivial
        (((ne_runHash ..).map _).bind fun _ => ne_ite trivial ((ne_agrees ..).bind fun _ => ne_ite trivial (ne_told _))))
    | held i dg sl => exact ne_ite trivial ((ne_hashP _).bind fun _ => (ne_vouched ..).map _)
  · trivial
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
      ((ne_hashP _).bind fun _ => ne_ite (budget_fail _ _) ((ne_hashP _).bind fun _ => (ne_hashP _).bind fun _ =>
        (ne_each (fun _ => (ne_getH rfl).bind fun _ => (ne_getH rfl).map _) _).bind fun _ => (ne_each (fun _ => (ne_getH rfl).map _) _).map _))
  match u with
  | none => trivial
  | some (rid, th, pk, rk) =>
    refine NE.bind ((ne_each (fun _ => ne_getH rfl) _).bind fun _ => (ne_each (fun _ => (ne_getBig rfl).map _) _).bind fun _ =>
      (ne_each (fun _ => (ne_getBig rfl).map _) _).map _) fun _ => NE.bind ((ne_each (fun _ => ne_getBig rfl) _).bind fun _ =>
        (ne_each (fun _ => ne_getBig rfl) _).map _) fun _ => ?_
    dsimp only
    split
    · trivial
    · exact budget_fail _ _
theorem enc_hello {p hd name per seed} : Budget BQ.isEnc (rhello U s p hd name per seed) (keyPlaces (U.par hd) (placeOf p hd)).length := by
  unfold rhello
  refine Budget.mono (Budget.bind (ne_getEk _) fun _ => Budget.bind (ne_getH rfl) fun _ => Budget.bind (ne_getH rfl) fun _ =>
    Budget.bind (ne_getH rfl) fun _ => Budget.bind (m := 0) (bud_each (n := 1) (fun j => bud_map ?_ _) _)
      fun _ => (ne_getBig rfl).map _) (by simp [placeOf])
  split
  · split
    · exact one_getCt _
    · exact budget_fail _ _
  · exact one_getCt _
theorem enc_step (np : Nat) (named : Bool) {h : BH K} (w : WInv False U h s) (q : RCmd K) : ∃ u, u ≤ s.okRun.length ∧
    Budget BQ.isEnc (rstep U cap E np named s q) (255 * u) ∧
    All (fun r => r.2.okRun.length + u ≤ s.okRun.length + q.isKeyed) (rstep U cap E np named s q) := by
  have sp : ∀ {n k} {T : RP K}, Sp s n T → All (fun r => r.2.okRun.length + 0 ≤ s.okRun.length + k) T :=
    fun a => All.mono (fun _ x => by rw [x.1]; omega) a
  have rf : ∀ k, s.okRun.length + 0 ≤ s.okRun.length + k := fun _ => by omega
  have z := Nat.zero_le s.okRun.length
  cases q with
  | hash x => exact ⟨0, z, (ne_getY rfl).map _, All.bind' _ fun _ => rf _⟩
  | ro x => exact ⟨0, z, (ne_getBig rfl).map _, All.bind' _ fun _ => rf _⟩
  | ek p => exact ⟨0, z, (ne_getEk _).map _, All.bind' _ fun _ => rf _⟩
  | setEk p e => exact ⟨0, z, trivial, by show (RWorld.okRun (ite _ _ _)).length + 0 ≤ _; split <;> exact rf _⟩
  | okRun p a => exact ⟨0, z, trivial, Nat.le_refl _⟩
  | approve p a => exact ⟨0, z, ne_ite trivial trivial, all_ite (fun _ => rf _) fun _ => rf _⟩
  | withdraw p a => exact ⟨0, z, trivial, rf _⟩
  | task p hd name per seed =>
    have ite : ∀ {c : Prop} [Decidable c] {T T' : RP K} {F : RP K → Prop}, (c → F T) → (¬ c → F T') → F (if c then T else T') :=
      fun x y => by split; exact x ‹_›; exact y ‹_›
    let F := fun T : RP K => ∃ u, u ≤ s.okRun.length ∧ Budget BQ.isEnc T (255 * u) ∧
      All (fun r => r.2.okRun.length + u ≤ s.okRun.length + 0) T
    refine ite (F := F) (fun _ => ⟨0, z, trivial, rf _⟩) fun c => ite (F := F) (fun _ => ⟨0, z, budget_fail _ _, All.fail _⟩) fun _ =>
      ite (F := F) (fun k => ?_) fun _ => ?_
    · refine ⟨0, z, enc_hello.mono ?_, All.mono (fun r x => by rw [x.1]; omega) al_hello⟩
      unfold keyPlaces; rw [show (U.par hd).kind = .batch from k]; exact Nat.le_refl _
    · split
      · next x hx =>
        have c := Classical.not_not.1 c
        have l := List.length_pos_of_mem (List.mem_of_find?_eq_some hx)
        refine ⟨1, l, enc_hello.mono (admit_spec w c.1 c.2.2.1).1.keyPlaces.1, All.mono (fun r y => ?_) al_hello⟩
        have e : r.2.okRun.length = s.okRun.length - 1 := by rw [y.1]; exact List.length_erase_of_mem (List.mem_of_find?_eq_some hx)
        omega
      · exact ⟨0, z, trivial, rf _⟩
  | drop n => simp only [rstep]; split <;> exact ⟨0, z, trivial, rf _⟩
  | copy n =>
    simp only [rstep]; split
    · exact ⟨0, z, ne_ite (budget_fail _ _) trivial, all_ite (fun _ => All.fail _) fun _ => rf _⟩
    · exact ⟨0, z, trivial, rf _⟩
  | first n ns cts rc =>
    simp only [rstep]; split
    · exact ⟨0, z, ne_ite trivial ne_first, all_ite (fun _ => rf _) fun _ => All.mono (fun _ x => by rw [x.1]; omega) us_first⟩
    · exact ⟨0, z, trivial, rf _⟩
  | fin n =>
    simp only [rstep]; split
    · split
      · exact ⟨0, z, ne_ite trivial ((ne_hashes ..).bind fun _ => (ne_wrap ..).map _), sp sp_fin⟩
      · exact ⟨0, z, trivial, rf _⟩
    · exact ⟨0, z, trivial, rf _⟩
  | handed n tags =>
    simp only [rstep]; split
    · exact ⟨0, z, ne_ite trivial (ne_ite trivial ((ne_each (fun _ => ne_getBit rfl) _).bind fun _ => trivial)),
        all_ite (fun _ => rf _) fun _ => sp sp_handed⟩
    · exact ⟨0, z, trivial, rf _⟩
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · next r _ => exact ⟨0, z, ne_run, sp (sp_run (by rw [r]; rfl))⟩
      · next r _ =>
        split
        · exact ⟨0, z, ne_keygen, sp (sp_keygen (by rw [r]; rfl))⟩
        · exact ⟨0, z, ne_batch, sp (sp_batch (by rw [r]; rfl))⟩
        · exact ⟨0, z, ne_last, sp sp_last⟩
      · exact ⟨0, z, trivial, rf _⟩
    · exact ⟨0, z, trivial, rf _⟩
  | request n ms I M =>
    simp only [rstep]; split
    · split
      · next r _ _ => exact ⟨0, z, ne_begin, sp (sp_begin (by rw [r]; rfl))⟩
      · exact ⟨0, z, trivial, rf _⟩
    · exact ⟨0, z, trivial, rf _⟩
  | «unseal» n t tags => exact ⟨0, z, ne_inPhase fun _ _ _ _ _ => ne_unseal, sp (sp_inPhase fun _ _ _ _ _ _ => sp_unseal)⟩
  | phase n t x sum lk => exact ⟨0, z, ne_inPhase fun _ _ _ _ _ => ne_online, sp (sp_inPhase fun _ _ _ _ _ r => sp_online r)⟩
  | check n t j ys => exact ⟨0, z, ne_inPhase fun _ _ _ _ _ => ne_check, sp (sp_inPhase fun _ _ _ _ _ _ => sp_check)⟩
  | free n t g bit x => exact ⟨0, z, ne_inPhase fun _ _ _ _ _ => ne_free, sp (sp_inPhase fun _ _ _ _ _ r => sp_free r)⟩
  | hear p name x => exact ⟨0, z, ne_hear.map _, All.bind' _ fun _ => rf _⟩

theorem FB.enc {cd : Codec} {md} {p : BH K → α → Prop} {T : BP K α} {h e c g} (H : FB cd U False md p T h e c g) {f : α → BP K β}
    {n m : Nat} (b : Budget BQ.isEnc T n) (hf : ∀ h' x, p h' x → Budget BQ.isEnc (f x) m) : Budget BQ.isEnc (T.bind f) (n + m) := by
  induction T generalizing h e c g n with
  | ret x => exact (hf h x H).mono (by omega)
  | ask q k ih => exact ⟨Nat.le_trans b.1 (by omega), fun y => (ih y (H.2.2 y False.elim) (b.2 y)).mono (by have := b.1; omega)⟩
  | coin d k ih => exact fun y hy => ih y (H y hy) (b y hy)
theorem wake_okRun (s : RWorld K) (q : RCmd K) : (s.wake q).okRun = s.okRun := by cases q <;> rfl
attribute [local irreducible] rstep in
theorem enc_via (cd : Codec) (np : Nat) (named : Bool) (T : Prog (RCmd K) (RAns K) α) {qA : Nat} {h : BH K}
    (hb : Budget RCmd.isKeyed T qA) (w : WInv False U h s) :
    Budget BQ.isEnc (T.via (rctrl U cap E np named) s) (255 * (s.okRun.length + qA)) := by
  induction T generalizing h s qA with
  | ret x => trivial
  | ask q k ih =>
    obtain ⟨u, a, b, c⟩ := enc_step (cap := cap) (E := E) np named (w.wake q) q
    have v := congrArg List.length (wake_okRun s q)
    have := hb.1
    exact (((ok_step (cd := cd) (md := true) np named (w.wake q) q).and c).enc b (m := 255 * (s.okRun.length + qA - u))
      fun h' r z => (ih r.1 (hb.2 _) z.1).mono (by have := z.2; omega)).mono (by omega)
  | coin d k ih => exact fun b x => ih b (hb b x) w
theorem rprog_enc (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) (hf : OnlyH fin) (E : Env) {qA : Nat} (hb : Budget RCmd.isKeyed (A E) qA) :
    Budget BQ.isEnc (rprog U cap np named pr A fin E) (255 * qA) :=
  have cd : Codec := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩
  Budget.mono ((enc_via (h := []) cd np named (A E) hb ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩).bind
    (m := 0) fun r => by
      split
      · exact budget_le (c := BQ.isCall) (fun q => by cases q <;> first | exact Nat.zero_le _ | exact Nat.le_refl _) (hf E _ _)
      · trivial) (by show 255 * (0 + qA) + 0 ≤ _; omega)
end E2E.SK.F

namespace E2E.RO
open MM Classical Skel Skel.Dist Skel.Prog E2E
variable {K : Kem1}
theorem boxI_enc (cd : Codec) (kem : Bool) (s : ISt K) (q : BQ K) : Budget (KemQ.isEnc K.toKem) (boxI cd kem s q) q.isEnc := by
  cases q with
  | hash x => exact fun _ _ => trivial
  | ro c => simp only [boxI]; exact call_bud _ _ fun _ _ => trivial
  | ek p => exact ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
  | mention y => trivial
  | hedge p => trivial
  | derive h c =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · split
      · trivial
      · exact under_bud _ _ _ fun _ _ => trivial
    · split <;> trivial
    · trivial
  | enc cv tk i j p =>
    simp only [boxI]; split
    · trivial
    · refine ⟨Nat.le_refl _, fun a => ?_⟩
      cases a <;> first | exact budget_fail _ _ | skip
      dsimp only; split
      · exact budget_fail _ _
      · trivial
  | encTo cv tk i j e =>
    simp only [boxI]; split
    · trivial
    · exact fun _ _ => trivial
  | dec p ct =>
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    dsimp only; split
    · trivial
    · trivial
    · exact budget_fail _ _
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine half_bud _ _ _ fun s u => half_bud _ _ _ fun s v => ?_
    split <;> trivial
  | eval h c =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · exact send_bud _ _ _ _ fun _ _ => trivial
    · split
      · trivial
      · refine fun x _ => ?_
        dsimp only; split
        · exact budget_fail _ _
        · trivial
    · exact under_bud _ _ _ fun _ _ => trivial
  | check h c n tag =>
    simp only [boxI]; split
    · exact call_bud _ _ fun _ _ => trivial
    · trivial
  | vkey th i w l =>
    simp only [boxI]
    refine tags_bud _ _ _ _ _ fun _ _ => ?_
    (try dsimp only); split
    · trivial
    · split
      · trivial
      · exact sendAll_bud _ _ _ fun _ => trivial
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact exposeAll_bud _ _ fun _ => call_bud _ _ fun _ _ => trivial
    · trivial
    · exact fun _ _ => trivial
    · split
      · exact tieAll_bud _ _ fun _ _ => trivial
      · exact exposeAll_bud _ _ fun _ => trivial
  | sum sk b => trivial
  | tell k => trivial

theorem kemProg_enc (cd : Codec) (T : Env → BP K Bool) {nd : Nat} (h : ∀ E, Budget BQ.isEnc (T E) nd) :
    Budget (KemQ.isEnc K.toKem) (kemProg cd T) nd := fun E _ =>
  (Budget.via (fun s q => by
    unfold fairBox; split
    · exact (boxI_enc cd false s.2 q).bind (m := 0) fun _ => trivial
    · exact budget_fail _ _) (h E) _).bind (m := 0) fun _ => trivial

theorem ccaOf_budget (K : Kem) (nk cm : Nat) (T : Prog (KemQ K) (KemA K) Bool) {nd : Nat} (h : Budget (KemQ.isDec K) T nd) (u t ek ct k) :
    Budget (fun _ => 1) (ccaOf K nk cm T u t ek ct k) nd :=
  (Budget.via (fun s q => by
    cases q with
    | ek p => exact fun _ _ => trivial
    | enc p =>
      refine fun y _ => ?_
      dsimp only; split
      · exact budget_fail _ _
      · exact fun _ _ => trivial
    | dec p c =>
      refine fun y _ => ?_
      dsimp only; split
      · trivial
      · split
        · exact ⟨Nat.le_refl _, fun _ => trivial⟩
        · trivial) h _).bind (m := 0) fun _ => trivial

end E2E.RO
