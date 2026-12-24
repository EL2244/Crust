import Honest.Plays
import Honest.BControl
/-! Controls: at 17 of 25 with nobody corrupt, the premises of keygen_opens and lax_loses can be met, all but the report of the key generation
and the shares that it keeps. Ready and the other premises of lax_signs on the batch have no instance here. -/
set_option exponentiation.threshold 600
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local irreducible] tab tOf marks Job.made session Job.run
noncomputable section

/-- Committees of 17 of 25 with f = 8, the overlap 17 and no corrupt party. -/
def W25 : Num → Com := fun _ => ⟨17, 8, 25, 17, []⟩
theorem fit25 : ∀ d, (W25 d).Fit := fun _ => by simp [Com.Fit, Com.least, W25]
def all25 : List Place := (toFin (List.range 25)).map oldId
def hdK25 (d w : Nat) : E2E.Head := ⟨.keygen, 0, d, toFin (List.range 25), d, none, 0, w⟩
def hdB25 (d : Nat) (k : Key) : E2E.Head := ⟨.batch, 32, d, toFin (List.range 25), d, some k, 5, 25⟩
theorem none_bad25 (hd : E2E.Head) (i : Place) : ((setup W25 fit25).par hd).C i = false := by
  simp [Setup.par, setup, cmtOf, Spec.comAt, W25, Cmt.bad]
theorem cOld_nil25 (hd : E2E.Head) : ((setup W25 fit25).par hd).cOld = [] :=
  List.filter_eq_nil_iff.2 fun i _ => by rw [none_bad25]; decide
theorem f_eight (hd : E2E.Head) : ((setup W25 fit25).par hd).f = 8 := by simp [Setup.par, setup, cmtOf, Spec.comAt, W25, Cmt.f]
theorem okK25 (d w : Nat) : ((setup W25 fit25).par (hdK25 d w)).Ok := by
  obtain ⟨a, b, c, d', e⟩ : let R := (setup W25 fit25).par (hdK25 d w)
    R.kind = .keygen ∧ R.f = 8 ∧ R.S = all25 ∧ R.N = [] ∧ R.kap = 0 := ⟨rfl, f_eight _, rfl, rfl, rfl⟩
  have z := cOld_nil25 (hdK25 d w)
  generalize (setup W25 fit25).par (hdK25 d w) = R at *
  refine ⟨by omega, by omega, by rw [c]; decide, by rw [c]; decide +kernel, by rw [b, c]; decide, by rw [z]; exact Nat.zero_le _, ?_, fun _ _ => d',
    fun h => absurd e h.2, ?_⟩ <;> rw [a] <;> nofun
theorem okB25 (d : Nat) (k : Key) : ((setup W25 fit25).par (hdB25 d k)).Ok := by
  obtain ⟨a, b, c, d', e, f⟩ : let R := (setup W25 fit25).par (hdB25 d k)
    R.kind = .batch ∧ R.f = 8 ∧ R.S = all25 ∧ R.N = [] ∧ R.kap = 5 ∧ R.K = 32 := ⟨rfl, f_eight _, rfl, rfl, rfl, rfl⟩
  have z := cOld_nil25 (hdB25 d k)
  generalize (setup W25 fit25).par (hdB25 d k) = R at *
  refine ⟨by omega, by omega, by rw [c]; decide, by rw [c]; decide +kernel, by rw [b, c]; decide, by rw [z]; exact Nat.zero_le _,
    fun _ => ⟨f, by omega⟩, fun _ h => absurd ⟨a, by omega⟩ h, fun _ => ?_, by rw [a]; nofun⟩
  unfold Par.places; rw [b, c, d', e]; decide +kernel
theorem lt25 : ∀ i ∈ all25 ++ [], i.val < 25 := by decide +kernel

/-- A key generation among all 25, for each oracle. -/
theorem set_keygen25 (O : Oracle) (o : Ops) (t : Tied O o) : ∃ J : Job, Set O W25 fit25 o J ∧ J.C.hd.kind = .keygen := by
  let job := fun (w a b : Nat) => (⟨crew (hdK25 0 w) none fun _ => none, 0, 0, [], a, b⟩ : Job)
  generalize hw : Moulin.bound o (comDescrOf W25 0 ((job 0 0 0).keys O false)) = w
  have lt : w < 2 ^ 512 := by
    rw [← hw]
    have := num_lt (b := bytesOf (o.H (255 :: comDescrOf W25 0 ((job 0 0 0).keys O false)))) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
    rw [length_bytesOf] at this
    exact Nat.lt_of_lt_of_eq this (by decide +kernel)
  obtain ⟨a, b, -, -, hf⟩ := fits_exists (setup W25 fit25) (hdK25 0 w) (okK25 0 w)
  refine ⟨job w a b, ⟨t, ⟨⟨okK25 0 w, none_bad25 _⟩, ⟨(by decide : 0 < 256), (by decide : 0 < 256), lt, (by decide : 0 < 2 ^ 64), (by decide : 0 < 2 ^ 64),
    (by decide : (toFin (List.range 25)).length < 256), nofun⟩, fun _ => ⟨octs0 _, octs0 _, Nat.two_pow_pos _⟩, fun _ => octs0 _⟩, nofun,
    ⟨hf, fun ⟨_, _, _, _, b⟩ => zero_not_blank b⟩, fun i hi => ?_⟩, rfl⟩
  have l : i.val < 25 := lt25 i hi
  have n : ¬ 128 ≤ i.val := by omega
  have eE : (job w a b).entry i = .keygen := rfl
  have eO : (job w a b).own i = 0 := if_neg n
  have eT : (job w a b).other i = 0 := if_neg n
  refine ⟨by show i.val % 128 < 25; omega, rfl, nofun, ?_⟩
  rw [eE, eO, eT, if_neg (by decide), decide_eq_false n, keys_congr O (J := job w a b) (J' := job 0 0 0) rfl rfl, hw]
  have z : ((0 : Num) : Nat) = 0 := Fin.val_zero _
  show taskOf .keygen _ _ _ _ _ none [] w = _
  rw [task_gen, z]; rfl

/-- After each key generation that reports and keeps its shares, a batch of all 25 on these shares, and a request with all 25 as approvers. The
request meets Asked if M has a first byte other than 255 and the items are unused. -/
theorem set_batch25 {O : Oracle} {o : Ops} {J : Job} (S : Set O W25 fit25 o J) (hk : J.C.hd.kind = .keygen) {y k x} (M : Bytes) (hM : IsBytes M) :
    let U := setup W25 fit25; let R := U.par J.C.hd; let fl := (session o U J.C 28).file
    Kept o R.S R.f fl y k x → Reported W25 J R.S (J.run O W25 o U 28).1 fl y k →
    ∃ J' : Job, Set O W25 fit25 o J' ∧ J'.C.hd.kind = .batch ∧ J'.C.hd.kh = some k ∧ J'.C.name = some y ∧
      (J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = fl ∧ (U.par J'.C.hd).places ⊆ R.places ∧ ∀ i, J'.coins i ≠ J.coins i) ∧
      ∃ q : Req, q.M = M ∧ q.Form (U.par J'.C.hd) ∧ (∀ i ∈ q.X1, i ∈ inMask q.ms 16 ∧ Masks U J'.C.hd i q.ms ∧ Wide U J'.C.hd i q.ms q.X1) ∧ q.X3 = all25 ∧
        ∀ P, M.headD 255 ≠ 255 → (∀ i ∈ q.X1, ∀ c ∈ q.I, c ∈ (P i).unused) → Asked U J'.C.hd q P := by
  intro U R fl K rep
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := R.S) (Nat.lt_of_lt_of_le (Nat.succ_pos _) S.2.1.1.1.S_len)
  have hi : i ∈ R.places := List.mem_append_left _ hi
  obtain ⟨w, e⟩ : ∃ w, J.C.hd = hdK25 J.old w := by
    have t := (S.2.2.2.2 i hi).2.2.2
    rw [show J.entry i = .keygen by rw [Job.entry, hk], ((places_facts S (by rw [hk]; nofun)).2 i hi).2.2] at t
    simp only [taskOf] at t
    split at t
    · exact ⟨_, (Prod.mk.inj (Option.some.inj t)).1.symm⟩
    · cases t
  have eS : R.S = all25 := by simp only [R, e]; rfl
  have eP : R.places = all25 ++ [] := by simp only [R, e]; rfl
  obtain ⟨-, -, kt, F, -, K⟩ := K
  obtain ⟨a, b, -, -, hf⟩ := fits_exists U (hdB25 J.old k) (okB25 _ k)
  let inp := bytesOf y ++ ([32, 5, 25, 25] ++ List.range 25)
  have ly := length_bytesOf y
  have g : ∀ n, inp.getD (64 + n) 0 = ([32, 5, 25, 25] ++ List.range 25).getD n 0 := fun n => asm_right _ _ ly
  have so : setOf inp = List.range 25 := by
    rw [setOf, g 3, show 68 = 64 + 4 from rfl, ← List.drop_drop, List.drop_left' ly]; rfl
  let J' : Job := ⟨{ J.C with hd := hdB25 J.old k, name := some y, file := fl, per := fun i => if J.C.per i = 0 then 1 else 0 }, J.old, J.old, inp, a, b⟩
  have ask : ∀ {q : Req}, q.Form (U.par J'.C.hd) → (∀ i ∈ q.X1, i ∈ inMask q.ms 16 ∧ Masks U J'.C.hd i q.ms ∧ Wide U J'.C.hd i q.ms q.X1) →
      q.M = M → q.X1 = all25 → q.X2 = all25 → q.X3 = all25 → q.bit = true → q.Form (U.par J'.C.hd) ∧
      (∀ i ∈ q.X1, i ∈ inMask q.ms 16 ∧ Masks U J'.C.hd i q.ms ∧ Wide U J'.C.hd i q.ms q.X1) ∧ q.X3 = all25 ∧
      ∀ P, M.headD 255 ≠ 255 → (∀ i ∈ q.X1, ∀ c ∈ q.I, c ∈ (P i).unused) → Asked U J'.C.hd q P := fun {q} f m e0 e1 e2 e3 e4 =>
    have nd : all25.Nodup := by decide
    ⟨f, m, e3, fun P z u => ⟨f, by rw [e0]; revert z; generalize M = N; cases N <;> simp, ⟨e1 ▸ nd, e2 ▸ nd, e3 ▸ nd⟩,
      fun i c => ⟨(m i c).2.1, (m i c).2.2, u i c⟩, by rw [f_eight, e3]; decide, fun g _ => by
      rw [f_eight, Req.lockers, List.filter_eq_self.2 fun _ _ => by rw [e4, Bool.or_true], e3]; decide⟩⟩
  refine ⟨J', ⟨S.1, ⟨⟨okB25 _ k, none_bad25 _⟩, ⟨(by decide : 32 < 256), (by decide : 5 < 256), (by decide : 25 < 256), J.old.isLt, J.old.isLt,
      (by decide : (toFin (List.range 25)).length < 256), fun _ e => Option.some.inj e ▸ kt ▸ len_tOf _ _⟩,
      fun i => ⟨(S.2.1.2.2.1 i).1, (S.2.1.2.2.1 i).2.1, by show (if _ then 1 else 0) < _; split <;> decide⟩, S.2.1.2.2.2⟩,
      ib_app (ib_bytesOf _) (by unfold IsBytes; decide), ⟨hf, batch_not_blank rfl⟩, fun j hj => ?_⟩, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, eP ▸ fun _ m => m, fun i c => ?_⟩,
    ⟨[255, 255, 255, 1] ++ .replicate 12 0 ++ ([255, 255, 255, 1] ++ .replicate 12 0), [0, 1, 2, 1024], M, all25, all25, all25, fun _ => 0, true⟩, rfl,
    ask ⟨by dsimp only; unfold Shape; decide, by dsimp only; unfold IsBytes; decide, hM, fun _ m => m, fun _ m => m, fun _ m => m, fun _ => by dsimp only; decide⟩
      ?_ rfl rfl rfl rfl rfl⟩
  · have l : j.val < 25 := lt25 j hj
    have n : ¬ 128 ≤ j.val := by omega
    have m : j ∈ R.S := eS ▸ List.append_nil all25 ▸ hj
    obtain ⟨k1, k2, k3, -⟩ := K j m
    obtain ⟨-, -, -, G, r1, r2, -⟩ := rep j m
    obtain rfl : G = F j := Option.some.inj (r1.symm.trans k1)
    have eO : J'.own j = J.old := if_neg n
    have eT : J'.other j = J.old := if_neg n
    have eF : J'.C.file j = some (F j) := k1
    have eE : J'.entry j = .batch := rfl
    refine ⟨by show j.val % 128 < 25; omega, by rw [Job.added, eE, eF]; rfl, fun z c => ?_, ?_⟩
    · obtain rfl : F j = z := Option.some.inj (eF.symm.trans c)
      refine ⟨?_, by rw [k2]; exact (List.take_left' ly).symm⟩
      rw [Job.partySlot, eO]; rwa [Job.partySlot, show J.own j = J.old from if_neg n] at r2
    · rw [eE, eO, eT, eF]
      show taskOf .batch _ _ _ _ _ _ inp _ = _
      simp only [taskOf, Option.bind_some, SetOk, W25, so, g 0, g 1, g 2, g 3, k2, k3]
      rw [if_pos ⟨by decide, List.mem_range.2 (by omega), List.drop_eq_nil_of_le (by simp [inp, ly]), by decide⟩]; rfl
  · have z := congrArg num (List.append_cancel_left c)
    have := (S.2.1.2.2.1 i).2.2
    simp only [num_le, J'] at z
    split at z <;> omega
  · have c : ∀ d, (U.com d).need 25 = 21 ∧ (U.com d).t = 17 := fun d => by simp [U, setup, cmtOf, Spec.comAt, W25, Cmt.need, Cmt.f]
    have s : (U.par J'.C.hd).S = all25 := rfl
    have m : ∀ o ∈ [0, 16], inMask ([255, 255, 255, 1] ++ .replicate 12 0 ++ ([255, 255, 255, 1] ++ .replicate 12 0)) o = all25 := by decide +kernel
    have f : ∀ (p : Place → Bool), (∀ j ∈ all25, p j) → all25.filter p = all25 := fun _ => List.filter_eq_self.2
    intro i hi
    simp only [Masks, Wide, s, show all25.length = 25 from rfl, c, m 0 (by simp), m 16 (by simp)]
    rw [f _ fun j m => decide_eq_true (.inr m), f _ fun j m => decide_eq_true m]
    exact ⟨hi, ⟨rfl, fun _ m => m, fun _ m => m, by decide, by decide⟩, by decide, by decide⟩
end
end Threshold.Moulin.Hon

/-- info: 'Threshold.Moulin.Hon.set_keygen25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.set_keygen25
/-- info: 'Threshold.Moulin.Hon.set_batch25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.set_batch25
