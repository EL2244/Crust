import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.Count
import Gyre.Async.Proof.Model.OutputActs
import Gyre.Async.Statement.Model.Claims
import Gyre.Async.Statement.Model.Taken

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

namespace Echo

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def echoPay : Pay P A → Bool
  | .digest _ | .proofEcho .. => true
  | _ => false

def quiet : Fact P A → Bool
  | .digestEchoed _ | .digestHeld _ | .proofEchoed .. | .proofHeld .. | .endsOn .. | .joined .. => false
  | .used _ st _ _ => st.attemptNo.isNone
  | .proved _ _ run _ _ => run != 1
  | .made _ _ pay | .got _ _ pay => !echoPay pay
  | _ => true

def PayMade (x : Proc P A) (s : Sid P A) : Pay P A → Prop
  | .digest dg => .digestEchoed dg ∈ x.mem ∧ dg.sid = s
  | .proofEcho st run j pf => .proofEchoed s st run j pf ∈ x.mem
  | _ => True

def HoldOk (x : Proc P A) (s : Sid P A) (pay : Pay P A) : Prop :=
  (∃ j sh, .joined s j sh ∈ x.mem) ∧
    ∃ hs : List ℕ, hs.Nodup ∧ s.t ≤ hs.length ∧ ∀ h ∈ hs, h ∈ s.members ∧ .got s h pay ∈ x.mem

structure Mine (x : Proc P A) : Prop where
  digestOnce : ∀ dg dg', .digestEchoed dg ∈ x.mem → .digestEchoed dg' ∈ x.mem → dg.sid = dg'.sid →
    dg.st = dg'.st → dg = dg'
  proofOnce : ∀ s st run j pf pf', .proofEchoed s st run j pf ∈ x.mem → .proofEchoed s st run j pf' ∈ x.mem →
    pf = pf'
  usedOnce : ∀ s st, st.attemptNo ≠ none → x.mem.countP (Fact.usedIn s st) ≤ 1
  made : ∀ s l pay, .made s l pay ∈ x.mem → PayMade x s pay
  digestHeld : ∀ dg, .digestHeld dg ∈ x.mem → HoldOk x dg.sid (.digest dg)
  proofHeld : ∀ s st run j pf, .proofHeld s st run j pf ∈ x.mem → HoldOk x s (.proofEcho st run j pf)
  proved : ∀ s st j pf, .proved s st 1 j pf ∈ x.mem →
    ∃ dg, pf.dg = some dg ∧ dg.sid = s ∧ dg.st = st ∧ .digestHeld dg ∈ x.mem
  endsOn : ∀ s st run j pf, .endsOn s st run j pf ∈ x.mem → .proofHeld s st run j pf ∈ x.mem
  joined : ∀ s j sh, .joined s j sh ∈ x.mem → s.party j = some x.party
  usedRun : ∀ s st run pub, .used s st run pub ∈ x.mem → st.attemptNo ≠ none → run = 1

variable {x x' : Proc P A} {s : Sid P A} {pay : Pay P A}

theorem payMade_mono (hm : ∀ z ∈ x.mem, z ∈ x'.mem) (h : PayMade x s pay) : PayMade x' s pay := by
  cases pay <;> first | trivial | exact ⟨hm _ h.1, h.2⟩ | exact hm _ h

theorem holdOk_mono (hm : ∀ z ∈ x.mem, z ∈ x'.mem) (h : HoldOk x s pay) : HoldOk x' s pay := by
  obtain ⟨⟨j, sh, hj⟩, hs, h1, h2, h3⟩ := h
  exact ⟨⟨j, sh, hm _ hj⟩, hs, h1, h2, fun h hh => ⟨(h3 h hh).1, hm _ (h3 h hh).2⟩⟩

abbrev withFacts (x : Proc P A) (fs : List (Fact P A)) : Proc P A := { x with mem := fs ++ x.mem }

theorem mine_extend (hM : Mine x) {fs : List (Fact P A)}
    (h1 : ∀ dg dg', .digestEchoed dg ∈ fs → .digestEchoed dg' ∈ fs ++ x.mem → dg.sid = dg'.sid → dg.st = dg'.st →
      dg = dg')
    (h2 : ∀ s st run j pf pf', .proofEchoed s st run j pf ∈ fs → .proofEchoed s st run j pf' ∈ fs ++ x.mem →
      pf = pf')
    (h3 : ∀ s st, st.attemptNo ≠ none → fs.countP (Fact.usedIn s st) + x.mem.countP (Fact.usedIn s st) ≤ 1)
    (h4 : ∀ s l pay, .made s l pay ∈ fs → PayMade (withFacts x fs) s pay)
    (h5 : ∀ dg, .digestHeld dg ∈ fs → HoldOk (withFacts x fs) dg.sid (.digest dg))
    (h6 : ∀ s st run j pf, .proofHeld s st run j pf ∈ fs → HoldOk (withFacts x fs) s (.proofEcho st run j pf))
    (h7 : ∀ s st j pf, .proved s st 1 j pf ∈ fs →
      ∃ dg, pf.dg = some dg ∧ dg.sid = s ∧ dg.st = st ∧ .digestHeld dg ∈ fs ++ x.mem)
    (h8 : ∀ s st run j pf, .endsOn s st run j pf ∈ fs → .proofHeld s st run j pf ∈ fs ++ x.mem)
    (h9 : ∀ s j sh, .joined s j sh ∈ fs → s.party j = some x.party)
    (h10 : ∀ s st run pub, .used s st run pub ∈ fs → st.attemptNo ≠ none → run = 1) : Mine (withFacts x fs) := by
  have hm : ∀ z ∈ x.mem, z ∈ (withFacts x fs).mem := fun z hz => List.mem_append_right _ hz
  refine ⟨fun dg dg' k k' e1 e2 => ?_, fun s st run j pf pf' k k' => ?_, fun s st hs => ?_, fun s l pay k => ?_,
    fun dg k => ?_, fun s st run j pf k => ?_, fun s st j pf k => ?_, fun s st run j pf k => ?_,
    fun s j sh k => ?_, fun s st run pub k => ?_⟩
  · rcases List.mem_append.1 k with k | k
    · exact h1 dg dg' k k' e1 e2
    · rcases List.mem_append.1 k' with k' | k'
      · exact (h1 dg' dg k' (List.mem_append_right _ k) e1.symm e2.symm).symm
      · exact hM.digestOnce dg dg' k k' e1 e2
  · rcases List.mem_append.1 k with k | k
    · exact h2 s st run j pf pf' k k'
    · rcases List.mem_append.1 k' with k' | k'
      · exact (h2 s st run j pf' pf k' (List.mem_append_right _ k)).symm
      · exact hM.proofOnce s st run j pf pf' k k'
  · have := h3 s st hs
    show (fs ++ x.mem).countP (Fact.usedIn s st) ≤ 1
    rw [List.countP_append]
    exact this
  · rcases List.mem_append.1 k with k | k
    · exact h4 s l pay k
    · exact payMade_mono hm (hM.made s l pay k)
  · rcases List.mem_append.1 k with k | k
    · exact h5 dg k
    · exact holdOk_mono hm (hM.digestHeld dg k)
  · rcases List.mem_append.1 k with k | k
    · exact h6 s st run j pf k
    · exact holdOk_mono hm (hM.proofHeld s st run j pf k)
  · rcases List.mem_append.1 k with k | k
    · exact h7 s st j pf k
    · obtain ⟨dg, e1, e2, e3, e4⟩ := hM.proved s st j pf k
      exact ⟨dg, e1, e2, e3, hm _ e4⟩
  · rcases List.mem_append.1 k with k | k
    · exact h8 s st run j pf k
    · exact hm _ (hM.endsOn s st run j pf k)
  · rcases List.mem_append.1 k with k | k
    · exact h9 s j sh k
    · exact hM.joined s j sh k
  · rcases List.mem_append.1 k with k | k
    · exact h10 s st run pub k
    · exact hM.usedRun s st run pub k

theorem usedIn_quiet {z : Fact P A} {s : Sid P A} {st : Step} (h : quiet z = true) (hst : st.attemptNo ≠ none) :
    Fact.usedIn s st z = false := by
  cases z <;> simp only [Fact.usedIn, decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [quiet, Option.isNone_iff_eq_none, hst] at h

theorem quiet_used_attempt {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A} (ht : st.attemptNo ≠ none) :
    quiet (.used s st run pub) = false := by
  cases h : st.attemptNo
  · exact absurd h ht
  · simp [quiet, h]

theorem mine_quiet (hM : Mine x) {fs : List (Fact P A)} (hq : ∀ z ∈ fs, quiet z = true) : Mine (withFacts x fs) := by
  have no : ∀ {z : Fact P A}, z ∈ fs → quiet z = false → False := fun hz e => by rw [hq _ hz] at e; cases e
  refine mine_extend hM (fun _ _ k => (no k rfl).elim) (fun _ _ _ _ _ _ k => (no k rfl).elim) (fun s st hs => ?_)
    (fun _ _ pay k => ?_) (fun _ k => (no k rfl).elim) (fun _ _ _ _ _ k => (no k rfl).elim)
    (fun _ _ _ _ k => (no k (by simp [quiet])).elim) (fun _ _ _ _ _ k => (no k rfl).elim)
    (fun _ _ _ k => (no k rfl).elim) (fun _ _ _ _ k ht => (no k (quiet_used_attempt ht)).elim)
  · rw [List.countP_eq_zero.2 fun z hz => by rw [usedIn_quiet (hq z hz) hs]; simp, Nat.zero_add]
    exact hM.usedOnce s st hs
  · cases pay <;> first | trivial | exact (no k (by simp [quiet, echoPay])).elim

section Acts

variable {c : Ctx K A P} {au : P → Signed P A → Bool} {r : Res P A}

theorem live_joined {y : ℕ × Share A} (h : c.live x s = some y) : .joined s y.1 y.2 ∈ x.mem := by
  unfold Ctx.live at h
  split at h
  · obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
    cases z <;> simp at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact hz
  · cases h

theorem mem_toAll {j : ℕ} {pay : ℕ → Pay P A} {z : Fact P A} (h : z ∈ toAll s j pay) :
    z = .got s j (pay j) ∨ ∃ l, z = .made s l (pay l) := by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
  split
  · subst_vars
    exact Or.inl rfl
  · exact Or.inr ⟨l, rfl⟩

theorem toAll_quiet {j : ℕ} {pay : ℕ → Pay P A} (hp : ∀ l, echoPay (pay l) = false) :
    ∀ z ∈ toAll s j pay, quiet z = true := by
  intro z hz
  rcases mem_toAll hz with rfl | ⟨l, rfl⟩ <;> simp [quiet, hp]

theorem attempt_not_mul {F : Faults} {pub : Pub P A} {st : Step} (h : st.attemptNo ≠ none) : c.modeOn F s pub st ≠ .mul := by
  cases st <;> simp_all [Step.attemptNo, Ctx.modeOn, Ctx.mode]

theorem gate_mode {st : Step} {run : ℕ} {pub : Pub P A} (h : c.gate Faults.none x s st run = some pub) :
    run = 1 ∨ (run = 2 ∧ c.modeOn Faults.none s pub st = .mul) := by
  unfold Ctx.gate at h
  obtain ⟨-, k⟩ := Option.filter_eq_some_iff.1 h
  simp only [Basic.none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k
  exact k.1.2

theorem none_used (hM : Mine x) {st : Step} (hu : x.usedStep s st 1 = false) (ht : st.attemptNo ≠ none) :
    ∀ run pub, .used s st run pub ∉ x.mem := by
  intro run pub k
  obtain rfl := hM.usedRun s st run pub k ht
  have : x.usedStep s st 1 = true := List.any_eq_true.2 ⟨_, k, by simp⟩
  rw [hu] at this
  cases this

theorem no_quiet {fs : List (Fact P A)} {z : Fact P A} (hq : ∀ z ∈ fs, quiet z = true) (hz : z ∈ fs)
    (hn : quiet z = false) : False := by
  rw [hq z hz] at hn
  cases hn

def PaysOk (x : Proc P A) (fs : List (Fact P A)) : Prop :=
  ∀ s l pay, (.made s l pay ∈ fs ∨ .got s l pay ∈ fs) → PayMade (withFacts x fs) s pay

theorem paysOk_quiet {fs : List (Fact P A)} (hq : ∀ z ∈ fs, quiet z = true) : PaysOk x fs := by
  intro s l pay h
  cases pay <;> first | trivial | (exfalso; rcases h with h | h <;> exact no_quiet hq h (by simp [quiet, echoPay]))

theorem mine_one (hM : Mine x) {z0 : Fact P A} {rest : List (Fact P A)} (hq : ∀ z ∈ rest, quiet z = true)
    (h1 : ∀ dg, z0 = .digestEchoed dg → ∀ dg', .digestEchoed dg' ∈ x.mem → dg.sid = dg'.sid → dg.st = dg'.st → False)
    (h2 : ∀ s st run j pf, z0 = .proofEchoed s st run j pf → ∀ pf', .proofEchoed s st run j pf' ∈ x.mem → False)
    (h3 : ∀ s st run pub, z0 = .used s st run pub → st.attemptNo ≠ none →
      run = 1 ∧ ∀ run' pub', .used s st run' pub' ∉ x.mem)
    (h5 : ∀ dg, z0 = .digestHeld dg → HoldOk x dg.sid (.digest dg))
    (h6 : ∀ s st run j pf, z0 = .proofHeld s st run j pf → HoldOk x s (.proofEcho st run j pf))
    (h7 : ∀ s st j pf, z0 = .proved s st 1 j pf →
      ∃ dg, pf.dg = some dg ∧ dg.sid = s ∧ dg.st = st ∧ .digestHeld dg ∈ x.mem)
    (h8 : ∀ s st run j pf, z0 = .endsOn s st run j pf → .proofHeld s st run j pf ∈ x.mem)
    (hj : ∀ s j sh, z0 ≠ .joined s j sh) (hp : ∀ s l pay, z0 ≠ .made s l pay ∧ z0 ≠ .got s l pay) :
    Mine (withFacts x (z0 :: rest)) ∧ PaysOk x (z0 :: rest) := by
  have hm : ∀ z ∈ x.mem, z ∈ (withFacts x (z0 :: rest)).mem := fun z hz => List.mem_append_right _ hz
  have tail : ∀ {z : Fact P A}, z ∈ z0 :: rest → quiet z = false → z = z0 := fun hz e => by
    rcases List.mem_cons.1 hz with rfl | hz
    · rfl
    · exact (no_quiet hq hz e).elim
  have pays : PaysOk x (z0 :: rest) := by
    intro s l pay k
    cases pay <;> first | trivial | (exfalso; rcases k with k | k <;> rcases List.mem_cons.1 k with e | k <;>
      first | exact (hp _ _ _).1 e.symm | exact (hp _ _ _).2 e.symm | exact no_quiet hq k (by simp [quiet, echoPay]))
  refine ⟨mine_extend hM (fun dg dg' k k' e1 e2 => ?_) (fun s st run j pf pf' k k' => ?_) (fun s st hs => ?_)
    (fun s l pay k => pays s l pay (Or.inl k)) (fun dg k => holdOk_mono hm (h5 dg (tail k rfl).symm))
    (fun s st run j pf k => holdOk_mono hm (h6 s st run j pf (tail k rfl).symm))
    (fun s st j pf k => ?_) (fun s st run j pf k => List.mem_append_right _ (h8 s st run j pf (tail k rfl).symm))
    (fun s j sh k => (hj s j sh (tail k rfl).symm).elim) (fun s st run pub k ht => ?_), pays⟩
  · have e := tail k rfl
    rcases List.mem_append.1 k' with k' | k'
    · exact Fact.digestEchoed.inj (e.trans (tail k' rfl).symm)
    · exact (h1 dg e.symm dg' k' e1 e2).elim
  · have e := tail k rfl
    rcases List.mem_append.1 k' with k' | k'
    · exact (Fact.proofEchoed.inj (e.trans (tail k' rfl).symm)).2.2.2.2
    · exact (h2 s st run j pf e.symm pf' k').elim
  · rw [List.countP_cons, List.countP_eq_zero.2 fun z hz => by rw [usedIn_quiet (hq z hz) hs]; simp, Nat.zero_add]
    by_cases hu : Fact.usedIn s st z0 = true
    · cases z0 <;> simp only [Fact.usedIn, decide_eq_true_eq, Bool.false_eq_true] at hu
      obtain ⟨rfl, rfl⟩ := hu
      rw [List.countP_eq_zero.2 fun z hz => ?_]
      · simp [Fact.usedIn]
      · cases z <;> simp only [Fact.usedIn, decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true]
        rintro ⟨rfl, rfl⟩
        exact (h3 _ _ _ _ rfl hs).2 _ _ hz
    · simp only [hu, Bool.false_eq_true, if_false, Nat.zero_add]
      exact hM.usedOnce s st hs
  · obtain ⟨dg, e1, e2, e3, e4⟩ := h7 s st j pf (tail k rfl).symm
    exact ⟨dg, e1, e2, e3, List.mem_append_right _ e4⟩
  · rcases List.mem_cons.1 k with e | k
    · exact (h3 s st run pub e.symm ht).1
    · exact (no_quiet hq k (quiet_used_attempt ht)).elim

theorem ite_quiet {p : Prop} [Decidable p] {l1 l2 : List (Fact P A)} (h1 : ∀ z ∈ l1, quiet z = true)
    (h2 : ∀ z ∈ l2, quiet z = true) : ∀ z ∈ (if p then l1 else l2), quiet z = true := by
  split
  · exact h1
  · exact h2

theorem members_nodup (s : Sid P A) : s.members.Nodup := (List.nodup_range' ..).filter _

theorem echoedDigest_none {st : Step} (h : x.echoedDigest s st = none) {dg : Digest P A}
    (hd : .digestEchoed dg ∈ x.mem) (hs : dg.sid = s) (ht : dg.st = st) : False := by
  have := List.findSome?_eq_none_iff.1 h _ hd
  simp [hs, ht] at this

theorem heldProof_mem {st : Step} {run j : ℕ} {pf : Proof P A} (h : x.heldProof s st run j = some pf) :
    .proofHeld s st run j pf ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  cases z <;> simp at e
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := e
  exact hz

theorem holdOk_of {y : ℕ × Share A} (hy : c.live x s = some y) {pay : Pay P A}
    (ht : s.t ≤ (s.members.filter fun h => x.has (.got s h pay)).length) : HoldOk x s pay := by
  refine ⟨⟨y.1, y.2, live_joined hy⟩, _, (members_nodup s).filter _, ht, fun h hh => ?_⟩
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hh
  exact ⟨h1, by simpa [Proc.has] using h2⟩

theorem echoDigest_ok (hM : Mine x) {j : ℕ} {dg : Digest P A} (hs : dg.sid = s)
    (hnew : ∀ dg', .digestEchoed dg' ∈ x.mem → dg.sid = dg'.sid → dg.st = dg'.st → False) :
    Mine (withFacts x (.digestEchoed dg :: toAll s j fun _ => .digest dg)) ∧
      PaysOk x (.digestEchoed dg :: toAll s j fun _ => .digest dg) := by
  have mem : ∀ {z : Fact P A}, z ∈ (Fact.digestEchoed dg :: toAll s j fun _ => Pay.digest dg) →
      z = .digestEchoed dg ∨ z = .got s j (.digest dg) ∨ ∃ l, z = .made s l (.digest dg) := fun k => by
    rcases List.mem_cons.1 k with e | k
    · exact Or.inl e
    · exact Or.inr (mem_toAll k)
  have hp : PayMade (withFacts x (.digestEchoed dg :: toAll s j fun _ => .digest dg)) s (.digest dg) :=
    ⟨List.mem_append_left _ (List.mem_cons_self ..), hs⟩
  have pays : PaysOk x (.digestEchoed dg :: toAll s j fun _ => .digest dg) := by
    intro s' l pay k
    rcases k with k | k <;> rcases mem k with e | e | ⟨l', e⟩ <;> cases e <;> exact hp
  refine ⟨mine_extend hM ?_ ?_ ?_ (fun s' l pay k => pays s' l pay (Or.inl k)) ?_ ?_ ?_ ?_ ?_ ?_, pays⟩
  · intro dg1 dg' k k' e1 e2
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
    rcases List.mem_append.1 k' with k' | k'
    · rcases mem k' with e' | e' | ⟨_, e'⟩ <;> cases e'
      rfl
    · exact (hnew dg' k' e1 e2).elim
  · intro s' st run j' pf pf' k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st hst
    rw [List.countP_eq_zero.2 fun z k => by rcases mem k with rfl | rfl | ⟨_, rfl⟩ <;> simp [Fact.usedIn],
      Nat.zero_add]
    exact hM.usedOnce s' st hst
  · intro dg1 k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st run j' pf k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st j' pf k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st run j' pf k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' j' sh k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st run pub k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e

theorem echoProof_ok (hM : Mine x) {j : ℕ} {st : Step} {run j0 : ℕ} {pf : Proof P A}
    (hnew : ∀ pf', .proofEchoed s st run j0 pf' ∈ x.mem → False) :
    Mine (withFacts x (.proofEchoed s st run j0 pf :: toAll s j fun _ => .proofEcho st run j0 pf)) ∧
      PaysOk x (.proofEchoed s st run j0 pf :: toAll s j fun _ => .proofEcho st run j0 pf) := by
  have mem : ∀ {z : Fact P A}, z ∈ (Fact.proofEchoed s st run j0 pf :: toAll s j fun _ => Pay.proofEcho st run j0 pf) →
      z = .proofEchoed s st run j0 pf ∨ z = .got s j (.proofEcho st run j0 pf) ∨
        ∃ l, z = .made s l (.proofEcho st run j0 pf) := fun k => by
    rcases List.mem_cons.1 k with e | k
    · exact Or.inl e
    · exact Or.inr (mem_toAll k)
  have hp : PayMade (withFacts x (.proofEchoed s st run j0 pf :: toAll s j fun _ => .proofEcho st run j0 pf)) s
      (.proofEcho st run j0 pf) := List.mem_append_left _ (List.mem_cons_self ..)
  have pays : PaysOk x (.proofEchoed s st run j0 pf :: toAll s j fun _ => .proofEcho st run j0 pf) := by
    intro s' l pay k
    rcases k with k | k <;> rcases mem k with e | e | ⟨l', e⟩ <;> cases e <;> exact hp
  refine ⟨mine_extend hM ?_ ?_ ?_ (fun s' l pay k => pays s' l pay (Or.inl k)) ?_ ?_ ?_ ?_ ?_ ?_, pays⟩
  · intro dg1 dg' k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st' run' j' pf1 pf' k k'
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
    rcases List.mem_append.1 k' with k' | k'
    · rcases mem k' with e' | e' | ⟨_, e'⟩ <;> cases e'
      rfl
    · exact (hnew pf' k').elim
  · intro s' st' hst
    rw [List.countP_eq_zero.2 fun z k => by rcases mem k with rfl | rfl | ⟨_, rfl⟩ <;> simp [Fact.usedIn],
      Nat.zero_add]
    exact hM.usedOnce s' st' hst
  · intro dg1 k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st' run' j' pf1 k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st' j' pf1 k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st' run' j' pf1 k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' j' sh k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e
  · intro s' st' run' pub k
    rcases mem k with e | e | ⟨_, e⟩ <;> cases e

theorem calc_ok (hM : Mine x) {a : Calc P A} (h : c.actCalc Faults.none au x a = some r) :
    Mine (withFacts x r.facts) ∧ PaysOk x r.facts := by
  have qOk : (∀ z ∈ r.facts, quiet z = true) → Mine (withFacts x r.facts) ∧ PaysOk x r.facts :=
    fun hq => ⟨mine_quiet hM hq, paysOk_quiet hq⟩
  have tq : ∀ {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A}, (∀ l, echoPay (pay l) = false) →
      ∀ z ∈ toAll s j pay, quiet z = true := fun hp => toAll_quiet hp
  have notAttempt : ∀ {F : Faults} {s : Sid P A} {pub : Pub P A} {st : Step}, c.modeOn F s pub st = .mul →
      st.attemptNo = none := fun hm => by
    by_contra ht
    exact attempt_not_mul ht hm
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Basic.none_apply,
    Bool.false_or, Bool.false_eq_true, if_false] at h
  case toKings s st =>
    obtain ⟨y, hy, pub, hg, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    refine mine_one hM (ite_quiet (by simp [quiet]) (tq fun _ => rfl)) (fun _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e ht => by cases e; exact ⟨rfl, none_used hM hguard.2 ht⟩) (fun _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  case showPts s st =>
    obtain ⟨y, hy, pub, hg, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    refine mine_one hM (ite_quiet (by simp [quiet]) (tq fun _ => rfl)) (fun _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e ht => by cases e; exact ⟨rfl, none_used hM hguard.2 ht⟩) (fun _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  case digestEcho s st =>
    obtain ⟨y, hy, pub, -, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hguard
    exact echoDigest_ok hM rfl fun dg' k e1 e2 => echoedDigest_none hguard.1 k e1.symm e2.symm
  case digestHold s st =>
    obtain ⟨y, hy, dg, hd, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hguard
    obtain ⟨-, hs, -⟩ := Calc.echoedDigest_mem hd
    refine mine_one (rest := []) hM (by simp) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ e => ?_) (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    cases e
    rw [hs]
    exact holdOk_of hy hguard.2
  case check s st =>
    obtain ⟨y, hy, pub, -, dg, hd, -, rfl⟩ := h
    obtain ⟨hdm, hs, hst⟩ := Calc.heldDigest_mem hd
    refine mine_one hM (tq fun _ => rfl) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => ?_) (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    cases e
    exact ⟨dg, by simp [Ctx.checkOn, Ctx.mkCheck], hs, hst, hdm⟩
  case proofEcho s st run j =>
    obtain ⟨y, hy, pub, -, pf, hpf, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hguard
    exact echoProof_ok hM fun pf' k => absurd (hguard.2 _ k) (by simp)
  case proofHold s st run j =>
    obtain ⟨y, hy, pf, -, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hguard
    refine mine_one (rest := []) hM (by simp) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ e => nomatch e) (fun _ _ _ _ _ e => ?_) (fun _ _ _ _ e => nomatch e)
      (fun _ _ _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    cases e
    exact holdOk_of hy hguard.2
  case endsShow s st run j =>
    obtain ⟨y, hy, pub, -, pf, hpf, -, rfl⟩ := h
    refine mine_one hM (tq fun _ => rfl) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ e => nomatch e) (fun _ _ _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ _ _ _ _ e => ?_) (fun _ _ _ e => nomatch e)
      fun _ _ _ => ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
    cases e
    exact heldProof_mem hpf
  case part s st =>
    obtain ⟨y, hy, pub, -, hguard, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    have ht := notAttempt hguard.1.1
    refine qOk fun z hz => ?_
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | ((hz | hz) | hz)
    · simp [quiet, ht]
    · exact ite_quiet (by simp [quiet]) (by simp [quiet]) z hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
      split <;> simp [quiet, echoPay]
    · exact ite_quiet (by simp [quiet]) (by simp [quiet]) z hz
  case mulSend s st salts =>
    obtain ⟨y, hy, pub, hg, -, rfl⟩ := h
    have ht : st.attemptNo = none := by
      rcases gate_mode hg with e | ⟨-, e⟩
      · cases e
      · exact notAttempt e
    refine qOk fun z hz => ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [quiet, ht]
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [quiet]
    split at hz
    · exact ite_quiet (by simp [quiet]) (by simp [quiet]) z hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact tq (fun _ => rfl) z hz
      · exact tq (fun _ => rfl) z hz
  case king s st js m =>
    obtain ⟨y, hy, -, rfl⟩ := h
    exact qOk (List.forall_mem_cons.2 ⟨rfl, tq fun _ => rfl⟩)
  case kingSum s st =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    exact qOk (List.forall_mem_cons.2 ⟨rfl, tq fun _ => rfl⟩)
  case mulKing s st js m =>
    obtain ⟨y, hy, pub, -, zs, -, -, rfl⟩ := h
    refine qOk (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨fun z hz => ?_, tq fun _ => rfl⟩⟩)
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    rfl
  case take s st js =>
    obtain ⟨y, hy, pub, -, dg, -, zs, -, -, rfl⟩ := h
    refine qOk (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, fun z hz => ?_⟩⟩)
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    rfl
  all_goals
    obtain ⟨y, hy, -, rfl⟩ := h
    exact qOk (List.forall_mem_singleton.2 rfl)

end Acts

section Other

variable {c : Ctx K A P} {au : P → Signed P A → Bool} {r : Res P A}

theorem quiet_ite {p : Prop} [Decidable p] {a b : Fact P A} :
    quiet (if p then a else b) = if p then quiet a else quiet b := by
  split <;> rfl

theorem deal_quiet {a : DealAct P A} (h : c.actDealing Faults.none au x a = some r) :
    (∀ z ∈ r.facts, quiet z = true) ∧ r.posts = [] := by
  cases a <;>
    simp only [Ctx.actDealing, Ctx.actDeal, Ctx.actGood, Ctx.actState, Ctx.actAsk, Ctx.actAnswer, Ctx.actForward,
      Ctx.actRebuild, Ctx.actConfirm, Ctx.actHelp, Ctx.actRelay, Ctx.actHelped, Option.bind_eq_some_iff] at h <;>
    obtain ⟨y, hy, h⟩ := h <;>
    (repeat' (first
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (simp only [Option.bind_eq_some_iff] at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (cases h))) <;>
    refine ⟨?_, rfl⟩ <;>
    simp only [toAll, toPosition, Ctx.goodFacts, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      quiet_ite] <;>
    simp [quiet, echoPay]

theorem party_of_positionIn {s : Sid P A} {p : P} {j : ℕ} (h : positionIn s.committee p = some j) : s.party j = some p := by
  simp only [positionIn, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hp, rfl⟩ := h
  simp [Sid.party, Committee.party, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hp)]

structure ActOk (c : Ctx K A P) (x : Proc P A) (r : Res P A) : Prop where
  mine : Mine (withFacts x r.facts)
  pays : PaysOk x r.facts
  got : ∀ s l pay, .got s l pay ∈ r.facts → echoPay pay = true → ∃ y, c.live x s = some y ∧ l = y.1
  posts : ∀ q fr, (q, Msg.frame fr) ∈ r.posts → echoPay fr.pay = true →
    (∃ sh, .joined fr.sid fr.src sh ∈ x.mem) ∧ PayMade x fr.sid fr.pay

theorem actOk_quiet (hM : Mine x) (hq : ∀ z ∈ r.facts, quiet z = true)
    (hp : ∀ q fr, (q, Msg.frame fr) ∈ r.posts → echoPay fr.pay = false) : ActOk c x r :=
  ⟨mine_quiet hM hq, paysOk_quiet hq, fun _ _ _ k e => by have := hq _ k; simp [quiet, e] at this,
    fun q fr k e => by rw [hp q fr k] at e; cases e⟩

theorem act_ok (hM : Mine x) {b : Local P A} (h : c.act Faults.none au x b = some r) : ActOk c x r := by
  cases b with
  | deal a =>
    obtain ⟨hq, hp⟩ := deal_quiet h
    exact actOk_quiet hM hq fun q fr k => by simp [hp] at k
  | arith a =>
    simp only [Ctx.act] at h
    obtain ⟨hm, hpay⟩ := calc_ok hM h
    obtain ⟨y, hy, hA⟩ := Calc.adds h
    refine ⟨hm, hpay, fun s l pay k _ => ?_, fun q fr k => by simp [hA.posts] at k⟩
    obtain ⟨rfl, rfl⟩ := hA.got k
    exact ⟨y, hy, rfl⟩
  | attempts a =>
    simp only [Ctx.act] at h
    obtain ⟨s, b, y, j, sg, -, -, -, rfl⟩ := Calc.attempt_adds h
    exact actOk_quiet hM (by simp [quiet]) fun q fr k => by simp at k
  | out a =>
    obtain ⟨h1, h2, -⟩ := Output.actOut_adds h
    refine actOk_quiet hM (fun z hz => ?_) fun q fr k => absurd rfl (h2 _ k fr)
    have := h1 z hz
    cases z <;> simp_all [Output.OutFact, quiet, Step.attemptNo]
  | join s =>
    simp only [Ctx.act, Ctx.actJoin, Option.bind_eq_some_iff] at h
    obtain ⟨j, hj, sh, -, h⟩ := h
    simp only [Basic.none_apply, Bool.false_eq_true, if_false] at hj h
    split at h
    swap
    · cases h
    obtain rfl := Option.some.inj h
    have mem : ∀ {z : Fact P A}, z ∈ [Fact.joined s j sh] → z = .joined s j sh := fun k => List.mem_singleton.1 k
    refine ⟨mine_extend hM (fun _ _ k => by cases mem k) (fun _ _ _ _ _ _ k => by cases mem k)
      (fun s' st hst => by simp [Fact.usedIn, hM.usedOnce s' st hst]) (fun _ _ _ k => by cases mem k)
      (fun _ k => by cases mem k) (fun _ _ _ _ _ k => by cases mem k) (fun _ _ _ _ k => by cases mem k)
      (fun _ _ _ _ _ k => by cases mem k) (fun s' j' sh' k => by cases mem k; exact party_of_positionIn hj)
      (fun _ _ _ _ k => by cases mem k), fun s' l pay k => (by rcases k with k | k <;> cases mem k),
      fun s' l pay k => (by cases mem k), fun q fr k => ?_⟩
    simp only [List.mem_filterMap, List.mem_filter, framed, Option.map_eq_some_iff, Prod.mk.injEq] at k
    obtain ⟨l, -, q', -, rfl, e⟩ := k
    cases e
    simp [echoPay]
  | echo s k =>
    simp only [Ctx.act, Ctx.actEcho, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, e, -, -, rfl⟩ := h
    exact actOk_quiet hM (List.forall_mem_cons.2 ⟨rfl, toAll_quiet fun _ => rfl⟩) fun q fr k => by simp at k
  | hold s k =>
    simp only [Ctx.act, Ctx.actHold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, e, -, -, rfl⟩ := h
    exact actOk_quiet hM (by simp [quiet]) fun q fr k => by simp at k
  | send s l pay =>
    simp only [Ctx.act, Ctx.actSend, Basic.none_apply, Bool.false_eq_true, if_false, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, List.append_nil, Option.some.injEq] at h
    obtain ⟨y, hy, hg, rfl⟩ := h
    simp only [Bool.and_eq_true] at hg
    have hm : .made s l pay ∈ x.mem := by simpa [Proc.has] using hg.1.1
    refine ⟨mine_quiet hM (by simp [quiet]), paysOk_quiet (by simp [quiet]), fun _ _ _ k => by simp at k,
      fun q fr k _ => ?_⟩
    simp only [framed, Option.mem_toList, Option.map_eq_some_iff, Prod.mk.injEq] at k
    obtain ⟨q', -, rfl, e⟩ := k
    cases e
    exact ⟨⟨y.2, live_joined hy⟩, hM.made s l pay hm⟩

theorem take_kinds {F : Faults} {q : P} {m : Msg P A} {z : Fact P A} (hz : z ∈ c.take F au x q m) :
    (∃ s i H, z = .first s i H) ∨ (∃ s h pay, z = .got s h pay) ∨ ∃ q' s v, z = .given q' s v := by
  cases m with
  | frame fr =>
    simp only [Ctx.take, Ctx.takeFrame] at hz
    split at hz
    · split at hz
      · split at hz
        · exact Or.inr (Or.inl ⟨_, _, _, List.mem_singleton.1 hz⟩)
        · simp at hz
      · split at hz
        · split at hz
          · split at hz
            · rcases List.mem_cons.1 hz with e | hz
              · exact Or.inl ⟨_, _, _, e⟩
              · exact Or.inr (Or.inl ⟨_, _, _, List.mem_singleton.1 hz⟩)
            · split at hz
              · exact Or.inr (Or.inl ⟨_, _, _, List.mem_singleton.1 hz⟩)
              · simp at hz
          · exact Or.inr (Or.inl ⟨_, _, _, List.mem_singleton.1 hz⟩)
        · simp at hz
    · simp at hz
  | give s j v =>
    simp only [Ctx.take, Ctx.takeGive] at hz
    split at hz
    · exact Or.inr (Or.inr ⟨_, _, _, List.mem_singleton.1 hz⟩)
    · simp at hz
  | obj q' b => simp [Ctx.take] at hz

theorem take_got {q : P} {m : Msg P A} {s : Sid P A} {h : ℕ} {pay : Pay P A}
    (hz : .got s h pay ∈ c.take Faults.none au x q m) :
    ∃ fr, m = .frame fr ∧ fr.sid = s ∧ fr.src = h ∧ fr.pay = pay ∧ s.party h = some q := by
  cases m with
  | frame fr =>
    simp only [Ctx.take, Ctx.takeFrame, Basic.none_apply, Bool.false_or] at hz
    split at hz
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have e : fr.sid = s ∧ fr.src = h ∧ fr.pay = pay := by
        split at hz
        · split at hz
          · obtain ⟨rfl, rfl, rfl⟩ := Fact.got.inj (List.mem_singleton.1 hz)
            exact ⟨rfl, rfl, rfl⟩
          · simp at hz
        · split at hz
          · split at hz
            · split at hz
              · rcases List.mem_cons.1 hz with e | hz
                · cases e
                · obtain ⟨rfl, rfl, rfl⟩ := Fact.got.inj (List.mem_singleton.1 hz)
                  exact ⟨rfl, rfl, rfl⟩
              · split at hz
                · obtain ⟨rfl, rfl, rfl⟩ := Fact.got.inj (List.mem_singleton.1 hz)
                  exact ⟨rfl, rfl, rfl⟩
                · simp at hz
            · obtain ⟨rfl, rfl, rfl⟩ := Fact.got.inj (List.mem_singleton.1 hz)
              exact ⟨rfl, rfl, rfl⟩
          · simp at hz
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨fr, rfl, rfl, rfl, rfl, hg.1.2⟩
    · simp at hz
  | give s0 j v =>
    simp only [Ctx.take, Ctx.takeGive] at hz
    split at hz <;> simp at hz
  | obj q' b => simp [Ctx.take] at hz

theorem take_mine {F : Faults} (hM : Mine x) {q : P} {m : Msg P A} : Mine (withFacts x (c.take F au x q m)) := by
  have k : ∀ {z : Fact P A}, z ∈ c.take F au x q m →
      (∃ s i H, z = .first s i H) ∨ (∃ s h pay, z = .got s h pay) ∨ ∃ q' s v, z = .given q' s v := take_kinds
  refine mine_extend hM ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (intro _ _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | (intro _ _ _ _ _ _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | (intro _ _ _ _ _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | (intro _ _ _ _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | (intro _ _ _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | (intro _ z; rcases k z with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e)
    | skip
  intro s st hst
  rw [List.countP_eq_zero.2 fun z hz => by
    rcases k hz with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Fact.usedIn], Nat.zero_add]
  exact hM.usedOnce s st hst

end Other

section Reach

variable {c : Ctx K A P} {σ σ' : State P A}

theorem mine_congr (hM : Mine x) (hm : x'.mem = x.mem) (hp : x'.party = x.party) : Mine x' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hm, hp] <;>
    first
    | exact h1 | exact h2 | exact h3 | exact h9 | exact h10
    | exact fun s l pay k => payMade_mono (fun z k => hm ▸ k) (h4 s l pay k)
    | exact fun dg k => holdOk_mono (fun z k => hm ▸ k) (h5 dg k)
    | exact fun s st run j pf k => holdOk_mono (fun z k => hm ▸ k) (h6 s st run j pf k)
    | exact h7 | exact h8

theorem mine_nil (hx : x.mem = []) : Mine x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx]

structure Inv (c : Ctx K A P) (σ : State P A) : Prop where
  mine : ∀ x ∈ σ.procs, Mine x
  got : ∀ x ∈ σ.procs, ∀ s h pay, .got s h pay ∈ x.mem → echoPay pay = true → c.honest s h = true →
    ∃ y ∈ σ.procs, s.party h = some y.party ∧ (∃ sh, .joined s h sh ∈ y.mem) ∧ PayMade y s pay
  net : ∀ e ∈ σ.net, ∀ fr, e.x.2 = .frame fr → echoPay fr.pay = true →
    ∃ y ∈ σ.procs, y.party = e.p ∧ (∃ sh, .joined fr.sid fr.src sh ∈ y.mem) ∧ PayMade y fr.sid fr.pay

theorem lift {F : Faults} {act : Act P A} (h : c.step F act σ = some σ') {y : Proc P A} (hy : y ∈ σ.procs)
    {s : Sid P A} {h0 : ℕ} {pay : Pay P A} (hj : ∃ sh, .joined s h0 sh ∈ y.mem) (hp : PayMade y s pay) :
    ∃ y' ∈ σ'.procs, y'.party = y.party ∧ (∃ sh, .joined s h0 sh ∈ y'.mem) ∧ PayMade y' s pay := by
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨y', hy', hl⟩ := Basic.step_later h ha
  obtain ⟨sh, k⟩ := hj
  exact ⟨y', List.mem_of_getElem? hy', hl.party, ⟨sh, hl.mem _ k⟩, payMade_mono hl.mem hp⟩

theorem inv_step (I : Inv c σ) {act : Act P A} (h : c.step Faults.none act σ = some σ') : Inv c σ' := by
  refine ⟨fun x' hx' => ?_, fun x' hx' s h0 pay k he hon => ?_, fun e he fr hf hp => ?_⟩
  · obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
    cases hn : σ.procs[a]? with
    | none => exact mine_nil (Basic.step_new h hn ha).2.2.1
    | some x =>
      have hM := I.mine x (List.mem_of_getElem? hn)
      rcases Basic.step_row h hn ha with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
      · exact hM
      · exact mine_congr hM rfl rfl
      · cases act with
        | approve b t =>
          obtain ⟨-, -, rfl⟩ := hA
          exact mine_quiet hM (by simp [quiet])
        | loc b l =>
          obtain ⟨-, r, hr, rfl⟩ := hA
          exact (act_ok hM hr).mine
        | arrive b idx =>
          obtain ⟨-, m, -, -, rfl⟩ := hA
          exact take_mine hM
        | inject b q m =>
          obtain ⟨-, -, rfl⟩ := hA
          exact take_mine hM
        | _ => exact hA.elim
      · exact mine_congr hM rfl rfl
  · obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
    rcases Basic.mem_origin h ha k with ⟨x, hx, k⟩ | ⟨x, fs, hrun, hA, k⟩
    · obtain ⟨y, hy, e1, e2, e3⟩ := I.got x (List.mem_of_getElem? hx) s h0 pay k he hon
      obtain ⟨y', hy', e4, e5, e6⟩ := lift h hy e2 e3
      exact ⟨y', hy', e4 ▸ e1, e5, e6⟩
    · have hxm := List.mem_of_getElem? (Basic.running_some.1 hrun).1
      have hM := I.mine x hxm
      cases act with
      | approve b t =>
        obtain ⟨-, -, rfl⟩ := hA
        simp at k
      | loc b l =>
        obtain ⟨rfl, r, hr, rfl⟩ := hA
        obtain ⟨y, hy, rfl⟩ := (act_ok hM hr).got s _ pay k he
        obtain ⟨x1, r1, hrun1, hr1, rfl⟩ := Basic.step_loc h
        obtain rfl : x = x1 := Option.some.inj (hrun.symm.trans hrun1)
        obtain rfl : r = r1 := Option.some.inj (hr.symm.trans hr1)
        refine ⟨withFacts x r.facts, List.mem_of_getElem? (Basic.add_self r hrun), hM.joined s y.1 y.2 (live_joined hy),
          ⟨y.2, List.mem_append_right _ (live_joined hy)⟩, (act_ok hM hr).pays s y.1 pay (Or.inr k)⟩
      | arrive b idx =>
        obtain ⟨rfl, m, hm, hmx, rfl⟩ := hA
        obtain ⟨fr, e1, rfl, rfl, rfl, e5⟩ := take_got k
        obtain ⟨y, hy, e6, e7, e8⟩ := I.net m (List.mem_of_getElem? hm) fr e1 he
        obtain ⟨y', hy', e9, e10, e11⟩ := lift h hy e7 e8
        exact ⟨y', hy', by rw [e5, e9, e6], e10, e11⟩
      | inject b q m =>
        obtain ⟨rfl, hq, rfl⟩ := hA
        obtain ⟨fr, -, rfl, rfl, rfl, e5⟩ := take_got k
        simp only [Basic.none_apply, Bool.false_or] at hq
        simp [Ctx.honest, e5, hq] at hon
      | _ => exact hA.elim
  · obtain ⟨l, hl, hnew⟩ := Basic.net_origin h
    rw [hl] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨y, hy, e1, e2, e3⟩ := I.net e he fr hf hp
      obtain ⟨y', hy', e4, e5, e6⟩ := lift h hy e2 e3
      exact ⟨y', hy', e4.trans e1, e5, e6⟩
    · obtain ⟨b, x, r, rfl, hrun, hr, he1, he2⟩ := hnew e he
      have hM := I.mine x (List.mem_of_getElem? (Basic.running_some.1 hrun).1)
      have hpost : (e.x.1, Msg.frame fr) ∈ r.posts := by rw [← hf]; exact he2
      obtain ⟨⟨sh, hj⟩, hpm⟩ := (act_ok hM hr).posts _ fr hpost hp
      obtain ⟨x1, r1, hrun1, hr1, rfl⟩ := Basic.step_loc h
      obtain rfl : x = x1 := Option.some.inj (hrun.symm.trans hrun1)
      obtain rfl : r = r1 := Option.some.inj (hr.symm.trans hr1)
      exact ⟨withFacts x r.facts, List.mem_of_getElem? (Basic.add_self r hrun), he1.symm,
        ⟨sh, List.mem_append_right _ hj⟩, payMade_mono (fun z k => List.mem_append_right _ k) hpm⟩

theorem inv_reach (c : Ctx K A P) : ∀ σ, c.Reachable Faults.none σ → Inv c σ :=
  Basic.reach_induct c Faults.none ⟨by simp [State.init], by simp [State.init], by simp [State.init]⟩
    fun _ _ _ _ I h => inv_step I h

end Reach

section Quorum

theorem positions_map_party {α : Type} (r : List α) :
    (List.range' 1 r.length).map (fun j => r[j - 1]?) = r.map some := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_range', List.getElem?_eq_getElem (by simpa using h2 : i < r.length)]

theorem members_corrupt (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true) :
    s.members.countP (fun h => !c.honest s h) ≤ s.f := by
  have h1 : s.members.countP (fun h => !c.honest s h) ≤ s.positions.countP (fun h => !c.honest s h) :=
    List.filter_sublist.countP_le
  have h2 : s.positions.countP (fun h => !c.honest s h) = s.committee.ps.countP c.cor := by
    rw [List.countP_congr (q := fun j => (s.committee.ps[j - 1]?).any c.cor)]
    · have e : (fun j => Option.any c.cor s.committee.ps[j - 1]?) =
          (fun o : Option P => o.any c.cor) ∘ (fun j => s.committee.ps[j - 1]?) := rfl
      rw [e, ← List.countP_map, Sid.positions, Sid.n, Committee.n, positions_map_party, List.countP_map]
      rfl
    · intro j hj
      have hj' := List.mem_range'_1.1 hj
      have hlt : j - 1 < s.committee.ps.length := by simp only [Sid.n, Committee.n] at hj'; omega
      simp [Ctx.honest, Sid.party, Committee.party, show j ≠ 0 by omega, List.getElem?_eq_getElem hlt]
  have h3 : s.committee.ps.countP c.cor ≤ s.f := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [List.countP_eq_length_filter]
    exact hr.2
  omega

theorem honest_common (c : Ctx K A P) {s : Sid P A} (hr : c.committeeOk s.committee = true)
    (ho : Ctx.openOk Faults.none s = true) {hs hs' : List ℕ} (h1 : hs.Nodup) (h2 : ∀ h ∈ hs, h ∈ s.members)
    (h3 : s.t ≤ hs.length) (h1' : hs'.Nodup) (h2' : ∀ h ∈ hs', h ∈ s.members) (h3' : s.t ≤ hs'.length) :
    ∃ h, h ∈ hs ∧ h ∈ hs' ∧ c.honest s h = true := by
  have hro := hr
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hro
  simp only [Ctx.openOk, Basic.none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ho
  have hn : s.members.length + s.f < 2 * s.t :=
    Committee.overlap (r := s.committee) hro.1.1.2.2.1 ho.2
  obtain ⟨h, k1, k2, k3⟩ := quorum_inter_good (fun h => !c.honest s h) hn (members_nodup s)
    (members_corrupt c hr) h1 h2 h3 h1' h2' h3'
  exact ⟨h, k1, k2, by simpa using k3⟩

theorem held_common (c : Ctx K A P) (hP : c.Always State.OneProcess) (hJ : c.Always c.JoinedOk) (hG : c.Good)
    {σ : State P A}
    (hσ : c.Reachable Faults.none σ) {x x' : Proc P A} (hx : x ∈ σ.procs) (hx' : x' ∈ σ.procs) {s : Sid P A}
    {p p' : Pay P A} (he : echoPay p = true) (he' : echoPay p' = true) (hh : HoldOk x s p) (hh' : HoldOk x' s p') :
    ∃ y ∈ σ.procs, PayMade y s p ∧ PayMade y s p' := by
  have I := inv_reach c σ hσ
  obtain ⟨⟨j, sh, hj⟩, hs, k1, k2, k3⟩ := hh
  obtain ⟨-, hs', k1', k2', k3'⟩ := hh'
  obtain ⟨hr, -, ho, -⟩ := hJ hG σ hσ s ⟨j, sh, x, hx, hj⟩
  obtain ⟨h, m1, m2, hon⟩ := honest_common c hr ho k1 (fun h k => (k3 h k).1) k2 k1' (fun h k => (k3' h k).1) k2'
  obtain ⟨y, hy, -, ⟨sy, jy⟩, py⟩ := I.got x hx s h p (k3 h m1).2 he hon
  obtain ⟨y', hy', -, ⟨sy', jy'⟩, py'⟩ := I.got x' hx' s h p' (k3' h m2).2 he' hon
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hy
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy'
  obtain ⟨rfl, -, -⟩ := hP hG σ hσ a b y y' ha hb s h sy h sy' jy jy' (Or.inl rfl)
  obtain rfl : y = y' := Option.some.inj (ha.symm.trans hb)
  exact ⟨y, hy, py, py'⟩

end Quorum

end Echo

end Opening

namespace Ctx

open Gyre.Async.Opening Gyre.Async.Opening.Echo

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)

theorem always_oneDigest (hP : c.Always State.OneProcess) (hJ : c.Always c.JoinedOk) : c.Always State.OneDigest := by
  intro hG σ hσ
  have I := inv_reach c σ hσ
  refine ⟨fun dg dg' ⟨x, hx, k⟩ ⟨x', hx', k'⟩ es et => ?_, fun x hx s st j pf k => (I.mine x hx).proved s st j pf k⟩
  have hh' := (I.mine x' hx').digestHeld dg' k'
  rw [← es] at hh'
  obtain ⟨y, hy, ⟨p1, -⟩, ⟨p2, -⟩⟩ := held_common c hP hJ hG hσ hx hx' rfl rfl ((I.mine x hx).digestHeld dg k) hh'
  exact (I.mine y hy).digestOnce dg dg' p1 p2 es et

theorem always_oneProof (hP : c.Always State.OneProcess) (hJ : c.Always c.JoinedOk) : c.Always State.OneProof := by
  intro hG σ hσ
  have I := inv_reach c σ hσ
  refine ⟨fun s st run j pf pf' ⟨x, hx, k⟩ ⟨x', hx', k'⟩ => ?_,
    fun x hx s st run j pf k => (I.mine x hx).endsOn s st run j pf k⟩
  obtain ⟨y, hy, p1, p2⟩ := held_common c hP hJ hG hσ hx hx' rfl rfl ((I.mine x hx).proofHeld s st run j pf k)
    ((I.mine x' hx').proofHeld s st run j pf' k')
  exact (I.mine y hy).proofOnce s st run j pf pf' p1 p2

end Ctx

end Gyre.Async
