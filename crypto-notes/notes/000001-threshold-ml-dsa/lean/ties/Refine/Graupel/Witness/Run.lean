import Refine.Graupel.Witness.Statement
import Refine.Graupel.Proof.Start
import Refine.Graupel.Proof.OpenCoin
import Refine.Graupel.Proof.Finish
import Refine.Graupel.Proof.Open
import Refine.Graupel.Proof.Share
import Refine.Graupel.Proof.Respond
/-! # An honest party runs through a batch -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Refine.Graupel

theorem ok_of {α : Type} {f : Result α} {P : α → Prop} (h : f ⦃ y => P y ⦄) : ∃ y, f = .ok y ∧ P y :=
  (spec_equiv_exists f P).mp h
/-- A slice with the given bytes. -/
def slice (x : Bytes) (h : x.length ≤ Usize.max) : Slice U8 := .from (unbytes x) (by simpa using h)
@[simp] theorem bytes_slice (x : Bytes) (h) : bytes (slice x h).val = x := by simp [slice]
theorem fits {n : ℕ} (h : n ≤ 2 ^ 32 - 1) : n ≤ Usize.max := h.trans usize_big

variable (C : Setting) (s : State C.E) (r : ℕ)
/-- The first state of a party. -/
def first : State C.E := ⟨C.p, fun _ => .idle, fun _ => none⟩

theorem taskBytes_length (h : Digest) (t : Task) : (taskBytes h t).length ≤ 2 ^ 32 - 1 := by
  simp only [taskBytes, List.length_append, List.length_ofFn, List.length_singleton, numbers_length]
  have := card_le t.signers; omega

/-- B1: the party commits to its piece of the coin. -/
theorem start_ok (hP : Parties) (k : key.KeyShare) (t : Task) (seed : Str 48#usize)
    (hs : s.secrets = C.p) (hr : s.run r = .idle) (hk : C.HoldsShare k) (ht : k.group.table = C.table.hash)
    (h1 : C.p.id ∈ t.signers) (h2 : C.p.T ≤ #t.signers) (h3 : ∀ j ∈ t.signers, j.val < C.p.N) :
    let y := C.step s r (.start t) (fixed 48 seed.val)
    ∃ st m, @party.start C.X _ k C.table (slice (taskBytes C.p.handle t) (fits (taskBytes_length _ _))) seed =
      .ok (.Ok (st, m)) ∧ reply 0 y.1 = some (bytes m.val) ∧ C.Committed st (y.2.run r) := by
  intro y
  have hy : y = _ := step_start C s r hs hr t (fixed 48 seed.val)
  rw [if_pos ⟨h1, h2, h3⟩] at hy
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).1 k _ seed hk hr |>.1 t (bytes_slice _ _))
  rcases out with ⟨st, m⟩ | k'
  · exact ⟨st, m, e, ho.1, ho.2.1⟩
  · exfalso
    have : y.1 ≠ .refused := by rw [hy]; simp
    simp only at ho
    rw [if_neg this] at ho
    exact ho.2 ht

/-- The openers of the honest run: the party's own, and 0 for each other signer. -/
def openers (t : Task) (own : Opener) : ByParty Opener := fun j => if j ∈ t.signers then some (if j = C.p.id then own else 0) else none
/-- The commitments that those openers open. -/
def commitments (t : Task) (tid : Digest) (own : Opener) : ByParty Digest :=
  fun j => (openers C t own j).map fun o => (C.O (.coinCommit tid j o)).1
theorem on_openers (t : Task) (own : Opener) : On (· ∈ t.signers) (openers C t own) := fun j => by
  unfold openers; split <;> simp_all
theorem on_commitments (t : Task) (tid : Digest) (own : Opener) : On (· ∈ t.signers) (commitments C t tid own) := fun j => by
  simpa [commitments] using on_openers C t own j
theorem row_length_le {m : ℕ} (t : Task) (L : ByParty (Fin m → Fin 256)) (h : On (· ∈ t.signers) L) :
    (row (entries L)).length ≤ m * 128 := by
  rw [row_length, entries_length h]; exact Nat.mul_le_mul_left _ (card_le _)

/-- B2: the party opens its piece of the coin. -/
theorem open_coin_ok (hP : Parties) (hs : s.secrets = C.p) {t string tid o}
    (hr : s.run r = .coinCommitted t string tid o (C.O (.coinCommit tid C.p.id o)).1) (hin : C.p.id ∈ t.signers)
    (st : party.CoinCommitted) (hst : C.Committed st (s.run r)) :
    let L := commitments C t tid o
    let y := C.step s r (.coinCommitments L)
    ∃ x st' m, party.CoinCommitted.open_coin st x = .ok (.Ok (st', m)) ∧ bytes x.val = row (entries L) ∧
      reply 0 y.1 = some (bytes m.val) ∧ C.Opened st' (y.2.run r) := by
  intro L y
  have hL : L C.p.id = some (C.O (.coinCommit tid C.p.id o)).1 := by simp [L, commitments, openers, hin]
  have hy : y = _ := step_coinCommitments C s r hs hr L
  rw [if_pos ⟨on_commitments C t tid o, hL⟩] at hy
  let x := slice (row (entries L)) (fits ((row_length_le t L (on_commitments C t tid o)).trans (by norm_num)))
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.1 st x t string tid o _ hr hst |>.1 L (on_commitments C t tid o) (bytes_slice _ _))
  rcases out with ⟨st', m⟩ | k'
  · exact ⟨x, st', m, e, bytes_slice _ _, ho⟩
  · exfalso; change y.1 = _ ∧ _ at ho; rw [hy] at ho; simp at ho

theorem openers_own (t : Task) (own : Opener) (h : C.p.id ∈ t.signers) : openers C t own C.p.id = some own := by
  simp [openers, h]
theorem commitments_open (t : Task) (tid : Digest) (own : Opener) :
    ∀ j, ∀ v ∈ openers C t own j, commitments C t tid own j = some (C.O (.coinCommit tid j v)).1 := by
  intro j v hv; simp only [Option.mem_def] at hv; simp [commitments, hv]

theorem commitW_commit (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : C.E.Block) (s : Seed) :
    ∃ r, (value (answers C.O C.F C.p.keys) s (commitW C.p S string rid a b)).1.opener = r ∧
      (value (answers C.O C.F C.p.keys) s (commitW C.p S string rid a b)).2.1 = (C.O (.wCommit rid a C.p.id r)).1 := by
  refine ⟨C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .wOpener ⟨rid, a, 0⟩), ?_, ?_⟩ <;>
    simp only [commitW, value_bind, value_pure] <;> rfl

/-- B3 in the model, on the honest openers, when every block passes and no batch has the identifier: the party commits
to w for each attempt, and keeps for each its opener and its commitment. -/
theorem step_coinOpeners (hs : s.secrets = C.p) {t string tid own} (hin : C.p.id ∈ t.signers)
    (hr : s.run r = .coinOpened t string tid own (commitments C t tid own)) (pass : ∀ α, C.E.passes (C.E.eval C.p.table α))
    (fresh : ∀ rid, s.batch rid = none) :
    ∃ rid z kept, C.step s r (.coinOpeners (openers C t own)) =
      (.commitments rid z, (s.put r (.bound rid)).store rid (.committed t kept)) ∧ On t.Has kept ∧
      ∀ a, ∀ v ∈ kept a, v.2 = (C.O (.wCommit rid a C.p.id v.1.opener)).1 := by
  obtain ⟨p, run, batch⟩ := s
  obtain rfl : p = C.p := hs
  simp only at hr fresh
  simp only [Setting.step, _root_.Graupel.step, hr, on_openers C t own, openers_own C t own hin, and_self, not_true,
    if_false, value_bind]
  rw [value_openAll _ _ _ _ _ _ _ _ (on_commitments C t tid own) (on_openers C t own)]
  rw [if_pos (show ∀ j, ∀ v ∈ openers C t own j, commitments C t tid own j =
    some (value (answers C.O C.F C.p.keys) 0 (oracle (Oracle.coinCommit tid j v))).1 from commitments_open C t tid own)]
  simp only [value_bind, value_pure, value_each, value_hash, value_mapM, fresh, List.forall_mem_ofFn_iff, pass,
    implies_true, true_and, if_true, value_forEach]
  refine ⟨_, _, _, rfl, fun a => ?_, fun a v hv => ?_⟩
  · simp only [Option.isSome_map, Task.Has, List.getElem?_ofFn]
    split <;> simp <;> omega
  · rw [Option.mem_def, Option.map_map] at hv
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hv
    dsimp only [Function.comp_apply]
    obtain ⟨r', h1, h2⟩ := commitW_commit C t.signers string _ a b 0
    rw [h1]; exact h2

theorem openers_length_le (t : Task) (own : Opener) : (row (entries (openers C t own))).length ≤ 2 ^ 32 - 1 :=
  (row_length_le t _ (on_openers C t own)).trans (by norm_num)

/-- B3: the party tosses the coin, evaluates the blocks and commits to w for each attempt. -/
theorem commit_nonces_ok (hP : Parties) (hs : s.secrets = C.p) {t string tid own} (hin : C.p.id ∈ t.signers)
    (hr : s.run r = .coinOpened t string tid own (commitments C t tid own)) (pass : ∀ α, C.E.passes (C.E.eval C.p.table α))
    (fresh : ∀ rid, s.batch rid = none) (st : party.CoinOpened) (hst : C.Opened st (s.run r)) :
    ∃ x st' m kept, @party.CoinOpened.commit_nonces C.X _ _ _ C.I st C.table x = .ok (.Ok (st', m)) ∧
      (C.step s r (.coinOpeners (openers C t own))).2 =
        (s.put r (.bound (dig st'.batch))).store (dig st'.batch) (.committed t kept) ∧ On t.Has kept ∧
      (∀ a, ∀ v ∈ kept a, v.2 = (C.O (.wCommit (dig st'.batch) a C.p.id v.1.opener)).1) ∧
      C.Bound st' (some (.committed t kept)) := by
  obtain ⟨rid, z, kept, hy, hk, hc⟩ := step_coinOpeners C s r hs hin hr pass fresh
  let x := slice (row (entries (openers C t own))) (fits (openers_length_le C t own))
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.2.1 st x t string tid own _ hr hst |>.1 (openers C t own)
    (on_openers C t own) (bytes_slice _ _))
  rcases out with ⟨st', m⟩ | k'
  · simp only at ho
    rw [if_pos (fresh _), hy] at ho
    obtain ⟨-, h1, h2⟩ := ho
    simp only [State.store, State.put, Function.update_self] at h1
    obtain rfl : rid = dig st'.batch := by simpa using h1
    simp only [State.store, Function.update_self] at h2
    exact ⟨x, st', m, kept, e, by rw [hy], hk, hc, h2⟩
  · exfalso; change _ ∧ _ at ho; rw [hy] at ho; simp at ho

/-- The bodies that the coordinator returns in the honest run: each attempt's commitments, of which the party's own is
the one that it keeps, and sums 0. -/
def bodies (t : Task) (rid : Digest) (kept : ByAttempt (Kept C.E × Digest)) : Bodies := fun a =>
  (0, fun j => if j ∈ t.signers ∧ t.Has a then
    some (if j = C.p.id then ((kept a).map (·.2)).getD 0 else (C.O (.wCommit rid a j 0)).1) else none)
theorem shaped_bodies (t : Task) (rid : Digest) (kept : ByAttempt (Kept C.E × Digest)) : Shaped t (bodies C t rid kept) :=
  fun a => ⟨fun j => by simp only [bodies]; split <;> simp_all, fun _ => rfl⟩
theorem bodies_length_le (t : Task) (rid : Digest) (kept : ByAttempt (Kept C.E × Digest)) :
    (bodiesBytes t (bodies C t rid kept)).length ≤ 2 ^ 32 - 1 := by
  rw [bodiesBytes_length (shaped_bodies C t rid kept)]
  have := card_le t.signers; have := t.extra.2
  have : 7 * (t.extra.val + 1) * (64 * #t.signers + 2688) ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- B4: the party keeps the batch. -/
theorem finish_ok (hP : Parties) (hs : s.secrets = C.p) {t kept} (hin : C.p.id ∈ t.signers)
    (st : party.NoncesCommitted C.Eng C.Blk C.Att) (hr : s.run r = .bound (dig st.batch))
    (hb : s.batch (dig st.batch) = some (.committed t kept)) (hk : On t.Has kept)
    (hst : C.Bound st (some (.committed t kept))) :
    ∃ x b, @party.NoncesCommitted.finish C.X _ _ _ C.I st x = .ok (.Ok b) ∧ b.id = st.batch ∧
      (C.step s r (.bodies (bodies C t (dig st.batch) kept))).2 = (s.put r .idle).store (dig st.batch)
        (.ready t (C.F.hash (.bodies (dig st.batch) (bodies C t (dig st.batch) kept))) (bodies C t (dig st.batch) kept)
          fun a => (kept a).map (·.1)) ∧
      C.Ready b (some (.ready t (C.F.hash (.bodies (dig st.batch) (bodies C t (dig st.batch) kept)))
        (bodies C t (dig st.batch) kept) fun a => (kept a).map (·.1))) := by
  have hy := step_bodies C s r hs hr hb (bodies C t (dig st.batch) kept)
  rw [if_pos] at hy
  swap
  · intro a
    refine ⟨(shaped_bodies C t _ kept a).1, ?_⟩
    cases h : kept a with
    | none => rfl
    | some v =>
      have ha : t.Has a := (hk a).1 (by simp [h])
      simp [bodies, hin, ha, h]
  let x := slice (bodiesBytes t (bodies C t (dig st.batch) kept)) (fits (bodies_length_le C t _ kept))
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.2.2.1 st x t kept hr hb (by rw [hb]; exact hst) |>.1 _
    (shaped_bodies C t _ kept) (bytes_slice _ _))
  rcases out with b | k'
  · simp only at ho
    obtain ⟨-, h1, h2⟩ := ho
    rw [hy, h1] at h2
    simp only [State.store, Function.update_self] at h2
    exact ⟨x, b, e, h1, by rw [hy], h2⟩
  · exfalso; change _ ∧ _ at ho; rw [hy] at ho; simp at ho

/-- A vector with the given bytes. -/
def vec (x : Bytes) (h : x.length ≤ Usize.max) : alloc.vec.Vec U8 := .from (unbytes x) (by simpa using h)
@[simp] theorem bytes_vec (x : Bytes) (h) : bytes (vec x h).val = x := by simp [vec]
theorem numbers_length_le (S : Finset Party) : (numbers S).length ≤ 2 ^ 32 - 1 := by
  rw [numbers_length]; have := card_le S; omega
/-- The caller's approval of the empty message under the empty context. -/
def approval (t : Task) : party.Approval :=
  ⟨arr 64#usize C.p.handle, vec (numbers t.signers) (fits (numbers_length_le t.signers)), vec (formatted [] []) (fits (by simp [formatted]))⟩
theorem request_length_le (rid : Digest) (I : Finset Attempt) : (requestBytes rid I).length ≤ 2 ^ 32 - 1 := by
  simp only [requestBytes, List.length_append, List.length_ofFn, attemptBytes_length]
  have := I.card_le_univ; simp at this; omega

/-- W1: the party opens its commitments to w for attempt 0. -/
theorem open_w_ok (hP : Parties) (hs : s.secrets = C.p) (b : party.Batch C.Eng C.Blk C.Att) {t view bodies kept}
    (hr : s.run r = .idle) (hb : s.batch (dig b.id) = some (.ready t view bodies kept))
    (hready : C.Ready b (s.batch (dig b.id))) (h0 : (kept 0).isSome) :
    let y := C.step s r (.sign t.signers (dig b.id) {0} (formatted [] []))
    ∃ x st m, @party.Batch.open_w C.X _ _ _ C.I b x (approval C t) = .ok (.Ok (st, m)) ∧ st.batch.id = b.id ∧
      C.Requested st (y.2.run r) (y.2.batch (dig b.id)) := by
  intro y
  have hy := step_sign C s r hs hr hb t.signers {0} (formatted [] [])
  rw [if_pos ⟨rfl, by simp, by simpa using h0⟩] at hy
  let x := slice (requestBytes (dig b.id) {0}) (fits (request_length_le _ _))
  have fit : bytes x.val = requestBytes (dig b.id) {0} ∧ dig (approval C t).key = C.p.handle ∧
      bytes (approval C t).signers.val = numbers t.signers ∧
      ((bytes (approval C t).formatted.val).head? = some 255 → bytes (approval C t).formatted.val = C.file) := by
    refine ⟨bytes_slice _ _, fixed_arr 64#usize C.p.handle, bytes_vec _ (fits (numbers_length_le t.signers)), fun e => ?_⟩
    rw [show bytes (approval C t).formatted.val = formatted [] [] from bytes_vec _ (fits (by simp [formatted]))] at e
    simp [formatted] at e
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.2.2.2.1 b x (approval C t) t view bodies kept hr hb hready
    (by simp [approval, vec, formatted]; exact fits (by norm_num)) |>.1 t.signers {0} fit)
  rcases out with ⟨st, m⟩ | e'
  · have e2 : bytes (approval C t).formatted.val = formatted [] [] := bytes_vec _ (fits (by simp [formatted]))
    rw [e2] at ho
    exact ⟨x, st, m, e, ho.2.1, ho.2.2⟩
  · exfalso; have := ho.1; simp only [approval, bytes_vec] at this; rw [hy] at this; simp at this

/-- The openers of the honest run at W2: the party's own for each attempt that it opened, and 0 for each other signer. -/
def wOpeners (t : Task) (taken : ByAttempt (Kept C.E)) : Attempt → ByParty Opener := fun a j =>
  if (taken a).isSome ∧ j ∈ t.signers then some (if j = C.p.id then ((taken a).map (·.opener)).getD 0 else 0) else none
theorem on_wOpeners (t : Task) (taken : ByAttempt (Kept C.E)) :
    ∀ a, On (fun j => j ∈ t.signers ∧ (taken a).isSome) (wOpeners C t taken a) := fun a j => by
  simp only [wOpeners]; split <;> simp_all [and_comm]
theorem wOpeners_length_le (t : Task) (taken : ByAttempt (Kept C.E)) : (byParty (wOpeners C t taken)).length ≤ 2 ^ 32 - 1 := by
  have h := byParty_length (I := support taken) (S := t.signers) (x := wOpeners C t taken)
    fun a => by simpa [support] using on_wOpeners C t taken a
  rw [h]
  have h1 := (support taken).card_le_univ; have h2 := card_le t.signers; simp at h1
  have : 48 * #(support taken) * #t.signers ≤ 48 * 56 * 128 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  omega

/-- W2: the party opens w, picks each challenge and sends its shares of v. -/
theorem share_ok (hP : Parties) (hs : s.secrets = C.p) (st : party.WOpened C.Eng C.Blk C.Att)
    {t rid view μ bodies taken view' kept} (hr : s.run r = .opened t rid view μ bodies taken)
    (hb : s.batch rid = some (.ready t view' bodies kept)) (hst : C.Requested st (s.run r) (s.batch rid))
    (hx : Shaped t bodies) (ht : ∀ a, ∀ v ∈ taken a, t.Has a)
    (hin : C.p.id ∈ t.signers) (hopen : ∀ a ∈ support taken, Share.Opens C rid bodies (wOpeners C t taken) a) :
    let y := C.step s r (.openers (wOpeners C t taken))
    ∃ x st' m, @party.WOpened.share_statistic C.X _ _ _ C.I st C.table x = .ok (.Ok (st', m)) ∧
      C.Told st' (y.2.run r) (y.2.batch rid) ∧
      y.2 = s.put r (.told t rid (C.F.hash (.openers view (wOpeners C t taken))) (Share.live C t rid μ bodies taken (wOpeners C t taken))) := by
  intro y
  have hy := Share.step_openers C s r hs hr hb hx ht (wOpeners C t taken) (on_wOpeners C t taken)
  rw [if_pos ⟨fun a v hv => by simp [wOpeners, Option.mem_def.1 hv, hin], hopen⟩] at hy
  let x := slice (byParty (wOpeners C t taken)) (fits (wOpeners_length_le C t taken))
  obtain ⟨out, e, ho⟩ := ok_of ((hP C s r hs).2.2.2.2.2.1 st x t rid view μ bodies taken hr hst |>.1 _
    (on_wOpeners C t taken) (bytes_slice _ _))
  rcases out with ⟨st', m⟩ | k'
  · exact ⟨x, st', m, e, ho.2, by rw [show y = _ from hy]⟩
  · exfalso; have := ho.1; rw [hy] at this; simp at this

theorem values_length_le (v : ByAttempt (Fin P4)) : (valuesBytes v).length ≤ 2 ^ 32 - 1 := by
  simp only [valuesBytes]
  rw [flatMap_length_const _ _ 5 fun a _ => by rw [pack_length]; simp; decide +kernel]
  have : (entries v).length ≤ 56 := by
    simp only [entries]; exact (List.length_filterMap_le _ _).trans (by simp)
  omega

/-- W3: the party sends its lock and its share of z. -/
theorem respond_ok (hP : Parties) (hs : s.secrets = C.p) (st : party.StatisticShared C.Eng C.Blk C.Att)
    {t rid view live} (hr : s.run r = .told t rid view live) (hst : C.Told st (s.run r) (s.batch rid)) :
    ∃ x b m, @party.StatisticShared.respond C.X _ _ _ C.I st C.table x = .ok (.Ok (b, m)) := by
  let v : ByAttempt (Fin P4) := fun a => (live a).map fun _ => 0
  have hv : On (fun a => (live a).isSome) v := fun a => by simp [v]
  let x := slice (valuesBytes v) (fits (values_length_le v))
  obtain ⟨out, e, b, m, rfl, -⟩ := ok_of ((hP C s r hs).2.2.2.2.2.2.1 st x t rid view live hr hst |>.1 v hv (bytes_slice _ _))
  exact ⟨x, b, m, e⟩

@[simp] theorem put_run (s : State C.E) (r : ℕ) (x : Run C.E) : (s.put r x).run r = x := by simp [State.put]
@[simp] theorem put_batch (s : State C.E) (r : ℕ) (x : Run C.E) : (s.put r x).batch = s.batch := rfl
@[simp] theorem put_secrets (s : State C.E) (r : ℕ) (x : Run C.E) : (s.put r x).secrets = s.secrets := rfl
@[simp] theorem store_run (s : State C.E) (rid : Digest) (x : Batch C.E) : (s.store rid x).run = s.run := rfl
@[simp] theorem store_secrets (s : State C.E) (rid : Digest) (x : Batch C.E) : (s.store rid x).secrets = s.secrets := rfl
@[simp] theorem store_batch (s : State C.E) (rid : Digest) (x : Batch C.E) : (s.store rid x).batch rid = some x := by
  simp [State.store]

end Refine.Graupel.Witness
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Finset Witness

theorem reaches_of (hP : Parties) (C : Setting) (k : key.KeyShare) (t : Task) (seed : Str 48#usize) (fit : C.Fit k t) :
    C.Reaches k t seed := by
  obtain ⟨hk, ht, h1, h2, h3, pass⟩ := fit
  have hH : t.Has 0 := by show 0 < 7 * (t.extra.val + 1); omega
  let s₀ := first C
  -- B1
  obtain ⟨st₁, m₁, e₁, -, c₁⟩ := start_ok C s₀ 0 hP k t seed rfl rfl hk ht h1 h2 h3
  have y₁ := step_start C s₀ 0 rfl rfl t (fixed 48 seed.val)
  rw [if_pos ⟨h1, h2, h3⟩] at y₁
  rw [y₁] at c₁
  set tid := C.F.hash (.task C.p.handle t)
  set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id (fixed 48 seed.val) .coinOpener ⟨tid, 0, 0⟩)
  set s₁ := s₀.put 0 (.coinCommitted t (fixed 48 seed.val) tid o (C.O (.coinCommit tid C.p.id o)).1)
  -- B2
  obtain ⟨x₂, st₂, m₂, e₂, -, -, c₂⟩ := open_coin_ok C s₁ 0 hP rfl (t := t) (string := fixed 48 seed.val) (tid := tid)
    (o := o) (by simp [s₁]) h1 st₁ (by simpa [s₁] using c₁)
  have y₂ := step_coinCommitments C s₁ 0 rfl (t := t) (string := fixed 48 seed.val) (tid := tid) (o := o)
    (c := (C.O (.coinCommit tid C.p.id o)).1) (by simp [s₁]) (commitments C t tid o)
  rw [if_pos ⟨on_commitments C t tid o, by simp [commitments, openers, h1]⟩] at y₂
  rw [y₂] at c₂
  set s₂ := s₁.put 0 (.coinOpened t (fixed 48 seed.val) tid o (commitments C t tid o))
  -- B3
  obtain ⟨x₃, st₃, m₃, kept, e₃, y₃, hk₃, hc₃, c₃⟩ := commit_nonces_ok C s₂ 0 hP rfl (t := t) (string := fixed 48 seed.val)
    (tid := tid) (own := o) h1 (by simp [s₂]) pass (fun _ => rfl) st₂ (by simpa [s₂] using c₂)
  set s₃ := (s₂.put 0 (.bound (dig st₃.batch))).store (dig st₃.batch) (.committed t kept)
  -- B4
  obtain ⟨x₄, b₄, e₄, hid, y₄, c₄⟩ := finish_ok C s₃ 0 hP rfl h1 st₃ (by simp [s₃]) (by simp [s₃]) hk₃ c₃
  set B := bodies C t (dig st₃.batch) kept
  set keptR : ByAttempt (Kept C.E) := fun a => (kept a).map (·.1)
  set s₄ := (s₃.put 0 .idle).store (dig st₃.batch) (.ready t (C.F.hash (.bodies (dig st₃.batch) B)) B keptR)
  have hb₄ : s₄.batch (dig b₄.id) = some (.ready t (C.F.hash (.bodies (dig st₃.batch) B)) B keptR) := by
    simp [s₄, hid]
  have h0 : (kept 0).isSome := (hk₃ 0).2 hH
  -- W1
  obtain ⟨x₅, st₅, m₅, e₅, -, c₅⟩ := open_w_ok C s₄ 0 hP rfl b₄ (by simp [s₄]) hb₄ (by rw [hb₄]; exact c₄)
    (by simpa [keptR] using h0)
  have y₅ := step_sign C s₄ 0 rfl (by simp [s₄]) hb₄ t.signers {0} (formatted [] [])
  rw [if_pos ⟨rfl, by simp, by simpa [keptR] using h0⟩] at y₅
  set s₅ := (C.step s₄ 0 (.sign t.signers (dig b₄.id) {0} (formatted [] []))).2
  set μ := take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ formatted [] [])))
  set view₅ := C.F.hash (.request (C.F.hash (.bodies (dig st₃.batch) B)) {0} μ)
  set taken : ByAttempt (Kept C.E) := fun a => if a ∈ ({0} : Finset Attempt) then keptR a else none
  have hr₅ : s₅.run 0 = .opened t (dig b₄.id) view₅ μ B taken := by rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [view₅, hid]
  have hb₅ : s₅.batch (dig b₄.id) = some (.ready t (C.F.hash (.bodies (dig st₃.batch) B)) B
      fun a => if a ∈ ({0} : Finset Attempt) then none else keptR a) := by
    rw [show s₅ = _ from congrArg Prod.snd y₅]; simp
  have hs₅ : s₅.secrets = C.p := by rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [s₄, s₃, s₂, s₁, s₀, first]
  -- W2
  have hopen : ∀ a ∈ support taken, Share.Opens C (dig st₃.batch) B (wOpeners C t taken) a := by
    intro a ha j v hv
    have ha0 : a = 0 := by by_contra h; simp [support, taken, h] at ha
    subst ha0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    by_cases hj : j = C.p.id
    · subst hj
      simp [wOpeners, taken, keptR, hw, h1] at hv
      subst hv
      simp [B, bodies, h1, hw, hH, hc₃ 0 w (by simp [hw])]
    · by_cases hjS : j ∈ t.signers
      · simp [wOpeners, taken, keptR, hw, hjS, hj] at hv
        subst hv
        simp [B, bodies, hjS, hj, hH]
      · simp [wOpeners, hjS] at hv
  obtain ⟨x₆, st₆, m₆, e₆, c₆, y₆⟩ := share_ok C s₅ 0 hP hs₅ st₅ hr₅ hb₅ c₅
    (shaped_bodies C t _ kept) (fun a v hv => by
      by_cases ha : a = 0
      · subst ha; exact hH
      · simp [taken, ha] at hv) h1 (by rw [hid]; exact hopen)
  have live : C.Lucky → st₆.live.val ≠ [] := fun lucky e => by
    rw [y₆, put_run, put_batch, hb₅] at c₆
    obtain ⟨-, _, -, -, -, hf, -⟩ := c₆
    rw [e, List.forall₂_nil_left_iff, entries, List.filterMap_eq_nil_iff] at hf
    have h := hf 0 (List.mem_finRange _)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    have hopen0 := hopen 0 (by simp [support, taken, keptR, hw])
    rw [← hid] at hopen0
    have e0 : taken 0 = some w.1 := by simp [taken, keptR, hw]
    rw [Share.live, e0, Option.bind_some, if_pos hopen0, Share.pickAt, value_pickChallenge] at h
    simp only [Option.map_eq_none_iff, chosen, firstGood, List.find?_eq_none] at h
    exact h 0 (List.mem_finRange _) (decide_eq_true (lucky _))
  -- W3
  obtain ⟨x₇, b₇, m₇, e₇⟩ := respond_ok C _ 0 hP (by rw [y₆]; simpa using hs₅) st₆ (t := t) (rid := dig b₄.id)
    (by rw [y₆]; exact put_run ..) c₆
  exact ⟨_, st₁, m₁, bytes_slice _ _, e₁, x₂, st₂, m₂, e₂, x₃, st₃, m₃, e₃, x₄, b₄, e₄, x₅, _, st₅, m₅, e₅, x₆, st₆, m₆, e₆,
    live, x₇, b₇, m₇, e₇⟩
end Refine.Graupel
