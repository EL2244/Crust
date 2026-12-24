import Refine.SeedEngine.Proof.Honest.WholeLevel
import Refine.SeedEngine.Proof.Honest.WholeOpen
/-! # A round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Honest
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

/-- The state after the places of a reply are read, on the stream t of the chain. -/
def opened (a : Party) (r : Bytes) (t : Tape) : Party := { a with mem := a.afterReply r, g := read t 0 64, done := a.done + 1 }

/-- What a reply that is taken gives. -/
theorem took_facts {key : keys.Keys} {a b : Party} {r : Bytes} (hp : a.plan.seals = none) (hs : a.stage = .Sent)
    (e : a.take aes key r = .ok (.ok (), b)) :
    let t := oracle "seed-engine/chain" (le 2 (a.done + 1) ++ a.g ++ rebuilt a.plan (a.done + 1) a.me r a.lists)
    (∀ i < (places a.plan (a.done + 1)).length, a.openedAt r i ≠ none) ∧ ∃ link cs n, (opened a r t).weigh = .ok link ∧
      (opened a r t).fold t = .ok (true, cs, n) ∧ b = { opened a r t with link, claims := cs, coins := some (t, n), stage := .Ready } := by
  obtain ⟨d, e1, e0⟩ := halts_map.1 e
  have e0 := Party.ends_ok e0
  rw [if_neg (by rw [hs]; simp)] at e1
  split at e1
  swap
  · obtain rfl := halts_pure.1 e1
    cases e0
  rw [Party.takenTagged_plain hp, Party.taken] at e1
  split at e1
  · obtain rfl := halts_pure.1 e1
    cases e0
  split at e1
  · obtain rfl := halts_pure.1 e1
    cases e0
  rename_i no
  obtain ⟨link, el, e2⟩ := halts_bind.1 e1
  obtain ⟨⟨f, cs, n⟩, ec, e3⟩ := halts_bind.1 e2
  obtain rfl := halts_pure.1 e3
  cases f
  · cases e0
  · exact ⟨fun i hi c => no ⟨i, hi, c⟩, link, cs, n, el, ec, (Prod.mk.inj e0).2.symm⟩

theorem replyAt_eq {j p : ℕ} {a : Mem} (h : T.Covers j a) (t : (replyAt P a p).There) : replyAt P a p = replyAt P T.mem p := by
  unfold replyAt at *
  cases e : (step P p).public with
  | none => rfl
  | some u => rw [e] at t; exact h.publics _ t

/-- The weights after the first coin read the name of the batch and the table alone. -/
theorem weigh_facts {j : ℕ} {a : Party} {link : Option Linked} (h : T.Covers j a.mem) (e : a.weigh = .ok link) : ∀ b ∈ link,
    if AtLink a.plan 1 a.done then b.weights = (linkWeigh a.plan a.rid (.start a.plan) T.mem).elim [] (·.weights) else b ∈ a.link := by
  intro b hb
  unfold Party.weigh at e
  split at e
  · rename_i w hw
    split at e
    · rename_i d
      rw [if_pos d]
      obtain ⟨n, e1⟩ := need_bind.1 e
      obtain ⟨v, e2, e3⟩ := halts_map.1 e1
      have e3 : v = b := by rw [← e3] at hb; simpa using hb
      obtain ⟨l, e4, e5⟩ := Option.bind_eq_some_iff.1 (draws_ok.1 e2)
      obtain ⟨l', e5, e6⟩ := Option.map_eq_some_iff.1 e5
      rw [weightTape, coinTape, replyAt_eq h n.2.2] at e4 e5
      rw [linkWeigh, weightTape, weightTape, coinTape, e4, Option.bind_some, e5, ← e3, ← e6]
      rfl
    · rename_i d
      rw [if_neg d, halts_pure.1 e]
      exact hb
  · obtain rfl := halts_pure.1 e
    cases hb

/-- One ring in the fold of a reply. -/
def turn (P : Plan) (a : Mem) (l : ℕ) (t : Tape) (s : Bool × List Claimed × ℕ) (c : Folds × Claimed) : Option (Bool × List Claimed × ℕ) :=
  if s.1 ∧ l < c.1.levels.val.length then (foldAt P c.1 a l t s.2.2 c.2).map fun b => (b.1.isSome, s.2.1 ++ [b.1.getD c.2], b.2)
  else some (s.1, s.2.1 ++ [c.2], s.2.2)

theorem folds_all (ok : RunOk P) (pl : Placed P) (so : T.Sound P) {y : ℕ → Mem} (h : Through P T aes k done g z x' m reply y)
    (hw : P.weighed.val ≤ done) {cl : ℕ → ℕ → Claimed} (tr : ∀ i < P.folds.val.length, Tr P T P.folds.val[i]! done (cl i))
    (hands : ∀ i < P.folds.val.length, ∀ j ∈ members (preparers P), HandsIn P P.folds.val[i]! done j (z j).mem (cl i j))
    (there : ∀ j ∈ members (preparers P), ∀ f ∈ P.folds.val, done - P.weighed.val < f.levels.val.length →
      GroupsThere P f (y j) (done - P.weighed.val) ∧ KeptThere P f (y j) (done - P.weighed.val)) (t : Tape) :
    ∀ n ≤ P.folds.val.length, ∀ out : ℕ → List Claimed × ℕ, (∀ j ∈ members (preparers P),
      ((List.range n).map fun i => (P.folds.val[i]!, cl i j)).foldlM (turn P (y j) (done - P.weighed.val) t) (true, [], 64) =
        some (true, out j)) →
      ∃ pos, ∃ cl' : ℕ → ℕ → Claimed, (∀ j ∈ members (preparers P), out j = ((List.range n).map (cl' · j), pos)) ∧
        ∀ i < n, Tr P T P.folds.val[i]! (done + 1) (cl' i) := by
  intro n
  induction n with
  | zero =>
    intro _ out e
    exact ⟨64, cl, fun j hj => by simpa using (e j hj).symm, by simp⟩
  | succ n ih =>
    intro hn out e
    have mem : P.folds.val[n]! ∈ P.folds.val := by rw [getElem!_pos P.folds.val n hn]; exact List.getElem_mem hn
    have mid : ∀ j, ∃ a : List Claimed × ℕ, j ∈ members (preparers P) →
        ((List.range n).map fun i => (P.folds.val[i]!, cl i j)).foldlM (turn P (y j) (done - P.weighed.val) t) (true, [], 64) =
          some (true, a) ∧ turn P (y j) (done - P.weighed.val) t (true, a) (P.folds.val[n]!, cl n j) = some (true, out j) := fun j => by
      by_cases hj : j ∈ members (preparers P)
      swap
      · exact ⟨default, fun c => absurd c hj⟩
      have := e j hj
      rw [List.range_succ, List.map_append, List.foldlM_append] at this
      obtain ⟨⟨b, a⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 this
      have e2 : turn P (y j) (done - P.weighed.val) t (b, a) (P.folds.val[n]!, cl n j) = some (true, out j) := by simpa using e2
      cases b
      · simp [turn] at e2
      · exact ⟨a, fun _ => ⟨e1, e2⟩⟩
    choose a ha using mid
    obtain ⟨pos, cl', e1, e2⟩ := ih (by omega) a fun j hj => (ha j hj).1
    have fin (d : ℕ → Claimed) (pos' : ℕ) (h1 : ∀ j ∈ members (preparers P), out j = ((a j).1 ++ [d j], pos'))
        (h2 : Tr P T P.folds.val[n]! (done + 1) d) : ∃ pos, ∃ cl' : ℕ → ℕ → Claimed,
        (∀ j ∈ members (preparers P), out j = ((List.range (n + 1)).map (cl' · j), pos)) ∧
        ∀ i < n + 1, Tr P T P.folds.val[i]! (done + 1) (cl' i) := by
      refine ⟨pos', Function.update cl' n d, fun j hj => ?_, fun i hi => ?_⟩
      · rw [h1 j hj, e1 j hj, List.range_succ, List.map_append, List.map_singleton, Function.update_self]
        congr 2
        exact List.map_congr_left fun i hi => by rw [Function.update_of_ne (List.mem_range.1 hi).ne]
      · by_cases c : i = n
        · rw [c, Function.update_self]; exact h2
        · rw [Function.update_of_ne c]; exact e2 i (by omega)
    by_cases hl : done - P.weighed.val < (P.folds.val[n]!).levels.val.length
    · have step : ∀ j, ∃ r : Claimed × ℕ, j ∈ members (preparers P) →
          foldAt P P.folds.val[n]! (y j) (done - P.weighed.val) t pos (cl n j) = some (some r.1, r.2) ∧ out j = ((a j).1 ++ [r.1], r.2) :=
        fun j => by
        by_cases hj : j ∈ members (preparers P)
        swap
        · exact ⟨(cl n j, 0), fun c => absurd c hj⟩
        have := (ha j hj).2
        rw [turn, if_pos ⟨rfl, hl⟩] at this
        obtain ⟨⟨b, i⟩, e3, e4⟩ := Option.map_eq_some_iff.1 this
        have p : (a j).2 = pos := by rw [e1 j hj]
        cases b with
        | none => simp at e4
        | some b => exact ⟨(b, i), fun _ => ⟨p ▸ e3, by simpa using e4.symm⟩⟩
      choose r hr using step
      obtain ⟨⟨pos', e3⟩, e4⟩ := tr_level ok pl so h mem hw (tr n hn) (hands n hn) hl (fun j hj => there j hj _ mem hl) t pos r
        fun j hj => (hr j hj).1
      exact fin _ pos' (fun j hj => by rw [(hr j hj).2, e3 j hj]) e4
    · refine fin (cl n) pos (fun j hj => ?_) (tr_open ok pl so h mem hw (tr n hn) (hands n hn) hl)
      have := (ha j hj).2
      rw [turn, if_neg fun c => hl c.2] at this
      have p : (a j).2 = pos := by rw [e1 j hj]
      rw [← p]
      exact (Prod.mk.inj (Option.some.inj this)).2.symm

theorem zip_range (l : List Folds) (f : ℕ → Claimed) : l.zip ((List.range l.length).map f) = (List.range l.length).map fun i => (l[i]!, f i) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    have : i < l.length := by simpa using h2
    simp [this]

theorem inv_take (ok : RunOk P) (pl : Placed P) (so : T.Sound P) (h : Inv P T z c done) (hands : Hands P z done)
    (cov : ∀ j ∈ allTargets P, T.Covers j (z j).mem) (S : Sending aes P k (done + 1) c.g z x' m) (hr : done + 1 ≤ rounds P)
    (e : coordinate P c ((allTargets P).map m) = (.ok ((allTargets P).map reply), c'))
    (took : ∀ j ∈ allTargets P, (x' j).take aes (k j) (reply j) = .ok (.ok (), y j) ∧ T.Covers j (y j).mem) :
    Inv P T y c' (done + 1) := by
  have hp := S.plain
  obtain ⟨g, nx, u⟩ := c
  obtain rfl : nx = some (done + 1) := h.next
  have pass := (padsCancel_holds aes P k _ g z x' m S hr).1
  have e' := e
  unfold coordinate at e'
  dsimp only at e'
  rw [if_neg (by simp [ranks]; omega), if_pos ⟨by omega, hr⟩, unsealed_plain hp.unguarded, if_pos pass] at e'
  obtain ⟨e1, e2⟩ := Prod.mk.inj e'
  have e1 := Except.ok.inj e1
  simp only [Relay.verdictTo_batch ok.plain ok.batch, Option.getD_some, sumTo_plain hp.unguarded, List.append_nil] at e1
  have rep : ∀ j ∈ allTargets P, reply j = replyTo P (answers P (done + 1) ((allTargets P).map m)) ((allTargets P).idxOf j) := fun j hj => by
    obtain ⟨v1, v2⟩ := holder_idx hj
    have := message_at reply v1
    rw [v2, ← e1, getElem!_pos _ _ (by simpa [ranks] using mem_ranks.1 v1)] at this
    rw [← this]
    simp [ranks]
  have state : ∀ j ∈ allTargets P, (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done = done ∧
      (x' j).g = g ∧ (x' j).lists = ownLists P (done + 1) j (m j) ∧ (x' j).claims = (z j).claims ∧ (x' j).rid = (z j).rid ∧
      (x' j).link = (z j).link := fun j hj => by
    obtain ⟨a, a1, a2⟩ := S.round hj hr
    obtain ⟨s1, s2, s3, s4⟩ := h.state j hj
    obtain ⟨-, -, -, parts, -, -, a3⟩ := Party.round_ok (s1 ▸ hp) (by rw [s1]; omega) a1
    rw [a2, a3]
    exact ⟨rfl, s1, s2, s3, s4, by simp only [s1, s2, s3], rfl, rfl, rfl⟩
  generalize ht : oracle "seed-engine/chain" (le 2 (done + 1) ++ g ++ chained (answers P (done + 1) ((allTargets P).map m))) = t
  have facts : ∀ j, ∃ a : Option Linked × List Claimed × ℕ, j ∈ allTargets P →
      (∀ i < (places P (done + 1)).length, (x' j).openedAt (reply j) i ≠ none) ∧ (opened (x' j) (reply j) t).weigh = .ok a.1 ∧
      (opened (x' j) (reply j) t).fold t = .ok (true, a.2) ∧
      y j = { opened (x' j) (reply j) t with link := a.1, claims := a.2.1, coins := some (t, a.2.2), stage := .Ready } := fun j => by
    by_cases hj : j ∈ allTargets P
    swap
    · exact ⟨default, fun c => absurd c hj⟩
    obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := state j hj
    obtain ⟨v1, v2⟩ := holder_idx hj
    have one := (oneChain_holds P hp _ _ (by omega) hr pass _ v1).2
    simp only [Relay.verdictTo_batch ok.plain ok.batch, Option.getD_some, List.append_nil] at one
    rw [message_at m v1, v2, ← rep j hj] at one
    have := took_facts (s1 ▸ hp.unguarded) s0 (took j hj).1
    rw [s1, s2, s3, s4, s5, one, ht] at this
    obtain ⟨f1, link, cs, n, f2⟩ := this
    exact ⟨(link, cs, n), fun _ => ⟨f1, f2⟩⟩
  choose a ha using facts
  have ym : ∀ j ∈ allTargets P, (y j).mem = (opened (x' j) (reply j) t).mem := fun j hj => by rw [(ha j hj).2.2.2]
  have thr : Through P T aes k done g z x' m reply fun j => (y j).mem :=
    ⟨S, hr, ⟨u, c', e⟩, cov, fun j hj => ⟨(took j hj).2, ym j hj, (ha j hj).1⟩⟩
  have key : ∃ pos, (∀ j ∈ members (preparers P), (a j).2.2 = pos) ∧ ((∀ j ∈ members (preparers P), (a j).2.1 = []) ∨
      P.weighed.val ≤ done + 1 ∧ ∃ cl : ℕ → ℕ → Claimed, (∀ j ∈ members (preparers P), (a j).2.1 = (List.range P.folds.val.length).map (cl · j)) ∧
        ∀ i < P.folds.val.length, Tr P T P.folds.val[i]! (done + 1) (cl i)) := by
    have un : ∀ j ∈ members (preparers P), ((z j).claims ≠ [] → ∀ f ∈ P.folds.val, done - P.weighed.val < f.levels.val.length →
        GroupsThere P f (y j).mem (done - P.weighed.val) ∧ KeptThere P f (y j).mem (done - P.weighed.val)) ∧
        (P.folds.val.zip (z j).claims).foldlM (turn P (y j).mem (done - P.weighed.val) t) (true, [], 64) = some (true, (a j).2) := fun j hj => by
      have hj := target_of hj
      obtain ⟨-, s1, -, s3, -, -, s6, -⟩ := state j hj
      have := (ha j hj).2.2.1
      unfold Party.fold at this
      obtain ⟨n1, n2⟩ := need_bind.1 this
      rw [draws_ok] at n2
      rw [ym j hj]
      have l : done + 1 - P.weighed.val - 1 = done - P.weighed.val := by omega
      simp only [opened, s1, s3, s6, l] at n1 n2 ⊢
      exact ⟨fun c => (n1 c).2, n2⟩
    rcases h.claims with nil | ⟨hw, cl, c1, c2⟩
    · have : ∀ j ∈ members (preparers P), (a j).2 = ([], 64) := fun j hj => by
        have := (un j hj).2
        rw [nil j hj, List.zip_nil_right] at this
        simpa using this.symm
      exact ⟨64, fun j hj => by rw [this j hj], .inl fun j hj => by rw [this j hj]⟩
    · have pos : 0 < P.folds.val.length := List.length_pos_iff.2 (ok.plain.in_batch ok.batch).2
      obtain ⟨n, cl', d1, d2⟩ := folds_all ok pl so thr hw c2
        (fun i hi j hj => hands j hj i hi _ (by rw [c1 j hj]; simp [hi]))
        (fun j hj => (un j hj).1 (by rw [c1 j hj]; exact List.ne_nil_of_length_pos (by simpa using pos))) t _ le_rfl (fun j => (a j).2)
        fun j hj => by rw [← zip_range, ← c1 j hj]; exact (un j hj).2
      exact ⟨n, fun j hj => by rw [d1 j hj], .inr ⟨by omega, cl', fun j hj => by rw [d1 j hj], d2⟩⟩
  obtain ⟨pos, k1, k2⟩ := key
  obtain ⟨id, hid⟩ := h.rid
  obtain ⟨w, hw⟩ := h.weights
  refine ⟨fun j hj => ?_, by rw [← e2], ⟨id, fun j hj => ?_⟩, ⟨some (t, pos), fun j hj => ?_⟩,
    ⟨if AtLink P 1 (done + 1) then (linkWeigh P id (.start P) T.mem).elim [] (·.weights) else w,
      fun j hj b hb => ?_⟩, k2.imp (fun n j hj => ?_) fun ⟨n1, cl, n2, n3⟩ => ⟨n1, cl, fun j hj => ?_, n3⟩⟩
  · obtain ⟨-, s1, s2, s3, -⟩ := state j hj
    rw [(ha j hj).2.2.2, ← e2]
    exact ⟨s1, s2, by simp only [opened, s3], by simp only [opened, digest, ht]⟩
  · rw [(ha j hj).2.2.2, ← hid j hj, ← (state j hj).2.2.2.2.2.2.2.1]; rfl
  · rw [(ha j (target_of hj)).2.2.2, ← k1 j hj]
  · have tj := target_of hj
    obtain ⟨-, s1, -, s3, -, -, -, s7, s8⟩ := state j tj
    rw [(ha j tj).2.2.2] at hb
    have := weigh_facts (ym j tj ▸ (took j tj).2) (ha j tj).2.1 b hb
    simp only [opened, s1, s3, s7, s8, hid j tj] at this
    split
    · rename_i d; rwa [if_pos d] at this
    · rename_i d; rw [if_neg d] at this; exact hw j hj b this
  · rw [(ha j (target_of hj)).2.2.2]; exact n j hj
  · rw [(ha j (target_of hj)).2.2.2]; exact n2 j hj

end Refine.SeedEngine.Batch.Proof.Whole
