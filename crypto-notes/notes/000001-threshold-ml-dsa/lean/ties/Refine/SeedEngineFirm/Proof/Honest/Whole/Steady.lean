import Refine.SeedEngineFirm.Proof.Honest.Whole.Later
import Refine.SeedEngineFirm.Proof.Crew.Sets
/-! # The course of all preparers, round by round -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngineFirm.Honest.Pair (Idle InRound Even rank_mem answer_ok stepOf entered)
open Refine.SeedEngineFirm.Desk (shownAt)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P Q : Plan} {T : Table} {x y z w : ℕ → Member} {D D' : Desk} {d : ℕ} {m : ℕ → Bytes}

/-- What all preparers hold in common. -/
structure Joint (aes : Cipher) (k : ℕ → keys.Keys) (P : Plan) (x : ℕ → Member) : Prop where
  firm : FirmOk P
  each : ∀ j ∈ members (preparers P), Member.Reached aes (x j) ∧ (x j).plan = P ∧ (x j).me = j
  same : ∀ j ∈ members (preparers P), ∀ l ∈ members (preparers P), (x j).names = (x l).names ∧ (x j).rid = (x l).rid
  crews : Round.Crewed P k x
theorem Joint.keeps (C : Joint aes k P x) (h : ∀ j ∈ members (preparers P), Member.Reached aes (y j) ∧ Keeps (x j) (y j)) : Joint aes k P y :=
  ⟨C.firm, fun j hj => ⟨(h j hj).1, (h j hj).2.1.trans (C.each j hj).2.1, (h j hj).2.2.1.trans (C.each j hj).2.2⟩, fun j hj l hl => by
    rw [(h j hj).2.2.2.1, (h l hl).2.2.2.1, (h j hj).2.2.2.2.2, (h l hl).2.2.2.2.2]; exact C.same j hj l hl,
    C.crews.imp (fun c j hj => (h j hj).2.2.2.2.1.trans (c j hj)) fun ⟨kid, c⟩ => ⟨kid, fun j hj => (h j hj).2.2.2.2.1 ▸ c j hj⟩⟩
theorem Joint.good (C : Joint aes k P x) {j} (hj : j ∈ members (preparers P)) : Good (x j) := Safe.reached_good (C.each j hj).1
theorem someone (h : FirmOk P) : ∃ j, j ∈ members (preparers P) := Finset.card_pos.1 (by have := h.toFramed.preparers_card; omega)
/-- All send the messages m of round d + 1, from the states x, over z, to y. -/
structure Sends (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (d : ℕ) (x z y : ℕ → Member) (m : ℕ → Bytes) : Prop where
  all : AllSend aes P k (d + 1) x z m
  each : ∀ j ∈ members (preparers P), (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ Within (y j).mem (pointsOf T j) ∧ Member.Reached aes (y j)
/-- All take the replies to these messages, from the states y to w. -/
structure Takes (T : Table) (P : Plan) (d : ℕ) (y w : ℕ → Member) (m : ℕ → Bytes) : Prop where
  each : ∀ j ∈ members (preparers P), (y j).now = .Working ∧ Within (w j).mem (pointsOf T j) ∧ ∃ reply v l, Took (y j) reply v ∧ w j = { v with works := l } ∧
    v.fold (d + 1) = .ok (true, l) ∧ ∀ i (hi : i < (places P (d + 1)).length), let p := (places P (d + 1))[i]
      ∃ e, decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) (d + 1) p) = some e ∧
        (y j).openedAt reply i = some (e, .none)
  views : ∀ j ∈ members (preparers P), ∀ l ∈ members (preparers P), (w j).views = (w l).views
/-- Q is P, or extends it after round d. -/
structure Onward (P Q : Plan) (d : ℕ) : Prop where
  later : ∀ S, Later Q S → Later P S
  rings : ∀ z, IsRing Q z → (testAt Q z.1 z.2).weighed.val < d → IsRing P z
  steps : ∀ p < Q.steps.val.length, (step Q p).round.val ≤ d → p < P.steps.val.length
/-- The states between messages after Join, with the number of rounds that are past. -/
inductive Steady (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) : Plan → (ℕ → Member) → ℕ → Prop
  | first P x : Joint aes k P x → EarlyOn T P → (∀ j ∈ members (preparers P), (x j).done = 0) → Steady aes k T P x 0
  | round P x d z y m w : Steady aes k T P x d → Sends aes k T P d x z y m → Takes T P d y w m → Joint aes k P w → Steady aes k T P w (d + 1)
  | calm P x d Q y : Steady aes k T P x d → Onward P Q d → Joint aes k Q y → EarlyOn T Q →
      (∀ j ∈ members (preparers P), Calm (x j) (y j)) → Steady aes k T Q y d
theorem Onward.prep (h : Onward P Q d) : preparers Q = preparers P := (h.later Q .refl).prep
theorem Steady.common (h : Steady aes k T P x d) : Joint aes k P x := by cases h <;> assumption
theorem Steady.early (h : Steady aes k T P x d) : EarlyOn T P := by induction h <;> assumption
theorem Steady.done (h : Steady aes k T P x d) : ∀ j ∈ members (preparers P), (x j).done = d := by
  induction h with
  | first _ _ _ _ h => exact h
  | round P x d z y m w s S K _ ih =>
    intro j hj
    obtain ⟨-, -, _, v, l, t, e, -⟩ := K.each j hj
    rw [e, ← ih j hj, ← (send_cases (s.common.good hj) (S.each j hj).1).2.1]
    exact t.same.2.2.1
  | calm P x d Q y _ o _ _ c ih => exact fun j hj => (c j (o.prep ▸ hj)).1.trans (ih j (o.prep ▸ hj))

/-! ## One party beside the coordinator -/
theorem rank_at {x : Member} {j} (C : Safe.Core x.toParty) (p : x.plan = P) (e : x.me = j) : ((listed (preparers P)).map m)[rank x]! = m j := by
  subst p e
  rw [getElem!_pos _ _ (by simpa using Pair.rank_lt C), List.getElem_map]
  exact congrArg m (List.getElem_idxOf _)
theorem step_is {M replies r} (E : ∀ n ∈ D.next, n = r) (e : coordinateFirm P D M = (.ok replies, D')) : M.length = (ranks P).length ∧
    ∃ u, stepOf P D M r = (.ok replies, u) ∧ D'.passed = u.passed ∧ (D'.passed ≠ some false → D'.next = some (if r = 0 ∧ D.commits = [] then 0 else r + 1)) := by
  rcases Pair.step_cases (P := P) (m := M) E with c | ⟨l, c⟩
  · rw [e] at c; cases c
  obtain ⟨e1, e2⟩ := Prod.mk.inj (e.symm.trans c)
  subst e2
  exact ⟨l, _, Prod.ext e1.symm rfl, rfl, fun p => if_pos ⟨by rw [← e1]; rfl, p⟩⟩
theorem reply_reads {x : Member} {out b replies M} (C : Safe.Core x.toParty) (h : InRound x D out) (hm : M[rank x]! = out)
    (a : answer x.plan D M b = (.ok replies, D')) : replies[rank x]!.length = repliedFirm x.plan (x.done + 1) x.me ∧
      (∀ i (hi : i < (places x.plan (x.done + 1)).length), let p := (places x.plan (x.done + 1))[i]
        ∃ e, decode (step x.plan p).ring (step x.plan p).count.val (shownAt x.plan M (x.done + 1) p) = some e ∧
          x.openedAt replies[rank x]! i = some (e, .none)) ∧
      (revealIn x.plan (x.done + 1) = none → D'.passed = none) ∧ (D'.passed ≠ some false → D'.next = some (x.done + 2)) := by
  obtain ⟨c, a⟩ := answer_ok a
  obtain ⟨len, u, e, p, n⟩ := step_is (D := { D with more := c }) h.even.1 a
  have hd := h.round
  rw [stepOf, if_neg (by omega), if_pos (by omega)] at e
  rw [if_neg (by omega)] at n
  obtain ⟨v, me⟩ := rank_mem C
  have one := (Desk.oneChain _ _ M (x.done + 1) replies u C.1 (by omega) hd len e _ v).1
  rw [me] at one
  obtain ⟨l, el⟩ := Pair.entered_eq { D with more := c }
  generalize entered _ = D0 at e el
  obtain ⟨_, c⟩ | ⟨good, -, c⟩ := Desk.round_cases (P := x.plan) (x := D0) (m := M) (r := x.done + 1) <;> rw [c] at e
  · cases e
  refine ⟨one, fun i hi => ?_, fun no => ?_, n⟩
  · obtain ⟨_, c⟩ | ⟨o, b, c, eo⟩ := Desk.ending_cases (P := x.plan) (x := D0) (m := M) (r := x.done + 1) <;> rw [c] at e <;> cases e
    rw [eo, getElem!_pos _ (rank x) (by simpa [ranks] using v)]
    simp only [ranks, List.getElem_map, List.getElem_range, Desk.firstOf, List.append_assoc]
    exact Pair.reads_shown C h hm good _ i hi
  · rw [Desk.ending, no] at e
    cases e
    rw [p, el]; rfl
theorem manned (F : FirmOk P) {k : keys.Keys} {kid c} (e : k.terms = P.terms) (C : IsCrew k kid (preparers P) c) : Manned P.terms c := by
  have n31 := F.toFramed.n_le
  have p : 2 ^ P.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) n31
  have lt (B) (m : B ∈ nats c.sets.val) : B < 2 ^ P.terms.n.val := (Round.crew_set F.toFramed.preparers_lt (e ▸ (List.mem_filter.1 (C.sets ▸ m)).1)).1
  have len {v : alloc.vec.Vec (Array U8 32#usize)} {l : List Bytes} (h : keyList v = l) : v.val.length = l.length := by simp [← h, keyList]
  have few := Safe.nodup_le (C.sets ▸ ((Crew.crewSets_sorted k.terms (preparers P)).filter _).nodup) lt
  refine ⟨by simpa [byPair, e] using len C.pairs, ⟨by simpa using len C.covers, ?_⟩, C.names.1 ▸ F.toFramed.preparers_lt, lt⟩
  rw [← nats_length, cap]
  omega

theorem named {x : Member} (G : Good x) (n : x.now = .Working) (s : x.stage = .Ready) (r : x.plan.run = true) :
    ∀ r < x.plan.regions.val.length, (region x.plan r).«name».1.val < x.names.length :=
  (((G.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).2.1 s).names r

/-! ## All parties -/
theorem shared_terms_ex {ring c s U d y} (e : P.terms = Q.terms) : (∃ v, Shared P ring c s U d y v) ↔ ∃ v, Shared Q ring c s U d y v :=
  exists_congr fun _ => shared_terms e
theorem started {k c s q held coins out} {x : Member} (e : Member.start aes k c s q held P coins = .ok (x, out)) :
    x.plan = P ∧ x.me = k.me.val ∧ x.names = [] ∧ x.rid = firmName q held ∧ x.crew = some c ∧ x.now = .Joining := by
  unfold Member.start at e
  split at e <;> cases e
  exact ⟨rfl, rfl, rfl, rfl, rfl, if_neg nofun⟩
theorem send_plan {k out} {x y : Member} (F : FirmOk x.plan) (e : x.send aes k = .ok (.ok out, y)) : y.plan = x.plan := by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e; rfl
  split at e
  · replace e := Pair.ends_ok (halts_pure.1 e)
    obtain ⟨t, q⟩ := Safe.reveal_keeps x
    generalize x.reveal = a at e q
    obtain ⟨_ | o, u⟩ := a <;> cases e
    cases q; rfl
  split at e
  swap
  · cases halts_pure.1 e
  replace e := halts_map.1 e
  obtain ⟨a, e, f⟩ := e
  obtain rfl := Pair.ends_ok f
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  rw [ite_bind] at e
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | _, z⟩, e1, e⟩ := e
  · cases halts_pure.1 e
  have hz : z.plan = x.plan := by
    split at e1
    exacts [by cases halts_pure.1 e1; rfl, (Round.prepare_same e1).1]
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := e
  · cases halts_pure.1 e
  replace e := halts_bind.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := e
  · cases halts_pure.1 e
  have hv : v.plan = x.plan := by obtain ⟨-, -, li, st, q⟩ := Rows.vectors_run e2; rw [show v = _ from q]; exact hz
  have := (tail_posts (by exact hv ▸ F) e3).1.1.1.trans hv
  rw [← (Prod.mk.inj (halts_pure.1 e)).2]
  split
  exacts [by rcases Rows.close_eq _ with c | c <;> rw [c] <;> exact this, this]
theorem together_plan {o} (h : Together aes k T P x D o) : FirmOk P ∧ ∀ j ∈ members (preparers P), (x j).plan = P := by
  induction h with
  | start P c s q held coins x m F lq e => exact ⟨F, fun j hj => (started (e j hj).2).1⟩
  | «open» P id names coins x F e => exact ⟨F, fun j hj => by obtain ⟨-, -, -, z, -, -, -, -, -, -, -, -, -, -, q⟩ := Rows.open_run (e j hj).1; rw [q]; rfl⟩
  | send P x D m y _ e ih => exact ⟨ih.1, fun j hj => (send_plan (ih.2 j hj ▸ ih.1) (e j hj).1).trans (ih.2 j hj)⟩
  | reply P x D m b replies D' y _ a e ih => exact ⟨ih.1, fun j hj => (Pair.take_plan (e j hj).1).trans (ih.2 j hj)⟩
  | grow P x D Q y _ F e ih =>
    obtain ⟨j0, h0⟩ := someone ih.1
    have E := (Rows.grow_run (e j0 h0).1).2.2.1
    rw [show preparers Q = preparers P by rw [preparers, E.runs.2.2.2.1, ih.2 j0 h0, preparers]]
    exact ⟨F, fun j hj => by rw [(Rows.grow_run (e j hj).1).2.2.2]; rfl⟩
  | alone P x D j y _ hj a ih =>
    refine ⟨ih.1, fun l hl => ?_⟩
    by_cases q : l = j
    · subst q; rw [update_self, (alone_keeps (ih.2 l hl ▸ ih.1) a).1.1, ih.2 l hl]
    · rw [update_of_ne q, ih.2 l hl]
  | given _ _ _ _ _ _ _ _ ih => exact ih
/-- Where the preparers stand: in Join, between rounds, or after the messages of a round or of the lock. -/
def Stand (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (x : ℕ → Member) (D : Desk) (o : Option (ℕ → Bytes)) : Prop :=
  Joint aes k P x ∧ (∀ j ∈ members (preparers P), Beside aes (k j) (x j) D (o.map (· j))) ∧
  (D.next = some 0 ∧ (∀ j ∈ members (preparers P), (x j).now = .Joining) ∨ ∃ d, D.next = some (d + 1) ∧ o.elim (Steady aes k T P x d) fun m =>
    ∃ u, Steady aes k T P u d ∧ (∀ j ∈ members (preparers P), (x j).done = d) ∧ (d = rounds P ∨ ∃ z, Sends aes k T P d u z x m))
section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X)
include W A L
theorem inv {k x o} (K : Either k) (h : Beside aes k x D o) : Pair.Inv aes k x D o := Pair.beside_inv W below safeFirm_holds A L K h
theorem stand_send (K : Keys k P) (h : Stand aes k T P x D none)
    (e : ∀ j ∈ members (preparers P), (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ Within (y j).mem (pointsOf T j)) : Stand aes k T P y D (some m) := by
  obtain ⟨C, B, h⟩ := h
  have B' j (hj : j ∈ members (preparers P)) : Beside aes (k j) (y j) D (some (m j)) := .send _ _ _ _ (B j hj) (e j hj).1
  have R j hj := (inv W A L (K.2 j hj) (B' j hj)).1
  have S j hj := send_cases (C.good hj) (e j hj).1
  have I j hj : Idle (x j) D := (inv W A L (K.2 j hj) (B j hj)).2.2
  refine ⟨C.keeps fun j hj => ⟨R j hj, (S j hj).1⟩, B', h.imp (fun ⟨a, b⟩ => ⟨a, fun j hj => ?_⟩) fun ⟨d, a, s⟩ =>
    ⟨d, a, x, s, fun j hj => (S j hj).2.1.trans (s.done j hj), or_iff_not_imp_left.2 fun n => ?_⟩⟩
  · rcases (S j hj).2.2 with c | c | c
    exacts [(nomatch (b j hj).symm.trans c.1), c.2, (nomatch (b j hj).symm.trans c)]
  have work j (hj : j ∈ members (preparers P)) : (x j).now = .Working := by
    rcases (S j hj).2.2 with c | c | c
    · exact absurd (((I j hj).locked c.1 c.2).2.2.1.symm.trans (s.done j hj)).symm ((C.each j hj).2.1 ▸ n)
    · cases ((I j hj).joining c.1).2.1.1 _ a
    · exact c
  have : Nonempty Member := ⟨x 0⟩
  choose! z hz using fun j hj => (sent_is (C.good hj) (work j hj) (e j hj).1).2
  refine ⟨z, ⟨C.firm, K.1, C.crews, fun j hj => ⟨(C.each j hj).2.1, by rw [s.done j hj], work j hj, fun l hl => ?_⟩,
    fun j hj => ⟨(hz j hj).1, _, (e j hj).1⟩⟩, fun j hj => ⟨(e j hj).1, (e j hj).2, R j hj⟩⟩
  obtain ⟨-, a1, a2⟩ := ((I j hj).working (work j hj)).1
  obtain ⟨-, b1, b2⟩ := ((I l hl).working (work l hl)).1
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
theorem stand_reply (K : Keys k P) (h : Stand aes k T P x D (some m)) {b replies} (a : answer P D ((listed (preparers P)).map m) b = (.ok replies, D'))
    (e : ∀ j ∈ members (preparers P), (x j).take aes (k j) replies[rank (x j)]! = .ok (.ok (), y j) ∧ Within (y j).mem (pointsOf T j)) :
    Stand aes k T P y D' none := by
  obtain ⟨C, B, h⟩ := h
  have at' j (hj : j ∈ members (preparers P)) := rank_at (m := m) (C.good hj).1 (C.each j hj).2.1 (C.each j hj).2.2
  have a' j (hj : j ∈ members (preparers P)) : answer (x j).plan D ((listed (preparers P)).map m) b = (.ok replies, D') := by rwa [(C.each j hj).2.1]
  have B' j (hj : j ∈ members (preparers P)) : Beside aes (k j) (y j) D' none := .reply _ _ _ _ _ _ _ _ (B j hj) (at' j hj) (a' j hj) (e j hj).1
  have R j hj := (inv W A L (K.2 j hj) (B' j hj)).1
  have I j hj : Idle (y j) D' := (inv W A L (K.2 j hj) (B' j hj)).2.2
  have F j hj := (partyFollows W X aes A L _ _ _ _ _ _ _ _ (K.2 j hj) (B j hj) (at' j hj) (a' j hj)).1 _ (e j hj).1
  obtain ⟨j0, h0⟩ := someone C.firm
  rcases h with ⟨n, J⟩ | ⟨d, n, u, s, hd, h⟩
  · have S j hj := join_take (J j hj) (e j hj).1
    have C' := C.keeps fun j hj => ⟨R j hj, (S j hj).1⟩
    obtain ⟨r, er⟩ : ∃ r, D'.next = some r := by
      obtain ⟨c, a⟩ := answer_ok a
      obtain ⟨-, u, -, -, q⟩ := step_is (D := { D with more := c }) (r := 0) (fun _ q => Option.mem_unique q n) a
      exact ⟨_, q fun c => by simpa [c] using (F j0 h0).1 (J j0 h0)⟩
    have zero j (hj : j ∈ members (preparers P)) : (y j).done = 0 ∧ P.run = false :=
      let q := (((C.good hj).2 (now_eq (J j hj) nofun).1).1 (now_eq (J j hj) nofun).2).2
      ⟨(S j hj).2.1.trans q.2.1, (C.each j hj).2.1 ▸ q.1⟩
    refine ⟨C', B', (Nat.eq_zero_or_pos r).imp (fun c : r = 0 => ⟨c ▸ er, fun j hj => (S j hj).2.2.resolve_right fun q => ?_⟩) fun c => ?_⟩
    · have := ((I j hj).working q.1).1.1 _ er; omega
    have q j (hj : j ∈ members (preparers P)) := (S j hj).2.2.resolve_left fun q => by have := ((I j hj).joining q).2.1.1 _ er; omega
    refine ⟨0, by rw [er, ((I j0 h0).working (q j0 h0).1).1.1 _ er, (zero j0 h0).1], .first _ _ C' (early_batch (aes := aes) (rid := (x j0).rid)
      (m := fun j => (x j).mem) C.firm (zero j0 h0).2 K fun j hj => ⟨(e j hj).2, ?_⟩) fun j hj => (zero j hj).1⟩
    rw [(q j hj).2, (C.each j hj).2.1, (C.same j hj j0 h0).2]
  have one j (hj : j ∈ members (preparers P)) : (x j).now = .Working ∧ InRound (x j) D (m j) ∧ (x j).On (k j) := by
    obtain ⟨-, -, fit, p⟩ := inv W A L (K.2 j hj) (B j hj)
    have no := (take_now (e j hj).1).2.resolve_left
    cases p with
    | commit _ _ _ E => cases E.1 _ n
    | reveal _ _ E => cases E.1 _ n
    | round R => exact ⟨no fun c => (by have := R.phase.2; rw [(now_eq c nofun).2] at this; split at this <;> cases this), R, fit⟩
    | lock c => exact nomatch c.symm.trans (no (by rw [c]; nofun))
  obtain ⟨z, S⟩ := h.resolve_left fun c => by have := (one j0 h0).2.1.round; rw [hd j0 h0, (C.each j0 h0).2.1] at this; omega
  have rd j hj := reply_reads (C.good hj).1 (one j hj).2.1 (at' j hj) (a' j hj)
  have tk j (hj : j ∈ members (preparers P)) : ∃ v l, Took (x j) replies[rank (x j)]! v ∧ y j = { v with works := l } ∧ v.fold (d + 1) = .ok (true, l) ∧
      ∀ c ∈ revealIn P (d + 1), (y j).passed[c]? = some true := by
    obtain ⟨v, t, -, q | ⟨p, ⟨f, l⟩, q1, q2⟩⟩ := take_is (C.good hj).1.1 (one j hj).1 (e j hj).1 (one j hj).2.2 (one j hj).2.1.phase.1 (rd j hj).1
      fun i hi => by obtain ⟨_, -, q⟩ := (rd j hj).2.1 i hi; rw [q]; nofun
    · exact absurd rfl q.1
    rw [hd j hj, (C.each j hj).2.1] at *
    cases f
    · exact absurd rfl ((if_neg Bool.false_ne_true).mp q2)
    · have q : y j = { v with works := l } := congrArg (·.2) ((if_pos rfl).mp q2)
      exact ⟨v, l, t, q, q1, q ▸ p⟩
  have live j (hj : j ∈ members (preparers P)) := ((F j hj).2 (one j hj).1).2
  have C' := C.keeps fun j hj => ⟨R j hj, by obtain ⟨v, l, t, q, -⟩ := tk j hj; rw [q]; exact t.same.1⟩
  refine ⟨C', B', .inr ⟨d + 1, ((rd j0 h0).2.2.2 fun c => ?_).trans (by rw [hd j0 h0]), Steady.round _ _ _ z _ m _ s S ⟨fun j hj => ?_,
    fun j hj l hl => (live j hj).1.trans (live l hl).1.symm⟩ C'⟩⟩
  · cases q : revealIn (x j0).plan ((x j0).done + 1) with
    | none => cases c.symm.trans ((rd j0 h0).2.2.1 q)
    | some t =>
      obtain ⟨_, _, -, -, -, p⟩ := tk j0 h0
      cases c.symm.trans (((live j0 h0).2 t q).symm.trans (p t (by rwa [hd j0 h0, (C.each j0 h0).2.1] at q)))
  · obtain ⟨v, l, t, q, f, -⟩ := tk j hj
    have := (rd j hj).2.1
    rw [hd j hj, (C.each j hj).2.1] at this
    exact ⟨(one j hj).1, (e j hj).2, _, v, l, t, q, f, this⟩
theorem stands {o} (h : Together aes k T P x D o) (K : Keys k P) : Stand aes k T P x D o := by
  induction h with
  | start P c s q held coins x m F lq e =>
    obtain ⟨setup, seed, O⟩ := K.1
    have is j hj := started (e j hj).2
    have B j (hj : j ∈ members (preparers P)) : Beside aes (k j) (x j) (blank (firmName q (bytes held.val)) 0) (some (m j)) :=
      (is j hj).2.2.2.1 ▸ .start _ _ q held P _ _ _ F (manned F (O.2 j hj).2.1 (e j hj).1) lq (e j hj).2
    exact ⟨⟨F, fun j hj => ⟨(inv W A L (K.2 j hj) (B j hj)).1, (is j hj).1, (is j hj).2.1.trans (O.2 j hj).2.2.1⟩, fun j hj l hl =>
      ⟨(is j hj).2.2.1.trans (is l hl).2.2.1.symm, (is j hj).2.2.2.1.trans (is l hl).2.2.2.1.symm⟩,
      .inr ⟨_, fun j hj => ⟨_, (is j hj).2.2.2.2.1, (e j hj).1⟩⟩⟩, B, .inl ⟨rfl, fun j hj => (is j hj).2.2.2.2.2⟩⟩
  | «open» P id names coins x F e =>
    obtain ⟨setup, seed, O⟩ := K.1
    have is j (hj : j ∈ members (preparers P)) : P.run = true ∧ (x j).plan = P ∧ (x j).me = j ∧ (x j).names = names.val.map (bytes ·.val) ∧
        (x j).crew = none ∧ (x j).done = 0 ∧ (x j).rid = bytes id.val ∧ (x j).now = .Working ∧ (x j).stage = .Ready ∧ ∃ m, (x j).mem = Rows.masksOn aes (k j) (names.val.map (bytes ·.val)) P 0 m := by
      have e := (e j hj).1
      generalize x j = u at e ⊢
      unfold Member.open Online.start at e
      split at e
      swap
      · cases e
      rename_i c
      dsimp only at e
      generalize ha : Online.masks aes (k j) _ 0 = a at e
      obtain ⟨_ | u, y⟩ := a <;> cases e
      rw [Rows.masks_run ha]
      exact ⟨c.2.1, rfl, (O.2 j hj).2.2.1, rfl, rfl, rfl, rfl, if_neg nofun, rfl, _, rfl⟩
    have B j (hj : j ∈ members (preparers P)) : Beside aes (k j) (x j) (blank (bytes id.val) 1) none :=
      (is j hj).2.2.2.2.2.2.1 ▸ .open id _ names P _ F (e j hj).1
    have I j hj := inv W A L (K.2 j hj) (B j hj)
    have C : Joint aes k P x := ⟨F, fun j hj => ⟨(I j hj).1, (is j hj).2.1, (is j hj).2.2.1⟩, fun j hj l hl =>
      ⟨(is j hj).2.2.2.1.trans (is l hl).2.2.2.1.symm, (is j hj).2.2.2.2.2.2.1.trans (is l hl).2.2.2.2.2.2.1.symm⟩, .inl fun j hj => (is j hj).2.2.2.2.1⟩
    obtain ⟨j0, h0⟩ := someone F
    have : Nonempty Mem := ⟨T.mem⟩
    choose! m hm using fun j hj => (is j hj).2.2.2.2.2.2.2.2.2
    refine ⟨C, B, .inr ⟨0, rfl, .first _ _ C (early_run (aes := aes) (m := m) F (is j0 h0).1 K ?_ (fun j hj => hm j hj ▸ (e j hj).2) fun _ _ _ _ _ c => absurd c (Nat.not_lt_zero _))
      fun j hj => (is j hj).2.2.2.2.2.1⟩⟩
    obtain ⟨r, p, -, n, -, -, -, a, b, -⟩ := is j0 h0
    exact n ▸ p ▸ named (C.good h0) a b (p.symm ▸ r)
  | send P x D m y _ e ih => exact stand_send W A L K (ih K) e
  | reply P x D m b replies D' y _ a e ih => exact stand_reply W A L K (ih K) a e
  | grow P x D Q y t F e ih =>
    have G j hj := Rows.grow_run (e j hj).1
    have C0 := (together_plan t)
    obtain ⟨j0, h0⟩ := someone C0.1
    have E := (G j0 h0).2.2.1
    rw [C0.2 j0 h0] at E
    have eq : preparers Q = preparers P := by rw [preparers, E.runs.2.2.2.1, preparers]
    have K' : Keys k P := by rwa [Keys, eq, E.runs.2.2.1] at K
    obtain ⟨C, B, h⟩ := ih K'
    have B' j (hj : j ∈ members (preparers P)) : Beside aes (k j) (y j)
        { D with publics := fun p => if p < P.publics.val.length then D.publics p else .none } none :=
      C0.2 j hj ▸ Beside.grow _ _ Q _ (B j hj) F (e j hj).1
    have now j (hj : j ∈ members (preparers P)) : (x j).now = .Working := by simp [Member.now, (G j hj).1, (G j hj).2.1]
    have ey j (hj : j ∈ members (preparers P)) : (y j).plan = Q ∧ (y j).me = (x j).me ∧ (y j).names = (x j).names ∧ (y j).rid = (x j).rid ∧
        (y j).crew = (x j).crew ∧ Calm (x j) (y j) ∧ (y j).stage = (x j).stage ∧
        ∃ m, (y j).mem = Rows.masksOn aes (k j) (x j).names Q (x j).plan.regions.val.length m := by
      rw [(G j hj).2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, _, rfl⟩
    have C' : Joint aes k Q y := ⟨F, eq ▸ fun j hj => ⟨(inv W A L (K'.2 j hj) (B' j hj)).1, (ey j hj).1, (ey j hj).2.1.trans (C.each j hj).2.2⟩,
      eq ▸ fun j hj l hl => by rw [(ey j hj).2.2.1, (ey l hl).2.2.1, (ey j hj).2.2.2.1, (ey l hl).2.2.2.1]; exact C.same j hj l hl, by
      rw [Round.Crewed, eq]
      exact C.crews.imp (fun c j hj => (ey j hj).2.2.2.2.1.trans (c j hj)) fun ⟨kid, c⟩ => ⟨kid, fun j hj => (ey j hj).2.2.2.2.1 ▸ c j hj⟩⟩
    obtain ⟨d, n, s⟩ := h.resolve_left fun c => nomatch (now j0 h0).symm.trans (c.2 j0 h0)
    rw [s.done j0 h0] at E
    have hd : d ≤ rounds P := s.done j0 h0 ▸ C0.2 j0 h0 ▸ (C.good h0).1.2.2.1
    have : Nonempty Mem := ⟨T.mem⟩
    choose! m hm using fun j hj => (ey j hj).2.2.2.2.2.2.2
    refine ⟨C', eq ▸ B', .inr ⟨d, n, .calm _ _ _ _ _ s ⟨fun S => .grow C.firm F E hd, fun z r lt => ?_, fun p => Safe.step_new E⟩ C'
      (early_run (aes := aes) (names := (x j0).names) (a := P.regions.val.length) (m := m) F E.runs.1 K ?_ (eq ▸ fun j hj => ?_) fun w hw G i q c u => ?_)
      fun j hj => (ey j hj).2.2.2.2.2.1⟩⟩
    · have old : z.1 < (tallies P).length := by
        by_contra c
        exact absurd lt (Nat.not_lt.2 (E.kinds.1.tallies.2 _ (Safe.post (l := tallies Q) (Nat.le_of_not_lt c) r.1) _ (bang_mem (by simpa [ringsOf] using r.2))))
      exact ⟨old, (Later.grow C.firm F E hd .refl).rings old ▸ r.2⟩
    · obtain ⟨a, -, b, -, -, c, s, -⟩ := ey j0 h0
      exact b ▸ a ▸ named (C'.good (eq ▸ h0)) (c.2.2.2.2.trans (now j0 h0)) (s.trans (G j0 h0).2.1) (a ▸ E.runs.1)
    · have := (e j hj).2
      rwa [hm j hj, C0.2 j hj, (C.same j hj j0 h0).1] at this
    · have old := old_region C.firm F E hw q c
      rw [Safe.node_old E old, eq, shared_terms_ex E.runs.2.2.1, E.runs.2.2.1]
      refine s.early w old ?_
      simp only [Safe.Early, E.runs.1, E.runs.2.1, if_true] at u ⊢
      obtain ⟨G', i', q', s', -⟩ := early_drawn F hw u
      cases q.symm.trans q'
      exact ⟨G, i, .inl (Safe.node_old E old ▸ q), Safe.region_old E c ▸ s'⟩
  | alone P x D j y _ hj a ih =>
    obtain ⟨C, B, h⟩ := ih K
    have c := alone_keeps (C.good hj).1.1 a
    have B' l (hl : l ∈ members (preparers P)) : Beside aes (k l) (update x j y l) D none := by
      by_cases q : l = j
      · subst q
        rw [update_self]
        cases a with
        | settle _ e => exact (show y = _ from congrArg (·.2) e.symm) ▸ .settle _ _ (B l hl)
        | gift y g n => exact .gift _ _ _ (B l hl) g n
        | pour t Q s u _ a b e => exact .pour _ _ t Q s u _ (B l hl) a b e
      · rw [update_of_ne q]; exact B l hl
    have c' l : l ∈ members (preparers P) → Keeps (x l) (update x j y l) ∧ Calm (x l) (update x j y l) := fun hl => by
      by_cases q : l = j
      · subst q; rwa [update_self]
      · rw [update_of_ne q]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    have C' := C.keeps fun l hl => ⟨(inv W A L (K.2 l hl) (B' l hl)).1, (c' l hl).1⟩
    exact ⟨C', B', h.imp (fun ⟨a, b⟩ => ⟨a, fun l hl => (c' l hl).2.2.2.2.2.trans (b l hl)⟩) fun ⟨d, a, s⟩ =>
      ⟨d, a, .calm _ _ _ _ _ s ⟨fun _ => id, fun _ r _ => r, fun _ r _ => r⟩ C' s.early fun l hl => (c' l hl).2⟩⟩
  | given P x D o i v _ g ih =>
    obtain ⟨C, B, h⟩ := ih K
    exact ⟨C, fun j hj => .given _ _ _ i v (B j hj) ((C.each j hj).2.1.symm ▸ g), h⟩
end

end Refine.SeedEngineFirm.Honest.Whole
