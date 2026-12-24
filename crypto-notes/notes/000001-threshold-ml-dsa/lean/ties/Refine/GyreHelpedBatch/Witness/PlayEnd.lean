import Refine.GyreHelpedBatch.Witness.PlayBegin
import Refine.GyreHelpedBatch.Proof.Play.All
/-! # The crate's parties play a batch, a hand-off, a take and round 1 -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)
variable {ω : Table c.p lock} {r : Run c.p} {t : TaskNo c.p} {pk : Rho × Vec 6 Fq} {i : Fin c.N}
open _root_.GyreHelped.Engine.Witness (rank rank_inj)

/-! ## The request -/
def numbers (n : ℕ) : List Fq := (List.range n).map Nat.cast
theorem cast_val {a : ℕ} (h : a < 1024) : (a : Fq).val = a := ZMod.val_cast_of_lt (h.trans (by decide))
theorem numbers_facts {n : ℕ} (h : n ≤ 1024) : (numbers n).length = n ∧ (numbers n).Nodup ∧ (∀ x ∈ numbers n, x.val < n) ∧
    ∀ m (a : Fin m), a.val < n → a ∈ (numbers n).filterMap fun j => if h : j.val < m then some (⟨j.val, h⟩ : Fin m) else none := by
  refine ⟨by simp [numbers], List.nodup_range.map_on fun a ha b hb e => ?_, fun x hx => ?_, fun m a ha => ?_⟩
  · rw [List.mem_range] at ha hb
    rw [← cast_val (a := a) (by omega), e, cast_val (by omega)]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at ha; rwa [cast_val (by omega)]
  · refine List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩, ?_⟩
    simp only [cast_val (a := a) (by omega), dif_pos a.2]
/-- Group 0, the first `T` holders and all helpers. -/
def ask0 (c : Scene) : GyreHelped.Request := ⟨[0], numbers c.T, List.replicate c.T (ofFn (dig 0)), c.l, numbers c.M⟩
theorem ask0_facts : (ask0 c).Fits ∧ (ask0 c).Rules (c.setting r 0) ∧ (∀ a : Fin c.M, a ∈ (ask0 c).A (c.setting r 0)) ∧
    (∀ j : Fin c.N, j.val < c.T → j ∈ (ask0 c).S (c.setting r 0)) ∧ (ask0 c).bytes.length < 2 ^ 20 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2⟩, -⟩ := c.valid
  obtain ⟨s1, s2, s3, s4⟩ := numbers_facts (n := c.T) (by omega)
  obtain ⟨m1, m2, m3, m4⟩ := numbers_facts (n := c.M) (by omega)
  have fits : (ask0 c).Fits := ⟨by simp [ask0], by simp [ask0, s1]; omega, by simp [ask0, m1]; omega, by simp [ask0]; omega,
    by simp [ask0, s1], fun x hx => by rw [List.eq_of_mem_replicate hx]; exact List.length_ofFn⟩
  refine ⟨fits, ⟨by simp [ask0], by simp [ask0], s1, s2, fun j hj => (s3 j hj).trans_le a2, by simp [ask0, s1], rfl, m2, m3, ?_, ?_⟩,
    fun a => m4 _ a a.2, s4 _, ?_⟩
  · show c.h + c.k - 1 + c.h + c.l - 1 < (numbers c.M).length; omega
  · show c.M + c.h < 2 * (numbers c.M).length; omega
  · simp only [GyreHelped.Request.bytes, ask0, List.length_append, wire_length, le_length, s1, m1, List.length_flatten, List.map_replicate,
      List.sum_replicate, List.length_ofFn, List.length_singleton, smul_eq_mul]
    omega
theorem honest_signer (c : Scene) : ∃ i : Fin c.N, i.val < c.T ∧ i ∉ c.Cs := by
  by_contra no
  have T := c.valid.1.2.1
  have := card_le_card (s := univ.map (Fin.castLEEmb T)) (t := c.Cs) fun a ha => by
    obtain ⟨b, -, rfl⟩ := mem_map.1 ha
    exact not_not.1 fun n => no ⟨_, b.2, n⟩
  rw [card_map, card_univ, Fintype.card_fin] at this
  exact absurd c.few.2.1 (not_lt.2 this)
variable (out : Circuit.Out c.k (Fin c.k → Fq))
def lanes0 : Fin 1 → Fin c.k → Lane := fun _ s => (out.void s, fun x => .ofNat 1024 (out.d x s).val)
/-- The hand-off. -/
def spoke (r : Run c.p) (t : TaskNo c.p) : Spoken c := ([ofFn (dig r), z64, (ask0 c).bytes, shownBytes (lanes0 out)],
  ⟨ridOf r t, requestOf r (ask0 c), [fun l => (out.void l, Bare.lowD fun x => out.d x l)]⟩)
variable (key ω r t i) in
/-- After the batch. -/
structure Late (z : Holder c) (st : State c) : Prop where
  fine : Fine zero key calm ω st
  born : r ∈ st.record.born
  procs : ∀ j ∉ c.Ch, (st.code.procs (rank c.Ch j)).isSome
  signer : (st.code.signers i r).isSome ∧ st.book.signers i r = some z
  labels : st.book.labels = [] ∨ st.book.labels = [spoke out r t]
variable (r t) in
/-- Helper `j` has passed with the public part of `out`, and has handed off the groups `l`. -/
def Sent (l : List ℕ) (st : State c) (j : Fin c.M) : Prop := ∃ e, st.book.procs (rank c.Ch j) = some e ∧ e.j = j ∧ e.y.stage = .passed ∧
  e.spent = l ∧ (l = [] → ∃ D P pts, e = passed (ridOf r t) D P j pts ∧ ∃ o, e.blank zero key = .pass o ∧
    ∀ h, (o ⟨0, h⟩).d = out.d ∧ (o ⟨0, h⟩).void = out.void) ∧ (l ≠ [] → (j, spoke out r t) ∈ st.book.spoken)
theorem does_else {g s Ψ} {p : Prop} {d : Decidable p} {u v : Moves c α} (n : ¬ p) (h : Does calm ω g v s Ψ) :
    Does calm ω g (@ite _ p d u v) s Ψ := by rwa [if_neg n]
variable {out} [Wide]
theorem hands (ht : t.val = 1) {z} : Leads zero key calm ω
    (fun st => Late key ω r t i out z st ∧ ∀ j ∉ c.Ch, Sent (key := key) r t out [] st j)
    fun st => Late key ω r t i out z st ∧ ∀ j ∉ c.Ch, Sent (key := key) r t out [0] st j := by
  refine ((Leads.of_le fun st a => ⟨a.1, a.2⟩).trans (Leads.each (n := c.M) (fun m st => Late key ω r t i out z st ∧
    ∀ j ∉ c.Ch, Sent (key := key) r t out (if j.val < m then [0] else []) st j) fun j => ?_)).trans
    (.of_le fun st a => ⟨a.1, fun j hj => by simpa using a.2 j hj⟩)
  by_cases hj : j ∈ c.Ch
  · refine .of_le fun st a => ⟨a.1, fun b hb => ?_⟩
    have : b.val ≠ j.val := fun e => hb (Fin.ext e ▸ hj)
    simpa only [show b.val < j.val + 1 ↔ b.val < j.val by omega] using a.2 b hb
  obtain ⟨fits, rules, all, -, len⟩ := ask0_facts (c := c) (r := r)
  refine Answers.leads <| Answers.one (steps c _ _ (.handOff (rank c.Ch j) (ask0 c).bytes)) fun st g ⟨a, sent⟩ => ⟨a.fine, ?_⟩
  obtain ⟨e, he, -, -, -, h, -⟩ := sent j hj
  obtain ⟨D, P, pts, rfl, o, hb, ho⟩ := h (if_neg (lt_irrefl _))
  have t1 : 0 < t.val := by omega
  have t0 : (0 : Fq).val < t.val := t1
  simp only [shim, toParty, he, if_pos (show Small (ask0 c).bytes from len.trans (by decide)), handOff, hb, Hand.readRequest_bytes fits]
  simp only [passed]
  refine does_else (not_not.2 ⟨rules, all j, fun g hg => by rw [List.mem_singleton.1 hg]; exact ⟨t0, List.not_mem_nil⟩⟩)
    (does_else (not_not.2 (by rcases a.labels with l | l <;> simp [l, GyreHelped.Small])) ?_)
  refine does_any _ fun v s' => ⟨rfl, fun st' e1 e2 f s x _ => ?_⟩
  have outs : ((ask0 c).groups.filterMap fun g => if h : g.val < t.val then some (o ⟨_, h⟩) else none) = [o ⟨0, t1⟩] := by
    show List.filterMap _ [(0 : Fq)] = _
    rw [List.filterMap_cons_some (dif_pos t0)]; rfl
  have e3 : st'.book.labels = (if spoke out r t ∈ st.book.labels then st.book.labels else st.book.labels ++ [spoke out r t]) ∧
      st'.book.spoken = (j, spoke out r t) :: st.book.spoken := by
    have : spoke out r t = ([ofFn (dig r), z64, (ask0 c).bytes, [o ⟨0, t1⟩].flatMap fun z => (readyOf z).shown],
        ⟨ridOf r t, requestOf r (ask0 c), [o ⟨0, t1⟩].map pubOf⟩) := by
      simp only [spoke, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, Ready.shown, readyOf]
      unfold pubOf
      rw [(ho t1).1, (ho t1).2]; rfl
    rw [this, ← outs, e1]; exact ⟨rfl, rfl⟩
  refine ⟨⟨f, (e2 ▸ x).born.subset a.born, fun b hb => s.1 _ (a.procs b hb), ⟨s.2 _ _ a.signer.1, by rw [e1]; exact a.signer.2⟩,
    .inr (by rw [e3.1]; rcases a.labels with l | l <;> simp [l])⟩, fun b hb => ?_⟩
  by_cases e : b = j
  · subst e
    rw [if_pos (Nat.lt_succ_self _)]
    exact ⟨_, (congrFun (congrArg Book.procs e1) _).trans (update_self ..), rfl, rfl, rfl, by simp, fun _ => e3.2 ▸ List.mem_cons_self⟩
  · have n1 : rank c.Ch b ≠ rank c.Ch j := fun n => e (rank_inj hb hj n)
    have n2 : b.val ≠ j.val := fun n => e (Fin.ext n)
    obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := sent b hb
    simp only [show b.val < j.val + 1 ↔ b.val < j.val by omega]
    exact ⟨y, (congrFun (congrArg Book.procs e1) _).trans ((update_of_ne n1 _ _).trans h1), h2, h3, h4, h5, fun n => e3.2 ▸ List.mem_cons_of_mem _ (h6 n)⟩
/-- The name of lane 0 of group 0 under the first label. -/
def name0 : GyreHelped.Name := (dig 0, .ofNat _ 0, .ofNat _ 0)
theorem given_length {l : Dig} {q : GyreHelped.Request} : (xorAll ((q.A (c.setting r 0)).map fun a =>
    GyreHelped.mac zero (ofFn (key r (.inr i) (.inl a))) a i l)).length = 32 :=
  take_fold_len _ rfl fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact List.length_ofFn
variable (key r i out) in
/-- The message of the take, with the MACs on the label `l`. -/
def takeOf (l : Dig) : {x : GyreHelped.Request × Bytes × Bytes × Bytes // x.1.Fits ∧ x.2.1.length = 64 ∧
    x.2.2.1.length = x.1.groups.length * c.k * 3073 ∧ x.2.2.2.length = 32} :=
  ⟨(ask0 c, z64, shownBytes (lanes0 out), xorAll (((ask0 c).A (c.setting r 0)).map fun a =>
    GyreHelped.mac zero (ofFn (key r (.inr i) (.inl a))) a i l)), (ask0_facts (r := r)).1, List.length_ofFn, Hand.shownBytes_length _, given_length⟩
theorem takeOf_small (l : Dig) : Small (takeBytes c.k (takeOf key r i out l)) := by
  have hk : c.k ≤ 128 := by have := c.valid.2.1; have := c.valid.2.2.1.2; omega
  have := (ask0_facts (c := c) (r := r)).2.2.2.2
  obtain ⟨-, h2, h3, h4⟩ := (takeOf key r i out l).2
  rw [GyreHelped.Small, takeBytes, List.length_append, List.length_append, List.length_append, h2, h3, h4]
  show (ask0 c).bytes.length + 64 + 1 * c.k * 3073 + 32 < _
  omega
theorem nonce_named (hT : i.val < c.T) : (ask0 c).nonces.getD (((ask0 c).S (c.setting r 0)).idxOf i) [] = ofFn (dig 0) := by
  obtain ⟨-, rules, -, signs, -⟩ := ask0_facts (c := c) (r := r)
  have : ((ask0 c).S (c.setting r 0)).idxOf i < c.T := (List.idxOf_lt_length_of_mem (signs i hT)).trans_eq rules.facts.2.2.1
  simp [ask0, List.getD_eq_getElem?_getD, List.getElem?_replicate] at this ⊢; simp [this]
theorem takes (hi : i ∉ c.Cs) (hT : i.val < c.T) (live : ∀ l, out.void l = false) {Q : State c → Prop}
    (keep : ∀ st st', Q st → st'.book.procs = st.book.procs → Q st') : Leads zero key calm ω
    (fun st => (Late key ω r t i out ⟨[ofFn (dig 0)], 1, []⟩ st ∧ ∀ j ∉ c.Ch, (j, spoke out r t) ∈ st.book.spoken) ∧ Q st)
    fun st => (∃ z, Late key ω r t i out z st ∧ st.book.labels = [spoke out r t] ∧ name0 ∈ z.held.map (·.1) ∧ ∀ u ∈ z.held, u.2.2 = .held) ∧ Q st := by
  obtain ⟨fits, rules, all, signs, len⟩ := ask0_facts (c := c) (r := r)
  refine Answers.leads <| Answers.one (steps c _ _ (.take i r (takeBytes c.k (takeOf key r i out (dig 0))))) fun st g ⟨⟨a, said⟩, q⟩ => ⟨a.fine, ?_⟩
  obtain ⟨j, -, hj⟩ := take_honest (requestOf_rules rules)
  have lb : st.book.labels = [spoke out r t] := a.labels.resolve_left fun e => by
    have := (a.fine.1.labels.spoken _ _ (said j hj)).1; rw [e] at this; cases this
  have nn := nonce_named (r := r) hT
  simp only [shim, toParty, a.signer.2, if_pos (takeOf_small _), if_pos (show Small ([] : List _) by simp [GyreHelped.Small]), Play.take,
    read_enc (enc := takeBytes c.k) fun _ e => Hand.takeBytes_inj _ e]
  unfold takeOf
  dsimp only
  refine does_else (not_not.2 ⟨rules, signs i hT⟩) ?_
  rw [show read (shownBytes (g := (ask0 c).groups.length) (k := c.k)) (shownBytes (lanes0 out)) = some (lanes0 out) from
    read_enc fun _ e => Hand.shownBytes_injective e]
  dsimp only
  refine does_else (fun n => n (by rw [nn]; exact List.mem_cons_self)) ?_
  have fd (p : Spoken c → Bool) (h : p (spoke out r t) = true) : st.book.labels.find? p = some (spoke out r t) := by
    rw [lb]; exact List.find?_cons_of_pos h
  have ix : st.book.labels.idxOf (spoke out r t) = 0 := by rw [lb]; exact List.idxOf_cons_self
  rw [fd _ (decide_eq_true rfl), Option.filter_some, Option.elim_some, ix, if_pos (@decide_eq_true _ (_) ⟨fun b _ hb => said b hb, rfl⟩)]
  dsimp only
  refine (does_move (Φ := fun v _ => v = true) ?_).bind ?_
  · obtain ⟨-, share, pk, h1, ⟨-, h2⟩, -⟩ := a.fine.1.signers.ok i r _ a.signer.2
    obtain ⟨n, e, h3⟩ := h2 _ List.mem_cons_self
    obtain rfl : 0 = n := dig_inj (big (Nat.zero_le _)).2 ((List.getElem?_eq_some_iff.1 h3).1.trans_le (take_cap a.fine.1.reach)) e
    have h4 : ((spoke out r t).2.req.nonces i).val = 0 := by
      show ((requestOf r (ask0 c)).nonces i).val = 0
      rw [requestOf_nonce (signs i hT), nn, nonceOf_dig (big (Nat.zero_le _)).2]
    simp only [answerAt, answer, answerWith, h4, h3]
    rw [if_pos ⟨hi, trivial, requestOf_rules rules, mem_signers.2 (signs i hT)⟩,
      if_pos ⟨fun b _ hb => (a.fine.1.labels.spoken _ _ (said b hb)).2.1, a.born, Option.isSome_iff_exists.2 ⟨_, h1⟩⟩]
    rfl
  rintro _ s' rfl
  refine ⟨rfl, fun st' e1 e2 f s x _ => ⟨⟨_, ⟨f, (e2 ▸ x).born.subset a.born, fun b hb => s.1 _ (a.procs b hb),
    ⟨s.2 _ _ a.signer.1, by rw [e1]; simp only [Book.put, update_self]; rfl⟩, .inr (by rw [e1]; exact lb)⟩, by rw [e1]; exact lb, ?_, ?_⟩,
    keep _ _ q (by rw [e1]; rfl)⟩⟩
  · simp only [List.nil_append, List.map_reverse, List.mem_reverse, List.mem_map, List.mem_flatMap, List.mem_filter, ix]
    exact ⟨_, ⟨⟨0, Nat.one_pos⟩, List.mem_finRange _, ⟨0, c.valid.2.1.1⟩, ⟨List.mem_finRange _, by simp [lanes0, live]⟩, rfl⟩, by
      simp [name0, ask0]⟩
  · simp only [List.nil_append, List.mem_reverse, List.mem_map, List.mem_flatMap]
    rintro _ ⟨_, -, _, -, rfl⟩; rfl
theorem answers {msg : Bytes} (sm : msg.length < 2 ^ 31) {Q : State c → Prop} (keep : ∀ st st', Q st → st'.book.procs = st.book.procs → Q st') :
    Leads zero key calm ω (fun st => (∃ z, Late key ω r t i out z st ∧ st.book.labels = [spoke out r t] ∧ name0 ∈ z.held.map (·.1) ∧
      ∀ u ∈ z.held, u.2.2 = .held) ∧ Q st) fun st => (∃ z, Late key ω r t i out z st ∧ ∃ u ∈ z.held, u.2.2 = .first msg) ∧ Q st := by
  refine Answers.leads <| Answers.one (steps c _ _ (.round1 i r msg (request1 (name0, msg)))) fun st g ⟨⟨z, a, lb, mem, held⟩, q⟩ => ⟨a.fine, ?_⟩
  have lt : z.place name0 < z.held.length := List.findIdx_lt_length_of_exists (by simpa using mem)
  obtain ⟨n, S, e⟩ : ∃ n S, z.held[z.place name0]? = some (n, S, .held) :=
    ⟨_, _, by rw [List.getElem?_eq_getElem lt, ← held _ (List.getElem_mem lt)]⟩
  have att : st.book.attempt name0 = some ((spoke out r t).2, 0, ⟨0, c.valid.2.1.1⟩) := by
    simp only [Book.attempt, lb, name0, number_dig (big (Nat.zero_le _)).2, List.getElem?_cons_zero, Option.bind_some]
    exact dif_pos c.valid.2.1.1
  have s1 : Small msg ∧ Small (request1 (name0, msg)) := by
    simp only [GyreHelped.Small, request1, List.length_append, Name.bytes_length, le_length]; omega
  simp only [shim, toParty, a.signer.2, if_pos s1, Play.round1, read_enc (enc := request1) (x := (name0, msg)) fun _ => request1_inj,
    ne_eq, not_true, if_false, e, att]
  refine does_any _ fun v s' => ⟨rfl, fun st' e1 e2 f s x _ => ⟨⟨_, ⟨f, (e2 ▸ x).born.subset a.born, fun b hb => s.1 _ (a.procs b hb),
    ⟨s.2 _ _ a.signer.1, by rw [e1]; simp only [Book.put, update_self]; rfl⟩, by rw [e1]; exact a.labels⟩, _, List.mem_set lt _, rfl⟩,
    keep _ _ q (by rw [e1]; rfl)⟩⟩

/-- **The crate's parties play.** With a task name for one group, and under oracles that give zero, the relay of a key generation and some list
of requests end with positive chance in a state where each request was answered and no call failed, each honest helper of the crate
has passed its batch and made its sender, and an honest signer of the crate has answered round 1 on a share from its take. -/
theorem played (c : Scene) (key : Keys c) (r : Run c.p) (g : ∃ τ, (c.size τ).val = 1) {msg : Bytes} (sm : msg.length < 2 ^ 31) :
    ∃ (w : Own c.p lock) (l : List (Ask c)) (y : Prop × State c), Can y (sample (tables c.p lock) >>= fun ω => aside Raw.law
      (((relayKey GyreHelped.expand slots w r).via pass >>= fun _ => asks l).serve (host zero key ω) first)) ∧ y.1 ∧ ¬ y.2.failed ∧
    (∀ j ∉ c.Ch, ∃ n x, y.2.code.procs n = some x ∧ x.sk.me.val = j ∧ x.helper.step = .Passed ∧ x.sender.isSome) ∧
    ∃ i ∉ c.Cs, ∃ x ∈ y.2.code.signers i r, (∃ a ∈ x.2.attempts.val, a.stage = .First) ∧ ∃ a, y.2.record.msg1 a i = some msg := by
  obtain ⟨k, _, _, hk⟩ := drawn
  obtain ⟨t, et, ht⟩ : ∃ t : TaskNo c.p, t = c.size (task c) ∧ t.val = 1 := ⟨_, rfl, epsilon_spec g⟩
  have t1 : 0 < t.val := by omega
  obtain ⟨ω, -, hd, hl⟩ := Engine.Witness.exists_table (own c) c.ok 0 (ridOf r t) ht GyreHelped.expand k (0, 0, 0, 0)
  obtain ⟨i, hT, hi⟩ := honest_signer c
  generalize ho : (Circuit.groups LinearMap.id (ridOf r t).task.val (GyreHelped.expand k.2.2)
    ((own c).lanes ω c.p.κ (ridOf r t).run (Engine.Witness.ridDealing (ridOf r t)) 0)).run.2 = outs at hl
  let out := outs ⟨0, t1⟩
  let pk : Rho × Vec 6 Fq := (k.2.2, image (GyreHelped.expand k.2.2) k.key)
  let Q (st : State c) : Prop := ∀ j ∉ c.Ch, ∃ e, st.book.procs (rank c.Ch j) = some e ∧ e.j = j ∧ e.y.stage = .passed ∧ e.spent = [0]
  have keep (st st' : State c) (q : Q st) (e : st'.book.procs = st.book.procs) : Q st' := fun j hj => e ▸ q j hj
  have S := steps c zero key
  have late (st : State c) (h : Done key ω (ridOf r t) pk (sole i r ⟨[ofFn (dig 0)], 1, []⟩) (fun D => ∃ o, Engine.Witness.OutsFor c.p.D₀
      (Circuit.groups LinearMap.id t.val (GyreHelped.expand pk.1) ((own c).lanes ω c.k r (Engine.Witness.ridDealing (ridOf r t)) 0)).run.2 o ∧
      ∀ j, nodeOf GyreHelped.expand (own c) ω (ridOf r t) pk j D = .pass fun b => (o b).map (evalAt (helperPt j))) st) :
      Late key ω r t i out ⟨[ofFn (dig 0)], 1, []⟩ st ∧ ∀ j ∉ c.Ch, Sent (key := key) r t out [] st j := by
    obtain ⟨D, P, ⟨o, h1, h2⟩, a, b⟩ := h
    refine ⟨⟨a.fine, a.born, fun j hj => rid_val (r := r) (t := t) j ▸ a.procs j hj,
      ⟨a.signers i (by simp [sole, ridOf]), by simp [a.book.1, sole]⟩, .inl a.book.2.1⟩, fun j hj => ?_⟩
    obtain ⟨pts, e⟩ := b j hj
    rw [rid_val] at e
    have s := (blank_shape (key := key) (rid := ridOf r t) D P j pts).trans (node_shape (ω := ω) (pk := pk) D j).symm
    rw [h2 j] at s
    obtain ⟨o', e1, e2⟩ := Plan.map_eq_pass s
    have e3 := congrFun (h1.1.trans ho) ⟨0, t1⟩
    exact ⟨_, e, rfl, rfl, rfl, fun _ => ⟨D, P, pts, rfl, o', e1, fun h => ⟨(congrArg (·.d) (congrFun e2 _)).symm.trans (congrArg (·.d) e3),
      (congrArg (·.void) (congrFun e2 _)).symm.trans (congrArg (·.void) e3)⟩⟩, fun n => absurd rfl n⟩
  obtain ⟨l, hl'⟩ := (((signer_ready S (hk c r).1 et hi).trans (batch_passes S ht)).trans ((Leads.of_le late).trans (hands ht))).trans
    ((Leads.of_le fun st a => ⟨⟨a.1, fun j hj => let ⟨_, h⟩ := a.2 j hj; h.2.2.2.2.2 (by simp)⟩,
        fun j hj => let ⟨e, h⟩ := a.2 j hj; ⟨e, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩).trans
      ((takes hi hT (fun l => (hl l).1) keep).trans (answers sm keep)))
  obtain ⟨⟨ok, st⟩, ⟨h0, ⟨z, a, u, hu, st1⟩, q⟩, can⟩ := can_play ((key_played (O := zero) (key := key) calm_ok calm_off (own c) r hd).bind
    fun K st h => hl' st (early hi h.1 h.2))
  refine ⟨own c, l, (ok, st), Can.bind (.sample (tables_support ω)) can, h0, a.fine.2, fun j hj => ?_, i, hi, ?_⟩
  · obtain ⟨e, e1, rfl, e3, e4⟩ := q j hj
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (a.procs _ hj)
    obtain ⟨m, o, -, -, -, -, -, -, -, h⟩ := a.fine.1.procs.ok _ _ e1
    have h := h x hx
    exact ⟨_, x, hx, h.sk.me, (Inv.ends (X := calls zero) h.inv).1.2 e3, Option.isSome_iff_ne_none.2 fun n => by simpa [e4] using h.fresh n⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 a.signer.1
    obtain ⟨-, share, pk, -, -, h3, -, h⟩ := a.fine.1.signers.ok i r _ a.signer.2
    obtain ⟨-, sp, h1, -, -, -, h5⟩ := h x hx
    obtain ⟨b, d, H⟩ := h3 u hu
    refine ⟨x, hx, ?_, b, by rw [H.stage.1, st1]; rfl⟩
    obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem hu
    have l1 := h5.length_eq
    have l2 := h1.held.length_eq
    have e1 := (List.forall₂_iff_get.1 h5).2 n (by omega) lt
    have e2 := ((List.forall₂_iff_get.1 h1.held).2 n (by omega) (by omega)).stage
    rw [e1.2.2.1.trans st1] at e2
    exact ⟨_, List.get_mem .., e2.1⟩
end Refine.GyreHelpedBatch.Play.Witness
