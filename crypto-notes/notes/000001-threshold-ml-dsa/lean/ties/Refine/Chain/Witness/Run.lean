import Refine.Chain.Witness
import Refine.Chain.Proof.Game
/-! # The game played with the code can be played, and the code decides it -/
noncomputable section
namespace Refine.Chain.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common chain_core Refine.Chain
open _root_.Consensus (Term Cert Proposal Setting Log Call Did Accepted Live Holds Few Passes Trusted Closed chance quorum
  ascii be keys leaves_bind leaves_true leaves_mono)

/-! ## The run -/

/-- Epochs of two heights, every block valid, the key that the committee lists, and the verdict v on each signature. -/
def setting (v : Bool) : Setting :=
  { toy with keygen := PMF.pure (List.replicate 1952 0, []), verify := fun _ _ _ => v, length := 2,
             valid := fun _ _ => true }
/-- The adversary that makes the calls in order. -/
def drive : List Drive → Driver
  | [] => .ret ()
  | x :: xs => .ask x fun _ => drive xs

/-- A turn at height 1, and a header of the next term at height 2. -/
def turn : header.Header := ⟨1#u64, ones, ones, ones, zeros⟩
def top : header.Header := ⟨2#u64, ones, ones, zeros, zeros⟩
/-- The proposal of the turn in view 1 of epoch 0. -/
def proposal : vote.Proposal := ⟨0#u64, 1#u64, 0#u64, .from ones.val (by have := Rust.usize_big; simp; omega)⟩

/-- The model's own calls draw the key and launch the chain. All else goes through the code. -/
def calls : List Drive := [.model .draw, .model (.launch (toHeader genesis)), .start 2#u64 genesis seats,
  .vote 0 0 0#usize 2#u64 (.Notarize proposal) turn genesis [],
  .vote 0 0 0#usize 2#u64 (.Finalize proposal) turn genesis [(.Notarize proposal, oneVote)],
  .finalized 0 turn 1#u64 0#u64 oneVote, .attest 0 0 0#usize turn, .turn 0 turn oneVote seats,
  .step 0 top 1#u64 0#u64 oneVote, .use 0 ones 0#usize (.ready ones)]

abbrev first : Term := ⟨toHeader genesis, one⟩
abbrev second : Term := ⟨toHeader turn, one⟩
def cert : Cert := [(0, List.replicate 3309 0)]
/-- The entries of the log, the newest first. -/
def entries : List Call := [
  .other 0 (0 :: 0 :: (ascii "simplex-lists" ++ (dig ones).1 ++ be 4 0 ++ 7 :: (dig ones).1)),
  .accept second (toHeader top) (.finalized 1 1 0 cert),
  .accept first (toHeader turn) (.attested cert),
  .vote 0 first 0 (.attest 1 (dig ones).1) ⟨toHeader turn, toHeader turn, []⟩,
  .accept first (toHeader turn) (.finalized 0 1 0 cert),
  .vote 0 first 0 (.finalize (toProposal proposal))
    ⟨toHeader turn, toHeader genesis, [(.notarize (toProposal proposal), cert)]⟩,
  .vote 0 first 0 (.notarize (toProposal proposal)) ⟨toHeader turn, toHeader genesis, []⟩,
  .launch (toHeader genesis), .draw]

/-! ## One call at a time -/

section Steps
local instance : Ext := extOf toy
theorem hA : Agrees toy := agrees toy rfl
variable {G : Setting} {log : Log} {ns : Nodes} {x : Drive} {xs : List Drive} {P : Unit × Nodes × Log × Bool → Prop}

theorem move (e : Call) {Q : Nodes → Prop} (hx : x.Small)
    (h : judge G log ns x ⦃ r => (∃ sg, r.1 = some ⟨e, sg⟩) ∧ Q r.2 ⦄)
    (next : ∀ ns' y, Q ns' → Leaves P ((drive xs).serve (host G) (ns', (e, y) :: log, false))) :
    Leaves P ((drive (x :: xs)).serve (host G) (ns, log, false)) := by
  obtain ⟨⟨m, ns'⟩, hm, ⟨sg, rfl⟩, hq⟩ := got_of h
  rw [drive, _root_.Consensus.serve_ask, host, if_pos hx]
  simp only [hm]
  refine leaves_bind (P := fun r => ∃ y, r.2 = (ns', (e, y) :: log, false)) (leaves_bind (leaves_true _) fun _ _ => ?_)
    fun r ⟨y, hr⟩ => hr ▸ next ns' y hq
  split <;> exact leaves_bind (leaves_true _) fun y _ => ⟨y, rfl⟩

theorem keep {e : Call} (hx : x.Small) (h : judge G log ns x ⦃ r => (∃ sg, r.1 = some ⟨e, sg⟩) ∧ r.2 = ns ⦄)
    (next : ∀ y, Leaves P ((drive xs).serve (host G) (ns, (e, y) :: log, false))) :
    Leaves P ((drive (x :: xs)).serve (host G) (ns, log, false)) :=
  move e (Q := (· = ns)) hx h fun _ y q => q ▸ next y
theorem go {e : Call} (hx : x.Small) (h : judge G log ns x ⦃ r => (∃ sg, r.1 = some ⟨e, sg⟩) ∧ True ⦄)
    (next : ∀ ns' y, Leaves P ((drive xs).serve (host G) (ns', (e, y) :: log, false))) :
    Leaves P ((drive (x :: xs)).serve (host G) (ns, log, false)) :=
  move e (Q := fun _ => True) hx h fun ns' y _ => next ns' y

theorem stay {Q : Nodes → Prop} (hx : x.Small) (h : judge G log ns x ⦃ r => r.1 = none ∧ Q r.2 ⦄)
    (next : ∀ ns', Q ns' → Leaves P ((drive xs).serve (host G) (ns', log, false))) :
    Leaves P ((drive (x :: xs)).serve (host G) (ns, log, false)) := by
  obtain ⟨⟨m, ns'⟩, hm, rfl, hq⟩ := got_of h
  rw [drive, _root_.Consensus.serve_ask, host, if_pos hx]
  simp only [hm]
  exact next ns' hq

/-- There is one node, which holds the term T at the height k. -/
def One (T : Term) (k : ℕ) (ns : Nodes) : Prop := ∃ c, ns = [(c, T)] ∧ InTerm toy c 2 T k

theorem passes (h s) : Passes toy ⟨h, one⟩ s cert := by
  refine ⟨List.pairwise_singleton _ _, fun x hx => ?_⟩
  cases List.mem_singleton.1 hx
  exact ⟨_, rfl, rfl⟩
theorem listed (h) :
    Listed (Term.size ⟨h, one⟩) (quorum (Term.size ⟨h, one⟩)) (Rust.bytes oneVote.val) cert := by
  rw [show Term.size ⟨h, one⟩ = 1 from rfl, show quorum 1 = 1 from rfl, cert]
  exact one_listed
theorem cert_eq (h) : certOf ⟨h, one⟩ (quorum (Term.size ⟨h, one⟩)) oneVote = cert := certOf_eq (listed h)
theorem finalizes (h) {x : header.Header} (hx : x.domain = ones) (v u) :
    Finalizes toy 2 ⟨h, one⟩ (toHeader x) v u (Rust.bytes oneVote.val) :=
  ⟨(congrArg dig hx).trans dig_ones, cert, listed h, passes _ _⟩
theorem is_one {h K} (hK : _root_.Consensus.Committee.input K = Rust.bytes seats.val) (hf : Term.Fits toy ⟨h, K⟩) :
    K = one :=
  _root_.Consensus.Committee.input_inj hf.2.2.2.2.2 one_keys hf.2.2.2.1 (by show 1 ≤ 1024; omega) (hK.trans one_input.symm)
theorem ones_turn : dig ones ≠ .replicate 48 0 := by rw [dig_ones]; decide

theorem launch_ok (h : ∀ g, ¬ Did log (.launch g)) :
    judge G log ns (.model (.launch (toHeader genesis))) ⦃ r =>
      (∃ sg, r.1 = some ⟨.launch (toHeader genesis), sg⟩) ∧ r.2 = ns ⦄ :=
  (spec_ok _).2 ⟨⟨_, if_pos ⟨rfl, h⟩⟩, rfl⟩

theorem start_ok (hG : G.length = 2) (h : Did log (.launch (toHeader genesis))) :
    judge G log [] (.start 2#u64 genesis seats) ⦃ r => r.1 = none ∧ One first 0 r.2 ⦄ := by
  refine spec_bind (client_start_spec hA 2#u64 genesis seats) fun r hr => (spec_ok _).2 ⟨rfl, ?_⟩
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 (hr.1.2 ⟨Nat.le_refl 2, one, one_input, one_fits⟩)
  obtain ⟨K, hK, hin⟩ := hr.2 c rfl
  obtain rfl := is_one hK hin.2.2.2.2.2.2
  have e : toCommittee c.committee = one := hin.2.2.2.2.1
  refine ⟨c, ?_, hin⟩
  rw [if_pos ⟨hG.symm, .inl h⟩]
  simp [e]

theorem step_ok (hG : G.length = 2) {h k} {x : header.Header} (hn : One ⟨h, one⟩ k ns) (hx : x.domain = ones)
    (hk : k < x.height.val) (ht : x.next = zeros) :
    judge G log ns (.step 0 x 1#u64 0#u64 oneVote) ⦃ r => (∃ sg, r.1 = some ⟨.accept ⟨h, one⟩ (toHeader x)
      (.finalized (.ofNat _ (x.height.val / 2)) 1 0 cert), sg⟩) ∧ True ⦄ := by
  obtain ⟨c, rfl, hc⟩ := hn
  refine spec_bind (step_spec hA c 2 _ k x 1#u64 0#u64 oneVote hc) fun r hr => (spec_ok _).2 ⟨⟨none, ?_⟩, trivial⟩
  have e : r.1 = true := hr.1.2 ⟨finalizes h hx _ _, hk, fun hh => hh ((congrArg dig ht).trans dig_zeros)⟩
  simp only [e, if_true, cert_eq, hG]
  rfl

theorem finalized_ok (hG : G.length = 2) {k} (hn : One first k ns) :
    judge G log ns (.finalized 0 turn 1#u64 0#u64 oneVote) ⦃ r =>
      (∃ sg, r.1 = some ⟨.accept first (toHeader turn) (.finalized 0 1 0 cert), sg⟩) ∧ r.2 = ns ⦄ := by
  obtain ⟨c, rfl, hc⟩ := hn
  refine spec_bind (finalized_spec hA c 2 _ k turn 1#u64 0#u64 oneVote hc) fun b hb => (spec_ok _).2 ⟨⟨none, ?_⟩, rfl⟩
  have e : b = true := hb.2 (finalizes _ rfl _ _)
  simp only [e, if_true, cert_eq, hG]
  rfl

theorem turn_ok (hn : One first 0 ns) :
    judge G log ns (.turn 0 turn oneVote seats) ⦃ r =>
      (∃ sg, r.1 = some ⟨.accept first (toHeader turn) (.attested cert), sg⟩) ∧ One second 1 r.2 ⦄ := by
  obtain ⟨c, rfl, hc⟩ := hn
  refine spec_bind (turn_spec hA c 2 _ 0 turn oneVote seats hc) fun r hr => (spec_ok _).2 ?_
  have fits : Term.Fits toy second :=
    ⟨ones_turn, dig_ones, Nat.le_refl 1, by show 1 ≤ 1024; omega, List.nodup_singleton _, one_keys⟩
  have e : r.1 = true := hr.1.2
    ⟨⟨Nat.zero_lt_one, Nat.le_refl 1, dig_ones, cert, listed _, passes _ _⟩, one, one_input, fits⟩
  obtain ⟨K, hK, hin⟩ := hr.2.1 e
  obtain rfl := is_one hK hin.2.2.2.2.2.2
  have eK : toCommittee r.2.committee = one := hin.2.2.2.2.1
  simp only [e, if_true, cert_eq, eK]
  exact ⟨⟨none, rfl⟩, r.2, rfl, hin⟩

theorem payload : (toProposal proposal).payload = (dig ones).1 := by simp [toProposal, proposal, dig]
theorem small : proposal.payload.val.length + 90 ≤ Usize.max := by
  have := Rust.usize_big; simp [proposal]; omega
theorem digest_ones {d : Array Std.U8 48#usize} {h} (e : dig d = _root_.Consensus.digest toy h) : dig d = dig ones :=
  e.trans dig_ones.symm

theorem vote_ok (hG : G.length = 2) (hv : G.valid = fun _ _ => true) (hn : One first 0 ns) (hl : Live log 0)
    (hh : Holds log first 0 0) (s : vote.Subject) (lists : List (vote.Subject × Slice Std.U8))
    (hs : s = .Notarize proposal ∧ lists = [] ∨ s = .Finalize proposal ∧ lists = [(.Notarize proposal, oneVote)]) :
    judge G log ns (.vote 0 0 0#usize 2#u64 s turn genesis lists) ⦃ r => (∃ sg, r.1 = some ⟨.vote 0 first 0 (toSubject s)
      ⟨toHeader turn, toHeader genesis, lists.map fun l => (toSubject l.1, cert)⟩, sg⟩) ∧ r.2 = ns ⦄ := by
  obtain ⟨c, rfl, hc⟩ := hn
  have hp : payloadLength s + 90 ≤ Usize.max := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact small
  have good : checked c.committee c.domain lists ⦃ b => b = true ⦄ := by
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (spec_ok _).2 rfl
    have hs : payloadLength (.Notarize proposal) + 90 ≤ Usize.max := small
    unfold checked
    refine spec_bind (committee_size_spec c.committee) fun n hn => ?_
    rw [hc.2.2.2.2.1] at hn
    refine spec_bind (quorum_spec n hn.ge) fun q hq =>
      spec_bind (body_spec (.Notarize proposal) (by omega)) fun y hy => ?_
    refine spec_bind (list_check_spec hA _ _ _ q oneVote hc.2.2.2.2.2.1 (body_fits hy hs)) fun b hb => ?_
    have e : b = true := (hb.2 first _ hc.2.2.2.2.1 hc.2.2.2.1 (by rw [Rust.deref_val, hy])).2
      ⟨cert, by rw [hq, hn]; exact listed _, passes _ _⟩
    exact spec_bind (Pₘ := fun b => b = true) ((spec_ok _).2 rfl) fun more hm => (spec_ok _).2 (by simp [e, hm])
  unfold judge Nodes.at
  dsimp only [List.getElem?_cons_zero]
  split
  case isTrue h => exact absurd (by rw [hG]; rfl) h
  case isFalse =>
  refine spec_bind (own_committee c) fun K hK => spec_bind (own_domain c) fun d hd => ?_
  subst hK hd
  refine spec_bind good fun g hg => ?_
  refine spec_bind (header_digest_spec hA turn) fun x hx => spec_bind (header_digest_spec hA genesis) fun y _ => ?_
  refine spec_bind (epoch_spec 2#u64 turn.height (by decide)) fun e he => ?_
  refine spec_bind (follows_spec hA 2#u64 genesis turn) fun link hlink => ?_
  refine spec_bind (is_last_spec 2#u64 turn.height (by decide)) fun last _ => ?_
  refine spec_bind (body_spec s (by omega)) fun b hb => ?_
  refine spec_bind (message_spec c.domain 0#usize b.deref (body_fits hb hp)) fun m _ =>
    (spec_ok _).2 ⟨⟨some (0, 0 :: 0 :: Rust.bytes m.val), ?_⟩, rfl⟩
  have link' : link = true := hlink.1.2 ⟨Nat.le_refl 2, ⟨rfl, dig_ones, fun _ => rfl⟩, by
    rw [if_pos (show (toHeader genesis).IsTurn from ones_turn)]; exact dig_ones⟩
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [List.map, cert_eq] <;> refine if_pos ⟨hl, hh, hg, ?_⟩
  · refine ⟨⟨by rw [payload, digest_ones hx], he, .inl ⟨link', by rw [hv]⟩⟩, by decide, fun w h1 h2 => ?_, ?_⟩
    · exact absurd (show w.val < 1 from h2) (by have : 0 < w.val := h1; omega)
    · rw [if_pos (by decide)]
      exact ⟨.inl rfl, by rw [hG]; rfl, .inr rfl⟩
  · exact List.mem_singleton.2 rfl

theorem attest_ok (hn : One first 0 ns) (hl : Live log 0) (hh : Holds log first 0 0)
    (ha : Accepted log first (toHeader turn)) :
    judge G log ns (.attest 0 0 0#usize turn) ⦃ r => (∃ sg, r.1 = some ⟨.vote 0 first 0 (.attest 1 (dig ones).1)
      ⟨toHeader turn, toHeader turn, []⟩, sg⟩) ∧ r.2 = ns ⦄ := by
  obtain ⟨c, rfl, hc⟩ := hn
  have big := Rust.usize_big
  refine spec_bind (own_domain c) fun d _ => spec_bind (header_digest_spec hA turn) fun x hx => ?_
  have h48 : x.to_slice.val.length = 48 := by simp
  refine spec_bind (attestation_spec turn.height x.to_slice (by omega)) fun y hy => ?_
  have hlen : y.deref.val.length = 57 := by
    rw [Rust.deref_val, ← Rust.bytes_length, hy]
    simp [_root_.Consensus.Subject.body, _root_.Consensus.length_be]
  refine spec_bind (message_spec d 0#usize y.deref (by omega)) fun m _ =>
    (spec_ok _).2 ⟨⟨some (0, 0 :: 0 :: Rust.bytes m.val), ?_⟩, rfl⟩
  simp only [digest_ones hx]
  exact if_pos ⟨hl, hh, .inl ha⟩

theorem use_ok (hl : Live log 0) :
    judge G log ns (.use 0 ones 0#usize (.ready ones)) ⦃ r => (∃ sg, r.1 = some
      ⟨.other 0 (0 :: 0 :: (ascii "simplex-lists" ++ (dig ones).1 ++ be 4 0 ++ 7 :: (dig ones).1)), sg⟩) ∧ True ⦄ := by
  have big := Rust.usize_big
  refine spec_bind (ready_spec ones) fun y hy => ?_
  have hlen : y.deref.val.length = 49 := by rw [Rust.deref_val, ← Rust.bytes_length, hy, List.length_cons, (dig ones).2]
  refine spec_bind (message_spec ones 0#usize y.deref (by omega)) fun m hm => (spec_ok _).2 ⟨⟨none, ?_⟩, trivial⟩
  simp only [hm, Rust.deref_val, hy]
  exact if_pos hl

/-- The log after the draw of the key. -/
abbrev drawn : Log := [(.draw, some (List.replicate 1952 0))]

theorem did_iff {c : Call} : Did log c ↔ c ∈ log.map (·.1) := by simp [Did]
theorem key_zero (h : keys log = [List.replicate 1952 0]) (he : ¬ Did log (.erase 0)) (t) :
    Live log 0 ∧ Holds log ⟨t, one⟩ 0 0 := ⟨⟨by rw [h]; exact Nat.zero_lt_one, he⟩, _, rfl, by rw [h]; rfl⟩

theorem rest_of_run : Leaves (fun r => r.2.2.2 = false ∧ r.2.2.1.map (·.1) = entries ∧
    keys r.2.2.1 = [List.replicate 1952 0]) ((drive calls.tail).serve (host (setting true)) ([], drawn, false)) := by
  have ps : (Drive.vote 0 0 0#usize 2#u64 (.Finalize proposal) turn genesis [(.Notarize proposal, oneVote)]).Small :=
    ⟨small, fun x hx => by cases List.mem_singleton.1 hx; exact small⟩
  refine keep trivial (launch_ok fun g => by simp [did_iff]) fun y1 => ?_
  refine stay (Q := One first 0) trivial (start_ok rfl ⟨_, List.mem_cons_self⟩) fun ns hn => ?_
  have k := fun (log : Log) h he => key_zero (log := log) h he (toHeader genesis)
  refine keep ⟨small, nofun⟩ (vote_ok rfl rfl hn (k _ rfl (by simp [did_iff])).1 (k _ rfl (by simp [did_iff])).2 _ _
    (.inl ⟨rfl, rfl⟩)) fun y2 => ?_
  refine keep ps (vote_ok rfl rfl hn (k _ rfl (by simp [did_iff])).1 (k _ rfl (by simp [did_iff])).2 _ _
    (.inr ⟨rfl, rfl⟩)) fun y3 => ?_
  refine keep trivial (finalized_ok rfl hn) fun y4 => ?_
  refine keep trivial (attest_ok hn (k _ rfl (by simp [did_iff])).1 (k _ rfl (by simp [did_iff])).2
    ⟨_, _, List.mem_cons_self⟩) fun y5 => ?_
  refine move _ (Q := One second 1) trivial (turn_ok hn) fun ns' y6 hn' => ?_
  refine go trivial (step_ok rfl hn' rfl (by decide) rfl) fun _ y7 => ?_
  refine go trivial (use_ok (k _ rfl (by simp [did_iff])).1) fun _ y8 => ?_
  exact ⟨rfl, rfl, rfl⟩

end Steps

theorem few {log : Log} (h : log.map (·.1) = entries) (hk : keys log = [List.replicate 1952 0]) (t) :
    Few log ⟨t, one⟩ := by
  intro e
  refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj hn => hn ⟨0, ?_⟩)).le.trans (Nat.zero_le _)
  obtain rfl : j = 0 := Nat.lt_one_iff.1 (Finset.mem_range.1 hj)
  refine ⟨(key_zero hk (by simp [did_iff, h, entries]) t).2, by simp [did_iff, h, entries], ?_⟩
  rintro ⟨s, s', g, g', hc, h1, h2⟩
  simp only [did_iff, h, entries, List.mem_cons, reduceCtorEq, Call.vote.injEq, false_or, or_false,
    List.not_mem_nil] at h1 h2
  rcases h1 with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
    rcases h2 with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> simp [_root_.Consensus.Conflict] at hc

theorem leaves_serve_fst {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
    (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2

theorem no_leaf {α : Type} {P Q : α → Prop} {p : Closed α} (hp : Leaves P p) (hq : Leaves Q p) : ∃ a, P a ∧ Q a := by
  induction p with
  | ret a => exact ⟨a, hp, hq⟩
  | draw p k ih => obtain ⟨b, _⟩ := p.support_nonempty; exact ih b (hp b) (hq b)
  | ask x => exact x.elim

/-- **A run through a turn.** With certainty no call fails, the log holds exactly the entries above, and the header of
the second term is trusted. -/
theorem run : chance ((fun r => r.2 = false ∧ r.1.map (·.1) = entries ∧ Trusted r.1 (toHeader top)) <$>
    @playCode (setting true) (extOf (setting true).toSuite) 1 (drive calls)) = 1 := by
  let _ : Ext := extOf toy
  have e : got (judge (setting true) [] [] (.model .draw)) = some (some { entry := .draw }, []) := by
    obtain ⟨r, hr, rfl⟩ := got_of (P := fun r => r = (some { entry := .draw }, []))
      (r := judge (setting true) [] [] (.model .draw)) ((spec_ok _).2 (congrArg (·, _) (if_pos trivial)))
    exact hr
  have play : playCode (setting true) 1 (drive calls) = .draw (PMF.pure (List.replicate 1952 0, [])) fun k =>
      (·.1.2.2) <$> ((drive calls.tail).serve (host (setting true)) ([], [(.draw, some k.1)], false)).serve
        (_root_.Consensus.store (setting true).toSuite 1) ([k], [.draw]) := by
    rw [playCode, show drive calls = .ask (.model .draw) fun _ => drive calls.tail from rfl, _root_.Consensus.serve_ask,
      host, if_pos (show (Drive.model .draw).Small from trivial)]
    simp only [e]
    rfl
  show chance (_ <$> playCode (setting true) 1 (drive calls)) = 1
  rw [_root_.Consensus.chance_map, play, _root_.Consensus.ex_draw, tsum_eq_single (List.replicate 1952 0, []) fun b hb => by
    rw [PMF.pure_apply_of_ne _ _ hb, zero_mul], PMF.pure_apply_self, one_mul, ENNReal.toReal_eq_one_iff]
  refine le_antisymm (_root_.Consensus.ex_le_const fun _ => _root_.Consensus.ind_le_one _) ?_
  refine (_root_.Consensus.ex_const _ 1).ge.trans (_root_.Consensus.ex_le_of_leaves (P := fun r : Log × Bool => r.2 = false ∧
    r.1.map (·.1) = entries ∧ keys r.1 = [List.replicate 1952 0])
    (by exact leaves_bind (leaves_serve_fst rest_of_run _ _) fun r hr => hr) ?_)
  rintro ⟨log, b⟩ ⟨hb, h, hk⟩
  refine (_root_.Consensus.ind_true ⟨hb, h, ?_⟩).ge
  have did : ∀ c ∈ entries, Did log c := fun c hc => did_iff.2 (h ▸ hc)
  have t0 : Trusted log first.turn := .genesis (did _ (by simp [entries]))
  have t1 : Trusted log second.turn := .few t0 ⟨.attested cert, did _ (by simp [entries])⟩ (few h hk _)
  exact .few t1 ⟨.finalized 1 1 0 cert, did _ (by simp [entries])⟩ (few h hk _)

/-- **Control.** If the code's check passes every signature and the suite's passes none, the two games differ. -/
theorem control : ¬ @Same (setting false) (extOf toy) 0
    (drive [.model (.launch (toHeader genesis)), .start 2#u64 genesis seats, .step 0 next 1#u64 0#u64 oneVote]) := by
  let _ : Ext := extOf toy
  intro same
  have took : Leaves (fun r => ∃ e y early, r.1 = (.accept first (toHeader next) (.finalized e 1 0 cert), y) :: early)
      (playCode (setting false) 0
        (drive [.model (.launch (toHeader genesis)), .start 2#u64 genesis seats, .step 0 next 1#u64 0#u64 oneVote])) := by
    refine leaves_bind (leaves_serve_fst (P := fun r : Unit × Nodes × Log × Bool => ∃ e y early,
      r.2.2.1 = (.accept first (toHeader next) (.finalized e 1 0 cert), y) :: early) ?_ _ _) fun r hr => hr
    refine keep trivial (launch_ok fun g => by simp [did_iff]) fun y1 => ?_
    refine stay (Q := One first 0) trivial (start_ok rfl ⟨_, List.mem_cons_self⟩) fun ns hn => ?_
    exact go trivial (step_ok rfl hn rfl (by decide) rfl) fun _ y => ⟨_, y, _, rfl⟩
  rw [same] at took
  obtain ⟨⟨log, _⟩, ⟨e, y, early, rfl⟩, hs⟩ := no_leaf took
    (leaves_bind (P' := fun r : Log × Bool => _root_.Consensus.Sound (setting false) r.1)
      (_root_.Consensus.play_leaves (setting false) 0 _) fun _ h => h)
  obtain ⟨_, _, bad⟩ := ((hs _ _ _ List.suffix_rfl).2.2.1 _ List.mem_cons_self).2 _ List.mem_cons_self
  cases bad

end Refine.Chain.Witness
end
