import Refine.GlazeLasting.Proof.Setup.Party.Base
import Refine.GlazeLasting.Proof.Setup.Party.Settle
import Refine.GlazeLasting.Proof.Session.Base
import Refine.GlazeLasting.Proof.Late.Base
/-! # Steps 8 to 11 of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
attribute [local irreducible] Glaze.Runs

abbrev Sums := zeroize.Zeroizing (alloc.vec.Vec (Std.Array zq.Zq 31#usize))
theorem bok {T E : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
theorem berr {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem step' {α γ β : Type} {x : Result α} {f : α → Result γ} {s : Option β} {R : γ → β → Prop} {Q : α → Prop} (h : x ⦃ Q ⦄) (k : ∀ a, Q a → Runs (f a) s R) :
    Runs (x >>= f) s R := Glaze.Runs.step (spec_mono h k)
/-- A loop that pushes one sum for each partner. -/
theorem push_loop {β : Type} (body : Span × Sums → Result (ControlFlow (Span × Sums) β)) (n : Usize) (K : List Cols) (hK : K.length = n.val) (fin : Sums → β) (s₀ : Sums)
    (h0 : s₀.val.val = []) (hs : ∀ (i : Usize) it it' (s : Sums) (hi : i.val < K.length), nextOf it = ok (some i, it') → s.val.val.length = i.val →
      body (it, s) ⦃ r => ∃ s' a, r = .cont (it', s') ∧ s'.val.val = s.val.val ++ [a] ∧ IsCols a K[i.val] ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (fin s))) :
    loop body (⟨0#usize, n⟩, s₀) ⦃ r => ∃ s, r = fin s ∧ List.Forall₂ IsCols s.val.val K ⦄ := by
  refine index_loop body (fun k s => List.Forall₂ IsCols s.val.val (K.take k)) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' s hi nx h
    refine spec_mono (hs i it it' s (by omega) nx (by rw [h.length_eq]; simp; omega)) ?_
    rintro _ ⟨s', a, rfl, e, c⟩
    exact ⟨_, rfl, by rw [e, List.take_succ_eq_append_getElem (by omega)]; exact List.rel_append h (.cons c .nil)⟩
  · intro it it' s nx h
    rw [hd it it' s nx]
    exact (spec_ok _).2 ⟨_, rfl, s, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩
theorem alloc_to (a : Std.Array zq.Zq 31#usize) (k : ℕ) {i : Usize} (hi : i.val = k ∧ k ≤ 31) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) a ⟨i⟩ ⦃ s => s.val = a.val.take k ⦄ := hi.1 ▸ GlazeJoined.Sign.array_to a i (by simp; omega)
theorem room_spec (s) : setup.room s ⦃ z => z.val.val = [] ⦄ := by simp [setup.room, zeroize.Zeroizing.new]
theorem hashes_length {a : Ask} {π : Pairs} (h : π.place < a.N) (dg step) {K : List Cols} (hK : K.length = a.N - 1) : (hashes a π dg step K).length = 96 * (a.N - 1) := by
  rw [hashes, GlazeJoined.Sign.flat_length _ 96 _ fun x _ => by simp [Pairs.hand, Pairs.tag, Trees.sums, Glaze.digest, Mldsa.read], List.length_zip, others_length h, hK,
    min_self, Nat.mul_comm]
theorem lanes_length {a : Ask} {x y} (h : lanes a x = .ok y) : y.length = 12 := by
  unfold lanes need at h
  dsimp only at h
  split at h <;> cases h
  simp
theorem forall_get {α β : Type} {R : α → β → Prop} {x : List α} {y : List β} (h : List.Forall₂ R x y) {i} (hi : i < x.length) :
    R x[i] (y[i]'(h.length_eq ▸ hi)) := (List.forall₂_iff_get.1 h).2 i hi _
theorem key_open {e : moulin_mpc.labels.Echo} (h : titleOf e = ascii "key-open") (p : ∀ n, e ≠ .Toss n) : e = .KeyOpen := by
  cases e <;> first | rfl | exact absurd rfl (p _) | exact absurd h (by decide)

variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] [Shares]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run' ε ω}
  (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs' B c r)
include h
theorem RunIs'.place_lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
theorem RunIs'.places : r.ch.parties.places .signers = List.range r.ask.N := h.channel.2.2.2.1 ▸ (places_eq r.ask).1
theorem RunIs'.old : ¬ r.ch.parties.IsNew r.ch.place := h.channel.2.2.1.old.1
theorem RunIs'.others : (r.ch.parties.others .signers r.ch.place).length = r.ask.N - 1 := by
  rw [Parties.others, h.places, ← h.pairs.2.1, List.length_erase_of_mem (List.mem_range.2 h.place_lt), List.length_range]
theorem RunIs'.seen : r.ch.place ∈ r.ch.parties.places .signers := by rw [h.places, ← h.pairs.2.1]; exact List.mem_range.2 h.place_lt
theorem RunIs'.provers (hr : 19 ≤ r.round) : c.provers.val.length = r.ask.N - 1 ∧ r.provers.length = r.ask.N - 1 ∧ c.verifiers.val.length = r.ask.N - 1 ∧
    r.verifiers.length = r.ask.N - 1 := by
  obtain ⟨a, b, d, e⟩ := h.columns
  rw [if_neg (by omega)] at e
  have := a.length_eq; have := b.length_eq; omega
variable {n : moulin_mpc.channel.Channel} {M : moulin_mpc.channel.Landed} {l : Landed} {d : Bytes}
/-- The lengths of a listed field and of the handed field in a reply of three fields. -/
theorem RunIs'.heard {fs} (hl : Heard r.ch fs M l) : (∀ i k, fs[i]? = some (plain .listed [.bytes k] .signers .signers) → (l.common.getD i []).length = r.ask.N * k) ∧
    (∀ i k, fs[i]? = some (plain .handed [.bytes k] .signers .signers) → (l.own.getD i []).length = k * (r.ask.N - 1)) := by
  obtain ⟨-, ⟨-, f⟩, rfl⟩ := hl
  refine ⟨fun i k e => ?_, fun i k e => ?_⟩
  · rw [((f i _ e).1 fun _ => .inl h.old).1]
    simp [Field.common, plain, Field.entryOf, len_flatMap, h.places]
  · rw [((f i _ e).2 h.channel.2.1).1]
    simp [Field.own, plain, h.seen, h.others, len, Nat.mul_comm]

include w sg
/-- The message of the next round leaves, with new weights, rows and check. -/
theorem went (hr : 19 ≤ r.round ∧ r.round ≤ 22) (hn : ChannelIs n { r.ch with dg := d }) {fi FI la LA se SE ow OW ro RO ma MA CO} (k : Usize) (hk : k.val = r.round + 1)
    (weights : Option.Rel FirstIs fi FI ∧ Option.Rel (SecondIs r.ask) se SE ∧ ints la.val = LA ∧ (21 ≤ r.round + 1 → LA.length = 12))
    (own : Option.Rel OwnIs ow OW) (row : Option.Rel (Stores · (r.ch.place = 0) ·) ro RO)
    (mac : 22 ≤ r.round + 1 → MacIs r.ch (r.ask.fields En 22) ma MA CO ∧ (r.round + 1 = 22 → CO = none)) (y : alloc.vec.Vec (alloc.vec.Vec U8)) {data}
    (hd : owned y.val = data) (sized : List.Forall₂ (Sized r.ch) (r.ask.fields En k.val) data) :
    Runs (setup.Run.send I { c with channel := n, first := fi, lanes := la, second := se, own := ow, row := ro, mac := ma } k y)
      (pure (Run'.send calls En { r with ch := { r.ch with dg := d }, first := FI, lanes := LA, second := SE, mine := OW, row := RO, mac := MA, commits := CO } k.val data) :
        Go _).run (Went B c.request r.round) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.channel
  refine Glaze.Runs.some (spec_mono (send_spec' w B sg (c := { c with channel := n, first := fi, lanes := la, second := se, own := ow, row := ro, mac := ma })
    h.request.1 h.prep.1 hn c2 c4 k y hd sized) ?_)
  rintro _ ⟨z, m, rfl, e1, e2, e3⟩
  refine ⟨⟨z, rfl, e1⟩, fun _ => hk ▸ message_length (ch := { r.ch with dg := d }) c2 sized, rfl, h.round.1, fun i hi => ⟨h.request, ⟨hi, by dsimp only; omega⟩, ⟨e2, c2, c3, c4, fun t => by have := c5 t; omega⟩, fun _ => ⟨e3, congrArg (r.ask.fields En) hk⟩,
    h.pairs, ⟨h.coins.1, fun t => by simp at t, h.coins.2.2⟩, ?_, ⟨h.prep.1, fun t => by dsimp only at t; omega, fun t => by simp at t, fun t => by dsimp only at t; omega,
      fun t => by dsimp only at t; omega, fun t => by dsimp only at t; omega⟩, ⟨h.kept.1, row⟩, ⟨h.lifted.1, h.lifted.2.1, fun t => by dsimp only at t; omega⟩,
    ⟨h.share.1, fun _ => h.share.2.1 (by omega), fun _ => h.share.2.2.1 (by omega), own⟩,
    ⟨h.ends.1, h.ends.2.1, h.ends.2.2.1, fun t => by dsimp only at t; omega, fun t => by dsimp only at t; omega⟩, ?_, weights, mac⟩⟩
  · obtain ⟨t1, t2, t3, t4, -⟩ := h.tosses
    rw [if_neg (by omega)] at t2 t3
    exact ⟨t1, by rw [if_neg (by simp)]; exact t2, by rw [if_neg (by dsimp only; omega)]; exact t3, t4, fun t => by dsimp only at t; omega⟩
  · obtain ⟨a, b, e, f⟩ := h.columns
    rw [if_neg (by omega)] at f
    exact ⟨a, b, e, by rw [if_neg (by dsimp only; omega)]; exact f⟩
omit sg in
theorem tossed_runs (hr : 11 ≤ r.round) (hn : ChannelIs n { r.ch with dg := d }) (i : U8) (hi : i.val = 4 ∨ i.val = 5) (hl : Heard r.ch [tossing' i.val .signers .signers] M l) :
    Runs (moulin_mpc.toss.Tosses.open c.tosses n M i) (Run'.tossed calls { r with ch := { r.ch with dg := d } } l i.val).run fun x y => match y with
      | .ok t => ∃ k, x = .Ok k ∧ bytes k.sum.val = t | .error e => ∃ e', x = .Err e' ∧ e = .Engine e' := by
  obtain ⟨t1, -, t3, -⟩ := h.tosses
  rw [if_neg (by omega)] at t3
  obtain ⟨⟨l₀, i₀⟩, e, f⟩ := t3
  rw [show r.listed = _ from e] at t1
  have := tosses_open w (ch := { r.ch with dg := d }) hn t1 hl (f := tossing' i.val .signers .signers) rfl trivial (fun _ => .inl h.old)
    (fun f₀ m j hj => ⟨f f₀ m ▸ hj, entry_same ..⟩) (i := i) (by omega)
  unfold Run'.tossed
  dsimp only at this ⊢
  rw [show r.listed = _ from e, owed_some]
  dsimp only
  generalize toss calls _ l₀ i₀ (i.val - 4) l 0 i.val = y at this ⊢
  cases y with
  | ok y => refine Glaze.Runs.some (y := Except.ok y.total) (spec_mono this fun x q => ?_); cases x; exacts [⟨_, rfl, congrArg Coin.total q⟩, q.elim]
  | error e => refine Glaze.Runs.some (y := Except.error (error.Abort.Engine e)) (spec_mono this fun x q => ?_); cases x; exacts [q.elim, ⟨_, rfl, congrArg _ (Eq.symm q)⟩]

variable (hn : ChannelIs n (r.ch.absorb calls l)) (hl : Heard r.ch (r.ask.fields En r.round) M l)
include hn hl
omit w sg hl in
theorem RunIs'.absorbed (hr : r.round ≠ 0) : ∃ d, r.ch.absorb calls l = { r.ch with dg := d } ∧ ChannelIs n { r.ch with dg := d } := by
  have t : r.ch.task = none := by by_contra t; exact hr (h.channel.2.2.2.2 t)
  have : r.ch.absorb calls l = { r.ch with dg := l.digest calls r.ch.dg } := by simp only [Chan.absorb, t]
  exact ⟨_, this, this ▸ hn⟩
include G F
theorem claim_runs (hr : r.round = 19) : Runs (setup.Run.claim I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.claim calls En l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨p1, p2, -⟩ := h.provers (by omega)
  have fit := h.request.1.2.2.2
  have N := fit.2.2.2
  rw [hr] at hl
  rw [e]
  unfold setup.Run.claim Run'.claim
  dsimp only
  refine Runs.go (tossed_runs w h (by omega) hn 4#u8 (.inl rfl) hl) ?_ ?_
  swap
  · rintro _ _ ⟨x, rfl, rfl⟩; simp only [berr, bind_tc_ok, from_engine]; exact (spec_ok _).2 rfl
  rintro _ _ ⟨k, rfl, rfl⟩
  simp only [bok, bind_tc_ok, moulin_mpc.toss.Coin.impl.sum, core.option.Option.as_ref]
  refine Runs.drawn (Rows.first (G := G) _ _ h.request.1) fun f x _ hf => ?_
  have ho := h.share.2.2.2
  generalize eo : c.own = o at ho ⊢
  generalize eO : r.mine = O at ho ⊢
  cases ho with
  | none => simp only [due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some o O ho =>
  simp only [due_some, bind_tc_ok, bok, owed_some, Std.lift, secret_deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine step' (Rows.firstSum (G := G) hf ho.2.2.1 ho.2.2.2) fun row e1 => step' (room_spec _) fun s0 e0 => step' (push_loop _ _ (r.provers.map fun p => x.sum p.tags)
    (by simp [p1, p2]) id s0 e0 (fun i it it' s hi nx ls => ?_) fun it it' s nx => by simp only [setup.Run.claim_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.provers.val.length := by simpa [p1, p2] using hi
    have q := forall_get h.columns.1 hi'
    simp only [setup.Run.claim_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    exact spec_bind (GlazeJoined.Sign.vec_at _ i hi') fun p ep => spec_bind (Rows.firstSum (G := G) hf (ep ▸ q.1.tags) q.2.2) fun a ea =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, a, rfl, ev, by simpa using ea⟩
  rintro _ ⟨s, rfl, hs⟩
  refine step' (alloc_to row 12 (by simp)) fun u eu => step' (Arith.Laws.pack u _ (eu ▸ AreZ.take e1 12) (by simp [eu]; omega)) fun li e2 => ?_
  refine Runs.drawn (Rows.claims (G := G) _ _ _ hf h.pairs.1 (by rw [deref_val]; exact h.share.2.2.1 (by omega)) (by simp [h.share.2.1 (by omega)])
    (by rw [deref_val]; exact ho.1) ho.2.1) fun cl z _ ⟨e3, l3⟩ => step' (Arith.Laws.pack _ _ (by rw [deref_val]; exact e3) (by simp [e3.length, l3]; omega)) fun cb e4 =>
    step' (Rows.hashes (G := G) _ _ _ fit h.pairs.1 (by rw [deref_val]; exact hs) (by simp [p2])) fun hb e5 => ?_
  refine went w sg h (by omega) hn 20#usize (by rw [hr]; rfl) ⟨.some hf, h.weights.2.1, h.weights.2.2.1, fun t => by omega⟩ (.some ho) h.kept.2 (fun t => by omega) _ ?_
    (.cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) .nil)))
  · rw [listed_val]; simp only [owned, List.map_cons, List.map_nil, e2, e4, show bytes hb.val = _ from e5]; rfl
  · simp [plain, Field.sent, Field.entryOf, h.seen]
  · simp [plain, Field.sent, Field.entryOf, h.seen, l3, Form.len]
  · simp [plain, Field.sent, Field.entryOf, h.seen, h.others, hashes_length h.place_lt, p2, len, Nat.mul_comm]
theorem claimed_runs (hr : r.round = 20) : Runs (setup.Run.claimed I { c with channel := n } c.request.shape c.channel.digest M)
    ({ r with ch := r.ch.absorb calls l }.claimed calls En r.ch.dg l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨-, -, p1, p2⟩ := h.provers (by omega)
  have fit := h.request.1.2.2.2
  have N := fit.2.2.2
  rw [hr] at hl
  obtain ⟨l0, l2⟩ := h.heard hl
  have l0 := l0 0 198 rfl
  have l2 := l2 2 96 rfl
  have three : l.fields.length = 3 := by rw [hl.2.2]; rfl
  rw [e, ← h.channel.1.dg]
  unfold setup.Run.claimed Run'.claimed
  dsimp only
  have ho := h.weights.1
  generalize c.first = o at ho ⊢
  generalize r.first = O at ho ⊢
  cases ho with
  | none => simp only [core.option.Option.as_ref, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some f x hf =>
  simp only [core.option.Option.as_ref, due_some, bind_tc_ok, bok, owed_some, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine step' (room_spec _) fun s0 e0 => step' (common_spec w hl.1 (by simp [three])) fun y ey => step' (Tests.listed (G := G) (a := r.ask) y _ _ h.request.1.2.2.1 N (by simp)
    (by rw [Slice.length, ← bytes_length, ey]; simpa using l0)) fun o ho => ?_
  rw [ey, width_val] at ho
  change Alike _ o (Setup.listed _ (l.common.getD 0 []) 12) at ho
  cases e1 : Setup.listed r.ask (l.common.getD 0 []) 12 with
  | error z => rw [e1] at ho; rw [Late.alike_error ho, tested_error]; simp only [berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | ok R =>
  rw [e1] at ho
  obtain ⟨v, rfl, r1, r2, r3⟩ := Late.alike_ok ho
  simp only [bok, bind_tc_ok, tested_ok]
  refine step' (push_loop _ _ (r.verifiers.map fun p => x.sum p.keys) (by simp [p1, p2]) id s0 e0 (fun i it it' s hi nx ls => ?_)
    fun it it' s nx => by simp only [setup.Run.claimed_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.verifiers.val.length := by simpa [p1, p2] using hi
    have q := forall_get h.columns.2.1 hi'
    simp only [setup.Run.claimed_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    exact spec_bind (GlazeJoined.Sign.vec_at _ i hi') fun p ep => spec_bind (Rows.firstSum (G := G) hf (ep ▸ q.1.keys) q.2.2) fun a ea =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, a, rfl, ev, by simpa using ea⟩
  rintro _ ⟨s, rfl, hs⟩
  refine step' (private_spec w hl.1 (by simp [three])) fun z ez => step' (Tests.test (G := G) _ _ z _ _ _ fit h.pairs.1 (by rw [Slice.length, ← bytes_length, ez]; exact l2)
    (by rw [deref_val]; exact h.columns.2.1.imp fun _ _ q => q.1) p2 (by rw [deref_val]; exact r1) r2 (fun y m => (r3 y m).ge) (by rw [deref_val]; exact hs) (by simp [p2])) fun o ho => ?_
  rw [ez] at ho
  rw [show test r.ask r.π _ 20 (l.own.getD 2 []) _ _ _ = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have f1 : l.fields[(1#usize).val]? = some (plain .summed [⟨36, 44, 0⟩] .signers .signers) := by rw [hl.2.2]; rfl
  have same : (plain .summed [⟨36, 44, 0⟩] .signers .signers).common r.ch.parties = [Form.summed ⟨36, 44, 0⟩ r.ask.N] := by simp [plain, Field.common, h.places]
  have fits := (hl.2.1.2 1 _ f1).1 fun _ => .inl h.old
  refine step' (MoulinUnaided.Engine.forms_spec hl.1 f1) fun fs hv => ?_
  rw [hl.2.1.1, same] at hv
  rw [same] at fits
  have len : fs.val.length = 1 := by simpa [formsOf] using congrArg List.length hv
  refine step' (GlazeJoined.Sign.vec_at _ _ (by simp [len])) fun u hu => step' (common_spec w hl.1 (by simp [three])) fun y1 ey1 => ?_
  have fu : formOf u = Form.summed ⟨36, 44, 0⟩ r.ask.N := by simpa [formsOf, hu] using List.getElem_of_eq hv (i := 0) (by simp [formsOf, len])
  have cl := clog_small N
  have bits : u.bits.val = 44 + Nat.clog 2 r.ask.N := congrArg Form.bits fu
  refine step' (read_words (v := u) (by rw [fu]; exact ⟨by simp only [Form.summed, if_true]; omega, by simp only [Form.summed, if_true]; omega, by simp [Form.summed]⟩) (by omega)
    (by have := fits.1; rw [fu, ← bytes_length, ey1]; simpa using this)) fun ws hw => ?_
  rw [fu, ey1] at hw
  refine step' (Tests.lanes (G := G) _ h.request.1 (by simpa [Form.read, Form.summed, unpack] using congrArg List.length hw)) fun o ho => ?_
  rw [deref_val, hw] at ho
  rw [show lanes r.ask (Form.read _ (l.common.getD 1 [])) = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok la =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have two := h.tosses.2.1
  rw [if_neg (by omega)] at two
  refine step' (tosses_opening h.tosses.1 (i := 5#u8) (by simp [two])) fun op eo =>
    went w sg h (by omega) hn 21#usize (by rw [hr]; rfl) ⟨.some hf, h.weights.2.1, rfl, fun _ => lanes_length ho.symm⟩ h.share.2.2.2 h.kept.2 (fun t => by omega) _
      (by rw [listed_val]; exact congrArg (· :: []) eo) (.cons (fun _ _ => ?_) .nil)
  rw [h.tosses.1.2.2.2.1 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)]
  simp [tossing', plain, Field.entryOf]
theorem tie_runs (hr : r.round = 21) : Runs (setup.Run.tie I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.tie calls En l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨p1, p2, -⟩ := h.provers (by omega)
  have fit := h.request.1.2.2.2
  have N := fit.2.2.2
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  rw [hr] at hl
  rw [e]
  unfold setup.Run.tie Run'.tie
  dsimp only
  refine Runs.go (tossed_runs w h (by omega) hn 5#u8 (.inr rfl) hl) ?_ ?_
  swap
  · rintro _ _ ⟨x, rfl, rfl⟩; simp only [berr, bind_tc_ok, from_engine]; exact (spec_ok _).2 rfl
  rintro _ _ ⟨k, rfl, rfl⟩
  have ho := h.weights.1
  generalize c.first = o at ho ⊢
  generalize r.first = O at ho ⊢
  cases ho with
  | none => simp only [core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, bok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some f x hf =>
  simp only [core.option.Option.take, uncurry_apply_pair, due_some, bok, bind_tc_ok, moulin_mpc.toss.Coin.impl.sum, owed_some]
  refine Runs.drawn (Rows.second (G := G) _ _ _ h.request.1 hf (by rw [deref_val, ← h.pairs.1.2, h.pairs.1.1.1])) fun se Y _ hs => ?_
  have ho := h.share.2.2.2
  generalize c.own = o at ho ⊢
  generalize r.mine = O at ho ⊢
  cases ho with
  | none => simp only [due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some o O ho =>
  simp only [due_some, bind_tc_ok, bok, owed_some, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine step' (Rows.secondSum (G := G) _ hs (pl ▸ h.place_lt) ho.2.2.1 ho.2.2.2) fun row e1 => step' (room_spec _) fun s0 e0 =>
    step' (push_loop _ _ (r.provers.map fun p => Y.sum r.π.place p.tags) (by simp [p1, p2]) id s0 e0 (fun i it it' s hi nx ls => ?_)
      fun it it' s nx => by simp only [setup.Run.tie_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.provers.val.length := by simpa [p1, p2] using hi
    have q := forall_get h.columns.1 hi'
    simp only [setup.Run.tie_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    exact spec_bind (GlazeJoined.Sign.vec_at _ i hi') fun p ep => spec_bind (Rows.secondSum (G := G) _ hs (pl ▸ h.place_lt) (ep ▸ q.1.tags) q.2.2) fun a ea =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, a, rfl, ev, by simpa [pl] using ea⟩
  rintro _ ⟨s, rfl, hs'⟩
  have hw := h.kept.2
  generalize c.row = o' at hw ⊢
  generalize r.row = O' at hw ⊢
  cases hw with
  | none => simp only [due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some ro S hw =>
  simp only [due_some, bind_tc_ok, bok, owed_some]
  have ll : c.lanes.val.length = 12 := by rw [← h.weights.2.2.2 (by omega), ← h.weights.2.2.1]; simp [ints]
  refine step' (Rows.element (G := G) _ hs hf hw (by simpa using ll)) fun el he => ?_
  rw [deref_val, h.weights.2.2.1] at he
  have cm := check_commit w (e := Array.make 2#usize [.KeyCommit, .KeyOpen]) (a := "key-commit") (b := "key-open") rfl rfl rfl (fun _ => ⟨by simp, by simp⟩) hn h.coins.1
    (sets := alloc.slice.Slice.into_vec (Array.make 1#usize [(el, alloc.vec.Vec.new U64)]).to_slice) (first := decide (r.ch.place = 0))
    (δ := [(S.held (r.ch.place = 0) 0).check ⟨Y.factor x, -Y.constant r.lanes⟩]) fun _ => by
      rw [listed_val]; exact .cons ⟨1, 8204, S, _, _, 0, he, .inr ⟨rfl, rfl⟩, by
        simp only [Finset.univ_unique, Finset.sum_singleton, MoulinUnaided.group, Pi.zero_apply, dite_eq_ite, ite_self]
        rw [show (fun _ : Fin 3 => (0 : Fp)) = 0 from rfl, map_zero, zero_sub]; rfl⟩ .nil
  rw [if_pos (show ({ r.ch with dg := bytes n.digest.val } : Chan).party = true from h.channel.2.1), List.sum_singleton, ← h.pairs.2.1] at cm
  refine step' cm fun o ho' => ?_
  generalize Checking.start calls _ "key-commit" "key-open" _ = y at ho' ⊢
  match o, y, ho' with
  | .Err _, .error _, q => rw [q, engined_error]; simp only [berr, bind_tc_ok, from_engine]; exact Glaze.Runs.ok rfl
  | .Ok (ma, rd), .ok (K, R), ⟨⟨k1, k2, k3, k4, k5, _, k6⟩, ⟨_, q2, q3⟩, q4, q5⟩ =>
  dsimp only at k1 k2 k3 k4 k5 k6 q2 q3 q4 q5
  rw [q5] at q3
  obtain ⟨y0, eR, sz⟩ : ∃ y0, R.data = [y0] ∧ Sized r.ch (echo "key-commit" [.bytes 81] .signers .signers) y0 := by
    revert q3; generalize R.data = z; rintro (_ | ⟨a, _ | _⟩); exact ⟨_, rfl, a⟩
  obtain ⟨v0, ev, ey⟩ : ∃ v0, rd.data.val = [v0] ∧ bytes v0.val = y0 := by simpa [owned, eR] using q2
  simp only [bok, bind_tc_ok, engined_ok, eR, List.getD_cons_zero, alloc.vec.Vec.remove, ev, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, uncurry_apply_pair]
  refine step' opened_spec fun i ei => step' (alloc_to row 23 ⟨ei, by simp⟩) fun u eu => step' (Arith.Laws.pack u _ (eu ▸ AreZ.take e1 23) (by simp [eu]; omega)) fun li e2 =>
    step' (Rows.hashes (G := G) _ _ _ fit h.pairs.1 (by rw [deref_val]; exact hs') (by simp [p2])) fun hb e5 => ?_
  obtain ⟨rn, er⟩ := Option.isSome_iff_exists.1 (k4.trans h.channel.2.1)
  refine went w sg h (by omega) hn 22#usize (by rw [hr]; rfl) ⟨.none, .some hs, h.weights.2.2.1, fun _ => h.weights.2.2.2 (by omega)⟩ .none .none
    (fun _ => ⟨⟨key_open (q4 ▸ k1) k2, q4, ⟨rn, er, by rw [k3, er]; rfl, k5 rn er⟩, by revert k6; cases ma.commitments <;> simp⟩, fun _ => rfl⟩) _ ?_
    (.cons sz (.cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) .nil)))
  · rw [listed_val]; simp only [owned, List.map_cons, List.map_nil, ey, e2, show bytes hb.val = _ from e5, pl]; rfl
  · simp [plain, Field.sent, Field.entryOf, h.seen]
  · simp [plain, Field.sent, Field.entryOf, h.seen, h.others, hashes_length h.place_lt, p2, len, Nat.mul_comm]
theorem tied_runs (hr : r.round = 22) : Runs (setup.Run.impl.tied I { c with channel := n } c.request.shape c.channel.digest M)
    ({ r with ch := r.ch.absorb calls l }.tied calls En r.ch.dg l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨-, -, p1, p2⟩ := h.provers (by omega)
  have fit := h.request.1.2.2.2
  have N := fit.2.2.2
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  rw [hr] at hl
  obtain ⟨l0, l2⟩ := h.heard hl
  have l0 := l0 1 380 rfl
  have l2 := l2 2 96 rfl
  have three : l.fields.length = 3 := by rw [hl.2.2]; rfl
  rw [e, ← h.channel.1.dg]
  unfold setup.Run.impl.tied Run'.tied
  dsimp only
  have ho := h.weights.2.1
  generalize c.second = o at ho ⊢
  generalize r.second = O at ho ⊢
  cases ho with
  | none => simp only [core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some f x hf =>
  simp only [core.option.Option.take, uncurry_apply_pair, due_some, bind_tc_ok, bok, owed_some, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine step' (room_spec _) fun s0 e0 => step' (common_spec w hl.1 (by simp [three])) fun y ey => step' opened_spec fun i ei =>
    step' (Tests.listed (G := G) (a := r.ask) y _ i h.request.1.2.2.1 N ei.le (by rw [Slice.length, ← bytes_length, ey, ei]; simpa using l0)) fun o ho => ?_
  rw [ey, ei] at ho
  change Alike _ o (Setup.listed _ (l.common.getD 1 []) 23) at ho
  cases e1 : Setup.listed r.ask (l.common.getD 1 []) 23 with
  | error z => rw [e1] at ho; rw [Late.alike_error ho, tested_error]; simp only [berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | ok R =>
  rw [e1] at ho
  obtain ⟨v, rfl, r1, r2, r3⟩ := Late.alike_ok ho
  simp only [bok, bind_tc_ok, tested_ok]
  refine step' (push_loop _ _ (r.verifiers.zipIdx.map fun (p, k) => x.sum (partner r.π.place k) p.keys) (by simp [p1, p2]) (c.pairs, ·) s0 e0 (fun i it it' s hi nx ls => ?_)
    fun it it' s nx => by simp only [setup.Run.impl.tied_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.verifiers.val.length := by simpa [p1, p2] using hi
    have q := forall_get h.columns.2.1 hi'
    simp only [setup.Run.impl.tied_loop.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    exact spec_bind (partner_spec _ i (by omega)) fun j ej => spec_bind (GlazeJoined.Sign.vec_at _ i hi') fun p ep =>
      spec_bind (Rows.secondSum (G := G) j hf (by rw [ej, partner]; split <;> omega) (ep ▸ q.1.keys) q.2.2) fun a ea =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, a, rfl, ev, by simpa [ej, pl] using ea⟩
  rintro _ ⟨s, rfl, hs⟩
  simp only [uncurry_apply_pair]
  refine step' (private_spec w hl.1 (by simp [three])) fun z ez => step' (Tests.test (G := G) _ _ z _ _ _ fit h.pairs.1 (by rw [Slice.length, ← bytes_length, ez]; exact l2)
    (by rw [deref_val]; exact h.columns.2.1.imp fun _ _ q => q.1) p2 (by rw [deref_val]; exact r1) r2 (fun y m => by rw [r3 y m]; omega) (by rw [deref_val]; exact hs)
    (by simp [p2])) fun o ho => ?_
  rw [ez] at ho
  rw [show test r.ask r.π _ 22 (l.own.getD 2 []) _ _ _ = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have ll : c.lanes.val.length = 12 := by rw [← h.weights.2.2.2 (by omega), ← h.weights.2.2.1]; simp [ints]
  refine step' (Tests.ties (G := G) _ _ hf (by rw [deref_val]; exact r1) (fun y m => (r3 y m).ge) (by simpa using ll)) fun o ho => ?_
  rw [deref_val, h.weights.2.2.1] at ho
  rw [← ho]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  obtain ⟨⟨m1, m2, ⟨rn, er, m3, m4⟩, -⟩, -⟩ := h.mac (by omega)
  refine step' (open_beside w m1 hn.fine) ?_
  rintro ⟨rd, _⟩ ⟨q1, rfl⟩
  rw [show 23 = setup.shape.LAST.val from last_val.symm]
  refine went w sg h (by omega) hn _ (by rw [hr, last_val]) (ma := { c.mac with commitments := some M })
    ⟨h.weights.1, .none, h.weights.2.2.1, fun _ => h.weights.2.2.2 (by omega)⟩ h.share.2.2.2 h.kept.2
    (fun _ => ⟨⟨m1, m2, ⟨rn, er, m3, m4⟩, .some hl⟩, fun t => by omega⟩) _ ?_ ?_
  · rw [q1, m3, show r.mac.rnd = _ from er]; rfl
  · rw [last_val, show r.mac.rnd = _ from er]; exact .cons (fun _ _ => by simp [echo, Field.entryOf, m4]) .nil
theorem store_runs (hr : r.round = 23) : Runs (setup.Run.store I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.store calls l).run fun x z => Alike (fun s σ => StepIs s (.done σ)) x.1 z := by
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨-, p1, -, p2⟩ := h.provers (by omega)
  obtain ⟨s1, s2, s3, fit⟩ := h.request.1
  obtain ⟨⟨m1, m2, ⟨rn, er, -⟩, m5⟩, -⟩ := h.mac (by omega)
  rw [hr] at hl
  rw [e]
  unfold setup.Run.store Run'.store
  dsimp only
  generalize eC : c.mac.commitments = o at m5
  generalize r.commits = O at m5 ⊢
  cases m5 with
  | none =>
    simp only [moulin_mpc.check.MacCheck.settle, eC, core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, owed_none, from_engine, uncurry_apply_pair, MoulinUnaided.Wire.residual_err]
    exact Glaze.Runs.ok rfl
  | @some M₀ l₀ m5 =>
  rw [owed_some]
  refine step' (settle_beside w (k := r.mac) hn (fun _ => h.channel.2.2.1.old.2.1) (by rw [m1, m2]; rfl) (by rw [m1]; nofun)
    (by rw [show r.mac.rnd = _ from er]; exact h.channel.2.1.symm) eC m5 (more := []) (by rw [m2]; exact hl)) ?_
  rintro ⟨o, mc⟩ ho
  dsimp only at ho
  generalize r.mac.settle calls r.ch.sid l₀ l = y at ho ⊢
  match o, y, ho with
  | .Err _, .error _, q => rw [q, engined_error]; simp only [uncurry_apply_pair, berr, bind_tc_ok, from_engine]; exact Glaze.Runs.ok rfl
  | .Ok _, .ok _, _ =>
  simp only [uncurry_apply_pair, bok, bind_tc_ok, engined_ok, Std.lift, alloc.vec.Vec.deref_mut]
  have a (x) (m : x ∈ r.provers) : x.depth = 11 ∧ x.tags.length = 686 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (forall_get h.columns.1 (h.columns.1.length_eq ▸ hi)).2
  have b (x) (m : x ∈ r.verifiers) : x.depth = 11 ∧ x.keys.length = 686 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (forall_get h.columns.2.1 (h.columns.2.1.length_eq ▸ hi)).2
  refine step' (Rows.lasting (G := G) _ _ h.request.1 (h.columns.1.imp fun _ _ q => q.1) (h.columns.2.1.imp fun _ _ q => q.1) (by omega) (fun x m => (a x m).2) fun x m => (b x m).2) ?_
  rintro ⟨pv, vf⟩ ⟨q1, q2⟩
  simp only [uncurry_apply_pair, moulin_core.secret.Secret.new, core.mem.replace, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
    zeroize.Zeroizing.Insts.CoreCloneClone.clone]
  rw [show core.array.CloneArray.clone core.clone.CloneU8 c.own_key.val = ok c.own_key.val by
    obtain ⟨a, e, q⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 c.own_key.val fun _ _ => rfl); rw [e, ← q]]
  simp only [bind_tc_ok]
  refine Glaze.Runs.ok ?_
  show IsStore _ _
  refine ⟨⟨⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2, h.place_lt⟩, h.share.2.1 (by omega), by simp [p1, p2], ?_, ?_⟩, s1, ⟨h.request.2, hn.dg, hn.sid, h.pairs.2.2⟩,
    ⟨by rw [h.pairs.1.1.1], s2⟩, h.share.1, q1, q2⟩
  · simp only [List.forall_mem_map]; exact fun x m => ⟨(a x m).1, by simp [(a x m).2]⟩
  · simp only [List.forall_mem_map]; exact fun x m => ⟨(b x m).1, by simp [(b x m).2]⟩
end Refine.GlazeLasting.Setup
