import Refine.PingoHelped.Proof.Dealt.Own.Calls
import Refine.PingoHelped.Proof.Dealt.Deals
import Refine.PingoHelped.Proof.Dealt.Steps.Pool
import Refine.PingoHelped.Statement.DealtDesk
import Refine.PingoHelped.Proof.Desk.Relay
import Refine.PingoHelped.Witness.World
import Refine.Pingo.Witness.Replies
import Refine.Pingo.Witness.Eats
/-! # The premises on dealt masks can be met -/
noncomputable section
namespace Refine.PingoHelped.Witness.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness glaze_helped
open Common (Bytes Dig Fq)
open _root_.Pingo Refine.PingoHelped.Dealt
open Glaze (Runs)
open List (replicate range)

/-- A list of n equal items, for n up to 2^31. -/
def many {T : Type} (n : ℕ) (x : T) : alloc.vec.Vec T := .from (replicate (min n (2 ^ 31)) x) (by have := usize_big; simp; omega)
theorem many_val {T : Type} {n : ℕ} (x : T) (h : n ≤ 2 ^ 31) : (many n x).val = replicate n x := by
  rw [many, alloc.vec.Vec.from_val, Nat.min_eq_left h]
def engine₀ (ℓ : pingo.engine.Layout) : dealt.engine.Engine :=
  ⟨ℓ, 0#usize, zeros _, ⟨.new _, .new _, .new _⟩, ⟨.new _⟩, .new _, .new _, ⟨.new _⟩, .new _, 0#usize, .new _, .Spent⟩
def owned (ℓ : ℕ × ℕ) : ℕ := 13 * (ℓ.1 * ℓ.2 + ℓ.1) + 160
def sizes (e : dealt.engine.Engine) : ℕ × ℕ := (e.layout.blocks.val, e.layout.attempts.val)
def zero : dealt.fp.Fp := 0#u128
/-- An engine that passes at once, and deals, drafts and a matrix of zeros. Each call returns. -/
@[reducible] def dealing : Dealing := { calls with
  start _ _ ℓ := ok (engine₀ ℓ, .new _)
  at_last _ := ok true
  step e _ _ _ := let ℓ := sizes e
    ok (.Ok (.Pass ⟨⟨many (ℓ.1 * ℓ.2) 0#u16, zeros _⟩, many (owned ℓ) 0#u8, many 25 (many (owned ℓ) 0#u8)⟩))
  relay d a pid ℓ := ok ⟨d.row, a, ℓ, 1#usize, pid, .new _⟩
  round r _ := ok (.Err .Refused, r)
  make d _ := ok ⟨.new _, zeros _, many d.residues.val zero, many d.residues.val zero, many d.small.val 0#u8⟩
  drafts d k := ok ⟨k.me, many d.residues.val zero, many d.small.val 0#u8⟩
  matrix _ := ok (many (257 * 257) 0#i32) }
def outside : Refine.PingoHelped.Dealt.Outside where
  start _ b k := some (engine₀ ⟨us b, us k⟩, [])
  step e _ _ := let ℓ := sizes e
    some (.ok (.inr ⟨replicate (ℓ.1 * ℓ.2) 0, replicate 64 0, replicate (owned ℓ) 0, replicate 25 (replicate (owned ℓ) 0)⟩))
  last _ := true
  make D := some ⟨[], replicate 64 0, replicate D.residues 0, replicate D.residues 0, replicate D.small 0⟩
  drafts D := some (replicate D.residues 0, replicate D.small 0)
  fix _ _ := none
  twist _ _ _ _ := none
  void _ := true
  matrix _ _ _ := 0
  latent _ _ _ _ := none
  nonce _ _ _ := none
  steer _ _ := none
  score _ _ _ _ := none
def live (e : dealt.engine.Engine) (ℓ : ℕ × ℕ) : Prop := sizes e = ℓ ∧ 0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16

theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} (h : x >>= f = ok y) : ∃ a, f a = ok y := by
  have : ∃ a, x = ok a ∧ f a = ok y := by cases x <;> simp_all [bind_tc_ok]
  exact this.imp fun _ h => h.2
theorem deal_sizes {d D} (h : IsDeal d D) : d.residues.val = D.residues ∧ d.small.val = D.small ∧ D.residues < 2 ^ 24 ∧ D.small ≤ 64 := by
  obtain ⟨-, -, -, -, h1, h2, a, pid, q, use, b, n, m, e, rfl⟩ := h
  unfold dealt.deal.Deal.new at e
  dsimp only at e
  repeat obtain ⟨_, e⟩ := bind_ok e
  rw [← Far.ok_one e]
  exact ⟨rfl, rfl, h1, h2⟩
theorem zeros_are {n : ℕ} (h : n < 2 ^ 24) : AreFp (many n zero).val (replicate n 0) := by
  rw [many_val _ (by omega)]
  refine List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_replicate]
  exact ⟨by decide, rfl⟩
theorem zeros_nats {ty} (z : UScalar ty) (hz : z.val = 0) {n : ℕ} (h : n ≤ 2 ^ 31) : nats (many n z).val = replicate n 0 := by
  rw [many_val _ h, nats, List.map_replicate, hz]

theorem meetsDeals (key) : @MeetsDeals dealing key outside live := by
  let _ := dealing
  refine ⟨fun pid ℓ h0 h1 => ?_, fun _ => rfl, fun e ℓ reply note ⟨h, h0, h1⟩ => ?_, fun d D h _ _ => ?_, fun d D h _ _ => ?_⟩
  · have b : ℓ.blocks.val ≤ 2 ^ 16 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h0)).trans h1
    have k : ℓ.attempts.val ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h0)).trans h1
    have e : (⟨us ℓ.blocks.val, us ℓ.attempts.val⟩ : pingo.engine.Layout) = ℓ := by
      rw [UScalar.eq_of_val_eq (us_val (n := ℓ.blocks.val) (by omega)), UScalar.eq_of_val_eq (us_val (n := ℓ.attempts.val) (by omega))]
    exact .ok ⟨congrArg engine₀ e.symm, rfl, rfl, h0, h1⟩
  · subst h
    have b : (sizes e).1 ≤ 2 ^ 16 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h0)).trans h1
    have n : owned (sizes e) ≤ 2 ^ 31 := by unfold owned; omega
    refine .ok ⟨zeros_nats _ rfl (by omega), zeros_bytes _, zeros_nats _ rfl n, ?_, by simp, by simp [owned], by simp, by simp, by simp [owned]⟩
    rw [many_val _ (by norm_num), List.map_replicate, zeros_nats _ rfl n]
  · obtain ⟨e1, e2, b1, b2⟩ := deal_sizes h
    refine .ok ⟨rfl, zeros_bytes _, ?_, ?_, ?_, by simp, by simp, by simp, by simp⟩ <;> dsimp only
    exacts [e1 ▸ zeros_are (e1 ▸ b1), e1 ▸ zeros_are (e1 ▸ b1), e2 ▸ zeros_nats _ rfl (by omega)]
  · obtain ⟨e1, e2, b1, b2⟩ := deal_sizes h
    refine .ok ⟨rfl, ?_, ?_⟩ <;> dsimp only
    exacts [e1 ▸ zeros_are (e1 ▸ b1), e2 ▸ zeros_nats _ rfl (by omega)]
theorem matrices' : @Refine.PingoHelped.Dealt.Matrices dealing outside := fun _ _ _ _ _ _ _ => (spec_ok _).2 ⟨by
  rw [many_val _ (by norm_num), ints, List.map_replicate]
  simp only [outside, List.ofFn_const, List.flatten_replicate_replicate]; rfl, fun _ _ => by simp [outside]⟩

theorem matrix_zero (O : Refine.PingoHelped.Dealt.Outside) (h : O.matrix = outside.matrix) (w : dealt.attempt.Twist) (hw : ∀ s ∈ w.shifts.val, s.val < 2 ^ 17) :
    Refine.PingoHelped.Dealt.IsMatrix O (many (257 * 257) 0#i32).val w := by
  refine ⟨?_, fun _ _ => by simp [h, outside], hw⟩
  rw [h, many_val _ (by norm_num), ints, List.map_replicate]
  simp only [outside, List.ofFn_const, List.flatten_replicate_replicate]; rfl

/-- The row with cells of 10 bits. -/
def line₀ : Line := dealtLines[0]
def derived₀ : pingo.params.Derived := ⟨⟨25#usize, 25#usize, 12#usize, 25#usize, 115000#i64, 22250#i64, 463#i64, 222#i64, 15#usize⟩,
  280166#i64, 820#u16, 3036#u16, 5888#u16, 3651204916878004114#i128, 12821895978680575003#i128, 60#u32⟩
theorem row_is : IsRow derived₀ line₀.base := by constructor <;> rfl
def group₁ (x : nonce.Samplers) (T : pingo.steer.Table) : key.Group :=
  ⟨⟨⟨derived₀.row, .Ramp, false, .repeat _ 0#u64, .repeat _ ⟨0#usize, .repeat _ 0#u64, .repeat _ 0#i64⟩, 10#u32, true⟩,
    13#usize, false, .new _, 1#usize, 0#u8⟩, derived₀, zeros _, public₀ public₁ (zeros _), .new _, T, zeros _, zeros _, zeros _, derived₀, x, ⟨none, .new _⟩⟩
/-- The holder 0, with thirteen approvers and one receiver on a key. Names, seeds, share and kappa are zero. -/
def signer₀ : Refine.PingoHelped.Dealt.Signer :=
  { row := line₀.base, cell := 10, approvers := 13, a := 1, kid := replicate 64 0, tr := replicate 64 0, blocks := 1, size := 1, j := 0,
    pair _ := replicate 32 0, share := 0, κ := 0 }
theorem group_is (x T) : Refine.PingoHelped.Dealt.IsGroup (group₁ x T) signer₀.toGroup :=
  ⟨⟨row_is, rfl, rfl, rfl, line₀, List.getElem_mem _, rfl, rfl⟩, ⟨rfl, rfl, le_rfl, by decide⟩, ⟨zeros_bytes _, zeros_bytes _⟩, by decide, by decide⟩
def pairs₀ : alloc.vec.Vec U32 := .from ((range 25).map fun q => ⟨BitVec.ofNat 32 (1 ||| 2 ^ q)⟩) (fits _ (by simp))

theorem five₀ : Refine.PingoHelped.Dealt.Five turn₁.share.val 0 := by
  have e : turn₁.share.val = replicate 5 (.repeat _ 0#u32) := same_val _ (by norm_num)
  refine ⟨by rw [e]; rfl, ⟨by rw [e, List.length_replicate], fun i hi k hk => ?_⟩, funext fun x => ?_⟩
  · rw [e, rep_get _ hi, Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; decide
  · have := x.2
    rw [flat, e, rep_get _ (by omega), Array.repeat_val, rep_get (n := (256#usize).val) (i := x.val % 256) _ (Nat.mod_lt x.val (by decide : 0 < 256))]; rfl

theorem exists_key (hw : Words64) : ∃ key, Refine.PingoHelped.Dealt.IsKey key signer₀ ∧ Equipped key signer₀.toGroup := by
  have hl : line₀ ∈ dealtLines := List.getElem_mem _
  obtain ⟨x, hx⟩ := (Far.nonces hw line₀ hl).1 derived₀ 10#u32 row_is rfl
  have e0 : (public₀ public₁ (zeros _)).t0.val = replicate 6 (.repeat _ 0#i64) := same_val _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, Glaze.TableIn (public₀ public₁ (zeros _)) A 22250#i64 8184#i64 := by
    have fm : (public₀ public₁ (zeros 64#usize)).format = .MlDsa65 := by simp [public₀, pingo.params.FORMAT]
    generalize hp : public₀ public₁ (zeros 64#usize) = p at fm e0
    have ha : p.a = matrix₀ := hp ▸ rfl
    obtain ⟨f, rho, a, t1, t0, pk, tr⟩ := p
    dsimp only at fm e0 ha
    subst fm ha
    refine ⟨rows₀, matrix_is, ⟨by show 6 ≤ t0.val.length; rw [e0]; rfl, fun y hy v hv => ?_⟩, by decide, by decide⟩
    rw [e0] at hy
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    rw [List.eq_of_mem_replicate hy, Glaze.ip_get, Array.repeat_val, rep_get (n := (256#usize).val) _ hj]; decide
  obtain ⟨T, hT, -⟩ := spec_imp_exists (Glaze.steering.1 _ A _ _ hA).1
  have np : nats pairs₀.val = (range 25).map fun q => 1 ||| 2 ^ q := by rw [pairs₀, alloc.vec.Vec.from_val]; decide
  refine ⟨⟨⟨group₁ x (group₀ derived₀).steering⟩, T, ⟨listed (range 25), 0#usize, 1#usize, pairs₀, same 25 (zeros _)⟩, turn₁⟩,
    ⟨group_is _ _, ⟨rfl, by decide, listed_nats (by simp) fun y hy => by have := List.mem_range.1 hy; omega⟩, ⟨by rw [np]; decide, fun q hq => ⟨q, ?_, ?_⟩⟩,
      five₀, ?_, by simp [signer₀]⟩,
    ⟨line₀, hl, rfl, rfl, rows₀, _, ⟨⟨derived₀, 10#u32, row_is, rfl, hx⟩, rfl, matrix_is⟩, shape_on _⟩, A, 8184#i64, ?_, hA, hT⟩
  · rw [np]; simp [hq, signer₀]
  · rw [same_val _ (by norm_num), List.map_replicate, zeros_bytes, List.getElem?_replicate, if_pos hq]; rfl
  · have : Relation.whole (0 : Fin 128 → ℤ) = fun _ => 0 := funext fun m => by simp [Relation.whole]
    show IntsAre _ (Relation.whole 0)
    rw [this, IntsAre, turn₁, turn₀, Array.repeat_val, ints, List.map_replicate, List.ofFn_const]; rfl
  · rw [Mldsa.q_val]; rfl

/-- The premises on a key and on the calls that are not translated hold together, with calls that all return, and with them those on all
calls outside if each queue of the rounding ends within 2^56 turns on all seeds. In the proof the engine passes at once, and key, deals, drafts and matrix are zero. -/
theorem met (hw : Words64) : ∃ (_ : Dealing) (key : key.dealt.Key) (S : Refine.PingoHelped.Dealt.Signer) (O live : _), Proposes ∧
    Refine.PingoHelped.Dealt.IsKey key S ∧ Equipped key S.toGroup ∧ MeetsDeals key O live ∧ Refine.PingoHelped.Dealt.Matrices O ∧
    (∀ D, (O.make D).isSome ∧ (O.drafts D).isSome) ∧ (∀ pid b k, (O.start pid b k).isSome) ∧ (∀ e r n, (O.step e r n).isSome) ∧ (Prompt → ∃ O', Refine.PingoHelped.Dealt.Meets key O' live) := by
  obtain ⟨key, h, g⟩ := exists_key hw
  refine ⟨dealing, key, _, outside, live, proposes, h, g, meetsDeals key, matrices', fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun hq => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, m⟩ := @Far.ownCalls dealing proposes hq hw key _ _ _ h g (meetsDeals key) matrices'
  exact ⟨_, m⟩

/-- For some well-formed key and calls outside, Name of the code replies on some request, and Start then replies if each queue of the rounding ends within 2^56 turns on all seeds. -/
theorem replies (hw : Words64) : ∃ (_ : Dealing) (key : alloc.sync.Arc key.dealt.Key) (S : Refine.PingoHelped.Dealt.Signer) (x fresh p y : _),
    Refine.PingoHelped.Dealt.IsKey key.val S ∧ dealt.session.Pool.name key x ⟨1#usize, 1#usize⟩ fresh = ok (.Ok (p, y)) ∧
    (Prompt → ∃ x' y' p', dealt.session.Pool.start p x' = ok (.Ok y', p')) := by
  let _ := dealing
  obtain ⟨key, h, g⟩ := exists_key hw
  have len : (Refine.Pingo.request (range 25) 1 1).length = 54 := by decide
  obtain ⟨x, hx⟩ := slice_of (Refine.Pingo.request (range 25) 1 1) (by omega)
  let z := Mldsa.read (Glaze.stream Glaze.cshake "pingo/fresh" [bytes (zeros 64#usize).val]) 0 32
  obtain ⟨rest, e⟩ : Ends (Refine.PingoHelped.Dealt.Signer.opens (1, 1) (bytes (zeros 64#usize).val)) (bytes x.val) (z, (1, 1), .named (bytes x.val) z) := by
    refine .get ?_
    have er : bytes x.val = (range 25).flatMap Glaze.two ++ (Glaze.two 1 ++ Glaze.two 1) := by rw [hx, Refine.Pingo.request, List.append_assoc]
    rw [er]
    exact (Eats.take (by decide)).then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).done ((Eats.need
      ⟨er.symm.trans hx, by norm_num⟩).then0 (.pure ..))))
  have nm (O) : dealt.session.Pool.name ⟨key⟩ x ⟨1#usize, 1#usize⟩ (zeros _) ⦃ r => Res (fun r (_ : Unit) =>
      Refine.PingoHelped.Dealt.Stands signer₀ O live key r.1 (.named (bytes x.val) z)) r (.ok ()) ⦄ := by
    have := opens' hw ⟨key⟩ signer₀ O live x ⟨1#usize, 1#usize⟩ (zeros _) h
    rw [show (Refine.PingoHelped.Dealt.Signer.opens ((1#usize).val, (1#usize).val) _ _).run = _ from e] at this
    refine spec_mono this fun r q => ?_
    cases r
    exacts [q.2, q.elim]
  obtain ⟨r, c, q⟩ := spec_imp_exists (nm outside)
  rcases r with ⟨p, y⟩ | _
  swap
  · exact q.elim
  refine ⟨dealing, ⟨key⟩, _, x, zeros _, p, y, h, c, fun hq => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, m⟩ := Far.ownCalls proposes hq hw key _ _ _ h g (meetsDeals key) matrices'
  have q' := fun O => (spec_ok _).1 (c ▸ nm O)
  have lz : z.length = 32 := by simp [z, Mldsa.read]
  have ll : (z ++ replicate 768 0).length = 32 * 25 := by rw [List.length_append, lz, List.length_replicate]
  obtain ⟨x', hx'⟩ := slice_of (z ++ replicate 768 0) (by rw [ll]; norm_num)
  have s := (coins hw key signer₀ _ live p _ x' h m (q' _)).1
  have st (O : Refine.PingoHelped.Dealt.Outside) (hO : O.start = outside.start) : Refine.PingoHelped.Dealt.Signer.pooling (signer₀.start O) (z ++ replicate 768 0)
      (.named (bytes x.val) z) = some (.ok [], .coins (poolName signer₀.kid (bytes x.val) (z ++ replicate 768 0)) (engine₀ ⟨us 1, us 1⟩)) := by
    obtain ⟨_, e⟩ : Ends (signer₀.start O (.named (bytes x.val) z)) (z ++ replicate 768 0)
        ([], .coins (poolName signer₀.kid (bytes x.val) (z ++ replicate 768 0)) (engine₀ ⟨us 1, us 1⟩)) :=
      .get ((Eats.need ll).then0 ((Eats.need (List.take_left' lz)).then0
        ((Eats.ends (v := (engine₀ ⟨us 1, us 1⟩, [])) (by rw [hO]; rfl)).then0 (.pure ..))))
    rw [Refine.PingoHelped.Dealt.Signer.pooling, e]; rfl
  rw [hx', st _ (by rfl)] at s
  obtain ⟨⟨r, p'⟩, c', q1, -⟩ := spec_imp_exists s
  rcases r with y' | _
  exacts [⟨x', y', p', c'⟩, q1.elim]

def made₀ : dealt.deal.Made := ⟨.new _, zeros _, many 465 zero, many 465 zero, many 51 0#u8⟩
theorem made_is (pid) : IsMade (signer₀.blockDeal pid 0 0) made₀ ⟨[], replicate 64 0, replicate 465 0, replicate 465 0, replicate 51 0⟩ :=
  ⟨rfl, zeros_bytes _, zeros_are (by norm_num), zeros_are (by norm_num), zeros_nats _ rfl (by norm_num), by simp, List.length_replicate,
    List.length_replicate, List.length_replicate⟩
/-- A ready pool of zeros with one block of one attempt. -/
theorem ready_with (O key) {u y} (h : Refine.PingoHelped.Dealt.BlockIs signer₀ O (replicate 64 0) (replicate 64 0) 0 u y) :
    ∃ p x tr l v, Refine.PingoHelped.Dealt.Stands signer₀ O live key p (.ready x tr l v) ∧ x.blocks = [y] := by
  have z := zeros_bytes 64#usize
  have one {T : Type} (v : T) : (many 1 v).length = 1 := by rw [alloc.vec.Vec.length, many_val _ (by norm_num)]; rfl
  refine ⟨⟨⟨key⟩, ⟨1#usize, 1#usize⟩, .Ready ⟨zeros _, ⟨⟨many 1 0#u16, zeros _⟩, many 186 0#u8, many 25 (many 186 0#u8)⟩, many 1 u, many 25 (many 64 0#u8),
    many 25 (many 301 zero), many 1 (.new _)⟩ ⟨zeros _, zeros _, ⟨(.repeat _ zero, .repeat _ 0#u64)⟩⟩⟩,
    ⟨replicate 64 0, ⟨[0], replicate 64 0, replicate 186 0, replicate 25 (replicate 186 0)⟩, [y], replicate 25 (replicate 64 0),
      replicate 25 (replicate 301 0), [false]⟩, replicate 64 0, replicate 64 0, (kAt (replicate 3 0) 0, ofL 0),
    ⟨rfl, ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩, ⟨z, ⟨zeros_nats _ rfl (by norm_num), z, zeros_nats _ rfl (by norm_num), ?_, rfl, rfl,
      fun b hb => by rw [List.eq_of_mem_replicate hb]; omega, rfl, fun v hv => by rw [List.eq_of_mem_replicate hv]; rfl⟩, ?_, rfl,
      fun c hc => by rw [List.eq_of_mem_replicate hc]; rfl, ?_, rfl, fun v hv => by rw [List.eq_of_mem_replicate hv, List.length_replicate]; rfl,
      one _, rfl, one _, rfl, fun b hb => ?_⟩, z, z, ⟨replicate 3 0, ?_, rfl⟩, by decide, congrArg ofL (by simp [nats, Nat.ofDigits])⟩, rfl⟩
  · rw [many_val _ (by norm_num), List.map_replicate, zeros_nats _ rfl (by norm_num)]
  · show List.map _ (many 25 _).val = _
    rw [many_val _ (by norm_num), List.map_replicate, many_val _ (by norm_num)]; rfl
  · rw [many_val _ (by norm_num)]
    refine List.forall₂_iff_get.2 ⟨by simp only [List.length_replicate], fun i _ _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_replicate]
    exact zeros_are (by norm_num)
  · obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
    refine ⟨fun u' hu => ?_, .inr fun v hv => ?_⟩
    · rw [many_val _ (by norm_num)] at hu; cases hu; exact h
    · rw [many_val _ (by norm_num)] at hv; cases hv; rfl
  · have : IsFp zero 0 := ⟨by decide, rfl⟩
    exact .cons this (.cons this (.cons this .nil))
/-- Under these premises a pool of the code stands for a ready state, with a block at Roots and with a proved block. In the proof all
values are zero, and no run led to these states. -/
theorem ready (hw : Words64) : ∃ (_ : Dealing) (key : key.dealt.Key) (S : Refine.PingoHelped.Dealt.Signer) (live : _),
    Refine.PingoHelped.Dealt.IsKey key S ∧ (Prompt → ∃ O, Refine.PingoHelped.Dealt.Meets key O live ∧
      (∃ p x tr l v e, Refine.PingoHelped.Dealt.Stands S O live key p (.ready x tr l v) ∧ x.blocks = [.rooted e]) ∧
      ∃ p x tr l v y, Refine.PingoHelped.Dealt.Stands S O live key p (.ready x tr l v) ∧ x.blocks = [.proved y]) := by
  let _ := dealing
  obtain ⟨key, h, g⟩ := exists_key hw
  refine ⟨dealing, key, _, live, h, fun hq => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, m⟩ := Far.ownCalls proposes hq hw key _ _ _ h g (meetsDeals key) matrices'
  generalize hO : ({ outside with fix := _, twist := _, void := _, latent := _, nonce := _, steer := _, score := _ } : Refine.PingoHelped.Dealt.Outside) = O at m
  have mo : O.matrix = outside.matrix := hO ▸ rfl
  refine ⟨O, m, ?_, ?_⟩
  · obtain ⟨p, x, tr, l, v, a⟩ := ready_with O key (u := .Rooted ⟨⟨zeros _⟩, made₀, many 2 (zeros _)⟩)
      (y := .rooted ⟨replicate 32 0, _, [dig (zeros _)]⟩) ⟨zeros_bytes _, made_is _, rfl, rfl, fun k hk q h1 h2 => by
        obtain rfl : k = 0 := Nat.le_zero.1 hk
        obtain rfl : q = 1 := by simp at h1 h2; omega
        rfl⟩
    exact ⟨p, x, tr, l, v, _, a⟩
  · let c : glaze.steer.Pick := ⟨(0#usize, 0#usize), none, .new _, zeros _, .repeat _ 0#i64⟩
    let w : dealt.attempt.Twist := ⟨.repeat _ 0#u32, ⟨0#u64, rotation₀⟩⟩
    obtain ⟨p, x, tr, l, v, a⟩ := ready_with O key (u := .Proved ⟨zeros _, 0#usize, c, 0#u16, .new _, w.shifts, many (257 * 257) 0#i32, made₀, ⟨turn₁.share⟩⟩)
      (y := .proved ⟨replicate 64 0, 0, c, 0, [], w, _, 0⟩) ⟨zeros_bytes _, rfl, rfl, fun v hv => by
        rw [Array.repeat_val] at hv; rw [List.eq_of_mem_replicate hv]; decide, rfl, rfl, by simp, rfl, matrix_zero O mo w (by decide), made_is _, five₀⟩
    exact ⟨p, x, tr, l, v, _, a⟩

/-- Some coordinator meets IsDesk with its coins, and named and committed reply on some lists. In the proof all names are zero. -/
theorem desk (hw : Words64) : ∃ co G D, Refine.PingoHelped.Dealt.IsDesk co G D ∧ D.coins.length = G.blocks * G.size ∧
    (∃ m, ((G.listed m).run.run D).1.isOk) ∧ ∃ m, (G.committed m D 0).isOk := by
  obtain ⟨key, h, -⟩ := exists_key hw
  have z := zeros_bytes 64#usize
  refine ⟨⟨key.group, key.steering, ⟨1#usize, 1#usize⟩, zeros _, none, ⟨same 1 0#u16, zeros _⟩, zeros _, zeros _, zeros _⟩, signer₀.toGroup,
    ⟨replicate 64 0, replicate 64 0, replicate 64 0, replicate 64 0, replicate 64 0, [0]⟩,
    ⟨⟨h.group, rfl, rfl, by decide, by decide, by decide, by decide⟩, ⟨z, z, z, z⟩, z, by rw [same_val _ (by norm_num)]; rfl, by simp⟩, rfl,
    ⟨replicate 25 (replicate 32 0), ?_⟩, replicate 25 (replicate 1984 0), ?_⟩
  · unfold Group.listed
    rw [Q.must_bind, if_pos ⟨rfl, fun x m => by rw [List.eq_of_mem_replicate m]; rfl⟩]; rfl
  · unfold Group.committed
    rw [if_neg (not_not.2 ⟨Nat.one_pos, rfl⟩), if_neg (not_not.2 ⟨rfl, fun x m => by rw [List.eq_of_mem_replicate m, List.length_replicate]; rfl⟩)]; rfl

/-- Some deal of the code meets IsDeal, with values in both fields. -/
theorem deal (hw : Words64) : ∃ d D, IsDeal d D ∧ D.residues = 465 ∧ D.small = 51 ∧ D.a = 4 := by
  obtain ⟨d, e, -⟩ := spec_imp_exists ((deals hw).1 4#usize 0#usize 465#usize 51#usize (zeros _) 2#u8 0#usize (by decide) (by decide) (by decide)
    (by decide) (by decide))
  exact ⟨d, _, ⟨by decide, by decide, by decide, by decide, by decide, by decide, _, _, _, _, _, _, _, e, rfl⟩, rfl, rfl, rfl⟩

end Refine.PingoHelped.Witness.Dealt
