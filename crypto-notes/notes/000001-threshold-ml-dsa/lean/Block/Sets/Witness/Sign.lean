import Block.Sets.Witness.Keygen
import Block.Signer.Proof.Numbers.Points
/-! # A coin, a block, an attempt and the coordinator's last step through the relay -/
noncomputable section
namespace Block.Sets.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open BlockSigner (KeySet Rule Params)
open Block.Witness hiding caps table
open Block.Witness.Stops (Keeps shows)
open Block.Middle (Table fixed_bind' law_then law_ora law_digest law_plain blank fetched fetched_got)
open Middle (real law_pick noDraw_pickOf noDraw_assemble plain_assemble)
open Moulin.IdealSigner.Strong.Witness (spot spot_at mono_inj)
set_option linter.unusedSectionVars false
open BlockSigner (Repeats)
attribute [local instance] lines18

/-! ## The pick and the signature on the matrix of the path -/
def pick0 : Pick := ⟨BlockSigner.ranked (offsetBy spot 0) 0, take 48 ans, sampleInBall ans⟩
theorem offset_eq (k) : offsetVec k = Moulin.IdealSigner.Strong.Witness.offset k := by
  have e (j : Fin 5) (n : ℕ) (h : n = 256 * j.val) : unitAt j = fun i : Fin (5 * 256) => if i.val = n then 1 else 0 :=
    funext fun i => if_congr (by rw [Fin.ext_iff, finProdFinEquiv_apply_val, h]; simp) rfl rfl
  rw [offsetVec, e 0 0 rfl, e 1 256 rfl, Moulin.IdealSigner.Strong.Witness.offset]
theorem hints_spot (k c) : hintsFor ⟨key0.1, spot, key0.2⟩ c (offsetVec k) (bucket (offsetBy spot 0 k)) = fun _ => false := by
  have : scaleUp key0.2 = 0 := funext fun _ => by simp [scaleUp, key0, keyOf, high_form, reduceQ, modpm]
  funext i
  rw [hintsFor, recomputed, this, scale_zero, sub_zero, offset_eq, (spot_at k i).1, (spot_at k i).2.2]; simp
variable [U : Rules] (sp : Spread U.D U.R)
section
include sp
theorem moved_spot (f) : BlockSigner.moved U.D U.R f spot 0 = offsetBy spot 0 := by
  unfold BlockSigner.moved; split_ifs with h
  · obtain ⟨a, b, c⟩ := sp h
    funext k
    simp only [Rule.moved, offsetBy, a, b, show BlockSigner.rowZero 0 = 0 from rfl, c, one_scale, zero_scale, zero_add, phase_zero]
  · rfl
theorem parts_spot (f k) : (if U.D = .four then ∑ j, U.R.parts f spot 0 k j else offsetVec k) = offsetVec k := by
  split_ifs with h
  · obtain ⟨a, b, c⟩ := sp h
    have e (j : Fin 5) : (Pi.single (finProdFinEquiv (j, 0)) 1 : Vec 5 Fq) = unitAt j := funext fun i => by rw [Pi.single_apply]; rfl
    simp only [Rule.parts, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, a, b, show BlockSigner.rowZero 0 = 0 from rfl, c, one_scale, zero_scale, zero_add, e, offsetVec]
  · rfl
attribute [local irreducible] BlockSigner.ranked BlockSigner.point sampleInBall take Moulin.Witness.answer in
theorem pick_table (sid mu) : Hop.eval table (pick sid (call <| Oracle.hash ·) spot mu 0) = some pick0 := by
  have f : firstPassing (fun _ => sampleInBall ans) = some 0 := by
    rw [firstPassing, List.finRange_succ, List.find?_cons_of_pos (p := fun _ => decide (Moulin.Filter (sampleInBall ans)))
      (decide_eq_true Moulin.Witness.challenge.2.2)]
  have n : ¬ Repeats U.D (offsetBy spot 0) := fun r => r.2 fun j j' e => Moulin.IdealSigner.Strong.Witness.points_differ [] (by
    rw [← BlockSigner.point_plain]; unfold BlockSigner.point; exact congrArg (fun x => [] ++ w1Encode x) e)
  rw [pick, moved_spot sp, BlockSigner.pick, if_neg n, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each]
  exact congrArg (Option.map _) f
end
theorem lift_zero' (sid) : lift sid 0 0 = 0 := Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
theorem pub_zero' (sid A) : pubDigits sid A 0 = 0 := by simp only [pubDigits, lift_zero', Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, phase_zero]
include sp in
theorem g₁ (z B msg n) (m : Machine) : Run0 table (gather n m key0 msg 0 0 0) z B =
    .pure (((none, [.signature (sig0 pick0.offset)]), m.set n none), z, B) := by
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ((law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_))
  rw [show table (.expandA key0.1) = spot from rfl, pub_zero', unpack_zero, add_zero, pick_table sp]
  refine (law_then (law_plain (g := table) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  have r : reduce 0 = 0 := funext fun _ => by simp [reduce]
  simp only [assemble, lift_zero', Prod.fst_zero, add_zero, r, zero_add, parts_spot sp, moved_spot sp, hints_spot, Hop.eval_bind, Hop.eval_pure]
  exact congrArg (fun o : Option Sig => PMF.pure (((none, o.toList.map (Note.signature (τ := τ))), m.set n none), z, B))
    (if_pos (accepts_table msg (blank table) (ora <| .hash ·) (fun _ => rfl) _ _))

/-! ## A session on the path -/
abbrev blk : Task := .batch 0 hold0 {0, 1} level
variable (sid : ℕ) (a : Slot) (msg : Bytes) (m : Machine) (b : Prep)
abbrev req : Request τ := request key0 sid a msg
def gotAt : Fetched := ⟨0, batch0.total (row sid), 0, 0, 0, 0, 0⟩
abbrev given : ℕ → Fetched := deliver bad blk named0 ⟨0, batch0.total (row sid), 0, fun a => (batch0.tries a).e⟩ 0
theorem given_0 : given sid 0 = gotAt sid := by
  simp only [given, deliver, lead_eq (t := blk) rfl, if_true, named0, gotAt, Pi.zero_apply, sum_const_zero, sub_zero, Prod.snd_zero,
    Prod.fst_zero, ite_self]
  rfl
theorem lifted_at (first a) : lifted sid (gotAt sid) first a = 0 := by
  have : (gotAt sid).nonce first a = 0 := by
    simp only [Fetched.nonce, gotAt, Pi.zero_apply, ite_self, sub_zero, Prod.fst_zero, add_zero]
    exact Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero)
  rw [lifted, this]; exact lift_zero' sid
theorem zero_block : batch0 ∈ (batchLaw sid level).support := by
  obtain ⟨β, h⟩ := vanishes18
  refine mem_bind (β, fun _ => (default, 0)) (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _ _) (mem_bind 0 (mem_unif _) ?_))
  simp only [h]; exact mem_pure _
/-- Party 0 holds the key, and has not met the session or a later one. -/
structure Holds : Prop where
  (pos : 0 < sid) (stored : m.stored 0 = some ⟨hold0, false, 0, 0⟩) (got : m.got 0 false = got0) (spent : ∀ x ∈ m.spent, x.1 < sid)
/-- The resource has not met the session or a later one, and it has room for a block. -/
structure Opens : Prop where
  (new : ∀ s ≥ sid, b.named s = none ∧ b.drawn s = none) (fetched : ∀ x ∈ b.fetched, x.2.1 < sid) (coin : b.coins.lookup sid = none)
  (allowed : Allowed b.coins sid) (room : b.count + (0, 0, 1) ≤ (1, 0, caps.blocks))
def named1 : Prep := { (b.join sid).toss sid level with named := update b.named sid (blk, named0), count := b.count + (0, 0, 1) }
def prep1 : Prep := (named1 sid b).give 0 sid false (given sid)
def m1 : Machine := fetched m sid false (gotAt sid)
def bm (L : List In) : Machine := (m1 sid m).set (sid + 2) (Run.batch sid blk 0 hold0 L)
def lm : Machine := { (m1 sid m).set (sid + 2) none with
  loaded := update m.loaded sid (some ⟨blk, sid + 2, 0, hold0, 0, 0⟩), spent := insert (sid, a) m.spent }
def om (c : Option Pick) (L : List In) : Machine := (lm sid a m).set (sid + 3) (Run.online sid a msg c L)
def fm : Machine := (((lm sid a m).set (sid + 3) none).set sid (Run.gathering key0 msg)).set sid none
variable {sid a msg m b}
theorem name1 (o : Opens sid b) : ((b.join sid).toss sid level).name caps bad sid blk named0 = named1 sid b :=
  if_pos ⟨(o.new _ le_rfl).1, ⟨fit, Subset.rfl, fit.2.1⟩, o.room, by
    show (b.coins ++ [(sid, level)]).lookup sid = _
    rw [List.lookup_append, o.coin]; simp⟩
theorem got_1 : (m1 sid m).got sid false = gotAt sid := by simp [m1, fetched_got]
theorem got_0' (h : Holds sid m) : (m1 sid m).got 0 false = got0 := by simp [m1, fetched_got, h.pos.ne, h.got]
theorem bm_step (L x) : step 0 (sid + 2) (bm sid m L) (.inr x) = batch 0 (sid + 2) (bm sid m L) sid blk 0 hold0 (x :: L) := by
  simp only [step, bm, set_runs]
theorem om_step (c L x) : step 0 (sid + 3) (om sid a msg m c L) (.inr x) = online 0 (sid + 3) (om sid a msg m c L) sid a msg c (x :: L) := by
  simp only [step, om, set_runs]
theorem loaded_1 : (lm sid a m).loaded sid = some ⟨blk, sid + 2, 0, hold0, 0, 0⟩ := by simp [lm]
section
variable (z : Prep × Pair) (B : Board rounds)
theorem b₀ (h : Holds sid m) : Run0 table (batch 0 (sid + 2) (m1 sid m) sid blk 0 hold0 []) z B =
    Run0 table (bm sid m []).quiet z (B.act bad 0 (.send (Place.at ⟨sid, blk, none, []⟩) 0)).2 := by
  refine (run_ora ..).trans (run_send 0 ?_ _)
  have : (m1 sid m).sh 0 = 0 := by simp [Machine.sh, show (m1 sid m).stored 0 = _ from h.stored, got_0' h, got0]
  simp only [got_1, this, smul_zero, lifted_at, packed_zero]
  rw [show (gotAt sid).batch = batch0.total (row sid) from rfl, Batch.first_total]
  exact (congrArg₂ (· + ·) ((congrArg _ (sub_zero _)).trans (Field.of_zero _))
    ((congrArg _ (funext fun _ => sub_zero _)).trans (Field.of_zero _))).trans (add_zero _)
theorem b₁ : Run0 table (step 0 (sid + 2) (bm sid m []) (.inr load0)) z B =
    Run0 table (bm sid m [load0]).quiet z (B.act bad 0 (.commit (Place.at ⟨sid, blk, none, [load0]⟩) 0)).2 := by
  rw [bm_step, bm, bm, ← set_set (m1 sid m) (sid + 2) (Run.batch sid blk 0 hold0 []) (Run.batch sid blk 0 hold0 [load0])]
  refine run_commit ?_ _
  rw [show ((m1 sid m).set _ _).got = (m1 sid m).got from rfl, got_1]; simp [gotAt, Batch.check_total, batch0]
theorem b₂ : step 0 (sid + 2) (bm sid m [load0]) (.inr .committed) =
    (bm sid m [load0]).given (act (.release (Place.at ⟨sid, blk, none, [load0]⟩))) (bm sid m [.committed, load0]).quiet := by
  rw [bm_step, bm, bm, ← set_set (m1 sid m) (sid + 2) (Run.batch sid blk 0 hold0 [load0]) (Run.batch sid blk 0 hold0 [.committed, load0])]; rfl
theorem b₃ (p : (B.act bad 0 (.passes (Place.at ⟨sid, blk, none, [load0]⟩))).1) :
    Run0 table (step 0 (sid + 2) (bm sid m [.committed, load0]) (.inr .go)) z B =
    .pure (((none, []), { lm sid a m with spent := m.spent }), z, (B.act bad 0 (.passes (Place.at ⟨sid, blk, none, [load0]⟩))).2) := by
  rw [bm_step]; refine (run_passes p).trans ?_
  rw [bm, set_set]; rfl
theorem o₀ (h : Holds sid m) : Run0 table (step 0 (sid + 3) { lm sid a m with spent := m.spent } (.inl (.sign (req sid a msg)))) z B =
    .pure (((none, [.release []]), om sid a msg m none []), z,
      ((B.act bad 0 (.follow (sid + 2))).2.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [load0]⟩) 0)).2) := by
  have : step 0 (sid + 3) { lm sid a m with spent := m.spent } (.inl (.sign (req sid a msg))) = online 0 (sid + 3) (lm sid a m) sid a msg none [] :=
    if_pos ⟨⟨_, loaded_1 (a := a), rfl, rfl⟩, fun e => lt_irrefl _ (h.spent _ e)⟩
  rw [this, online, loaded_1]
  refine (run_ora ..).trans ((run_act ..).trans (run_send 0 ?_ _))
  rw [show (lm sid a m).got = (m1 sid m).got from rfl, got_1]
  exact (congrArg _ ((congrArg _ (ite_self _)).trans (add_zero _))).trans (Field.of_zero _)
include sp in
theorem o₁ : ∃ v, Run0 table (step 0 (sid + 3) (om sid a msg m none []) (.inr (.W 0))) z B = .pure (((none, []), om sid a msg m pick0 [.W 0]), z,
      (B.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [.W 0, load0]⟩) (Field.v.of v))).2) := by
  rw [om_step, online, show (om sid a msg m none []).loaded sid = _ from loaded_1 (a := a)]
  apply Exists.intro
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
  simp only [openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [show ∀ (f : Fetched) a c d, (attempt sid f a c d).pub = pubDigits sid c (f.pub d) from fun _ _ _ _ => rfl,
    show (om sid a msg m none []).got = (m1 sid m).got from rfl, got_1, show (gotAt sid).pub a = 0 from rfl, pub_zero', unpack_zero, add_zero,
    show table (.expandA hold0.key.1) = spot from rfl, pick_table sp]
  refine (run_act ..).trans ?_
  rw [om, set_set]; rfl
theorem o₂ (v p) : Run0 table (step 0 (sid + 3) (om sid a msg m (some p) [.W 0]) (.inr (.v v))) z B =
    .pure (((none, []), om sid a msg m (some p) [.v v, .W 0]), z,
      (B.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [.v v, .W 0, load0]⟩) 0)).2) := by
  rw [om_step, online, show (om sid a msg m _ _).loaded sid = _ from loaded_1 (a := a)]
  refine (run_ora ..).trans ((run_send 0 ?_ _).trans (by beta_reduce; rw [om, set_set]; rfl))
  rw [show (om sid a msg m _ _).got = (m1 sid m).got from rfl, got_1]
  exact (congrArg _ ((Batch.masked_total batch0 _ a ..).trans (by simp [batch0]))).trans (Field.of_zero _)
theorem o₃ (h : Holds sid m) (v p) : Run0 table (step 0 (sid + 3) (om sid a msg m (some p) [.v v, .W 0]) (.inr (.sum 0))) z B =
    .pure (((none, []), (lm sid a m).set (sid + 3) none), z,
      (B.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2) := by
  rw [om_step, online, show (om sid a msg m _ _).loaded sid = _ from loaded_1 (a := a)]
  refine (run_ora ..).trans ((run_send 0 ?_ _).trans (by beta_reduce; rw [om, set_set]; rfl))
  have sq : (om sid a msg m (some p) [.v v, .W 0]).sq 0 = 0 := by
    simp [Machine.sq, show (om sid a msg m (some p) [.v v, .W 0]).stored 0 = _ from h.stored,
      show (om sid a msg m _ _).got = (m1 sid m).got from rfl, got_0' h, got0, modq_zero]
  have cov : ((batch0.total (row sid)).2.2 a).1.cover 0 = 0 := by
    rw [Batch.cover_total]; funext n; simp [Moulin.cover, spread, batch0]
  simp only [sq, show (om sid a msg m _ _).got = (m1 sid m).got from rfl, got_1, Attempt.respond, attempt, lifted_at,
    show (gotAt sid).pads.2 = 0 from rfl, smul_zero, add_zero, scale_zero, Prod.fst_zero, show (gotAt sid).batch = batch0.total (row sid) from rfl, cov]
  exact (congrArg _ (funext fun _ => by simp [embed])).trans (Field.of_zero _)
end
attribute [local irreducible] pick in
theorem noDraw_pickOn' (sid key msg w) : NoDraw (Core.pickOn sid call key msg w : Prog Oracle Oracle.Answer _) :=
  fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _ _
theorem own_zero (c) : own 0 c = 0 := by simp only [own, modq_zero, smul_zero, scale_zero]; exact funext fun _ => by simp [embed]
def runs1 (sid : ℕ) (a : Slot) (msg : Bytes) (R : Runs) : Runs := (sid, .coordinate (req sid a msg)) :: (sid + 3, .sign (req sid a msg)) ::
  (sid + 2, .other (.batch sid 0 {0, 1} level)) :: (sid + 1, .other (.coin sid 0)) :: R
def notes1 (sid : ℕ) (N : List (ℕ × Note τ)) : List (ℕ × Note τ) :=
  (sid, .signature (sig0 pick0.offset)) :: (sid + 3, .release []) :: (sid + 1, .token ()) :: N
/-- What party 0 sent in the four rounds. -/
def Sent (sid : ℕ) (a : Slot) (msg : Bytes) (B : Board rounds) : Prop := ∃ v, B.sent (Place.at ⟨sid, blk, some (a, msg), [load0]⟩) 0 = some 0 ∧
  B.sent (Place.at ⟨sid, blk, some (a, msg), [.W 0, load0]⟩) 0 = some (Field.v.of v) ∧
  B.sent (Place.at ⟨sid, blk, some (a, msg), [.v v, .W 0, load0]⟩) 0 = some 0 ∧
  B.sent (Place.at ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) 0 = some 0
include sp in
attribute [local irreducible] pick in
theorem sure_sign {K c R N B} (h : Holds sid m) (o : Opens sid b) (F : Fresh B (16 * sid)) (old : ∀ r ∈ R, r.1 < sid) (few : (tried R).length ≤ 1)
    (A : At K c R N m b B) : Sure table (sign key0 0 sid a msg) c fun r c' => r = (⟨hold0, 0, sid⟩, req sid a msg) ∧
      ∃ B', Sent sid a msg B' ∧ Fresh B' (16 * sid + 13) ∧ At K c' (runs1 sid a msg R) (notes1 sid N) (fm sid a msg m) (prep1 sid b) B' := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have f₁ : (tried R).length ≤ 2 := few.trans one_le_two
  have f₂ : (tried R).length + 1 ≤ 2 := Nat.succ_le_succ few
  have pair (a L) : Pair01 ⟨sid, blk, a, L⟩ := ⟨rfl, empty_subset _⟩
  refine .bind ((sure_go (R' := (sid + 1, .other (.coin sid 0)) :: R) A ⟨f₁, .inr ⟨_, rfl, fun r e => by have := old r e; omega, rfl⟩⟩ (mem_join (by rw [h.stored]; rfl))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_coin A ⟨Set.mem_insert .., o.coin, o.allowed⟩ level).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((sure_name A sid blk).mono fun _ _ A => .bind ((sure_round (o := none) (l := []) (m' := bm sid m []) (b' := prep1 sid b) (v := 0)
    (R' := (sid + 2, .other (.batch sid 0 {0, 1} level)) :: (sid + 1, .other (.coin sid 0)) :: R) A ⟨f₁, .inr ⟨_, rfl, by simpa using fun x y e => by have := old _ e; omega, rfl⟩⟩ (pair _ _) F rfl ?_).mono ?_))
  · simp only [step, start, h.stored, Option.elim, name1 o]
    refine mem_fetch ?_ (o.new _ le_rfl).2 (mem_map batch0 (zero_block sid) rfl) ?_
    · have : (0, sid, false) ∉ b.fetched := fun e => lt_irrefl _ (o.fetched _ e)
      simp [Prep.may, named1, Prep.toss, Prep.join, bad, Task.S, this]
    · rw [show deliver _ _ _ _ _ 0 = _ from given_0 sid]; exact mem_of_eq (b₀ _ _ h)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z]
  refine .bind ((sure_vow A (by exact f₁) (pair _ _) F rfl rfl (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_go A (.same (by exact f₁)) (mem_of_eq (b₃ (a := a) _ _ p))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_round (R' := (runs1 sid a msg R).tail) A ⟨f₂, .inr ⟨_, rfl, by simpa using fun x y e => by have := old _ e; omega, rfl⟩⟩ (pair _ _) (j := 16 * sid + 9)
    (B₀ := (Board.act bad 0 (.follow (sid + 2)) _).2) (F.mono (by omega)) rfl (mem_of_eq (o₀ _ _ h))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₁, -⟩, F, A⟩
  simp only [z]
  obtain ⟨v, e⟩ := o₁ sp (sid := sid) (a := a) (msg := msg) (m := m) (prep1 sid b, 0) B
  refine .bind ((sure_round A (.same (by exact f₂)) (pair _ _) F rfl (mem_of_eq e)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₂, k₂⟩, F, A⟩
  simp only [Field.of_self]
  refine .bind ((sure_round A (.same (by exact f₂)) (pair _ _) F rfl (mem_of_eq (o₂ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, k₃⟩, F, A⟩
  simp only [z]
  refine .bind ((sure_round A (.same (by exact f₂)) (pair _ _) F rfl (mem_of_eq (o₃ _ _ h ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₄, k₄⟩, F, A⟩
  refine .bind ((sure_plain (noDraw_pickOn' _ _ _ _) _).mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [z, own_zero, add_zero]
  refine .bind ((sure_go (R' := runs1 sid a msg R) A ⟨f₂, .inr ⟨_, rfl, by simpa [runs1] using fun x y e => by have := old _ e; omega, rfl⟩⟩ (mem_pure _)).mono fun _ _ ⟨_, A⟩ => ?_)
  exact .bind ((sure_go (o := none) (l := [.signature (sig0 pick0.offset)]) (m' := fm sid a msg m) (b' := prep1 sid b) (B' := B) A
    (.same (by exact f₂)) (mem_of_eq (by simp only [step, set_runs]; exact g₁ sp ..)) fun _ _ => rfl).mono
    fun _ c ⟨_, A⟩ => .pure ⟨rfl, B, ⟨v, k₄ _ _ (k₃ _ _ (k₂ _ _ s₁)), k₄ _ _ (k₃ _ _ s₂), k₄ _ _ s₃, s₄⟩, F, A⟩)
end Block.Sets.Witness
