import Block.Witness.Keygen
import Block.Witness.Built
import Common.Tools.Norm
/-! # A coin, a block, an attempt and the coordinator's last step through the relay -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

def oracle (z : Oracle) : Relay z.Answer := call (Move.oracle (S := scheme caps) z)
def request (key : Key) (msg : Bytes) (a : Slot) : Request τ := ⟨⟨key, com⟩, {0, 1}, msg, .attempt 1 a⟩
/-- The relay goes on. It has party 0 join the session, asks for the coin, names the block and signs with attempt `a`. Party 1 adds its share of the response, from its share `dq` of `s₁`, and party 0 also coordinates. -/
def sign (a : Slot) (key : Key) (dq : Vec 5 ℤ) (msg : Bytes) : Relay Unit := do
  let _ ← go 1 (.inl (.other (.coin 1 0))); let k ← coin 1
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  name 1 t
  let (_, d) ← round 2 (.inl (.other (.batch 1 0 {0, 1} k))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 2 y ⟨1, t, none, [y]⟩; let _ ← go 2 (.inr .go)
  let (_, w) ← round 3 (.inl (.sign (request key msg a))) ⟨1, t, some (a, msg), [y]⟩
  let (_, v) ← round 3 (.inr (.W (w .W))) ⟨1, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round 3 (.inr (.v (v .v))) ⟨1, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, z) ← round 3 (.inr (.sum (s .masked))) ⟨1, t, some (a, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let p ← (Core.pickOn call key msg (unpack (w .W))).via oracle
  let own := embed (scale ((p.map (·.c)).getD 0) (lagrange Fq {0, 1} {0, 1} 1 • modq dq))
  let _ ← go 4 (.inl (.coordinate (request key msg a))); let _ ← go 4 (.inr (.last 0 (w .W) (z .z + own)))

abbrev ans := Moulin.Witness.answer
def pick0 (w : Digits) : Pick := ⟨ranked 0 w 0, take 48 ans, sampleInBall ans⟩
attribute [local irreducible] ranked hashPoint sampleInBall take Moulin.Witness.answer in
theorem pick_table (mu w) : Hop.eval table (pick (call <| Oracle.hash ·) 0 mu w) = some (pick0 w) := by
  have f : firstPassing (fun _ => sampleInBall ans) = some 0 := by
    rw [firstPassing, List.finRange_succ, List.find?_cons_of_pos (p := fun _ => decide (Moulin.Filter (sampleInBall ans)))
      (decide_eq_true Moulin.Witness.challenge.2.2)]
  rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each]
  exact congrArg (Option.map _) f
theorem short (k : Fin 8192) : size (centred (offsetVec k)) < 524288 - 196 := by
  have u (j) : size (centred (unitAt j)) ≤ 1 := size_le_iff.2 fun i => by
    simp only [centred, unitAt]; split_ifs
    · decide +kernel
    · simp
  have r (x : ZMod 512) (j) : size (centred (rot x (unitAt j))) ≤ 256 * 1 :=
    (size_centred_scale (w := 256) ((sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> simp).trans (by simp)) _).trans
      (Nat.mul_le_mul_left _ (u j))
  exact (size_add _ _).trans_lt (by have := r (k.val : ZMod 512) 0; have := r ((k.val / 512 : ℕ) : ZMod 512) 1; omega)
def sig0 (k : Fin 8192) : Sig := ⟨take 48 ans, offsetVec k, fun _ => false⟩
theorem hints_zero (k : Fin 8192) (c z) : hintsFor ⟨key0.1, 0, key0.2⟩ c z (bucket (offsetBy 0 0 k)) = fun _ => false := by
  have r : recomputed ⟨key0.1, 0, key0.2⟩ c z = 0 := by
    have : scaleUp key0.2 = 0 := funext fun _ => by simp [scaleUp, key0, keyOf, high_form, reduceQ, modpm]
    rw [recomputed, this, scale_zero, sub_zero]; funext i; simp [Mat.app, ringMul]
  have w : bucket (offsetBy 0 0 k) = 0 := by
    have c (j) : column 0 j = 0 := rfl
    simp only [offsetBy, c, rot, scale_zero, phase_zero, add_zero]; funext i
    simp only [bucket, Pi.zero_apply]; decide +kernel
  funext i
  rw [hintsFor, r, w]; exact decide_eq_false (not_not.2 (show useHint false 0 = 0 by decide +kernel))

abbrev hold0 : Holding τ := ⟨key0, com⟩
theorem stored_0 : held.stored 0 = some ⟨hold0, false, 0, 0⟩ := by simp [held, Machine.store]
section
variable (z : Prep × Pair) (B : Board rounds) (msg : Bytes)
theorem accepts_table {Z : Type} {V : Z → Type} (G : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, Hop.eval G (hash y) = ans) (pk k) :
    Hop.eval G (accepts hash 55 pk msg (sig0 k)) := by
  simp only [accepts, verify, recompute, Hop.eval_bind, Hop.eval_pure, h]
  exact ⟨⟨short k, rfl⟩, by simp [sig0, weight]⟩
theorem g₁ (m : Machine) : Run0 table (m.gather 4 key0 msg 0 0 0) z B =
    .pure (((none, [.signature (sig0 (pick0 0).offset)]), m.set 4 none), z, B) := by
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ((law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_))
  rw [show table (.expandA key0.1) = 0 from rfl, pub_zero, unpack_zero, add_zero, pick_table]
  refine (law_then (law_plain (g := table) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  have y : liftVec (n := 5) kit.size.lift₁ (0 : Vec 5 Fp × Vec 6 Fp).1 0 = 0 := funext fun _ => lift_zero _
  have r : reduce 0 = 0 := funext fun _ => by simp [reduce]
  simp only [assemble, unpack_zero, add_zero, y, r, zero_add, hints_zero, Hop.eval_bind, Hop.eval_pure]
  exact congrArg (fun o : Option Sig => PMF.pure (((none, o.toList.map (Note.signature (τ := τ))), m.set 4 none), z, B))
    (if_pos (accepts_table msg (blank table) (ora <| .hash ·) (fun _ => rfl) _ _))
end
theorem can_plain {α : Type} {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Config (scheme caps)) :
    Can table (p.via oracle) c fun r c' => r = Hop.eval table p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact .bind ((can_oracle z).mono fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _))
attribute [local irreducible] pick in
theorem noDraw_pickOn (key msg w) : NoDraw (Core.pickOn call key msg w : Prog Oracle Oracle.Answer _) :=
  fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
theorem Stops.sure_plain {α : Type} {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Config (scheme caps)) :
    Sure table (p.via oracle) c fun r c' => r = Hop.eval table p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih =>
    exact .bind (p := oracle z) ((Sure.call ((can_oracle z).mono fun _ _ h => ⟨id, h⟩)).mono fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _))

variable [Path]
abbrev a₀ : Slot := Path.a
abbrev req (msg : Bytes) : Request τ := request key0 msg a₀
def prepT : Prep := (prep0.join 1).toss 1 Path.k
theorem tosses : (prep0.join 1).Tosses caps 1 := by rw [prep0, name0]; exact ⟨Set.mem_insert .., rfl, Nat.zero_lt_one⟩
theorem tossed : prepT.coins.lookup 1 = some Path.k := by rw [prepT, prep0, name0]; rfl
def prep1 : Prep := (prepT.name caps bad 1 bat named0).give 0 1 false
  (deliver bad bat named0 ⟨0, batch0.total row, 0, fun a => (batch0.tries a).e⟩ 0)
theorem name1 : prepT.name caps bad 1 bat named0 = { prepT with named := update prepT.named 1 (bat, named0), count := (1, 0, 1) } := by
  have c : prepT.count = (1, 0, 0) := by rw [prepT, prep0, name0]; rfl
  have n : prepT.named 1 = none := by rw [prepT, prep0, name0]; simp [Prep.toss, Prep.join, Prep.give, Prep.empty]
  rw [Prep.name]; simp only [c]
  exact if_pos ⟨n, ⟨fit, Subset.rfl, fit.2.1⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 0, 1) ≤ (1, 0, 1) by decide, tossed⟩
abbrev load0 : In := .loaded 0 0
def m1 : Machine := fetched held 1 false got1
def bm (L : List In) : Machine := m1.set 2 (Run.batch 1 bat 0 hold0 L)
def lm : Machine := { m1.set 2 none with loaded := update m1.loaded 1 (some ⟨bat, 2, 0, hold0, 0, 0⟩), spent := insert (1, a₀) m1.spent }
def om (msg : Bytes) (c : Option Pick) (L : List In) : Machine := lm.set 3 (Run.online 1 a₀ msg c L)
theorem got_1 : m1.got 1 false = got1 := by simp [m1, fetched_got]
theorem got_0 : m1.got 0 false = got0 := by simp [m1, fetched_got, held, Machine.store, Machine.set]
theorem bm_step (L x) : (bm L).step 0 2 (.inr x) = (bm L).batch 0 2 1 bat 0 hold0 (x :: L) := by simp only [Machine.step, bm, set_runs]
theorem om_step (msg c L x) : (om msg c L).step 0 3 (.inr x) = (om msg c L).online 0 3 1 a₀ msg c (x :: L) := by
  simp only [Machine.step, om, set_runs]
theorem loaded_1 : lm.loaded 1 = some ⟨bat, 2, 0, hold0, 0, 0⟩ := by simp [lm]
theorem first_0 : bat.first 0 = true := decide_eq_true fun _ _ => Nat.zero_le _
section
variable (z : Prep × Pair) (B : Board rounds) (msg : Bytes)
theorem b₀ : Run0 table (m1.batch 0 2 1 bat 0 hold0 []) z B = Run0 table (bm []).quiet z (B.act bad 0 (.send (Place.at ⟨1, bat, none, []⟩) 0)).2 := by
  refine (run_ora ..).trans (run_send 0 ?_ _)
  have : m1.sh 0 = 0 := by simp [Machine.sh, show m1.stored 0 = _ from stored_0, got_0, got0]
  simp only [got_1, this, smul_zero, lifted_zero, packed_zero]
  rw [show got1.batch = batch0.total row from rfl, Batch.first_total]
  exact (congrArg₂ (· + ·) ((congrArg _ (sub_zero _)).trans (Field.of_zero _))
    ((congrArg _ (funext fun _ => sub_zero _)).trans (Field.of_zero _))).trans (add_zero _)
theorem b₁ : Run0 table ((bm []).step 0 2 (.inr load0)) z B =
    Run0 table (bm [load0]).quiet z (B.act bad 0 (.commit (Place.at ⟨1, bat, none, [load0]⟩) 0)).2 := by
  rw [bm_step, bm, bm, ← set_set m1 2 (Run.batch 1 bat 0 hold0 []) (Run.batch 1 bat 0 hold0 [load0])]
  refine run_commit ?_ _
  rw [show (m1.set 2 _).got = m1.got from rfl, got_1]; simp [got1, Batch.check_total, batch0]
theorem b₂ : (bm [load0]).step 0 2 (.inr .committed) =
    (bm [load0]).given (act (.release (Place.at ⟨1, bat, none, [load0]⟩))) (bm [.committed, load0]).quiet := by
  rw [bm_step, bm, bm, ← set_set m1 2 (Run.batch 1 bat 0 hold0 [load0]) (Run.batch 1 bat 0 hold0 [.committed, load0])]; rfl
theorem b₃ (p : (B.act bad 0 (.passes (Place.at ⟨1, bat, none, [load0]⟩))).1) : Run0 table ((bm [.committed, load0]).step 0 2 (.inr .go)) z B =
    .pure (((none, []), { lm with spent := m1.spent }), z, (B.act bad 0 (.passes (Place.at ⟨1, bat, none, [load0]⟩))).2) := by
  rw [bm_step]; refine (run_passes p).trans ?_
  rw [bm, set_set]; rfl
theorem o₀ : Run0 table (({ lm with spent := m1.spent } : Machine).step 0 3 (.inl (.sign (req msg)))) z B =
    .pure (((none, [.release []]), om msg none []), z,
      ((B.act bad 0 (.follow 2)).2.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [load0]⟩) 0)).2) := by
  have : ({ lm with spent := m1.spent } : Machine).step 0 3 (.inl (.sign (req msg))) = lm.online 0 3 1 a₀ msg none [] :=
    if_pos ⟨⟨_, loaded_1, rfl, rfl⟩, id⟩
  rw [this, Machine.online, loaded_1]
  refine (run_ora ..).trans ((run_act ..).trans (run_send 0 ?_ _))
  rw [show lm.got = m1.got from rfl, got_1]
  exact (congrArg _ ((congrArg _ (ite_self _)).trans (add_zero _))).trans (Field.of_zero _)
theorem o₁ : ∃ v, Run0 table ((om msg none []).step 0 3 (.inr (.W 0))) z B = .pure (((none, []), om msg (pick0 0) [.W 0]), z,
      (B.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [.W 0, load0]⟩) (Field.v.of v))).2) := by
  rw [om_step, Machine.online, show (om msg none []).loaded 1 = _ from loaded_1]
  apply Exists.intro
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [show ∀ (f : Fetched) a c d, (f.attempt a c d).pub = pubDigits c (f.pub d) from fun _ _ _ _ => rfl,
    show (om msg none []).got = m1.got from rfl, got_1, show got1.pub a₀ = 0 from rfl, pub_zero, unpack_zero, add_zero,
    show table (.expandA hold0.key.1) = 0 from rfl, pick_table]
  refine (run_act ..).trans ?_
  rw [om, set_set]; rfl
theorem o₂ (v p) : Run0 table ((om msg (some p) [.W 0]).step 0 3 (.inr (.v v))) z B = .pure (((none, []), om msg (some p) [.v v, .W 0]), z,
      (B.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [.v v, .W 0, load0]⟩) 0)).2) := by
  rw [om_step, Machine.online, show (om msg _ _).loaded 1 = _ from loaded_1]
  refine (run_ora ..).trans ((run_send 0 ?_ _).trans (by beta_reduce; rw [om, set_set]; rfl))
  rw [show (om msg _ _).got = m1.got from rfl, got_1]
  exact (congrArg _ ((Batch.masked_total batch0 _ a₀ ..).trans (by simp [batch0]))).trans (Field.of_zero _)
theorem o₃ (v p) : Run0 table ((om msg (some p) [.v v, .W 0]).step 0 3 (.inr (.sum 0))) z B = .pure (((none, []), lm.set 3 none), z,
      (B.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2) := by
  rw [om_step, Machine.online, show (om msg _ _).loaded 1 = _ from loaded_1]
  refine (run_ora ..).trans ((run_send 0 ?_ _).trans (by beta_reduce; rw [om, set_set]; rfl))
  have sq : (om msg (some p) [.v v, .W 0]).sq 0 = 0 := by
    simp [Machine.sq, show (om msg (some p) [.v v, .W 0]).stored 0 = _ from stored_0, show (om msg _ _).got = m1.got from rfl, got_0, got0, modq_zero]
  have cov : ((batch0.total row).2.2 a₀).1.cover 0 = 0 := by
    rw [Batch.cover_total]; funext n; simp [Moulin.cover, spread, batch0]
  simp only [sq, show (om msg _ _).got = m1.got from rfl, got_1, Attempt.respond, Fetched.attempt, lifted_zero,
    show got1.pads.2 = 0 from rfl, smul_zero, add_zero, scale_zero, Prod.fst_zero, show got1.batch = batch0.total row from rfl, cov]
  exact (congrArg _ (funext fun _ => by simp [embed])).trans (Field.of_zero _)
end
def cmd (msg : Bytes) : ℕ → Command τ
  | 0 => .keygen com (.keygen 0) | 1 => .other (.coin 1 0) | 2 => .other (.batch 1 0 {0, 1} Path.k) | 3 => .sign (req msg)
  | _ => .coordinate (req msg)
theorem one (msg : Bytes) : One (cmd msg) := Set.subsingleton_of_forall_eq (1, a₀) fun ⟨_, _⟩ ⟨n, _, _, _, e⟩ => by
  rcases n with _ | _ | _ | _ | n <;> cases e; rfl
theorem pair1 (a L) : Pair01 ⟨1, bat, a, L⟩ := ⟨rfl, empty_subset _⟩
attribute [local irreducible] pick in
theorem Stops.sure_sign (zero : Vanishes Path.k) {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} (F : Fresh B 16) (A : At (cmd msg) c 1 [(0, .key key0)] held prep0 B) :
    Sure table (sign a₀ key0 0 msg) c fun _ c' => (∃ k, Told (cmd msg) c'.log 5 [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) ∧
      (c'.state 0).stored 0 = some ⟨hold0, false, 0, 0⟩ ∧
      Built c'.log id c'.state (shown c'.shared.2 c'.log.Corrupt msg) 0 ⟨hold0, 0, 4⟩ (req msg) := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine .bind ((sure_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_join (by rw [stored_0]; rfl))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_coin A tosses Path.k).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((sure_name A 1 bat).mono fun _ _ A => .bind ((sure_round (o := none) (l := []) (m' := bm []) (b' := prep1) (v := 0)
    (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) F rfl ?_).mono ?_))
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch zero) rfl) ?_
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.may, Prep.toss, Prep.join, Prep.give, Prep.empty, bad, Task.S]
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.toss, Prep.join, Prep.give, Prep.empty]
    · rw [deliver1]; exact mem_of_eq (b₀ ..)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z]
  refine .bind ((sure_vow (one msg) A (pair1 _ _) F rfl rfl (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_go (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (b₃ _ _ p))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_round (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) (j := 25) (B₀ := (Board.act bad 0 (.follow 2) _).2)
    (F.mono (Nat.le_of_ble_eq_true rfl)) rfl (mem_of_eq (o₀ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₁, -⟩, F, A⟩
  simp only [z]
  obtain ⟨v, h⟩ := o₁ (prep1, 0) B msg
  refine .bind ((sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq h)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₂, k₂⟩, F, A⟩
  simp only [Field.of_self]
  refine .bind ((sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₂ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, k₃⟩, F, A⟩
  simp only [z]
  refine .bind ((sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₃ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₄, k₄⟩, F, A⟩
  refine .bind ((sure_plain (noDraw_pickOn _ _ _) _).mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [z, modq_zero, smul_zero, scale_zero, show embed 0 = 0 from funext fun _ => by simp [embed], add_zero]
  refine .bind ((sure_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_pure _)).mono fun _ _ ⟨_, A₀⟩ => ?_)
  refine .bind ((sure_go (n := 4) (o := none) (l := [.signature (sig0 (pick0 0).offset)]) (m' := ((lm.set 3 none).set 4 (Run.gathering key0 msg)).set 4 none)
    (b' := prep1) (B' := B) (one msg) A₀ (.inl ⟨rfl, rfl⟩) (mem_of_eq (by simp only [Machine.step, set_runs]; exact g₁ ..))).mono
    fun _ c ⟨⟨_, w⟩, A⟩ => .pure ⟨⟨(pick0 0).offset, A.told⟩, A.state ▸ stored_0, 1, a₀, 0, 0, 0, rfl, fun y o l σ e s => ?_, fun i hi hon => ?_⟩)
  · rcases List.mem_cons.1 (w ▸ e :) with e | e
    · exact (Event.step.inj e).2.2.1.trans (by rw [add_zero]; rfl)
    · simpa using ((A₀.told.noted ..).1 ⟨y, o, l, e, s⟩).2
  · obtain rfl : i = 0 := (mem_insert.1 hi).resolve_right fun e => hon (A.told.corrupt ▸ mem_singleton.1 e)
    rw [A.state, A.told.corrupt, show c.shared.2 = B from congrArg Prod.snd A.shared]
    exact ⟨_, loaded_1, rfl, rfl, congrArg (·.pub a₀) got_1, 0, Field.v.of v, 0, 0, shows (pair1 _ _) (k₄ _ _ (k₃ _ _ (k₂ _ _ s₁))), rfl,
      shows (pair1 _ _) (k₄ _ _ (k₃ _ _ s₂)), by rw [Field.of_self]; exact shows (pair1 _ _) (k₄ _ _ s₃),
      by rw [Field.of_self]; exact shows (pair1 _ _) s₄, rfl⟩
end Block.Witness
