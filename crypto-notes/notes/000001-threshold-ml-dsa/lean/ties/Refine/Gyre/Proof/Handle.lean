import Refine.Gyre.Proof.StepApi
/-! # One message at any stage, the frame of a delivery, and the fields that the invariant does not read -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre
deriving instance DecidableEq for member.Stage

theorem stage_eq_decide (a b : member.Stage) : member.Stage.Insts.CoreCmpPartialEqStage.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [member.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, member.Stage.read_discriminant]
theorem u8_lit (n : ℕ) : (UScalar.val (UScalar.mk (ty := .U8) (BitVec.ofNat 8 n))) = n % 256 := by
  simp [UScalar.val]
theorem u8_eq_iff (k : U8) (n : ℕ) : k = UScalar.mk (ty := .U8) (BitVec.ofNat 8 n) ↔ k.val = n % 256 := by
  constructor
  · rintro rfl; exact u8_lit n
  · intro h; apply UScalar.eq_of_val_eq; rw [u8_lit]; exact h
/-- The stages that take a message of a kind before the lock. -/
def TakesEarly (s : member.Stage) (k : ℕ) : Prop :=
  (k = 1 ∧ s = .Hello) ∨ (k = 2 ∧ s = .Dealt) ∨ ((k = 11 ∨ k = 12) ∧ (Undecided s ∨ s = .Objected ∨ s = .Complained)) ∨
  ((k = 3 ∨ k = 4) ∧ Multiplying s) ∨ (k = 5 ∧ s = .EchoedView) ∨ (k = 6 ∧ s = .ShownEnds) ∨
  (k = 8 ∧ (Undecided s ∨ s = .Complained)) ∨ (k = 9 ∧ s = .Voted)
/-- The stages that take a message of a kind after the lock. -/
def TakesUse (s : member.Stage) (k : ℕ) : Prop :=
  ((k = 7 ∨ k = 10) ∧ s = .Locked) ∨ (k = 5 ∧ s = .EchoedUse) ∨ (k = 6 ∧ (s = .ShownFirst ∨ s = .ShownSecond ∨ s = .ShownThird))
variable [gyre.Ext]
theorem takes_spec (s : member.Stage) (kind : U8) : member.takes s kind ⦃ b => b = true ↔ TakesEarly s kind.val ⦄ := by
  unfold member.takes
  cases s <;> simp only [stage_eq_decide] <;> split <;> (try split) <;> (try simp only [u8_lit, u8_eq_iff] at *) <;>
    simp_all [TakesEarly, Undecided, Multiplying] <;> omega
theorem stage_takes_use (s : member.Stage) (kind : U8) : online.takes_use s kind ⦃ b => b = true ↔ TakesUse s kind.val ⦄ := by
  unfold online.takes_use
  cases s <;> split <;> (try split) <;> (try simp only [stage_eq_decide, u8_lit, u8_eq_iff] at *) <;>
    simp_all [TakesUse] <;> omega
/-- A message that no stage after the lock takes. -/
theorem use_refuses (x : member.Member) me kind b (h : ¬ TakesUse x.stage kind.val) :
    online.Member.handle_use x me kind b ⦃ r x' => r = .Err .OutOfTurn ∧ x' = x ⦄ := by
  unfold online.Member.handle_use
  cases me with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some id =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (stage_takes_use _ _) fun b hb => ?_
    have : b = false := by cases b <;> simp_all
    subst this; simp

variable (O : Party.Oracles)
section Spec
variable (y : Party.Member) (me : Option Party.Identity) (b : Bytes)
theorem handle_hello {seed} (hp : y.phase = .hello seed) : y.handle O H E Ends me 1 b = y.start O me seed b := by
  simp [Party.Member.handle, hp]
theorem handle_dealt {header own got} (hp : y.phase = .dealt header own got) :
    y.handle O H E Ends me 2 b = y.test O H E Ends me header own got b := by
  simp [Party.Member.handle, hp]
theorem handle_answer {own got missing failed test} (hp : y.phase = .objected own got missing failed test) :
    y.handle O H E Ends me 11 b = y.answer O b := by
  simp [Party.Member.handle, hp]
theorem handle_answered {own got missing failed test} (hp : y.phase = .objected own got missing failed test) :
    y.handle O H E Ends me 12 b = y.answered O H E Ends me own got missing failed test b := by
  simp [Party.Member.handle, hp]
/-- The kinds that a phase before the running one takes. -/
def PhaseTakes : Party.Phase → ℕ → Prop
  | .hello _, k => k = 1
  | .dealt .., k => k = 2
  | .objected .., k => k = 11 ∨ k = 12
  | .running _, _ => True
theorem handle_other {k : ℕ} (hk : ¬ PhaseTakes y.phase k) : y.handle O H E Ends me k b = .error .outOfTurn := by
  unfold Party.Member.handle
  split <;> simp_all [PhaseTakes] <;> first | rfl | skip
open Classical in
theorem handle_running {r} (hp : y.phase = .running r) (k : ℕ) : y.handle O H E Ends me k b = match r.vote with
    | .none => y.run O E Ends me r k b
    | .cast => if k ≠ 9 then .error .outOfTurn else if y.Quorum O r 7 b then pure (6 :: y.seed, y.at' { r with vote := .disclosed })
        else .error .tooFew
    | .disclosed => .error .outOfTurn := by
  unfold Party.Member.handle; rw [hp]
  split <;> simp_all <;> first | rfl | skip
/-- The node of the plan fits the stage. -/
def PlanFits (s : member.Stage) (c : Engine.Plan Fq) : Prop :=
  (Multiplying s → ∃ v k, c = .sum v k) ∧ (s = .EchoedView → ∃ k, c = .echo k) ∧ (s = .ShownEnds → ∃ v n k, c = .show v n k) ∧
  (s = .Complained → c = .stop)
def Unlocked (s : member.Stage) : Prop := Undecided s ∨ s = .Complained
theorem run_out {r : Party.Run} {s : member.Stage} {k : ℕ} (hl : r.locked = false) (hs : Unlocked s) (hf : PlanFits s r.plan)
    (ht : ¬ TakesEarly s k) : y.run O E Ends me r k b = .error .outOfTurn := by
  unfold Party.Member.run
  simp only [hl, Bool.false_eq_true, false_and, if_false]
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [Unlocked, Undecided, Multiplying] at hs
  rcases hs with ((hs | hs | hs) | hs | hs) | hs <;> subst hs
  · obtain ⟨v, c, hc⟩ := h1 (by simp [Multiplying]); rw [hc]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
  · obtain ⟨v, c, hc⟩ := h1 (by simp [Multiplying]); rw [hc]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
  · obtain ⟨v, c, hc⟩ := h1 (by simp [Multiplying]); rw [hc]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
  · obtain ⟨c, hc⟩ := h2 rfl; rw [hc]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
  · obtain ⟨v, n, c, hc⟩ := h3 rfl; rw [hc]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
  · rw [h4 rfl]
    split <;> simp_all [TakesEarly, Undecided, Multiplying] <;> rfl
end Spec

theorem gives_out {keyed x y} {s : Party.Reply} (hI : Inv O keyed x y) (hs : s = .error .outOfTurn) :
    Gives O keyed x y s (.Err .OutOfTurn) x := by
  subst hs; exact ⟨rfl, rfl, rfl, hI⟩

variable {O}
theorem before_fits {x : member.Member} {y : Party.Member} {r : Party.Run} (h : Before O x y r) :
    Unlocked x.stage ∧ PlanFits x.stage r.plan := by
  unfold Before at h
  obtain ⟨-, h⟩ := h
  cases hs : x.stage <;> simp only [hs] at h
  · obtain ⟨-, -, τ, n, w, v, k, -, -, hp, -⟩ := h
    exact ⟨by simp [Unlocked, Undecided, Multiplying], fun _ => ⟨v, k, hp⟩, by simp, by simp, by simp⟩
  · obtain ⟨-, -, K, c, i, -, -, hf, -⟩ := h
    cases i with
    | zero => exact absurd hf (by simp [FoldAt])
    | succ i =>
      obtain ⟨-, -, v, f, hp, -⟩ := hf
      exact ⟨by simp [Unlocked, Undecided, Multiplying], fun _ => ⟨v, _, hp⟩, by simp, by simp, by simp⟩
  · obtain ⟨-, -, K, c, -, -, hf, -⟩ := h
    obtain ⟨-, v, f, hp, -⟩ := hf
    exact ⟨by simp [Unlocked, Undecided, Multiplying], fun _ => ⟨v, _, hp⟩, by simp, by simp, by simp⟩
  · obtain ⟨-, h⟩ := h
    refine ⟨by simp [Unlocked, Undecided], by simp [Multiplying], fun _ => ?_, by simp, by simp⟩
    rcases h with ⟨-, K, -, hp⟩ | ⟨u, g, hp, -⟩
    exacts [⟨_, hp⟩, ⟨_, hp⟩]
  · obtain ⟨-, u, g, hp, -⟩ := h
    exact ⟨by simp [Unlocked, Undecided], by simp [Multiplying], by simp, fun _ => ⟨u, [], g, hp⟩, by simp⟩
  · exact ⟨by simp [Unlocked], by simp [Multiplying], by simp, by simp, fun _ => h.2⟩
theorem takes_locked {s : member.Stage} (h : Locked s) (k : ℕ) : ¬ TakesEarly s k := by
  simp only [Locked] at h; rcases h with h | h | h | h | h | h <;> subst h <;> simp [TakesEarly, Undecided, Multiplying]
theorem use_unlocked {s : member.Stage} (h : Unlocked s) (k : ℕ) : ¬ TakesUse s k := by
  simp only [Unlocked, Undecided, Multiplying] at h
  rcases h with ((h | h | h) | h | h) | h <;> subst h <;> simp [TakesUse]
theorem lit_of_val {kind : U8} {n : ℕ} (h : kind.val = n) (hn : n < 256) : kind = UScalar.mk (ty := .U8) (BitVec.ofNat 8 n) :=
  (u8_eq_iff _ _).2 (by rw [h, Nat.mod_eq_of_lt hn])
theorem lit_val (n : ℕ) (hn : n < 256) : (UScalar.mk (ty := .U8) (BitVec.ofNat 8 n)).val = n := by
  rw [u8_lit, Nat.mod_eq_of_lt hn]

/-- One message, at any phase and stage. -/
theorem handle_spec (hW : Words64) (hA : Answers O) (S : Singles O) {keyed : Bool} {x : member.Member} {y : Party.Member}
    (me : Option task.Identity) (kind : U8) (b : Slice U8) (hI : Inv O keyed x y) (hk : keyed = false → me = none)
    (hb : b.val.length < 2 ^ 32) :
    member.Member.handle x me kind b ⦃ r x' => Gives O keyed x y (y.handle O H E Ends (me.map (caller x)) kind.val (bytes b.val)) r x' ⦄ := by
  unfold member.Member.handle
  refine spec_bind (takes_spec _ _) fun t ht => ?_
  have hP := hI.2
  -- a message that no stage takes
  have out : ¬ TakesEarly x.stage kind.val → ¬ TakesUse x.stage kind.val →
      y.handle O H E Ends (me.map (caller x)) kind.val (bytes b.val) = .error .outOfTurn →
      (if t then member.Member.handle_early x me kind b else online.Member.handle_use x me kind b) ⦃ r x' =>
        Gives O keyed x y (y.handle O H E Ends (me.map (caller x)) kind.val (bytes b.val)) r x' ⦄ := by
    intro h1 h2 h3
    have : t = false := by cases t <;> simp_all
    subst this
    simp only [Bool.false_eq_true, if_false]
    refine spec_mono (use_refuses x me kind b h2) fun ⟨r, x'⟩ ⟨hr, hx⟩ => ?_
    subst hr; subst hx; exact gives_out O hI h3
  cases hp : y.phase with
  | hello seed =>
    simp only [Phase, hp] at hP
    by_cases k1 : kind.val = 1
    · have : t = true := ht.2 (Or.inl ⟨k1, hP.1⟩)
      subst this; obtain rfl := lit_of_val k1 (by norm_num)
      simp only [if_true, member.Member.handle_early]
      rw [lit_val 1 (by norm_num), handle_hello O y _ _ hp]
      exact S.start hW hA keyed x y me b seed hI hp hb
    · exact out (by simp [TakesEarly, Undecided, Multiplying, hP.1, k1]) (by simp [TakesUse, hP.1]) (handle_other O y _ _ (by simp [PhaseTakes, hp, k1]))
  | dealt header own got =>
    simp only [Phase, hp] at hP
    by_cases k2 : kind.val = 2
    · have : t = true := ht.2 (Or.inr (Or.inl ⟨k2, hP.1⟩))
      subst this; obtain rfl := lit_of_val k2 (by norm_num)
      simp only [if_true, member.Member.handle_early]
      rw [lit_val 2 (by norm_num), handle_dealt O y _ _ hp]
      exact S.test hW hA keyed x y me b header own got hI hp hk hb
    · exact out (by simp [TakesEarly, Undecided, Multiplying, hP.1, k2]) (by simp [TakesUse, hP.1]) (handle_other O y _ _ (by simp [PhaseTakes, hp, k2]))
  | objected own got missing failed test =>
    simp only [Phase, hp] at hP
    by_cases k11 : kind.val = 11
    · have : t = true := ht.2 (by simp [TakesEarly, Undecided, Multiplying, hP.1, k11])
      subst this; obtain rfl := lit_of_val k11 (by norm_num)
      simp only [if_true, member.Member.handle_early]
      rw [lit_val 11 (by norm_num), handle_answer O y _ _ hp]
      exact spec_bind (S.answer hW hA keyed x y b hI (Or.inl ⟨_, _, _, _, _, hp⟩) hb) fun r hr => by simpa using hr
    by_cases k12 : kind.val = 12
    · have : t = true := ht.2 (by simp [TakesEarly, Undecided, Multiplying, hP.1, k12])
      subst this; obtain rfl := lit_of_val k12 (by norm_num)
      simp only [if_true, member.Member.handle_early]
      rw [lit_val 12 (by norm_num), handle_answered O y _ _ hp]
      exact (S.answered hW hA keyed x y _ b hI hb (by intro h; simp [hk h])).1 _ _ _ _ _ hp
    · exact out (by simp [TakesEarly, Undecided, Multiplying, hP.1, k11, k12]) (by simp [TakesUse, hP.1])
        (handle_other O y _ _ (by simp [PhaseTakes, hp, k11, k12]))
  | running r =>
    simp only [Phase, hp] at hP
    obtain ⟨-, -, hP⟩ := hP
    cases hv : r.vote with
    | none =>
      simp only [hv] at hP
      have hrun : y.handle O H E Ends (me.map (caller x)) kind.val (bytes b.val) = y.run O E Ends (me.map (caller x)) r kind.val (bytes b.val) := by
        rw [handle_running O y _ _ hp, hv]
      cases hl : r.locked with
      | true =>
        simp only [hl, if_true] at hP
        have hs := S.usedStage _ _ _ _ hP.2.1
        have : t = false := by cases t <;> simp_all [takes_locked hs]
        subst this
        simp only [Bool.false_eq_true, if_false]
        rw [hrun]
        exact S.use hW hA keyed x y r me kind b hI hp hv hl hk hb
      | false =>
        simp only [hl, Bool.false_eq_true, if_false] at hP
        obtain ⟨hu, hf⟩ := before_fits hP.2.1
        have hE : Early y r := ⟨hp, hv, hl⟩
        by_cases htk : TakesEarly x.stage kind.val
        swap
        · exact out htk (use_unlocked hu _) (by rw [hrun]; exact run_out O y _ _ hl hu hf htk)
        have : t = true := ht.2 htk
        subst this
        simp only [if_true]
        rw [hrun]
        have R := S.rounds hW hA keyed x y r (me.map (caller x)) b hI hE hb
        simp only [TakesEarly] at htk
        rcases htk with ⟨k, hs⟩ | ⟨k, hs⟩ | ⟨k | k, hs⟩ | ⟨k | k, hs⟩ | ⟨k, hs⟩ | ⟨k, hs⟩ | ⟨k, hs⟩ | ⟨k, hs⟩
        · simp [Unlocked, Undecided, Multiplying, hs] at hu
        · simp [Unlocked, Undecided, Multiplying, hs] at hu
        · obtain rfl := lit_of_val k (by norm_num)
          simp only [member.Member.handle_early]; rw [lit_val 11 (by norm_num)]
          have : y.run O E Ends (me.map (caller x)) r 11 (bytes b.val) = y.answer O (bytes b.val) := by
            simp [Party.Member.run, hl]
          rw [this]
          exact spec_bind (S.answer hW hA keyed x y b hI (Or.inr ⟨r, hE⟩) hb) fun r hr => by simpa using hr
        · obtain rfl := lit_of_val k (by norm_num)
          simp only [member.Member.handle_early]; rw [lit_val 12 (by norm_num)]
          exact (S.answered hW hA keyed x y _ b hI hb (by intro h; simp [hk h])).2 r hE
        · obtain rfl := lit_of_val k (by norm_num)
          simp only [member.Member.handle_early]; rw [lit_val 3 (by norm_num)]
          exact R.1 hs
        · obtain rfl := lit_of_val k (by norm_num)
          rw [lit_val 4 (by norm_num)]
          exact R.2.1 me hs
        · obtain rfl := lit_of_val k (by norm_num)
          simp only [member.Member.handle_early]; rw [lit_val 5 (by norm_num)]
          exact R.2.2.1 hs
        · obtain rfl := lit_of_val k (by norm_num)
          simp only [member.Member.handle_early]; rw [lit_val 6 (by norm_num)]
          exact R.2.2.2.1 hs
        · obtain rfl := lit_of_val k (by norm_num)
          rw [lit_val 8 (by norm_num)]
          exact R.2.2.2.2 me hs
        · simp [Unlocked, Undecided, Multiplying, hs] at hu
    | cast =>
      simp only [hv] at hP
      by_cases k9 : kind.val = 9
      · have : t = true := ht.2 (by simp [TakesEarly, Undecided, Multiplying, hP.1, k9])
        subst this; obtain rfl := lit_of_val k9 (by norm_num)
        simp only [if_true, member.Member.handle_early]
        rw [lit_val 9 (by norm_num)]
        exact S.voted hW hA keyed x y r _ b hI hp hv hb
      · exact out (by simp [TakesEarly, Undecided, Multiplying, hP.1, k9]) (by simp [TakesUse, hP.1]) (by rw [handle_running O y _ _ hp, hv]; simp [k9])
    | disclosed =>
      simp only [hv] at hP
      exact out (by simp [TakesEarly, hP, Undecided, Multiplying]) (by simp [TakesUse, hP]) (by rw [handle_running O y _ _ hp, hv])

theorem party_number (b : Bytes) : Party.number b = Rust.number b := by
  induction b <;> simp_all [Party.number, Rust.number, Nat.ofDigits]
theorem take4_eq {α : Type} (l : List α) (a : ℕ) (h : a + 4 ≤ l.length) :
    (l.drop a).take 4 = [l[a], l[a + 1], l[a + 2], l[a + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : n < 4 := by omega
    interval_cases n <;> simp [List.getElem_drop]
theorem take4_bang {α : Type} [Inhabited α] (l : List α) (a : ℕ) (h : a + 4 ≤ l.length) :
    (l.drop a).take 4 = [l[a]!, l[a + 1]!, l[a + 2]!, l[a + 3]!] := by
  rw [take4_eq l a h, getElem!_pos l a (by omega), getElem!_pos l (a + 1) (by omega), getElem!_pos l (a + 2) (by omega),
    getElem!_pos l (a + 3) (by omega)]
theorem u32_le_val (a b c z : U8) (n : U32)
    (h : n.bv = BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv (Array.make 4#usize [a, b, c, z] (by simp)).val))) :
    n.val = Rust.number (bytes [a, b, c, z]) := by
  have ha : ((Array.make 4#usize [a, b, c, z] (by simp)) : Array U8 4#usize).val = [a, b, c, z] := rfl
  have := fromLE_toNat [a, b, c, z]
  simp only [UScalar.val, h, BitVec.toNat_cast, ha]
  exact this
theorem usize_of_u32 (b : U32) : (UScalar.cast .Usize b).val = b.val := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by rcases System.Platform.numBits_eq with h | h <;> omega)
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  have := b.hmax; simp only [UScalarTy.numBits] at this
  exact Nat.mod_eq_of_lt (by omega)
theorem frame_spec (d : Slice U8) (at' : Usize) (h : at'.val < d.val.length) :
    member.frame d at' ⦃ p => let rem := (bytes d.val).drop at'.val
      (rem.length < 9 → p.2.val = 0) ∧ (9 ≤ rem.length → rem.length < 8 + Party.number (Party.cut rem 4 4) → p.2.val = 0) ∧
      (9 ≤ rem.length → 8 + Party.number (Party.cut rem 4 4) ≤ rem.length →
        p.1.val = Party.number (rem.take 4) ∧ p.2.val = Party.number (Party.cut rem 4 4)) ⦄ := by
  unfold member.frame
  have hrem : ((bytes d.val).drop at'.val).length = d.val.length - at'.val := by rw [List.length_drop, bytes_length]
  have hL : d.len.val = d.val.length := by simp
  step as ⟨i1, i1_post, i1_post1⟩
  split
  · rename_i hc
    have hi1 : i1.val < 9 := by scalar_tac
    rw [hrem]
    exact ⟨fun _ => rfl, fun h9 => absurd h9 (by omega), fun h9 => absurd h9 (by omega)⟩
  rename_i hc
  have hi1 : 9 ≤ i1.val := by scalar_tac
  have hge : 9 ≤ d.val.length - at'.val := by omega
  step*
  all_goals
    have rd (k : Usize) (j : ℕ) (z : U8) (hk2 : k.val < d.val.length) (hz : z = d.val[k.val]'hk2) (hk : k.val = j) :
        z = d.val[j]! := by
      rw [hz, ← getElem!_pos d.val k.val hk2, hk]
    have hs4 : ((bytes d.val).drop at'.val).take 4 = bytes [i2, i4, i6, i8] := by
      rw [← bytes_drop, ← bytes_take, take4_bang _ _ (by omega), rd at' _ i2 h i2_post rfl, rd i3 _ i4 (by omega) i4_post i3_post,
        rd i5 _ i6 (by omega) i6_post i5_post, rd i7 _ i8 (by omega) i8_post i7_post]
    have hc4 : Party.cut ((bytes d.val).drop at'.val) 4 4 = bytes [i10, i12, i14, i16] := by
      rw [Party.cut, List.drop_drop, ← bytes_drop, ← bytes_take, take4_bang _ _ (by omega), rd i9 _ i10 (by omega) i10_post i9_post,
        rd i11 _ i12 (by omega) i12_post i11_post, rd i13 _ i14 (by omega) i14_post i13_post,
        rd i15 _ i16 (by omega) i16_post i15_post]
    have hn := u32_le_val _ _ _ _ _ number_post
    have hn' := u32_le_val _ _ _ _ _ i17_post
    have hlen : len.val = i17.val := by rw [len_post]; exact usize_of_u32 i17
    rw [hrem, hs4, hc4, party_number, party_number, ← hn, ← hn', ← hlen]
  · rename_i hd
    have : i20.val < len.val := by scalar_tac
    exact ⟨fun h9 => absurd h9 (by omega), fun _ _ => rfl, fun _ h8 => absurd h8 (by omega)⟩
  · rename_i hd
    have : len.val ≤ i20.val := by scalar_tac
    exact ⟨fun h9 => absurd h9 (by omega), fun _ h8 => absurd h8 (by omega), fun _ _ => ⟨rfl, rfl⟩⟩

section Frames
variable (O : Party.Oracles) (me : Option Party.Identity)
theorem frames_fuel : ∀ (n m : ℕ) (y : Party.Member) (last : Except Party.Abort Bytes) (b : Bytes), b.length ≤ n → b.length ≤ m →
    y.frames O H E Ends me n last b = y.frames O H E Ends me m last b := by
  intro n
  induction n with
  | zero => intro m y last b hn _; obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega); cases m <;> rfl
  | succ n ih =>
    intro m y last b hn hm
    cases b with
    | nil => cases m <;> rfl
    | cons a t =>
      cases m with
      | zero => simp at hm
      | succ m =>
        simp only [Party.Member.frames]
        split_ifs with h1 h2 h3 h4 <;> try rfl
        · rw [ih m y last _ (by simp at hn ⊢; omega) (by simp at hm ⊢; omega)]
        · split
          · rename_i reply y' _
            rw [ih m _ _ _ (by simp at hn ⊢; omega) (by simp at hm ⊢; omega)]
          · rfl
end Frames

theorem joined_congr {x x' : member.Member} {y y' : Party.Member} (hs : x'.shape = x.shape) (hb : y'.batch = y.batch)
    (hm : y'.me = y.me) (ht : y'.task = y.task) (h : Joined x y) : Joined x' y' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hs ▸ hb ▸ h1, hb ▸ h2, hb ▸ hm ▸ h3, hb ▸ ht ▸ h4, hb ▸ ht ▸ h5, hb ▸ ht ▸ h6, hb ▸ ht ▸ h7⟩
theorem links_congr {l : links.Links} {y y' : Party.Member} {r : Party.Run} {p : Bool} (hm : y'.me = y.me)
    (hb : y'.batch = y.batch) (hs : y'.seed = y.seed) (h : LinksIs O l y r p) : LinksIs O l y' r p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨hm ▸ h1, h2, hb ▸ h3, h4, hb ▸ h5, hm ▸ h6, h7, hb ▸ hm ▸ h8, ?_, ?_⟩
  · rw [h9]; simp [Party.Member.made, hm, hb, hs]
  · intro hp; rw [h10 hp]; simp [Party.Member.made, hm, hb, hs]
/-- The counts, the flag of the last frame, the hedge, the approval and the stored share change, and nothing else. -/
theorem phase_congr {keyed : Bool} {x : member.Member} {y : Party.Member} (s : U32) (v : Bool) (n : ℕ) (c hg ap st ce) (c' ap' st')
    (h : Phase O keyed x y) :
    Phase O keyed { x with seen := s, last := v, calls := c, hedge := hg, approved := ap, stored := st, certificate := ce }
      { y with seen := n, last := v, calls := c', approved := ap', stored := st' } := by
  unfold Phase at h ⊢
  dsimp only at h ⊢
  cases hp : y.phase with
  | hello seed => rw [hp] at h; exact h
  | dealt header own got =>
    rw [hp] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, joined_congr (x := x) (y := y) rfl rfl rfl rfl h2, h3⟩
  | objected own got missing failed test =>
    rw [hp] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, joined_congr (x := x) (y := y) rfl rfl rfl rfl h2, h3⟩
  | running r =>
    rw [hp] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨joined_congr (x := x) (y := y) rfl rfl rfl rfl h1, h2, ?_⟩
    cases hv : r.vote <;> rw [hv] at h3
    · cases hl : r.locked
      swap
      · simp only [hl, if_true] at h3 ⊢
        exact ⟨links_congr (y := y) rfl rfl rfl h3.1, h3.2⟩
      · simp only [hl, Bool.false_eq_true, if_false] at h3 ⊢
        refine ⟨h3.1, ?_, h3.2.2⟩
        have hB := h3.2.1
        unfold Before at hB ⊢
        obtain ⟨hb1, hb2⟩ := hB
        refine ⟨hb1, ?_⟩
        dsimp only
        cases hs : x.stage <;> rw [hs] at hb2 <;> (try exact hb2)
        all_goals (obtain ⟨hl, hr⟩ := hb2; exact ⟨links_congr (y := y) rfl rfl rfl hl, hr⟩)
    · exact ⟨h3.1, h3.2.1, links_congr (y := y) rfl rfl rfl h3.2.2⟩
    · exact h3
theorem inv_update {keyed : Bool} {x : member.Member} {y : Party.Member} (h : Inv O keyed x y) (s : U32) (v : Bool) (n : ℕ)
    (hs : s.val = n) : Inv O keyed { x with seen := s, last := v } { y with seen := n, last := v } :=
  ⟨{ h.1 with seen := hs, last := rfl }, phase_congr s v n _ _ _ _ _ _ _ _ h.2⟩
theorem caller_eq {x x' : member.Member} (h : x'.hedge = x.hedge) (me : Option task.Identity) :
    me.map (caller x') = me.map (caller x) := by
  have : caller x' = caller x := by funext m; unfold caller; rw [h]
  rw [this]

theorem bytes_slice (d : List U8) (a n : ℕ) : bytes (d.slice (a + 8) (a + 8 + n)) = Party.cut ((bytes d).drop a) 8 n := by
  simp only [List.slice, Party.cut, ← bytes_drop, ← bytes_take, List.drop_drop, Nat.add_sub_cancel_left, add_comm 8 a]
theorem bytes_slice9 (d : List U8) (a n : ℕ) : bytes (d.slice (a + 9) (a + 8 + n)) = (Party.cut ((bytes d).drop a) 8 n).tail := by
  simp only [List.slice, Party.cut, ← bytes_drop, ← bytes_take, List.drop_drop]
  rw [show a + 8 + n - (a + 9) = n - 1 by omega, show a + 9 = (a + 8) + 1 by omega,
    ← List.tail_drop]
  generalize List.drop (a + 8) d = l
  cases l <;> cases n <;> simp [bytes]
theorem number_cut4 (b : Bytes) : Party.number (Party.cut b 4 4) < 2 ^ 32 := by
  rw [party_number]
  calc _ < 256 ^ (Party.cut b 4 4).length := number_lt _
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by simp [Party.cut])
    _ = 2 ^ 32 := by norm_num
theorem number_take4 (b : Bytes) : Party.number (b.take 4) < 2 ^ 32 := by simpa [Party.cut] using number_cut4 (0 :: 0 :: 0 :: 0 :: b)
theorem head_cut (d : List U8) (a n : ℕ) (hn : 0 < n) (h : a + 8 < d.length) :
    (List.headD (Party.cut ((bytes d).drop a) 8 n) 0).val = d[a + 8].val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Party.cut, List.drop_drop, ← bytes_drop, List.drop_eq_getElem_cons h]; rfl
theorem max_u32_val : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
  simp [core.num.U32.MAX, U32.rMax]
theorem max_sub_one : (core.num.U32.MAX - 1#u32) ⦃ i => i.val = 2 ^ 32 - 2 ⦄ := by
  have := max_u32_val
  step as ⟨i, hi⟩ <;> simp_all
end Refine.Gyre
