import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! The clerk of desk.rs and its model. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Impl.Tok.Cl Engine Tok.Ind

def stg : Stage → U8
  | .idle => 0#u8 | .pass => 1#u8 | .list => 3#u8 | .barring => 4#u8 | .peek => 5#u8 | .take => 6#u8 | .unbar => 7#u8
  | .barred => 8#u8 | .release => 9#u8

/-- What lasts from one action to the next. -/
structure Same (k : desk.Clerk) (c : Clerk) : Prop where
  op : k.op = c.op
  started : k.started = c.started
  began : k.began.val = c.began
  holds : k.holds = c.holds
  version : k.version.val = c.version

theorem shown_swap (r o n) : Ind.shown (.Swap r o n) = .Swap r (if r = 2#u8 then .new _ else o) (if r = 2#u8 then .new _ else n) := by
  simp only [Ind.shown, redact]; split <;> rfl

theorem shown_counts (a) : counts (Ind.shown a) = counts a := by
  cases a <;> first | rfl | (rw [shown_swap]; rfl)

theorem plan_eq {k : desk.Clerk} {c : Clerk} (h : Same k c) (a : Action) {d d' : Bool} (hd : counts a → d' = d) {now : U64}
    (b : c.began < 2 ^ 63) (n : now.val < 2 ^ 63) : ∃ l : U64, l.val = (c.plan (Ind.shown a) d' now.val).last ∧
    desk.plan k a d now = .ok { k with last := l, stage := if inward a then 2#u8 else stg (c.plan (Ind.shown a) d' now.val).stage } := by
  have e : (if k.op = 1#u8 then .ok 3600#u64 else .ok 300#u64 : Result U64) = .ok (if k.op = 1#u8 then 3600#u64 else 300#u64) := by
    split <;> rfl
  have s₁ := sat k.began (if k.op = 1#u8 then 3600#u64 else 300#u64)
  have s₂ := sat now 300#u64
  have v : (if k.op = 1#u8 then 3600#u64 else 300#u64).val = if c.op = 1#u8 then 3600 else 300 := by rw [h.op]; split <;> rfl
  have w : (300#u64).val = 300 := rfl
  have lt : (if c.op = 1#u8 then 3600 else 300) ≤ 3600 := by split <;> omega
  rw [v, h.began] at s₁
  unfold desk.plan
  simp only [nums, recs, e, lift, bind_tc_ok]
  generalize core.num.U64.saturating_add k.began _ = x at *
  generalize core.num.U64.saturating_add now _ = y at *
  refine ⟨if counts a ∧ d = false ∧ y < x then y else x, ?_, ?_⟩
  · simp only [Clerk.plan, shown_counts]
    by_cases p : counts a
    · rw [hd p]; cases d <;> simp [p]
      · split <;> omega
      · omega
    · simp [p]; omega
  · have e₁ : desk.swaps a 3#u8 = .ok (counts a) := by cases a <;> rfl
    have e₂ : (if counts a then if d then .ok x else if y < x then .ok y else .ok x else .ok x : Result U64) =
        .ok (if counts a ∧ d = false ∧ y < x then y else x) := by cases counts a <;> cases d <;> simp; split <;> rfl
    rw [e₁, bind_tc_ok, e₂, bind_tc_ok]
    generalize (if counts a ∧ d = false ∧ y < x then y else x) = z
    clear e e₁ e₂ s₁ s₂ v w lt hd b n
    cases a <;> (try rw [shown_swap]) <;>
      simp [desk.swaps, desk.ends, desk.lists, desk.outer, counts, inward, Clerk.plan, Ind.shown, redact, h.holds, h.op, stg]
    all_goals (repeat' split) <;> simp_all

/-- The step that desk.rs emits at a stage. -/
noncomputable def ioOf (c : accept.Config) (k : desk.Clerk) (a : Action) : Stage → desk.Io
  | .idle | .pass => match a with
    | .Read r => .Read (nm c r k.shelf) k.last
    | .Swap r o n => .Swap (nm c r k.shelf) k.last o n
    | .Get u n => .Get u n k.last
    | .Post u f b n => .Post u f b n k.last
    | .Header v => .Header v | .Count n => .Count n | .Fail e => .Fail e
    | _ => .Fail .Malformed
  | .list => .File
  | .peek => .Read (nm c 4#u8 0#u8) k.last
  | .take => .Swap (nm c 4#u8 0#u8) k.last k.lease (lt (k.version.val + 1) (k.began.val + 3900))
  | .release => .Put (nm c 4#u8 0#u8) k.last (lt (k.version.val + 2) 0)
  | .barred => .Read (nm c 5#u8 0#u8) k.last
  | .unbar => .Put (nm c 5#u8 0#u8) k.last (.new _)
  | .barring => .Put (nm c 5#u8 0#u8) k.last (.from [1#u8] (by scalar_tac))

variable {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E)

theorem emit_eq (d : desk.Desk K St) {s : Stage} (e : d.clerk.stage = stg s) (h : Sound d.client.config)
    (b : d.clerk.began.val < 2 ^ 63) (v : d.clerk.version.val < 2 ^ 63 + 64) : desk.emit I d =
    .ok (ioOf d.client.config d.clerk d.todo s, { d with todo := if s = .idle ∨ s = .pass then .List else d.todo }) := by
  have n := fun r s => (name_eq h r s).1
  have p (a) : desk.pass d.client.config d.clerk a = .ok (ioOf d.client.config d.clerk a .pass) := by
    cases a <;> simp [desk.pass, ioOf, n]
  unfold desk.emit desk.own
  simp only [nums, e]
  cases s <;> simp [stg, p, n, core.mem.replace, uncurry]
  case idle => rfl
  case list => rfl
  case take =>
    obtain ⟨_, c, rfl⟩ := WP.spec_imp_exists (clone8 d.clerk.lease)
    obtain ⟨x, a, ax⟩ := WP.spec_imp_exists (show (3600#u64 + 300#u64 : Result U64) ⦃ r => r.val = 3900 ⦄ by step*)
    obtain ⟨y, a', ay⟩ := WP.spec_imp_exists (show (d.clerk.version + 1#u64 : Result U64) ⦃ r => r.val = d.clerk.version.val + 1 ⦄ by step*)
    have s := sat d.clerk.began x
    rw [ax, min_eq_left (by omega)] at s
    simp [a, a', c, lift, (lease_text_eq _ _).1, ioOf, ay, s]
  case release =>
    obtain ⟨y, a', ay⟩ := WP.spec_imp_exists (show (d.clerk.version + 2#u64 : Result U64) ⦃ r => r.val = d.clerk.version.val + 2 ⦄ by step*)
    simp [a', (lease_text_eq _ _).1, ioOf, ay]
  case barring =>
    obtain ⟨y, a, ay⟩ := WP.spec_imp_exists (show alloc.vec.from_elem core.clone.CloneU8 1#u8 1#usize ⦃ r => r.val = [1#u8] ⦄ by step*; assumption)
    simp only [a, bind_tc_ok, ioOf]
    congr; exact alloc.vec.Vec.ext _ _ (by simpa using ay)
  all_goals rfl

theorem emit_work (d : desk.Desk K St) (e : d.clerk.stage = 2#u8) (a : inward d.todo) : val (desk.emit I d) =
    ((val (engine.coins I d.client d.todo)).join).map fun n => (.Coins n, d) := by
  unfold desk.emit desk.wanted
  simp only [nums, e]
  simp only [show ¬ (2#u8 = 0#u8) by decide, show ¬ (2#u8 = 1#u8) by decide, if_false, if_true, Impl.Tok.Engine.val_bind]
  generalize d.todo = x at a
  cases x <;> simp [inward, engine.coins, Impl.Tok.Engine.val_ok] at a ⊢
  cases d.client.engine.key <;> simp [Impl.Tok.Engine.val_ok, Impl.Tok.Engine.val_bind]
  cases val (I.blind_coins _) <;> simp [Impl.Tok.Engine.val_ok]

theorem seen_ioOf {cfg k a} {c : Clerk} (now : U64) (h : Sound cfg) (t : c.todo = Ind.shown a) (la : k.last.val = c.last)
    (w : c.stage = .idle ∨ c.stage = .pass → inward a = false ∧ a ≠ .List) :
    seen now (ioOf cfg k a c.stage) = c.emit now := by
  have n := fun r s => (name_eq h r s).2
  unfold Clerk.emit
  rw [t]
  generalize c.stage = s at w
  cases s
  case idle | pass => cases a <;> (try rw [shown_swap]) <;> simp [passed, inward, la, ioOf, seen, Ind.shown, redact, ← vV_eq, n, nameB] at w ⊢
  case list => rfl
  all_goals simp [ioOf, seen, ← vV_eq, n, nameB]

theorem admit_spec {cfg : accept.Config} (h : Sound cfg) (k : desk.Clerk) (f : Slice U8) (now : U64) :
    let x := ((bv f).headD 0).toNat
    let P := cfg.period.val
    if k.started ∧ k.op ≠ 0#u8 ∨ k.op = 1#u8 ∧ ¬ (3600 ≤ now.val % P ∧ now.val % P < P - 7200) ∨ k.op = 3#u8 ∧ ¬ (f.length = 1 ∧ x < 3)
    then desk.admit cfg k f now = .ok (false, k) else
    ∃ s : U8, s.val = (if k.op = 3#u8 then x else (now.val / P + if k.op = 1#u8 then 1 else 0) % 3) ∧
      desk.admit cfg k f now = .ok (true, { k with started := true, shelf := s, began := now }) := by
  intro x P
  obtain ⟨du, e₁, p₁⟩ := WP.spec_imp_exists (due_spec h.period.1 now)
  obtain ⟨sh, e₂, p₂⟩ := WP.spec_imp_exists (shelf_spec cfg k.op now (by have := h.period; omega))
  simp only [P, ← p₁]
  obtain ⟨op, st, _⟩ := k
  unfold desk.admit
  simp only [recs, e₁, e₂, bind_tc_ok] at p₂ ⊢
  by_cases l : f.length = 1
  · obtain ⟨y, e₃, p₃⟩ := WP.spec_imp_exists (show Slice.index_usize f 0#usize ⦃ r => r.val = x ⦄ by
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 l
      step as ⟨r, hr⟩; simp [x, bv, bytesV, hz] at hr ⊢; rw [hr])
    rw [if_pos (show f.len = 1#usize by scalar_tac)]
    simp only [e₃, bind_tc_ok, ← p₃, l]
    by_cases o : op = 3#u8 <;> by_cases o' : op = 1#u8 <;> by_cases o'' : op = 0#u8 <;> by_cases q : y.val < 3 <;>
      cases st <;> cases du <;> simp_all [uncurry]
  · rw [if_neg (show ¬ f.len = 1#usize by scalar_tac)]
    by_cases o : op = 3#u8 <;> by_cases o' : op = 1#u8 <;> by_cases o'' : op = 0#u8 <;>
      cases st <;> cases du <;> simp_all [uncurry]

end Sylvanite.Tok.Desk
