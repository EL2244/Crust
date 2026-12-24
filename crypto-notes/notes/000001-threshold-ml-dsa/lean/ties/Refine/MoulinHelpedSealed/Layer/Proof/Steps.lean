import Refine.MoulinHelpedSealed.Layer.Proof.Narrow
/-! # What each step of a batch leaves in place, read from the values that it returns -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {P : Type} {I : prepare.Program P} {p p' : prepare.Prepare P}
  {L H : List (Party G)} {ch ch' : channel.Channel}

/-- The two channels have one seating, one pair of hashes and one round. -/
def Same (c c' : channel.Channel) : Prop :=
  c'.group = c.group ∧ c'.me = c.me ∧ c'.pair_keys = c.pair_keys ∧ c'.view = c.view ∧ c'.session = c.session ∧ c'.round = c.round
theorem Same.trans {a b c} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1, k.2.2.2.2.2.trans h.2.2.2.2.2⟩
theorem Same.rfl' (c) : Same c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
variable [X : moulin_majority.Ext]
theorem sent_same {m v} (e : ch.send m = ok (v, ch')) : Same ch ch' := by rw [send_of e]; exact .rfl' _
theorem draw_of (e : prepare.Prepare.draw_seeds I p = ok p') : p' = { p with early := { p.early with seeds := p'.early.seeds }, late := p'.late, draw := p'.draw } := by
  unfold prepare.Prepare.draw_seeds at e
  simp only [take_secret, secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair] at e
  repeat (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  cases Result.ok_injective e; rfl
/-- The end of land: the seeds are drawn if a draw waits. -/
def landed (I : prepare.Program P) (l : wire.Landed) (p : prepare.Prepare P) : Result (Outcome wire.Landed × prepare.Prepare P) :=
  if (show Octets from p.draw).val = [] then ok (.Ok l, p) else do let q ← prepare.Prepare.draw_seeds I p; ok (.Ok l, q)
theorem landed_of {l r} {c : Prop} {d : Decidable c} 
    (e : (@ite (Result (Outcome wire.Landed × _)) c d (ok (.Ok l, p)) do let q ← prepare.Prepare.draw_seeds I p; ok (.Ok l, q)) = ok (r, p')) :
    r = .Ok l ∧ p'.stage = p.stage ∧ p'.early.ch = p.early.ch := by
  split at e
  · cases Result.ok_injective e; exact ⟨rfl, rfl, rfl⟩
  · replace e := of_bind e; obtain ⟨q, eq, e⟩ := e
    cases Result.ok_injective e; rw [draw_of eq]; exact ⟨rfl, rfl, rfl⟩
theorem land_of {y r} (e : prepare.Prepare.land I p y = ok (r, p')) : ∃ r₀ c,
    (if p.early.ch.round = 1#usize then p.early.ch.open p.early.task y else p.early.ch.take y) = ok (r₀, c) ∧ p'.stage = p.stage ∧
      Same c p'.early.ch ∧ ∀ l, r = .Ok l → r₀ = .Ok l ∧ (c.round = 2#usize → ∃ c₁, c.derive_session_keys = ok c₁ ∧
        landed I l { p with early := { p.early with ch := c₁, dithers := { p.early.dithers with session := c₁.session } } } = ok (r, p')) := by
  unfold prepare.Prepare.land at e
  simp only [secret_deref, bind_tc_ok, is_empty_eq, decide_eq_true_eq] at e
  split at e
  all_goals
    rename_i h1
    replace e := of_bind e; obtain ⟨⟨r₀, c⟩, e₀, e⟩ := e
    refine ⟨r₀, c, by simp only [h1, if_true, if_false]; exact e₀, ?_⟩
    rcases r₀ with l | a <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair] at e
    swap
    · cases Result.ok_injective e; exact ⟨rfl, .rfl' _, nofun⟩
    iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    split at e
    · replace e := of_bind e; obtain ⟨c₁, e₁, e⟩ := e
      obtain ⟨rfl, a, d⟩ := landed_of e
      exact ⟨a, by rw [d, derive_of e₁]; exact .rfl' _, fun _ u => by cases u; exact ⟨rfl, fun _ => ⟨c₁, e₁, e⟩⟩⟩
    rename_i n2
    split at e
    · (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      obtain ⟨rfl, a, d⟩ := landed_of e
      exact ⟨a, d ▸ .rfl' _, fun _ u => by cases u; exact ⟨rfl, fun u => (n2 u).elim⟩⟩
    split at e
    · replace e := of_bind e; obtain ⟨_ | au, -, e⟩ := e
      · cases Result.ok_injective e; exact ⟨rfl, .rfl' _, nofun⟩
      dsimp only at e
      obtain ⟨rfl, a, d⟩ := landed_of e
      exact ⟨a, d ▸ .rfl' _, fun _ u => by cases u; exact ⟨rfl, fun u => (n2 u).elim⟩⟩
    · obtain ⟨rfl, a, d⟩ := landed_of e
      exact ⟨a, d ▸ .rfl' _, fun _ u => by cases u; exact ⟨rfl, fun u => (n2 u).elim⟩⟩
theorem land_stage {y r} (e : prepare.Prepare.land I p y = ok (r, p')) : p'.stage = p.stage := by
  obtain ⟨_, _, -, h, -⟩ := land_of e; exact h
theorem early_send {m v} (e : prepare.Prepare.send I p m = ok (v, p')) :
    Same p.early.ch p'.early.ch ∧ p'.stage = p.stage ∧ p'.early.seeds = p.early.seeds ∧ p'.draw = p.draw ∧
      (p.early.ch.round = 2#usize → p.early.task.sealed = true → ∃ (u : List Octets) (k w : Octets), p'.early.ch.listed.val = u ++ [p.late, k, w]) := by
  obtain ⟨fields, entries⟩ := m
  have push {v w : alloc.vec.Vec Octets} {x} (e : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
    unfold alloc.vec.Vec.push at e
    dsimp only at e
    split at e
    · cases Result.ok_injective e; simp
    · have := congrArg Result.match e; simp at this
  unfold prepare.Prepare.send at e
  dsimp only at e
  split at e
  · next two =>
    replace e := of_bind e; obtain ⟨⟨b, s, f₁, n₁⟩, e₁, e⟩ := e
    have h₁ : p.early.task.sealed = true → n₁.val = entries.val ++ [p.late] := fun on => by
      simp only [on, if_true, take_secret, bind_tc_ok, uncurry_apply_pair] at e₁
      iterate 2 (replace e₁ := of_bind e₁; obtain ⟨_, -, e₁⟩ := e₁)
      replace e₁ := of_bind e₁; obtain ⟨_, u, e₁⟩ := e₁
      cases Result.ok_injective e₁; exact push u
    simp only [uncurry_apply_pair, Std.lift, secret_new, secret_deref, empty_eq, bind_tc_ok] at e
    iterate 7 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    split at e <;> [skip; (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)]
    all_goals
      replace e := of_bind e; obtain ⟨n₂, u₂, e⟩ := e
      iterate 3 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      replace e := of_bind e; obtain ⟨_, u₄, e⟩ := e
      replace e := of_bind e; obtain ⟨⟨_, c⟩, u, e⟩ := e
      cases Result.ok_injective e
      exact ⟨sent_same u, rfl, rfl, rfl, fun _ on => ⟨entries.val, _, _, by rw [send_of u]; dsimp only; rw [push u₄, push u₂, h₁ on, List.append_assoc, List.append_assoc]; rfl⟩⟩
  · next two =>
    replace e := of_bind e; obtain ⟨⟨_, c⟩, u, e⟩ := e
    cases Result.ok_injective e
    exact ⟨sent_same u, rfl, rfl, rfl, fun u => (two u).elim⟩
theorem commit_of {o z} (e : prepare.Prepare.commit I p o = ok (z, p')) : Same p.early.ch p'.early.ch ∧
    ∃ m n, p.early.ch.group.size = ok n ∧ if p.early.ch.me < n then ∃ r, group.position p.early.ch.group.holders.deref p.early.ch.me = ok r ∧
      if r.val = p.early.ch.group.holders.val.length then z = .Done none m ∧ p'.stage = p.stage else z = .Send m ∧ p'.stage = .Committed o
    else z = .Send m ∧ p'.stage = .Committed o := by
  unfold prepare.Prepare.commit channel.Channel.is_party at e
  simp only [erase_eq, secret_new, Std.lift, bind_tc_ok] at e
  iterate 3 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨m, c⟩, u, e⟩ := e
  obtain rfl := send_of u
  simp only [uncurry_apply_pair, LawfulMonad.bind_assoc, bind_tc_ok, decide_eq_true_eq] at e
  replace e := of_bind e; obtain ⟨n, en, e⟩ := e
  split at e
  · next lt =>
    replace e := of_bind e; obtain ⟨r, er, e⟩ := e
    split at e <;> cases Result.ok_injective e <;> refine ⟨.rfl' _, m, n, en, ?_⟩ <;> rw [if_pos lt] <;> refine ⟨r, er, ?_⟩
    · rw [if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩
    · rw [if_neg (by scalar_tac)]; exact ⟨rfl, rfl⟩
  · next lt => cases Result.ok_injective e; exact ⟨.rfl' _, m, n, en, by rw [if_neg lt]; exact ⟨rfl, rfl⟩⟩
theorem load_of {o v} (e : prepare.Prepare.load I p o = ok (v, p')) :
    ∃ c, p.early.ch.narrow = ok c ∧ Same c p'.early.ch ∧ ∃ a b, p'.stage = .Spread a b := by
  unfold prepare.Prepare.load at e
  replace e := of_bind e; obtain ⟨c, ec, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e
  simp only [uncurry_apply_pair] at e
  iterate 4 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨_, c'⟩, u, e⟩ := e
  cases Result.ok_injective e
  exact ⟨c, ec, sent_same u, _, _, rfl⟩
theorem ready_of {o l r} (e : prepare.Prepare.ready I p o l = ok (r, p')) :
    p'.early = p.early ∧ p'.stage = p.stage ∧ ∀ b, r = .Ok b → p.early.ch.rest = ok b.ch := by
  unfold prepare.Prepare.ready at e
  replace e := of_bind e; obtain ⟨v | a, -, e⟩ := e <;> simp only [go_on, go_off, go_back, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, secret_deref, secret_new] at e
  · iterate 5 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e
    replace e := of_bind e; obtain ⟨c, u, e⟩ := e
    iterate 3 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    cases Result.ok_injective e
    exact ⟨rfl, rfl, fun _ h => by cases h; exact u⟩
  · cases Result.ok_injective e; exact ⟨rfl, rfl, nofun⟩
theorem rest_keeps (e : ch.rest = ok ch') : ch'.view = ch.view ∧ ch'.session = ch.session := by
  unfold channel.Channel.rest at e
  repeat (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem round_of {y r} (e : prepare.Prepare.round I p y = ok (r, p')) : ∃ q, prepare.Prepare.step I p y = ok (r, q) ∧ Same q.early.ch p'.early.ch ∧
    p'.stage = q.stage ∧ (q.stage = .Ended → Over p') ∧ (q.stage ≠ .Ended → p' = q) := by
  unfold prepare.Prepare.round at e
  replace e := of_bind e; obtain ⟨⟨r', q⟩, u, e⟩ := e
  rcases h : q.stage with _ | _ | _ | _ | _ <;>
    simp only [h, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, erase_eq, empty_eq, secret_new] at e <;> cases Result.ok_injective e
  on_goal 5 => exact ⟨q, u, .rfl' _, h.symm, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun n => (n h).elim⟩
  all_goals exact ⟨q, u, .rfl' _, h.symm, fun n => (nomatch h.symm.trans n), fun _ => by rw [← h]⟩
end Refine.HelpedLayer
