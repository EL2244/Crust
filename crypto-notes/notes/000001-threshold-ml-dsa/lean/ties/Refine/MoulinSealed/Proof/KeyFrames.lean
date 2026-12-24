import Refine.MoulinSealed.Proof.Cut
/-! # What the steps of key generation and resharing leave of the channel -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable [X : moulin_majority.Ext]

omit X in
theorem back_ne {T : Type} {res} {x : T}
    (e : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) res =
    ok (.Ok x)) : False := by
  cases res with
  | Ok z => cases z
  | Err a => rw [go_back] at e; cases Result.ok_injective e
/-- The channels agree but for the session keys. -/
def Near (c c' : channel.Channel) : Prop := c' = { c with session_keys := c'.session_keys }
def Kept (p p' : keygen.KeyGen) : Prop := Near p.ch p'.ch ∧ p'.task = p.task
def Held (p p' : reshare.Reshare) : Prop := Near p.ch p'.ch ∧ p'.task = p.task
/-- The channels agree but for the keys. -/
def Rekeyed (c c' : channel.Channel) : Prop := c' = { c with pair_keys := c'.pair_keys, session_keys := c'.session_keys }
theorem finish_of {g ch t l r c} (e : pairs.Greeting.finish g ch t l = ok (r, c)) : Rekeyed ch c ∧ r = .Ok () := by
  unfold pairs.Greeting.finish at e
  iterate 6 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨c₁, e₁, e⟩ := e
  replace e := of_bind e; obtain ⟨c₂, e₂, e⟩ := e
  cases Result.ok_injective e
  have h : Rekeyed ch c₁ := by
    refine of_loop (fun x : _ × channel.Channel => Rekeyed ch x.2) (Rekeyed ch) (fun ⟨it, a⟩ c ha e => ?_) (by exact rfl) e₁
    unfold pairs.Greeting.finish_loop.body at e
    replace e := of_bind e; obtain ⟨⟨_ | n, _⟩, -, e⟩ := e
    · cases Result.ok_injective e; exact ha
    iterate 5 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨b, eb, e⟩ := e
    cases Result.ok_injective e
    clear e
    have e := eb
    unfold pairs.Greeting.pair at e
    repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    all_goals cases Result.ok_injective e; dsimp only at ha ⊢; rw [Rekeyed, ha]
  exact ⟨by rw [Rekeyed, derive_of e₂, h], rfl⟩
theorem read_kept {p p' : keygen.KeyGen} {n l r} (e : keygen.KeyGen.read p n l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.read at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem program_kept {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.impl.program p l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.impl.program at e
  replace e := of_bind e; obtain ⟨_, -, e⟩ := e
  split at e
  · iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    split at e
    · replace e := of_bind e; obtain ⟨⟨_, q⟩, eq, e⟩ := e
      have h := read_kept eq
      repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      all_goals cases Result.ok_injective e; exact h
    · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
      cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, q⟩, eq, e⟩ := e
    have h := read_kept eq
    repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    all_goals cases Result.ok_injective e; exact h
theorem keep_kept {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.keep p l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.keep at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem share_kept {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.share p l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.share at e
  simp only [core.option.Option.take, uncurry_apply_pair] at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem share_name {p p' : keygen.KeyGen} {l x} (e : keygen.KeyGen.share p l = ok (.Ok x, p')) : x.public.name = p.ch.view := by
  unfold keygen.KeyGen.share at e
  simp only [core.option.Option.take, uncurry_apply_pair] at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, _, e⟩ := e)
  all_goals cases Result.ok_injective e
  all_goals first | rfl | exact (back_ne ‹_›).elim
theorem check_kept {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.check p l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.check at e
  simp only [erase_eq, bind_tc_ok] at e
  iterate 3 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  split at e
  · split at e
    · repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      cases Result.ok_injective e; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem image_kept {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.open_image p l = ok (r, p')) : Kept p p' := by
  unfold keygen.KeyGen.open_image at e
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  split at e
  · iterate 4 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨⟨c, v⟩, ec, e⟩ := e
    obtain rfl : c = p.ch := by
      refine of_loop (fun _ => True) (fun r : channel.Channel × _ => r.1 = p.ch) (fun ⟨it, a⟩ c _ e => ?_) trivial ec
      unfold keygen.KeyGen.open_image_loop.body at e
      replace e := of_bind e; obtain ⟨⟨_ | n, _⟩, -, e⟩ := e
      · cases Result.ok_injective e; rfl
      repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      cases Result.ok_injective e; trivial
    repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem dealt_held {p p' : reshare.Reshare} {l r} (e : reshare.Reshare.dealt p l = ok (r, p')) : Held p p' := by
  unfold reshare.Reshare.dealt at e
  simp only [erase_eq, bind_tc_ok] at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem sum_held {p p' : reshare.Reshare} {r} (e : reshare.Reshare.sum p = ok (r, p')) : Held p p' := by
  unfold reshare.Reshare.sum at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem coin_held {p p' : reshare.Reshare} {l r} (e : reshare.Reshare.coin p l = ok (r, p')) : Held p p' := by
  unfold reshare.Reshare.coin at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨rfl, rfl⟩
theorem deal_rekeyed {p p' : reshare.Reshare} {l r} (e : reshare.Reshare.deal p l = ok (r, p')) : Rekeyed p.ch p'.ch ∧ p'.task = p.task := by
  unfold reshare.Reshare.deal at e
  replace e := of_bind e; obtain ⟨_, -, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨_, c⟩, ec, e⟩ := e
  have h := (finish_of ec).1
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; exact ⟨h, rfl⟩
end Refine.MoulinSealed
