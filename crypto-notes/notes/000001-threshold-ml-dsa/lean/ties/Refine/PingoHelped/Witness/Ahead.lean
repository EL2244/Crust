import Refine.PingoHelped.Witness.AheadSigner
import Refine.PingoHelped.Witness.AheadSigns
import Refine.PingoHelped.Proof.Ahead.Steps
/-! # Helpers ahead: the premises can be met, and the calls of a helper reply -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Ahead (Holder Brief)
open glaze_helped.ahead

/-- The premises on a key with a share hold at a signer, and with them those on the calls outside if each queue of the rounding ends within 2^56 turns on all seeds. -/
theorem aheadShared (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : glaze_helped.key.Key) (K : Signer Γ), Proposes ∧ Matrices ∧
    IsKey key K ∧ key.group.val.plan.forms.val = 3 ∧ K.j.val < Γ.row.active ∧ (K.part 0).isSome ∧ (Prompt → ∃ O live, Meets key O live ∧ Brief O live) := by
  let _ := calls
  obtain ⟨key, σ, h₀, s, d, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (2 : Fin 5) true 0 (by norm_num)
    .Triangle nofun sides public₁ (.new _)
  have h := formed_key h₀ rfl 3#u8 (by decide)
  refine ⟨calls, triangle, _, _, proposes, matrices, h, rfl, show 2 < 3 by decide, rfl, fun hq => ?_⟩
  obtain ⟨O, live, m⟩ := own_calls Eng.ownEngine proposes matrices hq hw _ _ _ _ _ _ h s d
  obtain ⟨_, _, l, m⟩ := Ahead.briefly hw _ _ _ _ _ h m
  exact ⟨_, l, m⟩

theorem gave' {x : Result (core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool)} {m y s} {St : pool.Pool → Ahead.Stage → Prop}
    (h : Runs x m (Ahead.Gave St)) (e : m = some (.ok y, s)) : ∃ v p, x = ok (.Ok v, p) ∧ bytes v.val = y ∧ St p s := by
  subst e
  obtain ⟨⟨r, p⟩, e, h1, h2⟩ := spec_imp_exists h
  cases r with
  | Ok v => exact ⟨v, p, e, h1, h2⟩
  | Err _ => exact h1.elim

/-- Under the premises of Refines the calls name, start, engines in each joint round, roots, toss and echo of the code reply in turn at a
helper on some requests, and the last reply is not empty. -/
theorem aheadReplies (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : alloc.sync.Arc glaze_helped.key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key.val K ∧ Meets key.val O live ∧ Brief O live ∧ Γ.row.active ≤ K.j.val ∧ ∃ fresh most, ∀ seed,
      ∃ (r₀ r₁ r₂ r₃ r₄ : Slice U8) (p₀ p₁ p p₂ p₃ p₄ : pool.Pool) (y₀ y₁ y₂ y₃ y₄ : alloc.vec.Vec U8),
        pool.Pool.name key r₀ most fresh = ok (.Ok (p₀, y₀)) ∧ pool.Pool.start p₀ r₁ = ok (.Ok y₁, p₁) ∧
        Relation.ReflTransGen (fun a b => ∃ x y, pool.Pool.engines a x = ok (.Ok y, b)) p₁ p ∧ pool.Pool.roots p r₂ seed = ok (.Ok y₂, p₂) ∧
        pool.Pool.toss p₂ r₃ = ok (.Ok y₃, p₃) ∧ pool.Pool.echo p₃ r₄ = ok (.Ok y₄, p₄) ∧ y₄.val ≠ [] := by
  obtain ⟨X, Γ, key, ⟨K, τ, π, hπ, Z⟩, O, live, hk, hm, hb, off, h⟩ := aheadHelper hw
  obtain ⟨St, a₀, all⟩ := Ahead.refines hw Γ ⟨key⟩ K τ π hπ O live hk hm hb
  refine ⟨X, Γ, ⟨key⟩, K, O, live, hk, hm, hb, Nat.le_of_not_lt off, zeros _, .repeat _ 1#usize, fun seed => ?_⟩
  obtain ⟨r₀, r₁, r₂, r₃, r₄, y₀, y₁, y₂, y₃, y₄, t, s₀, s₁, s, s₂, s₃, len, e₀, e₁, e, e₂, e₃, e₄, ne⟩ := h (bytes seed.val)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at len
  obtain ⟨l₀, l₁, l₂, l₃, l₄⟩ := len
  obtain ⟨x₀, rfl⟩ := slice_of _ l₀; obtain ⟨x₁, rfl⟩ := slice_of _ l₁; obtain ⟨x₂, rfl⟩ := slice_of _ l₂
  obtain ⟨x₃, rfl⟩ := slice_of _ l₃; obtain ⟨x₄, rfl⟩ := slice_of _ l₄
  replace a₀ := a₀ x₀ (.repeat _ 1#usize) (zeros _)
  rw [zeros_bytes] at a₀
  change Runs _ (Holder.opens K key.group.val.plan.forms.val (1, 1, 1) (.replicate 64 0) _).run _ at a₀
  rw [show (Holder.opens K _ _ _ _).run = _ from e₀] at a₀
  obtain ⟨r, c₀, q₀⟩ := spec_imp_exists a₀
  rcases r with ⟨p₀, v₀⟩ | _
  swap
  · exact q₀.elim
  obtain ⟨v₁, p₁, c₁, -, q₁⟩ := gave' ((all Z _ _ q₀.2).1 x₁).1 e₁
  obtain ⟨p, c, q⟩ : ∃ p, Relation.ReflTransGen (fun a b => ∃ x y, pool.Pool.engines a x = ok (.Ok y, b)) p₁ p ∧ St Z p s := by
    clear e₂
    induction e with
    | refl => exact ⟨p₁, .refl, q₁⟩
    | tail _ g ih =>
      obtain ⟨a, c, q⟩ := ih
      obtain ⟨r, y, l, g⟩ := g
      obtain ⟨x, rfl⟩ := slice_of _ l
      obtain ⟨v, b, c', -, q'⟩ := gave' ((all Z _ _ q).1 x).2.1 g
      exact ⟨b, c.tail ⟨x, v, c'⟩, q'⟩
  obtain ⟨v₂, p₂, c₂, -, q₂⟩ := gave' (((all Z _ _ q).1 x₂).2.2.2.2.2.1 seed).1 e₂
  obtain ⟨v₃, p₃, c₃, -, q₃⟩ := gave' ((all Z _ _ q₂).1 x₃).2.2.1 e₃
  obtain ⟨v₄, p₄, c₄, b₄, -⟩ := gave' ((all Z _ _ q₃).1 x₄).2.2.2.1 e₄
  exact ⟨x₀, x₁, x₂, x₃, x₄, p₀, p₁, p, p₂, p₃, p₄, v₀, v₁, v₂, v₃, v₄, c₀, c₁, c, c₂, c₃, c₄, fun e => ne (by rw [← b₄, e]; rfl)⟩

end Refine.PingoHelped.Witness
