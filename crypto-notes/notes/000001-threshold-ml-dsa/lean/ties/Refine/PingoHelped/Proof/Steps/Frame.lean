import Refine.Pingo.Proof.Steps.Frame
import Refine.PingoHelped.Proof.Steps.Base
/-! # The frame of a step of a block, and loops over attempts -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
variable {Γ : Family} {σ τ ζ γ : Type}

variable [glaze_helped.Ext] [Loose] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live}

/-- What a step of block b leaves: its reply with a new state of the block, or its refusal with the block used up. -/
def Left' (K : Signer Γ) (O : Outside) (p : glaze_helped.session.Pool) (pool : glaze_helped.session.Rooted) (ready : glaze_helped.session.Ready) (x : Pool) (tr : Bytes) (b : ℕ)
    (r : core.result.Result (alloc.vec.Vec U8) Abort × glaze_helped.session.Pool) : Except Abort ((Bytes × Block) × Bytes) → Prop
  | .ok v => ∃ out u w, r = (.Ok out, { p with stage := .Ready { pool with blocks := w } ready }) ∧ bytes out.val = v.1.1 ∧
      w.val = pool.blocks.val.set b u ∧ BlockIs K O x.pid tr b u v.1.2
  | .error e => r = (.Err e, { p with stage := .Ready pool ready })

theorem block_frame (c : Ctx key K O live) {p : glaze_helped.session.Pool} {pool ready x tr m} (hk : p.key.val = key) (hl : IsLayout K p.layout)
    (hs : StageIs K O live (.Ready pool ready) (.ready x tr m)) (req : Slice U8) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × glaze_helped.session.Block) Abort × glaze_helped.session.Rooted × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × glaze_helped.session.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q ready }))
    (used : ∀ b s, (f x tr m b .used s).run = some (.error .Refused))
    (go : ∀ (b : Usize) u q r s, b.val < K.blocks → Left r s → BlockIs K O x.pid tr b.val u x.blocks[b.val]! → bytes q.pid.val = x.pid →
      q.blocks.length = K.blocks → Runs (k (.Ok (b, u), q, r)) (f x tr m b.val x.blocks[b.val]! s).run (Left' K O p q ready x tr b.val)) :
    Runs (wire.Reader.new req >>= fun r => glaze_helped.session.take pool r >>= k) (blocking f (bytes req.val) (.ready x tr m))
      (Gave (Stands K O live key)) := by
  obtain ⟨hr, ht, hm⟩ := hs
  have nb : x.blocks.length = K.blocks := hr.2.2.2.2.2.1
  refine Runs.step (spec_mono (reader_new_spec req) fun r ⟨_, h0⟩ => Runs.step (spec_mono (take_block c hr h0) ?_))
  rintro ⟨y, q, r'⟩ ⟨-, h⟩
  simp only [Refine.Pingo.blocking, nb]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hl, hr, ht, hm⟩
  obtain ⟨b, u, rfl, hb, l, hu, hq, e1, -, e3, ha⟩ := h
  rw [← hb] at h2 ⊢
  have lst : ∀ w y, Listing K { q with blocks := w } { x with blocks := y } ready.roots m := fun w y =>
    ⟨hm.1, hm.2.1, fun a => ⟨by have := (hm.2.2 a).1; unfold KappaIs at this ⊢; dsimp only; rw [e3]; exact this, (hm.2.2 a).2⟩⟩
  have run := go b u q r' _ (by omega) l hu (e1 ▸ hr.1) hq.2.2.2.2.1
  by_cases hx : x.blocks[b.val]! = .used
  · rw [hx, used] at run ⊢
    exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  rcases hy : (f x tr m b.val x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => by cases e; exact ⟨rfl, hk, hl, hq, ht, lst q.blocks _⟩
  · refine spec_mono run ?_
    rintro _ ⟨out, u', w, rfl, e, hw, hu'⟩
    exact ⟨e, hk, hl, hq.put (by omega) u' _ hu' (.inr (ha hx)) w hw, ht, lst w _⟩

set_option linter.unusedSectionVars false in
/-- A stage that is not ready refuses and stays. -/
theorem unready {p : glaze_helped.session.Pool} {s} (h : Stands K O live key p s) (hp : ∀ a b, p.stage ≠ .Ready a b) (f req) :
    Runs (ok (.Err .Refused, p)) (blocking f req s) (Gave (Stands K O live key)) := by
  have := h.2.2
  cases s <;> first | exact Runs.ok ⟨rfl, h⟩ | skip
  cases e : p.stage <;> rw [e] at this <;> first | exact this.elim | exact (hp _ _ e).elim

end Refine.PingoHelped
