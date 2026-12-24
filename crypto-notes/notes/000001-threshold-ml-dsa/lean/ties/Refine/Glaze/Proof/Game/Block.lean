import Refine.Glaze.Proof.Game.Base
/-! # Steps on one block -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G] [Source] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

/-- The answers to the calls of a party. -/
abbrev Ans (O : Outside) (Γ : Setting) (T : Table G) (i : Party G.ρ) :
    (x : (Bytes ⊕ Ora G ⊕ Ora₂ G) ⊕ Ask₂ G) → Two (Hashes₂ G) Ask₂.Ans x → Prop :=
  fun | .inl z, v => v = T z | .inr a, v => Board O Γ i a v
/-- An operation gives r and changes neither secrets nor rounds. -/
def Still (O : Outside) (Γ : Setting) (T : Table G) (i : Party G.ρ) (sent : Party G.ρ → Option Glaze.Game.Four)
    (s : St G) (x : Op G) (r : x.Ans) : Prop :=
  May (fun c v => May (Ans O Γ T i) (adapt i s.1.2.2.pair sent c s.2) (v, s.2)) (Kit.D.operate s.1.1 i x (s.1.2.2, s.3)) (r, s.1.2.2, s.3)
theorem inner_still {run sent x} {s : St G} {y l} (m : May (Still O Γ T i sent s) (control s.1.1 i run x s.1.2.1) (y, l)) :
    May (Ans O Γ T i) (Kit.D.inner i run (sent, x, s.1, s.2) s.3) ((y, (s.1.1, l, s.1.2.2), s.2), s.3) :=
  .map (((y, l), s.1.2.2, s.3), s.2) (.serve_const _ (.serve_const _ m)) rfl
/-- The answers to the calls of a step that leave the drawn values u as they are. -/
abbrev Under (O : Outside) (Γ : Setting) (T : Table G) (i : Party G.ρ) (run : ℕ) (u : Draws.Store (Γ := G) Kit.D) :
    (x : ((Bytes ⊕ Ora G ⊕ Ora₂ G) ⊕ Ask₂ G) ⊕ Inner G) → Steps.Ans G x → Prop
  | .inl y, r => Ans O Γ T i y r
  | .inr y, r => May (Ans O Γ T i) (Kit.D.inner i run y u) (r, u)
theorem step_of {run x} {s : St G} {y s'} (m : May (Under O Γ T i run s.3) (outer i x (s.1, s.2)) (y, s')) :
    May (Ans O Γ T i) (Kit.D.step₂ i run x (s.1, s.2) s.3) ((y, s'), s.3) :=
  .serve_const _ (m.mono fun | .inl _, _, h => .map _ (.call h) rfl | .inr _, _, h => h)
omit [Source]

theorem Staged.congr {p p' : Pool} {id} {r : Round G} {v u b x st} (h : ∀ k < Γ.perBlock,
    p'.coins[b * Γ.perBlock + k]! = p.coins[b * Γ.perBlock + k]! ∧ p'.fixed[b * Γ.perBlock + k]! = p.fixed[b * Γ.perBlock + k]!)
    (g : Staged O Γ p id r v u κ b x st) : Staged O Γ p' id r v u κ b x st := by
  have k : Kept O Γ p id r u κ b → Kept O Γ p' id r u κ b := fun e k hk => by
    have := e k hk
    dsimp only at this ⊢
    rwa [(h k hk).1, (h k hk).2]
  cases x <;> cases st <;> first | exact g | exact k g | exact ⟨k g.1, g.2⟩

/-- Block b has left the stages before Prove, in the code and in the ledger l. -/
theorem Holds.spent {p : Pool} {s : St G} {id h r} (H : Holds O Γ κ i p s id h r) (g : PoolGood O Γ κ ρ p) {b} (hb : b < p.blocks)
    {x : Block} (hx : ¬ (x matches .fresh | .committed .. | .bound ..)) (p' : Pool) (hp : p' = (p.put b x).wipe Γ b ∨ p' = p.put b x)
    {l : Ledger G} {h' : Glaze.Game.Held G} (hl : l.pools id = some h') (e : h'.set = h.set ∧ h'.blocks = h.blocks ∧ h'.tag = h.tag)
    (ho : ∀ b' ≠ b, h'.stage b' = h.stage b') (hs : Staged O Γ p id r s.1.2.2 s.3 κ b x (h'.stage b)) :
    Holds O Γ κ i p' ⟨(s.1.1, l, s.1.2.2), s.2, s.3⟩ id h' r := by
  have st : p'.state = p.state.set b x := by rcases hp with rfl | rfl <;> rfl
  have same : p'.state[b]! = x := by rw [st]; exact History.put_same p (g.each.2.2 ▸ hb)
  have other : ∀ b' ≠ b, p'.state[b']! = p.state[b']! := fun b' n => by rw [st]; exact History.put_other p n.symm
  have link : Linked p' r p.link := by
    have := H.link
    rcases hp with rfl | rfl <;> (revert this; cases p.link <;> exact fun a => a)
  obtain ⟨seeds, b1, b2⟩ := H.binds
  have keep : ∀ b' ≠ b, p'.seeds[b']! = p.seeds[b']! ∧ ∀ k < Γ.perBlock,
      p'.coins[b' * Γ.perBlock + k]! = p.coins[b' * Γ.perBlock + k]! ∧ p'.fixed[b' * Γ.perBlock + k]! = p.fixed[b' * Γ.perBlock + k]! := by
    intro b' n
    rcases hp with rfl | rfl
    · exact ⟨by simp [Pool.wipe, Pool.put, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne n.symm],
        fun k hk => ⟨History.wipe_coins n.symm hk, History.wipe_fixed n.symm hk⟩⟩
    · exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have stages : ∀ b' < p.blocks, Staged O Γ p' id r s.1.2.2 s.3 κ b' p'.state[b']! (h'.stage b') := fun b' hb' => by
    by_cases n : b' = b
    · subst n; rw [same]
      revert hs hx; cases x <;> cases h'.stage b' <;> simp [Staged]
    · rw [other b' n, ho b' n]; exact (H.stages b' hb').congr (keep b' n).2
  have bind : ∀ b' < p.blocks, (p'.state[b']! matches .fresh | .committed .. | .bound ..) → seeds b' = p'.seeds[b']! := fun b' hb' c => by
    by_cases n : b' = b
    · subst n; rw [same] at c; exact (hx c).elim
    · rw [other b' n] at c; rw [(keep b' n).1]; exact b2 b' hb' c
  rcases hp with rfl | rfl <;>
    exact ⟨⟨H.named.1, hl, H.named.2.2⟩, e.1 ▸ e.2.1 ▸ H.set, H.own, ⟨seeds, b1, bind⟩, H.lines, link, e.2.2 ▸ H.tag, stages⟩

end Refine.Glaze.Play
