import Refine.GlazeNamed.Proof.Carried.ProveBase
/-! # The parts of Prove in game and text -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
attribute [local irreducible] Sealed.commit Sealed.keyed Made.prove

theorem any_of {α : Type} {P : α → Prop} : (∀ a, anyOf P = some a → P a) ∧ (anyOf P = none → ∀ a, ¬ P a) := by
  refine ⟨fun a h => ?_, fun h a c => by rw [anyOf, dif_pos ⟨a, c⟩] at h; cases h⟩
  unfold anyOf at h
  split at h
  · cases h; exact Exists.choose_spec ‹_›
  · cases h
/-- The game at Prove ends with the reply y, the ledger l and the opening o. -/
theorem game_prove (w : Y.S.State) (id b k os seed z) {y l o} : let s := w.1
    ev₀ g i (supplied g i seed (widths s) (.inr (.prove id b k os))) (fun _ => none) s.1.1.1.2.2.pair (fun _ => none) s.1.1.1.1
      (control s.1.1.1.1 i 0 (.inr (.prove id b k os)) s.1.1.1.2.1) ((s.1.1.1.2.2, s.2), 0) s.1.1.2 (s.1.2, none) z =
      .pure (((((y, l), (s.1.1.1.2.2, s.2), 0), s.1.1.2), s.1.2, o), z) →
    gameStep g i 0 (.prove id b k os, fun _ => none) seed w z = .pure ((((if y = .refused then .inner .refused else
      .proved y ((s.1.1.2 id).elim 0 fun p => (p.coins (p.order.number b k)).link p.lam), (s.1.1.1.1, l, s.1.1.1.2.2), s.1.1.2),
      s.2), s.1.2, o), z) := fun h => by
  rw [gameStep, innerStep]
  dsimp only [Sum.map_inr, Sum.elim_inr, id_eq]
  rw [step₂_prove, ev₂_map, ev₂_inner]
  dsimp only
  rw [h, PMF.pure_map, PMF.pure_map]
theorem op_prove (s : Y.Inner) (u id n ct c x z) {r m o} (hr : s.1.1.2 id = some r) (hm : s.1.2.2 id = some m)
    (ho : fixed (argued g) (feed (fun _ => u.start) (m.prove id i ⟨n, ct, c, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i n)))))), r.lam, x,
      (r.coins n).link r.lam, r.order.row⟩ ((s.2.drawn (id, n)).elim 0 (·.1.1))) 0) = .pure o) :
    ev₀ g i u (fun _ => none) s.1.1.1.2.2.pair (fun _ => none) s.1.1.1.1 (op (.prove id n ct c x)) ((s.1.1.1.2.2, s.2), 0) s.1.1.2 (s.1.2, none) z =
      .pure ((((o.isSome, (s.1.1.1.2.2, s.2), 0), s.1.1.2), s.1.2, o), z) := by
  rw [ev₀_op]
  show ev₁ _ _ _ _ _ _ (_ <$> (_ <$> ask _)) _ _ _ = _
  rw [ev₁_map, ev₁_map, ev₁_ask]
  simp only [adapt, Ask.pool, hr]
  rw [feed_still]
  swap; · exact fun _ _ => trivial
  rw [ev₂_bind, ev₂_ora₂, PMF.pure_bind, ev₂_map, ev₂_prove g i u _ (id, i, r.own.1) _ _ _ _ hm ho,
    PMF.pure_map, PMF.pure_map, PMF.pure_map]
theorem called_text {Γ : Setting} {p : Pool} {id : B32} {b k : ℕ} {sent} (e : p.id = str id) (hb : b < p.blocks) (hb' : b < 2 ^ 16)
    (hk : k < Γ.perBlock) (hk' : k < 2 ^ 16) (hs : sent.length = p.set.length) :
    p.called Γ (str id ++ two b ++ two k ++ putF sent) = match p.state[b]! with
      | .bound drawn bd => if bd.picks ≠ [] then .ok (b, k, sent, drawn, bd) else .error .coordinator
      | _ => .error .coordinator := by
  have : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.num 2, ← Parse.elements p.set.length))
      (str id ++ two b ++ two k ++ putF sent) = .ok (str id, b, k, sent) := Parse.all_ok.2 (by
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq, List.append_assoc]
    exact ⟨_, _, Honest.take_app (str_length id), _, _, Honest.two_app hb', _, _, Honest.two_app hk', _, [],
      by simpa only [List.append_nil] using Honest.elements_app (s := []) hs, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
  unfold Pool.called
  rw [this]
  show (need _ _ >>= fun _ => need _ _ >>= _) = _
  rw [need, if_pos ⟨e.symm, hb⟩, need, if_pos hk]
  show (match p.state[b]! with | .bound drawn bd => _ | _ => _) = _
  cases p.state[b]! <;> try rfl
  dsimp only [need]
  split <;> rfl

theorem fixed_leaves {Q α γ : Type} {A : Q → Type} (g : (x : Q) → A x) (v : ℕ → γ) {P : α → Prop} (p : Prog Q A α) (h : Common.Leaves P p) (n : ℕ) :
    ∀ a ∈ (fixed g (feed v p n)).support, P a := by
  induction p generalizing n with
  | ret a => exact fun b hb => (PMF.mem_support_pure_iff _ _).1 hb ▸ h
  | draw p k ih =>
    rw [feed]; split
    · exact ih _ (h _) _
    · exact fun a ha => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; ih b (h b) n a e
  | ask x k ih => exact ih _ (h _) n
theorem leaves_then {Q α β : Type} {A : Q → Type} {P : β → Prop} (p : Prog Q A α) {f : α → β} (h : ∀ a, P (f a)) :
    Common.Leaves P (p >>= fun a => pure (f a)) := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
/-- What an opening holds beside the proof. -/
theorem opening_of {M : Glaze.Game.Made} {id} {s : FullClaim Y.G} {r v op b z f}
    (h : fixed (argued g) (feed (β := Fin (2 ^ 63)) v (M.prove id i s r) 0) = .pure (some op)) (hb : M.block b = some (z, f)) (e : s.n / M.B.K = b) :
    op.leaf = (M.leaf s.n).1 ∧ op.salt = (M.leaf s.n).2 ∧ op.path = M.tree.path (Glaze.Game.depth M.B) (M.B.blocks + s.n) ∧
      op.block = widen f.digest ∧ op.blockPath = M.tree.path (Glaze.Game.depth M.B) b := by
  refine fixed_leaves (argued g) v (P := fun o => ∀ op ∈ o, op.leaf = (M.leaf s.n).1 ∧ op.salt = (M.leaf s.n).2 ∧
    op.path = M.tree.path (Glaze.Game.depth M.B) (M.B.blocks + s.n) ∧ op.block = widen f.digest ∧
    op.blockPath = M.tree.path (Glaze.Game.depth M.B) b) _ ?_ 0 _ (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl) op rfl
  unfold Made.prove
  dsimp only
  split
  · rw [e, hb]
    exact leaves_then _ fun _ _ a => by cases a; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact nofun
/-- Game and text end the request alike. -/
def Alike (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (s : Hosted Y) (t : Notes Y)
    (c : Config Y.S) (i : Party Y.ρ) (a : Seat Y) (id : B32) (B : Order Y.G) (x : Request) (y : Y.Input) (seed : B32) : Prop :=
  ∃ said o st u kept out sh r σ', gameStep g i 0 y seed (c.state i) c.shared = .pure ((((said, st), u), kept, o), c.shared) ∧
    fixed (publicly g) ((c.state i).2.outward (.other y) (said, o)) = .pure (out, sh) ∧
    textStep K g dealt i a.1 { B with blocks := 0 } x seed (s.signers i a) = some (r, σ') ∧ r.toOption = spoken K.φ B out ∧
    Sim K g pub dealt (placed s i a σ') (noted t i id x r.toOption) (stepped c i 0 (.inr (.other y)) (.inner out) (((st, kept), u), sh) c.shared)

end Refine.Glaze.Play
