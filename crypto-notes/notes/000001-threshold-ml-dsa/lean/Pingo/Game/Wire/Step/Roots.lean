import Pingo.Game.Wire.Step.RootsActs
import Pingo.Game.Wire.Step.Coins

/-! # Pingo: the step Roots keeps the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
open Ctx

namespace Rooting
variable {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {pid : Dig} {d : Desk Γ}
  {K : Set (Place Γ)} {V : Serial → Serial → Prop} {v : Vault Γ} {w : Ideal Γ} {s : Mir Γ} {L : Rec Γ}
  {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes}
/-- The leaves of one block. -/
theorem leaves (hu : Unmoved) {b : Serial} (R : Rooting X h c n Y j pid d K (fun b' _ => b'.val < b) v w s L) (hb : b < Y.blocks)
    (busy : Γ.Active b j) : X.Runs Y j y u msg (below Y.size 0 fun k => act (.leaf pid b k)) v w s L fun x v' w' s' L' =>
      Rooting X h c n Y j pid d K (fun b' _ => b'.val < b + 1) v' w' s' L' ∧ Onward s s' ∧ Leaves s' Y j pid b x := by
  refine Runs.below (fun k x v' w' s' L' => Rooting X h c n Y j pid d K (fun b' k' => b'.val < b ∨ b' = b ∧ k'.val < k) v' w' s' L' ∧
    Onward s s' ∧ ∀ k' : Serial, k'.val < k → s'.ledger.Has (.leaf pid b k' j) ∧ x k' = s'.book.leaf pid b k' j)
    ⟨R.mono subset_rfl fun _ _ => .inl, .refl s, nofun⟩ (fun k hk x v' w' s' L' ⟨R', o, e⟩ => ?_)
    fun x v' w' s' L' ⟨R', o, e⟩ => ⟨R'.mono subset_rfl fun b' _ e => by simp only [Fin.ext_iff] at e; omega, o, busy, e⟩
  refine (R'.leaf hu (by omega) hb busy hk).mono fun a _ _ s'' _ ⟨R'', o', has, is⟩ =>
    ⟨R''.mono subset_rfl fun b' k' e => ?_, o.trans o', fun k' hk' => ?_⟩
  · simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢; omega
  · by_cases q : k' = k
    · subst q; exact ⟨has, (update_self ..).trans is⟩
    · obtain ⟨a, a'⟩ := e k' (by have := Fin.val_ne_of_ne q; omega)
      exact ⟨(o'.leaf _ _ _ _ a).1, (update_of_ne q ..).trans (a'.trans (o'.leaf _ _ _ _ a).2.symm)⟩
theorem roots (hc : Calls) (hu : Unmoved) (R : Rooting X h c n Y j pid d ∅ (fun _ _ => False) v w s L) {g coins}
    (held : h.held pid j = some (g, coins)) (idle : h.ready pid j = none) :
    X.Runs Y j y u msg (roots Y j pid g coins) v w s L fun a v w s' L' => X.Fine (stepped c (Y.S j) n (.inr .roots) a.1 (d.after n Y j a.2) v w)
      ((s'.readied a.2).stepped (Y.S j) n (.inr .roots) (d.after n Y j a.2)) L' := by
  refine Runs.bind (Runs.every (a := fun _ => none) (fun D a v w s L => Rooting X h c n Y j pid d D (fun _ _ => False) v w s L ∧
    ∀ t κ, a t = some κ → s.ledger.got (.kappa pid t j) = some κ) ⟨R, nofun⟩ (fun D t a v w s L new ⟨R, k⟩ => ?_)
    fun κ v w s L ⟨R, k⟩ => ?_)
  · split
    next e =>
      refine Runs.map ((R.kappa hu new e.1 e.2).mono fun κ _ _ _ _ ⟨R', o, got⟩ => ⟨R', fun t' κ' e => ?_⟩)
      dsimp only at e; split_ifs at e with q
      · cases e; exact q ▸ got
      · exact o.kappa _ _ _ _ (k t' κ' e)
    next =>
      refine Runs.pure ⟨R.mono (Set.subset_insert ..) fun _ _ => id, fun t' κ' e => ?_⟩
      dsimp only at e; split_ifs at e; exact k t' κ' e
  refine Runs.bind (Runs.below (fun b (a : Serial → Option Dig × Block Γ) v' w' s' L' =>
    Rooting X h c n Y j pid d Set.univ (fun b' _ => b'.val < b) v' w' s' L' ∧ Onward s s' ∧ ∀ b' : Serial, b'.val < b →
      ¬ Γ.Active b' j ∧ (a b').2 = .idle ∨ ∃ x, (a b').2 = .rooted x ∧ Leaves s' Y j pid b' x)
    ⟨R.mono subset_rfl nofun, .refl s, nofun⟩ (fun b hb a v' w' s' L' ⟨R', o, e⟩ => ?_) fun a v' w' s' L' ⟨R', o, e⟩ => Runs.pure ?_)
  · split
    next busy =>
      refine Runs.bind ((R'.leaves hu hb busy).mono fun x _ _ _ _ ⟨R₁, o₁, l⟩ => Runs.bind ((R₁.tree hc hu _ _ _ _).mono
        fun r _ _ _ _ ⟨R₂, o₂⟩ => Runs.pure ⟨R₂, (o.trans o₁).trans o₂, fun b' hb' => ?_⟩))
      by_cases q : b' = b
      · subst q; exact .inr ⟨x, by rw [update_self], o₂.leaves l⟩
      · rw [update_of_ne q]
        exact (e b' (by have := Fin.val_ne_of_ne q; omega)).imp_right fun ⟨x, a, l⟩ => ⟨x, a, (o₁.trans o₂).leaves l⟩
    next rest =>
      refine Runs.pure ⟨R'.mono subset_rfl fun _ _ e => by omega, o, fun b' hb' => ?_⟩
      by_cases q : b' = b
      · subst q; exact .inl ⟨rest, by rw [update_self]⟩
      · rw [update_of_ne q]; exact e b' (by have := Fin.val_ne_of_ne q; omega)
  have no {x} (a : s'.ledger.Has x) (b : Ledger.about s'.ledger x = some (pid, j)) (e : ¬ rootCall x) : False := by
    rcases R'.made x a b with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact e trivial
  have free (b) : Unbound s' Y j pid b := fun ct e a => no a (by simp [Ledger.about, e]) id
  rw [R'.ideal]
  split
  · refine Amid.close (u' := .rooted ⟨pid, g, coins, fun b => (a b).2⟩ ⟨κ, fun b => (a b).1⟩) R'.desk (R'.amid.desk.trans R'.desk) nofun
      (R'.amid.finish (u' := .rooted ⟨pid, g, coins, fun b => (a b).2⟩ ⟨κ, fun b => (a b).1⟩) nofun ⟨R'.owner, R'.layout, held, idle,
      fun t κ' e => o.kappa _ _ _ _ (k t κ' e), fun lst e a => no a (by simp [Ledger.about, e]) id, fun b hb => ?_⟩ ?_ _ _)
    · rcases e b hb with ⟨a, e⟩ | ⟨x, e, l⟩ <;> dsimp only <;> rw [e]
      · exact ⟨⟨a, free b⟩, .inl rfl⟩
      · exact ⟨⟨l, fun a => no a rfl id, free b⟩, .inr ⟨x, rfl⟩⟩
    · rintro _ ⟨⟩; exact ⟨R'.vault, fun b a => (no a rfl id).elim⟩
  · exact Amid.close (u' := .ended) R'.desk (R'.amid.desk.trans R'.desk) nofun (R'.amid.ends _ _ _)
end Rooting

theorem keepsRoots_of (hc : Calls) (hu : Unmoved) : KeepsRoots := fun Γ X i n => keeps_message fun c s L r F hr => by
  obtain ⟨Y, j, u⟩ := r
  obtain ⟨rfl, h, M, S, V, W⟩ := Amid.start F hr
  have ends := Amid.close (u' := .ended) rfl M.desk nofun (W ▸ M.ends .roots none ((c.state (Y.S j)).vault n))
  cases u
  case started pid =>
    obtain ⟨owner, layout, free, idle, quiet⟩ := S
    show X.Runs Y j _ _ _ (act (.result pid) >>= fun r => r.elim (pure (none, .ended)) fun r => roots Y j pid r.2 r.1) _ _ s L _
    refine Runs.bind (Runs.act_sure (X.real_result ..) (Tri.book_seq ?_))
    rw [show c.shared.passed = s.book.passed by rw [W]; rfl]
    cases s.book.passed pid Y (Y.S j) with
    | none => exact Tri.pure ⟨rfl, Runs.pure ends⟩
    | some g =>
      have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.coins pid) := Option.ne_none_iff_exists'.2 ⟨Y, layout⟩
      have e : Game.truth X.C X.p.key X.part s.ledger (.coins pid) s.truth = pure (c.shared.coins pid Y, s.truth) := by
        rw [Game.truth, layout, W]; rfl
      refine Tri.map (Tri.inner_sure ok trivial e ⟨rfl, ?_⟩)
      have R : Rooting X h c n Y j pid _ ∅ (fun _ _ => False) _ _ s L :=
        ⟨M, owner, layout, rfl, W, fun x ⟨a, m⟩ e => (quiet _ m e).elim, (V pid rfl).1⟩
      obtain ⟨R', -⟩ := R.add hu (x := .coins pid) (a := c.shared.coins pid Y) trivial ok (.inl ⟨pid, rfl⟩)
        (fun p d e => by cases e; exact ⟨Y, layout, by rw [W]; rfl⟩) subset_rfl (fun _ _ => id) (fun _ _ _ _ _ => id)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) R.vault .refl M.fine (tabs_add trivial M.tabs nofun)
      exact Rooting.roots (h := h.hold pid j (g, c.shared.coins pid Y)) hc hu { R' with
        amid := ⟨R'.amid.toApart.hold owner R'.layout free Ledger.got_hit, R'.amid.fine, R'.amid.tabs⟩ } (if_pos rfl) idle
  all_goals exact Runs.pure ends
theorem keepsRoots : KeepsRoots := keepsRoots_of calls unmoved
theorem keepsCoins : KeepsCoins := keepsCoins_of calls unmoved
end Pingo.Game
