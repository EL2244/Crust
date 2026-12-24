import Graupel.Moves.Quantum.Proof.WalkUnread
import Graupel.Moves.Quantum.Proof.WeakPlan
/-! # The advantages of the solvers that test weakly do not read the output of the player -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Function Common Common.Threshold Adaptive.Tables Quantum Quantum.Puncture Walk
open Adaptive.Tables.Box (wadvantage nadvantage)
open Quantum.Weak (wreport)

/-! ## Trees with their last steps cut off -/
section
variable {Q Q' G α β γ σ υ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {S : Regs}
/-- The second tree is the first one without its last steps, which make no call in m. -/
inductive Cut (m : Unit → Q → Prop) : Tree S Q R α → Tree S Q R Unit → Prop
  | done (p : Prog Q R α) : Unseen m p → Cut m (after p .ret) (.ret ())
  | draw {β : Type} (p : PMF β) (k k') : (∀ b, Cut m (k b) (k' b)) → Cut m (.draw p k) (.draw p k')
  | ask (x k k') : (∀ y, Cut m (k y) (k' y)) → Cut m (.ask x k) (.ask x k')
  | act (j op k k') : (∀ o, Cut m (k o) (k' o)) → Cut m (.act j op k) (.act j op k')
  | layer (l f k k') : Cut m k k' → Cut m (.layer l f k) (.layer l f k')
variable {m : Unit → Q → Prop}
theorem Cut.after (p : Prog Q R β) {k : β → Tree S Q R α} {k'} (a : ∀ y, Cut m (k y) (k' y)) : Cut m (after p k) (after p k') := by
  induction p with
  | ret b => exact a b
  | draw q f ih => exact .draw q _ _ ih
  | ask x f ih => exact .ask x _ _ ih
theorem cut_serve (h : (x : Q') → σ → Prog Q R (R' x × σ)) {fin : γ → σ → Prog Q R α} (a : ∀ b s, Unseen m (fin b s))
    (t : Tree S Q' R' γ) (s) : Cut m (t.serve h fin s) (t.serve h (fun _ _ => .ret ()) s) := by
  induction t generalizing s with
  | ret b => exact .done _ (a b s)
  | draw q k ih => exact .draw q _ _ fun b => ih b s
  | ask x k ih => exact .after _ fun y => ih y.1 y.2
  | act n op k ih => exact .act _ _ _ _ fun o => ih o s
  | layer l f k ih => exact .layer _ _ _ _ (ih s)
variable {H : (x : Q) → υ → Prog G RG (R x × υ)} {φ : Option (Set Q × υ) → Prop} (no : ¬ φ none) {t : Tree S Q R α} {t₀ : Tree S Q R Unit}
  {hit stop : υ → Q → Prop} {b : Bool} {w : ℝ}
include no
theorem Cut.report (a : Cut m t t₀) (o : ∀ u x, hit u x → m () x) (u ψ) :
    Alone (φ <$> (wreport H b hit stop w t u).shadow ψ) (φ <$> (wreport H b hit stop w t₀ u).shadow ψ) := by
  induction a generalizing u ψ with
  | done p a =>
    refine alone_false ?_ no
    induction p generalizing u with
    | ret => exact no
    | draw q f ih => exact fun y => ih y (a y) u
    | ask x f ih =>
      rw [after_ask, wreport, if_neg fun z => a.1 () (o u x z)]
      split; · exact no
      rw [shadow_after, ← bind_eq, _root_.map_bind]
      exact Live.bind_iff.2 (Live.all _ fun y => ih y.1 (a.2 y.1) y.2)
  | draw q k k' _ ih => exact .bind (sample q) fun y => ih y u ψ
  | ask x k k' _ ih =>
    simp only [wreport]
    split_ifs
    any_goals exact fun _ _ _ => rfl
    simp only [shadow_after, ← bind_eq, _root_.map_bind]
    exact .bind _ fun y => ih y.1 y.2 ψ
  | act j op k k' _ ih => exact .bind (sample _) fun y => ih y u _
  | layer l f k k' _ ih =>
    refine .bind (sample _) fun y => ?_
    match y with
    | 0 => simp only [shadow_layer, ← bind_eq, LawfulMonad.bind_assoc]; exact .bind _ fun v => ih u _
    | 1 => exact fun _ _ _ => rfl
theorem Cut.pick (a : Cut m t t₀) {c : Q → Bool} (o : ∀ x, c x → m () x) (u i ψ) :
    Alone (φ <$> (pick H b c hit stop w t u i).shadow ψ) (φ <$> (pick H b c hit stop w t₀ u i).shadow ψ) := by
  induction a generalizing u i ψ with
  | done p a =>
    refine alone_false ?_ no
    induction p generalizing u i with
    | ret => exact no
    | draw q f ih => exact fun y => ih y (a y) u i
    | ask x f ih =>
      rw [after_ask, Adaptive.Tables.pick, if_neg fun z => a.1 () (o x z.2.1)]
      split; · exact no
      rw [shadow_after, ← bind_eq, _root_.map_bind]
      exact Live.bind_iff.2 (Live.all _ fun y => ih y.1 (a.2 y.1) y.2 _)
  | draw q k k' _ ih => exact .bind (sample q) fun y => ih y u i ψ
  | ask x k k' _ ih =>
    rw [Adaptive.Tables.pick, Adaptive.Tables.pick]
    split; · exact fun _ _ _ => rfl
    split; · exact fun _ _ _ => rfl
    simp only [shadow_after, ← bind_eq, _root_.map_bind]
    exact .bind _ fun y => ih y.1 y.2 _ ψ
  | act j op k k' _ ih => exact .bind (sample _) fun y => ih y u i _
  | layer l f k k' _ ih =>
    rw [Adaptive.Tables.pick, Adaptive.Tables.pick]
    split; · exact fun _ _ _ => rfl
    refine .bind (sample _) fun y => ?_
    match y with
    | 0 => simp only [shadow_layer, ← bind_eq, LawfulMonad.bind_assoc]; exact .bind _ fun v => ih u _ _
    | 1 => exact fun _ _ _ => rfl
end
theorem Alone.trans' {G : Type} {RG : G → Type} {p p' p₀ : Prog G RG Prop} (a : Alone p p₀) (b : Alone p' p₀) : Alone p p' :=
  fun ε g e => (a ε g e).trans (b ε g e).symm
/-- The calls of the box that do not pass to the environment. -/
def inside {K G : Type} {M : Box K} (_ : Unit) (c : M.Call G) : Prop := ∀ y, c ≠ .other y
/-- Two players with one register, whose trees differ in such last steps alone, give the solvers one advantage. -/
theorem advantages_congr {K G α α' : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} (E : Env G RG) (S : Regs) (ψ)
    (t : M.Public → Tree S _ (Box.Call.Reply M RG) α) (t' : M.Public → Tree S _ (Box.Call.Reply M RG) α')
    (a : ∀ i, ∃ t₀, Cut inside (t i) t₀ ∧ Cut inside (t' i) t₀) (pt e b w) :
    wadvantage pt E ⟨S, ψ, t⟩ e b w = wadvantage pt E ⟨S, ψ, t'⟩ e b w ∧
      ∀ N, nadvantage pt E ⟨S, ψ, t⟩ e b N w = nadvantage pt E ⟨S, ψ, t'⟩ e b N w := by
  have sw {β : Type} {φ : β → Prop} {p p' : Prog ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y) β}
      (a : Alone (φ <$> p) (φ <$> p')) : Alone (φ <$> aside (fun _ => unif M.Y) p) (φ <$> aside (fun _ => unif M.Y) p') := by
    simpa only [aside, Common.serve_map, Functor.map_map] using a.serve (keeps fun _ => unif M.Y) fun _ => none
  have same {D D' : M.EK × M.CT × K → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop} (a : ∀ i, Alone (D i) (D' i)) :
      (M.kem G RG).cca E D = (M.kem G RG).cca E D' :=
    (cca_eq _).trans ((congrArg₂ (· - ·) (plays_congr E a _) (plays_congr E a _)).trans (cca_eq _).symm)
  choose t₀ c c' using a
  refine ⟨same fun i => sw (.draw _ fun z => ?_), fun N => same fun i => .draw _ fun j => sw (.draw _ fun z => ?_)⟩ <;> dsimp only <;> split_ifs
  any_goals exact fun _ _ _ => rfl
  · have o (u : M.State) (x : M.Call G) (z : Box.hiddenCall u x) : inside () x := by rintro y rfl; exact z.2.elim fun _ => id
    exact Alone.trans' ((c _).report id o _ _) ((c' _).report id o _ _)
  · have o (x : M.Call G) (z : Box.strings x) : inside () x := by rintro y rfl; cases z
    exact .draw _ fun n => Alone.trans' ((c _).pick (by simp [Quantum.Weak.Shows]) o _ _ _) ((c' _).pick (by simp [Quantum.Weak.Shows]) o _ _ _)

/-! ## The two players -/
theorem cut_layered {I Q Q' G α γ γ' κ σ τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {S : Regs} {m}
    {first : Prog Q' R' (I × σ)} {host host' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {low : (y : Q') → τ → Prog G RG (R' y × τ)} {low' : (y : Q') → τ' → Prog G RG (R' y × τ')} (f : σ → σ) (g : τ → τ')
    (a : ∀ x s, (fun r => (r.1, f r.2)) <$> host x s = (fun r => (r.1, f r.2)) <$> host' x (f s))
    (a' : ∀ x s, (fun r => (r.1, f r.2)) <$> host' x s = (fun r => (r.1, f r.2)) <$> host' x (f s))
    (b : ∀ y t, (fun r => (r.1, g r.2)) <$> low y t = low' y (g t)) (pre : Prog G RG κ) (t₀ : κ → τ) (T : I → Tree S Q R α)
    {fin : α → σ × τ → Prog G RG γ} {fin' : α → σ × τ' → Prog G RG γ'} (c : ∀ a s, Unseen m (fin a s)) (c' : ∀ a s, Unseen m (fin' a s)) :
    ∃ t, Cut m (after (pre >>= fun k => first.serve low (t₀ k)) fun y => (T y.1.1).serve (Law.nest host low) fin (y.1.2, y.2)) t ∧
      Cut m (after (pre >>= fun k => first.serve low' (g (t₀ k))) fun y => (T y.1.1).serve (Law.nest host' low') fin' (y.1.2, y.2)) t := by
  let h₀ (x) (s : σ × τ') := (fun r => (r.1, f r.2.1, r.2.2)) <$> Law.nest host' low' x s
  have u {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (a : ∀ x s, (fun r => (r.1, f r.2)) <$> h x s = (fun r => (r.1, f r.2)) <$> host' x (f s)) (x s t) :
      (fun r => (r.1, f r.2.1, r.2.2)) <$> Law.nest h low' x (s, t) = h₀ x (f s, t) := by
    have := congrArg (fun p => (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve low' t) (a x s)
    simpa only [h₀, Law.nest, Common.serve_map, Functor.map_map] using this
  have e := tree_state (S := S) (h := h₀) (h' := Law.nest host low) (e := fun s => (f s.1, g s.2)) (fun x s => by
    rw [← u a]; simp only [Law.nest, ← serve_abs g b, Functor.map_map]) fun (_ : α) _ => (.ret () : Prog G RG Unit)
  have e' := tree_state (S := S) (h := h₀) (h' := Law.nest host' low') (e := fun s => (f s.1, s.2)) (fun x s => u a' x s.1 s.2)
    fun (_ : α) _ => (.ret () : Prog G RG Unit)
  simp only [← serve_abs g b, ← _root_.map_bind, after_map]
  exact ⟨after _ fun y => (T y.1.1).serve h₀ (fun _ _ => .ret ()) (f y.1.2, g y.2), .after _ fun y => e _ (y.1.2, y.2) ▸ cut_serve _ c _ _,
    .after _ fun y => e' _ (y.1.2, g y.2) ▸ cut_serve _ c' _ _⟩
theorem unread : Unread := fun S E L kem F B n σ rel back => advantages_congr _ B.S B.start (prover F n σ S rel back B).tree
  (probe F σ n back B).tree fun pub => by
  have side {α : Type} (t) (p : Prog Oracles Oracles.Ans α) :
      Unseen inside (((p.via fun z => call (Sum.inr z)).via Walk.lifted).serve (Walk.below F σ back pub) t) := by
    induction p with
    | ret => trivial
    | draw q k ih => exact ih
    | ask z k ih => exact ⟨fun _ o => o _ rfl, ih⟩
  unfold probe
  rw [prover_tree, player_tree, first_lifted]
  refine cut_layered (Count.plain F) (Prod.fst : St kem n → _) (plain_host F S _ _ _ _) (plain_host F S _ _ _ _) (bare_below F σ back pub) _ _ _ ?_ ?_
  · rintro a ⟨_ | ⟨_ | _, g⟩, t⟩
    exacts [trivial, trivial, Unseen.map (by rw [last_lifted]; exact side t (verdict F rel a g)) _]
  · rintro a ⟨_ | ⟨_ | _, g⟩, t⟩ <;> trivial
end Graupel.Reshare.Moves.Steady.Weak
