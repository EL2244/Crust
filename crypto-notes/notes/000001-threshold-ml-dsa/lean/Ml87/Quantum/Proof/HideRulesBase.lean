import Ml87.Common.OracleGames.Proof.CoinCountPure
import Quantum.Proof.HidePlan
import Ml87.Quantum.Statement.HideForms
import Quantum.Proof.BaseServe
import Common.Prog
import Common.Oracle
import Common.Laws
-- A copy of `Quantum.Proof.HideRulesBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Trees of players, and counts of stems -/
noncomputable section
namespace Quantum.Hiding
open Classical Common
variable {Q X α β γ : Type} {R : Q → Type} {Y : X → Type} {S : Regs}

/-- The tree of the player that playerLaw makes: marked calls become asks, other calls messages. -/
def _root_.Quantum.Tree.play (o : Q → Bool) : Tree S Q R α → Tree S (Hide.Call Q Q) (Hide.Call.Reply R R) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => (k b).play o
  | .ask x k => if o x then .ask (.ask x) fun r => (k r).play o else .ask (.send x) fun r => (k r).play o
  | .act m op k => .act m op fun i => (k i).play o
  | .layer l f k => .layer l (fun x => Hide.playerLaw o (f x)) (k.play o)

theorem playerLaw_bind (o : Q → Bool) (p : Prog Q R α) (f : α → Prog Q R β) :
    Hide.playerLaw o (p.bind f) = (Hide.playerLaw o p).bind fun a => Hide.playerLaw o (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    cases h : o x
    · simp only [Prog.bind, Hide.playerLaw, h, Bool.false_eq_true, if_false, ih]
    · simp only [Prog.bind, Hide.playerLaw, h, if_true, ih]

theorem playerLaw_map (o : Q → Bool) (g : α → β) (p : Prog Q R α) :
    Hide.playerLaw o (g <$> p) = g <$> Hide.playerLaw o p := playerLaw_bind o p _

theorem playerLaw_each (o : Q → Bool) : ∀ (n : ℕ) (F : Fin n → Prog Q R β),
    Hide.playerLaw o (each n F) = each n fun i => Hide.playerLaw o (F i)
  | 0, _ => rfl
  | n + 1, F => by
    show Hide.playerLaw o ((F 0).bind fun a => (each n fun i => F i.succ).bind fun v => .ret (Fin.cons a v : Fin (n + 1) → β)) = _
    rw [playerLaw_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [playerLaw_bind, playerLaw_each o n]
    rfl

theorem playerLaw_every (o : Q → Bool) (f : S.X → Prog Q R S.V) :
    Hide.playerLaw o (every f) = every fun x => Hide.playerLaw o (f x) := by
  unfold every
  rw [playerLaw_map, playerLaw_each]

theorem shadow_play (o : Q → Bool) (t : Tree S Q R α) (ψ : S.Basis → ℂ) :
    (t.play o).shadow ψ = Hide.playerLaw o (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih =>
    cases h : o x
    · simp only [Tree.play, Tree.shadow, Hide.playerLaw, h, Bool.false_eq_true, if_false, ih]
    · simp only [Tree.play, Tree.shadow, Hide.playerLaw, h, if_true, ih]
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i _)
  | layer l f k ih =>
    show (every fun x => Hide.playerLaw o (f x)).bind (fun v => (k.play o).shadow (shift l v ψ)) =
      Hide.playerLaw o ((every f).bind fun v => k.shadow (shift l v ψ))
    rw [playerLaw_bind, playerLaw_every]
    exact congrArg _ (funext fun v => ih _)

/-! ## Counts of stems -/
theorem few_mono {stem : X → X} : ∀ {f : Hide.Player R Y β} {l : List X} {j j' : ℕ}, Few stem f l j → j ≤ j' → Few stem f l j'
  | .ret _, _, _, _, _, _ => trivial
  | .draw _ _, _, _, _, h, _ => h.elim
  | .ask (.send _) _, _, _, _, h, _ => h.elim
  | .ask (.look _) _, _, _, _, h, _ => h.elim
  | .ask (.ask p) f, l, j, j', h, hj => by
    unfold Few at h ⊢
    split_ifs at h ⊢ with hp
    · exact fun r => few_mono (h r) hj
    · exact ⟨lt_of_lt_of_le h.1 hj, fun r => few_mono (h.2 r) (Nat.sub_le_sub_right hj 1)⟩

theorem plain_few {stem : X → X} {a : Hide.Call Q X → Bool} (ha : ∀ c, a c = true → ∃ p, c = .ask p) :
    ∀ {f : Hide.Player R Y β} {l : List X} {j : ℕ}, Law.Plain a f j → Few stem f l j
  | .ret _, _, _, _ => trivial
  | .draw _ _, _, _, h => h.elim
  | .ask (.send _) _, _, _, h => by obtain ⟨p, e⟩ := ha _ h.1; cases e
  | .ask (.look _) _, _, _, h => by obtain ⟨p, e⟩ := ha _ h.1; cases e
  | .ask (.ask p) f, l, j, h => by
    obtain ⟨_, hj, hf⟩ := h
    unfold Few
    split_ifs with hp
    · exact fun r => few_mono (plain_few ha (hf r)) (Nat.sub_le _ _)
    · exact ⟨hj, fun r => plain_few ha (hf r)⟩

theorem stems_mono {o : Q → Bool} {stem : Q → Q} : ∀ {f : Prog Q R β} {l : List Q} {j j' : ℕ},
    Stems o stem f l j → j ≤ j' → Stems o stem f l j'
  | .ret _, _, _, _, _, _ => trivial
  | .draw _ _, _, _, _, h, _ => h.elim
  | .ask x f, l, j, j', h, hj => by
    obtain ⟨hx, h⟩ := h
    refine ⟨hx, ?_⟩
    split_ifs at h ⊢ with hp
    · exact fun r => stems_mono (h r) hj
    · exact ⟨lt_of_lt_of_le h.1 hj, fun r => stems_mono (h.2 r) (Nat.sub_le_sub_right hj 1)⟩

theorem plain_stems {o : Q → Bool} {stem : Q → Q} : ∀ {f : Prog Q R β} {l : List Q} {j : ℕ},
    Law.Plain o f j → Stems o stem f l j
  | .ret _, _, _, _ => trivial
  | .draw _ _, _, _, h => h.elim
  | .ask x f, l, j, h => by
    obtain ⟨hx, hj, hf⟩ := h
    refine ⟨hx, ?_⟩
    split_ifs with hp
    · exact fun r => stems_mono (plain_stems (hf r)) (Nat.sub_le _ _)
    · exact ⟨hj, fun r => plain_stems (hf r)⟩

theorem stems_few {o : Q → Bool} {stem : Q → Q} : ∀ {f : Prog Q R β} {l : List Q} {j : ℕ},
    Stems o stem f l j → Few stem (Hide.playerLaw o f) l j
  | .ret _, _, _, _ => trivial
  | .draw _ _, _, _, h => h.elim
  | .ask x f, l, j, h => by
    obtain ⟨hx, h⟩ := h
    simp only [Hide.playerLaw, hx, if_true]
    unfold Few
    split_ifs at h ⊢ with hp
    · exact fun r => stems_few (h r)
    · exact ⟨h.1, fun r => stems_few (h.2 r)⟩

theorem caps_play {o : Q → Bool} {stem : Q → Q} {J : ℕ} {t : Tree S Q R α} {q d n : ℕ}
    (ht : t.Caps o (Stems o stem · [] J) q d n) :
    (t.play o).Caps (fun c => !c matches .send _) (Few stem · [] J) q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := ht
    cases hx : o x
    · simp only [Tree.play, hx, Bool.false_eq_true, if_false]
      exact ⟨by simp, fun r => by simpa [hx] using ih r (h2 r)⟩
    · simp only [Tree.play, hx, if_true]
      exact ⟨by simpa [hx] using h1, fun r => by simpa [hx] using ih r (h2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => stems_few (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩

theorem _root_.Quantum.Tree.Caps.congr_mark {Q' : Type} {R' : Q' → Type} {t : Tree S Q' R' α} {o o' : Q' → Bool} {ok q d n}
    (h : ∀ x, o x = o' x) (ht : t.Caps o ok q d n) : t.Caps o' ok q d n := by
  have : o = o' := funext h
  exact this ▸ ht

/-! ## Outputs -/
def _root_.Quantum.Tree.mapOut (g : α → β) : Tree S Q R α → Tree S Q R β
  | .ret a => .ret (g a)
  | .draw p k => .draw p fun b => (k b).mapOut g
  | .ask x k => .ask x fun r => (k r).mapOut g
  | .act m op k => .act m op fun i => (k i).mapOut g
  | .layer l f k => .layer l f (k.mapOut g)

theorem shadow_mapOut (g : α → β) (t : Tree S Q R α) (ψ : S.Basis → ℂ) :
    (t.mapOut g).shadow ψ = g <$> t.shadow ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i _)
  | layer l f k ih =>
    show (every f).bind (fun v => (k.mapOut g).shadow (shift l v ψ)) = ((every f).bind fun v => k.shadow (shift l v ψ)).bind _
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun v => ih _)

theorem caps_mapOut (g : α → β) {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n) : (t.mapOut g).Caps o ok q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
end Quantum.Hiding
