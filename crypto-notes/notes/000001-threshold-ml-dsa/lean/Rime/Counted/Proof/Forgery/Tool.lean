import Rime.Counted.Proof.Library.Box
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Forgery
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open scoped ENNReal
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {J : Port Q R} {J' : Port Q' R'} {E : Library}

def Weighs (w : Q → ℕ) : Prog Q R α → ℕ → ℕ → Prop
  | .ret _, _, _ => True | .draw _ k, q, B => ∀ b, Weighs w (k b) q B
  | .ask x k, q, B => 1 ≤ q ∧ w x ≤ B ∧ ∀ r, Weighs w (k r) (q - 1) (B - w x)
theorem covers_weighs {p p' : Prog Q R α} (h : Covers p p') {w : Q → ℕ} : ∀ {q B}, Weighs w p q B → Weighs w p' q B := by
  induction h with
  | ret a => exact id
  | ask x _ ih => exact fun u => ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
  | left b _ ih => exact fun u => ih (u b)
  | right _ ih => exact fun u b => ih b u
def Grows (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (J' : Port Q' R') (w : Q → ℕ) (N : ℕ) (S : ℕ → _root_.Cost.Rep σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (c : Code) : Prop := (∀ x z, ¬ J.call x (.inr z)) ∧ ∀ j < N, ∀ x v s t, J.call x (.inl v) → S j s t →
  Sim δ J' (fun y (z : Val × ℕ) g => J.reply x y.1 z.1.fst ∧ S (j + 1) y.2 z.1.snd ∧ z.2 + 1 + g ≤ J.fee x + w x) (h x s) (run E c (pair v t))
theorem serve_grows {w : Q → ℕ} {N : ℕ} {S : ℕ → _root_.Cost.Rep σ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Code} (H : Grows E δ J J' w N S h c)
    {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (hp : Sim δ J P p m) : ∀ q B j s t n, Weighs w p q B → j + q ≤ N → S j s t →
    Sim δ J' (fun (a : α × σ) (z : γ × Val × ℕ) g' => ∃ g, ∃ j' ≤ j + q, P a.1 z.1 g ∧ S j' a.2 z.2.1 ∧ z.2.2 + g' ≤ n + g + B)
      (p.serve h s) (m.serve (hand E c) (t, n)) := by
  induction hp with
  | ret h => exact fun q B j s t n _ _ hS => .ret ⟨0, j, by omega, h, hS, by simp only; omega⟩
  | @ask P x u k k' hc _ ih =>
    intro q B j s t n hq hj hS
    have h1 := hq.1; have h2 := hq.2.1
    obtain v | z := u
    swap; exact (H.1 x z hc).elim
    refine ((H.2 j (by omega) x v s t hc hS).right' (fun r => (r.1.fst, r.1.snd, n + r.2 + 1))).bind ?_
    rintro y _ g ⟨z, ⟨a, b, d⟩, rfl⟩
    refine (ih y.1 _ a (q - 1) (B - w x) (j + 1) y.2 _ _ (hq.2.2 _) (by omega) b).mono ?_
    rintro a w g' ⟨g2, j', e, h4, h5, h6⟩
    exact ⟨_, j', by omega, h4, h5, by change _ ≤ n + z.2 + 1 + g2 + _ at h6; omega⟩
  | draw C b hC _ ih =>
    refine fun q B j s t n hq hj hS => .draw C b hC fun z hz => (ih z hz q B j s t n (hq _) hj hS).mono ?_
    rintro a w g' ⟨g2, j', e, h4, h5, h6⟩
    exact ⟨_, j', e, h4, h5, by omega⟩
  | alike h h' _ ih => exact fun q B j s t n hq hj hS => .alike (h.serve_left _ _) (h'.serve_left _ _) (ih q B j s t n (covers_weighs h.2 hq) hj hS)

theorem sim_leaves {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) {I : α → Prop} :
    Leaves I p → Sim δ J (fun a y g => P a y g ∧ I a) p m := by
  induction h with
  | ret h => exact fun u => .ret ⟨h, u⟩
  | ask hc _ ih => exact fun u => .ask hc fun r w hr => ih r w hr (u r)
  | draw C b hC _ ih => exact fun u => .draw C b hC fun z hz => ih z hz (u _)
  | alike h h' _ ih => exact fun u => .alike h h' (ih (h.2.leaves u))
def logged : Prog Q R α → Prog Q R (α × List (Sigma R))
  | .ret a => .ret (a, []) | .draw l k => .draw l fun b => logged (k b)
  | .ask x k => .ask x fun r => (logged (k r)).bind fun y => .ret (y.1, ⟨x, r⟩ :: y.2)
theorem sim_logged {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (h : Sim δ J P p m) :
    Sim δ J (fun a y g => P a.1 y g) (logged p) m := by
  have a : ∀ {p p' : Prog Q R α}, Alike p p' → Alike (logged p) (logged p') := fun h => by
    induction h with
    | ret a => exact .refl _
    | ask x _ ih => exact .ask x fun r => (ih r).bind_left _
    | map q f _ ih => exact .map q f ih
    | sure b k => exact .sure b _
    | split q f k => exact .split q f _
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  have b : ∀ {p p' : Prog Q R α}, Covers p p' → Covers (logged p) (logged p') := fun h => by
    induction h with
    | ret a => exact .refl _
    | ask x _ ih => exact .ask x fun r => (ih r).bind_left _
    | left b _ ih => exact .left b ih
    | right _ ih => exact .right ih
  induction h with
  | ret h => exact .ret h
  | ask hc _ ih => exact .ask hc fun r w hr => (ih r w hr).left _ fun _ _ _ => id
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨a h.1, b h.2⟩ h' ih
def replay (a₀ : α) : Prog Q R α → List (Sigma R) → α
  | .ret a, _ => a | .ask x k, ⟨x', r⟩ :: l => if h : x' = x then replay a₀ (k (h ▸ r)) l else a₀ | _, _ => a₀
theorem leaves_bind {I : β → Prop} {k : α → Prog Q R β} : ∀ {p : Prog Q R α}, Leaves (fun a => Leaves I (k a)) p → Leaves I (p.bind k)
  | .ret _, h => h | .draw _ _, h => fun b => leaves_bind (h b) | .ask _ _, h => fun r => leaves_bind (h r)
theorem unmap (a₀ : α) {f : α → β} {P : β → γ → ℕ → Prop} {p : Prog Q R α} {m : Run γ} (d : NoDraw p) (h : Sim δ J P (f <$> p) m) :
    Sim δ J (fun a y g => P (f a) y g) p m := by
  have k : ∀ p : Prog Q R α, NoDraw p → ((logged (f <$> p)).bind fun y => .ret (replay a₀ p y.2)) = p ∧
      Leaves (fun y => y.1 = f (replay a₀ p y.2)) (logged (f <$> p)) := fun p => by
    induction p with
    | ret a => exact fun _ => ⟨rfl, rfl⟩
    | draw => exact fun d => d.elim
    | ask x k ih =>
      refine fun d => ⟨congrArg _ (funext fun r => (bind_bind _ _ _).trans (Eq.trans ?_ (ih r (d r)).1)), fun r => leaves_bind ?_⟩
      · exact congrArg _ (funext fun y => congrArg Prog.ret (dif_pos rfl))
      · exact (ih r (d r)).2.mono fun y e => e.trans (congrArg f (by simp only [replay, dif_pos]))
  rw [← (k p d).1]
  exact (sim_leaves (sim_logged h) (k p d).2).left _ fun y z g ⟨a, b⟩ => b ▸ a
end Rime.Counted.Forgery
