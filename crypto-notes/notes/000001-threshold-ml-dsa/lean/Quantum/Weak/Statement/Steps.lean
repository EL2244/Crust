import Quantum.Weak.Statement
/-! # Steps from weak tests to reductions

Steps that a reduction takes from the finds of a tested run to its own chance of acceptance. At a pass above 0 the run reads
the host's answers on the set, so a reduction must hold them. It need not hold the answers at classical calls that end the run. -/
noncomputable section
namespace Quantum.Weak
open Classical Common Textbook Puncture

/-- The union bound on the output of one reporter, which tests the whole set. -/
def Splits : Prop := Puncture.Each fun L E i A _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (part : ι → L.σ → _ → Prop) cl hit stop w,
  (∀ s x, hit s x → ∃ e, part e s x) → chance L E i (reporter L A cl hit stop w) (Shows hit) ≤
    ∑ e, chance L E i (reporter L A cl hit stop w) (Shows (part e))
/-- The reporter for a part W may stop at a call after which W stays empty, such as the exposure of its secret. -/
def Stops : Prop := Puncture.Each fun L E i A _ _ _ _ _ _ _ => ∀ cl (W hit stop halt : L.σ → _ → Prop) (dead : L.σ → Prop) w,
  0 ≤ w → w ≤ 1 → (∀ s x, dead s → ¬ W s x) → (∀ x s, dead s ∨ halt s x → Leaves (fun r => dead r.2) (L.host x s)) →
  chance L E i (reporter L A cl hit stop w) (Shows W) = chance L E i (reporter L A cl hit (fun s x => stop s x ∨ halt s x) w) (Shows W)
/-- A tested run does not change under a map of states that the code and the sets respect, and a host g below it joins the
host above. So a key may move between the game's state and a challenger. -/
def Moves : Prop := ∀ (Q G α β σ : Type) (R : Q → Type) (RG : G → Type) (S : Regs) (h : (x : Q) → σ → Prog G RG (R x × σ))
  (fin : α → σ → Prog G RG β) hit stop w (t : Tree S Q R α) s,
  (∀ (τ : Type) (e : τ → σ) h' u, (∀ x u, h x (e u) = Prod.map id e <$> h' x u) → e u = s →
    weak h' (fun a u => fin a (e u)) (fun u => hit (e u)) (fun u => stop (e u)) w t u = weak h fin hit stop w t s) ∧
  ∀ (G' τ : Type) (RG' : G' → Type) (g : (y : G) → τ → Prog G' RG' (RG y × τ)) u,
    (weak h fin hit stop w t s).serve g (fun v _ => .ret v) u =
      weak (Law.nest h g) (fun a z => Prod.fst <$> (fin a z.1).serve g z.2) (fun z => hit z.1) (fun z => stop z.1) w t (s, u) ∧
    ∀ cl, (wreport h cl hit stop w t s).serve g (fun v u => .ret (v.map fun y => (y.1, y.2, u))) u =
      wreport (Law.nest h g) cl (fun z => hit z.1) (fun z => stop z.1) w t (s, u)
/-- A reporter does not read the host at classical calls that end it, such as the exposure of a challenge, and its output
follows a map of states. -/
def Unseen : Prop := ∀ (Q G α σ : Type) (R : Q → Type) (RG : G → Type) (S : Regs) (h : (x : Q) → σ → Prog G RG (R x × σ))
  cl (hit stop : σ → Q → Prop) w (t : Tree S Q R α) ψ,
  (∀ h' (o c : Q → Bool) q d n s, t.Caps c (Law.Plain o · 1) q d n → (∀ x s, o x ∨ ¬ hit s x ∧ ¬ stop s x → h' x s = h x s) →
    ∀ (E : Env G RG) P, pr (E.law ((wreport h' cl hit stop w t s).shadow ψ)) P = pr (E.law ((wreport h cl hit stop w t s).shadow ψ)) P) ∧
  ∀ (τ : Type) (e : τ → σ) h' u, (∀ x u, h x (e u) = Prod.map id e <$> h' x u) →
    Option.map (Prod.map id e) <$> (wreport h' cl (fun u => hit (e u)) (fun u => stop (e u)) w t u).shadow ψ =
      (wreport h cl hit stop w t (e u)).shadow ψ
def StepsClaim : Prop := Splits ∧ Stops ∧ Moves ∧ Unseen
end Quantum.Weak
