import Frm.MacInst
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss

section mix
variable {H B A' C' A'' α : Type}
def rename (e : A'' → A') (T : Prog (H ⊕ A'') (B ⊕ C') α) : Prog (H ⊕ A') (B ⊕ C') α := match T with
  | .ret x => .ret x
  | .ask q k => .ask (match q with | .inl h => .inl h | .inr a => .inr (e a)) fun b => rename e (k b)
  | .coin d k => .coin d fun b => rename e (k b)
theorem run_rename {σ α : Type} (e : A'' → A') (a : Step σ H B) (b : Step σ A' C') (T : Prog (H ⊕ A'') (B ⊕ C') α) (s : σ) :
    (rename e T).run (two a b) s = T.run (two a fun s q => b s (e q)) s := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih => cases q <;> simp only [rename, run, ih] <;> rfl
  | coin d k ih => simp only [rename, run, ih]
end mix

variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
/-- **The dealer**: keys with distribution Ω, and all other coins with distribution D. -/
noncomputable def dealt (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Ω : Dist (Keys Pt K)) (D : Dist (Fix Pt R K X))
    (Z : Src Pt Pb X A C) :
    Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) (Unit ⊕ A) (View Pt R K X ⊕ C) where
  σ := (Keys Pt K × Cache Pb X × Fix Pt R K X) × Z.σ
  init := D.bind fun v => (dealM S cor x0 Ω v Z).init
  hon := (dealM S cor x0 Ω (fun _ => none, none) Z).hon
  adv s q := (dealM S cor x0 Ω (fun _ => none, none) Z).adv s (match q with | .inl _ => .inl .look | .inr a => .inr a)
def emb : EA Pt R L X O (Unit ⊕ A) → EA Pt R L X O (DN Pt R K X ⊕ A)
  | .inl x => .inl x
  | .inr (.inl (.inl _)) => .inr (.inl (.inl .look))
  | .inr (.inl (.inr a)) => .inr (.inl (.inr a))
  | .inr (.inr u) => .inr (.inr u)
noncomputable def dealerSim (S : Par Pt R K) (cor : Pt → Bool) (lam n : Nat) (D : Dist (Fix Pt R K X)) (A C : Type) :
    Simu (EA Pt R L X O (Unit ⊕ A)) (EC Pt R L X O (View Pt R K X ⊕ C)) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Option (Nat × Fix Pt R K X), none, drawStep (fun v q => step S cor lam A C v (emb q)) (D.map fun v => (n, v))⟩

section
variable (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat) (Ω : Dist (Keys Pt K)) (Z : Src Pt Pb X A C)
noncomputable def realSys : Step (RS Pt R K Pb L X O Z.σ) (BH Pt L X O ⊕ EA Pt R L X O (Unit ⊕ A))
    (BB Pb O ⊕ EC Pt R L X O (View Pt R K X ⊕ C)) :=
  two (engine S B lam n (dealM S B.cor B.x0 Ω (fun _ => none, none) Z)).hon fun s q =>
    (engine S B lam n (dealM S B.cor B.x0 Ω (fun _ => none, none) Z)).adv s (emb q)
noncomputable def start (v : Fix Pt R K X) : Dist (RS Pt R K Pb L X O Z.σ) :=
  (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v Z)).init
noncomputable def bx0 : Dist (BSt Pt Pb L X O × Z.σ) := ((box B).on Z).init
theorem real_step (D : Dist (Fix Pt R K X)) :
    (engine (L := L) S B lam n (dealt S B.cor B.x0 Ω D Z)).sys.step = realSys S B lam n Ω Z := by
  funext s q
  rcases q with q | (q | ((q | q) | q)) <;> rfl
omit [CommRing K] [Mod K X] [Mod K O] in
theorem mix_init {σ : Type} (D : Dist (Fix Pt R K X)) (I : Fix Pt R K X → Dist (DS Pt R K Pb X σ)) (f : RS Pt R K Pb L X O σ → Rat) :
    (((D.bind I).bind fun s => (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).map
      fun s => (((n, fun _ => {}) : Nat × (Pt → St Pt R Pb L X O)), s)).E f =
    D.E fun v => (((I v).bind fun s => (Dist.pure ([] : List (Pt × Msg Pt R L X O))).map fun t => (s, t)).map
      fun s => (((n, fun _ => {}) : Nat × (Pt → St Pt R Pb L X O)), s)).E f := by
  simp only [E_map, E_bind]
theorem real_init (D : Dist (Fix Pt R K X)) (f : RS Pt R K Pb L X O Z.σ → Rat) :
    Dist.E (α := RS Pt R K Pb L X O Z.σ) (engine (L := L) S B lam n (dealt S B.cor B.x0 Ω D Z)).init f =
      D.E fun v => (start S B lam n Ω Z v).E f := by
  exact mix_init n D (fun v => (dealM S B.cor B.x0 Ω v Z).init) f
theorem fixed {δ : Rat} {v : Fix Pt R K X}
    (h : Realizes δ (engine (L := L) S B lam n (dealM S B.cor B.x0 Ω v Z)) (sim S B.cor lam n v A C) ((box B).on Z)) {α : Type}
    (T : Prog (BH Pt L X O ⊕ EA Pt R L X O (Unit ⊕ A)) (BB Pb O ⊕ EC Pt R L X O (View Pt R K X ⊕ C)) α) (g : α → Rat) (hg : Test g) :
    (start S B lam n Ω Z v).E (fun s => (T.run (realSys S B lam n Ω Z) s).E fun r => g r.1) ≤
      (bx0 B Z).E (fun s => (T.run (simSys (fun v q => step S B.cor lam A C v (emb q)) ((box B).on Z).hon ((box B).on Z).adv)
        ((n, v), s)).E fun r => g r.1) + δ := by
  have := h α (rename emb T) g hg
  rw [Prog.out, Prog.out, sys_two, sys_two, E_map, E_map, E_bind, E_bind] at this
  simp only [run_rename] at this
  exact Rat.le_trans this (le_of_eq' (congrArg (· + δ) (E_map _ _ _)))
end

/-- **A dealer of shares and MACs, tags and openings realize F_open.** -/
theorem dealer_realizes (S : Par Pt R K) (B : BoxPar Pt X O) (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B) (hF : Free K O)
    {Ω : Dist (Keys Pt K)} {lam : Nat} {ε : Rat} (hG : Guess Ω lam ε) (hε : 0 ≤ ε) (n : Nat) (D : Dist (Fix Pt R K X))
    (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engine (L := L) S B lam n (dealt S B.cor B.x0 Ω D Z)) (dealerSim S B.cor lam n D A C) ((box B).on Z) := by
  intro α T g hg
  have hδ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  rw [Prog.out, Prog.out, real_step, E_map, E_map, E_bind, E_bind]
  refine Rat.le_trans (le_of_eq' (real_init S B lam n Ω Z D _)) ?_
  refine Rat.le_trans (E_mono _ fun v => fixed S B lam n Ω Z (mac_realizes S B hS hQ hL hF hG hε n v Z) T g hg) ?_
  rw [E_add, E_comm]
  have h1 := D.E_le_const (f := fun _ => (n : Rat) * ε) hδ fun _ _ => Rat.le_refl
  have h2 := E_mono (bx0 (L := L) B Z) fun s => before_draw (fun v q => step S B.cor lam A C v (emb q)) (D.map fun v => (n, v))
    ((box B).on Z).hon ((box B).on Z).adv T s g fun x => (hg x).1
  simp only [E_map] at h2
  refine Rat.le_trans (Rat.add_le_add_left.2 h1) (Rat.add_le_add_right.2 (Rat.le_trans h2 (le_of_eq' ?_)))
  refine Eq.trans ?_ (E_map _ _ _).symm
  refine E_congr _ fun s => congrArg (fun st => (T.run st (none, s)).E fun r => g r.1) ?_
  funext s q; cases q <;> rfl

end Frm.Mac
