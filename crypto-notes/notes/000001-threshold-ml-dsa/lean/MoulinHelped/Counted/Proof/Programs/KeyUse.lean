import MoulinHelped.Counted.Proof.Programs.KeyTries
open Cost Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Key
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinHelped.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open Shared.Gauss.Numbers (coin)
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' c'' : Code} {a b j m m' n n' n'' : ℕ}

theorem Ex.when {P : Prop} {_ : Decidable P} {p p' : Prog Q R β} {r : _root_.Cost.Rep β} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v p r c' n') (h'' : _root_.Cost.Ex E δ J v p' r c'' n'') :
    _root_.Cost.Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.dite (p := fun _ => p) (p' := fun _ => p') (f := fun _ => r) (f' := fun _ => r) (h := h) (h' := fun e => h' e.down)
    (h'' := fun _ => h'')
theorem Ex.into {p : Prog Q R β} {r r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c n) [s : _root_.Cost.Sub r r'] : _root_.Cost.Ex E δ J v p r' c n := h.mono s.out le_rfl
theorem refuse {r : _root_.Cost.Rep β} : _root_.Cost.Ex E δ J v (pure none) (maybe r) (.num 0) 1 := Ex.pure (h := ⟨_, _, rfl, rfl, le_rfl⟩)
instance evAddBlock {t : Attempts} {no τ ρ} [p : Fact (t.blocks.lookup no = none)] [p' : Fact (t.blocks.length < 2 ^ 260)]
    [h : Ev E v (t, no, τ) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both keyTries (_root_.Cost.both (sized 320) (table keyTry)))] :
    Ev E v (⟨t.blocks ++ [(no, τ)], t.mus⟩ : Attempts) keyTries (.comp addBlock_key.code c) (m + 2 ^ 10 + 1) :=
  h.useAs' s fun w => addBlock_key.spec E (t, no, τ) w p.out p'.out
instance evAddMu {t : Attempts} {no i τ mu ρ} [p : Fact (t.mus.length < 2 ^ 260)] [h : Ev E v (t.put no i τ, mu) ρ c m]
    [s : _root_.Cost.Sub ρ (_root_.Cost.both keyTries (sized 520))] :
    Ev E v (⟨(t.put no i τ).blocks, mu :: t.mus⟩ : Attempts) keyTries (.comp addMu_key.code c) (m + 2 ^ 11 + 1) :=
  h.useAs' s fun w => addMu_key.spec E (t.put no i τ, mu) w p.out
def fitted (x : α) : α := x
theorem fit_made (n : ℕ) (h : n ≤ 6) : Made 100 fun c => ∀ E (x : Vec n Fq) w, vec n x w → Ev E w x vecQ c (2 ^ 18) :=
  ⟨_, fun E x w p => ((refit (ev_id p)).as fun _ g => ⟨fun i => subFq.out _ _ (g.1 i), g.2.trans (by clear g p x; revert n; decide +kernel)⟩).le
    (by clear p x; revert n; decide +kernel), Sized.out.trans (by revert n; decide +kernel)⟩
instance evFit5 {x : Vec 5 Fq} {ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (vec 5)] :
    Ev E v (fitted x) vecQ (.comp (fit_made 5 (by decide)).code c) (m + 2 ^ 18 + 1) := h.useAs' s ((fit_made 5 (by decide)).spec E x)
instance evFit6 {x : Vec 6 Fq} {ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (vec 6)] :
    Ev E v (fitted x) vecQ (.comp (fit_made 6 le_rfl).code c) (m + 2 ^ 18 + 1) := h.useAs' s ((fit_made 6 le_rfl).spec E x)

abbrev Scene := Row × PK × Vec 6 Fq × Attempts × Cover
class Capped (C : Caps) : Prop where (blocks : C.blocks ≤ 2 ^ 260) (opens : C.opens ≤ 2 ^ 260)
instance {C} [h : Capped C] : Fact (C.blocks ≤ 2 ^ 260) := ⟨h.blocks⟩
instance {C} [h : Capped C] : Fact (C.opens ≤ 2 ^ 260) := ⟨h.opens⟩
variable (C : Caps)

theorem next2_eq (r pk T no i k t set) : MoulinMajority.Reduction.simulate C r pk T (.test no i k) (t, set) = (t.get no i).elim (pure none) fun τ =>
    (openedOf τ.stage).elim (pure none) fun z => (fun gv => some (gv, t.put no i
      ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, τ.y, .gated z.1 z.2.1 z.2.2 k gv⟩, set)) <$> sample (unif Moulin.Fp) := by
  simp only [MoulinMajority.Reduction.simulate]; rcases t.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> rfl
theorem next3_eq (r pk T no i t set) : MoulinMajority.Reduction.simulate C r pk T (.release no i) (t, set) = (t.get no i).elim (pure none) fun τ =>
    (gatedOf τ.stage).elim (pure none) fun z => z.1.2.2.elim (pure none) fun p => if p.c = z.2.1 then
      (fun acc => some (if acc then some (fitted (modq τ.y.1)) else none, t.put no i ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, τ.y, .done⟩, set)) <$>
        sample (coin (rate r z.2.2)) else pure none := by
  simp only [MoulinMajority.Reduction.simulate]; rcases t.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | ⟨_, _, _ | _⟩ | _⟩ <;> rfl
end MoulinHelped.Counted.Programs.Key
