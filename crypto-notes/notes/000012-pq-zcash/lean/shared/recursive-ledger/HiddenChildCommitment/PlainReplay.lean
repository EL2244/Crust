import HiddenChildCommitment.StepDown
import TowerProofs.ChildOracleProof
import HiddenChildCommitment.CommitValues
/-! Replay: Rn on plain rounds is a walk along the list of (message, coin). -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical Finset IP
open TowerProofs.CellExtract
open CompiledCircuits.HiddenVerifierText (Bd On Map)
variable {E α β : Type} (co : List K → E) (t : Text) (σ : ℕ → K)
def mw (s : Sp) : List K := (List.range' (256 * s.b + 168) 8).map σ
/-- the next round: its message, last step, the steps left -/
def nxt : List Sp → List K → Option (List K × Sp × List Sp)
  | [], _ => none
  | s :: l, b => if s.b = t.mb then none else if s.hi then some (b ++ mw σ s, s, l) else if s.cm = 0 ∧ s.ix = [] then nxt l (b ++ mw σ s) else none
def cw (s : Sp) : E := co ((List.range' (256 * s.b + 180) 4).map σ)
/-- p is made of rounds (message, coin) without tables, and returns a -/
inductive Pl : IP (List K) Cell α → List Sp → List Sp → α → Prop
  | ret {a l} : Pl (.ret a) l l a
  | rnd {n} {k : List K → E → IP (List K) Cell α} {l m s r l' a} : nxt t σ l [] = some (m, s, r) → s.cm = 0 → s.ix = [] → Pl (k m (cw co σ s)) r l' a → Pl (.send n fun m => chal (fun c => some (co (c 0).hi.l)) (k m)) l l' a
variable {co t σ} {φ : β → Prop} {μ : K}
theorem rn_nxt {p : IOP (List K) Cell (List K) β} {m s r} (h : ∃ k, Rd m true (s.cm ≠ 0) p k ∧ ∀ c, Sees σ s c → Rq t σ s.l (Rn t σ φ r μ []) (pos s (t.dp s.l) t.jm μ (sqw s c)) (k c)) : ∀ l b, nxt t σ l b = some (m, s, r) → Rn t σ φ l μ b p
  | u :: l, b, e => by
    rw [nxt] at e; rw [Rn]; split_ifs at e with x y z
    · cases e; rw [if_pos y, nx, if_neg x]; exact h
    · rw [if_neg y, nx, if_neg x]; exact ⟨z.1, z.2, rn_nxt h l _ e⟩
theorem Pl.rn {p : IP (List K) Cell α} {l l' a} (h : Pl co t σ p l l' a) {f : α → IOP (List K) Cell (List K) β} (k : Rn t σ φ l' μ [] (f a)) : Rn t σ φ l μ [] (p.andThen f) := by
  induction h with
  | ret => exact k
  | rnd e c x _ ih => exact rn_nxt ⟨_, by rw [c]; exact .snd (.snd .coin), fun y z => by simp only [pos, x, List.zipIdx_nil, List.flatMap_nil, Rq, if_true, z.2.1]; exact ih k⟩ _ _ e
/-! The end theorem of the step down to the child. -/
variable {ε : ℝ} (pc : List ℕ)
/-- No hash and no coin in it. The arithmetic rows make the oracle proof V accept on the words of the text; pc = columns of the port. -/
def Follows (t : Text) (A : (ℕ → K) → Prop) (V : IOP (List K) Cell (List K) (List K)) : Prop := ∀ σ, A σ → σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → Rn t σ (· = pc.map σ) t.sp 0 [] V
theorem child_end {T cap find m} (h : check t T cap find m = true) (k : t.mi < 8) {A V Ψ}
    (hA : ∀ (Lg : Leaf.Calls) (c : Cf) w, (∀ u lf k p q lo hi, Lg u lf k p q lo hi → c u lf k p q = (lo, hi)) → Tb Lg T cap w → (∀ r ∈ t.rows, r.Holds (w ∘ m.c)) → A (w ∘ m.c)) (s : V.Safe ε Ψ []) (H2 : Follows pc t A V) (e : 1 / 2 ^ 192 ≤ ε)
    {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × Cell) γ) (hQ : ∀ ω, (P.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ Down t A (fun σ U => Ψ U (pc.map σ)) T cap m (bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  stepC h hA (link (le_trans (by positivity) e) k (φ := fun σ x => x = pc.map σ) (fun _ _ x σ y => have ⟨_, a, b⟩ := x σ y.1 y.2; a ▸ b) _ _ _ _ V _ fun σ _ y => ⟨s, H2 σ y.2 y.1⟩) e q P hQ
#print axioms child_end
end CompiledCircuits.IndexedVerifierText
