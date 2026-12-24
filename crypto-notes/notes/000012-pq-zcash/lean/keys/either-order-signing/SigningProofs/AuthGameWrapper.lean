import SigningProofs.Authority
import RerandomisableKeys.GameProof
/-! What the games on accounts share: the fixed hashes, the unopened keys, and the row that a reduction picks. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.Safe DecisionTreeGames Classical Function
/-- all that is neither a key nor Hc: hashes, the signer's other oracles, kap0, the recursive design's words (fixed, then averaged) -/
structure HashEnv (W : Type) (Sg : Sig) (n : ℕ) where
  o : Ops W
  z0 : Sg.Mu
  enc : Sg.Hh → List W
  kd : W → ℕ → Sg.VK → W
  mu : W → W → ℕ → W → Sg.Mu
  sr : Sg.Mu → W → Sg.Mu → W → W → ℕ → Sg.Mu
  r : W → Sg.Mu → ℕ → Sg.X
  rnd : W → Sg.Y → Sg.VK
  slt : Sg.Mu → Sg.X → W × W
  sa : Sg.Mu → ℕ → Sg.Mu
  co : Sg.Mu → W → Sg.Mu → Sg.Mu
  rh : Sg.Mu → Sg.Mu → Sg.Mu
  (K0 kap0 : Fin n → Sg.Mu)
  uw : Fin n → W
  kl : W → W → Sg.X → Sg.Kl  -- the trial that class pid and build bd run (it may read r)
  stop : Sg.Y → Sg.Kl → Sg.O → Bool
  lc : ℕ
variable {W : Type} [DecidableEq W] {Sg : Sig} {n : ℕ} (κ : HashEnv W Sg n) (G : Cls W)
@[reducible] noncomputable def HashEnv.env (t : Fin n → Sg.Y) : Env W :=
  { Sg.toLin, κ with Z := Sg.Mu, I := Fin n, Rp := Unit, t, core := fun _ _ _ _ _ _ => () }
/-- unopened slots that are keys -/
noncomputable def shutOf (t : Fin n → Sg.Y) (op : List (Fin n)) : List (Fin n) := (List.finRange n).filter fun i => i ∉ op ∧ Sg.val (t i)
/-- the first triple (group, row, key) in the order of the lists that meets p, and (0, 0, d) if there is none -/
noncomputable def firstRow {I : Type} (c T : ℕ) (shut : List I) (d : I) (p : ℕ × ℕ × I → Prop) : ℕ × ℕ × I :=
  ((List.range c ×ˢ List.range T ×ˢ shut).find? fun a => decide (p a)).getD (0, 0, d)
theorem firstRow_spec {I : Type} {c T : ℕ} {shut : List I} {d : I} {p : ℕ × ℕ × I → Prop} (r : ∀ a, p a → a.1 < c ∧ a.2.1 < T ∧ a.2.2 ∈ shut)
    (h : ∃ a, p a) : p (firstRow c T shut d p) := by
  obtain ⟨⟨j, m, i⟩, a⟩ := h
  unfold firstRow
  cases e : (List.range c ×ˢ List.range T ×ˢ shut).find? fun a => decide (p a) with
  | some b => exact of_decide_eq_true (List.find?_some (p := fun a => decide (p a)) e)
  | none => exact absurd (decide_eq_true a) (List.find?_eq_none.1 e _ (by simpa [List.mem_product] using r _ a))
/-- of two candidates the search returns the earlier -/
theorem firstRow_first : firstRow 2 2 [5, 7] 0 (fun a => a = (1, 0, 5) ∨ a = (0, 1, 7)) = (0, 1, 7) := by
  unfold firstRow; simp only [← Bool.decide_or]; rw [show (fun a : ℕ × ℕ × ℕ => @decide _ (propDecidable (a = (1, 0, 5) ∨ a = (0, 1, 7)))) = fun a => decide (a = (1, 0, 5) ∨ a = (0, 1, 7)) from funext fun _ => decide_eq_decide.2 Iff.rfl]
  decide
/-- a row that opens a shut key never called at its mu; found with no query -/
def Pick {E : Env W} (x : Run E) (p : ℕ × ℕ × E.I) : Prop := p.1 < x.c E ∧ p.2.1 < G.T ∧ p.2.2 ∈ x.shut ∧
  ((x.ev p.1).l.row p.2.1).ak E G = ak E G p.2.2 ∧
  ¬ ∃ y ∈ x.hist, y.i = p.2.2 ∧ y.called E G ∧ y.mu E G = muOf E G G.pid p.2.1 ((x.ev p.1).vk p.2.1) (x.b.g E G p.1)
end EitherOrderSigning
