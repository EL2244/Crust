import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreKeep
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimScoreRun` at the constants of ML-DSA-87.
/-! # The step Score: two first runs side by side, and the second run of the simulator -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {σ τ : Type} (k : Public) (S : Finset (Party Γ.ρ)) (B : Order Γ) (id : B32) (b : ℕ) (v : View Γ)
  (seeds : Party Γ.ρ → B32) (gap : Fin B.K → (Party Γ.ρ → Score) → Score)

/-- The table holds all that the program reads on its way to `x`. -/
def Fixed {α : Type} (p : Reads Γ α) (x : α) (T : Tab (Hashes Γ)) : Prop := ∀ T', Grows T T' → lawWith (ro laws) p T' = .pure (x, T')
theorem Fixed.mono {α : Type} {p : Reads Γ α} {x T T'} (h : Fixed p x T) (g : Grows T T') : Fixed p x T' :=
  fun _ g' => h _ (grows_trans g g')
/-- One attempt on both sides: one challenge, and scores that differ by the gap of the drawn shares. -/
def Pass (mu : Bytes) (n : Fin B.K) (x y : Option Chal × Score) (a : Cells Γ) : Prop :=
  y.1 = x.1 ∧ Fixed (pick k S B id b v seeds mu n) x.1 a.1 ∧ (x.1 = none → x.2 = 0) ∧
    (x.1 ≠ none → ∃ u, a.2 (id, B.number b n) = some u ∧ y.2 = x.2 + gap n u)
/-- The block on both sides. -/
def Outcome (x y : Option (Fin B.K → Option Chal × Score)) (a : Cells Γ) : Prop :=
  Fixed (first k S id b v seeds) none a.1 ∧ x = none ∧ y = none ∨ ∃ mu x' y', Fixed (first k S id b v seeds) (some mu) a.1 ∧
    x = some x' ∧ y = some y' ∧ ∀ n, Pass k S B id b v seeds gap mu n (x' n) (y' n) a
/-- The host reads the oracles from the cells, and answers a score by `f` of the shares plus a draw. -/
structure Serves (h : (x : Op Γ) → σ → PMF (x.Ans × σ)) (e : Cells Γ → σ) (f : Fin B.K → (Party Γ.ρ → Score) → Score)
    (ν : Fin B.K → Chal → PMF ℤ) : Prop where
  read : ∀ {α : Type} (p : Reads Γ α) T u, lawWith h (p.via asOp) (e (T, u)) = (lawWith (ro laws) p T).map fun r => (r.1, e (r.2, u))
  score : ∀ (n : Fin B.K) ch a, lawWith h (op (.score id S B (B.number b n) ch)) (e a) =
    (dealt S B (id, B.number b n) a.2).bind fun u => (ν n ch).map fun x : ℤ => (f n u.1 + x, e (a.1, u.2))
variable {k S B id b v seeds gap} {h : (x : Op Γ) → σ → PMF (x.Ans × σ)} {h' : (x : Op Γ) → τ → PMF (x.Ans × τ)} {e : Cells Γ → σ}
  {e' : Cells Γ → τ} {f f' ν}
theorem coupled_reads (H : Serves S B id b h e f ν) (H' : Serves S B id b h' e' f' ν) {α : Type} {p : Reads Γ α} (sure : Sure p)
    (a : Cells Γ) : Coupled (fun r r' => ∃ T, r.2 = e (T, a.2) ∧ r'.2 = e' (T, a.2) ∧ r'.1 = r.1 ∧ Grows a.1 T ∧ Fixed p r.1 T) 1 0
      (lawWith h (p.via asOp) (e a)) (lawWith h' (p.via asOp) (e' a)) := by
  rw [H.read p a.1 a.2, H'.read p a.1 a.2]
  exact coupled_maps _ fun r hr => ⟨r.2, rfl, rfl, rfl, replay laws sure.out a.1 r hr⟩
theorem coupled_pass (H : Serves S B id b h e f ν) (H' : Serves S B id b h' e' f' ν) (hf : ∀ n u, f' n u = f n u + gap n u) (mu) (n : Fin B.K)
    (a : Cells Γ) : Coupled (fun r r' => ∃ a', r.2 = e a' ∧ r'.2 = e' a' ∧ Later B id b a a' ∧ Pass k S B id b v seeds gap mu n r.1 r'.1 a') 1 0
      (lawWith h (pass k S B id b v seeds mu n) (e a)) (lawWith h' (pass k S B id b v seeds mu n) (e' a)) := by
  rw [pass, lawWith_seq, lawWith_seq]
  refine Coupled.bind' (coupled_reads H H' (sure_pick ..) a) ?_
  rintro ⟨_, _⟩ ⟨c, _⟩ ⟨T, rfl, rfl, rfl, g, fix⟩
  rcases c with _ | c
  · exact Coupled.pure ⟨(T, a.2), rfl, rfl, ⟨g, .refl _, fun _ _ => rfl⟩, rfl, fix, fun _ => rfl, fun z => (z rfl).elim⟩
  simp only [Option.elim_some, lawWith_map, H.score, H'.score, PMF.map_bind, PMF.map_comp]
  refine Coupled.bind' (coupled_self _) ?_
  rintro u _ ⟨rfl, hu⟩
  refine coupled_maps _ fun x _ => ⟨(T, u.2), rfl, rfl, ⟨g, (ro_grows hu).1, fun y hy => ?_⟩, rfl, fix, nofun,
    fun _ => ⟨u.1, (ro_grows hu).2, ?_⟩⟩
  · rw [(mem_ro _ hu).1]; simp [update_of_ne, hy n]
  · simp only [Function.comp, hf]; ring
theorem coupled_scoring (H : Serves S B id b h e f ν) (H' : Serves S B id b h' e' f' ν) (hf : ∀ n u, f' n u = f n u + gap n u) (a : Cells Γ) :
    Coupled (fun r r' => ∃ a', r.2 = e a' ∧ r'.2 = e' a' ∧ Later B id b a a' ∧ Outcome k S B id b v seeds gap r.1 r'.1 a') 1 0
      (lawWith h (scoring k S B id b v seeds) (e a)) (lawWith h' (scoring k S B id b v seeds) (e' a)) := by
  rw [scoring, lawWith_seq, lawWith_seq]
  refine Coupled.bind' (coupled_reads H H' (sure_first ..) a) ?_
  rintro ⟨_, _⟩ ⟨m, _⟩ ⟨T, rfl, rfl, rfl, g, fix⟩
  have le : Later B id b a (T, a.2) := ⟨g, .refl _, fun _ _ => rfl⟩
  rcases m with _ | mu
  · exact Coupled.pure ⟨(T, a.2), rfl, rfl, le, .inl ⟨fix, rfl, rfl⟩⟩
  simp only [Option.elim_some, lawWith_map]
  refine Coupled.map (coupled_mono (coupled_loop e e' Later.refl Later.trans (P := Pass k S B id b v seeds gap mu)
    (fun n x y a a' le p => ⟨p.1, p.2.1.mono le.1, p.2.2.1, fun z => let ⟨u, hu, w⟩ := p.2.2.2 z; ⟨u, le.2.1 _ _ hu, w⟩⟩)
    (coupled_pass H H' hf mu) (T, a.2)) ?_)
  rintro r r' ⟨a', e₁, e₂, le', p⟩
  exact ⟨a', e₁, e₂, le.trans _ _ _ le', .inr ⟨mu, _, _, fix.mono le'.1, rfl, rfl, p⟩⟩
/-- The second run reads what the tables hold, and takes each score from the first run less the gap. -/
theorem replay_scoring {w : σ} {a : Cells Γ} {x y} (out : Outcome k S B id b v seeds gap x y a)
    (read : ∀ {α : Type} (p : Reads Γ α) z, Fixed p z a.1 → lawWith h (p.via asOp) w = .pure (z, w))
    (score : ∀ y' ∈ y, ∀ (n : Fin B.K) ch u, a.2 (id, B.number b n) = some u →
      lawWith h (op (.score id S B (B.number b n) ch)) w = .pure ((y' n).2 - gap n u, w)) :
    lawWith h (scoring k S B id b v seeds) w = .pure (x, w) := by
  rcases out with ⟨fix, rfl, -⟩ | ⟨mu, x, y, fix, rfl, rfl, p⟩ <;> rw [scoring, lawWith_seq, read _ _ fix, PMF.pure_bind]
  · rfl
  rw [Option.elim_some, lawWith_map, lawWith_each_pure (v := x) fun n => ?_, PMF.pure_map]
  obtain ⟨-, fix, zero, some⟩ := p n
  rw [pass, lawWith_seq, read _ _ fix, PMF.pure_bind]
  generalize x n = z at zero some
  rcases z with ⟨_ | c, o⟩
  · cases zero rfl; rfl
  · obtain ⟨u, hu, w⟩ := some nofun
    rw [Option.elim_some, lawWith_map, score y rfl n c u hu, PMF.pure_map, w, add_sub_cancel_right]

end Glaze.Game.Hybrid.Scoring
