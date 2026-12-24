import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Joined.Proof.Session.Basics
-- A copy of `Glaze.Joined.Proof.Session.StepsReal` at the constants of ML-DSA-87.
/-! # Sessions: how the real layer acts, and potentials along runs that keep a discipline -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {ok : Q → σ → Prop}
  {P : α → σ → Prop} {P' : β → σ → Prop}
/-- Under the host `h`, each call meets `ok` in the state where it is made, and the result meets `P` with the last state. -/
def Obeys (h : (x : Q) → σ → PMF (R x × σ)) (ok : Q → σ → Prop) (P : α → σ → Prop) : Prog Q R α → σ → Prop
  | .ret a, s => P a s
  | .draw p k, s => ∀ b ∈ p.support, Obeys h ok P (k b) s
  | .ask x k, s => ok x s ∧ ∀ r ∈ (h x s).support, Obeys h ok P (k r.1) r.2
theorem Obeys.bind {p : Prog Q R α} {f : α → Prog Q R β} {s} (hp : Obeys h ok P p s) (hf : ∀ a s, P a s → Obeys h ok P' (f a) s) :
    Obeys h ok P' (p >>= f) s := by
  induction p generalizing s with
  | ret a => exact hf a s hp
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ⟨hp.1, fun r hr => ih r.1 (hp.2 r hr)⟩
theorem Obeys.mono {P₂ : α → σ → Prop} {p : Prog Q R α} {s} (hp : Obeys h ok P p s) (i : ∀ a s, P a s → P₂ a s) : Obeys h ok P₂ p s := by
  induction p generalizing s with
  | ret a => exact i a s hp
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ⟨hp.1, fun r hr => ih r.1 (hp.2 r hr)⟩
theorem Runs.obeys {ok' : Q → Prop} {P₀ : α → Prop} {J : σ → Prop} {p : Prog Q R α} (hp : Runs ok' P₀ p)
    (hh : ∀ x s, ok' x → J s → ok x s ∧ ∀ r ∈ (h x s).support, J r.2) {s} (hs : J s) : Obeys h ok (fun a s => P₀ a ∧ J s) p s := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw l k ih => exact fun b _ => ih b (hp b) hs
  | ask x k ih => exact ⟨(hh x s hp.1 hs).1, fun r hr => ih r.1 (hp.2 _) ((hh x s hp.1 hs).2 r hr)⟩
theorem Obeys.serve {k : (x : Q') → τ → Prog Q R (R' x × τ)} {I : τ → σ → Prop}
    (hk : ∀ x t s, I t s → Obeys h ok (fun r s => I r.2 s) (k x t) s) (p : Prog Q' R' α) {t s} (hs : I t s) :
    Obeys h ok (fun r s => I r.2 s) (p.serve k t) s := by
  induction p generalizing t s with
  | ret a => exact hs
  | draw l f ih => exact fun b _ => ih b hs
  | ask x f ih => exact (hk x t s hs).bind fun r _ hr => ih r.1 hr
/-- A potential with a part `F` that reads the cost that is left, along a run that keeps the discipline. -/
theorem Obeys.potential {c : Q → ℕ} {Ψ : σ → ℝ≥0∞} {F : ℕ → ℝ≥0∞} {Inv : ℕ → σ → Prop}
    (hi : ∀ x s n, c x ≤ n → ok x s → Inv n s → ∀ r ∈ (h x s).support, Inv (n - c x) r.2)
    (hh : ∀ x s n, c x ≤ n → ok x s → Inv n s → mean (h x s) (fun r => Ψ r.2) + F (n - c x) ≤ Ψ s + F n)
    {p : Prog Q R α} {n s} (hp : Obeys h ok P p s) (hc : Costs c p n) (hs : Inv n s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s + F n := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) (hc b hb) hs)
  | ask x k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 r hr) (hc.2 _) (hi x s n hc.1 hp.1 hs r hr)).trans
      ((mean_add_const ..).le.trans (hh x s n hc.1 hp.1 hs)))
/-- A potential that no allowed call raises in the mean, on the states of an invariant. -/
theorem Runs.potential {ok' : Q → Prop} {P₀ : α → Prop} {Ψ : σ → ℝ≥0∞} {J : σ → Prop} {p : Prog Q R α} (hp : Runs ok' P₀ p)
    (hh : ∀ x s, ok' x → J s → (∀ r ∈ (h x s).support, J r.2) ∧ mean (h x s) (fun r => Ψ r.2) ≤ Ψ s) {s} (hs : J s) :
    mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hs)
  | ask x k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 _) ((hh x s hp.1 hs).1 r hr)).trans (hh x s hp.1 hs).2)
/-- The result of a run meets the test of results, under any host. -/
theorem Runs.result {ok' : Q → Prop} {P₀ : α → Prop} {p : Prog Q R α} (hp : Runs ok' P₀ p) {s : σ} :
    ∀ r ∈ (lawWith h p s).support, P₀ r.1 := fun r hr => (hp.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial r hr).1
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (k : Public)
/-! ## The watched run under the random oracles -/
/-- The distributions of the answers of all oracles. -/
def laws (Γ : Setting) : (x : Bytes ⊕ Ora Γ) → PMF (Hashes Γ x) | .inl _ => Common.unif Out | .inr z => z.law
abbrev Seen (Γ : Setting) := (Real Γ × Watch Γ) × Tab (Hashes Γ)
/-- The watched real layer over the table of the oracles. -/
def watchHost : (y : Inner Γ) → Seen Γ → PMF (y.Ans × Seen Γ) := under (ro (laws Γ)) (watched U k)
theorem mem_watchHost {y : Inner Γ} {s : Seen Γ} {r} (hr : r ∈ (watchHost U k y s).support) :
    ((r.1, r.2.1.1), r.2.2) ∈ (lawWith (ro (laws Γ)) (real k y s.1.1) s.2).support ∧ r.2.1.2 = s.1.2.note U s.1.1 r.2.1.1 y r.1 := by
  obtain ⟨x, hx, rfl⟩ := mem_under.1 hr
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hx
  exact ⟨hv, rfl⟩
theorem mean_watchHost (y : Inner Γ) (s : Seen Γ) (φ : y.Ans × Seen Γ → ℝ≥0∞) : mean (watchHost U k y s) φ =
    mean (lawWith (ro (laws Γ)) (real k y s.1.1) s.2) fun r => φ (r.1.1, (r.1.2, s.1.2.note U s.1.1 r.1.2 y r.1.1), r.2) := by
  simp only [watchHost, under, watched, mean_map, mean_lawWith_map]
/-- A bound for each key and deal bounds the chance of a stop. -/
theorem stopped_le (n : Numbers) (B : Adversary (scheme Γ) (Forgery (types Γ))) (c : Cause Γ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ k d K, mean (lawWith (watchHost U k) (outer U n.Qa n.Qs k B d K) ((real₀ k d K, watch₀ U K), fun _ => none))
      (fun r => ind (r.2.1.2.stop = some c)) ≤ .ofReal e) : stopped n U B c ≤ e := by
  have env : (world Γ).env = Env.random (laws Γ) := congrArg Env.random (funext fun x => by cases x <;> rfl)
  have eq (p : OnHashes Γ Prop) : (world Γ).Pr p = (Env.random (laws Γ)).Pr p := congrArg (fun E : Env _ (Hashes Γ) => E.Pr p) env
  refine (eq _).trans_le (Env.pr_le_ofReal _ he ?_)
  refine (Env.law_true ..).trans_le ((mean_pure ..).trans_le ?_)
  refine (mean_lawWith_map (ro (laws Γ)) (fun r : Prop × Tab (Hashes Γ) => ind r.1) _ (watchedRun n U B) fun _ => none).trans_le ?_
  rw [watchedRun]
  simp only [mean_lawWith_sample_seq]
  refine mean_le _ fun a _ => mean_le _ fun d _ => mean_le _ fun K _ => le_trans (le_of_eq ?_) (h (keyOf d a).pub d K)
  rw [mean_lawWith_seq]
  simp only [mean_lawWith_pure]
  rw [mean_lawWith_serve]; rfl

/-! ## Frames of the real layer -/
/-- The check calls no oracle. -/
theorem runs_check (c) (x : Ask Γ) (z : Pools Γ) : Runs (fun _ => False) (fun _ => True) (check c x z) :=
  Runs.elim (fun _ => trivial) fun p _ => Runs.map (runs_poolServe (fun _ _ => Runs.sample _) (fun _ _ _ => Runs.sample _) p c x)
theorem runs_link {α : Type} {ok : Bytes ⊕ Ora Γ → Prop} {P : α → Prop} {p : Calls Γ α} (hp : Runs (Sum.elim ok fun _ => True) P p)
    (i) (z : Pools Γ) : Runs ok (fun r => P r.1) (p.serve (link i) z) := by
  refine (hp.serve (J := fun _ => True) (fun x z' hx _ => ?_) trivial).mono (fun _ h => h) fun _ h => h.1
  rcases x with x | x
  · exact Runs.map ⟨hx, fun _ => trivial⟩
  · exact (runs_check (some i) x z').mono (fun _ h => h.elim) fun _ h => h
/-- The points whose answers are not digests. -/
def Quiet : Bytes ⊕ Ora Γ → Prop | .inl _ | .inr (.cellPad ..) | .inr (.mask ..) => True | _ => False
/-- The calls that ask no typed oracle in the open and draw no seed. -/
def Inner.calm : Inner Γ → Prop | .ora _ | .act _ (.ora _) | .act _ (.commit ..) => False | _ => True
theorem runs_members {Q α : Type} {R : Q → Type} {ok : Q → Prop} (S : Finset (Party Γ.ρ)) (d : α) {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Runs ok (fun _ => True) (f l)) : Runs ok (fun _ => True) (forMembers S d f) :=
  (Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun _ => h l) fun _ => Runs.pure trivial).mono (fun _ h => h) fun _ _ => trivial
/-- A calm call asks only quiet points and keeps all seeds. -/
theorem real_calm (y : Inner Γ) (hy : y.calm) (s : Real Γ) :
    Runs Quiet (fun r => ∀ l, (r.2.vault l).seed = (s.vault l).seed) (real k y s) := by
  rcases y with x | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact Runs.map ⟨trivial, fun _ _ => rfl⟩
  · exact hy.elim
  · exact Runs.map ((runs_check c x _).mono (fun _ h => h.elim) fun _ _ _ => rfl)
  refine Runs.map ((runs_link (P := fun r => r.2.seed = (s.vault i).seed) ?_ i _).mono (fun _ h => h) fun r h l => ?_)
  swap
  · by_cases e : l = i
    · subst e; simpa using h
    · simp [update_of_ne e]
  cases x with
  | ora | commit => exact hy.elim
  | hash | tag | link | check => exact ⟨trivial, fun _ => rfl⟩
  | prove => exact ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩
  | «open» => exact rfl
  | join id S B => exact Runs.call_bind trivial fun _ => Runs.ite (fun _ => Runs.sample_bind fun _ => ⟨trivial, fun _ => rfl⟩) fun _ => rfl
  | score id S B n c =>
    refine Runs.call_bind trivial fun E => ?_
    split
    · exact fun _ => rfl
    · exact rfl
  | respond =>
    refine Runs.bind (P := fun _ => True) ?_ fun _ _ => rfl
    unfold masks
    exact (runs_members _ _ fun l => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.pure trivial
/-- Commit draws a seed, asks for its commitment, and then asks only quiet points. -/
theorem real_commit (i id S B b) (s : Real Γ) : ∃ f : B32 → Dig → OnHashes Γ ((Dig × Block Γ (Pad 11)) × Real Γ),
    real k (.act i (.commit id S B b)) s = (sample (Common.unif B32) >>= fun sd =>
      call (R := Hashes Γ) (.inr (.padCommit id i b sd)) >>= f sd) ∧ ∀ sd cm, Runs Quiet (fun r => r.1.1 = cm ∧
        ∀ l, (r.2.vault l).seed = if l = i then update (s.vault i).seed (id, b) sd else (s.vault l).seed) (f sd cm) := by
  obtain ⟨f, e, hf⟩ : ∃ f : B32 → Dig → Calls Γ ((Dig × Block Γ (Pad 11)) × Vault Γ), operate k i (.commit id S B b) (s.vault i) =
      (sample (Common.unif B32) >>= fun sd => ora (.padCommit id i b sd) >>= f sd) ∧ ∀ sd cm, Runs (Sum.elim Quiet fun _ => True)
        (fun r => r.1.1 = cm ∧ r.2.seed = update (s.vault i).seed (id, b) sd) (f sd cm) := by
    refine ⟨_, rfl, fun sd cm => ?_⟩
    refine Runs.call_bind trivial fun w => Runs.bind (Runs.each (P := fun _ _ => True) fun n => ?_) fun _ _ => ⟨rfl, rfl⟩
    split
    · exact fun _ => ⟨trivial, fun _ => trivial⟩
    · trivial
  refine ⟨fun sd cm => (fun r => (r.1.1, ⟨update s.vault i r.1.2, r.2⟩)) <$> (f sd cm).serve (link i) s.pools, by rw [real, e]; rfl,
    fun sd cm => Runs.map ((runs_link (hf sd cm) i _).mono (fun _ h => h) fun r h => ⟨h.1, fun l => ?_⟩)⟩
  split_ifs with e
  · subst e; simpa using h.2
  · simp [update_of_ne e]
theorem real_ora (y : Inner Γ) (z) (hy : y = .ora z ∨ ∃ i, y = .act i (.ora z)) (s : Real Γ) :
    ∃ e : y.Ans = z.Ans, real k y s = (fun v => (cast e.symm v, s)) <$> call (R := Hashes Γ) (.inr z) := by
  rcases hy with rfl | ⟨i, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    change Prog.ask _ (fun v => Prog.ret (v, (⟨update s.vault i (s.vault i), s.pools⟩ : Real Γ))) = _
    rw [update_eq_self]; rfl
/-- A program that asks only quiet points leaves the table as it was at all other points. -/
theorem quiet_table {α : Type} {P : α → Prop} {p : OnHashes Γ α} (hp : Runs Quiet P p) (T : Tab (Hashes Γ)) :
    ∀ r ∈ (lawWith (ro (laws Γ)) p T).support, P r.1 ∧ ∀ x, ¬ Quiet x → r.2 x = T x :=
  hp.law (J := fun T' : Tab (Hashes Γ) => ∀ x, ¬ Quiet x → T' x = T x) (fun x T' hx hT r hr y hy => by
    rw [(mem_ro _ hr).1, update_off fun e : y = x => hy (e ▸ hx)]; exact hT y hy) fun _ _ => rfl

end Glaze.Game.Joined.Sess
