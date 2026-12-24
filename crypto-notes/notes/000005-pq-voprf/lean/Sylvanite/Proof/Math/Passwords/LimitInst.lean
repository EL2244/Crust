import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Proof.Math.Passwords.InstAll
/-! The OPRF's terms for environments that stop after `R` refused responses. -/
open ENNReal
namespace Sylvanite
open Final Final.Model Final.Uc Sylvanite.Comp Nizk Quantum

theorem Comp.run_sim_spends {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {w : ∀ q, R q → ℕ} {Φ}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} (I : ℕ → σ → Prop)
    (step : ∀ q m s, (∀ r, w q r ≤ m) → I m s → h q s = h' q s ∧ (h q s).All fun o => I (m - w q o.1) o.2)
    {c : Comp Q R α} {m} (hc : c.Spends w Φ m) (g : ∀ q, τ → PMF (R' q × τ)) {s} (hs : I m s) (t) :
    (c.sim h s).run g t = (c.sim h' s).run g t := by
  induction c generalizing m s t with
  | pure => rfl
  | query q k ih =>
    obtain ⟨e, a⟩ := step q m s (fun r => (hc r).1) hs
    simp only [sim_query, run_bind, ← e]
    exact bind_congr_support _ fun o ho => ih _ (hc _).2 (a.run g t o ho) _
  | sample p k ih => simp only [sim_sample, run_sample, fun b => ih b (hc b) hs]

namespace Final.Uc
variable {Q O Leak Leak' α : Type} {R : Q → Type} {M : Model Q R} {W : World Q R O} {free free' : Q → Prop}
  (S : Scheme Q R Leak) (X : Simulator M W Leak)

theorem ideal_stops (v) {Z : Env M free Leak α} {n : ℕ} (h : Stops Z n) : ideal S X v ⊤ Z = ideal S X v n Z := by
  simp only [ideal, Model.run, run_map]
  congr 1; funext s; congr 2
  refine run_sim_spends (fun m (s : X.σ × Fn) => s.2.rejected + m ≤ n) ?_ h _ (by simp) _
  rintro (q | q) m ⟨t, f⟩ l e
  · exact ⟨rfl, (sim_rejected X (.inl q) (t, f)).mono fun o e' => by simp_all [refused]⟩
  have x : wFin q = 0 → (functionality S X v ⊤ q (t, f)).All fun o => o.2.2.rejected + (m - refused (M := M) (.inr q) o.1) ≤ n :=
    fun z => (functionality_rejected S X v ⊤ q (t, f)).mono fun o e' => by omega
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨j, b⟩
  iterate 9 exact ⟨rfl, x rfl⟩
  clear x
  have l : 1 ≤ m := l ([], none)
  have : ¬ (n : ℕ∞) ≤ f.rejected := by dsimp only at e; norm_cast; omega
  refine ⟨by simp only [functionality, this, top_le_iff, ENat.natCast_ne_top], ?_⟩
  simp only [functionality, refused]
  split
  · exact .pure _ (by dsimp only at e ⊢; omega)
  split_ifs
  · exact .pure _ (by dsimp only at e ⊢; omega)
  all_goals refine (sim_rejected X ..).bind fun ⟨_, _, g⟩ e' => ?_
  · dsimp only at e e' ⊢
    split
    · exact .pure _ (by simp [e']; omega)
    · rename_i h
      exact .map (.of_forall _ fun _ => by have := settle_rejected h; dsimp only at this ⊢; omega)
  · exact .pure _ (by dsimp only at e e'; simp [e']; omega)

theorem real_stops {Z : Env M free Leak α} {n : ℕ} (h : Stops Z n) : real S ⊤ Z = real S n Z := by
  simp only [real, Model.run, run_map, serve]
  congr 1; funext s; congr 2
  refine run_sim_spends (fun m (s : S.Servers × S.Clients) => s.2.rejected + m ≤ n) ?_ h _ (by simp) _
  rintro (q | q) m ⟨t, f⟩ l e
  · exact ⟨rfl, .map (.of_forall _ fun _ => by simpa [refused] using e)⟩
  have x : wFin q = 0 → (parties S ⊤ q (t, f)).All fun o => o.2.2.rejected + (m - refused (M := M) (.inr q) o.1) ≤ n :=
    fun z => (parties_rejected S ⊤ q (t, f)).mono fun o e' => by omega
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | ⟨j, b⟩
  iterate 10 exact ⟨rfl, (x rfl).subst _⟩
  clear x
  have l : 1 ≤ m := l ([], none)
  have : ¬ (n : ℕ∞) ≤ f.rejected := by dsimp only at e; norm_cast; omega
  refine ⟨by simp only [parties, Scheme.clients, this, top_le_iff, ENat.natCast_ne_top], All.subst ?_ _⟩
  simp only [parties, Scheme.clients, refused]
  refine .map ?_
  split
  · split_ifs
    · exact .pure _ (by dsimp only at e ⊢; omega)
    · refine (All.triv _).bind fun ⟨⟨_, o⟩, _⟩ _ => .pure _ ?_
      cases o <;> simp at e ⊢ <;> omega
  · exact .pure _ (by dsimp only at e ⊢; omega)

open Classical in
/-- The tries that a cheating server has: the number of responses, capped at `r` if the environment stops after
`r` refusals. -/
noncomputable def tries (r : ℕ) (n : Count) (Z : Env M free Leak α) : ℕ := if Stops Z r then min r n.finish else n.finish

theorem tries_cases {r n} {Z : Env M free Leak α} (P : ℕ → Prop) (h : Stops Z r → r ≤ n.finish → P r) (h' : P n.finish) :
    P (tries r n Z) := by
  unfold tries; split_ifs with e
  · rcases le_total r n.finish with x | x
    · rw [min_eq_left x]; exact h e x
    · rw [min_eq_right x]; exact h'
  · exact h'
end Final.Uc

namespace Pw
variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes)
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (r : ℕ)

section
variable (B : (C.suite (proofs C.hashes c k)).Setup) (κ : Numbers)
  (red : (lim : ℕ∞) → (u qH m : ℕ) → Env Rom free Leak Bool → (C.suite (proofs C.hashes c k)).OmuAdv)
/-- `verOprf` with `tries` in place of the number of responses. -/
noncomputable def limOprf : Oprf Rom Leak := oprfOf hard (fun n g t => ucWork n g.1 0 + n.finish ≤ t) fun n g t Z =>
  bound B κ (red (tries r n Z) n.key (n.hash + g.1) 0 Z) n t + tries r n Z / 2 ^ κ.e

variable {B κ red} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T)
include s in
theorem romSim_limited (h : SimulatesVerifiable (free := free) (fun lim E => real (specOf T f) lim E true)
    (specOf T f) ((lazySim T).mapLeak f) B red κ) :
    RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) (2 ^ 31) (2 ^ 42) true
      (limOprf hard r B κ red) ((lazySim T).mapLeak f) := by
  refine ⟨steps_rom s f, values_rom s f, fun n g t ok u => Near.close fun Z w c => ?_⟩
  rw [ucAdv, ideal_upRom]
  refine tries_cases (r := r) (n := n) (Z := Z) (fun x => _ ≤ bound B κ (red x n.key (n.hash + g.1) 0 Z) n t + x / 2 ^ κ.e)
    (fun e x => ?_) ?_
  · rw [real_stops _ e, ideal_stops _ _ _ e]; exact (h _ _ n g.1 t w c u ((Nat.add_le_add_left x _).trans ok)).1
  · rw [real_lim _ (Within.fin w), ideal_lim _ _ _ (Within.fin w)]; exact (h _ _ n g.1 t w c u ok).1
end

noncomputable abbrev _root_.Sylvanite.Final.Data.limOprf (D : Data C (proofs C.hashes c k)) (κ : Numbers) : Oprf Rom Leak :=
  Pw.limOprf hard r (D.setup fun _ _ => Pure.pure (Data.emptyTag, [])) κ (D.ucRed f)

theorem data_limited {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) {κ : Numbers} {setup}
    (h : (T.data setup).SimulatesVerifiable f (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) κ) :
    RomSimBy hard ((T.data setup).played f hard) ((T.data setup).spec.mapLeak f) (2 ^ 31) (2 ^ 42) true
      ((T.data setup).limOprf f hard r κ) ((T.data setup).ucSim.mapLeak f) :=
  romSim_limited f hard r s (h _ fun b e => .inl (wider s b e).1)
end Pw

end Sylvanite
