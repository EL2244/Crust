import Sylvanite.Spec.Math.Passwords.InstBase
import Sylvanite.Proof.Math.Passwords.BridgeCost
import Sylvanite.Proof.Math.Passwords.Bridge
import Sylvanite.Proof.Math.Passwords.ToolsRun
import Sylvanite.Proof.Math.Uc.MapLeak
import Sylvanite.Proof.Math.Final.TransferLeak
import Sylvanite.Spec.Uc.QOutside
import Sylvanite.Proof.Math.Nizk.TailBSound
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Spec.Uc.Claims
/-!
Lemmas for environments of the simulation theorems: a limit on rejections that is never reached, and a larger set of
free strings, change neither world.
-/
open ENNReal
namespace Sylvanite
open Final Final.Model Final.Uc Sylvanite.Comp

theorem Comp.run_sim_idx {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} {v : Q → ℕ} (I : ℕ → σ → Prop)
    (step : ∀ q m s, I (v q + m) s → h q s = h' q s ∧ (h q s).All fun o => I m o.2)
    {c : Comp Q R α} {m} (hc : c.Cost v m) (g : ∀ q, τ → PMF (R' q × τ)) {s} (hs : I m s) (t) :
    (c.sim h s).run g t = (c.sim h' s).run g t := by
  induction hc generalizing s t with
  | pure => rfl
  | query q k n _ ih =>
    obtain ⟨e, a⟩ := step q n s hs
    simp only [sim_query, run_bind, ← e]
    exact bind_congr_support _ fun o ho => ih _ (a.run g t o ho) _
  | sample p k n _ ih => simp only [sim_sample, run_sample, ih _ hs]

namespace Final.Uc
variable {Q O Leak α : Type} {R : Q → Type} {M : Model Q R} {W : World Q R O} {free free' : Q → Prop}
  (S : Scheme Q R Leak) (X : Simulator M W Leak)

/-! ### A limit that is never reached -/

abbrev wFin : Call free → ℕ := fun | .cli q => q.wFinish | _ => 0

theorem sim_rejected (q s) : (sim X q s).All fun o => o.2.2.rejected = s.2.rejected := by
  refine .map ?_
  generalize X.step q s.1 = c
  generalize s.2 = f
  induction c generalizing f with
  | pure a => exact .pure _ rfl
  | sample p k ih => exact .sample _ _ fun b _ => ih b f
  | query x k ih =>
    rw [sim_query]
    refine All.bind (Φ := fun o => o.2.rejected = f.rejected) ?_ fun o e => e ▸ ih _ _
    rcases x with (e | x | p) | ⟨i, t, x⟩ <;> simp only [access]
    · exact .map (.of_forall _ fun _ => rfl)
    · exact .map (.of_forall _ fun _ => rfl)
    · split_ifs
      exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
    · split
      · rename_i g e
        refine .map (.of_forall _ fun _ => ?_)
        simp only [Fn.spend] at e; split_ifs at e <;> cases e <;> rfl
      · exact .pure _ rfl

theorem settle_rejected {f : Fn} {id v s r x o} (h : f.settle id v s r x = some o) : o.2.rejected = f.rejected := by
  have sp : ∀ {i t n g}, f.spend i t n = some g → g.rejected = f.rejected := fun e => by
    simp only [Fn.spend] at e; split_ifs at e <;> cases e <;> rfl
  simp only [Fn.settle, Option.bind_eq_bind, Option.pure_def] at h
  split_ifs at h <;> simp only [Option.bind_eq_some_iff] at h <;> obtain ⟨_, -, _, -, h⟩ := h <;> split at h <;>
    (try split_ifs at h) <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    obtain ⟨_, e, rfl⟩ := h <;> first | exact sp e | (cases e; rfl)

theorem functionality_rejected (v lim) (q : Call free) (s) :
    (functionality S X v lim q s).All fun o => o.2.2.rejected ≤ s.2.rejected + wFin q := by
  have r := sim_rejected X
  obtain ⟨t, f⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [functionality]
  · exact .map (.of_forall _ fun _ => le_rfl)
  · exact (r ..).bind fun _ e => .pure _ e.le
  · split_ifs
    · exact .pure _ le_rfl
    · exact (r (.inr (.corrupt _)) _).mono fun _ e => e.le.trans le_self_add
  · split_ifs
    · exact .pure _ le_rfl
    · exact (r (.inr (.upkeep _)) _).mono fun _ e => e.le.trans le_self_add
  · split_ifs
    · exact .pure _ le_rfl
    refine (r ..).bind fun ⟨⟨_, ok⟩, _, g⟩ e => ?_
    cases ok
    · exact .pure _ e.le
    refine (r ..).bind fun _ e' => .pure _ (e'.le.trans (le_of_eq ?_))
    rw [← show g.rejected = _ from e]; simp only [Fn.grant]; split_ifs <;> rfl
  · split_ifs
    · exact .pure _ le_rfl
    refine (r ..).bind fun ⟨⟨_, ok⟩, _⟩ e => ?_
    cases ok
    exacts [.pure _ e.le, .map (.of_forall _ fun _ => e.le)]
  · split_ifs
    · exact .pure _ le_rfl
    refine (r ..).bind fun ⟨⟨_, ok⟩, _⟩ e => ?_
    cases ok
    · exact .map ((r ..).mono fun _ e' => (e'.trans e).le.trans le_self_add)
    · exact (All.triv _).bind fun _ _ => .map ((r ..).mono fun _ e' => (e'.trans e).le.trans le_self_add)
  · exact (r ..).bind fun _ e => .pure _ e.le
  · split
    · exact .pure _ le_rfl
    · exact (r ..).bind fun _ e => .pure _ e.le
  · split
    · exact .pure _ le_self_add
    split_ifs
    · exact .pure _ le_self_add
    · refine (r ..).bind fun ⟨_, _, g⟩ e => ?_
      dsimp only at e ⊢
      split
      · exact .pure _ (by simp [e, Cli.wFinish])
      · rename_i h
        exact .map (.of_forall _ fun _ => ((settle_rejected h).trans e).le.trans le_self_add)
    · exact (r ..).bind fun ⟨_, _, g⟩ e => .pure _ (by dsimp only at e; simp [e, Cli.wFinish])

theorem ideal_lim (v) {Z : Env M free Leak α} {n : ℕ} (h : Calls Z wFin n) :
    ideal S X v ⊤ Z = ideal S X v n Z := by
  simp only [ideal, Model.run, run_map]
  congr 1; funext s; congr 2
  refine run_sim_idx (fun m (s : X.σ × Fn) => s.2.rejected + m ≤ n) ?_ h _ (by simp) _
  rintro (q | q) m ⟨t, f⟩ e
  · exact ⟨rfl, (sim_rejected X (.inl q) (t, f)).mono fun o e' => by simp_all⟩
  refine ⟨?_, (functionality_rejected ..).mono fun o e' => by simp only [Sum.elim_inr] at e e' ⊢; omega⟩
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
  have : ¬ (n : ℕ∞) ≤ f.rejected := by
    simp only [Sum.elim_inr, wFin, Cli.wFinish] at e; norm_cast; omega
  simp only [functionality, this, top_le_iff, ENat.natCast_ne_top]

theorem parties_rejected (lim) (q : Call free) (s) :
    (parties S lim q s).All fun o => o.2.2.rejected ≤ s.2.rejected + wFin q := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ <;> simp only [parties, Scheme.clients]
  iterate 7 exact .map (.of_forall _ fun _ => Nat.le_add_right ..)
  · exact .map ((All.triv _).bind fun _ _ => .pure _ (Nat.le_add_right ..))
  · refine .map ?_
    split_ifs; exacts [(All.triv _).bind fun _ _ => .pure _ (Nat.le_add_right ..), .pure _ (Nat.le_add_right ..)]
  · refine .map ?_
    split; exacts [(All.triv _).bind fun _ _ => .pure _ (Nat.le_add_right ..), .pure _ (Nat.le_add_right ..)]
  · refine .map ?_
    split
    · split_ifs
      · exact .pure _ le_self_add
      · exact (All.triv _).bind fun _ _ => .pure _ (by simp only [wFin, Cli.wFinish]; split_ifs <;> omega)
    · exact .pure _ le_self_add

theorem real_lim {Z : Env M free Leak α} {n : ℕ} (h : Calls Z wFin n) : real S ⊤ Z = real S n Z := by
  simp only [real, Model.run, run_map, serve]
  congr 1; funext s; congr 2
  refine run_sim_idx (fun m (s : S.Servers × S.Clients) => s.2.rejected + m ≤ n) ?_ h _ (by simp) _
  rintro (q | q) m ⟨t, f⟩ e
  · exact ⟨rfl, .map (.of_forall _ fun _ => by simpa using e)⟩
  refine ⟨?_, ((parties_rejected ..).subst _).mono fun o e' => by simp only [Sum.elim_inr] at e e' ⊢; omega⟩
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ <;> try rfl
  have : ¬ (n : ℕ∞) ≤ f.rejected := by
    simp only [Sum.elim_inr, wFin, Cli.wFinish] at e; norm_cast; omega
  simp only [parties, Scheme.clients, this, top_le_iff, ENat.natCast_ne_top]

/-! ### A larger set of free strings -/

def Call.widen (h : ∀ q, free q → free' q) : Call free → Call free'
  | .hash q a => .hash q (h q a) | .key s => .key s | .corrupt i => .corrupt i | .upkeep i => .upkeep i
  | .eval i t r => .eval i t r | .value i t x => .value i t x | .check i t x y => .check i t x y | .cli q => .cli q

variable (h : ∀ q, free q → free' q) (Z : Env M free Leak α)

theorem real_widen (lim) : real S lim (widen h Z) = real S lim Z := by
  simp only [real, widen, serve, sim_subst]
  congr 3; funext q s
  rcases q with q | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [widenStep, alone, call, parties]

theorem ideal_widen (v lim) : ideal S X v lim (widen h Z) = ideal S X v lim Z := by
  simp only [ideal, widen, sim_subst]
  congr 3; funext q s
  rcases q with q | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [widenStep, alone, call, functionality]

theorem cost_widen {x : M.E ⊕ Q → ℕ} {w : Call free' → ℕ} {n}
    (c : Z.Cost (Sum.elim x fun q => w (q.widen h)) n) : (widen h Z).Cost (Sum.elim x w) n := by
  refine Cost.subst ?_ c
  rintro (q | _ | _ | _ | _ | _ | _ | _ | _) <;> exact Cost.ask _
end Final.Uc

end Sylvanite
