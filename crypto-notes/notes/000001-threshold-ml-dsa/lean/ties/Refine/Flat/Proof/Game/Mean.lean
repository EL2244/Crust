import Refine.Flat.Proof.Game.Count
import Refine.Aggregate.Proof.Ahead
import Aggregate.Flat.Statement.Prover
/-! # Means over the streams, and provers on bytes -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)

theorem chance_sum {α : Type} [Fintype α] (l : PMF α) (p : α → Aggregate.Closed Prop) :
    chance (sample l >>= p) = ∑ a, (l a).toReal * chance (p a) := by
  show (Env.closed.law _ True).toReal = _
  rw [Env.law_sample_seq, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact sum_congr rfl fun a _ => ENNReal.toReal_mul
theorem weights_sum {α : Type} [Fintype α] (l : PMF α) : ∑ a, (l a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]
theorem le_mean {α : Type} [Fintype α] (l : PMF α) {p : α → Aggregate.Closed Prop} {c : ℝ} (h : ∀ a, c ≤ chance (p a)) :
    c ≤ chance (sample l >>= p) := by
  rw [chance_sum, ← one_mul c, ← weights_sum l, sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
theorem mean_le {α ι : Type} [Fintype α] [Fintype ι] (l : PMF α) {p : α → Aggregate.Closed Prop}
    {q : ι → α → Aggregate.Closed Prop} {c : ℝ} (h : ∀ a, chance (p a) ≤ c + ∑ u, chance (q u a)) :
    chance (sample l >>= p) ≤ c + ∑ u, chance (sample l >>= q u) := by
  simp only [chance_sum]
  rw [sum_comm, ← one_mul c, ← weights_sum l, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

section
variable {Γ : Scheme} {Place Place' : Type} [Fintype Place] [Fintype Place'] {D : DigestScheme Place} {D' : DigestScheme Place'}
  {F : Form Γ D} {U : ℕ} {Play : Type}

theorem moved_calls (A : OnBytes F U Play) (e) (F' : Form Γ D') {n : ℕ} {pk} (h : (A pk).Calls (·.isRight) n) :
    (A.moved e F' pk).Calls (·.isRight) n := by
  unfold OnBytes.moved
  generalize A pk = p at h
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun a => ih a (h a)
  | ask c k ih =>
    rcases c with (⟨u, m⟩ | u | l) | x
    · exact ⟨h.1, fun a => ih a (h.2 a)⟩
    · exact ⟨h.1, fun a => ih a (h.2 a)⟩
    · exact (e l).elim
    · exact ⟨h.1, fun a => ih a (h.2 a)⟩

theorem contest_moved (code : Play → Result (Option (List (Γ.PK × Bytes)))) (A : OnBytes F U Play) (e) (F' : Form Γ D') (h : Sha) :
    contest (F := F') code (fun pk => (A.moved e F' pk).via (hashedBy h)) = contest code fun pk => (A pk).via (hashedBy h) := by
  unfold contest
  refine congrArg _ (funext fun keys => ?_)
  suffices ∀ p (v : F.View U) (v' : F'.View U), v'.signed = v.signed → v'.corrupt = v.corrupt → ∀ K : Play → _ → _ → Aggregate.Closed Prop,
      (((OnBytes.moved (fun _ => p) e F' (pub keys)).via (hashedBy h)).serve (host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
        fun _ => sample (unif F'.Salt)) v' >>= fun r => K r.1 r.2.signed r.2.corrupt) =
      (p.via (hashedBy h)).serve (host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
        fun _ => sample (unif F.Salt)) v >>= fun r => K r.1 r.2.signed r.2.corrupt from
    this (A (pub keys)) ⟨[], [], []⟩ ⟨[], [], []⟩ rfl rfl fun y s c =>
      pure (∀ r, code y = .ok r → ∃ pairs ∈ r, ∃ u, ∃ e ∈ pairs, e.1 = pub keys u ∧ u ∉ c ∧ (u, e.2) ∉ s)
  intro p v v' h1 h2 K
  induction p generalizing v v' with
  | ret a => exact (congrArg₂ (K a) h1 h2 :)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b v v' h1 h2)
  | ask c k ih =>
    rcases c with (⟨u, m⟩ | u | l) | x
    · refine (bind_assoc _ _ _).trans ((bind_assoc _ _ _).trans (Eq.trans ?_ ((bind_assoc _ _ _).trans (bind_assoc _ _ _)).symm))
      exact congrArg _ (funext fun s => ih s _ _ (congrArg _ h1) h2)
    · exact ih _ _ _ h1 (congrArg _ h2)
    · exact (e l).elim
    · exact ih _ v v' h1 h2

theorem euf_drawing {T : Type} [Fintype T] [Nonempty T] (B : T → Γ.Forger (Bytes × Γ.Sig)) :
    Γ.euf .closed (drawing B) = chance (sample (unif T) >>= fun t => do
      let k ← Γ.keygen; let ((m, s), log) ← (B t k.1).serve (Γ.oracle k.2) []
      pure ((← Γ.verify k.1 m s) ∧ m ∉ log.map Prod.fst)) :=
  Prog.Same.pr (Prog.Same.sample_comm _ _ _).symm _

variable [Fintype (Slice U8)] [Fintype Block] {code : Sha → Play → Result (Option (List (Γ.PK × Bytes)))}
/-- The game on a uniform function is the mean of the games with fixed streams. -/
theorem averaged_le (A : OnBytes F U Play) (e) (F' : ((Fin 8 → Fin 256) → Fin 5474 → Word) → Form Γ D') {c : ℝ}
    (B : Fin U → ((Fin 8 → Fin 256) → Fin 5474 → Word) → Γ.Forger (Bytes × Γ.Sig))
    (h : ∀ T, onBytes code (withStreams T) (A.moved e (F' T)) ≤ c + ∑ u, Γ.euf .closed (B u T)) :
    onBytes code id A ≤ c + ∑ u, Γ.euf .closed (drawing (B u)) := by
  have s := Framing.patch_unif (Φ := Framing.streams) (w := 5474) Framing.empty_inj.right (fun _ => le_rfl) inferInstance
    inferInstance fun h => contest (code h) fun pk => (A pk).via (hashedBy h)
  simp only [← Framing.withStreams_eq] at s
  simp only [euf_drawing]
  refine (Prog.Same.pr s.symm _).trans_le (mean_le _ fun T => le_of_eq_of_le ?_ (h T))
  simp only [onBytes, contest_moved]
end

/-! ## Provers -/

theorem above_verdict {C V : Type} {G : C → V} {Φ : Prop} : ∀ {q : Prog C (fun _ => V) Prop}, NoDraw q → (Accepts G q → Φ) →
    (q.via fun c => (pure (G c) : Aggregate.Closed V)).Below (pure Φ)
  | .ret _, _, h => Prog.Below.pure h
  | .draw _ _, hp, _ => hp.elim
  | .ask c k, hp, h => above_verdict (q := k (G c)) (hp _) h
theorem calls_times {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → Prog Q' R' (R x)} {m : ℕ}
    (hm : ∀ x, (h x).Calls (fun _ => true) m) {p : Prog Q R α} {n : ℕ} (hp : p.Calls (fun _ => true) n) :
    (p.via h).Calls (fun _ => true) (m * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun a => ih a (hp a)
  | ask x k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hp.1)
    refine calls_bind (hm x) (by rw [Nat.mul_succ]; omega) fun a => ?_
    rw [Nat.mul_succ, Nat.add_sub_cancel]
    exact ih a (hp.2 a)
theorem each_asks {Q V : Type} : ∀ {m : ℕ} (x : Fin m → Q),
    (each m fun j => (call (x j) : Prog Q (fun _ => V) V)).Calls (fun _ => true) m ∧
      ∀ h : Q → V, (each m fun j => (call (x j) : Prog Q (fun _ => V) V)).via (fun y => (pure (h y) : Aggregate.Closed V)) =
        pure fun j => h (x j)
  | 0, _ => ⟨trivial, fun _ => congrArg _ (funext fun j => j.elim0)⟩
  | m + 1, x => by
    obtain ⟨a, b⟩ := each_asks (V := V) fun j => x j.succ
    have more (r : V) : Prog.Calls (fun _ => true) (Prog.bind (each m fun j => (call (x j.succ) : Prog Q (fun _ => V) V))
        fun v => .ret (Fin.cons (α := fun _ => V) r v)) m := calls_bind a le_rfl fun _ => trivial
    refine ⟨⟨Nat.succ_pos m, more⟩, fun h => ?_⟩
    simp only [each, via_bind, via_call, b, pure_bind, via_pure]
    exact congrArg _ (funext fun j => by cases j using Fin.cases <;> rfl)

/-- A prover of the model gives one on bytes, with m calls for each call. -/
theorem serves_of {Stmt C W Pf Y : Type} {w m n : ℕ} {ε : ℝ} [Fintype C] [Fintype (Slice U8)] [Fintype Block] {Φ : Framing C}
    (hi : Φ.withStreams.Inj) (hw : ∀ c, Φ.width c ≤ w) (hm : w ≤ 8 * m) (iV : Fintype (Fin w → Word)) (nV : Nonempty (Fin w → Word))
    (rel : Stmt → W → Prop) (verify : Stmt → Pf → Prog C (fun _ => Fin w → Word) Prop)
    (extract : (C → Option (Fin w → Word)) → Stmt → Pf → W) {x : Stmt}
    (h : Hashed.Completes (@ProofSystem.mk Stmt C (Fin w → Word) W Pf iV nV rel verify extract) x n ε)
    (hp : ∀ π, NoDraw (verify x π)) (T) (out : Pf → Y) (win : Sha → Y → Prop)
    (hwin : ∀ G r π, Accepts G (verify x π) → win (Φ.withStreams.patch (both G T) r) (out π)) : SomeProver T (m * n) ε win := by
  obtain rfl : iV = Pi.instFintype := Subsingleton.elim _ _
  obtain ⟨P, hc, h⟩ := h
  let S := @ProofSystem.mk Stmt C (Fin w → Word) W Pf Pi.instFintype nV rel verify extract
  have cells (r : Sha) : 1 - ε ≤ chance (sample (unif (C → Fin w → Word)) >>= fun G => P.via (fun c => pure (G c)) >>= fun π =>
      pure (win (withStreams T (Φ.patch (fun c => padded (G c)) r)) (out π))) := by
    refine le_trans (by exact_mod_cast h) (Prog.Below.pr (p := do
      let (π, log) ← P.serve S.oracle fun _ => none
      let (ok, _) ← (verify x π).serve S.oracle log
      pure ok) ?_ _)
    have same := ahead_last (Q := Empty) (P >>= fun π => verify x π) (fun b => (pure b : Aggregate.Closed Prop)) fun _ => none
    refine Prog.Below.trans (.of_same (.trans (.of_eq ?_) same)) (Prog.Below.right _ fun G => ?_)
    · rw [serve_seq, LawfulMonad.bind_assoc]
      rfl
    · simp only [via_bind, bind_pure]
      exact Prog.Below.right _ fun π => above_verdict (hp π) fun a => Framing.patch_both hi G T r ▸ hwin G r π a
  let fetch (spare : C → Fin w → Word) (c : C) : Prog (Slice U8) (fun _ => Block) (Fin w → Word) :=
    (fun d (i : Fin w) => if i.val < Φ.width c then wordAt (d ⟨i.val / 8, by omega⟩) (i.val % 8) else spare c i) <$>
      each m fun j => call (slice (Φ.frame c j))
  refine ⟨sample (unif (C → Fin w → Word)) >>= fun spare => out <$> P.via (fetch spare),
    fun spare => (calls_times (fun c => (each_asks _).1.map) hc).map, ?_⟩
  have law := Framing.swap_law hi.left hw inferInstance inferInstance fun G H =>
    P.via (fun c => (pure (G c) : Aggregate.Closed _)) >>= fun π => pure (win (withStreams T H) (out π))
  refine (le_mean (unif Sha) cells).trans_eq (Prog.Same.pr ((Prog.Same.sample_swap _ _ _).trans (law.symm.trans
    (.right _ fun H => .of_eq ?_))) _)
  simp only [via_bind, via_sample, via_map, via_via, LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun spare => congrArg (· >>= _) (congrArg (P.via ·) (funext fun c => ?_)))
  rw [via_map, (each_asks _).2, map_pure]
  exact congrArg _ (congrFun (Framing.taken_streams hi spare T H) c).symm

end Refine.Flat
