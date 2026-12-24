import Rime.Proof.OpenSessions.Pad.Match
open Common.Hop
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Q τ α β γ : Type} {R : Q → Type} {w : (x : Q) → τ → PMF (R x × τ)}
theorem avg_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (φ : α × β → ℝ≥0∞) :
    avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), mul_assoc]
theorem avg_cons [Fintype β] [Nonempty β] {n : ℕ} (φ : (Fin (n + 1) → β) → ℝ≥0∞) :
    avg (unif _) φ = avg (unif β) fun b => avg (unif (Fin n → β)) fun s => φ (Fin.cons b s) := by
  rw [← unif_map_equiv (Fin.consEquiv fun _ => β), avg_map, avg_prod]; rfl
theorem avg_coins (φ : Coins → ℝ≥0∞) :
    avg (unif Coins) φ = avg (unif Coins) fun c => avg (unif Seed) fun x => φ (c.1, x, c.2.2) := by
  rw [avg_prod, avg_prod]
  refine congrArg _ (funext fun s => ?_)
  rw [avg_prod, avg_prod]
  simp only [avg_const]
  exact avg_comm ..
theorem val_avg (q : PMF β) (G : β → α → τ → ℝ≥0∞) (p : Prog Q R α) (t : τ) :
    avg q (fun b => val w (G b) p t) = val w (fun a t => avg q fun b => G b a t) p t := by
  induction p generalizing t with
  | ret a => simp only [val_ret]
  | draw r k ih => simp only [val_draw]; rw [avg_comm]; simp only [ih]
  | ask x k ih => simp only [val_ask]; rw [avg_comm]; simp only [ih]
theorem run_draw (q : PMF β) (f : β → M ℓ W R α) (G K t) :
    val w G ((up (sample q) >>= f) K) t = avg q fun b => val w G (f b K) t := by
  rw [run_bind, run_up, val_bind, val_map, val_sample]
theorem run_then (p : M ℓ W R β) (f : β → M ℓ W R α) (G K t) :
    val w G ((p >>= f) K) t = val w (fun r t => val w G (f r.1 r.2) t) (p K) t := by rw [run_bind, val_bind]
theorem each_draw [Fintype β] [Nonempty β] {n : ℕ} {F : Fin n → β → M ℓ W R α} {F' : Fin n → M ℓ W R α}
    (h : ∀ k G K t, avg (unif β) (fun b => val w G (F k b K) t) = val w G (F' k K) t) (G K t) :
    avg (unif (Fin n → β)) (fun s => val w G (each (M := M ℓ W R) n (fun k => F k (s k)) K) t) =
      val w G (each (M := M ℓ W R) n F' K) t := by
  induction n generalizing K t with
  | zero => exact avg_const _ (val w G (each (M := M ℓ W R) 0 F' K) t)
  | succ n ih =>
    rw [avg_cons, each_succ, run_then, ← h 0]
    refine congrArg _ (funext fun b => ?_)
    simp only [each_succ, run_then, Fin.cons_zero, Fin.cons_succ]
    rw [val_avg]
    exact congrArg (val w · _ t) (funext fun r => funext fun t => ih (fun k => h k.succ) ..)
def anew (m : Sim ℓ W R) : Sim ℓ W R := { m with close := fun st _ n => up (sample (unif Seed)) >>= fun x => m.close st x n }
variable {m : Sim ℓ W R} (hm : Shaped m) (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (sh : Share (setting ℓ W))
include hm
theorem offer_anew (G K t) : val w G (offer m g sh K) t = val w G (offer (anew m) g sh K) t := by
  have e : m.seeds g.gid sh.i = up (sample (unif _)) := by rw [hm]; rfl
  have e' : (anew m).seeds g.gid sh.i = up (sample (unif _)) := e
  unfold offer
  rw [e, e', run_draw, run_draw]
  simp only [run_then, run_number, val_pure, anew, avg_const]
  refine each_draw (F := fun k (s : Seed × Seed) => m.close (.ns g.gid sh.i k) s.1 (K.next + 2 * k) >>= fun b =>
    m.close (.cs g.gid sh.i k) s.2 (K.next + 2 * k + 1) >>= fun d => pure (b, d)) (fun k G K t => ?_) ..
  rw [avg_prod, run_then, run_draw]
  refine congrArg _ (funext fun x => ?_)
  simp only [run_then]
  rw [val_avg]
  refine congrArg (val w · _ t) (funext fun r => funext fun t => ?_)
  rw [run_up, val_map, val_sample]
omit hm
theorem Cpl.refl (p : Prog Q R α) (t : τ) : Cpl w w p t p t fun a t a' t' => a = a' ∧ t = t' := fun F F' le => by
  have := val_leaves (w := w) (leaves_true p) (fun a t _ => le a t a t ⟨rfl, rfl⟩) t
  exact this
def Alike (i : Parties ℓ) (k k' : Tok ℓ W) : Prop := ∃ x, k' = { k with sd := x } ∧ (Hidden C' i k.S ∨ x = k.sd)
theorem alike_mk {i o S a b d e f r h x x' n j k l} (c : Hidden C' i S) :
    Alike C' i ⟨o, S, a, b, d, e, f, r, h, x, n, j, k, l⟩ ⟨o, S, a, b, d, e, f, r, h, x', n, j, k, l⟩ := ⟨x', rfl, .inl c⟩
include hm in
theorem commit_anew (o salt S K t) : Cpl w w (commit m C' g sh o salt S K) t (commit (anew m) C' g sh o salt S K) t
    fun r t r' t' => r.2 = r'.2 ∧ t = t' ∧ (r.1 = none ∧ r'.1 = none ∨ ∃ k k', r.1 = some k ∧ r'.1 = some k' ∧ Alike C' sh.i k k') := by
  by_cases c : Hidden C' sh.i S
  swap
  · have : commit (anew m) C' g sh o salt S = commit m C' g sh o salt S := by unfold commit; simp only [if_neg c]; rfl
    rw [this]
    refine (Cpl.refl _ t).mono fun r t r' t' ⟨e, e'⟩ => ⟨e ▸ rfl, e', ?_⟩
    subst e
    cases r.1 with
    | none => exact .inl ⟨rfl, rfl⟩
    | some k => exact .inr ⟨k, k, rfl, rfl, _, rfl, .inr rfl⟩
  have e (tau) : m.coins sh.i tau = sample (unif _) := by rw [hm]; rfl
  have e' (tau) : (anew m).coins sh.i tau = sample (unif _) := e tau
  unfold commit
  simp only [e, e', if_pos c]
  refine Cpl.bind (Cpl.refl _ t) fun tau t _ _ ⟨e1, e2⟩ => ?_
  subst e1 e2
  refine Cpl.bind (Cpl.refl _ t) fun mask t _ _ ⟨e1, e2⟩ => ?_
  subst e1 e2
  intro F F' le
  refine (run_draw ..).trans_le (le_of_le_of_eq ?_ (run_draw ..).symm)
  rw [avg_coins]
  refine avg_mono _ fun ⟨str, sd, rnd, co⟩ => ?_
  dsimp only
  split
  swap
  · simp only [run_pure, val_pure, avg_const]
    exact le _ _ _ _ ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [run_then, run_number, val_pure, anew]
  rw [run_up, val_map, val_sample]
  refine avg_mono _ fun x => ?_
  simp only [run_pure, val_pure]
  exact Cpl.refl _ _ _ _ fun r t _ _ ⟨e1, e2⟩ => by
    subst e1 e2; exact le _ _ _ _ ⟨rfl, rfl, .inr ⟨_, _, rfl, rfl, alike_mk C' c⟩⟩
end Rime.Sess.Pair
