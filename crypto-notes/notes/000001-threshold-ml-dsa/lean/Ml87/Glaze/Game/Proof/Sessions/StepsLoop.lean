import Ml87.Glaze.Game.Proof.Sessions.Basics
import Ml87.Glaze.JointTest.Proof.Steering
-- A copy of `Glaze.Game.Proof.Sessions.StepsLoop` at the constants of ML-DSA-87.
/-! # Sessions: loops under a host, and steering under a fixed hash -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

section General
variable {Q α σ τ : Type} {R : Q → Type}
theorem pmf_pure (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem cons_none {n : ℕ} (a : α) : update (fun _ : Fin (n + 1) => (none : Option α)) 0 (some a) = Fin.cons (some a) fun _ => none := by
  funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp
theorem cons_some {n : ℕ} (a : α) (v : Fin n → α) :
    (fun m => some ((Fin.cons a v : Fin (n + 1) → α) m)) = Fin.cons (some a) fun m => some (v m) := by
  funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp
/-- An invariant of a loop may read the values that the loop has found so far. -/
theorem each_inv {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} (f : Fin n → Prog Q R α) (I : (Fin n → Option α) → σ → Prop)
    (step : ∀ m v s, v m = none → I v s → ∀ r ∈ (lawWith h (f m) s).support, I (update v m (some r.1)) r.2) {s}
    (hs : I (fun _ => none) s) : ∀ r ∈ (lawWith h (each n f) s).support, I (fun m => some (r.1 m)) r.2 := by
  induction n generalizing s with
  | zero => intro r hr; rw [mem_lawWith_pure.1 hr]; convert hs using 2
  | succ n ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr, cons_some]
    refine ih (fun m => f m.succ) (fun v => I (Fin.cons (some x.1) v)) (fun m v s e i r hr => ?_) ?_ y hy
    · rw [Fin.cons_update]; exact step m.succ _ s (by simpa using e) i r hr
    · rw [← cons_none]; exact step 0 _ s rfl hs x hx
/-- The same for one loop under two hosts. -/
theorem coupled_loop {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Stop : σ → τ → Prop}
    (keepL : ∀ x s t, Stop s t → ∀ r ∈ (h x s).support, Stop r.2 t) (keepR : ∀ x s t, Stop s t → ∀ r ∈ (h' x t).support, Stop s r.2)
    {n : ℕ} (f : Fin n → Prog Q R α) (I : (Fin n → Option α) → σ → τ → Prop)
    (step : ∀ m v s t, v m = none → I v s t → Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ I (update v m (some r.1)) r.2 r'.2) 1 0
      (lawWith h (f m) s) (lawWith h' (f m) t)) {s t} (hs : I (fun _ => none) s t) :
    Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ I (fun m => some (r.1 m)) r.2 r'.2) 1 0
      (lawWith h (each n f) s) (lawWith h' (each n f) t) := by
  induction n generalizing s t with
  | zero => exact Coupled.pure (.inr ⟨rfl, by convert hs using 2⟩)
  | succ n ih =>
    rw [each_succ, lawWith_seq, lawWith_seq]
    refine coupled_bind (step 0 _ s t rfl hs) fun x x' e => ?_
    rcases e with e | ⟨e, i⟩
    · exact (coupled_stopped keepL keepR _ _ e).mono (fun _ _ => .inl) le_rfl le_rfl
    rw [← e, lawWith_seq, lawWith_seq]
    rw [cons_none] at i
    refine coupled_bind (ih (fun m => f m.succ) (fun v => I (Fin.cons (some x.1) v)) (fun m v s t e i => ?_) i) fun y y' e => ?_
    · simp only [Fin.cons_update]; exact step m.succ _ s t (by simpa using e) i
    · exact Coupled.pure (e.imp id fun e => ⟨by rw [e.1], by rw [cons_some]; exact e.2⟩)
/-- A bind under two hosts, where a stop ends the comparison. -/
theorem coupled_seq {β : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Stop : σ → τ → Prop}
    (keepL : ∀ x s t, Stop s t → ∀ r ∈ (h x s).support, Stop r.2 t) (keepR : ∀ x s t, Stop s t → ∀ r ∈ (h' x t).support, Stop s r.2)
    {p : Prog Q R α} {f : α → Prog Q R β} {I : α → σ → τ → Prop} {J : β → σ → τ → Prop} {s t}
    (c : Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ I r.1 r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t))
    (next : ∀ x s t, I x s t → Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ J r.1 r.2 r'.2) 1 0 (lawWith h (f x) s) (lawWith h' (f x) t)) :
    Coupled (fun r r' => Stop r.2 r'.2 ∨ r.1 = r'.1 ∧ J r.1 r.2 r'.2) 1 0 (lawWith h (p >>= f) s) (lawWith h' (p >>= f) t) := by
  rw [lawWith_seq, lawWith_seq]
  refine coupled_bind c fun x x' e => ?_
  rcases e with e | ⟨e, i⟩
  · exact (coupled_stopped keepL keepR _ _ e).mono (fun _ _ => .inl) le_rfl le_rfl
  · rw [← e]; exact next _ _ _ i
theorem lawWith_each_pure {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ m, lawWith h (f m) s = .pure (v m, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun m => e m.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
end General

variable {Γ : Setting} {σ : Type} {g : Bytes → Out} {h : (x : Op Γ) → σ → PMF (x.Ans × σ)} {s : σ}
theorem lawWith_digest (e : ∀ x, h (.hash x) s = .pure (g x, s)) (pk : PK) (m : Bytes) :
    lawWith h (digest (fun x => op (.hash x)) pk m) s = .pure (muOf g pk m, s) := by
  simp only [digest, op, lawWith_call_seq, e, PMF.pure_bind, lawWith_pure, muOf]
/-- Steering under a fixed hash draws nothing. -/
theorem lawWith_steer (e : ∀ x, h (.hash x) s = .pure (g x, s)) (t : ℕ) (k : Public) (mu : Bytes) (x : Pad 11) :
    lawWith h (steer t k mu x) s = .pure (pickAt (Γ := Γ) g t k mu x, s) := by
  have e' (x) : lawWith h (op (.hash x)) s = .pure (g x, s) := (lawWith_call ..).trans (e x)
  have e1 : lawWith h (each 64 fun j => op (.hash (mu ++ w1Encode ((Γ.rules t).high k x j)))) s =
      .pure (fun j => g (mu ++ w1Encode ((Γ.rules t).high k x j)), s) := lawWith_each_pure fun _ => e' _
  have e2 (y : Fin 64 → Out) : lawWith h (challenges (fun ct => op (.hash (List.ofFn ct))) y) s =
      .pure (fun j => sampleInBall (g (List.ofFn (seedOf (y j)))), s) := lawWith_each_pure fun _ => by rw [lawWith_map, e', PMF.pure_map]
  rw [steer, lawWith_seq, e1, PMF.pure_bind, lawWith_seq, e2, PMF.pure_bind, lawWith_pure, pickAt]
theorem pickAt_fit {t : ℕ} {k : Public} {mu : Bytes} {x : Pad 11} {c : Chal} (e : pickAt (Γ := Γ) g t k mu x = some c) : Fit c := by
  have key (cs : Fin 64 → Chal) (e : ((Γ.rules t).pick k x cs).map cs = some c) : Fit c := by
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 e
    exact e ▸ Proof.pick_fit (Γ.rules t) k hj
  exact key _ e
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat) (K : Party Γ.ρ → Party Γ.ρ → B32)
theorem now_act_hash (i x) (R : NowSt U Z) : nowHost U Z g N d a j K (.act i (.hash x)) R = .pure (g x, R) := by
  simp only [nowHost, under, mid, midBare, midOp, low, lawWith_map, lawWith_call, celled, lawWith_pure, PMF.pure_map]; rfl
theorem left_act_hash (i x) (L : LeftSt Γ) : leftHost U g d a j (.act i (.hash x)) L = .pure (g x, L) := by
  simp only [leftHost, under, reading, watched, real, operate, serve_map, serve_call, link, lawWith_seq, lawWith_map, lawWith_call, tabled,
    lawWith_pure, pmf_pure, PMF.pure_map, PMF.pure_bind, update_eq_self]; rfl
/-- Each signer set has a member in `U`, and one outside. -/
theorem meets_both (hρ : Γ.Δ.OnRows) {S : Finset (Party Γ.ρ)} (hS : #S = (Γ.row #S).T') : (S ∩ U.1).Nonempty ∧ (S \ U.1).Nonempty := by
  have r : ∀ ρ ∈ rows, ρ.N + 1 < ρ.T + ρ.T' ∧ 0 < ρ.T ∧ ρ.T ≤ ρ.T' := by decide +kernel
  have : Γ.ρ.N + 1 < Γ.ρ.T + (Γ.row #S).T' ∧ 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.row #S).T' := r _ (hρ #S)
  have h1 := card_union_add_card_inter S U.1
  have h2 : #(S ∪ U.1) ≤ Γ.ρ.N := (card_le_univ _).trans (by simp)
  have h3 := card_sdiff_add_card_inter S U.1
  have h4 : #(S ∩ U.1) ≤ #U.1 := card_le_card inter_subset_right
  have h5 := U.2
  exact ⟨card_pos.1 (by omega), card_pos.1 (by omega)⟩

end Glaze.Game.Sess
