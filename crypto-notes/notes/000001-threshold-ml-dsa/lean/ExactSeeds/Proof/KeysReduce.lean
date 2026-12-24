import ExactSeeds.Proof.KeysPlant
/-! # Many keys reduce to one

Fix a run `k` of key generation. The chance that the forger wins under key `k` is at most the chance that it wins against the
host that plants a key drawn at the start in run `k`. Before run `k` nothing reads the planted key. After it both hosts give the same
answers, until the forger spoils the run, and then it cannot win under key `k`. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Function Common Protocol Keys
open scoped ENNReal BigOperators
namespace ManyKeys

variable {W : World} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
/-- The test at the end of a game, under the key `s` and with the last state of its parties. -/
def wins (W : World) (strong : Bool) (a : Rho × Mat) (s : Pair) (st : State Γ.N (Held ρ)) (m : Bytes) (σ : Sig) : W.Prog Prop := do
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ st.given else m ∉ st.signed)
/-- The test at the end of the game on many keys. -/
def final (W : World) (strong : Bool) (r : (ℕ × Bytes × Sig) × List (KeyRec Γ ρ)) : W.Prog Prop :=
  match r.2[r.1.1]? with
  | some ⟨a, s, some true, st⟩ => wins W strong a s st r.1.2.1 r.1.2.2
  | _ => pure False
theorem keysGame_eq (strong : Bool) (B : Keys.Forger W Γ ρ) :
    Keys.game W Γ ρ C cap strong B = B.serve (own W Γ ρ C cap) [] >>= final W strong := by
  unfold Keys.game final
  congr 1
/-- The forger under the host that plants the key `p` in run `k`, over the parties for this key. -/
def planted (W : World) (C : Finset (Fin Γ.N)) (cap k : ℕ) (p : (Rho × Mat) × Pair) (B : Keys.Forger W Γ ρ)
    (ks : List (KeyRec Γ ρ)) (st : State Γ.N (Held ρ)) :=
  (B.serve (plant W C cap k (p.1, image p.1.2 p.2)) ks).serve (hostOf W ρ C cap p.1 p.2) st
theorem planted_ask (k : ℕ) (p) (x) (f : Two W.R (fun _ => KeyAnswer ρ) x → Keys.Forger W Γ ρ) (ks st) :
    planted W C cap k p (.ask x f) ks st = (plant W C cap k (p.1, image p.1.2 p.2) x ks).serve (hostOf W ρ C cap p.1 p.2) st >>=
      fun r => planted W C cap k p (f r.1.1) r.1.2 r.2 := serve_seq _ _ _ _
theorem guessGame_eq (strong : Bool) (n : ℕ) (B : Keys.Forger W Γ ρ) :
    Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B) = W.matrix >>= fun a => sample Stock.key >>= fun s =>
      sample (unif (Fin (n + 1))) >>= fun k => planted W C cap k (a, s) B [] (State.start (Held.empty ρ)) >>= fun r =>
        wins W strong a s r.2 r.1.1.2.1 r.1.1.2.2 := by
  unfold Protocol.game
  simp only [guess_eq, serve_seq, serve_sample, serve_pure, bind_assoc, bind_map_left, pure_bind]
  rfl

variable (g : (y : W.Q) → τ → PMF (W.R y × τ)) (strong : Bool)
/-- The chance of a win under key `k`. -/
def winAt (k : ℕ) (u : ((ℕ × Bytes × Sig) × List (KeyRec Γ ρ)) × τ) : ℝ≥0∞ :=
  if u.1.1.1 = k then mean (lawWith g (final W strong u.1) u.2) fun r => ind r.1 else 0
/-- The chance of a win under the planted key. -/
def winPlanted (p : (Rho × Mat) × Pair) (u : (((ℕ × Bytes × Sig) × List (KeyRec Γ ρ)) × State Γ.N (Held ρ)) × τ) : ℝ≥0∞ :=
  mean (lawWith g (wins W strong p.1 p.2 u.1.2 u.1.1.1.2.1 u.1.1.1.2.2) u.2) fun r => ind r.1
theorem winAt_lost {k : ℕ} {u : ((ℕ × Bytes × Sig) × List (KeyRec Γ ρ)) × τ}
    (h : ∀ y ∈ u.1.2[k]?, y.fate ≠ some true) : winAt g strong k u = 0 := by
  unfold winAt final
  split
  · rename_i e
    rw [e]
    split
    · rename_i e'; exact (h _ e' rfl).elim
    · simp
  · rfl
theorem spoiled_lost {k : ℕ} {a s st} (B : Keys.Forger W Γ ρ) {ks : List (KeyRec Γ ρ)}
    (h : ks[k]? = some ⟨a, s, some false, st⟩) (t : τ) (c : ℝ≥0∞) :
    mean (lawWith g (B.serve (own W Γ ρ C cap) ks) t) (winAt g strong k) ≤ c :=
  mean_le _ fun r hr => (winAt_lost g strong fun y hy => by
    rw [lawWith_leaves (serve_spoiled B h) t r hr] at hy; cases hy; simp).le.trans zero_le

/-- After run `k` has started, both hosts give the same answers. -/
theorem after_plant (k : ℕ) (a : Rho × Mat) (s : Pair) (B : Keys.Forger W Γ ρ) (ks : List (KeyRec Γ ρ)) (t : τ) (fate st)
    (h : ks[k]? = some ⟨a, s, fate, st⟩) :
    mean (lawWith g (B.serve (own W Γ ρ C cap) ks) t) (winAt g strong k) ≤
      mean (lawWith g (planted W C cap k (a, s) B (ks.set k (blank Γ ρ a fate)) st) t) (winPlanted g strong (a, s)) := by
  induction B generalizing ks t fate st with
  | ret r =>
    refine (mean_pure _ _).le.trans (le_trans ?_ (Eq.ge (mean_pure _ _)))
    by_cases e : fate = some true
    · subst e
      unfold winAt final
      split
      · rename_i e; dsimp only at e ⊢; rw [e, h]; rfl
      · exact zero_le
    · exact (winAt_lost g strong fun y hy => by rw [h] at hy; cases hy; exact e).le.trans zero_le
  | draw l f ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b ks t fate st h).trans (mean_bind ..).ge)
  | ask x f ih =>
    have l : k < ks.length := (List.getElem?_eq_some_iff.1 h).1
    have h' : (ks.set k (blank Γ ρ a fate))[k]? = some (blank Γ ρ a fate) := List.getElem?_set_self l
    rw [planted_ask, mean_lawWith_seq]
    refine (mean_lawWith_seq g _ (own W Γ ρ C cap x ks) (fun r => (f r.1).serve (own W Γ ρ C cap) r.2) t).le.trans ?_
    by_cases tx : Touches k x
    · rcases x with z | (_ | j | j | ⟨j, x⟩) <;> first | exact tx.elim | skip
      all_goals obtain rfl : j = k := tx
      · have e : plant W C cap j (a, image a.2 s) (.inr (.spoil j)) (ks.set j (blank Γ ρ a fate)) = pure (.refused, _) :=
          if_pos rfl
        rw [e]; unfold own; dsimp only; rw [h]
        rcases fate with _ | b
        · exact (mean_pure _ _).le.trans (spoiled_lost g strong _ (List.getElem?_set_self l) _ _)
        · exact (mean_pure _ _).le.trans ((ih _ ks t _ st h).trans (Eq.ge (mean_pure _ _)))
      · have e : plant W C cap j (a, image a.2 s) (.inr (.store j)) (ks.set j (blank Γ ρ a fate)) = upKey Γ ρ (own W Γ ρ C cap _ _) :=
          rfl
        rw [e, serve_upKey]; unfold own; dsimp only; rw [h, h']
        rcases fate with _ | b
        · refine (mean_pure _ _).le.trans ((ih _ _ t _ st (List.getElem?_set_self l)).trans (le_trans ?_ (Eq.ge (mean_pure _ _))))
          simp only [List.set_set]; rfl
        · exact (mean_pure _ _).le.trans ((ih _ ks t _ st h).trans (Eq.ge (mean_pure _ _)))
      · by_cases e : fate = some true
        · subst e
          have e : plant W C cap j (a, image a.2 s) (.inr (.under j x)) (ks.set j (blank Γ ρ a (some true))) =
              (.inner ·, _) <$> call (R := Two W.R fun _ : Ask Γ.N ρ => Answer ρ) (Sum.inr x) := if_pos ⟨rfl, _, h', rfl⟩
          rw [e, serve_map, serve_call, mean_lawWith_map]; unfold own; dsimp only; rw [h]; dsimp only
          rw [mean_lawWith_seq]
          refine mean_mono _ fun r _ => (mean_pure _ _).le.trans ((ih _ _ r.2 _ r.1.2 (List.getElem?_set_self l)).trans ?_)
          rw [List.set_set]
        · have e' : plant W C cap j (a, image a.2 s) (.inr (.under j x)) (ks.set j (blank Γ ρ a fate)) =
              upKey Γ ρ (own W Γ ρ C cap _ _) := if_neg fun ⟨_, y, hy, e'⟩ => by rw [h'] at hy; cases hy; exact e e'
          rw [e', serve_upKey]; unfold own; dsimp only; rw [h, h']
          rcases fate with _ | _ | _
          · exact (mean_pure _ _).le.trans ((ih _ ks t _ st h).trans (Eq.ge (mean_pure _ _)))
          · exact (mean_pure _ _).le.trans ((ih _ ks t _ st h).trans (Eq.ge (mean_pure _ _)))
          · exact (e rfl).elim
    · rw [plant_other _ tx (by simp; omega), serve_upKey, own_set tx l, mean_lawWith_map, mean_lawWith_map]
      exact mean_mono _ fun r hr => ih _ _ _ _ _ ((lawWith_leaves (own_keeps tx l) t r hr).trans h)

variable {ν : PMF ((Rho × Mat) × Pair)}
  (hν : ∀ (β : Type) (f : Rho × Mat → Pair → W.Prog β) (t : τ) (φ : β × τ → ℝ≥0∞),
    mean (lawWith g (W.matrix >>= fun a => sample Stock.key >>= f a) t) φ = mean ν fun p => mean (lawWith g (f p.1 p.2) t) φ)
include hν
/-- Before run `k` nothing reads the planted key, so it may be drawn at the start. -/
theorem before_plant (k : ℕ) (B : Keys.Forger W Γ ρ) (ks : List (KeyRec Γ ρ)) (t : τ) (l : ks.length ≤ k) :
    mean (lawWith g (B.serve (own W Γ ρ C cap) ks) t) (winAt g strong k) ≤ mean ν fun p =>
      mean (lawWith g (planted W C cap k p B ks (State.start (Held.empty ρ))) t) (winPlanted g strong p) := by
  induction B generalizing ks t with
  | ret r =>
    exact (mean_pure _ _).le.trans ((winAt_lost g strong fun y hy => by
      rw [List.getElem?_eq_none l] at hy; cases hy).le.trans zero_le)
  | draw d f ih =>
    refine (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b ks t l).trans ((mean_comm ..).le.trans ?_))
    exact mean_mono _ fun p _ => (mean_bind ..).ge
  | ask x f ih =>
    simp only [planted_ask, mean_lawWith_seq]
    refine (mean_lawWith_seq g _ (own W Γ ρ C cap x ks) (fun r => (f r.1).serve (own W Γ ρ C cap) r.2) t).le.trans ?_
    by_cases e : x = .inr .generate ∧ ks.length = k
    · obtain ⟨rfl, rfl⟩ := e
      unfold own; dsimp only; rw [hν]
      refine mean_mono _ fun p _ => (mean_pure _ _).le.trans ?_
      have e : plant W C cap ks.length (p.1, image p.1.2 p.2) (.inr .generate) ks = pure (.key _, ks ++ [blank Γ ρ p.1 none]) :=
        if_pos rfl
      rw [e]
      refine (after_plant g strong ks.length p.1 p.2 _ _ t none (State.start (Held.empty ρ)) (by simp)).trans (le_trans ?_ (Eq.ge (mean_pure _ _)))
      simp
    · simp only [plant_early _ l e, serve_upKey, mean_lawWith_map]
      rw [mean_comm]
      refine mean_mono _ fun r hr => ih _ _ _ ?_
      rcases lawWith_leaves (own_length x ks) t r hr with e' | ⟨e₁, e'⟩
      · omega
      · have : ks.length ≠ k := fun e₂ => e ⟨e₁, e₂⟩
        omega
theorem keys_mean (n : ℕ) (B : Keys.Forger W Γ ρ) (hB : Generates W Γ ρ B (n + 1)) (t : τ) :
    mean (lawWith g (Keys.game W Γ ρ C cap strong B) t) (fun r => ind r.1) ≤ (n + 1 : ℕ) *
      mean (lawWith g (Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B)) t) fun r => ind r.1 := by
  rw [keysGame_eq, guessGame_eq, hν, mean_lawWith_seq]
  simp only [mean_lawWith_seq, mean_lawWith_sample]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp)]
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => before_plant g strong hν k B [] t (Nat.zero_le _))
  rw [← mean_sum]
  refine mean_mono _ fun r hr => ?_
  have l := lawWith_leaves (serve_length (C := C) (cap := cap) rfl hB []) t r hr
  by_cases e : r.1.1.1 < n + 1
  · refine le_trans ?_ (Finset.single_le_sum (f := fun k : Fin (n + 1) => winAt g strong k r) (fun _ _ => zero_le)
      (Finset.mem_univ ⟨_, e⟩))
    exact (if_pos rfl).ge
  · refine le_trans (le_of_eq ?_) zero_le
    refine (if_pos rfl).symm.trans (winAt_lost g strong (k := r.1.1.1) fun y hy => ?_)
    rw [List.getElem?_eq_none (by simp at l; omega)] at hy; cases hy
end ManyKeys
open ManyKeys

/-- Many keys reduce to one, at a factor. -/
theorem keysReduces : Keys.Reduces := fun H expandA Γ ρ C cap n strong B hB => by
  intro W
  have := Env.pr_le_of_law W.env W.env (p := Keys.game W Γ ρ C cap strong B)
    (p' := Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B)) (k := n + 1) (e := 0) (by positivity) le_rfl (by
      rw [Env.law_true, Env.law_true, ← mean_mul, ENNReal.ofReal_zero, add_zero, ← Nat.cast_succ, ENNReal.ofReal_natCast]
      refine mean_mono _ fun t _ => keys_mean _ strong
        (ν := (unif Rho).bind fun rho => Stock.key.map ((rho, expandA rho), ·)) (fun β f t φ => ?_) n B hB t
      rw [mean_bind]
      simp only [mean_map]
      exact (mean_bind ..).trans (congrArg _ (funext fun _ => mean_bind ..)))
  rwa [add_zero] at this
end ExactSeeds.Proof
