import Seed.Proof.PhaseDigestsFollow
import Seed.Proof.PhaseDigestsCollide
import Seed.Proof.LockTree
import Common.Tools.Calls
/-! # The claims with real digests, from those with a real KEM -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {y : Secrets F Bs Sd Cn EK f × Oracles w.toCore} {e : Hashes w.toCore Hs}
  {a : St Hs w} {N : ℕ}

theorem law_pair {Q St : Type} {R : Q → Type} (g : (x : Q) → St → R x × St) (init : St) (E : α → St → Prop)
    (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (g x s)) p (xs.foldr (fun x s => (g x s).2) init)).map fun r => E r.1 r.2) True =
      Tree.val (fun ys x => (g x (ys.foldr (fun x s => (g x s).2) init)).1)
        (fun a ys => if E a (ys.foldr (fun x s => (g x s).2) init) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (xs.foldr (fun x s => (g x s).2) init) <;> simp [hE]
  | draw q k ih => simp only [lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, Tree.val, PMF.pure_bind]
    exact ih _ (x :: xs)
theorem law_ask (v : KCall w.toCore) (g : v.Reply Sd Cn → β) (σ : Scene F w.τ) :
    lawWith (fun v σ => PMF.pure (serveK y.1 (addressed kem y.1) y.2 v σ)) (g <$> askK Sd Cn v) σ =
      .pure (g (serveK y.1 (addressed kem y.1) y.2 v σ).1, (serveK y.1 (addressed kem y.1) y.2 v σ).2) :=
  PMF.pure_bind _ _
theorem law_handle (u : DCall w.toCore Hs) :
    lawWith (fun v σ => PMF.pure (serveK y.1 (addressed kem y.1) y.2 v σ)) (handle c e u a.2.1) a.1 =
      .pure ((hreply kem c (y, e) a u, (hstep kem c (y, e) a u).2.1), (hstep kem c (y, e) a u).1) := by
  rcases u with (_ | _ | _ | _) | _ | _ | δ | ⟨δ, b, i, d⟩
  case hash => rfl
  case hashStream =>
    simp only [handle, hreply, hstep, grown]; cases pick e.1 a.2.1 .run δ <;> first | rfl | exact law_ask ..
  case hashWeigh =>
    simp only [handle, hreply, hstep, grown]; cases upWeigh e.1 c a.2.1 δ d <;> first | rfl | exact law_ask ..
  case act.round j x =>
    refine (law_ask ..).trans (congrArg (fun t => PMF.pure ((t, _), _)) ?_)
    simp only [serveK, Host.reply, hreply, outOf, Option.map_map]
    rfl
  all_goals exact law_ask ..
theorem law_serve (E : α → Scene F w.τ → Prop) (𝒜 : DAdversary w.toCore Hs Sd Cn α) (xs : List (DCall w.toCore Hs)) :
    ((lawWith (fun v σ => PMF.pure (serveK y.1 (addressed kem y.1) y.2 v σ))
      (𝒜.serve (handle c e) (hafter kem c (y, e) xs).2.1) (hafter kem c (y, e) xs).1).map fun r => E r.1.1 r.2) True =
      Tree.val (hrep kem c (y, e)) (fun a ys => if E a (hafter kem c (y, e) ys).1 then 1 else 0) 𝒜 xs := by
  induction 𝒜 generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (hafter kem c (y, e) xs).1 <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun v σ => PMF.pure (serveK y.1 (addressed kem y.1) y.2 v σ))
      (handle c e x (hafter kem c (y, e) xs).2.1) (fun r => (k r.1).serve (handle c e) r.2) (hafter kem c (y, e) xs).1
    rw [law_handle, PMF.pure_bind] at hb
    show ((lawWith _ (handle c e x _ >>= fun r => (k r.1).serve (handle c e) r.2) _).map _) True = _
    rw [hb, Tree.val]
    exact ih _ (x :: xs)
theorem play_sim (𝒜 : DAdversary w.toCore Hs Sd Cn α) (E : α → Host F w.τ → Scene F w.τ → Prop) :
    kPlay kem (toObjects c 𝒜) E =
      (Tree.prob (hrep kem c) 𝒜 fun a ω xs => E a (gOf kem ω) (hafter kem c ω xs).1).toReal := by
  unfold kPlay chance Tree.prob toObjects
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_map, PMF.map_comp]
  exact law_serve (fun a σ => E a _ σ) 𝒜 []
theorem sim_calls {𝒜 : DAdversary w.toCore Hs Sd Cn α} {o : DCall w.toCore Hs → Bool} {o' : KCall w.toCore → Bool} {n : ℕ}
    (h : 𝒜.Calls o n) (h1 : ∀ j, o' (.act (.corrupt j)) → o (.act (.corrupt j)))
    (h2 : ∀ j, o' (.act (.erase j)) → o (.act (.erase j))) (h3 : ∀ j, o' (.act (.fix j)) → o (.act (.fix j)))
    (h4 : ∀ j x x', o' (.act (.round j x')) → o (.act (.round j x))) (h5 : ∀ b, o' (.peek b) → o (.peek b))
    (h6 : ∀ δ r b i j v, o' (.hashStream r b i j v) → o (.hashStream δ b i j v))
    (h7 : ∀ δ r b i d d', o' (.hashWeigh r b i d') → o (.hashWeigh δ b i d)) : (toObjects c 𝒜).Calls o' n := by
  refine .sample_bind fun e => (((Prog.Calls.serve (k := 1) (fun x st => ?_) h _).mono (by simp))).map
  have one : ∀ {β : Type} (v : KCall w.toCore) (g : v.Reply Sd Cn → β), (o' v → o x) →
      (g <$> askK Sd Cn v).Calls o' (1 * (o x).toNat) := fun v g hv => ((Prog.Calls.call v).mono (by
    cases h1 : o' v
    · simp
    · simp [hv h1])).map
  rcases x with (_ | _ | _ | _) | _ | _ | _ | _
  · exact one _ _ (h1 _)
  · exact one _ _ (h2 _)
  · exact one _ _ (h4 _ _ _)
  · exact one _ _ (h3 _)
  · exact one _ _ (h5 _)
  · trivial
  · unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (h6 _ _ _ _ _ _)
  · unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (h7 _ _ _ _ _ _)

/-- The draws of both games: those of the game on digests, and the oracles on objects beside them. -/
def apart : Om Sd Cn Hs w ≃ (Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs) ×
    (w.τ.Run → Bool → F → F → K → Point F w.τ) × (w.τ.Run → Bool → F → (F → w.τ.PartD) → G) where
  toFun ω := (proj ω, ω.1.2.2)
  invFun a := ((a.1.1, a.1.2.1, a.2), a.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem play_eq' (𝒜 : DAdversary w.toCore Hs Sd Cn α) (E : α → Host F (τ w.toCore Hs) → Scene F (τ w.toCore Hs) → Prop) :
    dPlay kem 𝒜 E = (Tree.prob (fun ω : Om Sd Cn Hs w => rrep kem (proj ω)) 𝒜
      fun a ω xs => E a (gD kem ω.1.1 ω.1.2 ω.2) (rafter kem (proj ω) xs)).toReal := by
  refine Eq.trans ?_ (congrArg ENNReal.toReal (Tree.prob_comp apart (rrep kem) 𝒜
    fun a y xs => E a (dHost kem y.1 y.2.1 y.2.2) (rafter kem y xs)).symm)
  unfold dPlay chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_pair (serveD kem y.1 y.2.1 y.2.2) _ (fun a s => E a _ s) 𝒜 []
/-- An event on digests that gives an event on objects is no likelier than it, up to Collide. -/
theorem play_le (h0 : (0 : F) ∉ w.base.committee) (hN : #w.base.committee ≤ N) (h1' : 1 ≤ N)
    (𝒜 : DAdversary w.toCore Hs Sd Cn α) {q n : ℕ}
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls isRound n) (E : α → Host F (τ w.toCore Hs) → Scene F (τ w.toCore Hs) → Prop)
    (E' : α → Host F w.τ → Scene F w.τ → Prop) (hE : ∀ a (ω : Om Sd Cn Hs w) xs, Fine kem c ω xs →
      E a (gD kem ω.1.1 ω.1.2 (twin kem c xs ω).2) (rafter kem (proj (twin kem c xs ω)) xs) →
        E' a (gOf kem ω) (hafter kem c ω xs).1) :
    dPlay kem 𝒜 E ≤ kPlay kem (toObjects c 𝒜) E' + collide Hs N q n := by
  have h1 := Tree.good_le (rep := fun ω : Om Sd Cn Hs w => rrep kem (proj ω)) (ideal := hrep kem c)
    (good := Fine kem c) (twin kem c) (fun xs => twin_injOn h0) (fun xs ω hf x ys hy => rep_agrees h0 hf hy)
    (E₁ := fun a ω xs => ¬ E a (gD kem ω.1.1 ω.1.2 ω.2) (rafter kem (proj ω) xs))
    (E₂ := fun a ω xs => ¬ E' a (gOf kem ω) (hafter kem c ω xs).1) (fun a xs ω hf hn he => hn (hE a ω xs hf he)) 𝒜
  have h2 := ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) h1
  rw [Tree.toReal_not, ← play_eq'] at h2
  have h3 := Tree.toReal_not (hrep kem c) 𝒜 fun a ω xs => ¬ E' a (gOf kem ω) (hafter kem c ω xs).1 ∧ Fine kem c ω xs
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩)
    ((Tree.prob_mono (hrep kem c) 𝒜 fun a ω xs (h : ¬ (¬ E' a (gOf kem ω) (hafter kem c ω xs).1 ∧
      Fine kem c ω xs)) => (not_and_or.1 h).imp_left not_not.1).trans (Tree.prob_or_le _ _ _ _))
  rw [ENNReal.toReal_add (Tree.prob_ne_top _ _ _) (Tree.prob_ne_top _ _ _), ← play_sim] at h4
  linarith [collide_le (kem := kem) (c := c) hN h0 h1' 𝒜 q n hq hn]

theorem dclaim_of (hK : KClaim kem w) : DClaim kem w Hs := by
  intro N B η γ c hw hγ α 𝒜 q n l hq hn hl
  have h0 := hw.sizes.2.2.2.1
  have hN := hw.sizes.2.1
  have h1 : 1 ≤ N := by have := hw.sizes.1; omega
  have hr : 𝒜.Calls isRound n := by
    convert hn using 2 with u
    rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;> rfl
  obtain ⟨-, k1, k0, k2, k3⟩ := hK N B η γ hw hγ α (toObjects c 𝒜) q n l (by apply sim_calls hq <;> simp)
    (by apply sim_calls hn <;> simp) (by apply sim_calls hl <;> simp)
  refine ⟨by apply sim_calls hq <;> simp, ?_, ?_, ?_, fun D => ?_⟩
  · linarith [play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun _ g σ => g.Disorder σ) (fun _ g σ => g.Disorder σ)
      fun _ _ _ hf => disorder_of h0 hf]
  · linarith [play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun _ _ σ => σ.jammed) (fun _ _ σ => σ.jammed)
      fun _ _ _ hf a => (match_at h0 hf List.suffix_rfl).jammed ▸ a]
  · linarith [play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ)
      (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) fun _ _ _ hf => false_of h0 hf]
  · have a1 := play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun a _ _ => D a) (fun a _ _ => D a) fun _ _ _ _ => id
    have a2 := play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun a _ _ => ¬ D a) (fun a _ _ => ¬ D a)
      fun _ _ _ _ => id
    rw [play_eq', Tree.toReal_not, ← play_eq' 𝒜 fun a _ _ => D a, play_sim, Tree.toReal_not,
      ← play_sim 𝒜 fun a _ _ => D a] at a2
    obtain ⟨k3, k4⟩ := k3 D
    rw [abs_le] at k3 k4
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
end Seed.Phase.Real
