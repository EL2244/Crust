import Gyre.Links.Proof.Scrub
/-! # Dropping false tags costs one guess for each -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {m : Mem p π} {T : Tables p π}

theorem look_one : look (p := p) (π := π) 1 = look 2 := by
  funext z keys honest m x
  unfold look
  simp only [show ((1 : Stage) = 0) = False by decide, show ((2 : Stage) = 0) = False by decide,
    show ((1 : Stage) = 3) = False by decide, show ((2 : Stage) = 3) = False by decide]
theorem inside_one (c : Code p π α) : inside 1 z keys m c = inside 2 z keys m c := by unfold inside; rw [look_one]
theorem near_valid (h : Clean keys m T) {n : ℕ} {x : Proc p π} {M} (hx : m.state.procs[n]? = some x) (hM : x.members = some M)
    (ho : n ∉ m.opened) (y : Party p → Claim p π) (τ : Proofs p π) (F : Finset (Party p) → Code p π α) :
    Near (p.N * (2 ^ 256)⁻¹) (inside 2 z keys m (valid enc x (x.job, M.1) y τ >>= F))
      (inside 2 z keys m (valid enc x (x.job, M.1) y (scrub m.state x (x.job, M.1) y τ) >>= F)) T := by
  obtain ⟨f1, f2, f3, -⟩ := h.1 n x hx
  obtain ⟨f3, f4⟩ := f3 M hM
  rw [inside_eq, inside_eq, valid, valid, ← bind_pure_comp, ← bind_pure_comp, bind_assoc, bind_assoc, serve_seq, serve_seq]
  refine Near.left ?_ _
  let bad (i : Party p) : Prop := (∃ a, τ i = some (.inl a)) ∧
    ¬ (i ∈ p.C ∨ ∃ w ∈ m.state.dealer (x.job, M.1) i, y i ∈ w.2.said ∧ (w.2.keys x.party).isSome)
  have mine (i) (b) : ((fun (b : Key) => b) <$> ask (.tag (x.out i) (x.job, M.1) x.party i (y i))).serve (serving 2 z keys m) b =
      (·, b) <$> priv (.tag (x.out i) (x.job, M.1) x.party i (y i)) := by
    rw [id_map', ask, serve_call, serving, look]
    dsimp only
    rw [if_pos ⟨by simp [drawn, f1, f3, f2, f4, Option.filter], .inl trivial⟩]
  have tagged (i) (a : Key) (b) : ((fun (b : Key) => a = b) <$> ask (.tag (x.out i) (x.job, M.1) x.party i (y i))).serve
      (serving 2 z keys m) b = (fun (c : Key) => (a = c, b)) <$> priv (.tag (x.out i) (x.job, M.1) x.party i (y i)) := by
    have := mine i b
    rw [id_map'] at this
    rw [serve_map, this, Functor.map_map]
  refine near_each _ _ _ (fun i => if bad i then some (.inr (.tag (x.out i) (x.job, M.1) x.party i (y i))) else none)
    (fun i a e b U hU => ?_) (fun i e => ?_) (fun i j a b ne e => ?_) _ _ fun i a e => ?_
  · split at e
    swap; · cases e
    next hb =>
      cases e
      obtain ⟨⟨a, ha⟩, hb⟩ := hb
      simp only [scrub, ha, if_neg hb]
      rw [tagged]
      exact near_guess _ _ _ _ _ a (·, b) hU
  · have hb : ¬ bad i := fun hb => by simp [hb] at e
    have : scrub m.state x (x.job, M.1) y τ i = τ i := by
      unfold scrub; split
      · next a ha => rw [if_pos (by by_contra hc; exact hb ⟨⟨a, ha⟩, hc⟩), ha]
      · rfl
    rw [this]
  · split at e
    swap; · cases e
    cases e
    split
    · rw [tagged]; exact Path.map (mid := fun _ => True) ⟨fun e => ne (by injection e with e; injection e), fun _ _ => trivial⟩ fun _ _ => trivial
    · rw [signedBy, Option.elim, use, serve_call, serving]
      exact (path_service (S := fun _ => True) (z := z) (.verify i _ _) b (fun _ _ => trivial) fun _ _ _ => trivial).mono (fun _ => False.elim) fun _ _ => trivial
    · trivial
  · split at e
    swap; · cases e
    next hb =>
      cases e
      by_contra hc
      rcases h.2 _ hc _ _ _ _ _ rfl with h1 | ⟨k, h1, h2⟩ | ⟨w, h1, h2⟩
      · exact hb.2 (.inl h1)
      · cases f3.symm.trans h1; exact ho h2
      · exact hb.2 (.inr ⟨w, h1, h2⟩)
theorem near_drive (h : Clean keys m T) (mv : Move p π) (ho : mv.proc ∉ m.opened) :
    Near (p.N * (2 ^ 256)⁻¹) (inside 2 z keys m (drive enc Γ H E mv m.state))
      (inside 2 z keys m (drive enc Γ H E (sieve m.state mv) m.state)) T := by
  unfold sieve
  split
  swap; · exact Near.refl _ _ _
  rename_i x hx
  split
  · rename_i M V n τ hM hV
    simp only [drive, Move.proc] at hx ho ⊢
    simp only [hx, hM, Option.elim, step, hV]
    generalize place Γ H E m.state x = pl
    obtain ⟨c, locked⟩ := pl
    cases x.halted
    swap; · exact Near.refl _ _ _
    cases c
    case echo => simp only [← bind_pure_comp]; exact near_valid h hx hM ho _ _ _
    all_goals exact Near.refl _ _ _
  · rename_i M V n P τ hM hV
    simp only [drive, Move.proc] at hx ho ⊢
    simp only [hx, hM, Option.elim, step, hV]
    generalize place Γ H E m.state x = pl
    obtain ⟨c, locked⟩ := pl
    cases x.halted
    swap; · exact Near.refl _ _ _
    cases c
    case «show» => exact near_valid h hx hM ho _ _ _
    all_goals exact Near.refl _ _ _
  · rename_i M n τ hM
    simp only [drive, Move.proc] at hx ho ⊢
    simp only [hx, hM, Option.elim, step, ← bind_pure_comp]
    exact near_valid h hx hM ho _ _ _
  · exact Near.refl _ _ _
theorem near_host (h : Clean keys m T) (x : In p π ⊕ Move p π) : Near (x.isRight.toNat * (p.N * (2 ^ 256)⁻¹))
    (host 1 z keys ω enc Γ H E x m) (host 2 z keys ω enc Γ H E x m) T := by
  cases x with
  | inl x => unfold host; rw [look_one]; exact Near.refl _ _ _
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq, eq, dealAt_eq, dealAt_eq]; simp only [inside_one]; exact Near.refl _ _ _
    · rw [eq, eq, inside_one, ← bind_pure_comp, ← bind_pure_comp]
      refine Near.left ?_ _
      rw [show strict 1 m mv = mv from if_pos (.inl (by decide)), strict]
      split
      · exact Near.refl _ _ _
      · next ho => simpa using near_drive h mv fun e => ho (.inr e)
theorem scrub_run {A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α} {a : ℕ} (hA : A.Calls Sum.isRight a)
    {φ : α × Mem p π → ℝ≥0∞} (h1 : ∀ y, φ y ≤ 1) (h : Clean keys m T) :
    val (A.serve (host 1 z keys ω enc Γ H E) m) φ T ≤ val (A.serve (host 2 z keys ω enc Γ H E) m) φ T + a * (p.N * (2 ^ 256)⁻¹) := by
  induction A generalizing a m T with
  | ret y => exact le_self_add
  | draw l k ih =>
    show mean (PMF.bind _ _) _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, mean_bind, ← mean_const l (a * _), ← mean_add]
    exact mean_mono _ fun b _ => ih b (hA b) h
  | ask x k ih =>
    refine (near_host h x _ (fun r => (k r.1).serve (host 1 z keys ω enc Γ H E) r.2) φ h1).trans ?_
    show _ ≤ val (_ >>= _) _ _ + _
    rw [val_seq, val_seq, ← Nat.sub_add_cancel hA.1, Nat.cast_add, add_mul, ← add_assoc]
    gcongr
    rw [← mean_const (runs _ T) (_ * _), ← mean_add]
    exact mean_mono _ fun r hr => ih r.1.1 (hA.2 _) (clean_step x h r hr)
theorem scrubs {Γ : Suite} : Scrubs Γ := fun p π enc H E 𝒜 NG N Q a _ _ hc _ => by
  dsimp only
  rw [wins_eq, wins_eq]
  have le (g) : (mean (Env.closed.law (seeds π)) fun z => mean (unif _) fun keys => mean (unif _) fun ω =>
      winsAt g enc Γ H E NG N 𝒜 z keys ω) ≤ 1 :=
    mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le_one _ (fun _ => ind_le_one _) _
  have : (mean (Env.closed.law (seeds π)) fun z => mean (unif _) fun keys => mean (unif _) fun ω =>
      winsAt 1 enc Γ H E NG N 𝒜 z keys ω) ≤ (mean (Env.closed.law (seeds π)) fun z => mean (unif _) fun keys =>
      mean (unif _) fun ω => winsAt 2 enc Γ H E NG N 𝒜 z keys ω) + a * (p.N * (2 ^ 256)⁻¹) := by
    rw [← mean_const (Env.closed.law (seeds π)) (a * _), ← mean_add]
    refine mean_mono _ fun z _ => ?_
    rw [← mean_const (unif (Fin p.procs → Party p → Key)) (a * _), ← mean_add]
    refine mean_mono _ fun keys _ => ?_
    rw [← mean_const (unif (Coins p)) (a * _), ← mean_add]
    exact mean_mono _ fun ω _ => scrub_run (hc _).2 (fun _ => ind_le_one _) ⟨fun n x h => by simp [Mem.first] at h, fun _ h => (h rfl).elim⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨((le 2).trans_lt ENNReal.one_lt_top).ne, by finiteness⟩) this).trans ?_
  rw [ENNReal.toReal_add ((le 2).trans_lt ENNReal.one_lt_top).ne (by finiteness)]
  gcongr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [div_eq_mul_inv]
  have : (0 : ℝ) ≤ a * (p.N * (2 ^ 256)⁻¹) := by positivity
  linarith
end Gyre.Links.Shape
