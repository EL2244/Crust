import Flurry.Proof.ClockTally
import Flurry.Proof.ClockAhead
import Flurry.Proof.ToPoolCount
/-! # The simulator's own hints against the leak machine: no call is refused on a true key, and a refusal loses on an ideal one -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {M : Machine}
  {E : Event G}

/-- The last check reads neither the pieces nor the machine. -/
theorem ends_eq (rho : Rho) (f : Forgery G) (m : Mem G) (K : Kept G) (w : Precision) :
    endsUnder g (M.hint s) (sim A (leaking A τ₀ t)) A (wonAt E τ₀) rho f ((m, wipe τ₀ K), w) =
      ends g (own' A τ₀ s t) A (wonAt E τ₀) rho f (m, K) ∧
    (K.dead → ends g (own' A τ₀ s t) A (wonAt E τ₀) rho f (m, K) = 0) := by
  have e : ∀ y, _ := same_f (g := g) (A := A) (τ₀ := τ₀) (s := s) (t := t) (M.hint s)
  have q : Quiet τ₀ g (M.hint s) (liftM (reading (own' A τ₀ s t) A (wonAt E τ₀) rho f))
      (liftM (reading (held A τ₀ t) A (wonAt E τ₀) rho f)) := by
    simp only [reading_eq, lift_bind]
    exact .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ => .bind (quiet_fips e _) fun _ =>
      .bind (quiet_fips e _) fun _ => .pure _
  have l := congrArg (mean · fun r => ind (r.1.1.elim False fun v => v m r.1.2)) ((q.all K).law w)
  simp only [lift_run, run_map, fx_map, mean_map] at l
  have fr := fx_leaves g (reading_frame (c := own' A τ₀ s t) (I := fun K1 => K.dead → K1.dead) (fun _ _ _ h => h) A
    (wonAt E τ₀) rho f K id)
  refine ⟨l.trans (mean_congr _ fun r hr => ?_), fun dd => mean_zero fun r hr => ?_⟩ <;> obtain ⟨d, ok, x, v⟩ := fr r hr
  · show ind (r.1 m (wipe τ₀ r.2)) = ind (r.1 m r.2); rw [v]; rfl
  · show ind (r.1 m r.2) = 0; rw [v]; exact if_neg fun c => c.1.1.2.2 (d dd)
theorem wipe_empty : wipe τ₀ (.empty : Kept G) = .empty := by
  simp only [wipe, Kept.empty]; congr 1; exact update_eq_self τ₀ (0 : ℕ → Pair)
/-- The values of the two runs. -/
abbrev left (g : (z : Bytes ⊕ Own G) → Plain G z) (A τ₀ s t) (E : Event G) (rho) (p : Prog (Call G) Call.Reply (Forgery G)) :=
  worth (atFixed g (own' A τ₀ s t) rho A) (ends g (own' A τ₀ s t) A (wonAt E τ₀) rho) p (.empty, .empty)
abbrev right (g : (z : Bytes ⊕ Own G) → Plain G z) (M : Machine) (A τ₀ s t) (E : Event G) (rho)
    (p : Prog (Call G) Call.Reply (Forgery G)) :=
  worth (atUnder g (M.hint s) (held A τ₀ t) rho A) (endsUnder g (M.hint s) (sim A (leaking A τ₀ t)) A (wonAt E τ₀) rho) p
    ((.empty, .empty), M.first)
theorem tied_empty : Tied τ₀ s (.empty : Kept G) := ⟨fun _ _ h => (nomatch h), fun h => (Nat.not_lt_zero _ h).elim⟩

theorem true_le {a1 a2 : ℝ} (keeps : G.Keeps a1 a2) (few : #G.C < G.T) {I : Mem G → Prop} (hI : Lasting I) (rho : Rho)
    (p : Prog (Call G) Call.Reply (Forgery G)) : left g A τ₀ s t E rho p ≤ right g (G.machine a1 a2) A τ₀ s t E rho p := by
  refine worth_le_of_rel (fun u v => v.1 = (u.1, wipe τ₀ u.2) ∧ I u.1 ∧ Tied τ₀ s u.2 ∧ Tally (G.machine a1 a2) τ₀ u.1 u.2 v.2)
    ?_ ?_ p _ _ ⟨by rw [wipe_empty], hI.start, tied_empty, ?_⟩
  · rintro f ⟨m, K⟩ ⟨_, w⟩ ⟨rfl, -⟩; exact (ends_eq rho f m K w).1.ge
  · rintro x ⟨m, K⟩ ⟨_, w⟩ F F' ⟨rfl, i, u, y⟩ hF
    rw [mean_congr (atFixed g (own' A τ₀ s t) rho A x (m, K)) (g' := fun r => if I r.2.1 then F r else 0) fun r hr =>
      (if_pos (fx_leaves g (hI.step _ _ _ _ rho A x (m, K) i) r hr)).symm]
    have fit {r m1 K1 w1} (h : Tied τ₀ s K1 ∧ Tally (G.machine a1 a2) τ₀ m1 K1 w1) :
        (if I m1 then F (r, m1, K1) else 0) ≤ F' (r, (m1, wipe τ₀ K1), w1) := by
      split_ifs with c; exacts [hF r _ _ ⟨rfl, c, h⟩, zero_le]
    have v := hI.inv m i
    refine step_le (rf := id) mix_le rfl rho x m K w _ F' (fun r m1 K1 c f => fit ⟨u.fix f, y.fix f c.1 (c.2.1 ▸ fun _ h => h) c.2.2⟩)
      (fun r o k => ⟨fun K1 f => fit ⟨u.fix f, y.fix f rfl (fun _ => List.mem_cons_of_mem _) fun _ => .inl⟩,
        fun s' K2 c pl => fit ⟨u.planted c pl, y.planted u pl o⟩⟩) fun κ τ k d a msg ct ask => ⟨?_, ?_⟩
    · exact fun _ r K2 mv => fit ⟨u.moved mv, y.early ask v mv⟩
    · exact fun fin na p hp o => ⟨fun _ => ⟨u.at hp, fun r K2 mv => fit ⟨u.moved mv, y.final u ask v fin na hp o mv⟩⟩,
        fun e no => (no (y.takes keeps few ask v (hI.inv _ (ask.after hI msg i)) fin na hp o e)).elim⟩
  · exact ⟨fun _ _ _ _ h => (nomatch h), fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h),
      fun ct T _ => by simp [binders, Mem.empty, Kept.empty]⟩

theorem ideal_le (hM : M.row = G.row) (rho : Rho) (p : Prog (Call G) Call.Reply (Forgery G)) :
    right g M A τ₀ s t E rho p ≤ left g A τ₀ s t E rho p := by
  refine (worth_le_bad (fun v u => v.1 = (u.1, wipe τ₀ u.2) ∧ Tied τ₀ s u.2) (fun v => ∃ K, v.1.2 = wipe τ₀ K ∧ K.dead)
    ?_ ?_ ?_ ?_ p).2 _ _ ⟨by rw [wipe_empty], tied_empty⟩
  · rintro x ⟨⟨m, _⟩, w⟩ ⟨K, rfl, dd⟩ r hr
    let K0 : Kept G := { K with secret := update K.secret τ₀ s }
    have e : wipe τ₀ K = wipe τ₀ K0 := by simp only [wipe, K0, update_idem]
    have bad {r m1 K1 w1} (h : K1.dead) : (ind ¬ ∃ K, ((r, (m1, wipe τ₀ K1), w1) :
        x.Reply × (Mem G × Kept G) × Precision).2.1.2 = wipe τ₀ K ∧ K.dead) = 0 := if_neg fun n => n ⟨K1, rfl, h⟩
    have := step_le (g := g) (A := A) (τ₀ := τ₀) (s := s) (t := t) (rf := id) mix_zero hM rho x m K0 w 0
      (fun r => ind ¬ ∃ K, r.2.1.2 = wipe τ₀ K ∧ K.dead) (fun r m1 K1 _ f => bad (f.dead dd))
      (fun r o k => ⟨fun K1 f => bad (f.dead dd), fun s K2 _ pl => bad (pl.dead dd)⟩) fun κ τ k d a msg ct _ =>
        ⟨fun _ r K2 mv => bad (mv.dead dd), fun _ _ p _ o => ⟨fun _ => ⟨fun e => e ▸ update_self .., fun r K2 mv =>
          bad (mv.dead dd)⟩, fun _ _ _ r K2 h => bad h⟩⟩
    by_contra n
    have z := (ENNReal.tsum_eq_zero.1 this) r
    simp only [ind, if_pos n, mul_one] at z
    rw [← e] at z; exact hr z
  · rintro f ⟨⟨m, _⟩, w⟩ ⟨K, rfl, dd⟩
    exact (ends_eq rho f m K w).1.trans ((ends_eq (M := M) rho f m K w).2 dd)
  · rintro f ⟨_, w⟩ ⟨m, K⟩ ⟨rfl, -⟩; exact (ends_eq rho f m K w).1.le
  · rintro x ⟨_, w⟩ ⟨m, K⟩ F' F ⟨rfl, u⟩ hB hF
    have fit {r m1 K1 w1} (h : Tied τ₀ s K1) : F (r, m1, K1) ≥ F' (r, (m1, wipe τ₀ K1), w1) := hF r _ _ ⟨rfl, h⟩
    exact step_le (rf := id) mix_ge hM rho x m K w F F' (fun r m1 K1 _ f => fit (u.fix f))
      (fun r o k => ⟨fun K1 f => fit (u.fix f), fun s K2 c pl => fit (u.planted c pl)⟩)
      fun κ τ k d a msg ct _ => ⟨fun _ r K2 mv => fit (u.moved mv), fun _ _ p hp o =>
        ⟨fun _ => ⟨u.at hp, fun r K2 mv => fit (u.moved mv)⟩, fun _ _ _ r K2 h => (hB r _ ⟨K2, rfl, h⟩).trans_le zero_le⟩⟩

/-! ## The two sides as programs on the same oracles -/
/-- The machine's game on the oracles of `Plain`. -/
def machineRun (M : Machine) (real : Prop) (E : Event G) (𝒜 : Attacker G) (τ₀ : ℕ) : Prog (Bytes ⊕ Own G) (Plain G) Prop := do
  let A ← sample (unif Mat); let x ← sample (M.draw real A)
  Prod.fst <$> (play (held A τ₀ x.2) A .empty 𝒜 (reading (sim A (leaking A τ₀ x.2)) A (wonAt E τ₀))).serve
    (passOwn (M.hint x.1)) M.first
theorem chance_run (real : Prop) (𝒜 : Attacker G) :
    M.chance real (toLeak E 𝒜 τ₀) = (chance (machineRun M real E 𝒜 τ₀)).toReal := by
  rw [← Pr_aside]; simp only [Machine.chance, toLeak, simulate, beside_aside]; rfl
theorem mean_run (real : Prop) (𝒜 : Attacker G) : mean (Common.fixed g (machineRun M real E 𝒜 τ₀)) ind =
    mean (unif Mat) fun A => mean (M.draw real A) fun x => mean (unif Rho) fun rho => right g M A τ₀ x.1 x.2 E rho (𝒜 rho A) := by
  simp only [machineRun, fx_bind, fx_sample, mean_bind, fx_map, mean_map, fixed_serve]
  refine congrArg _ (funext fun A => congrArg _ (funext fun x => ?_))
  show mean (run (under g (M.hint x.1)) _ _) _ = _
  simp only [play, run_bind, run_sample, mean_bind, mean_map, run_pure, mean_pure]
  refine congrArg _ (funext fun rho => ?_)
  exact worth_serve (under g (M.hint x.1)) _
    (fun r t => endsUnder g (M.hint x.1) (sim A (leaking A τ₀ x.2)) A (wonAt E τ₀) rho r.1 (r.2, t)) (𝒜 rho A) _ _
/-- The run with the simulator's own keys, with the piece `τ₀` drawn ahead. -/
theorem mean_own (mk : Mat → Maker) (same : ∀ A i, i ≠ τ₀ → mk A i = trueKey A i) (l : Mat → PMF (Pair × Vec 6 Fq))
    (law : ∀ A rest, ((gauss₂ G.π1 G.π2).bind fun s => (mk A τ₀ rest s).map (s, ·)) = l A) (𝒜 : Attacker G) :
    mean (Common.fixed g (game (fun A => guard (sim A (solo (mk A)))) (pure .empty) (wonAt E τ₀) 𝒜)) ind =
      mean (unif Mat) fun A => mean (l A) fun x => mean (unif Rho) fun rho => left g A τ₀ x.1 x.2 E rho (𝒜 rho A) := by
  rw [mean_game]
  refine congrArg _ (funext fun A => ?_)
  rw [mean_pure', mean_comm]
  refine congrArg _ (funext fun rho => (ahead g A rho _ (same A) (l A) (law A) _ _).symm.trans ?_)
  have f (x : Pair × Vec 6 Fq) : (own' (G := G) A τ₀ x.1 x.2).callH = (guard (sim A (solo (mk A)))).callH := by
    unfold Code.callH; dsimp only [own', guard, sim, solo, given]
  have e (x : Pair × Vec 6 Fq) : ends g (own' A τ₀ x.1 x.2) A (wonAt E τ₀) rho =
      ends g (guard (sim A (solo (mk A)))) A (wonAt E τ₀) rho := by funext φ s; simp only [ends, reading, f]
  simp only [left, e]

end Flurry.Clock

/-! ## The count of calls for hints -/
namespace Flurry.ToPool
open Classical Finset Function
variable {G : Setting} {A : Mat} {τ₀ : ℕ} {t : Vec 6 Fq} {E : Event G}
abbrev asks : (Bytes ⊕ Ask) ⊕ Own G → Bool := Sum.elim Sum.isRight fun _ => false
theorem hash_none (y) (K : Kept G) : Law.Calls asks (readH (leaking (G := G) A τ₀ t).h y K) 0 := by
  rw [readH]; cases K.set y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem ask_parts (m : Mem G) :
    Parts (fun n _ p => ACalls asks p n) (sim A (leaking A τ₀ t)) ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ m where
  h x := calls_H (readH_none x)
  f y := calls_fips (hash_none y)
  offer _ _ := front (.sample _) fun _ => front (each_none fun _ => .ite _ (pair_none _ _ _ _) (.sample _)) fun _ =>
    front (.modify _) fun _ => .pure _
  «open» _ _ := front (.sample _) fun _ => .ite _
    (front (turns_none _) fun _ => front .get fun _ => front (each_none fun _ => .ite _ (.up (own_none _)) (.pure _)) fun _ =>
      front (.act fun K => by dsimp only [leaking]; split_ifs; exacts [trivial, fun _ _ _ _ => trivial]) fun _ =>
      front (.modify _) fun _ => .pure _)
    (front (.sample _) fun _ => front (.modify _) fun _ => .pure _)
  keep _ _ _ _ _ := front (base_none _ _ _ _) fun _ => front (.modify _) fun _ => pair_none _ _ _ _
  enter _ _ _ _ _ _ := front (base_none _ _ _ _) fun _ => front .get fun _ => front (pair_none _ _ _ _) fun _ =>
    front (.test _) fun _ => front (.modify _) fun _ => .sample _
  commit _ := front (.sample _) fun _ => front (.modify _) fun _ => .pure _
  reveal _ _ _ _ := front (.sample _) fun _ => front (spins_none _) fun _ => .ite _
    (front (.test _) fun _ => front .get fun _ => front (.need _) fun _ =>
      front (each_none fun _ => .ite _ (.up (own_none _)) (front .get fun _ => .pure _)) fun _ => front (.sample _) fun _ =>
      front .get fun _ => front (.up (hash_none _ _)) fun _ => ACalls.bind (a := 1) (b := 0)
      (.act fun K => by dsimp only [leaking]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]) fun _ =>
      front (.modify _) fun _ => front (.need _) fun _ => front (.modify _) fun _ => .pure _)
    (.mono (front (.act fun _ _ _ => trivial) fun _ => front (.modify _) fun _ => .pure _) (Nat.zero_le 1))
  answer _ _ _ _ _ _ _ := front .get fun _ => front (.test _) fun _ =>
    front (each_none fun _ => .ite _ (pair_none _ _ _ _) (.pure _)) fun _ => front (turns_none _) fun _ =>
    front .get fun _ => .ite _ (.pure _) (front (.sample _) fun _ => front (.set _) fun _ => .pure _)
  give _ _ _ := pair_none _ _ _ _
  take _ _ _ _ := front (pair_none _ _ _ _) fun _ => .pure _
theorem ask_calls (𝒜 : Attacker G) (v : ℕ) (h : ∀ rho A, (𝒜 rho A).Calls Call.isReveal v) :
    Law.Calls Sum.isRight (toLeak E 𝒜 τ₀ A t) v := by
  refine aside_calls fun rho _ => ?_
  show Law.Calls asks ((𝒜 rho A).serve _ _ >>= _) (v + (7 * 0 + 0))
  refine calls_add (serve_marked (fun x s => ?_) _ v _ (law_calls (h rho A))) fun r =>
    calls_add (reading_calls (c := sim A (leaking A τ₀ t)) hash_none A _ rho r.1 r.2.2) fun _ => trivial
  refine Law.calls_mono (step_calls rho A x s ((ask_parts s.1).guard (graded_calls _))) ?_
  cases x <;> simp [Costs.step, Call.isReveal]
end Flurry.ToPool
namespace Flurry
open Clock Function
theorem leaks (keeping : Keeping) : Leaks := fun G eS a1 a2 fit keeps E 𝒜 qS qD v τ hs => by
  obtain ⟨I, hI⟩ := keeping G fit.few.1 fit.small.2
  simp only [alone]
  rw [chance_run, chance_run, ← Shift.chance_sample (unif (Vec 6 Fq)) fun t =>
    game (fun A => guard (sim A (solo (fixedAt t τ A)))) (pure .empty) (wonAt E τ) 𝒜]
  refine ⟨ENNReal.toReal_mono (chance_ne_top _) ?_, fun A t => ToPool.ask_calls 𝒜 v fun rho A => (hs rho A).2.2,
    ENNReal.toReal_mono (chance_ne_top _) ?_⟩ <;>
    refine (chance_le 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]) <;> rw [one_mul, add_zero, mean_run]
  · rw [mean_own trueKey (fun _ _ _ => rfl) ((G.machine a1 a2).draw True) fun A rest => by
      simp only [Machine.draw, if_true, trueKey, pure_bind]; exact congrArg _ (funext fun s => PMF.pure_map _ _)]
    exact mean_mono _ fun A _ => mean_mono _ fun x _ => mean_mono _ fun rho _ => true_le keeps fit.few.1 hI rho _
  · rw [fx_bind, fx_sample, mean_bind]
    simp only [fun t => mean_own (g := g) (E := E) (τ₀ := τ) (fixedAt t τ)
      (fun A i hi => by funext r s; simp only [fixedAt, if_neg hi, trueKey])
      (fun _ => (gauss₂ G.π1 G.π2).map (·, t)) (fun A rest => by
        simp only [fixedAt, if_true]; exact congrArg _ (funext fun s => PMF.pure_map _ _)) 𝒜, mean_map]
    rw [mean_comm (unif (Vec 6 Fq))]
    refine mean_mono _ fun A _ => ?_
    rw [mean_comm (unif (Vec 6 Fq))]
    simp only [Machine.draw, if_false, mean_bind', mean_pure']
    exact mean_mono _ fun s _ => mean_mono _ fun t _ => mean_mono _ fun rho _ => ideal_le rfl rho _
end Flurry
