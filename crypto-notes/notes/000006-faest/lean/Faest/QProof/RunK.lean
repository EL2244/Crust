import Faest.QProof.Ev
/-! Quantum programs under a fixed oracle. -/
namespace Faest
variable {m d : Nat} {α β γ σ τ : Type} {S S' S'' : Sig}
namespace QProg

/-! ### Syntactic laws -/
@[simp] theorem pure_bind (a : α) (f : α → QProg S m d β) : (QProg.pure a).bind f = f a := rfl
theorem bind_assoc (p : QProg S m d α) (f : α → QProg S m d β) (g : β → QProg S m d γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp [bind, *]
theorem bind_pure (p : QProg S m d α) : p.bind .pure = p := by induction p <;> simp [bind, *]
theorem ofProg_bind (p : Prog S α) (f : α → Prog S β) :
    (ofProg (p.bind f) : QProg S m d β) = (ofProg p).bind fun a => ofProg (f a) := by
  induction p <;> simp [ofProg, bind, *]
@[simp] theorem ofProg_pure (a : α) : (ofProg (.pure a) : QProg S m d α) = .pure a := rfl
theorem lift_bind (g : (q : S.Q) → Prog S' (S.R q)) (p : QProg S m d α) (f : α → QProg S m d β) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  induction p <;> simp [lift, bind, bind_assoc, *]
theorem lift_ofProg (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    (ofProg p : QProg S m d α).lift g = ofProg (p.lift g) := by
  induction p <;> simp [lift, ofProg, ofProg_bind, *]
theorem lift_simulate (g : (q : S'.Q) → Prog S'' (S'.R q)) (h : Prog.Handler S S' σ) (ov)
    (p : QProg S m d α) (s : σ) :
    (p.simulate h ov s).lift g = p.simulate (fun q s => (h q s).lift g) ov s := by
  induction p generalizing s <;> simp [lift, simulate, lift_bind, lift_ofProg, *]
theorem simulate_bind (h : Prog.Handler S S' σ) (ov) (p : QProg S m d α) (f : α → QProg S m d β) (s : σ) :
    (p.bind f).simulate h ov s = (p.simulate h ov s).bind fun r => (f r.1).simulate h ov r.2 := by
  induction p generalizing s <;> simp [simulate, bind, bind_assoc, *]
theorem simulate_ofProg (h : Prog.Handler S S' σ) (ov) (p : Prog S α) (s : σ) :
    (ofProg p : QProg S m d α).simulate h ov s = ofProg (p.simulate h s) := by
  induction p generalizing s <;> simp [simulate, ofProg, ofProg_bind, *]

/-! ### `runK` -/
variable {H : Fn m}
@[simp] theorem runK_pure (a : α) (ψ : QState d) (K) : runK H (.pure a) ψ K = K a ψ := rfl
theorem runK_unif (n) (k : Fin (n + 1) → QProg (RO m) m d α) (ψ K) :
    runK H (.unif n k) ψ K = avg fun i => runK H (k i) ψ K := rfl
theorem runK_query (q : Query) (k : BitVec m → QProg (RO m) m d α) (ψ K) :
    runK H (.query q k : QProg (RO m) m d α) ψ K = runK H (k (H q)) ψ K := rfl
theorem runK_gate (U hU) (k : QProg (RO m) m d α) (ψ K) :
    runK H (.gate U hU k) ψ K = runK H k (applyGate U ψ) K := rfl
theorem runK_measure (b) (k : Bool → QProg (RO m) m d α) (ψ K) :
    runK H (.measure b k) ψ K = runK H (k true) (cut b true ψ) K + runK H (k false) (cut b false ψ) K := rfl
theorem runK_qquery (x put hk) (k : QProg (RO m) m d α) (ψ K) :
    runK H (.qquery x put hk k) ψ K = runK H k (fun w => ψ (put (H (x w)) w)) K := rfl
end QProg
open QProg

theorem runK_bind (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (ψ : QState d)
    (K : β → QState d → Rat) : (p.bind g).runK H ψ K = p.runK H ψ fun a χ => (g a).runK H χ K := by
  induction p generalizing ψ <;> simp [QProg.bind, runK, *]
theorem runK_ofProg (H : Fn m) (p : Prog (RO m) α) (ψ : QState d) (K : α → QState d → Rat) :
    (QProg.ofProg p : QProg (RO m) m d α).runK H ψ K = p.ev H fun a => K a ψ := by
  induction p <;> simp [ofProg, runK, Prog.ev, *]
theorem runK_ofProg_bind (H : Fn m) (p : Prog (RO m) α) (g : α → QProg (RO m) m d β) (ψ K) :
    ((QProg.ofProg p).bind g).runK H ψ K = p.ev H fun a => (g a).runK H ψ K := by
  rw [runK_bind, runK_ofProg]

section simulate
variable (H : Fn m) (h : Prog.Handler S (RO m) σ) (ov : σ → Query → Option (BitVec m))
theorem runK_sim_pure (a : α) (s ψ K) :
    ((QProg.pure a : QProg S m d α).simulate h ov s).runK H ψ K = K (a, s) ψ := rfl
theorem runK_sim_unif (n) (k : Fin (n + 1) → QProg S m d α) (s ψ K) :
    ((QProg.unif n k).simulate h ov s).runK H ψ K = avg fun i => ((k i).simulate h ov s).runK H ψ K := rfl
theorem runK_sim_query (q) (k : S.R q → QProg S m d α) (s ψ K) :
    ((QProg.query q k).simulate h ov s).runK H ψ K =
      (h q s).ev H fun r => ((k r.1).simulate h ov r.2).runK H ψ K := runK_ofProg_bind ..
theorem runK_sim_gate (U hU) (k : QProg S m d α) (s ψ K) :
    ((QProg.gate U hU k).simulate h ov s).runK H ψ K = (k.simulate h ov s).runK H (applyGate U ψ) K := rfl
theorem runK_sim_measure (b) (k : Bool → QProg S m d α) (s ψ K) :
    ((QProg.measure b k).simulate h ov s).runK H ψ K =
      ((k true).simulate h ov s).runK H (cut b true ψ) K + ((k false).simulate h ov s).runK H (cut b false ψ) K := rfl
theorem runK_sim_qquery (x put hk) (k : QProg S m d α) (s ψ K) :
    ((QProg.qquery x put hk k).simulate h ov s).runK H ψ K =
      (k.simulate h ov s).runK H (fun w => ψ (put (ovr (ov s) H (x w)) w)) K := rfl
end simulate

/-- Coupling of two simulations of one adversary, under two oracles. -/
theorem runK_sim_le {H H' : Fn m} {h : Prog.Handler S (RO m) σ} {h' : Prog.Handler S (RO m) τ} {ov ov'}
    (Rel : σ → τ → Prop) (hov : ∀ s t, Rel s t → ovr (ov s) H = ovr (ov' t) H')
    (hh : ∀ q s t, Rel s t → ∀ (F : S.R q × σ → Rat) (F' : S.R q × τ → Rat), (∀ r, 0 ≤ F' r) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → (h q s).ev H F ≤ (h' q t).ev H' F')
    {K : α × σ → QState d → Rat} {K' : α × τ → QState d → Rat} (h0 : ∀ r ψ, 0 ≤ K' r ψ)
    (hK : ∀ a s t ψ, Rel s t → K (a, s) ψ ≤ K' (a, t) ψ)
    (p : QProg S m d α) {s t} (hs : Rel s t) (ψ) :
    (p.simulate h ov s).runK H ψ K ≤ (p.simulate h' ov' t).runK H' ψ K' := by
  have nn : ∀ (p : QProg (RO m) m d (α × τ)) ψ, 0 ≤ p.runK H' ψ K' := fun p ψ => by
    induction p generalizing ψ with
    | pure a => exact h0 _ _
    | unif n k ih => exact avg_nonneg fun i => ih i _
    | query q k ih => exact ih _ _
    | gate U _ k ih => exact ih _
    | measure b k ih => exact Rat.add_nonneg (ih _ _) (ih _ _)
    | qquery x put _ k ih => exact ih _
  induction p generalizing s t ψ with
  | pure a => exact hK a s t ψ hs
  | unif n k ih => exact avg_mono fun i => ih i hs ψ
  | query q k ih =>
    rw [runK_sim_query, runK_sim_query]
    exact hh q s t hs _ _ (fun _ => nn _ _) fun r s' t' e => ih r e ψ
  | gate U _ k ih => exact ih hs _
  | measure b k ih =>
    rw [runK_sim_measure, runK_sim_measure]
    have := ih true hs (cut b true ψ); have := ih false hs (cut b false ψ); grind
  | qquery x put _ k ih => rw [runK_sim_qquery, runK_sim_qquery, hov s t hs]; exact ih hs _
theorem runK_sim_congr {H H' : Fn m} {h : Prog.Handler S (RO m) σ} {h' : Prog.Handler S (RO m) τ} {ov ov'}
    (Rel : σ → τ → Prop) (hov : ∀ s t, Rel s t → ovr (ov s) H = ovr (ov' t) H')
    (hh : ∀ q s t, Rel s t → ∀ (F : S.R q × σ → Rat) (F' : S.R q × τ → Rat),
      (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) → (h q s).ev H F = (h' q t).ev H' F')
    {K : α × σ → QState d → Rat} {K' : α × τ → QState d → Rat}
    (hK : ∀ a s t ψ, Rel s t → K (a, s) ψ = K' (a, t) ψ)
    (p : QProg S m d α) {s t} (hs : Rel s t) (ψ) :
    (p.simulate h ov s).runK H ψ K = (p.simulate h' ov' t).runK H' ψ K' := by
  induction p generalizing s t ψ with
  | pure a => exact hK a s t ψ hs
  | unif n k ih => exact avg_congr fun i => ih i hs ψ
  | query q k ih =>
    rw [runK_sim_query, runK_sim_query]
    exact hh q s t hs _ _ fun r s' t' e => ih r e ψ
  | gate U _ k ih => exact ih hs _
  | measure b k ih => rw [runK_sim_measure, runK_sim_measure, ih true hs, ih false hs]
  | qquery x put _ k ih => rw [runK_sim_qquery, runK_sim_qquery, hov s t hs]; exact ih hs _

/-- `P` holds at all leaves that are reachable under `H` (amplitudes are ignored). -/
def QProg.AllH (H : Fn m) (P : α → Prop) : QProg (RO m) m d α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, AllH H P (k i)
  | .query q k => AllH H P (k (H q))
  | .gate _ _ k => AllH H P k
  | .measure _ k => ∀ r, AllH H P (k r)
  | .qquery _ _ _ k => AllH H P k
theorem QProg.allH_of_forall {H : Fn m} {P : α → Prop} (h : ∀ a, P a) (p : QProg (RO m) m d α) : p.AllH H P := by
  induction p <;> simp [QProg.AllH, *]
theorem QProg.allH_bind {H : Fn m} {P : β → Prop} {p : QProg (RO m) m d α} {g : α → QProg (RO m) m d β} :
    (p.bind g).AllH H P ↔ p.AllH H fun a => (g a).AllH H P := by
  induction p <;> simp [QProg.AllH, QProg.bind, *]
theorem QProg.allH_ofProg {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} :
    (QProg.ofProg p : QProg (RO m) m d α).AllH H P ↔ p.AllH H P := by
  induction p <;> simp [QProg.AllH, Prog.AllH, ofProg, *]
theorem QProg.AllH.mono {H : Fn m} {P Q : α → Prop} {p : QProg (RO m) m d α} (h : p.AllH H P)
    (k : ∀ a, P a → Q a) : p.AllH H Q := by
  induction p with
  | pure a => exact k a h
  | unif n _ ih => exact fun i => ih i (h i)
  | query q _ ih => exact ih _ h
  | gate _ _ _ ih => exact ih h
  | measure _ _ ih => exact fun i => ih i (h i)
  | qquery _ _ _ _ ih => exact ih h
/-- An invariant of the handler holds at the end of a simulation. -/
theorem QProg.allH_simulate {H : Fn m} {h : Prog.Handler S (RO m) σ} {ov} {I : σ → Prop}
    (hI : ∀ q s, I s → (h q s).AllH H fun r => I r.2) (p : QProg S m d α) {s} (hs : I s) :
    (p.simulate h ov s).AllH H fun r => I r.2 := by
  induction p generalizing s with
  | pure a => exact hs
  | unif n _ ih => exact fun i => ih i hs
  | query q _ ih => exact QProg.allH_bind.2 (QProg.allH_ofProg.2 ((hI q s hs).mono fun r e => ih r.1 e))
  | gate _ _ _ ih => exact ih hs
  | measure _ _ ih => exact fun i => ih i hs
  | qquery _ _ _ _ ih => exact ih hs

theorem runK_mono_on {H : Fn m} {P : α → Prop} {p : QProg (RO m) m d α} (hp : p.AllH H P)
    {K K' : α → QState d → Rat} (h : ∀ a ψ, P a → K a ψ ≤ K' a ψ) (ψ) : p.runK H ψ K ≤ p.runK H ψ K' := by
  induction p generalizing ψ with
  | pure a => exact h a ψ hp
  | unif n k ih => exact avg_mono fun i => ih i (hp i) ψ
  | query q k ih => exact ih _ hp ψ
  | gate U _ k ih => exact ih hp _
  | measure b k ih =>
    rw [runK_measure, runK_measure]
    have := ih true (hp _) (cut b true ψ); have := ih false (hp _) (cut b false ψ); grind
  | qquery x put _ k ih => exact ih hp _
theorem runK_mono (H : Fn m) (p : QProg (RO m) m d α) {K K' : α → QState d → Rat}
    (h : ∀ a ψ, K a ψ ≤ K' a ψ) (ψ) : p.runK H ψ K ≤ p.runK H ψ K' :=
  runK_mono_on (QProg.allH_of_forall (P := fun _ => True) (fun _ => trivial) p) (fun a ψ _ => h a ψ) ψ
theorem runK_congr_on {H : Fn m} {P : α → Prop} {p : QProg (RO m) m d α} (hp : p.AllH H P)
    {K K' : α → QState d → Rat} (h : ∀ a ψ, P a → K a ψ = K' a ψ) (ψ) : p.runK H ψ K = p.runK H ψ K' :=
  Rat.le_antisymm (runK_mono_on hp (fun a ψ k => h a ψ k ▸ Rat.le_refl) ψ)
    (runK_mono_on hp (fun a ψ k => h a ψ k ▸ Rat.le_refl) ψ)
theorem runK_add (H : Fn m) (p : QProg (RO m) m d α) (K K' : α → QState d → Rat) (ψ) :
    p.runK H ψ (fun a χ => K a χ + K' a χ) = p.runK H ψ K + p.runK H ψ K' := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [runK_unif, ih, avg_add]
  | query q k ih => exact ih _ _
  | gate U _ k ih => exact ih _
  | measure b k ih => simp only [runK_measure, ih]; grind
  | qquery x put _ k ih => exact ih _
theorem runK_mul_left (H : Fn m) (p : QProg (RO m) m d α) (c : Rat) (K : α → QState d → Rat) (ψ) :
    p.runK H ψ (fun a χ => c * K a χ) = c * p.runK H ψ K := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [runK_unif, ih, avg_mul_left]
  | query q k ih => exact ih _ _
  | gate U _ k ih => exact ih _
  | measure b k ih => simp only [runK_measure, ih]; grind
  | qquery x put _ k ih => exact ih _
theorem runK_zero (H : Fn m) (p : QProg (RO m) m d α) (ψ) : p.runK H ψ (fun _ _ => 0) = 0 := by
  have := runK_mul_left H p 0 (fun _ _ => 0) ψ
  simpa using this
theorem runK_nonneg (H : Fn m) (p : QProg (RO m) m d α) {K : α → QState d → Rat} (h : ∀ a ψ, 0 ≤ K a ψ) (ψ) :
    0 ≤ p.runK H ψ K := by
  have := runK_mono H p (K := fun _ _ => 0) h ψ
  rwa [runK_zero] at this
theorem runK_norm (H : Fn m) (p : QProg (RO m) m d α) (ψ) : p.runK H ψ (fun _ χ => qnorm χ) ≤ qnorm ψ := by
  induction p generalizing ψ with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_le fun i => ih i ψ
  | query q k ih => exact ih _ _
  | gate U hU k ih => exact Rat.le_trans (ih _) (hU ψ)
  | measure b k ih =>
    rw [runK_measure, ← qnorm_cut b ψ]
    have := ih true (cut b true ψ); have := ih false (cut b false ψ); grind
  | qquery x put hk k ih => exact Rat.le_trans (ih _) (by rw [qnorm_put hk]; exact Rat.le_refl)
theorem runK_le_mul (H : Fn m) (p : QProg (RO m) m d α) {K : α → QState d → Rat} {c : Rat} (hc : 0 ≤ c)
    (h : ∀ a ψ, K a ψ ≤ c * qnorm ψ) (ψ) : p.runK H ψ K ≤ c * qnorm ψ :=
  Rat.le_trans (runK_mono H p h ψ) (by
    rw [runK_mul_left]; exact Rat.mul_le_mul_of_nonneg_left (runK_norm H p ψ) hc)
/-- Scaling the state, for continuations that are homogeneous of degree two. -/
theorem runK_smul (H : Fn m) (p : QProg (RO m) m d α) {K : α → QState d → Rat} (c : Rat)
    (h : ∀ a ψ, K a (fun w => c * ψ w) = c * c * K a ψ) (ψ) :
    p.runK H (fun w => c * ψ w) K = c * c * p.runK H ψ K := by
  induction p generalizing ψ with
  | pure a => exact h a ψ
  | unif n k ih => simp only [runK_unif, ih, avg_mul_left]
  | query q k ih => exact ih _ _
  | gate U _ k ih => rw [runK_gate, applyGate_smul]; exact ih _
  | measure b k ih => simp only [runK_measure, cut_smul, ih]; grind
  | qquery x put _ k ih => exact ih fun w => ψ (put (H (x w)) w)
theorem runK_QF (H : Fn m) (p : QProg (RO m) m d α) {K : α → QState d → Rat} (hK : ∀ a, QF (K a)) :
    QF fun ψ => p.runK H ψ K where
  nonneg := runK_nonneg H p fun a => (hK a).nonneg
  le ψ := Rat.le_trans (runK_mono H p (fun a => (hK a).le) ψ) (runK_norm H p ψ)
  tri ψ χ := by
    induction p generalizing ψ χ with
    | pure a => exact (hK a).tri ψ χ
    | unif n k ih => exact Tri.avg fun i => ih i ψ χ
    | query q k ih => exact ih _ _ _
    | gate U _ k ih => simp only [runK_gate, applyGate_add]; exact ih _ _
    | measure b k ih => simp only [runK_measure, cut_add]; exact (ih _ _ _).add (ih _ _ _)
    | qquery x put _ k ih => exact ih (fun w => ψ (put (H (x w)) w)) fun w => χ (put (H (x w)) w)
  neg ψ := by
    induction p generalizing ψ with
    | pure a => exact (hK a).neg ψ
    | unif n k ih => exact avg_congr fun i => ih i ψ
    | query q k ih => exact ih _ _
    | gate U _ k ih => simp only [runK_gate, applyGate_neg]; exact ih _
    | measure b k ih => simp only [runK_measure, cut_neg, ih]
    | qquery x put _ k ih => exact ih fun w => ψ (put (H (x w)) w)
theorem run_QF (H : Fn m) (p : QProg (RO m) m d α) {f : α → Rat} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    QF fun ψ => p.run H ψ f := runK_QF H p fun a => QF.mul (hf a).1 (hf a).2
theorem run_bind (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (ψ f) :
    (p.bind g).run H ψ f = p.runK H ψ fun a χ => (g a).run H χ f := runK_bind ..
theorem run_ofProg (H : Fn m) (p : Prog (RO m) α) (ψ : QState d) (f) :
    (QProg.ofProg p : QProg (RO m) m d α).run H ψ f = p.ev H f * qnorm ψ := by
  rw [QProg.run, runK_ofProg, Prog.ev_mul_right]
/-- The value only depends on the oracle at the points that the program can ask. -/
theorem runK_within {L} {p : QProg (RO m) m d α} (hp : p.Within L) {H H' : Fn m}
    (h : ∀ q ∈ L, H q = H' q) (ψ K) : p.runK H ψ K = p.runK H' ψ K := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (hp i) ψ
  | query q k ih => rw [runK_query, runK_query, h q hp.1]; exact ih _ (hp.2 _) ψ
  | gate U _ k ih => exact ih hp _
  | measure b k ih => simp only [runK_measure, ih _ (hp _)]
  | qquery x put _ k ih => simp only [runK_qquery, fun w => h _ (hp.1 w)]; exact ih hp.2 _

end Faest
