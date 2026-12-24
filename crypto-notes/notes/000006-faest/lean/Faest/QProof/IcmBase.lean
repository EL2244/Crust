import Faest.Spec.QIdealCipher
import Faest.QProof.Run
import Faest.QProof.BBBV
import Faest.Proof.IdealBase
import Faest.Proof.IdealFat
/-! Quantum programs with cipher calls, under a fixed random oracle. -/
namespace Faest.QI
open Prog hiding pure bind
variable {S : Sig} {κ n m d : Nat} {α β σ Ω : Type}

abbrev CP (S : Sig) (κ n m d : Nat) (α : Type) := QProg (S.qcipher κ n d) m d α
/-- Answers to cipher calls, which may depend on the state of the handler. -/
abbrev Orc (σ : Type) (κ n : Nat) := σ → CipherQ κ n → BitVec n

def sup (u : SuperQ κ n d) (g : CipherQ κ n → BitVec n) (ψ : QState d) : QState d := fun w => ψ (u.put (g (u.c w)) w)

/-- `Gc` answers the classical calls and `Gq` those in superposition. -/
noncomputable def runC (H : Fn m) (h : Handler S Sig.empty σ) (Gc Gq : Orc σ κ n) :
    CP S κ n m d α → σ → QState d → (α → σ → QState d → Rat) → Rat
  | .pure a, s, ψ, K => K a s ψ
  | .unif _ k, s, ψ, K => avg fun i => runC H h Gc Gq (k i) s ψ K
  | .query (.ask q) k, s, ψ, K => (h q s).expect fun r => runC H h Gc Gq (k r.1) r.2 ψ K
  | .query (.call c) k, s, ψ, K => runC H h Gc Gq (k (Gc s c)) s ψ K
  | .query (.super u) k, s, ψ, K => runC H h Gc Gq (k ()) s (sup u (Gq s) ψ) K
  | .gate U _ k, s, ψ, K => runC H h Gc Gq k s (applyGate U ψ) K
  | .measure b k, s, ψ, K => runC H h Gc Gq (k true) s (cut b true ψ) K + runC H h Gc Gq (k false) s (cut b false ψ) K
  | .qquery x put _ k, s, ψ, K => runC H h Gc Gq k s (fun w => ψ (put (H (x w)) w)) K

def fixH (H : Fn m) (p : Prog (RO m) α) : Prog Sig.empty α := p.lift (S := RO m) fun q => .pure (H q)
/-- A handler without state. -/
def flat (H : Fn m) (g : (q : S.Q) → Prog (RO m) (S.R q)) : Handler S Sig.empty Unit :=
  fun q _ => (fixH H (g q)).bind fun r => .pure (r, ())
def roH (H : Fn m) : Handler (RO m) Sig.empty Unit := fun q _ => .pure (H q, ())
abbrev ans (E : Cipher κ n) : Orc σ κ n := fun _ => E.answer
def Kb : Bool → σ → QState d → Rat := fun a _ χ => b2r a * qnorm χ

theorem expect_fixH (H : Fn m) (p : Prog (RO m) α) (f) : (fixH H p).expect f = p.ev H f := by
  induction p with
  | pure a => rfl
  | unif j k ih => exact (expect_unif _ _ _).trans (avg_congr ih)
  | query q k ih => exact ih _
theorem qn_sup (u : SuperQ κ n d) (g ψ) : qnorm (sup u g ψ) = qnorm ψ := by
  rw [qnorm_eq, qnorm_eq]
  exact lsum_invol (σ := fun w => u.put (g (u.c w)) w) (fun w => by rw [(u.keeps _ w).1, (u.keeps _ w).2])
    fun w => ψ w * ψ w

theorem run_sim (H : Fn m) (h : Handler S (RO m) σ) (E : Cipher κ n) (B : CP S κ n m d α) (s ψ K) :
    ((B.given E).simulate h (fun _ _ => none) s).runK H ψ K =
      runC H (fun q s => fixH H (h q s)) (ans E) (ans E) B s ψ fun a s χ => K (a, s) χ := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif j k ih => exact avg_congr fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ask q => rw [QProg.given, runK_sim_query, runC, expect_fixH]; simp only [ih]
    | call c => exact ih _ s ψ
    | super u => rw [QProg.given, runK_sim_gate, Laws.apply_perm]; exact ih _ s _
  | gate U hU k ih => exact ih s _
  | measure b k ih => rw [QProg.given, runK_sim_measure, ih, ih]; rfl
  | qquery x put hk k ih => exact ih s _
theorem run_lift (H : Fn m) (g : (q : S.Q) → Prog (RO m) (S.R q)) (E : Cipher κ n) (B : CP S κ n m d α) (ψ K) :
    ((B.given E).lift g).runK H ψ K = runC H (flat H g) (ans E) (ans E) B () ψ fun a _ χ => K a χ := by
  induction B generalizing ψ with
  | pure a => rfl
  | unif j k ih => exact avg_congr fun i => ih i ψ
  | query q k ih =>
    cases q with
    | ask q => rw [QProg.given, QProg.lift, runK_ofProg_bind, runC, flat, expect_bind, expect_fixH]; simp only [ih, expect_pure]
    | call c => exact ih _ ψ
    | super u => rw [QProg.given, QProg.lift, QProg.runK_gate, Laws.apply_perm]; exact ih _ _
  | gate U hU k ih => exact ih _
  | measure b k ih => rw [QProg.given, QProg.lift, QProg.runK_measure, ih, ih]; rfl
  | qquery x put hk k ih => exact ih _
theorem run_given (H : Fn m) (E : Cipher κ n) (B : CP (RO m) κ n m d α) (ψ K) :
    (B.given E).runK H ψ K = runC H (roH H) (ans E) (ans E) B () ψ fun a _ χ => K a χ := by
  induction B generalizing ψ with
  | pure a => rfl
  | unif j k ih => exact avg_congr fun i => ih i ψ
  | query q k ih =>
    cases q with
    | ask q => exact ih _ ψ
    | call c => exact ih _ ψ
    | super u => rw [QProg.given, QProg.runK_gate, Laws.apply_perm]; exact ih _ _
  | gate U hU k ih => exact ih _
  | measure b k ih => rw [QProg.given, QProg.runK_measure, ih, ih]; rfl
  | qquery x put hk k ih => exact ih _

variable {H : Fn m} {h : Handler S Sig.empty σ} {Gc Gq : Orc σ κ n}
theorem runC_mono {K K' : α → σ → QState d → Rat} (e : ∀ a s ψ, K a s ψ ≤ K' a s ψ) (B : CP S κ n m d α) (s ψ) :
    runC H h Gc Gq B s ψ K ≤ runC H h Gc Gq B s ψ K' := by
  induction B generalizing s ψ with
  | pure a => exact e a s ψ
  | unif j k ih => exact avg_mono fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ask q => exact expect_mono _ fun r => ih _ _ _
    | call c => exact ih _ _ _
    | super u => exact ih _ _ _
  | gate U hU k ih => exact ih _ _
  | measure b k ih => simp only [runC]; have := ih true s (cut b true ψ); have := ih false s (cut b false ψ); grind
  | qquery x put hk k ih => exact ih _ _
theorem runC_add (K K' : α → σ → QState d → Rat) (B : CP S κ n m d α) (s ψ) :
    runC H h Gc Gq B s ψ (fun a s χ => K a s χ + K' a s χ) = runC H h Gc Gq B s ψ K + runC H h Gc Gq B s ψ K' := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif j k ih => simp only [runC, ih, avg_add]
  | query q k ih =>
    cases q with
    | ask q => simp only [runC, ih, expect_add]
    | call c => exact ih _ _ _
    | super u => exact ih _ _ _
  | gate U hU k ih => exact ih _ _
  | measure b k ih => simp only [runC, ih]; grind
  | qquery x put hk k ih => exact ih _ _
theorem runC_mul_left (c : Rat) (K : α → σ → QState d → Rat) (B : CP S κ n m d α) (s ψ) :
    runC H h Gc Gq B s ψ (fun a s χ => c * K a s χ) = c * runC H h Gc Gq B s ψ K := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif j k ih => simp only [runC, ih, avg_mul_left]
  | query q k ih =>
    cases q with
    | ask q => simp only [runC, ih, expect_mul_left]
    | call z => exact ih _ _ _
    | super u => exact ih _ _ _
  | gate U hU k ih => exact ih _ _
  | measure b k ih => simp only [runC, ih]; grind
  | qquery x put hk k ih => exact ih _ _
theorem runC_expect (μ : Prog Sig.empty Ω) (K : Ω → α → σ → QState d → Rat) (B : CP S κ n m d α) (s ψ) :
    runC H h Gc Gq B s ψ (fun a s χ => μ.expect fun ω => K ω a s χ) = μ.expect fun ω => runC H h Gc Gq B s ψ (K ω) := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif j k ih => simp only [runC, ih]; exact (expect_avg_comm _ _).symm
  | query q k ih =>
    cases q with
    | ask q => simp only [runC, ih]; exact expect_comm _ _ _
    | call c => exact ih _ _ _
    | super u => exact ih _ _ _
  | gate U hU k ih => exact ih _ _
  | measure b k ih => simp only [runC, ih, expect_add]
  | qquery x put hk k ih => exact ih _ _
theorem runC_nonneg {K : α → σ → QState d → Rat} (e : ∀ a s ψ, 0 ≤ K a s ψ) (B : CP S κ n m d α) (s ψ) :
    0 ≤ runC H h Gc Gq B s ψ K := by
  have h0 := runC_mul_left (H := H) (h := h) (Gc := Gc) (Gq := Gq) 0 (fun _ _ _ => 0) B s ψ
  have := runC_mono (H := H) (h := h) (Gc := Gc) (Gq := Gq) (K := fun _ _ _ => 0) e B s ψ
  simp only [Rat.zero_mul] at h0
  rwa [h0] at this
theorem runC_le_mul {K : α → σ → QState d → Rat} {c : Rat} (hc : 0 ≤ c) (e : ∀ a s ψ, K a s ψ ≤ c * qnorm ψ)
    (B : CP S κ n m d α) (s ψ) : runC H h Gc Gq B s ψ K ≤ c * qnorm ψ := by
  induction B generalizing s ψ with
  | pure a => exact e a s ψ
  | unif j k ih => exact avg_le fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ask q => exact expect_le _ fun r => ih _ _ _
    | call z => exact ih _ _ _
    | super u => exact Rat.le_trans (ih _ _ _) (by rw [qn_sup]; exact Rat.le_refl)
  | gate U hU k ih => exact Rat.le_trans (ih _ _) (Rat.mul_le_mul_of_nonneg_left (hU ψ) hc)
  | measure b k ih => simp only [runC]; rw [← qnorm_cut b ψ]; have := ih true s (cut b true ψ); have := ih false s (cut b false ψ); grind
  | qquery x put hk k ih => exact Rat.le_trans (ih _ _) (by rw [qnorm_put hk]; exact Rat.le_refl)
theorem runC_QF {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s)) (B : CP S κ n m d α) (s) :
    QF fun ψ => runC H h Gc Gq B s ψ K := by
  refine ⟨runC_nonneg (fun a s => (hK a s).nonneg) B s, fun ψ => ?_, fun ψ χ => ?_, fun ψ => ?_⟩
  · have := runC_le_mul (H := H) (h := h) (Gc := Gc) (Gq := Gq) (K := K) (c := 1) (by decide)
      (fun a s ψ => by rw [Rat.one_mul]; exact (hK a s).le ψ) B s ψ
    rwa [Rat.one_mul] at this
  · induction B generalizing s ψ χ with
    | pure a => exact (hK a s).tri ψ χ
    | unif j k ih => exact Tri.avg fun i => ih i s ψ χ
    | query q k ih =>
      cases q with
      | ask q => exact Tri.expect _ fun r => ih _ _ _ _
      | call c => exact ih _ _ _ _
      | super u => exact ih _ s (sup u (Gq s) ψ) (sup u (Gq s) χ)
    | gate U hU k ih => simp only [runC, applyGate_add]; exact ih _ _ _
    | measure b k ih => simp only [runC, Faest.cut_add]; exact (ih _ _ _ _).add (ih _ _ _ _)
    | qquery x put hk k ih => exact ih s (fun w => ψ (put (H (x w)) w)) fun w => χ (put (H (x w)) w)
  · induction B generalizing s ψ with
    | pure a => exact (hK a s).neg ψ
    | unif j k ih => exact avg_congr fun i => ih i s ψ
    | query q k ih =>
      cases q with
      | ask q => simp only [runC, ih]
      | call c => exact ih _ _ _
      | super u => exact ih _ s (sup u (Gq s) ψ)
    | gate U hU k ih => simp only [runC, applyGate_neg]; exact ih _ _
    | measure b k ih => simp only [runC, cut_neg, ih]
    | qquery x put hk k ih => exact ih s fun w => ψ (put (H (x w)) w)
theorem runC_bind (B : CP S κ n m d α) (f : α → CP S κ n m d β) (s ψ K) :
    runC H h Gc Gq (B.bind f) s ψ K = runC H h Gc Gq B s ψ fun a s χ => runC H h Gc Gq (f a) s χ K := by
  induction B generalizing s ψ with
  | pure a => rfl
  | unif j k ih => exact avg_congr fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ask q => simp only [QProg.bind, runC, ih]
    | call c => exact ih _ _ _
    | super u => exact ih _ _ _
  | gate U hU k ih => exact ih _ _
  | measure b k ih => simp only [QProg.bind, runC, ih]
  | qquery x put hk k ih => exact ih _ _
theorem QF.zero {K : QState d → Rat} (hK : QF K) : K (fun _ => 0) = 0 :=
  Rat.le_antisymm (by have := hK.le fun _ => 0; rwa [qnorm_zero] at this) (hK.nonneg _)
theorem Kb_QF (a : Bool) (s : σ) : QF (Kb (d := d) a s) := QF.mul (b2r_range a).1 (b2r_range a).2
theorem qn_qinit : qnorm (qinit d) ≤ 1 := qnorm_init_le d

theorem given_bind (B : CP S κ n m d α) (f : α → CP S κ n m d β) (E) :
    (B.bind f).given E = (B.given E).bind fun a => (f a).given E := by
  induction B with
  | query q k ih => cases q <;> simp only [QProg.bind, QProg.given, ih]
  | _ => simp only [QProg.bind, QProg.given, *]

/-- An average of probabilities is the average over the oracle of the average of the values. -/
theorem expect_large (μ : Prog Sig.empty Ω) (P : Ω → QProg (RO m) m d Bool) : ∃ N, ∀ L, Covers L N →
    μ.expect (fun ω => probQROM (P ω)) = E0 L fun H => μ.expect fun ω => (P ω).run H (qinit d) b2r := by
  suffices ∃ N, ∀ N', N ≤ N' → ∀ L, Covers L N' →
      μ.expect (fun ω => probQROM (P ω)) = E0 L fun H => μ.expect fun ω => (P ω).run H (qinit d) b2r from
    let ⟨N, e⟩ := this; ⟨N, e N (Nat.le_refl _)⟩
  induction μ with
  | pure a => obtain ⟨N, e⟩ := probQROM_large (P a); exact ⟨N, fun N' l L c => e L (c.mono l)⟩
  | unif j k ih =>
    obtain ⟨N, e⟩ := exists_bound ih
    refine ⟨N, fun N' l L c => ?_⟩
    simp only [expect_unif, fun i => e N' l i L c, E0, Es_avg]
  | query q => exact q.elim

def ivOf (C : Ctx) (H : Fn C.P.M) (ivpre : Block) (mu : C.Mu) : Block := (H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128
/-- What the proofs use of a `K`-bounded `H₄`. -/
def Spread (C : Ctx) (K : Nat) (H : Fn C.P.M) : Prop := ∀ mu v, avg (fun p => ind (ivOf C H p mu = v)) ≤ K / 2 ^ 128

/-- A bound for every `K`-bounded oracle carries over, at the price `δ_K`. -/
theorem E0_spread {C : Ctx} (hP : Ctx.ParamsOK C.P) (K : Nat) : ∃ N, ∀ L, Covers L N → ∀ f g : Fn C.P.M → Rat,
    (∀ H, f H ≤ 1) → (∀ H, 0 ≤ g H) → (∀ H, Spread C K H → f H ≤ g H) → E0 L f ≤ E0 L g + C.deltaK K := by
  refine ⟨128 + 2 * C.P.lam, fun L hc f g hf hg hfg => ?_⟩
  have e := Es_enc (SimBad.enc4_inj (C := C)) (L := L) (fun x => hc _ (by simp [SimBad.enc4, Ctx.zH4]))
    (fun H => ind (Ideal.FatK K H)) fun _ => 0
  have : E0 L f ≤ E0 L fun H => g H + ind (Ideal.FatK K fun x => H (SimBad.enc4 C x)) := Es_mono fun H => by
    by_cases k : Ideal.FatK K fun x => H (SimBad.enc4 C x)
    · rw [ind_true k]; have := hf H; have := hg H; grind
    · rw [ind_false k, Rat.add_zero]; exact hfg H fun mu v => Ideal.avg_ivK k mu v
  rw [E0, E0, Es_add, e] at this
  have := Ideal.avg_fatK hP K
  unfold E0; grind

end Faest.QI
