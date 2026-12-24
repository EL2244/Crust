import Sylvanite.Witness.ClientFieldSuites
import Sylvanite.Proof.Math.Final.Crowd
import Sylvanite.Spec.Leak.QExtraClaims
/-!
The attacks on weakened clients carry over to quantum adversaries and to target clients among others: the client fields of
the claims fail there too, at the bounds of those models.
-/
open ENNReal
namespace Sylvanite.Witness.Models
open Final Final.Scheme Final.Model Bridge Quantum
open Sylvanite.Comp hiding pure
variable {M : Model Final.Bytes (RB Final.Bytes Block)}

/-- Runs the programs and adversaries of the random-oracle model in the model `M`. -/
noncomputable def up (M : Model Final.Bytes (RB Final.Bytes Block)) : Emul Rom M := ⟨Unit, (), fun e => e.elim⟩

/-- Programs that only hash run in `M` as with a random oracle. -/
def Keeps (M : Model Final.Bytes (RB Final.Bytes Block)) : Prop :=
  ∀ (α : Type) (c : Rom.Prog α), Rom.run c = M.run ((up M).prog c)

theorem run_up {α} (c : Rom.Prog α) : M.run ((up M).prog c) = M.init.bind fun s =>
    (c.run (fun | .inl e, _ => e.elim | .inr q, s => M.step (.inr q) s) s).map Prod.fst := by
  rw [Model.run]
  refine congrArg _ (funext fun s => ?_)
  rw [Emul.prog, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine Eq.trans ?_ ((congrArg _ (run_map_state' (σ := Unit × M.σ) (h := compose (up M).onProg M.step) Prod.snd ?_ c ((), s))).symm.trans (PMF.map_comp ..)).symm
  · rfl
  · rintro (e | q) ⟨u, t⟩
    · exact e.elim
    · simp only [compose, Emul.onProg]
      erw [run_map, run_hon, run_ask, PMF.map_comp, PMF.map_comp]; exact PMF.map_id _

theorem keeps_rom : Keeps Rom := fun _ c => by
  rw [run_up, Model.run]; congr; funext s; congr; funext q s; rcases q with e | q; exacts [e.elim, rfl]

/-- A model that adds state which hash queries leave alone. -/
theorem Keeps.over {M' : Model Final.Bytes (RB Final.Bytes Block)} (h : Keeps M) (f : M'.σ → M.σ) (hi : M'.init.map f = M.init)
    (hs : ∀ q s, (M'.step (.inr q) s).map (fun o => (o.1, f o.2)) = M.step (.inr q) (f s)) : Keeps M' := fun _ c => by
  rw [h, run_up, run_up, ← hi, PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg _ (run_map_state' f ?_ c s)).symm.trans (PMF.map_comp ..)
  rintro (e | q) t
  exacts [e.elim, hs q t]

theorem keeps_qrom (W : Reg Final.Bytes) : Keeps (Qrom W) :=
  keeps_rom.over Prod.snd ((PMF.map_comp ..).trans (PMF.map_id _)) fun _ _ => (PMF.map_comp ..).trans (PMF.map_id _)

theorem Keeps.among (h : Keeps M) {L} (S : Scheme Final.Bytes (RB Final.Bytes Block) L) : Keeps (M.among S) :=
  h.over Prod.snd ((PMF.map_comp ..).trans (PMF.map_id _)) fun _ _ => (PMF.map_comp ..).trans (PMF.map_id _)

/-! ### The fields, for a cost `ε q n T` of `q` sessions and a gain `δ R` from `R` errors -/
section
variable {L : Type} (Γ : Play M L) (I : ℕ∞ → Env M L Bool → ℝ≥0∞) (o c : ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞) (δ : ℕ → ℝ≥0∞)

def Priv : Prop := ∀ A n T, AtClients A n → (n.told c).work ≤ T →
  gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
    (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * ε n.start n T
def Sim : Prop := ∀ lim A n T, AtClients A n → (n.told c).work ≤ T → gap (Γ.clients lim A) (I lim A) ≤ ε n.start n T
def Key : Prop := ∀ A n T, AtClients A n → (n.told c).work ≤ T → Γ.key A ≤ ε 0 n T
def Verif : Prop := ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.verif R A ≤ δ R + ε n.start n T
def Uniq : Prop := ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.uniq R A ≤ δ R + ε n.start n T
def Exact : Prop := ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + R ≤ T →
  gap (Γ.clients R A) (I R A) ≤ δ R + ε n.start n T
def Popriv2 : Prop := ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → (n.told c).work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
    (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤ δ R + 2 * ε n.start n T
def Batch : Prop := ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n → (n.told c).work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
    (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ δ R + 2 * ε n.start n T
def Unlink : Prop := ∀ (R m : ℕ) (D : Head → PMF Final.Bytes) (len : Head → ℕ) A n T,
  (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n → (n.told c).work + R ≤ T →
  Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D o m) A {}) ≤
    (m : ℝ≥0∞)⁻¹ + (δ R + ε n.start n T)

variable {Γ o c ε δ} {J : Bool → ℕ∞ → Env M L Bool → ℝ≥0∞}

/-- The claims for target clients give these fields. -/
theorem of_privateFor (h : PrivateFor Γ J (fun A cs n _ => Within A (fun _ => []) cs n) c fun q n _ T => ε q n T) :
    Priv Γ c ε ∧ Sim Γ (J false) c ε ∧ Key Γ c ε :=
  ⟨fun A n => h.priv A n 0, fun l A n => h.sim l A n 0, fun A n => h.key A n 0⟩
theorem of_verifiableFor (h : VerifiableFor Γ J (fun A cs n _ => Within A (fun _ => []) cs n) c (fun q n _ T => ε q n T) o δ) :
    Verif Γ c ε δ ∧ Uniq Γ c ε δ ∧ Exact Γ (J true) c ε δ ∧ Popriv2 Γ c ε δ ∧ Batch Γ c ε δ ∧ Unlink Γ o c ε δ :=
  ⟨fun R A n => h.verif R A n 0, fun R A n => h.uniq R A n 0, fun R A n => h.exact R A n 0, fun R A n => h.popriv2 R A n 0,
    fun R m b b' A n => h.batch R m b b' A n 0, fun R m D l A n => h.unlink R m D l A n 0⟩
end

section
variable {L : Type} {W : Reg Final.Bytes} {Γ : Play (Qrom W) L} {S : Scheme Final.Bytes (RB Final.Bytes Block) L} {X : S.ClientSim}
  {k : Numbers} {c w : ℕ}
noncomputable abbrev qcost (k : Numbers) (c w q : ℕ) (n : Count) (T : ℕ) := k.qsessions q ((n.told c).light w) T

/-- The quantum claims with traces give these fields. Those without traces give them at `c = 0` (`qprivate_at`,
`qverifiable_at`). -/
theorem of_qprivate (h : QPrivateAt c Γ S X k w) : Priv Γ c (qcost k c w) ∧
    Sim Γ (fun l A => (S.simulated X false).withClients l A true) c (qcost k c w) ∧ Key Γ c (qcost k c w) :=
  ⟨h.priv, h.sim, h.key⟩
theorem of_qverifiable (h : QVerifiableAt c Γ S X k w) : let ε := qcost k c w
    Verif Γ c ε k.qtries ∧ Uniq Γ c ε k.qtries ∧
    Exact Γ (fun l A => (S.simulated X true).withClients l A true) c ε k.qtries ∧
    Popriv2 Γ c ε k.qtries ∧ Batch Γ c ε k.qtries ∧ Unlink Γ S.nOut c ε k.qtries :=
  ⟨h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink⟩
end

section
variable {L : Type} {Γ : Play Rom L} {S : Scheme Final.Bytes (RB Final.Bytes Block) L} {X : S.ClientSim} {k : Numbers} {c : ℕ}

/-- The classical claims with traces give these fields. -/
theorem of_secureAt {Z : Suite} [Nonempty (Fin Z.P.m)] {La Y} {C : Z.Setup} {red} (h : SecureAt c Γ S X La Y C k red) :
    let ε := fun q _ T => k.client q T
    Priv Γ c ε ∧ Sim Γ (fun l A => (S.simulated X false).withClients l A true) c ε ∧ Key Γ c ε := ⟨h.priv, h.sim, h.key⟩
theorem of_verifiableAt (h : VerifiableAt c Γ S X k) : let ε := fun q _ T => k.client q T; let δ := fun R : ℕ => (R : ℝ≥0∞) / 2 ^ k.e
    Verif Γ c ε δ ∧ Uniq Γ c ε δ ∧ Exact Γ (fun l A => (S.simulated X true).withClients l A true) c ε δ ∧
    Popriv2 Γ c ε δ ∧ Batch Γ c ε δ ∧ Unlink Γ S.nOut c ε δ :=
  ⟨h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink⟩
end

theorem qprivate_at {L W} {Γ : Play (Qrom W) L} {S X k w} (h : QPrivate Γ S X k w) : QPrivateAt 0 Γ S X k w := by
  refine ⟨h.laws, ?_, ?_, ?_, ?_⟩ <;> simp only [Count.told, zero_mul, add_zero]
  exacts [h.popriv1, h.priv, h.sim, h.key]
theorem qverifiable_at {L W} {Γ : Play (Qrom W) L} {S X k w} (h : QVerifiable Γ S X k w) : QVerifiableAt 0 Γ S X k w := by
  constructor <;> simp only [Count.told, zero_mul, add_zero]
  exacts [h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink]

/-- The bounds are small at the counts of the attackers. -/
structure Small (c : ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞) (δ : ℕ → ℝ≥0∞) : Prop where
  c : c ≤ 2 ^ 20
  ε : ∀ q ≤ 16, ε q few (2 ^ 80) ≤ 2 / 2 ^ 16
  δ : δ 2 ≤ 2 / 2 ^ 5

/-- With a random oracle. -/
theorem small_rom {k : Numbers} (hb : 20 ≤ k.b) (he : 5 ≤ k.e) {c} (hc : c ≤ 2 ^ 20) :
    Small c (fun q _ T => k.client q T) (· / 2 ^ k.e) :=
  ⟨hc, fun _ hq => client_le (a := 4) hb hq (by norm_num), two_le he⟩

set_option exponentiation.threshold 500 in
/-- With a quantum random oracle. -/
theorem small_qrom {k : Numbers} (hb : 20 ≤ k.b) (he : 6 ≤ k.e) {c} (hc : c ≤ 2 ^ 20) : Small c (qcost k c 12) k.qtries := by
  refine ⟨hc, fun q hq => ?_, ?_⟩
  · have h : (few.told c).light 12 ≤ 2 ^ 77 := by simp only [Count.told, Count.light]; omega
    calc _ ≤ ((16 : ℕ) : ℝ≥0∞) / 2 ^ 20 + (16 : ℕ) * ((16 : ℕ) + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) +
          35 * ((2 ^ 77 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(level) + ((2 ^ 80 : ℕ) : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 16) := by
          unfold qcost Numbers.qsessions; gcongr; norm_num
      _ ≤ _ := by
        refine toReal_le (by finiteness) (by finiteness) ?_
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
          ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
        norm_num
  · calc _ ≤ ((2 : ℕ) : ℝ≥0∞) * (513 / 512) / 2 ^ 6 := by unfold Numbers.qtries; gcongr; norm_num
      _ ≤ _ := by
        refine toReal_le (by finiteness) (by finiteness) ?_
        simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div,
          ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
        norm_num

section
variable {c ε δ} (s : Small c ε δ)
include s
theorem Small.work : (few.told c).work + 2 ^ 14 * few.finish + 2 ≤ 2 ^ 80 := by
  have := s.c; simp only [Count.told, Count.work]; omega
theorem Small.most : δ 2 + 2 * ε 16 few (2 ^ 80) < 1 / 5 :=
  (add_le_add s.δ (mul_le_mul_right (s.ε _ le_rfl) _)).trans_lt tenth_lt.1
theorem Small.two : 2 * ε 16 few (2 ^ 80) < 1 / 5 := le_add_self.trans_lt s.most
theorem Small.one {q} (h : q ≤ 16) : δ 2 + ε q few (2 ^ 80) < 1 / 5 :=
  (add_le_add s.δ ((s.ε _ h).trans (le_mul_of_one_le_left' one_le_two))).trans_lt tenth_lt.1
end

theorem cheap : (up M).Cheap 1 := fun e => e.elim

variable (K : Keeps M) {S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ} {p : ℝ≥0∞} {c ε δ} (s : Small c ε δ) (good)
include K s

omit s in
theorem clients_up (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (lim A) :
    S.withClients lim ((up M).adv A) true = S.withClients lim A true :=
  (congrArg (·.clients lim A) (play_of_exact K S fun _ _ => pure true)).symm

theorem priv_fails (h : PrivBroken S p) (hp : 1 / 5 ≤ p) : ¬ Priv (S.play good M) c ε := fun f => by
  obtain ⟨A, a, w⟩ := h
  have := f _ few _ ((at_few a).adv cheap) (le_trans (by omega) s.work)
  simp only [Scheme.play, ← Emul.adv_wrap_fst ((up M).leftRight _), clients_up K] at this
  exact ((hp.trans w).trans this).not_gt s.two

theorem sim_fails (h : SimBroken S p) (hp : 1 / 5 ≤ p) (X : S.ClientSim) :
    ¬ Sim (S.play good M) (fun l A => (S.simulated X false).withClients l A true) c ε := fun f => by
  obtain ⟨A₀, A₁, a₀, a₁, w⟩ := h
  have h₀ := f ⊤ _ few _ ((at_few a₀).adv cheap) (le_trans (by omega) s.work)
  have h₁ := f ⊤ _ few _ ((at_few a₁).adv cheap) (le_trans (by omega) s.work)
  simp only [Scheme.play, clients_up K] at h₀ h₁
  exact ((hp.trans (w X false ⊤)).trans (sup_le h₀ h₁)).not_gt (le_add_self.trans_lt (s.one le_rfl))

theorem key_fails (h : KeyLost S good p) (hp : 1 / 5 ≤ p) : ¬ Key (S.play good M) c ε := fun f => by
  obtain ⟨A, a, l, ⟨u, t⟩, w⟩ := h
  have a : AtClients A few := within_clients (a.mono (by norm_num))
    ((l.mono_weight (by rintro (_ | _ | _) <;> rfl)).mono (by norm_num))
    ((u.mono_weight (by rintro (_ | _ | _) <;> rfl)).mono (by norm_num))
    ((t.mono_weight (by rintro (_ | _ | _) <;> rfl)).mono (by norm_num))
  have := f _ few _ (a.adv cheap) (le_trans (by omega) s.work)
  exact ((hp.trans w).trans ((congrArg (·.key A) (play_of_exact K S good)).trans_le this)).not_gt
    (le_add_self.trans_lt (s.one (Nat.zero_le _)))

theorem exact_fails (h : ExactBroken S p) (hp : 1 / 5 ≤ p) (X : S.ClientSim) (hX : ∀ H, X.Names H) :
    ¬ Exact (S.play good M) (fun l A => (S.simulated X true).withClients l A true) c ε δ := fun f => by
  obtain ⟨A, a, w⟩ := h.2 (2 : ℕ) (by simp)
  have := f 2 _ few _ ((at_few a).adv cheap) (le_trans (by omega) s.work)
  simp only [Scheme.play, clients_up K] at this
  exact ((hp.trans (w X hX)).trans this).not_gt (s.one le_rfl)

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R} {fin}

theorem shift_fails (h : ShiftLost W Good β fin p) (hp : 1 / 5 ≤ p * (1 - 1 / 2 ^ 70)) :
    let Γ := (scheme W (changed W (C.suite N).checkKey fin id) Good β).play good M
    ¬ Verif Γ c ε δ ∧ ¬ Popriv2 Γ c ε δ := by
  obtain ⟨⟨A, a, w⟩, A', a', w'⟩ := h (2 : ℕ) (by simp)
  refine ⟨fun f => ?_, fun f => ?_⟩
  · exact ((hp.trans w).trans ((congrArg (·.verif (2 : ℕ) A) (play_of_exact K _ good)).trans_le
      (f 2 _ few _ ((at_few a).adv cheap) s.work))).not_gt (s.one le_rfl)
  · have := f 2 _ few _ ((within_few a' (by rintro (_ | _ | _) <;> simp [Pop2.calls])).adv cheap) (le_trans (by omega) s.work)
    simp only [Scheme.play, ← Emul.adv_wrap_fst ((up M).pairs _), clients_up K] at this
    exact ((hp.trans w').trans this).not_gt s.most

theorem links_fail (h : ShiftLinks W Good β fin Rom p) (hp : 4 / 5 ≤ p) {x₀ x₁} (hx : SameLengths (W.inputs x₀) (W.inputs x₁)) :
    let Γ := (scheme W (changed W (C.suite N).checkKey fin id) Good β).play good M
    ¬ Uniq Γ c ε δ ∧ ¬ Batch Γ c ε δ ∧ ¬ Unlink Γ P.nMain c ε δ := by
  obtain ⟨i, h⟩ := h
  obtain ⟨r, r', h1, h2, h3⟩ := h (2 : ℕ) (emptyTag P) (by simp)
  have hp' : 1 / 5 ≤ p := le_trans (by gcongr; norm_num) hp
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · have ⟨a, w⟩ := h1 x₀
    have e := fun S A => congrArg (·.uniq (2 : ℕ) A) (play_of_exact (Leak := ℕ) K S good)
    exact ((hp'.trans w).trans ((e _ _).trans_le (f 2 _ few _ ((at_few a).adv cheap) s.work))).not_gt (s.one le_rfl)
  · have ⟨_, a, w⟩ := h2 x₀ x₁ hx
    have := f 2 2 0 1 _ few _ (by decide) (by decide)
      ((within_few a (by rintro (_ | _ | _ | _) <;> simp [Batch.calls])).adv cheap) (le_trans (by omega) s.work)
    simp only [Scheme.play, ← Emul.adv_wrap_fst ((up M).batch _ _), clients_up K] at this
    exact ((hp'.trans w).trans this).not_gt s.most
  · have ⟨_, a, w⟩ := h3 (PMF.pure (W.input (x₀ i))) (by simp)
    have := f 2 2 (fun _ => PMF.pure (W.input (x₀ i))) (fun _ => (W.input (x₀ i)).length) _ few (2 ^ 80) (by simp)
      ((within_few a (by rintro (_ | _ | _ | _ | _) <;> simp [Unlink.calls])).adv cheap) (le_trans (by omega) s.work)
    refine ((hp.trans w).trans (le_of_eq_of_le ?_ this)).not_gt
      ((add_le_add le_rfl (add_le_add s.δ (s.ε _ le_rfl))).trans_lt tenth_lt.2)
    exact (clients_up K _ _ _).symm.trans
      (congrArg (Scheme.withClients _ _ · true) (Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) _ {}))

end Sylvanite.Witness.Models

namespace Sylvanite.Suites
open Witness Witness.Models Final Bridge
set_option maxRecDepth 8000
variable (s : SuiteId) {M : Model Final.Bytes (RB Final.Bytes Block)} (K : Keeps M) {c ε δ} (h : Small c ε δ) (good)
include K h

/-- Clients without the key id in the hashes, with a constant `rnd`, and without the check of the key proof, of a short key
or of the reference. -/
protected theorem _root_.Sylvanite.SuiteId.privateFails :
    (∀ κ, let S := weak s.setting (checkUnbound (S := s.suite) κ) s.suite.finalize id
      ¬ Priv (S.play good M) c ε ∧ ¬ Key (S.play good M) c ε ∧
      ∀ X, ¬ Sim (S.play good M) (fun l A => (S.simulated X false).withClients l A true) c ε) ∧
    (∀ r, let S := weak s.setting s.suite.checkKey s.suite.finalize fun _ => r
      ¬ Priv (S.play good M) c ε ∧ ∀ X, ¬ Sim (S.play good M) (fun l A => (S.simulated X false).withClients l A true) c ε) ∧
    ¬ Priv ((weak s.setting (checkNothing (S := s.suite)) s.suite.finalize id).play good M) c ε ∧
    ¬ Key ((trusting s.setting).play good M) c ε ∧ ¬ Key ((unpinned s.setting).play good M) c ε :=
  ⟨fun κ => ⟨priv_fails K h good (s.unboundLost κ) (fifth le_rfl), key_fails K h good (s.keyClauses.id κ good) (fifth (by decide)),
      sim_fails K h good (s.simUnbound κ) (fifth₂ le_rfl)⟩,
    fun r => ⟨priv_fails K h good (s.replayLost r) (fifth (by decide)), sim_fails K h good (s.simReplay r) (fifth₂ (by decide))⟩,
    by cases s <;> first
      | exact priv_fails K h good (SuiteId.uncheckedLost _ rfl) (fifth (by decide))
      | exact priv_fails K h good P192T_uncheckedLost fifth_plain,
    key_fails K h good (s.keyClauses.short good) (fifth (by decide)),
    key_fails K h good (s.keyClauses.pin good) (fifth (by decide))⟩

/-- Clients that ignore the check value. -/
protected theorem _root_.Sylvanite.SuiteId.checkNeeded :
    let S := weak s.setting s.suite.checkKey finalizeNoCheck id; let Γ := S.play good M
    (¬ Verif Γ c ε δ ∧ ¬ Popriv2 Γ c ε δ) ∧ (¬ Uniq Γ c ε δ ∧ ¬ Batch Γ c ε δ ∧ ¬ Unlink Γ s.P.nMain c ε δ) ∧
    ∀ X : S.ClientSim, (∀ H, X.Names H) → ¬ Exact Γ (fun l A => (S.simulated X true).withClients l A true) c ε δ :=
  ⟨shift_fails K h good s.noCheckLost (fifth₁ (by decide)), links_fail K h good s.links_noCheck four_fifths byteIn_len,
    exact_fails K h good s.exactNoCheck (fifth₁ (by decide))⟩

omit K h in
/-- The constants of the claims for verifiable suites are `Small`: classical with traces, quantum with and without. -/
protected theorem _root_.Sylvanite.SuiteId.smallBounds (hv : s.verifiable) :
    Small (2 ^ 20) (fun q _ T => s.traced.client q T) (· / 2 ^ s.traced.e) ∧
    Small 0 (qcost s.plain 0 12) s.plain.qtries ∧ Small (2 ^ 20) (qcost s.qtraced (2 ^ 20) 12) s.qtraced.qtries := by
  have : 20 ≤ s.simBits - 5 ∧ 6 ≤ s.e := by cases s <;> first | decide | cases hv
  exact ⟨small_rom (show 20 ≤ s.simBits - 1 by omega) (show 5 ≤ s.e by omega) le_rfl,
    small_qrom (show 20 ≤ s.simBits by omega) this.2 (Nat.zero_le _), small_qrom this.1 this.2 le_rfl⟩

omit K h in
/-- In all suites the costs are `Small`, which is what the fields without rejections use. -/
protected theorem _root_.Sylvanite.SuiteId.smallCosts : (∃ δ, Small (2 ^ 20) (fun q _ T => s.traced.client q T) δ) ∧
    (∃ δ, Small 0 (qcost s.plain 0 12) δ) ∧ ∃ δ, Small (2 ^ 20) (qcost s.qtraced (2 ^ 20) 12) δ := by
  have : 20 ≤ s.simBits - 5 := by cases s <;> decide
  exact ⟨⟨_, small_rom (k := ⟨0, s.simBits - 1, 6⟩) (show 20 ≤ s.simBits - 1 by omega) (show 5 ≤ 6 by decide) le_rfl⟩,
    ⟨_, small_qrom (k := ⟨0, s.simBits, 6⟩) (show 20 ≤ s.simBits by omega) le_rfl (Nat.zero_le _)⟩,
    ⟨_, small_qrom (k := ⟨0, s.simBits - 5, 6⟩) this le_rfl le_rfl⟩⟩

end Sylvanite.Suites
