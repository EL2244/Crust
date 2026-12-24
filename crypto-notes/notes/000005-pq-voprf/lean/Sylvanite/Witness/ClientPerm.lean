import Sylvanite.Witness.ClientFlaws
import Sylvanite.Witness.ClientFields
import Sylvanite.Spec.Sponge.TracedClaims
import Sylvanite.Spec.Leak.QExtraClaims
/-!
The client fields of the claims over a random permutation, one by one, and a flawed client that refutes each of them but exact
simulation, with and without traces. The same for POPRIV1 with a random oracle and with a quantum one. `crowd_price`
gives the cost of the calls of other clients.
-/
open ENNReal
namespace Sylvanite.Witness.Flaw
open Final Scheme Model Bridge

/-- At most `n` calls of the game and nothing else. -/
inductive Chain {Q R} {M : Model Q R} {G} {RG : G → Type} {α} : M.Adv G RG α → ℕ → Prop
  | pure (a n) : Chain (.pure a) n
  | ask (q) (k : RG q → M.Adv G RG α) (n) : (∀ r, Chain (k r) n) → Chain (ask q k) (n + 1)

theorem Chain.cost {Q R} {M : Model Q R} {G RG α} {A : M.Adv G RG α} {n} (h : Chain A n) {w b} (hw : ∀ q, w (.inr q) ≤ b) :
    A.Cost w (b * n) := by
  induction h with
  | pure => exact .pure ..
  | ask q k n _ ih => exact .query' ih (by have := hw q; rw [mul_add]; omega)

theorem Chain.within {G RG α} {A : Rpm.Adv G RG α} (h : Chain A 8) (l) {c : G → List (Cli Unit)} (hc : ∀ q, (c q).length ≤ 2) :
    WithinP l A (fun _ => []) c few (2 ^ 61) :=
  have z : ∀ {w m}, (∀ q, w (.inr q) = 0) → A.Cost w m := fun e => (h.cost (b := 0) fun q => (e q).le).mono (Nat.zero_le _)
  have k : ∀ w : Cli Unit → ℕ, (∀ q, w q ≤ 1) → Calls A (fun q => ((c q).map w).sum) 16 := fun w hw =>
    h.cost (b := 2) fun q => (List.sum_le_card_nsmul _ 1 (by
      simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact hw _)).trans (by simpa using hc q)
  ⟨⟨z fun _ => rfl, z fun _ => rfl, z fun _ => rfl, z fun _ => rfl, z fun _ => rfl, z fun _ => rfl, z fun _ => rfl, z fun _ => rfl,
      k _ (by rintro (_ | _ | _) <;> simp [Cli.wLoad]), k _ (by rintro (_ | _ | _) <;> simp [Cli.wStart]),
      k _ (by rintro (_ | _ | _) <;> simp [Cli.wFinish])⟩,
    h.cost (b := 2 ^ 58) fun q => by have := hc q; show 0 + 2 ^ 57 * (c q).length ≤ _; omega,
    h.cost (b := 0) fun _ => le_rfl⟩

/-! ### The fields over a permutation -/
namespace Perm
variable {L : Type} (c l : ℕ) (Γ : Play Rpm L) (S : Scheme Final.Bytes (RB Final.Bytes Block) L) (X : S.ClientSim) (k : Numbers)

def Popriv1 : Prop := ∀ A n N T, WithinP l A Pop1.calls (fun _ => []) n N → (n.told c).work ≤ T →
  gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
    (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T + 2 * slack N
def Priv : Prop := ∀ A n N T, AtClientsP l A n N → (n.told c).work ≤ T →
  gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
    (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T + 2 * slack N
def Sim : Prop := ∀ lim A n N T, AtClientsP l A n N → (n.told c).work ≤ T →
  gap (Γ.clients lim A) ((S.simulated X false).withClients lim (viaSim l A) true) ≤ k.client n.start T + slack N
def Key : Prop := ∀ A n N T, AtClientsP l A n N → (n.told c).work ≤ T → Γ.key A ≤ k.client 0 T + slack N
def Verif : Prop := ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
def Uniq : Prop := ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T + slack N
def Exact : Prop := ∀ (R : ℕ) A n N T, AtClientsP l A n N → (n.told c).work + R ≤ T →
  gap (Γ.clients R A) ((S.simulated X true).withClients R (viaSim l A) true) ≤ R / 2 ^ k.e + k.client n.start T + slack N
def Popriv2 : Prop := ∀ (R : ℕ) A n N T, WithinP l A (fun _ => []) Pop2.calls n N → (n.told c).work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
    (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤ R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
def Batch : Prop := ∀ (R m b b' : ℕ) A n N T, b < m → b' < m → WithinP l A (fun _ => []) Batch.calls n N →
  (n.told c).work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
    (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ k.e + 2 * k.client n.start T + 2 * slack N
def Unlink : Prop := ∀ (R m : ℕ) (D : Head → PMF Final.Bytes) (len : Head → ℕ) A n N T,
  (∀ h, ∀ x ∈ (D h).support, x.length = len h) → WithinP l A (fun _ => []) Unlink.calls n N → (n.told c).work + R ≤ T →
  Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
    (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T) + slack N

variable {c l Γ S X k}

/-- These are the fields of the claims. -/
theorem of_secure {Z : Suite} [Nonempty (Fin Z.P.m)] {La Y} {C : Z.Setup} {red} (h : SecurePAt c l Γ S X La Y C k red) :
    Popriv1 c l Γ k ∧ Priv c l Γ k ∧ Sim c l Γ S X k ∧ Key c l Γ k := ⟨h.popriv1, h.priv, h.sim, h.key⟩
theorem of_verifiable (h : VerifiablePAt c l Γ S X k) : Verif c l Γ k ∧ Uniq c l Γ k ∧ Exact c l Γ S X k ∧
    Popriv2 c l Γ k ∧ Batch c l Γ k ∧ Unlink c l Γ S k := ⟨h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink⟩
end Perm

variable {k : Numbers} (hb : 20 ≤ k.b) (he : 5 ≤ k.e) {c : ℕ} (hc : c ≤ 2 ^ 20)

set_option exponentiation.threshold 600 in
theorem slack_le : 1 / 5 + 2 * slack (2 ^ 61) < 1 / 4 := by
  rw [slack, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

theorem lt_quarter {x : ℝ≥0∞} (h : x < 1 / 5) : x + 2 * slack (2 ^ 61) < 1 / 4 := (add_le_add h.le le_rfl).trans_lt slack_le
theorem lt_quarter' {x : ℝ≥0∞} (h : x < 1 / 5) : x + slack (2 ^ 61) < 1 / 4 :=
  (add_le_add le_rfl (le_mul_of_one_le_left' one_le_two)).trans_lt (lt_quarter h)
theorem quarter : (1 / 4 : ℝ≥0∞) < 1 := by norm_num

include hc in
theorem work_few : (few.told c).work + 2 ^ 14 * few.finish + 2 ≤ 2 ^ 80 := by simp only [Count.told, Count.work]; omega

section
variable {l good}
include hb hc

/-- Request privacy. -/
theorem perm_priv : ¬ Perm.Priv c l ((picky.scheme _ _).play good Rpm) k := fun h =>
  (priv_picky.ge.trans (h _ few _ _ (Chain.within (by repeat constructor <;> intro) l (by simp)) (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter (lt_two hb)).trans quarter)

/-- Keys, for a judge that refuses them. -/
theorem perm_key : ¬ Perm.Key c l ((picky.scheme _ _).play (fun _ _ => pure false) Rpm) k := fun h =>
  ((lost (p := _) rfl).ge.trans (h (ask (.load (.full [] none)) fun _ => .pure ()) few _ _
    (Chain.within (by repeat constructor <;> intro) l (by simp)) (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter' (lt_of_le_of_lt (by unfold Numbers.client; gcongr; norm_num) (lt_one' hb))).trans quarter)

/-- Simulation, for every simulator. -/
theorem perm_sim {X} : ¬ Perm.Sim c l ((picky.scheme _ _).play good Rpm) (picky.scheme _ _) X k := fun h => by
  have s := fun x => (h 1 (probe x) few _ _ (Chain.within (by repeat constructor <;> intro) l (by simp)) (le_trans (by omega) (work_few hc))).trans_lt
    (lt_quarter' (lt_one' hb))
  have e : (Scheme.simulated _ X false).withClients 1 (viaSim l (probe 0)) = Scheme.withClients _ 1 (viaSim l (probe 1)) :=
    congrArg Rom.init.bind (funext (probe_simulated X false 0 1))
  have := (adv_one (M := Rpm) (b := false) rfl rfl).ge.trans ((adv_add ..).trans (mul_le_mul_right (sup_le (s 0).le (e ▸ s 1).le) 2))
  exact this.not_gt (by rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]; norm_num)
end

section
variable {l good}
include hb he hc

omit hb he hc in
theorem one_le_two' : ((1 : ℕ) : ℝ≥0∞) / 2 ^ k.e ≤ ((2 : ℕ) : ℝ≥0∞) / 2 ^ k.e := by gcongr; norm_num

theorem perm_verif : ¬ Perm.Verif c l ((gullible.scheme _ _ 2).play good Rpm) k := fun h =>
  (verif_later.ge.trans (h 1 _ few _ _ (Chain.within (by repeat constructor <;> intro) l (by simp)) (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter' ((add_le_add one_le_two' le_rfl).trans_lt (lt_rej' hb he))).trans quarter)

theorem perm_uniq : ¬ Perm.Uniq c l ((twoFaced.scheme _ _).play good Rpm) k := fun h =>
  (uniq_forms.ge.trans (h 1 _ few _ _ (Chain.within (by repeat constructor <;> intro) l (by simp)) (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter' ((add_le_add one_le_two' le_rfl).trans_lt (lt_rej' hb he))).trans quarter)

theorem perm_popriv2 : ¬ Perm.Popriv2 c l ((picky.scheme _ _).play good Rpm) k := fun h =>
  (pairs_picky.ge.trans (h 1 _ few _ _ (Chain.within (by repeat constructor <;> intro) l (by rintro (_ | _ | _) <;> simp [Pop2.calls]))
    (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter ((add_le_add one_le_two' le_rfl).trans_lt (lt_rej hb he))).trans quarter)

theorem perm_batch : ¬ Perm.Batch c l ((byForm.scheme _ _).play good Rpm) k := fun h =>
  (batch_byForm.ge.trans (h 1 2 0 1 _ few _ _ (by decide) (by decide)
    (Chain.within (by repeat constructor <;> intro) l (by rintro (_ | _ | _ | _) <;> simp [Batch.calls])) (le_trans (by omega) (work_few hc)))).not_gt
    ((lt_quarter ((add_le_add one_le_two' le_rfl).trans_lt (lt_rej hb he))).trans quarter)

theorem perm_unlink : ¬ Perm.Unlink c l ((loudFin.scheme _ _).play good Rpm) (loudFin.scheme _ _) k := fun h => by
  refine (unlink_loudFin.ge.trans (h 1 2 bits (fun _ => 1) _ few _ _ (by simp [bit])
    (Chain.within (by repeat constructor <;> intro) l (by rintro (_ | _ | _ | _ | _) <;> simp [Unlink.calls])) (le_trans (by omega) (work_few hc)))).not_gt ?_
  rw [add_assoc]
  refine (ENNReal.add_lt_add_left (by simp)
    (lt_quarter' ((add_le_add one_le_two' le_rfl).trans_lt (lt_rej' hb he)))).trans_eq ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
end

/-- The forms without traces imply those at `c = 0`, so they are refuted with them. -/
theorem verifiableP_at {L l} {Γ : Play Rpm L} {S X} (h : VerifiableP l Γ S X k) : VerifiablePAt 0 l Γ S X k := by
  constructor <;> simp only [Count.told, zero_mul, add_zero]
  exacts [h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink]

theorem secureP_at {L l} {Z : Suite} [Nonempty (Fin Z.P.m)] {Γ : Play Rpm L} {S X La Y} {C : Z.Setup} {red}
    (h : SecureP l Γ S X La Y C red k) :
    SecurePAt 0 l Γ S X La Y C k ⟨red.omu, fun u A => red.prf u (S.omu A), red.prf, red.pw⟩ := by
  refine ⟨h.laws, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Count.told, zero_mul, add_zero]
  exacts [h.omu, h.poprf, h.omuAll, h.password, h.popriv1, h.priv, h.sim, h.key]

/-! ### POPRIV1 -/

/-- The field, when `T` is at least `work n` and a world costs `ε n T`. -/
def Popriv1 {M : Model Final.Bytes (RB Final.Bytes Block)} {L} (Γ : Play M L) (work : Count → ℕ) (ε : Count → ℕ → ℝ≥0∞) : Prop :=
  ∀ A n T, Within A Pop1.calls (fun _ => []) n → work n ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ())) (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * ε n T

abbrev Popriv1Rom {L} (c : ℕ) (Γ : Play Rom L) (k : Numbers) := Popriv1 Γ (fun n => (n.told c).work) fun n T => k.client n.session T
abbrev Popriv1Qrom {L W} (c : ℕ) (Γ : Play (Qrom W) L) (k : Numbers) (w : ℕ) :=
  Popriv1 Γ (fun n => (n.told c).work + 2 ^ 11 * n.session) fun n T => k.qmade n.session ((n.told c).light w) T

/-- It is that of the claims with a random oracle and with a quantum one. -/
theorem popriv1_rom {L} {Z : Suite} [Nonempty (Fin Z.P.m)] {Γ : Play Rom L} {S X La Y} {C : Z.Setup} {red}
    (h : SecureAt c Γ S X La Y C k red) : Popriv1Rom c Γ k := h.popriv1
theorem popriv1_qrom {L W} {Γ : Play (Qrom W) L} {S X w} (h : QPrivateAt c Γ S X k w) : Popriv1Qrom c Γ k w := h.popriv1

/-- Four calls of each kind at the servers. -/
abbrev four : Count := ⟨0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0⟩

theorem Chain.servers {M : Model Final.Bytes (RB Final.Bytes Block)} {RG α} {A : M.Adv Pop1 RG α} (h : Chain A 2) :
    Within A Pop1.calls (fun _ => []) four :=
  have z : ∀ {w}, (∀ q, w (.inr q) = 0) → A.Cost w 0 := fun e => h.cost (b := 0) fun q => (e q).le
  have k : ∀ w : Srv → ℕ, (∀ q, w q ≤ 1) → Calls A (fun q => ((Pop1.calls q).map w).sum) 4 := fun w hw =>
    h.cost (b := 2) (by
      rintro (q | _)
      exacts [(hw q).trans one_le_two, add_le_add (hw _) (hw _)])
  ⟨z fun _ => rfl, k _ fun q => by cases q <;> simp [Srv.wKey], k _ fun q => by cases q <;> simp [Srv.wUpkeep],
    k _ fun q => by cases q <;> simp [Srv.wEval], k _ fun q => by cases q <;> simp [Srv.wValue],
    k _ fun q => by cases q <;> simp [Srv.wCheck], k _ fun q => by cases q <;> simp [Srv.wSession],
    k _ fun q => by cases q <;> simp [Srv.wFinish], z fun _ => rfl, z fun _ => rfl, z fun _ => rfl⟩

section
variable {l good}
include hb hc

omit hb in
theorem work_four : (four.told c).work + 2 ^ 11 * four.session ≤ 2 ^ 80 := by simp only [Count.told, Count.work]; omega

omit hc in
theorem lt_four : 2 * k.client 4 (2 ^ 80) < 1 / 5 :=
  lt_of_le_of_lt (by unfold Numbers.client; gcongr; norm_num) (lt_two hb)

/-- A client whose Blind shows its input loses in each model. -/
theorem rom_popriv1 : ¬ Popriv1Rom c ((loudBlind.scheme _ _).play good Rom) k := fun h =>
  (pop1_loud.1.ge.trans (h _ four _ (Chain.servers (by repeat constructor <;> intro)) (le_self_add.trans (work_four hc)))).not_gt
    ((lt_four hb).trans (by norm_num))

theorem perm_popriv1 : ¬ Perm.Popriv1 c l ((loudBlind.scheme _ _).play good Rpm) k := fun h =>
  (pop1_loud.1.ge.trans (h _ four (2 ^ 61) _ ⟨Chain.servers (by repeat constructor <;> intro),
    .query' (n := 2 ^ 58) (fun _ => .query' (n := 0) (fun _ => .pure ..) (by decide)) (by decide),
    .query' (n := 0) (fun _ => .query' (n := 0) (fun _ => .pure ..) le_rfl) le_rfl⟩ (le_trans (by omega) (work_four hc)))).not_gt
    ((lt_quarter (lt_four hb)).trans quarter)

set_option exponentiation.threshold 500 in
theorem qrom_popriv1 {W} : ¬ Popriv1Qrom c ((loudBlind.scheme _ _).play good (Qrom W)) k 12 := fun h => by
  refine (pop1_loud.1.ge.trans (h _ four _ (Chain.servers (by repeat constructor <;> intro)) (work_four hc))).not_gt ?_
  have e : (four.told c).light 12 ≤ 2 ^ 77 := by simp only [Count.told, Count.light]; omega
  calc _ ≤ 2 * (((4 : ℕ) : ℝ≥0∞) / 2 ^ 20 + (4 : ℕ) * ((4 : ℕ) + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) +
        (4 : ℕ) * ((2 ^ 77 : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2 - 9) + ((2 ^ 80 : ℕ) : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 16)) := by
        beta_reduce; unfold Numbers.qmade; gcongr; norm_num
    _ < 1 := by
      rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num
end

theorem crowd_cost {Q R Le} (M : Model Q R) (S : Scheme Q R Le) (q) : (M.among S).cost (.inr q) = q.strings := rfl

/-- The hash calls for which a load, a start and a finish of another client count. -/
theorem crowd_price {Q R Le} (M : Model Q R) (S : Scheme Q R Le) (l k t xs j r) : (M.among S).cost (.inr (.load l)) = 2 ^ 31 ∧
    (M.among S).cost (.inr (.start k t xs)) = 2 ^ 38 ∧ (M.among S).cost (.inr (.finish j r)) = 2 ^ 5 :=
  ⟨(crowd_cost ..).trans (Cli.strings.eq_1 _), (crowd_cost ..).trans (Cli.strings.eq_2 ..), (crowd_cost ..).trans (Cli.strings.eq_3 ..)⟩

end Sylvanite.Witness.Flaw
