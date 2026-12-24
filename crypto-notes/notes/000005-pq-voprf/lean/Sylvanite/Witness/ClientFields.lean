import Meta.Num
import Sylvanite.Witness.ClientTries
import Sylvanite.Witness.MoreSuites
import Sylvanite.Witness.MoreSimLive
import Sylvanite.Witness.MoreKey
/-!
The client fields of `Secure` and `Verifiable` (Spec/Final/Claims.lean), one by one, and what it
takes to falsify each.
-/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Scheme Final.Model Bridge

namespace Field
variable (Γ : Play Rom ℕ) (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (X : S.ClientSim) (k : Numbers)

def Priv : Prop := ∀ A n T, AtClients A n → n.work ≤ T →
  gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
    (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T
def Sim : Prop := ∀ lim A n T, AtClients A n → n.work ≤ T →
  gap (Γ.clients lim A) ((S.simulated X false).withClients lim A true) ≤ k.client n.start T
def Key : Prop := ∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ k.client 0 T
def Verif : Prop := ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T
def Uniq : Prop := ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
  Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T
def Exact : Prop := ∀ (R : ℕ) A n T, AtClients A n → n.work + R ≤ T →
  gap (Γ.clients R A) ((S.simulated X true).withClients R A true) ≤ R / 2 ^ k.e + k.client n.start T
def Popriv2 : Prop := ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → n.work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
    (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
    R / 2 ^ k.e + 2 * k.client n.start T
def Batch : Prop := ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n →
  n.work + R ≤ T →
  gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
    (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ k.e + 2 * k.client n.start T
def Unlink : Prop := ∀ (R m : ℕ) (D : Head → PMF Final.Bytes) (len : Head → ℕ) A n T,
  (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n →
  n.work + R ≤ T →
  Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
    (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T)

variable {Γ S X k}

/-- `Secure` gives its three client fields in this form. -/
theorem of_secure {Z : Suite} [Nonempty (Fin Z.P.m)] {L Y} {C : Z.Setup} {red}
    (h : Secure Γ S X L Y C red k) : Priv Γ k ∧ Sim Γ S X k ∧ Key Γ k := ⟨h.priv, h.sim, h.key⟩

theorem verifiable_iff : Verifiable Γ S X k ↔
    Verif Γ k ∧ Uniq Γ k ∧ Exact Γ S X k ∧ Popriv2 Γ k ∧ Batch Γ k ∧ Unlink Γ S k :=
  ⟨fun h => ⟨h.verif, h.uniq, h.exact, h.popriv2, h.batch, h.unlink⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

end Field

/-- `2 ^ 76` hash calls and 16 calls each of load, start and finish. -/
abbrev few : Count := ⟨2 ^ 76, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16⟩

theorem within_clients {G α} {RG : G → Type} {A : Rom.Adv G RG α} {c : G → List (Cli Unit)} {h l s f}
    (hh : Model.Hashes A h) (hl : Calls A (fun q => ((c q).map Cli.wLoad).sum) l)
    (hs : Calls A (fun q => ((c q).map Cli.wStart).sum) s)
    (hf : Calls A (fun q => ((c q).map Cli.wFinish).sum) f) :
    Within A (fun _ => []) c ⟨h, 0, 0, 0, 0, 0, 0, 0, l, s, f⟩ :=
  ⟨hh, Calls.zero _, Calls.zero _, Calls.zero _, Calls.zero _, Calls.zero _, Calls.zero _, Calls.zero _,
    hl, hs, hf⟩

theorem within_few {G α} {RG : G → Type} {A : Rom.Adv G RG α} (h : Few A) {c : G → List (Cli Unit)}
    (hc : ∀ q, (c q).length ≤ 2) : Within A (fun _ => []) c few :=
  have k : ∀ w : Cli Unit → ℕ, (∀ q, w q ≤ 1) → Calls A (fun q => ((c q).map w).sum) 16 := fun w hw =>
    (h.calls.smul 2).mono_weight fun q => (List.sum_le_card_nsmul _ 1 (by
      simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact hw _)).trans (by simpa using hc q)
  within_clients h.hashes (k _ (by rintro (_ | _ | _) <;> simp [Cli.wLoad]))
    (k _ (by rintro (_ | _ | _) <;> simp [Cli.wStart])) (k _ (by rintro (_ | _ | _) <;> simp [Cli.wFinish]))

theorem at_few {I α} {RG : Cli I → Type} {A : Rom.Adv (Cli I) RG α} (h : Few A) : AtClients A few :=
  within_few h (by simp)

theorem toReal_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal ≤ b.toReal) : a ≤ b :=
  (ENNReal.toReal_le_toReal ha hb).1 h

set_option exponentiation.threshold 500 in
theorem client_le {k : Numbers} {q a b : ℕ} (hb : a + b ≤ k.b) (hq : q ≤ 2 ^ a) (h : b ≤ 100) :
    k.client q (2 ^ 80) ≤ 2 / 2 ^ b := by
  have h1 : (q : ℝ≥0∞) / 2 ^ k.b ≤ 1 / 2 ^ b := by
    rw [ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (Nat.mul_le_mul_right _ hq).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hb)
  have h2 : 4 * ((2 ^ 80 : ℕ) : ℝ≥0∞) / 2 ^ num(level) + ((2 ^ 80 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 8) ≤ 1 / 2 ^ 100 := by
    refine toReal_le (by finiteness) (by finiteness) ?_
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  rw [Numbers.client, add_assoc, ← one_add_one_eq_two, ENNReal.add_div, one_add_one_eq_two]
  exact add_le_add h1 (h2.trans (by gcongr; norm_num))

theorem two_le {k : Numbers} (he : 5 ≤ k.e) : ((2 : ℕ) : ℝ≥0∞) / 2 ^ k.e ≤ 2 / 2 ^ 5 := by
  rw [Nat.cast_ofNat]; gcongr; norm_num

theorem tenth_lt : (2 : ℝ≥0∞) / 2 ^ 5 + 2 * (2 / 2 ^ 16) < 1 / 5 ∧
    ((2 : ℕ) : ℝ≥0∞)⁻¹ + (2 / 2 ^ 5 + 2 / 2 ^ 16) < 4 / 5 := by
  constructor <;>
  · rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      ENNReal.toReal_one]
    norm_num

section
variable {k : Numbers} (hb : 20 ≤ k.b)
include hb

theorem few_le : k.client 16 (2 ^ 80) ≤ 2 / 2 ^ 16 := client_le (a := 4) hb (by norm_num) (by norm_num)

theorem lt_two : 2 * k.client 16 (2 ^ 80) < 1 / 5 :=
  ((mul_le_mul_right (few_le hb) _).trans le_add_self).trans_lt tenth_lt.1

theorem lt_one' : k.client 16 (2 ^ 80) < 1 / 5 := (le_mul_of_one_le_left' one_le_two).trans_lt (lt_two hb)

theorem lt_rej (he : 5 ≤ k.e) : ((2 : ℕ) : ℝ≥0∞) / 2 ^ k.e + 2 * k.client 16 (2 ^ 80) < 1 / 5 :=
  (add_le_add (two_le he) (mul_le_mul_right (few_le hb) _)).trans_lt tenth_lt.1

theorem lt_rej' (he : 5 ≤ k.e) : ((2 : ℕ) : ℝ≥0∞) / 2 ^ k.e + k.client 16 (2 ^ 80) < 1 / 5 :=
  (add_le_add le_rfl (le_mul_of_one_le_left' one_le_two)).trans_lt (lt_rej hb he)
end

/-! ### Failing fields. They fail for any numbers with `b ≥ 20` and, where it occurs, `e ≥ 5`. -/
section
variable (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ)

def FailsPriv : Prop := ∀ good k, 20 ≤ k.b → ¬ Field.Priv (S.play good Rom) k
/-- Whatever the simulator. -/
def FailsSim : Prop := ∀ good X k, 20 ≤ k.b → ¬ Field.Sim (S.play good Rom) S X k
def FailsKey (good : Final.Bytes → Final.Bytes → Comp Final.Bytes (RB Final.Bytes Block) Bool) : Prop := ∀ k, 20 ≤ k.b → ¬ Field.Key (S.play good Rom) k
def FailsVerif : Prop := ∀ good k, 20 ≤ k.b → 5 ≤ k.e →
  ¬ Field.Verif (S.play good Rom) k ∧ ¬ Field.Popriv2 (S.play good Rom) k
def FailsLinks : Prop := ∀ good k, 20 ≤ k.b → 5 ≤ k.e → ¬ Field.Uniq (S.play good Rom) k ∧
  ¬ Field.Batch (S.play good Rom) k ∧ ¬ Field.Unlink (S.play good Rom) S k
/-- For every simulator that names the function of the key, as `Secure.laws` asks; there is one. -/
def FailsExact : Prop := (∃ X : S.ClientSim, ∀ H, X.Names H) ∧ ∀ good (X : S.ClientSim) k,
  (∀ H, X.Names H) → 20 ≤ k.b → 5 ≤ k.e → ¬ Field.Exact (S.play good Rom) S X k

variable {S} {c : ℝ≥0∞}

theorem PrivBroken.fails (h : PrivBroken S c) (hc : 1 / 5 ≤ c) : FailsPriv S := fun _ _ hb f =>
  have ⟨A, a, w⟩ := h
  ((hc.trans w).trans (f A few _ (at_few a) (by decide))).not_gt (lt_two hb)

theorem SimBroken.fails (h : SimBroken S c) (hc : 1 / 5 ≤ c) : FailsSim S := fun _ X _ hb f =>
  have ⟨A₀, A₁, a₀, a₁, w⟩ := h
  ((hc.trans (w X false ⊤)).trans (sup_le (f ⊤ A₀ few _ (at_few a₀) (by decide))
    (f ⊤ A₁ few _ (at_few a₁) (by decide)))).not_gt (lt_one' hb)

theorem KeyLost.fails {good} (h : KeyLost S good c) (hc : 1 / 5 ≤ c) : FailsKey S good := fun k hb f =>
  have ⟨A, a, l, ⟨s, t⟩, w⟩ := h
  have a : AtClients A ⟨2 ^ 74, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0⟩ := within_clients a
    (l.mono_weight (by rintro (_ | _ | _) <;> rfl)) (s.mono_weight (by rintro (_ | _ | _) <;> rfl))
    (t.mono_weight (by rintro (_ | _ | _) <;> rfl))
  ((hc.trans w).trans (f A _ (2 ^ 80) a (by decide))).not_gt
    (lt_of_le_of_lt (by unfold Numbers.client; gcongr; norm_num) (lt_one' hb))

theorem ExactBroken.fails (h : ExactBroken S c) (hc : 1 / 5 ≤ c) : FailsExact S :=
  ⟨h.1, fun _ X _ hX hb he f =>
    have ⟨A, a, w⟩ := h.2 (2 : ℕ) (by simp)
    ((hc.trans (w X hX)).trans (f 2 A few _ (at_few a) (by decide))).not_gt (lt_rej' hb he)⟩
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R} {fin} {c : ℝ≥0∞}

theorem ShiftLost.fails (h : ShiftLost W Good β fin c) (hc : 1 / 5 ≤ c * (1 - 1 / 2 ^ 70)) :
    FailsVerif (scheme W (changed W (C.suite N).checkKey fin id) Good β) := fun _ _ hb he =>
  have ⟨⟨A, a, w⟩, A', a', w'⟩ := h (2 : ℕ) (by simp)
  ⟨fun f => ((hc.trans w).trans (f 2 A few _ (at_few a) (by decide))).not_gt (lt_rej' hb he),
    fun f => ((hc.trans w').trans (f 2 A' few _
      (within_few a' (by rintro (_ | _ | _) <;> simp [Pop2.calls])) (by decide))).not_gt (lt_rej hb he)⟩

theorem ShiftLinks.fails (h : ShiftLinks W Good β fin Rom c) (hc : 4 / 5 ≤ c) {x₀ x₁}
    (hx : SameLengths (W.inputs x₀) (W.inputs x₁)) :
    FailsLinks (scheme W (changed W (C.suite N).checkKey fin id) Good β) := fun _ k hb he => by
  obtain ⟨i, h⟩ := h
  obtain ⟨r, r', h1, h2, h3⟩ := h (2 : ℕ) (emptyTag P) (by simp)
  have hc' : 1 / 5 ≤ c := le_trans (by gcongr; norm_num) hc
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · have ⟨a, w⟩ := h1 x₀
    exact ((hc'.trans w).trans (f 2 _ few _ (at_few a) (by decide))).not_gt (lt_rej' hb he)
  · have ⟨_, a, w⟩ := h2 x₀ x₁ hx
    exact ((hc'.trans w).trans (f 2 2 0 1 _ few _ (by decide) (by decide)
      (within_few a (by rintro (_ | _ | _ | _) <;> simp [Batch.calls])) (by decide))).not_gt (lt_rej hb he)
  · have ⟨_, a, w⟩ := h3 (PMF.pure (W.input (x₀ i))) (by simp)
    exact ((hc.trans w).trans (f 2 2 _ (fun _ => (W.input (x₀ i)).length) _ few (2 ^ 80) (by simp)
      (within_few a (by rintro (_ | _ | _ | _ | _) <;> simp [Unlink.calls])) (by decide))).not_gt
      ((add_le_add le_rfl (add_le_add (two_le he) (few_le hb))).trans_lt tenth_lt.2)

/-! ### The limit on rejections -/

/-- For each `n` up to `2 ^ 38` a server with `n` sessions wins with probability at least `(1 - (1 - c) ^ n) (1 - 2 ^ -30)`,
if the clients allow `n` rejections. -/
def TriesWin (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (c : ℝ≥0∞) : Prop :=
  ∀ n ≤ 2 ^ 38, ∃ A : Env Rom ℕ Unit, AtClients A ⟨2 ^ 76, 0, 0, 0, 0, 0, 0, 0, 1, n, n⟩ ∧
    ∀ lim : ℕ∞, n ≤ lim → (1 - (1 - c) ^ n) * (1 - 1 / 2 ^ 30) ≤ S.verifAdv lim A

theorem triesWin (F : Facts W Good) (hs : Small W β) {α δ'} (A : Alive (C.seeding N) W (8 * unit76) α δ')
    (i) (hl : 1 < P.l) {Γ : Type} [Fintype Γ] [Nonempty Γ] {guess : Γ → _}
    (hc : Covers (C.seeding N) i guess) (e : c = (Fintype.card Γ : ℝ≥0∞)⁻¹) :
    TriesWin (scheme W (attempts W) Good β) c := by
  subst e
  rw [← changed_id]
  intro n hn
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  have hi : devAt i u i ≠ 1 := fun e => h1 ((devAt_self (P := P) i u).symm.trans e)
  let t := emptyTag P
  let xs : (C.suite N).Inputs := byteIn 0
  obtain ⟨_, _, hB⟩ := F.bounded
  refine ⟨persist (W.tag t) (W.inputs xs) (guessing fun sk req b => (cheat _ W t (devAt i u)
    (P.fold (shifts (devAt i u) (guess b))) sk req).subst β.read) (oneKey W β) n,
    within_clients ((hashes_persist (qb_read β hs.card (c := publish _ W (fullKey _)) (hs.full.map _))
      (qb_guessing fun _ _ _ => qb_read β hs.card (qb_cheat ..)) n).mono (by omega))
      ((calls_persist _ (a := 1) (b := 0) (fun _ => rfl) (fun _ _ => rfl) n).mono (by omega))
      ((calls_persist _ (a := 0) (b := 1) (fun _ => rfl) (fun _ _ => rfl) n).mono (by omega))
      ((calls_persist _ (a := 0) (b := 1) (fun _ => rfl) (fun _ _ => rfl) n).mono (by omega)),
    fun lim hlim => ?_⟩
  rw [verifAdv_persist _ _ _ _ hlim]
  refine le_trans (mul_le_mul_right ?_ _) (Model.lifts_rom _ _ _ _ _ (by finiteness) fun O _ =>
    tries_won (i := i) (β.eval_read O) F.sup F.noWrap hB F.req encD_injective (made_fullKey F)
      (runs F β O id fun _ _ _ => isSome_checkKey F ..) (accepts_finalize (devAt_pow i hu))
      unblinds_finalize (fun t => (hc u t).imp fun g e => congrArg P.fold e)
      (fun sk ref x m hv ⟨_, _, h⟩ => fn_direct F β O _ t sk ref x m hv (short_of_validate F β O h)) xs n)
  have := shift_fails F hs A t (fin := (C.suite N).finalize) hi xs (List.replicate n xs) [xs]
    (ok := distinct t xs (devAt i u) i) fun _ _ => le_self_add
  rw [List.map_replicate] at this
  refine ge_of_fails (this.trans ?_)
  rw [← mul_assoc]
  exact_mod_cast units_le (n := (1 + 2 * [xs].length + (List.replicate n xs).length) * 8) (k := 30)
    (by simp only [List.length_replicate, List.length_singleton]; omega)

theorem half_le {N n : ℕ} (h : n ≤ N) (hN : 0 < N) :
    (n : ℝ≥0∞) / (4 * N) ≤ (1 - (1 - (N : ℝ≥0∞)⁻¹) ^ n) * (1 - 1 / 2 ^ 30) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' : (n : ℝ) ≤ N := by exact_mod_cast h
  have c1 : (N : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hN)
  refine toReal_le (ENNReal.div_ne_top (by simp) (by simp; omega)) (by finiteness) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (pow_le_one' tsub_le_self n) one_ne_top,
    ENNReal.toReal_sub_of_le (by norm_num) one_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le c1 one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_pow]
  set c : ℝ := (N : ℝ)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have c2 : c ≤ 1 := inv_le_one_of_one_le₀ hN'
  have nc : n * c ≤ 1 := by rw [hc, ← div_eq_mul_inv, div_le_one (by linarith)]; exact h'
  have a : (1 - c) ^ n * (1 + n * c) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)).trans
      (by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith))
  have p : 0 ≤ (1 - c) ^ n := pow_nonneg (by linarith) n
  have x0 : 0 ≤ n * c := by positivity
  have b : n * c / 2 ≤ 1 - (1 - c) ^ n := by nlinarith
  have e : (n : ℝ) / (4 * N) = n * c / 4 := by rw [hc]; field_simp
  rw [e]; nlinarith

/-- For each `R` up to `2 ^ 38` some server wins with probability at least `R / 2 ^ (e + a)` if `R` rejections are allowed,
and with at most `R' / 2 ^ e + 2 ^ -54` under a lower limit `R'`. -/
def LimitBinds (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (e a : ℕ) : Prop :=
  ∀ R ≤ 2 ^ 38, ∃ A : Env Rom ℕ Unit, AtClients A ⟨2 ^ 76, 0, 0, 0, 0, 0, 0, 0, 1, R, R⟩ ∧
    (∀ lim : ℕ∞, R ≤ lim → R / 2 ^ (e + a) ≤ S.verifAdv lim A) ∧
    ∀ R' ≤ R, S.verifAdv (R' : ℕ) A ≤ R' / 2 ^ e + 2 / 2 ^ 55

theorem TriesWin.binds {S good k a} {N : ℕ} (h : TriesWin S (N : ℝ≥0∞)⁻¹) (hN : 2 ^ 38 ≤ N)
    (ha : 4 * N ≤ 2 ^ (k.e + a)) (hb : 93 ≤ k.b) (f : Field.Verif (S.play good Rom) k) :
    LimitBinds S k.e a := fun R hR =>
  (h R hR).imp fun A ⟨w, g⟩ => ⟨w, fun lim hl => le_trans (by gcongr; exact_mod_cast ha)
    ((half_le (hR.trans hN) (by omega)).trans (g lim hl)), fun R' h' =>
    (f R' A _ (2 ^ 80) w (by simp only [Count.work]; omega)).trans
      (add_le_add le_rfl (client_le (a := 38) hb hR (by norm_num)))⟩

/-- The field fails for clients that stop at no limit. -/
theorem LimitBinds.needed {S good} {k : Numbers} {a} (h : LimitBinds S k.e a) (he : 30 ≤ k.e)
    (ha : k.e + a ≤ 50) (hb : 93 ≤ k.b) :
    ¬ Field.Verif { S.play good Rom with verif := fun _ => S.verifAdv ⊤ } k := fun f => by
  obtain ⟨A, w, g, -⟩ := h _ le_rfl
  refine ((g ⊤ le_top).trans ((f 1 A _ (2 ^ 80) w (by decide)).trans
    (add_le_add le_rfl (client_le (a := 38) (b := 55) hb le_rfl (by norm_num))))).not_gt ?_
  calc _ ≤ ((1 : ℕ) : ℝ≥0∞) / 2 ^ 30 + 2 / 2 ^ 55 := by gcongr; norm_num
    _ < ((2 ^ 38 : ℕ) : ℝ≥0∞) / 2 ^ 50 := by
      rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_pow,
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
      norm_num
    _ ≤ _ := by gcongr; norm_num

end Sylvanite.Witness
