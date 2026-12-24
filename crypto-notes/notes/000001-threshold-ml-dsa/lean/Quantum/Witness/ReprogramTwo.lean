import Quantum.Proof.ReprogramTie
import Quantum.Proof.ReprogramEmbed
import Quantum.Proof.JointNormBase
import Quantum.Proof.BaseLaw
import Common.OracleGames.Witness.Rule
import Quantum.Witness.ReprogramClaims
import Common.Prog
import Common.Oracle
/-! # Adversaries with a layer, one set, a second layer and a measurement

The chances of such an adversary follow from the squared norms of its last vector at each table. -/
noncomputable section
namespace Quantum.ReprogramWit
open Classical Common Joint Reset Finset Matrix
open scoped ENNReal
variable {C D Y Q : Type} {R : Q → Type} {S : Regs}

/-- A layer, the call x, the same layer, and the operation that the reply names. The output says that it gave 0. -/
def twice (f : S.X → Prog Q R S.V) (x : Q) (op : R x → Fin 2 → Matrix S.Basis S.Basis ℂ) : Tree S Q R Bool :=
  .layer univ f (.ask x fun z => .layer univ f (.act 1 (op z) fun o => .ret (decide (o = 0))))
theorem caps_twice {f : S.X → Prog Q R S.V} {x : Q} {op : R x → Fin 2 → Matrix S.Basis S.Basis ℂ} {o ok} (hK : S.K = 1)
    (hf : ∀ i, ok (f i)) (hx : o x = false) (hop : ∀ z, ∑ i, (op z i)ᴴ * op z i = 1) : (twice f x op).Caps o ok 2 2 0 := by
  simp [twice, Tree.Caps, hf, hx, hop, hK]
theorem tr_each {Q' β : Type} {R' : Q' → Type} (e : Q → Q') (r : (x : Q) → R' (e x) → R x) {n : ℕ} (F : Fin n → Prog Q R β) :
    tr e r (each n F) = each n fun i => tr e r (F i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (tr_bind e r _ _).trans (congrArg _ (funext fun a => (tr_bind e r _ _).trans ?_))
    rw [ih]; rfl
theorem tr_twice {Q' : Type} {R' : Q' → Type} (e : Q → Q') (r : (x : Q) → R' (e x) → R x) (f : S.X → Prog Q R S.V) (x : Q)
    (op : R x → Fin 2 → Matrix S.Basis S.Basis ℂ) (ψ) :
    tr e r ((twice f x op).shadow ψ) = (twice (fun i => tr e r (f i)) (e x) fun z => op (r x z)).shadow ψ := by
  have ev : tr e r (every f) = every fun i => tr e r (f i) := by unfold every; rw [tr_map, tr_each]
  refine (tr_bind e r _ _).trans ?_
  rw [ev]
  refine congrArg _ (funext fun v => congrArg _ (funext fun z => (tr_bind e r _ _).trans ?_))
  rw [ev]; rfl
theorem calls_none {α : Type} (p : Prog Q R α) {c : Q → Bool} (hc : ∀ x, c x = false) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hc], fun r => by simpa using ih r⟩
theorem fits_twice {o a c : Q → Bool} {α : Type} (p : Prog Q R α) (h : ∀ x, o x → a x) (h' : ∀ x, (c x && !o x) = false) :
    (through R).Fits o a c p 1 0 := fits_through h (calls_none p h')
theorem run_it {α : Type} (p : Prog Q R α) : (through R).run p = p := run_through p

theorem unif_map {β γ : Type} [Fintype β] [Nonempty β] (g : β → γ) (c : γ) (b : β) (h : ∀ z, c = g z ↔ z = b) {n : ℕ}
    (hn : Fintype.card β = n) : (unif β).map g c = .ofReal (1 / n) := by
  rw [PMF.map_apply, tsum_eq_single b fun z hz => if_neg fun e => hz ((h z).1 e), if_pos ((h b).2 rfl),
    PMF.uniformOfFintype_apply, hn, one_div, ENNReal.ofReal_inv_of_pos (hn ▸ Nat.cast_pos.2 Fintype.card_pos),
    ENNReal.ofReal_natCast]
theorem top_unif (n : ℕ) [NeZero n] : ⨆ x, (unif (Fin n × Unit)).map Prod.fst x = .ofReal (1 / n) := by
  rw [iSup_congr fun x => unif_map Prod.fst x (x, ()) (fun z => ⟨fun e => Prod.ext e.symm rfl, fun e => by rw [e]⟩) (n := n)
    (by simp), iSup_const]
/-- The measurement along the vector w. -/
def along (w : S.Basis → ℂ) : Fin 2 → Matrix S.Basis S.Basis ℂ := ![vecMulVec w (star w), 1 - vecMulVec w (star w)]
theorem along_keeps {w : S.Basis → ℂ} (hw : star w ⬝ᵥ w = 1) : ∑ i, (along w i)ᴴ * along w i = 1 := by
  have h : (vecMulVec w (star w))ᴴ = vecMulVec w (star w) := by rw [conjTranspose_vecMulVec, star_star]
  have i : vecMulVec w (star w) * vecMulVec w (star w) = vecMulVec w (star w) := by rw [vecMulVec_mul_vecMulVec, hw, one_smul]
  simp only [Fin.sum_univ_two, along, cons_val_zero, cons_val_one, conjTranspose_sub, conjTranspose_one, h, sub_mul, mul_sub,
    i, one_mul, mul_one]
  abel
theorem mass_along {w : S.Basis → ℂ} (hw : star w ⬝ᵥ w = 1) (ψ : S.Basis → ℂ) : mass (along w 0 *ᵥ ψ) = ‖star w ⬝ᵥ ψ‖ ^ 2 := by
  have e : along w 0 *ᵥ ψ = (star w ⬝ᵥ ψ) • w := by
    funext z; simp [along, vecMulVec_mulVec, mul_comm]
  have one : mass w = 1 := Complex.ofReal_injective ((mass_eq_dot _).trans hw)
  rw [e, mass_smul, one, mul_one]

variable [Fintype C] [Fintype Y] [Nonempty Y]
/-- The mean over tables of a value that reads one cell, for values of two kinds. -/
theorem mean_cell (hY : Fintype.card Y = 2) (c : C) (y : Y) (a b : ℝ) :
    (∑ h : C → Y, if h c = y then a else b) / Fintype.card (C → Y) = (a + b) / 2 := by
  have one : ∑ y' : Y, (if y' = y then a else b) = a + b := by
    rw [← add_sum_erase _ _ (mem_univ y), if_pos rfl, sum_congr rfl fun y' hy => if_neg (ne_of_mem_erase hy), sum_const,
      card_erase_of_mem (mem_univ y), card_univ, hY]
    simp
  rw [Fintype.sum_equiv (Equiv.piSplitAt c fun _ => Y) (fun h => if h c = y then a else b)
    (fun w => if w.1 = y then a else b) fun _ => rfl,
    Fintype.card_congr (Equiv.piSplitAt c fun _ => Y), Fintype.sum_prod_type, Fintype.card_prod, hY]
  rw [sum_comm, sum_congr rfl fun _ _ => one, sum_const, card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card ({j // j ≠ c} → Y) := Nat.cast_pos.2 Fintype.card_pos
  push_cast; field_simp
theorem tsum_const {β : Type} (p : PMF β) {F : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z ∈ p.support, F z = c) : ∑' z, p z * F z = c := by
  rw [tsum_congr (g := fun z => p z * c) fun z => by
    by_cases hz : p z = 0
    · simp [hz]
    · rw [h z hz], ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
variable {f : S.X → Prog (ReprogramMany.Call C D) (ReprogramMany.Call.Reply Y) S.V} {p : PMF (List C × D)}
  {op : List C × D → Fin 2 → Matrix S.Basis S.Basis ℂ} {ψ : S.Basis → ℂ} {J : ℕ}
/-- The chances and the masses in ReprogramMany. -/
theorem fresh_twice (hY : Fintype.card Y = 2) (hψ : mass ψ = 1)
    (caps : (twice f (.set p) op).Caps isAsk (Law.Plain isAsk · J) 2 2 0) (pt : List C × D → C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ z ∈ p.support, z.1 = [pt z])
    (H : ∀ z h h', (∀ c, c ≠ pt z → h' c = h c) → mass (op z 0 *ᵥ shift univ (fun x => value (rd h) (f x))
      (shift univ (fun x => value (rd h') (f x)) ψ)) = if h (pt z) = h' (pt z) then a else b) :
    let P := (twice f (.set p) op).shadow ψ
    ReprogramMany.chance false P = a ∧ ReprogramMany.chance true P = (a + b) / 2 ∧ masses P (fun _ => none) = top p := by
  intro P
  obtain ⟨tc, tm⟩ := tied C D Y Bool S _ ψ id J 2 2 0 hψ caps
  have ch (w : Bool) : ReprogramMany.chance w P = (Reset.chance w id (twice f (.set p) op) fun _ => ψ).toReal := by
    rw [← tc w, hit, tsum_bool]; simp [ReprogramMany.chance, P]
  refine ⟨?_, ?_, ?_⟩
  · rw [ch]
    simp only [Reset.chance, twice, run, Bool.false_eq_true, if_false, zero_add, Fin.sum_univ_two]
    rw [tsum_const p (c := .ofReal a) fun z _ => ?_, ENNReal.toReal_ofReal ha]
    have : nrm (fun h => (op z 0).mulVec (lay rd univ f (lay rd univ f fun _ => ψ) h) : State C Y S) = a := by
      unfold nrm lay
      rw [sum_congr rfl fun h _ => (H z h h fun _ _ => rfl).trans (if_pos rfl), sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ card_pos.ne'
    simp [this]
  · rw [ch]
    simp only [Reset.chance, twice, run, if_true, zero_add, Fin.sum_univ_two]
    rw [tsum_const p (c := .ofReal ((a + b) / 2)) fun z hz => ?_, ENNReal.toReal_ofReal (by positivity)]
    have (u : C → Y) : nrm (fun h => (op z 0).mulVec (lay rd univ f (fun h => lay rd univ f (fun _ => ψ)
        (reset z.1.toFinset u h)) h) : State C Y S) = (a + b) / 2 := by
      unfold nrm lay
      rw [sum_congr rfl fun h _ => H z h _ fun c hc => by simp [reset, hp z hz, hc], ← mean_cell hY (pt z) (u (pt z))]
      simp [reset, hp z hz]
    have c0 : (Fintype.card (C → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [sum_congr rfl (g := fun _ => ENNReal.ofReal ((a + b) / 2)) fun u _ => by simp [this u], sum_const, card_univ,
      nsmul_eq_mul, mul_comm, mul_div_assoc, ENNReal.div_self c0 (ENNReal.natCast_ne_top _), mul_one]
  · rw [tm]
    simp [Reset.weight, twice, run, nrm_lay, nrm_const, hψ]
/-- The gap and the masses in Reprogram, read through the embedding into ReprogramMany. -/
theorem set_twice {f : S.X → Prog (Reprogram.Call C D) (Reprogram.Call.Reply Y) S.V} {p : PMF (C × D)}
    {op : C × D → Fin 2 → Matrix S.Basis S.Basis ℂ} (hY : Fintype.card Y = 2) (hψ : mass ψ = 1) (hK : S.K = 1)
    (hf : ∀ i, Law.Plain (· matches .ask _) (f i) J) (hop : ∀ z, ∑ i, (op z i)ᴴ * op z i = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ∀ z h h', (∀ c, c ≠ z.1 → h' c = h c) → mass (op z 0 *ᵥ shift univ (fun x => value (rd h) (tr toFresh fromFresh (f x)))
      (shift univ (fun x => value (rd h') (tr toFresh fromFresh (f x))) ψ)) = if h z.1 = h' z.1 then a else b) :
    let P := (twice f (.set p) op).shadow ψ
    Reprogram.gap P = |a - (a + b) / 2| ∧ Reprogram.masses P (fun _ => none) = ⨆ x, p.map Prod.fst x := by
  intro P
  have key := fresh_twice (f := fun i => tr toFresh fromFresh (f i)) (p := p.map one) (op := fun z => op z.2) (J := J) hY hψ
    (caps_twice hK (fun i => tr_plain _ _ (by rintro (_ | _) <;> simp [toFresh, isAsk]) (hf i)) rfl fun z => hop _)
    (fun z => z.2.1) ha hb (fun z hz => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; rfl) fun z => H z.2
  have e : tr toFresh fromFresh P = _ := tr_twice toFresh fromFresh f (.set p) op ψ
  have c (w : Bool) : Reprogram.chance w P = ReprogramMany.chance w (tr toFresh fromFresh P) := by
    rw [Reprogram.chance, ReprogramMany.chance, law_tr, Reprogram.forgets]
  rw [Reprogram.gap, c, c, ← masses_tr, ← top_one, e]
  exact ⟨congrArg₂ (|· - ·|) key.1 key.2.1, key.2.2⟩
theorem plain_quiet {β : Type} {o c : Q → Bool} (hc : ∀ x, o x → c x = false) {g : Prog Q R β} {J : ℕ} (hg : Law.Plain o g J) :
    Law.Calls c g 0 := by
  induction g generalizing J with
  | ret _ => trivial
  | draw _ _ _ => exact hg.elim
  | ask x k ih => exact ⟨by simp [hc x hg.1], fun r => by simpa using ih r (hg.2.2 r)⟩
theorem calls_twice {f : S.X → Prog Q R S.V} {x : Q} {op : R x → Fin 2 → Matrix S.Basis S.Basis ℂ} {o c : Q → Bool} {q d n}
    (caps : (twice f x op).Caps o (Law.Plain o · J) q d n) (hc : ∀ x, o x → c x = false) :
    Law.Calls c ((twice f x op).shadow ψ) 1 :=
  calls_shadow_skel caps (fun _ => plain_quiet hc) (by simp [twice, Tree.skel, Law.Calls, Bool.toNat_le]) ψ
omit [Fintype C] [Fintype Y] [Nonempty Y] in
theorem sets_bind {α β : Type} {ε m} {P : ReprogramMany.Player C D Y α} {K : α → ReprogramMany.Player C D Y β} (hP : Law.Calls isSet P 0)
    (hK : ∀ a, ReprogramMany.Sets ε (K a) m) : ReprogramMany.Sets ε (P.bind K) m := by
  induction P with
  | ret a => exact hK a
  | draw p k ih => exact fun b hb => ih b (hP b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun y => ih y (hP.2 y)
    · exact absurd hP.1 (by simp [isSet])
omit [Fintype C] in
theorem sets_twice {ε} (hf : ∀ i, Law.Plain isAsk (f i) J) (hp : ∀ x, (p.map fun z => x ∈ z.1) True ≤ ε) :
    ReprogramMany.Sets ε ((twice f (.set p) op).shadow ψ) 1 := by
  have q : Law.Calls isSet (every f) 0 := by
    simpa using calls_every fun i => plain_quiet (c := isSet) (by rintro (_ | _) <;> simp [isAsk, isSet]) (hf i)
  exact sets_bind q fun _ => ⟨Nat.one_pos, hp, fun _ _ => sets_bind q fun _ _ _ => trivial⟩
end Quantum.ReprogramWit
