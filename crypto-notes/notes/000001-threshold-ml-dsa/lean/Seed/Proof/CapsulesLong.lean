import Seed.Statement.LongTerm
import Seed.Proof.Capsules
import Seed.Proof.LockTree
import Common.Tools.Calls
/-! # Long-term secrets: the game follows the simulator until a hash meets the secret of an honest party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω D Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A program served by hd under the host H answers as rep, and ends in a state that the path fixes. -/
theorem law_sim_state (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (rep : List Q → (x : Q) → R x) (fs : List Q → σ) (ft : List Q → τ)
    (hstep : ∀ xs x, lawWith (fun y t => .pure (H y t)) (hd x (fs xs)) (ft xs) =
      .pure ((rep xs x, fs (x :: xs)), ft (x :: xs))) (E : α → τ → Prop) (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun y t => .pure (H y t)) (p.serve hd (fs xs)) (ft xs)).map fun r => E r.1.1 r.2) True =
      val rep (fun a ys => if E a (ft ys) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (ft xs) <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, val, PMF.map_bind, PMF.bind_apply, ih _ xs]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x (fs xs)) (fun r => (k r.1).serve hd r.2) (ft xs)
    rw [hstep, PMF.pure_bind] at hb
    show ((lawWith _ (hd x (fs xs) >>= fun r => (k r.1).serve hd r.2) (ft xs)).map _) True = _
    rw [hb, val]
    exact ih _ (x :: xs)

theorem chance_sim [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (H : Ω → (y : Q') → τ → R' y × τ)
    (hd : D → (x : Q) → σ → Prog Q' R' (R x × σ)) (fs : List Q → σ) (ft : List Q → τ) (rep : Rep (Ω × D) Q R)
    (hstep : ∀ ω e xs x, lawWith (fun y t => .pure (H ω y t)) (hd e x (fs xs)) (ft xs) =
      .pure ((rep (ω, e) xs x, fs (x :: xs)), ft (x :: xs))) (E : α → Ω → τ → Prop) (𝒜 : Prog Q R α) :
    chance H (ft []) (sample (unif D) >>= fun e => 𝒜.serve (hd e) (fs []) >>= fun r => pure r.1) E =
      (prob rep 𝒜 fun a z xs => E a z.1 (ft xs)).toReal := by
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind, ← law_sim_state (H ω) (hd e) (rep (ω, e)) fs ft (hstep ω e) (fun a => E a ω) 𝒜 []]
  congr 1
  simp only [lawWith_pure, PMF.pure_map]
  rfl

/-- Two trees that answer alike until bad holds, which then holds for good. -/
theorem val_until (rep rep' : List Q → (x : Q) → R x) (bad : List Q → Prop) (keep : ∀ x xs, bad xs → bad (x :: xs))
    (h : ∀ xs x, ¬ bad (x :: xs) → rep xs x = rep' xs x) (g g' : α → List Q → Prop)
    (hg : ∀ a xs, ¬ bad xs → g a xs → g' a xs) (p : Prog Q R α) (xs : List Q) :
    val rep (fun a ys => if g a ys then 1 else 0) p xs ≤ val rep' (fun a ys => if g' a ys ∨ bad ys then 1 else 0) p xs := by
  have tail : ∀ (q : Prog Q R α) ys, bad ys → val rep' (fun a ys => if g' a ys ∨ bad ys then 1 else 0) q ys = 1 := by
    intro q
    induction q with
    | ret a => exact fun ys b => if_pos (.inr b)
    | draw d k ih => intro ys b; simp only [val, ih _ ys b, mul_one, PMF.tsum_coe]
    | ask x k ih => exact fun ys b => ih _ _ (keep x ys b)
  induction p generalizing xs with
  | ret a =>
    simp only [val]
    by_cases c : g a xs
    · rw [if_pos c, if_pos (or_iff_not_imp_right.2 fun b => hg a xs b c)]
    · rw [if_neg c]; exact zero_le
  | draw d k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs
  | ask x k ih =>
    simp only [val]
    by_cases b : bad (x :: xs)
    · rw [tail _ _ b]
      exact (val_mono _ (g' := fun _ _ => 1) (fun a ys => by split_ifs <;> simp) _ _).trans_eq (val_const _ _ _ _)
    · rw [h xs x b]; exact ih _ _

theorem close_until [Fintype Ω] [Nonempty Ω] (e : Ω ≃ Ω) (rep rep' : Rep Ω Q R) (bad : Ω → List Q → Prop)
    (keep : ∀ ω x xs, bad ω xs → bad ω (x :: xs)) (h : ∀ ω xs x, ¬ bad (e ω) (x :: xs) → rep ω xs x = rep' (e ω) xs x)
    (G G' : α → Ω → List Q → Prop) (hG : ∀ a ω xs, ¬ bad (e ω) xs → (G a ω xs ↔ G' a (e ω) xs)) (𝒜 : Prog Q R α) :
    |(prob rep 𝒜 G).toReal - (prob rep' 𝒜 G').toReal| ≤ (prob rep' 𝒜 fun _ ω xs => bad ω xs).toReal := by
  have le : ∀ (E E' : α → Ω → List Q → Prop), (∀ a ω xs, ¬ bad (e ω) xs → E a ω xs → E' a (e ω) xs) →
      (prob rep 𝒜 E).toReal ≤ (prob rep' 𝒜 E').toReal + (prob rep' 𝒜 fun _ ω xs => bad ω xs).toReal := fun E E' hE => by
    rw [← ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, prob_ne_top _ _ _⟩)
      (le_trans ?_ (prob_or_le rep' 𝒜 E' _))
    unfold prob
    refine ENNReal.div_le_div_right ((Finset.sum_le_sum fun ω _ => ?_).trans_eq (e.sum_comp _)) _
    exact (val_until _ _ (bad (e ω)) (keep _) (h ω) _ (fun a xs => E' a (e ω) xs) (fun a xs => hE a ω xs) 𝒜 []).trans_eq
      (by congr!)
  have h1 := le G G' fun a ω xs b => (hG a ω xs b).1
  have h2 := le (fun a ω xs => ¬ G a ω xs) (fun a ω xs => ¬ G' a ω xs) fun a ω xs b => mt (hG a ω xs b).2
  rw [toReal_not, toReal_not] at h2
  rw [abs_le]
  constructor <;> linarith
end Seed.Tree

namespace Seed.Setup.Caps
open Classical Finset Common Uq
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C L α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
  (rule : Rule p K)

abbrev lafter (xs : List (p.LCall K C L)) : p.RState K C := Tree.after (lStep rule) ({}, fun _ => none) xs
abbrev LDraws (p : Setup F S U V P) (K Y Sd Cn L : Type) := p.RDraws K Y Sd Cn × Lasting P L Sd K

theorem corrupt_grows {xs ys : List (p.LCall K C L)} (h : ys <:+ xs) :
    (lafter rule ys).1.corrupt ⊆ (lafter rule xs).1.corrupt := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact subset_rfl
  | cons x l ih =>
    refine ih.trans ?_
    have st : ∀ (σ : p.State K) y, σ.corrupt ⊆ (step σ rule y).corrupt := fun σ y => by
      unfold step; split_ifs
      exacts [(le_move σ y).1, subset_rfl]
    cases x with
    | real y =>
      cases y with
      | game z => cases z <;> first | exact subset_rfl | exact st _ _
      | fix => exact st _ _
      | _ => exact subset_rfl
    | _ => exact subset_rfl

theorem owner_congr {W : Finset P} {f g : P → L} (h : ∀ a ∈ W, f a = g a) (l : L) : owner W f l = owner W g l := by
  have : (fun a => a ∈ W ∧ f a = l) = fun a => a ∈ W ∧ g a = l :=
    funext fun a => propext (and_congr_right fun ha => by rw [h a ha])
  unfold owner
  simp only [this]
theorem owner_some {W : Finset P} {f : P → L} {l : L} {a : P} (h : owner W f l = some a) : a ∈ W ∧ f a = l := by
  unfold owner at h
  split_ifs at h with e
  cases h; exact e.choose_spec
theorem owner_none {W : Finset P} {f : P → L} {l : L} (h : owner W f l = none) : ∀ a ∈ W, f a ≠ l := by
  unfold owner at h
  split_ifs at h with e
  exact fun a ha b => e ⟨a, ha, b⟩

/-- The answers of the game with fresh draws behind the simulator. -/
def simRep (real : Bool) : Tree.Rep (LDraws p K Y Sd Cn L) (p.LCall K C L) (LCall.Reply Y Sd Cn EK) := fun z xs x =>
  match x with
  | .real y => rReply (kem := kem) real z.1 (rStep rule y (lafter rule xs)) y
  | .longTerm a => if a ∈ (lafter rule xs).1.corrupt then some (z.2.1 a) else none
  | .hash l => match owner (lafter rule xs).1.corrupt z.2.1 l with
    | none => z.2.2 l
    | some a => (z.1.2.1 a, z.1.1.secret (.own a))

/-- Trades the parties' fresh values for the table's entries at their long-term secrets. -/
def trade (z : LDraws p K Y Sd Cn L) : LDraws p K Y Sd Cn L :=
  if Function.Injective z.2.1 then (derive z.1 z.2, z.2.1, fun l =>
    if h : ∃ a, z.2.1 a = l then (z.1.2.1 h.choose, z.1.1.secret (.own h.choose)) else z.2.2 l) else z
theorem trade_sec (z : LDraws p K Y Sd Cn L) : (trade z).2.1 = z.2.1 := by unfold trade; split_ifs <;> rfl
theorem trade_trade' (z : LDraws p K Y Sd Cn L) : trade (trade z) = z := by
  by_cases hi : Function.Injective z.2.1
  swap
  · simp only [trade, hi, if_false]
  obtain ⟨⟨ω, sd, cn⟩, sec, H⟩ := z
  have ch : ∀ a (h : ∃ b, sec b = sec a), h.choose = a := fun a h => hi h.choose_spec
  simp only [trade, hi, if_true, derive]
  refine Prod.ext (Prod.ext ?_ (Prod.ext (funext fun a => ?_) rfl)) (Prod.ext rfl (funext fun l => ?_))
  · refine congrArg (fun f => ({ ω with secret := f } : p.Draws K Y)) (funext fun n => ?_)
    cases n with
    | own a => simp only [dif_pos (⟨a, rfl⟩ : ∃ b, sec b = sec a), ch]
    | capsule => rfl
  · simp only [dif_pos (⟨a, rfl⟩ : ∃ b, sec b = sec a), ch]
  · dsimp only
    split_ifs with h
    · rw [h.choose_spec]
    · rfl

/-- The call hashes the long-term secret of a party that is not corrupt. -/
def Finds (z : LDraws p K Y Sd Cn L) (xs : List (p.LCall K C L)) : p.LCall K C L → Prop
  | .hash l => ∃ a ∉ (lafter rule xs).1.corrupt, z.2.1 a = l
  | _ => False
def Spoilt (z : LDraws p K Y Sd Cn L) (xs : List (p.LCall K C L)) : Prop :=
  ¬ Function.Injective z.2.1 ∨ ∃ x ys, x :: ys <:+ xs ∧ Finds rule z ys x

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype L] [Nonempty L]

theorem fresh_eq (real : Bool) (𝒜 : p.LAdversary K Y Sd Cn EK C L α) (E) :
    rPlay (kem := kem) rule real (toFresh rule 𝒜) E =
      (Tree.prob (simRep kem rule real) 𝒜 fun a z xs => E a z.1 (lafter rule xs)).toReal := by
  refine Tree.chance_sim _ _ (lafter rule) (lafter rule) (simRep kem rule real) (fun r e xs x => ?_) E 𝒜
  cases x with
  | real y => exact PMF.pure_bind _ _
  | longTerm => rfl
  | hash l =>
    simp only [simRep]
    cases h : owner (lafter rule xs).1.corrupt e.1 l with
    | none => rfl
    | some a =>
      have ha := (owner_some h).1
      have st : rStep rule (.game (.secret (.own a))) (lafter rule xs) = lafter rule xs :=
        Prod.ext (ite_self _) rfl
      dsimp only
      rw [lawWith_call_seq, PMF.pure_bind, lawWith_call_seq, PMF.pure_bind]
      show PMF.pure ((((if a ∈ (lafter rule xs).1.corrupt then some (r.2.1 a) else none).getD _,
        (reply (rStep rule (.game (.secret (.own a))) (lafter rule xs)).1 real (realize p kem r)
          (.secret (.own a))).getD _), lafter rule xs), rStep rule (.game (.secret (.own a))) (lafter rule xs)) = _
      rw [st, if_pos ha, show reply (lafter rule xs).1 real (realize p kem r) (.secret (.own a)) =
        some (r.1.secret (.own a)) from if_pos ha]
      rfl

theorem collide_le (rep : Tree.Rep (LDraws p K Y Sd Cn L) (p.LCall K C L) (LCall.Reply Y Sd Cn EK))
    (𝒜 : p.LAdversary K Y Sd Cn EK C L α) : Tree.prob rep 𝒜 (fun _ z _ => ¬ Function.Injective z.2.1) ≤
      Fintype.card P * (Fintype.card P * (Fintype.card L : ℝ≥0∞)⁻¹) := by
  let E (y : P × P) (z : LDraws p K Y Sd Cn L) : Prop := y.1 ≠ y.2 ∧ z.2.1 y.1 = z.2.1 y.2
  have one : ∀ y, Tree.prob rep 𝒜 (fun _ z _ => E y z) ≤ (Fintype.card L : ℝ≥0∞)⁻¹ := fun y => by
    rw [Tree.prob_draws]
    by_cases n : y.1 = y.2
    · simp [E, n]
    have := Tree.card_meets_le (fun z : LDraws p K Y Sd Cn L => z.2.1 y.1)
      (fun z g => (z.1, Function.update z.2.1 y.1 g, z.2.2)) (fun _ _ => by simp) (fun _ => by simp)
      (fun _ _ _ => by simp) univ (fun _ _ _ => mem_univ _) (fun z => {z.2.1 y.2})
      (fun z _ g => by simp [Function.update_of_ne (Ne.symm n)]) 1 fun _ _ => (card_singleton _).le
    have l0 : (Fintype.card L : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have z0 : (Fintype.card (LDraws p K Y Sd Cn L) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [ENNReal.div_le_iff z0 (ENNReal.natCast_ne_top _), mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inl l0) (.inl (ENNReal.natCast_ne_top _))]
    refine le_trans ?_ (this.trans_eq (by simp))
    gcongr ?_ * _
    exact Nat.cast_le.2 (card_le_card fun z hz => mem_filter'.2 ⟨mem_univ _, mem_singleton.2 (mem_filter'.1 hz).2.2⟩)
  refine (Tree.prob_mono rep 𝒜 (E' := fun _ z _ => ∃ y ∈ (univ : Finset (P × P)), E y z) fun _ z _ h => ?_).trans
    ((Tree.prob_exists_le rep 𝒜 univ fun y _ z _ => E y z).trans
      ((sum_le_card_nsmul _ _ _ fun y _ => one y).trans_eq (by simp [mul_assoc])))
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
  exact ⟨(a, b), mem_univ _, n, e⟩

theorem spoilt_le (real : Bool) (𝒜 : p.LAdversary K Y Sd Cn EK C L α) (q : ℕ) (hq : 𝒜.Calls (· matches .hash _) q) :
    Tree.prob (simRep kem rule real) 𝒜 (fun _ z xs => Spoilt rule z xs) ≤
      (q + Fintype.card P) * (Fintype.card P * (Fintype.card L : ℝ≥0∞)⁻¹) := by
  set ε := (Fintype.card L : ℝ≥0∞)⁻¹
  let put (a : P) (z : LDraws p K Y Sd Cn L) (g : L) : LDraws p K Y Sd Cn L := (z.1, Function.update z.2.1 a g, z.2.2)
  have h1 := collide_le (simRep kem rule real) 𝒜
  have h2 := Tree.hits_le (simRep kem rule real) (fun z xs x => Finds rule z xs x) (fun _ _ => False) (fun _ => 0)
    (· matches .hash _) (Fintype.card P * ε) (fun xs x A hA => ?_) (fun _ _ _ => by simp) 𝒜 q hq
  · refine (Tree.prob_or_le _ 𝒜 _ _).trans ((add_le_add h1 ((Tree.prob_mono _ 𝒜 fun _ z xs h => .inr h).trans
      h2)).trans_eq (by ring))
  · simp only [zero_mul, add_zero, zero_add]
    cases x with
    | hash l =>
      have one : ∀ a, (#{z ∈ A | a ∉ (lafter rule xs).1.corrupt ∧ l = z.2.1 a} : ℝ≥0∞) ≤ ε * #A := fun a => by
        by_cases ha : a ∈ (lafter rule xs).1.corrupt
        · simp [ha]
        refine le_of_eq_of_le (by congr 2; ext; simp [ha]) (Hide.card_eq_le (fun z : LDraws p K Y Sd Cn L => z.2.1 a)
          (put a) (fun _ _ => by simp [put]) (fun _ => by simp [put]) (fun _ _ _ => by simp [put]) A
          (fun z hz g => hA z hz _ fun y ys hs => ?_) l)
        have out : ∀ b ∈ (lafter rule ys).1.corrupt, Function.update z.2.1 a g b = z.2.1 b := fun b hb =>
          Function.update_of_ne (fun e : b = a => ha (corrupt_grows rule ((List.suffix_cons y ys).trans hs) (e ▸ hb))) _ _
        cases y with
        | real => rfl
        | hash l' => simp only [simRep, put, owner_congr out]
        | longTerm b =>
          simp only [simRep, put]
          split_ifs with hb
          · rw [out b hb]
          · rfl
      show _ ≤ ((1 : ℕ) : ℝ≥0∞) * _ * _
      rw [Nat.cast_one, one_mul, mul_assoc, ← card_univ, ← nsmul_eq_mul]
      refine le_trans ?_ (sum_le_card_nsmul _ _ _ fun a _ => one a)
      rw [← Nat.cast_sum, Nat.cast_le]
      refine (card_le_card fun z hz => ?_).trans card_biUnion_le
      obtain ⟨hz, a, h3, h4⟩ := mem_filter.1 hz
      exact mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨hz, h3, h4.symm⟩⟩
    | _ => exact le_of_eq_of_le (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz =>
        (mem_filter'.1 hz).2))) zero_le

theorem carries : p.Carries K Y L kem := fun α rule real 𝒜 q E hq => by
  rw [fresh_eq, lPlay, Tree.chance_eq (lStep rule) ({}, fun _ => none) (fun z σ x => lReply kem real z σ x) 𝒜
    fun a z σ => E a (derive z.1 z.2) σ]
  refine (Tree.close_until (Function.Involutive.toPerm trade trade_trade') _ (simRep kem rule real) (Spoilt rule)
    (fun z x xs => Or.imp_right fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons x xs), b⟩)
    (fun z xs x hb => ?_) _ _ (fun a z xs hb => ?_) 𝒜).trans ?_
  · have hi : Function.Injective z.2.1 := by_contra fun n => hb (.inl fun i => n (trade_sec z ▸ i))
    have hf : ¬ Finds rule (trade z) xs x := fun a => hb (.inr ⟨x, xs, List.suffix_rfl, a⟩)
    show lReply kem real z (lafter rule (x :: xs)) x = simRep kem rule real (trade z) xs x
    cases x with
    | real y => simp only [simRep, trade, hi, if_true]; rfl
    | longTerm a => simp only [simRep, trade_sec]; rfl
    | hash l =>
      simp only [Finds, trade_sec] at hf
      simp only [simRep, lReply, trade_sec]
      cases h : owner (lafter rule xs).1.corrupt z.2.1 l with
      | none =>
        simp only [trade, hi, if_true]
        rw [dif_neg]
        rintro ⟨a, e⟩
        by_cases ha : a ∈ (lafter rule xs).1.corrupt
        exacts [owner_none h a ha e, hf ⟨a, ha, e⟩]
      | some a => simp only [trade, hi, if_true, derive, (owner_some h).2]
  · have hi : Function.Injective z.2.1 := by_contra fun n => hb (.inl fun i => n (trade_sec z ▸ i))
    show E a (derive z.1 z.2) _ ↔ E a (trade z).1 _
    simp only [trade, hi, if_true]
  · have l0 : (Fintype.card L : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine (ENNReal.toReal_mono (by finiteness) (spoilt_le kem rule real 𝒜 q hq)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]
    simp [lasting, div_eq_mul_inv, mul_assoc]

theorem toFresh_calls (o : p.RCall K C → Bool) (h1 : ∀ a, o (.kemSeed a) = false)
    (h2 : ∀ n, o (.game (.secret n)) = false) {𝒜 : p.LAdversary K Y Sd Cn EK C L α} {n : ℕ}
    (hn : 𝒜.Calls (p.onReal o) n) : (toFresh rule 𝒜).Calls o n := by
  unfold toFresh
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun x σ => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  rw [one_mul]
  cases x with
  | real y => exact (Prog.Calls.call _).map
  | longTerm => exact Prog.Calls.pure _ _
  | hash l =>
    dsimp only
    cases owner σ.1.corrupt e.1 l with
    | none => exact Prog.Calls.pure _ _
    | some a =>
      exact Prog.Calls.bind_le (Prog.Calls.call_zero (h1 a) 0) (fun _ => Prog.Calls.bind
        (Prog.Calls.call_zero (h2 _) 0) fun _ => Prog.Calls.pure _ 0) (by omega)
end Seed.Setup.Caps

namespace Seed.Setup
open Caps Common
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K) (L : Type)
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype L] [Nonempty L]

theorem lClaim : p.LClaim K Y L kem := by
  refine ⟨carries kem, fun N ε => ⟨fun hp rule real 𝒜 n q hn hq => ?_, fun hp 𝒜 n m q hn hm hq => ?_⟩⟩
  · have a := abs_le.1 (carries kem _ rule real 𝒜 q (fun _ r σ => OtherValue σ.1 (realize p kem r)) hq)
    have b := rUnique kem N ε hp rule real (toFresh rule 𝒜) n
      ((toFresh_calls rule _ (fun _ => rfl) (fun _ => rfl) hn).of_le fun x => by
        cases x with
        | game y => cases y <;> exact id
        | _ => exact id)
    linarith [a.2]
  · have a := abs_le.1 (carries kem _ Safe true 𝒜 q (fun b _ _ => b = true) hq)
    have b := abs_le.1 (carries kem _ Safe false 𝒜 q (fun b _ _ => b = true) hq)
    have c := abs_le.1 (rHidden kem N ε hp (toFresh Safe 𝒜) n m
      ((toFresh_calls Safe _ (fun _ => rfl) (fun _ => rfl) hn).of_le fun x => by
        cases x with
        | game y => cases y <;> exact id
        | _ => exact id)
      ((toFresh_calls Safe _ (fun _ => rfl) (fun _ => rfl) hm).of_le fun x => by
        cases x with
        | game y => cases y <;> exact id
        | _ => exact id))
    exact abs_le.2 ⟨by linarith [a.1, b.2, c.1], by linarith [a.2, b.1, c.2]⟩
end Seed.Setup
