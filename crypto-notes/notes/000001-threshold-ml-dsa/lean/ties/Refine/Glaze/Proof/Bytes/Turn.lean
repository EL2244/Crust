import Refine.Glaze.Proof.Bytes.Cells
import Refine.Glaze.Proof.Bytes.TurnWords
/-! # The toss -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open scoped ENNReal
open Common (each unif)
open Finset
variable {Y : Setup} {α β : Type}

theorem Law.measurable {S : Sampler α} {p} (h : Law S p) (i a) : MeasurableSet (gives S i a) := by
  rw [gives_eq]; exact .iUnion fun j => (atom_dep h.near _ _).measurable
theorem Law.ends [Countable α] {S : Sampler α} {p} (h : Law S p) (i) : ∀ᵐ f ∂flows, ∃ y, S f i = some y := by
  have : flows (⋃ a, gives S i a) = 1 := by
    rw [measure_iUnion (f := gives S i) (fun a b n => Set.disjoint_left.2 fun f ⟨_, x⟩ ⟨_, y⟩ => n (Prod.mk.inj (Option.some.inj (x.symm.trans y))).1)
      (h.measurable i)]
    simp only [h.mass, PMF.tsum_coe]
  have z := (prob_compl_eq_zero_iff (.iUnion (h.measurable i))).2 this
  exact (measure_eq_zero_iff_ae_notMem.1 z).mono fun f c => by
    obtain ⟨a, j, e⟩ := Set.mem_iUnion.1 (not_not.1 c); exact ⟨_, e⟩
theorem three_mass {x y z : Spot} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) {A B C : Set Flow} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (mC : MeasurableSet C) : streams {h | h x ∈ A ∧ h y ∈ B ∧ h z ∈ C} = flows A * flows B * flows C := by
  let t (s : Spot) : Set Flow := if s = x then A else if s = y then B else C
  have : {h : Spot → Flow | h x ∈ A ∧ h y ∈ B ∧ h z ∈ C} = (({x, y, z} : Finset Spot) : Set Spot).pi t := by
    ext h; simp [t, a.symm, b.symm, c.symm]
  rw [this, streams, Measure.infinitePi_pi _ fun s _ => by unfold t; split_ifs <;> assumption, prod_insert (by simp [a, b]),
    prod_insert (by simp [c]), prod_singleton]
  simp only [t, if_true, if_neg a.symm, if_neg b.symm, if_neg c.symm, mul_assoc]
theorem bind_at {p : PMF α} {k : α → PMF β} {x} (a : α) (h : ∀ b ≠ a, k b x = 0) : p.bind k x = p a * k a x := by
  rw [PMF.bind_apply]
  exact tsum_eq_single a fun b n => by rw [h b n, mul_zero]
theorem twist_apply (v : Twist .spec) : Rotation.spec.twist v = Rotation.spec.law v.word *
    (unif (Fin 257 → Fin 257 → Fin (2 ^ 26)) v.coins * (unif (ZMod 32) v.shift * unif (ZMod 32) v.shift')) := by
  have z {γ : Type} (p : PMF γ) (k : γ → PMF (Twist .spec)) (h : ∀ b, k b v = 0) : p.bind k v = 0 := by simp [PMF.bind_apply, h]
  have n {u : Twist .spec} (h : v ≠ u) : PMF.pure u v = 0 := PMF.pure_apply_of_ne _ _ h
  show (Rotation.spec.law.bind fun a => (unif _).bind fun b => (unif _).bind fun c => (unif _).bind fun d => PMF.pure (⟨a, b, c, d⟩ : Twist .spec)) v = _
  rw [bind_at v.word fun _ e => z _ _ fun _ => z _ _ fun _ => z _ _ fun _ => n fun c => e (by rw [c]),
    bind_at v.coins fun _ e => z _ _ fun _ => z _ _ fun _ => n fun c => e (by rw [c]),
    bind_at v.shift fun _ e => z _ _ fun _ => n fun c => e (by rw [c]), bind_at v.shift' fun _ e => n fun c => e (by rw [c]),
    PMF.pure_apply_self, mul_one]

/-! ## Shifts and coins -/
def shiftsAt (f : Flow) (i : ℕ) : Option ((ZMod 32 × ZMod 32) × ℕ) := some (((number (read f i 8) : ℕ), (number (read f (i + 8) 8) : ℕ)), i + 8 + 8)
theorem law_shifts : Law shiftsAt ((unif (ZMod 32)).bind fun a => (unif (ZMod 32)).map (a, ·)) := law_index.both law_index
theorem shifts_mass (a b : ZMod 32) : flows (gives shiftsAt 0 (a, b)) = unif (ZMod 32) a * unif (ZMod 32) b := by
  rw [law_shifts.mass, bind_at a fun c n => by
    rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun d => if_neg fun e => n (Prod.mk.inj e).1.symm, PMF.map_apply]
  exact congrArg _ ((tsum_eq_single b fun d n => if_neg fun e => n (Prod.mk.inj e).2.symm).trans (if_pos rfl))
theorem shifts_iff (f : Flow) (a b : ZMod 32) : (a.val, b.val) = (number (read f 0 8) % 32, number (read f 8 8) % 32) ↔ f ∈ gives shiftsAt 0 (a, b) := by
  refine ⟨fun e => ⟨0 + 8 + 8, ?_⟩, fun ⟨_, e⟩ => ?_⟩
  · obtain ⟨x, y⟩ := Prod.mk.inj e
    rw [← ZMod.val_natCast] at x y
    rw [ZMod.val_injective _ x, ZMod.val_injective _ y]; rfl
  · obtain ⟨x, y⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).1
    rw [← x, ← y, ZMod.val_natCast, ZMod.val_natCast]
def coinAt (f : Flow) (i : ℕ) : Fin (2 ^ 26) := Fin.ofNat _ (number (read f i 4))
theorem law_coin : Law (fun f i => some (coinAt f i, i + 4)) (unif (Fin (2 ^ 26))) := by
  refine ((Law.bytes 4).map fun b => Fin.ofNat (2 ^ 26) (number b)).congr (fun _ _ => rfl) (Eq.symm ?_)
  have n (x : Fin (2 ^ 26) × Fin 64) : number (le 4 (x.1.val + 2 ^ 26 * x.2)) = x.1.val + 2 ^ 26 * x.2 :=
    number_word (by have := x.1.isLt; have := x.2.isLt; omega)
  have m (x : Fin (2 ^ 26) × Fin 64) : Fin.ofNat (2 ^ 26) (x.1.val + 2 ^ 26 * x.2) = x.1 := Fin.ext (by
    have := x.1.isLt; rw [Fin.val_ofNat]; omega)
  rw [bytes_word (fun x : Fin (2 ^ 26) × Fin 64 => le 4 (x.1.val + 2 ^ 26 * x.2))
    (fun b => (Fin.ofNat _ (number b), Fin.ofNat _ (number b / 2 ^ 26))) (fun x => ?_) (fun _ => by simp [le])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num), PMF.map_comp,
    ← Common.Ladder.unif_fst (α := Fin (2 ^ 26)) (β := Fin 64)]
  · exact congrArg (PMF.map · _) (funext fun x => by simp only [Function.comp, n, m])
  · rw [n, m, show (x.1.val + 2 ^ 26 * x.2) / 2 ^ 26 = x.2 by have := x.1.isLt; omega, Fin.ofNat_val_eq_self]
theorem draws_coin (f : Flow) : ∀ n, draws (fun i => some (coinAt f i, i + 4)) n 0 = some (List.ofFn fun m : Fin n => coinAt f (4 * m.val), 4 * n)
  | 0 => rfl
  | n + 1 => by rw [draws, draws_coin f n, List.ofFn_succ_last]; rfl
def coinList {a : ℕ} (c : Fin a → Fin a → Fin (2 ^ 26)) : List (Fin (2 ^ 26)) := List.ofFn fun m : Fin (a * a) => c m.divNat m.modNat
theorem coins_mass {a : ℕ} (c : Fin a → Fin a → Fin (2 ^ 26)) :
    flows (gives (fun f i => draws (fun i => some (coinAt f i, i + 4)) (a * a) i) 0 (coinList c)) = unif (Fin a → Fin a → Fin (2 ^ 26)) c := by
  rw [(law_coin.many _).mass, coinList, ofFn_apply, Common.each_apply]
  simp only [PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, ENNReal.inv_pow, mul_assoc]
theorem coins_iff {a : ℕ} (f : Flow) (c : Fin a → Fin a → Fin (2 ^ 26)) : (∀ r s, (c r s).val = number (read f (4 * (r.val * a + s.val)) 4) % 2 ^ 26) ↔
    f ∈ gives (fun f i => draws (fun i => some (coinAt f i, i + 4)) (a * a) i) 0 (coinList c) := by
  refine ⟨fun e => ⟨_, (draws_coin f _).trans (congrArg (fun l => some (List.ofFn l, _)) (funext fun m => Fin.ext ?_))⟩, fun ⟨_, e⟩ r s => ?_⟩
  · rw [e, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod']; rfl
  · have := congrFun (List.ofFn_injective (Prod.mk.inj (Option.some.inj ((draws_coin f _).symm.trans e))).1) (finProdFinEquiv (r, s))
    have k : ((finProdFinEquiv (r, s) : Fin (a * a)).divNat, (finProdFinEquiv (r, s) : Fin (a * a)).modNat) = (r, s) := finProdFinEquiv.symm_apply_apply _
    rw [(Prod.mk.inj k).1, (Prod.mk.inj k).2] at this
    rw [← this, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm a]; rfl

/-! ## The cell -/
def wordList (ω : Fin 257 → Fin 129 → Spec.Words) : List (List Spec.Words) := .ofFn fun t => pairsAt t (ω t)
theorem twisted_iff (a b c : Flow) (v : Twist .spec) : Twisted a b c v ↔ a ∈ gives shiftsAt 0 (v.shift, v.shift') ∧
    b ∈ gives turnWords 0 (wordList v.word) ∧ c ∈ gives (fun f i => draws (fun i => some (coinAt f i, i + 4)) (257 * 257) i) 0 (coinList v.coins) :=
  and_congr (shifts_iff ..) (and_congr .rfl (coins_iff ..))
theorem words_mass (ω : Fin 257 → Fin 129 → Spec.Words) : Rotation.spec.law ω = flows (gives turnWords 0 (wordList ω)) * ∏ t, unreadMass t (unread t (ω t)) := by
  unfold wordList
  rw [law_turn.mass, ofFn_apply, Common.each_apply, ← prod_mul_distrib]
  exact (Common.indep_apply _ _).trans (prod_congr rfl fun t _ => kept_apply t _)
theorem pairs_get (t : Fin 257) (w) (n : Fin 129) (h : n.val < (257 - t.val + 1) / 2) : (pairsAt t w)[n.val]! = w n := by
  rw [getElem!_pos _ _ (by rwa [pairsAt_length])]
  simp only [pairsAt, List.getElem_take, List.getElem_ofFn]
theorem filled_pairs (t : Fin 257) (l : List Spec.Words) (w : Fin 129 → Spec.Words) (h : l.length = (257 - t.val + 1) / 2) :
    l = (List.ofFn fun m : Fin 129 => if m.val < (257 - t.val + 1) / 2 then l[m.val]! else w m).take ((257 - t.val + 1) / 2) := by
  refine List.ext_getElem (by rw [h]; exact (pairsAt_length t _).symm) fun j a _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [if_pos (h ▸ a), getElem!_pos]

theorem turn_cells (z : Y.Point) (h : spots z ≠ []) (n : Point.Turns z) : Nonempty (Cell z) := by
  obtain ⟨seed, i, k, rfl⟩ : ∃ seed i k, z = .inl (.inr (.inl (.inr (.tossOut seed i k)))) := by
    rcases z with (_ | (_ | z) | _) | _ <;> first | cases n | skip
    cases z <;> first | cases n | skip
    exact ⟨_, _, _, rfl⟩
  have hk : k < 2 ^ 64 := by by_contra c; exact h (by simp only [spots, if_neg c]; rfl)
  let parts := [str seed, eight i, eight k]
  let x : Spot := ("glaze/toss-out", Glaze.strings parts)
  let y : Spot := ("glaze/rotation", Glaze.strings parts)
  let u : Spot := ("glaze/rotation-round", Glaze.strings [parts.flatMap fun b => eight b.length ++ b])
  have sp : spots (Y := Y) (.inl (.inr (.inl (.inr (.tossOut seed i k))))) = [x, y, u] := by simp only [spots, if_pos hk]; rfl
  have ex (h : Spot → Flow) (v : Twist .spec) : Exact (Y := Y) h (.inl (.inr (.inl (.inr (.tossOut seed i k))))) v ↔ Twisted (h x) (h y) (h u) v := by
    simp only [Exact, sp]; rfl
  have ne {a b : String} {p q : Bytes} (d : a ≠ b) : (a, p) ≠ (b, q) := fun e => d (Prod.mk.inj e).1
  refine Cell.of _ rfl (fun v : Twist .spec => fun t => unread t (v.word t)) (fun r => ∏ t, unreadMass t (r t)) (fun h h' v e => ?_) (fun v => ?_)
    (fun h v v' a b e => ?_) ?_ (fun v => ?_) (fun h v a X B => ?_) fun _ _ ⟨_, _, c⟩ => nomatch c
  · rw [ex, ex, e x (by simp [sp]), e y (by simp [sp]), e u (by simp [sp])]; exact id
  · simp only [ex, twisted_iff, Set.setOf_and]
    exact (measurable_pi_apply x (law_shifts.measurable ..)).inter ((measurable_pi_apply y (law_turn.measurable ..)).inter
      (measurable_pi_apply u ((law_coin.many _).measurable ..)))
  · obtain ⟨a1, ⟨_, a2⟩, a3⟩ := (ex h v).1 a
    obtain ⟨b1, ⟨_, b2⟩, b3⟩ := (ex h v').1 b
    obtain ⟨s1, s2⟩ := Prod.mk.inj (a1.trans b1.symm)
    have w := List.ofFn_injective (Prod.mk.inj (Option.some.inj (a2.symm.trans b2))).1
    obtain ⟨ω, c, s, s'⟩ := v
    obtain ⟨ω', c', d, d'⟩ := v'
    obtain rfl : s = d := ZMod.val_injective _ s1
    obtain rfl : s' = d' := ZMod.val_injective _ s2
    obtain rfl : c = c' := funext fun p => funext fun q => Fin.ext ((a3 p q).trans (b3 p q).symm)
    obtain rfl : ω = ω' := funext fun t => funext fun m => by
      by_cases l : m.val < (257 - t.val + 1) / 2
      · rw [← pairs_get t (ω t) m l, ← pairs_get t (ω' t) m l]; exact congrArg (·[m.val]!) (congrFun w t)
      · have := congrFun (congrFun e t) m
        simpa only [unread, if_neg l] using this
    rfl
  · have := law_turn.ends 0
    rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) y] at this
    refine (ae_of_ae_map (measurable_pi_apply y).aemeasurable this).mono fun h ⟨q, e⟩ w => ?_
    obtain ⟨l, m, el⟩ := (PMF.mem_support_map_iff _ _ _).1 (law_turn.pos e)
    have len (t : Fin 257) : (l t).length = (257 - t.val + 1) / 2 := by
      rw [PMF.mem_support_iff, Common.each_apply, prod_ne_zero_iff] at m
      have := m t (mem_univ _)
      rw [Common.given_apply (test := Long t) (Common.event_ne_zero_iff.2 (let ⟨a, p, q⟩ := some_long' t; ⟨a, q, p⟩))] at this
      have : readLaw t (l t) ≠ 0 := fun z => this (by rw [z, ite_self, zero_mul])
      obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
      rw [← e, List.length_ofFn]
    refine ⟨⟨fun t m => if m.val < (257 - t.val + 1) / 2 then (l t)[m.val]! else w.word t m,
      fun p q => coinAt (h u) (4 * (p.val * 257 + q.val)), (number (read (h x) 0 8) : ℕ), (number (read (h x) 8 8) : ℕ)⟩,
      (ex h _).2 ⟨by simp only [ZMod.val_natCast], ⟨q.2, ?_⟩, fun _ _ => rfl⟩, funext fun t => funext fun m => ?_⟩
    · obtain ⟨q, j⟩ := q
      dsimp only at el ⊢
      rw [e, ← el]
      simp only [← filled_pairs _ _ _ (len _)]
    · simp only [unread]
      split <;> rfl
  · simp only [ex, twisted_iff]
    rw [three_mass (ne (by decide)) (ne (by decide)) (ne (by decide)) (law_shifts.measurable ..) (law_turn.measurable ..) ((law_coin.many _).measurable ..),
      shifts_mass, coins_mass]
    refine (twist_apply v).trans ?_
    rw [show Rotation.spec.law v.word = _ from words_mass v.word]; ring
  · obtain ⟨a1, ⟨j, a2⟩, a3⟩ := (ex h v).1 a
    obtain ⟨r, m, t, l, g⟩ := expand_words (H := (X.over h).H) a2
    exact fun _ => ⟨a1, r, m, t, matrix_coins t l (by rw [g]; exact a3)⟩

end Refine.Glaze.Play
