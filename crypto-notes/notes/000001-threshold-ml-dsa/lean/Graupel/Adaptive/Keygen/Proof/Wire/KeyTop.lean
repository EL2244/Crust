import Graupel.Adaptive.Keygen.Proof.Wire.KeyLaws
import Graupel.Adaptive.Keygen.Proof.Wire.Join
import Graupel.Keygen.Links.Proof.Switches
import Graupel.Keygen.Links.Proof.Planted
import Common.Channels.Proof.Running
/-! # Real messages under keys: guessed keys, keys that meet and collisions of the hash -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Seat Order Lines Coins CoinInput Use)
open Graupel.Keygen.Links.Tables (Clash)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {K : Keys}

/-! ## Two cells at one point of the oracle -/
theorem hashed_eq {x x' : Keygen.Links.Input Λ.Name Λ.Hist} {n n'} (e : Λ.hashed x = Λ.hashed x')
    (no : ∀ d d', Reads d (.inl (n, x)) → Reads d' (.inl (n', x')) → Λ.digest d = Λ.digest d' → d = d') : x = x' := by
  obtain ⟨i, j, u⟩ := x
  obtain ⟨i', j', u'⟩ := x'
  simp only [Tools.hashed, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, e⟩ := e
  cases u <;> cases u' <;> simp only [reduceCtorEq, Use.pad.injEq, Use.tag.injEq, Use.point.injEq, Use.encrypt.injEq, Use.stored.injEq] at e
  · rw [e.1, no _ _ rfl rfl e.2]
  · rw [e.1, no _ _ rfl rfl e.2]
  · rw [no _ _ (.inl rfl) (.inl rfl) e.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.1)).1]
  · rw [no _ _ (.inl rfl) (.inl rfl) e.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.1)).1]
  · rw [(Prod.mk.inj (no (_, []) (_, []) rfl rfl e)).1]
theorem label_eq {d d' : (tools Λ).Drawn Λ.Hist} (e : (label d).2 = (label d').2)
    (no : ∀ a a', Reads a (.inr d) → Reads a' (.inr d') → Λ.digest a = Λ.digest a' → a = a') : d = d' := by
  cases d <;> cases d' <;> simp only [label, Prod.mk.injEq, reduceCtorEq, and_false, and_true, true_and, CoinInput.errorKey.injEq,
    CoinInput.opening.injEq, CoinInput.coinKey.injEq] at e
  · rw [e.1, (Prod.mk.inj (no (_, []) (_, []) rfl rfl e.2)).1]
  · rw [e.1, no _ _ (.inl rfl) (.inl rfl) e.2.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.2.1)).1]
  · rw [e.1, no _ _ (.inl rfl) (.inl rfl) e.2.2.1, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.2.1)).1, e.2.2.2]
  · rw [e.1, no _ _ rfl rfl e.2.1, e.2.2]
abbrev Kept (Λ : Tools) := Tab (Two (Wire.Cell.Ans (tools Λ)) fun _ : Own => Coins)
def Met (t : Kept Λ) (d : Λ.Hist) : Prop := ∃ z, t (.inl (.inr (.inr z))) ≠ none ∧ Reads d z
def Collides (t : Kept Λ) : Prop := ∃ p : Λ.Hist × Λ.Hist, Met t p.1 ∧ Met t p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2
def Meets (K : Keys) : Prop := ∃ p, K.1 p false = K.1 p true
theorem clash_cases {t : Kept Λ} (e : Clash (spot K) t) : Meets K ∨ ¬ (∀ z, t z ≠ none → Neat K z) ∨ Collides t := by
  by_contra no
  obtain ⟨apart, neat, fresh⟩ : ¬ Meets K ∧ (∀ z, t z ≠ none → Neat K z) ∧ ¬ Collides t := by tauto
  obtain ⟨x, x', m, m', ne, e⟩ := e
  have same {z z'} (a : t (.inl (.inr (.inr z))) ≠ none) (b : t (.inl (.inr (.inr z'))) ≠ none) (d d') (r : Reads d z) (r' : Reads d' z')
      (q : Λ.digest d = Λ.digest d') : d = d' := by_contra fun n => fresh ⟨(d, d'), ⟨z, a, r⟩, ⟨z', b, r'⟩, n, q⟩
  have own {d : (tools Λ).Drawn Λ.Hist} {u} (a : t (.inr u) ≠ none) (q : ownSpot K d = u) : False := neat _ a (by subst q; exact congrArg (K.2 _) (kind_label d))
  rcases x with (z | y | ⟨⟨n, a, b⟩, x⟩ | d) | u <;> rcases x' with (z' | y' | ⟨⟨n', a', b'⟩, x'⟩ | d') | u' <;>
    simp only [spot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · exact ne (by rw [e])
  · exact ne (by rw [e])
  · obtain rfl := hashed_eq (congrArg Prod.snd e) (same m m')
    have k : n.elim (K.1 (pairOf x)) id = n'.elim (K.1 (pairOf x)) id := congrArg Prod.fst e
    rcases neat _ m with ⟨l, p⟩ | ⟨k₁, rfl, p, q⟩ <;> rcases neat _ m' with ⟨l', p'⟩ | ⟨k₂, rfl, p', q'⟩
    · obtain ⟨v, rfl⟩ := Sum.isLeft_iff.1 l
      obtain ⟨v', rfl⟩ := Sum.isLeft_iff.1 l'
      cases p.trans p'.symm
      have k : K.1 (pairOf x) v = K.1 (pairOf x) v' := k
      cases v <;> cases v'
      exacts [ne rfl, apart ⟨_, k⟩, apart ⟨_, k.symm⟩, ne rfl]
    · obtain ⟨v, rfl⟩ := Sum.isLeft_iff.1 l
      exact q' v k
    · obtain ⟨v, rfl⟩ := Sum.isLeft_iff.1 l'
      exact q v k.symm
    · cases p.trans p'.symm
      cases (show k₁ = k₂ from k)
      exact ne rfl
  · exact ne (by rw [label_eq (d := d) (d' := d') (Prod.mk.inj e).2 (same m m')])
  · exact own m' e
  · exact own m e.symm
  · exact ne (by rw [e])

/-! ## Hidden keys -/
def mix (C : Finset Party) (K K' : Keys) : Keys :=
  (fun p => if p.1 ∈ C ∨ p.2 ∈ C then K.1 p else K'.1 p, fun i => if i ∈ C then K.2 i else K'.2 i)
theorem mix_mix (C : Finset Party) (K K' : Keys) : mix C (mix C K K') (mix C K' K) = K := by
  refine Prod.ext (funext fun p => ?_) (funext fun i => ?_) <;> simp only [mix] <;> split_ifs <;> rfl
theorem remix (C : Finset Party) (φ : Keys → ℝ≥0∞) : mean (unif Keys) φ = mean (unif Keys) fun K => mean (unif Keys) fun K' => φ (mix C K K') := by
  let f (y : Keys × Keys) : Keys × Keys := (mix C y.1 y.2, mix C y.2 y.1)
  have inv : Involutive f := fun y => Prod.ext (mix_mix C y.1 y.2) (mix_mix C y.2 y.1)
  exact (mean_congr _ fun K _ => (mean_const _ _).symm).trans ((mean_unif_prod fun y : Keys × Keys => φ y.1).symm.trans
    ((mean_unif_equiv inv.toPerm fun y => φ y.1).symm.trans (mean_unif_prod ..)))
theorem nested {C C' : Finset Party} (s : C ⊆ C') (K K' K'' : Keys) : mix C K (mix C' K' K'') = mix C' (mix C K K') K'' := by
  refine Prod.ext (funext fun p => ?_) (funext fun i => ?_) <;> simp only [mix] <;> split_ifs with a b <;>
    first | rfl | exact absurd (a.imp (@s _) (@s _)) b | exact absurd (s a) b
set_option exponentiation.threshold 600 in
theorem card_Digest : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 := by
  rw [show Fintype.card Digest = 256 ^ 64 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]
  norm_num
/-- One value of a uniform function. -/
theorem mean_at {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] {_ : Fintype (ι → β)} {_ : Nonempty (ι → β)} (i : ι) (φ : β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun f => φ (f i)) = mean (unif β) φ := by
  have := Keygen.Links.Plant.mean_again (W := fun _ : ι => β) i fun f => φ (f i)
  simp only [update_self, mean_const] at this
  convert this
theorem one_value {β : Type} [Fintype β] [Nonempty β] (y : β) : mean (unif β) (fun x => ind (x = y)) ≤ 1 / Fintype.card β := by
  simpa using mean_unif_set {y} 1 (by simp)
theorem rare (x : Call Λ T N F) (C : Finset Party) (K : Keys) :
    mean (unif Keys) (fun K' => ind (Hit (mix C K K') x C)) ≤ (isKeyed Λ T N F x).toNat * (2 / 2 ^ 256) := by
  cases x with
  | pair k y =>
    have step (K' : Keys) : Hit (T := T) (N := N) (F := F) (mix C K K') (.pair k y) C → ∃ b ∈ univ, K'.1 (pairOf y) b = k := fun ⟨n, b, e⟩ =>
      ⟨b, mem_univ _, (congrFun (if_neg n) b).symm.trans e⟩
    refine (mean_mono _ fun K' _ => ind_mono (step K')).trans ((mean_ind_exists_le ..).trans ?_)
    have one (b : Bool) : mean (unif Keys) (fun K' => ind (K'.1 (pairOf y) b = k)) ≤ 1 / 2 ^ 256 := by
      rw [mean_unif_prod]
      simp only [mean_const]
      rw [mean_at (pairOf y) fun f : Bool → Key => ind (f b = k), mean_at b fun f => ind (f = k), ← Keygen.Links.card_Key]
      exact one_value k
    refine (sum_le_sum fun b _ => one b).trans ?_
    simp [isKeyed, div_eq_mul_inv]
  | own k d =>
    have step (K' : Keys) : Hit (T := T) (N := N) (F := F) (mix C K K') (.own k d) C → K'.2 (label d).2.1 (label d).1 = k := fun ⟨n, e⟩ =>
      (congrFun (if_neg n) _).symm.trans e
    refine (mean_mono _ fun K' _ => ind_mono (step K')).trans ?_
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => ?_
    rw [mean_at (label d).2.1 fun f : Fin 4 → Digest => ind (f (label d).1 = k), mean_at (label d).1 fun f => ind (f = k)]
    refine (one_value k).trans ?_
    rw [card_Digest]
    simp only [isKeyed, Bool.toNat_true, Nat.cast_one, one_mul]
    exact ENNReal.div_le_div one_le_two (pow_le_pow_right₀ one_le_two (by norm_num))
  | _ => simp [Hit, ind_neg, mean_const]
theorem looks_mix (x : Call Λ T N F) (nf : ∀ j, x ≠ .fall j) (C : Finset Party) (K K' : Keys) : looks (mix C K K') x C = looks K x C := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | order i o =>
    have : proper (mix C K K') C i o = proper K C i o := by
      cases o with
      | reply => rfl
      | begin s past names keys =>
        have (j) (k : Key) : (if j ∉ C then Sum.inl false else if e : ∃ b, (mix C K K').1 (min i j, max i j) b = k then .inl e.choose
            else .inr k : Bool ⊕ Key) = if j ∉ C then .inl false else if e : ∃ b, K.1 (min i j, max i j) b = k then .inl e.choose else .inr k :=
          ite_congr rfl (fun _ => rfl) fun m => by
            rw [show (mix C K K').1 (min i j, max i j) = K.1 (min i j, max i j) from if_pos ((Plays.pair_mem i j).2 (.inr (not_not.1 m)))]
        simp only [proper, this]
    simp only [looks, passing]
    erw [this]
  | pair k y =>
    have : named (mix C K K') C k y = named K C k y := by
      by_cases m : (pairOf y).1 ∈ C ∨ (pairOf y).2 ∈ C
      · exact congrArg (fun f : Bool → Key => ((if e : ((pairOf y).1 ∈ C ∨ (pairOf y).2 ∈ C) ∧ ∃ b, f b = k then (Sum.inl e.2.choose, pairOf y)
          else (Sum.inr k, (pairOf y).2, (pairOf y).1), y) : (tools Λ).Paired Λ.Name Λ.Hist)) (if_pos m)
      · unfold named; rw [dif_neg fun e => m e.1, dif_neg fun e => m e.1]
    simp only [looks, passing]
    erw [this]
  | own k d =>
    have : ((label d).2.1 ∈ C ∧ (ownSpot (mix C K K') d).1 = k) ↔ (label d).2.1 ∈ C ∧ (ownSpot K d).1 = k :=
      and_congr_right fun m => by rw [show (ownSpot (mix C K K') d).1 = (ownSpot K d).1 from congrFun (if_pos m) _]
    simp only [looks, passing, this]
  | _ => rfl
theorem looks_still (x : Call Λ T N F) (nf : ∀ j, x ≠ .fall j) (C : Finset Party) : Keeps (fun _ => True) (·.2 = C) (looks K x C) := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | _ => exact (keeps_all _).map fun _ _ => rfl
variable (loads) in
abbrev host (K : Keys) := Common.under (ro (joint Λ)) (layered (T := T) (N := N) (F := F) loads (looks K))
theorem hits_small {A : Adversary Λ T N F} {qF : ℕ} (u : Law.Calls (isKeyed Λ T N F) A qF) (s) :
    mean (unif Keys) (fun K => hits (host loads) (fun K x u => Hit K x u.1.1) K A s) ≤ qF * (2 / 2 ^ 256) := by
  rw [remix s.1.1]
  refine mean_le _ fun K _ => hits_le (μ := unif Keys) (H := host loads) (hit := fun K x u => Hit K x u.1.1) (mix := fun u => mix u.1.1)
    (fun u => remix u.1.1) (fun x u => rare x u.1.1) ?_ u s K
  rintro x ⟨⟨C, s⟩, t⟩
  by_cases nf : ∃ j, x = .fall j
  · obtain ⟨j, rfl⟩ := nf
    refine ⟨_, fun _ => lawWith (ro (joint Λ)) (up Λ (Wire.answer (tools Λ) T N loads F (.inl (.fall j)) s)) t,
      fun b => ((if b.1.1.isSome then insert j C else C, b.1.2), b.2), fun K b => b.1.1.map (·, held K j), fun K => ?_, fun _ _ => rfl, ?_, ?_⟩
    · simp only [host, Common.under, layered, looks, passing, serve_map, lawWith_map, PMF.map_comp]
      erw [serve_wire]
      refine congrArg (PMF.map · _) (funext ?_)
      rintro ⟨⟨_ | y, s'⟩, t'⟩ <;> rfl
    · rintro ⟨⟨_ | y, s'⟩, t'⟩ K K'
      · rfl
      refine congrArg (fun z => some (y, z)) (Prod.ext (funext fun i => if_pos ?_) (if_pos (mem_insert_self ..)))
      exact (Plays.pair_mem i j).2 (.inr (mem_insert_self ..))
    · intro K b _ K' K''
      refine nested ?_ ..
      dsimp only
      split_ifs
      exacts [subset_insert .., Subset.rfl]
  · have nf (j) : x ≠ .fall j := fun e => nf ⟨j, e⟩
    refine ⟨_, fun K => host loads K x ((C, s), t), Prod.snd, fun _ => Prod.fst, fun K => (PMF.map_id _).symm, fun K K' => ?_,
      fun _ _ _ => rfl, fun K b hb K' K'' => nested ?_ ..⟩
    · simp only [host, Common.under, layered, looks_mix x nf]
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      have := (((looks_still (K := K) x nf C).serve (G' := fun _ => True) (I := fun _ => True) (g := beside Λ T N loads F)
        (fun _ _ _ _ => keeps_all _) (s := s) trivial).map (P'' := fun r => r.2.1 = C) fun _ e => e.1).mem y hy
      exact this.ge
variable (A : Adversary Λ T N F)
theorem untidy_le : mean (run loads c K A) (fun r => ind ¬ ∀ z, r.2 z ≠ none → Neat K z) ≤
    hits (host loads) (fun K x u => Hit K x u.1.1) K A ((∅, start Λ T N F), fun _ => none) := by
  let I (u : (Finset Party × Wire.Stage (tools Λ) T N F) × Kept Λ) := Tidy K u.1.1 u.1.2 ∧ ∀ z, u.2 z ≠ none → Neat K z
  refine le_trans ?_ (broken_le (I := I) (fun x u ⟨t, n⟩ no r hr => ?_) A ⟨tidy_start, fun _ m => absurd rfl m⟩)
  · rw [run, looking_eq, played_eq, mean_lawWith_seq, mean_lawWith_serve]
    refine mean_mono _ fun r _ => mean_le _ fun y hy => ind_mono fun bad good => bad ?_
    exact ((keeps_up (P := fun _ => True) ((keeps_ask (Hop.leaves_true _)).map fun _ _ => trivial)).table good.2 y hy).2
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := keeps_looks (loads := loads) x t
    simp only [no, false_or] at this
    exact this.table n y hy
theorem meets_le : mean (unif Keys) (fun K => ind (Meets K)) ≤ 2 ^ 14 / 2 ^ 256 := by
  have all (K : Keys) : Meets K → ∃ p ∈ (univ : Finset (Party × Party)), K.1 p false = K.1 p true := fun e => by simpa only [mem_univ, true_and, Meets] using e
  refine (mean_mono _ fun K _ => ind_mono (all K)).trans <| (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (1 / 2 ^ 256) fun p _ => ?_).trans (by simp [div_eq_mul_inv]; norm_num))
  rw [mean_unif_prod]
  simp only [mean_const]
  rw [mean_at p fun f : Bool → Key => ind (f false = f true), ← Keygen.Links.card_Key]
  have := Keygen.Links.Plant.mean_again (W := fun _ : Bool => Key) false fun f => ind (f false = f true)
  simp only [update_self, ne_eq, Bool.true_eq_false, not_false_eq_true, update_of_ne] at this
  refine le_of_eq_of_le (by convert this) ((mean_comm ..).trans_le (mean_le _ fun f _ => one_value _))
theorem collides_le : mean (unif Keys) (fun K => mean (run loads c K A) fun r => ind (Collides r.2)) ≤
    .ofReal (Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (Λ.hash y)) (toHash Λ T N loads F c A)) := by
  rw [Common.collision, Env.ofReal_pr, Env.law_true]
  refine le_of_le_of_eq ?_ (mean_pure ..).symm
  refine le_of_le_of_eq ?_ (Channels.mean_lawWith_draw (unif Keys) _ _ _).symm
  refine mean_mono _ fun K _ => le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  refine le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  refine le_of_le_of_eq ?_ (Channels.mean_lawWith_ret ..).symm
  refine le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  erw [kept_eq, mean_map]
  refine mean_mono _ fun r _ => le_of_le_of_eq ?_ (mean_pure ..).symm
  refine le_of_le_of_eq ?_ (mean_pure ..).symm
  refine ind_mono fun ex => ?_
  have key (y) (e : y = Channels.parting Λ.hash ex.choose.1.1 ex.choose.2.1 ex.choose.1.2 ex.choose.2.2) :
      y.1 ≠ y.2 ∧ Λ.hash y.1 = Λ.hash y.2 := e ▸ Channels.parting_clash Λ.hash _ _ _ _ ex.choose_spec.2.2.1 ex.choose_spec.2.2.2
  exact key (if e : Collides r.2 then Channels.parting Λ.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2
    else (.inl default, .inl default)) (dif_pos ex)

/-! ## The claims -/
omit A in
theorem hides : Hides := fun Λ T N loads E F c A qH q qF M u => by
  have col : 0 ≤ Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (Λ.hash y)) (toHash Λ T N loads F c A) := Env.pr_nonneg ..
  have wire : 0 ≤ Wire.forge (tools Λ) T N loads F c (unkeyed Λ T N F A) := Env.pr_nonneg ..
  beta_reduce
  rw [keyTerms, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add wire (by positivity), ENNReal.ofReal_add (by positivity) col,
    wire_eq, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have one (K : Keys) : mean (run loads c K A) (fun r => ind (r.1 ∨ Clash (spot K) r.2)) ≤ mean (run loads c K A) (fun r => ind r.1) +
      ((ind (Meets K) + hits (host loads) (fun K x u => Hit K x u.1.1) K A ((∅, start Λ T N F), fun _ => none)) +
        mean (run loads c K A) fun r => ind (Collides r.2)) := by
    refine (mean_ind_or_le ..).trans (add_le_add_right ((mean_mono _ fun r _ => ind_mono clash_cases).trans ((mean_ind_or_le ..).trans ?_)) _)
    rw [mean_const, add_assoc]
    exact add_le_add_right ((mean_ind_or_le ..).trans (add_le_add_left (untidy_le A) _)) _
  refine (forge_le A).trans ((mean_mono _ fun K _ => one K).trans ?_)
  · rw [mean_add, mean_add, mean_add]
    refine add_le_add_right (add_le_add ((add_le_add meets_le (hits_small u.2.2.1 _)).trans ?_) (collides_le A)) _
    rw [← mul_div_assoc, ← ENNReal.add_div, add_comm, mul_comm]
omit A in
theorem costs : Costs := fun Λ T N loads E F c A qH q qF M u => by
  have pass {o : Call Λ T N F → Bool} {o' : Wire.Call (tools Λ) T N F ⊕ Names → Bool} {n} (h : Law.Calls o A n)
      (e : ∀ K x C, Law.Calls (onBelow o') (looks K x C) (o x).toNat) : Law.Calls o' (unkeyed Λ T N F A ()) n := fun K _ =>
    Keygen.Whole.Counting.calls_aside _ (Law.calls_map.2 (Keygen.Whole.Counting.serve_one (e K) h _))
  refine ⟨pass u.1 ?_, pass u.2.1 ?_, pass u.2.2.2 ?_⟩ <;> intro K x C <;> cases x <;> simp only [looks, passing] <;> (try split_ifs) <;>
    first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
omit A in
theorem unforgeable_of (wire : Wire.Unforgeable) : Unforgeable := fun Λ T N loads E F c A qH q qF M u ε h1 h2 h3 ε0 blind right =>
  (hides Λ T N loads E F c A qH q qF M u).trans ((add_comm ..).trans_le (add_le_add_right
    (wire _ T N loads E F c _ qH q M h1 h2 h3 (costs Λ T N loads E F c A qH q qF M u) ε ε0 blind right) _))
omit A in
theorem with_of {x y} (wire : Wire.UnforgeableWith x y) : UnforgeableWith x y := fun Λ T N loads E F c A qH q qF M u ε h1 h2 h3 ε0 blind right =>
  (hides Λ T N loads E F c A qH q qF M u).trans ((add_comm ..).trans_le (add_le_add_right
    (wire _ T N loads E F c _ qH q M h1 h2 h3 (costs Λ T N loads E F c A qH q qF M u) ε ε0 blind right) _))
omit A in
theorem fromStandard_of (wire : Wire.FromStandard) : FromStandard := fun x m =>
  ⟨fun y n => with_of ((wire x m).1 y n), fun p pre S a b => with_of ((wire x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Keyed
