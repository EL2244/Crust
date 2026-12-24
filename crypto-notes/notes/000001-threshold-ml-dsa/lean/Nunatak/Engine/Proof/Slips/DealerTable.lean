import Nunatak.Engine.Proof.Slips.DealerClaims
import Nunatak.Engine.Proof.Check.Sound
import Nunatak.Proof.CoverFiber
/-! # One entry of the table

A new entry makes the table bad in three ways only: it is a name or a digest that meets an earlier one or one that an earlier
point read, it is a point that gives an open point the coin that it read, or it is the point of a rooted trace and takes that
trace out of doom. While no two answers meet, the table fixes the part of a rooted trace that a point reads, so the last event
is one step of the check's round-by-round bound. The second event is paid for by the open point's share of the potential. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac}

/-! ## The lists that a point reads -/
namespace Trace
variable (t : Trace F)
theorem length_csTo {j : ℕ} (hj : j ≤ 5) : (t.csTo j).length = j := by
  simp only [csTo, List.length_take, List.length_cons, List.length_ofFn]; omega
theorem gsTo_get {j : ℕ} (i : Fin 6) (hi : i.val ≤ j) : (t.gsTo j)[i.val]? = some (t.gs i) := by
  rw [gsTo, List.getElem?_take_of_lt (by omega), List.getElem?_ofFn, dif_pos i.isLt]
theorem csTo_zero {j : ℕ} (hj : 0 < j) : (t.csTo j)[0]? = some (firstWeight t.w) := by
  rw [csTo, List.getElem?_take_of_lt hj]; rfl
theorem csTo_succ {j : ℕ} (k : Fin 5) (hk : k.val + 1 < j) : (t.csTo j)[k.val + 1]? = some (t.pts k) := by
  rw [csTo, List.getElem?_take_of_lt hk, List.getElem?_cons_succ, List.getElem?_ofFn, dif_pos k.isLt]
theorem gsTo_first : t.gsTo 0 = [t.gs 0] := by simp [gsTo, List.ofFn_succ]
theorem csTo_first : t.csTo 0 = [] := by simp [csTo]
variable {t} {S : Setting F} {T T' : Tab (Call.Reply F M)}
theorem Rooted.mono {i j : ℕ} (h : t.Rooted S T j) (hij : i ≤ j) : t.Rooted S T i :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2.1 k (by omega), fun k hk => h.2.2.2.2 k (by omega)⟩
theorem In.mono {i j : ℕ} (h : t.In S T j) (hij : i ≤ j) : t.In S T i := by
  refine ⟨h.1.mono hij, ?_⟩
  rcases hij.lt_or_eq with l | rfl
  · exact h.1.2.2.2.2 i l
  · exact h.2
/-- The entries that root a trace at level `j`. -/
inductive Entry (S : Setting F) (t : Trace F) (j : ℕ) : Call F M → Prop
  | sid : Entry S t j (.sid t.rq)
  | dealt : Entry S t j (.digest (S.salt t.rq t.s) t.s (.dealt t.h))
  | level (i : Fin 5) (h : i.val < j) : Entry S t j (.digest (S.salt t.rq t.s) t.s (.level i (t.lv i)))
  | coin (i : ℕ) (h : i < j) : Entry S t j (.coin t.s (t.gsTo i) (t.csTo i))
theorem Rooted.of_entries {j : ℕ} (h : t.Rooted S T' j) (e : ∀ x, Entry S t j x → T x = T' x) : t.Rooted S T j :=
  ⟨h.1, (e _ .sid).trans h.2.1, (e _ .dealt).trans h.2.2.1, fun i hi => (e _ (.level i hi)).trans (h.2.2.2.1 i hi),
    fun i hi => (e _ (.coin i hi)).symm ▸ h.2.2.2.2 i hi⟩
theorem not_entry {j : ℕ} (hj : j ≤ 5) : ¬ Entry (M := M) S t j (.coin t.s (t.gsTo j) (t.csTo j)) := by
  intro h
  generalize hx : (Call.coin t.s (t.gsTo j) (t.csTo j) : Call F M) = x at h
  cases h with
  | sid => cases hx
  | dealt => cases hx
  | level i h => cases hx
  | coin i h =>
    have := congrArg List.length (Call.coin.inj hx).2.2
    rw [t.length_csTo hj, t.length_csTo (by omega)] at this
    omega
theorem below_iff {j : ℕ} (hj : j ≤ 5) {x : Call F M} :
    Below x (.coin t.s (t.gsTo j) (t.csTo j)) ↔ ∃ i < j, x = .coin t.s (t.gsTo i) (t.csTo i) := by
  have e (i : ℕ) (hi : i < j) : (t.gsTo j).take (i + 1) = t.gsTo i ∧ (t.csTo j).take i = t.csTo i := by
    rw [gsTo, csTo, List.take_take, List.take_take, min_eq_left (by omega), min_eq_left hi.le]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨s, gs, cs, i, h, hi, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := Call.coin.inj h
    rw [t.length_csTo hj] at hi
    exact ⟨i, hi, by rw [(e i hi).1, (e i hi).2]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, _, _, i, rfl, by rwa [t.length_csTo hj], by rw [(e i hi).1, (e i hi).2]⟩
end Trace

variable {S : Setting F} {T T' : Tab (Call.Reply F M)}

/-- The point of a rooted trace read the value of each entry that roots it. -/
theorem place_entry {t : Trace F} {j : ℕ} (hj : j ≤ 5) (h : t.Rooted S T j) {x : Call F M} (e : Trace.Entry S t j x)
    {a : Call.Reply F M x} (ha : T x = some a) : place x (.coin t.s (t.gsTo j) (t.csTo j)) = some (value x a) := by
  cases e with
  | sid => obtain rfl : a = t.s := Option.some.inj (ha.symm.trans h.2.1); rfl
  | dealt =>
    obtain rfl : a = t.gs 0 := Option.some.inj (ha.symm.trans h.2.2.1)
    exact congrArg (Option.map Sum.inl) (t.gsTo_get (j := j) 0 (Nat.zero_le _))
  | level i hi =>
    obtain rfl : a = t.gs i.succ := Option.some.inj (ha.symm.trans (h.2.2.2.1 i hi))
    exact congrArg (Option.map Sum.inl) (t.gsTo_get i.succ hi)
  | coin i hi =>
    obtain ⟨b, hb, g⟩ := h.2.2.2.2 i hi
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    show ((t.csTo j)[(t.csTo i).length]?).map Sum.inr = some (.inr (if t.csTo i = [] then firstWeight a.1 else a.2.1))
    rw [t.length_csTo (by omega)]
    rcases i with _ | k
    · rw [t.csTo_zero hi, if_pos t.csTo_first, g.1 rfl]; rfl
    · have hk : k < 5 := by omega
      have hne : t.csTo (k + 1) ≠ [] := fun e => by
        have := t.length_csTo (j := k + 1) (by omega); rw [e] at this; simp at this
      rw [t.csTo_succ ⟨k, hk⟩ hi, if_neg hne, g.2 ⟨k, hk⟩ rfl]; rfl

/-- The answer `a` at the call `x` takes a rooted trace with a false relation out of doom. -/
def Escapes (S : Setting F) (T : Tab (Call.Reply F M)) : (x : Call F M) → Call.Reply F M x → Prop
  | .coin s gs cs, a => ∃ (t : Trace F) (j : ℕ), j ≤ 5 ∧ t.s = s ∧ t.gsTo j = gs ∧ t.csTo j = cs ∧ t.Rooted S T j ∧
      t.Gets j a ∧ t.Wrong S ∧ ¬ t.Doomed S j ∧ ∀ i < j, t.Doomed S i
  | _, _ => False
/-- The value `y` is that of an entry that counts, or one that such an entry read in the place of `x`. -/
def Taken (T : Tab (Call.Reply F M)) (x : Call F M) (y : B64 ⊕ F.E) : Prop :=
  ∃ z b, counted z = true ∧ T z = some b ∧ (value z b = y ∨ place x z = some y)

theorem counted_of_hashed {x : Call F M} (h : hashed x = true) : counted x = true := by cases x <;> first | rfl | cases h
/-- The answer `a` at the point `x` is the coin that the open point `z` read there. -/
def Fills (T : Tab (Call.Reply F M)) (x : Call F M) (a : Call.Reply F M x) (z : Call F M) : Prop :=
  Below x z ∧ Open T z ∧ place x z = some (value x a)

/-- **How a new entry makes a table bad.** -/
theorem bad_step {x : Call F M} {a : Call.Reply F M x} (hne : ∀ z, z ≠ x → T' z = T z) (hx : T' x = some a) (h0 : T x = none)
    (hT : ¬ BadTable S T) (h : BadTable S T') :
    hashed x = true ∧ Taken T x (value x a) ∨ (∃ z, Fills T x a z) ∨ Escapes S T x a := by
  rcases h with ⟨x₁, x₂, b₁, b₂, ne, c₁, c₂, e₁, e₂, v⟩ | ⟨t, j, hj, hin, hw, hd⟩
  · by_cases h₁ : x₁ = x
    · subst h₁
      obtain rfl : a = b₁ := Option.some.inj (hx.symm.trans e₁)
      exact .inl ⟨c₁, x₂, b₂, counted_of_hashed c₂, (hne _ ne.symm).symm.trans e₂, .inl v.symm⟩
    by_cases h₂ : x₂ = x
    · subst h₂
      obtain rfl : a = b₂ := Option.some.inj (hx.symm.trans e₂)
      exact .inl ⟨c₂, x₁, b₁, counted_of_hashed c₁, (hne _ ne).symm.trans e₁, .inl v⟩
    exact absurd (.inl ⟨x₁, x₂, b₁, b₂, ne, c₁, c₂, (hne _ h₁).symm.trans e₁, (hne _ h₂).symm.trans e₂, v⟩) hT
  · have ex : ∃ i, ¬ t.Doomed S i := ⟨j, hd⟩
    have hle : Nat.find ex ≤ j := Nat.find_min' ex hd
    have hd₀ := Nat.find_spec ex
    have hlt : ∀ i < Nat.find ex, t.Doomed S i := fun i hi => not_not.1 (Nat.find_min ex hi)
    generalize Nat.find ex = j₀ at hle hd₀ hlt
    have hj₀ : j₀ ≤ 5 := hle.trans hj
    obtain ⟨hr, b, hb, g⟩ := hin.mono hle
    by_cases hz : (Call.coin t.s (t.gsTo j₀) (t.csTo j₀) : Call F M) = x
    · subst hz
      obtain rfl : a = b := Option.some.inj (hx.symm.trans hb)
      refine .inr (.inr ⟨t, j₀, hj₀, rfl, rfl, rfl, hr.of_entries fun y e => (hne y ?_).symm, g, hw, hd₀, hlt⟩)
      rintro rfl
      exact Trace.not_entry hj₀ e
    · have hb' := (hne _ hz).symm.trans hb
      by_cases he : Trace.Entry S t j₀ x
      · have pl := place_entry hj₀ hr he hx
        by_cases hh : hashed x = true
        · exact .inl ⟨hh, _, b, rfl, hb', .inr pl⟩
        have bl : Below x (.coin t.s (t.gsTo j₀) (t.csTo j₀)) := by
          cases he with
          | coin i hi => exact (Trace.below_iff hj₀).2 ⟨i, hi, rfl⟩
          | _ => exact absurd rfl hh
        refine .inr (.inl ⟨_, bl, ⟨by rw [hb']; simp, ⟨x, bl, h0⟩, fun y c by' e => ?_⟩, pl⟩)
        have ne : y ≠ x := by rintro rfl; rw [h0] at e; cases e
        obtain ⟨i, hi, rfl⟩ := (Trace.below_iff hj₀).1 by'
        exact place_entry hj₀ hr (.coin i hi) ((hne _ ne).trans e)
      · refine absurd (.inr ⟨t, j₀, hj₀, ⟨hr.of_entries fun y e => (hne y ?_).symm, b, hb', g⟩, hw, hd₀⟩) hT
        rintro rfl
        exact he e

/-- While no two values meet, two traces rooted at one point agree on all that the point's doom reads. -/
theorem rooted_same (hm : ¬ Meet T) {t t' : Trace F} {j : ℕ} (hj : j ≤ 5) (h : t.Rooted S T j) (h' : t'.Rooted S T j)
    (es : t.s = t'.s) (eg : t.gsTo j = t'.gsTo j) (ec : t.csTo j = t'.csTo j) :
    t.rq = t'.rq ∧ t.h = t'.h ∧ (∀ i : Fin 5, i.val < j → t.lv i = t'.lv i) ∧ (0 < j → t.w = t'.w) ∧
      ∀ k : Fin 5, k.val + 1 < j → t.pts k = t'.pts k := by
  have hg : ∀ i : Fin 6, i.val ≤ j → t.gs i = t'.gs i := fun i hi =>
    Option.some.inj ((t.gsTo_get i hi).symm.trans (eg ▸ t'.gsTo_get i hi))
  have hrq : t.rq = t'.rq := by
    by_contra ne
    exact hm ⟨.sid t.rq, .sid t'.rq, t.s, t'.s, fun e => ne (Call.sid.inj e), rfl, rfl, h.2.1, h'.2.1, congrArg Sum.inl es⟩
  refine ⟨hrq, ?_, fun i hi => ?_, fun h0 => ?_, fun k hk => ?_⟩
  · by_contra ne
    exact hm ⟨_, _, _, _, fun e => ne (DigestIn.dealt.inj (Call.digest.inj e).2.2), rfl, rfl, h.2.2.1, h'.2.2.1,
      congrArg Sum.inl (hg 0 (Nat.zero_le _))⟩
  · by_contra ne
    exact hm ⟨_, _, _, _, fun e => ne (DigestIn.level.inj (Call.digest.inj e).2.2).2, rfl, rfl, h.2.2.2.1 i hi,
      h'.2.2.2.1 i hi, congrArg Sum.inl (hg i.succ hi)⟩
  · obtain ⟨a, ha, g⟩ := h.2.2.2.2 0 h0
    obtain ⟨a', ha', g'⟩ := h'.2.2.2.2 0 h0
    rw [t.gsTo_first, t.csTo_first, es, hg 0 (Nat.zero_le _)] at ha
    rw [t'.gsTo_first, t'.csTo_first] at ha'
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    exact (g.1 rfl).symm.trans (g'.1 rfl)
  · exact Option.some.inj ((t.csTo_succ k hk).symm.trans (ec ▸ t'.csTo_succ k hk))

/-! ## The field and the laws of the answers -/
theorem card_field (F : Field₂) : 2 ^ 16 < Fintype.card F.E := by
  obtain ⟨x, hx⟩ := F.spare
  have inj : Injective fun o : Option (Fin (2 ^ 16)) => o.elim x F.nd := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact absurd e (hx j)
    · exact absurd e.symm (hx i)
    · exact congrArg some (F.nd_inj e)
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_option, Fintype.card_fin] at this
  exact this
theorem nodes_injOn (F : Field₂) : Set.InjOn (Check.Field.nodes F) (Set.Iio (2 ^ 16)) := by
  intro i hi j hj e
  simp only [Check.Field.nodes, dif_pos (Set.mem_Iio.1 hi), dif_pos (Set.mem_Iio.1 hj)] at e
  exact congrArg Fin.val (F.nd_inj e)
theorem not_isNode (F : Field₂) (x : F.E) : (∀ i, x ≠ F.nd i) ↔ ¬ Check.IsNode (Check.Field.nodes F) x := by
  constructor
  · rintro h ⟨k, hk, e⟩
    rw [Check.Field.nodes, dif_pos hk] at e
    exact h _ e.symm
  · intro h i e
    exact h ⟨i.val, i.isLt, by rw [Check.Field.nodes, dif_pos i.isLt]; exact e.symm⟩
/-- A uniform point has the law of the check's coin. -/
theorem mean_point (F : Field₂) (g : F.E → ℝ≥0∞) :
    mean (unif F.Point) (fun p => g p.1) = mean (Check.coin (Check.Field.nodes F)) g := by
  let e : F.Point ≃ {x // ¬ Check.IsNode (Check.Field.nodes F) x} := Equiv.subtypeEquivRight (not_isNode F)
  haveI : Nonempty {x // ¬ Check.IsNode (Check.Field.nodes F) x} := ⟨e (Classical.arbitrary _)⟩
  rw [Check.coin, given_unif_eq, mean_map]
  exact @mean_unif_congr _ _ _ _ (_) _ e fun x => g x.1
/-- A uniform table read at distinct places is uniform. -/
theorem mean_unif_comp {I P V : Type} [Fintype V] [Nonempty V] [Fintype (P → V)] [Fintype (I → V)] [Finite P] {f : I → P}
    (hf : Injective f) (G : (I → V) → ℝ≥0∞) : mean (unif (P → V)) (fun a => G (a ∘ f)) = mean (unif (I → V)) G := by
  haveI := Fintype.ofFinite P
  let e : (P → V) ≃ (Set.range f → V) × ({y // y ∉ Set.range f} → V) :=
    Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) fun _ => V
  let e' : (Set.range f → V) ≃ (I → V) := Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl V)
  have key (a : P → V) : a ∘ f = e' (e a).1 := by
    funext i; simp [e, e', Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
  simp only [key]
  rw [mean_unif_congr e (fun x => G (e' x.1)), mean_unif_prod]
  simp only [mean_const]
  exact mean_unif_congr e' G
theorem mean_firstWeight (F : Field₂) (g : F.E → ℝ≥0∞) :
    mean (unif (Weights F)) (fun w => g (firstWeight w)) = mean (unif F.E) g :=
  (mean_unif_comp (I := Unit) (f := fun _ => (⟨0, by norm_num⟩ : Fin relCap)) (fun _ _ _ => rfl) fun w => g (w ())).trans
    (mean_unif_congr (Equiv.funUnique Unit F.E) g)
theorem card_B64 : (Fintype.card B64 : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card B64 = 2 ^ 512 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [this, Nat.cast_pow, Nat.cast_ofNat]
theorem inv_card_le (F : Field₂) : (1 : ℝ≥0∞) / Fintype.card F.E ≤ 1 / (Fintype.card F.E - 2 ^ 16 : ℕ) :=
  ENNReal.div_le_div_left (by exact_mod_cast Nat.sub_le _ _) _
theorem mean_hit {α β : Type} [Fintype α] [Nonempty α] {f : α → β} (hf : Injective f) (y : β) :
    mean (unif α) (fun a => ind (f a = y)) ≤ 1 / Fintype.card α := by
  have := mean_unif_set (α := α) {a | f a = y} 1
    (by exact_mod_cast Set.encard_le_one_iff.2 fun a b (ha : f a = y) (hb : f b = y) => hf (ha.trans hb.symm))
  simpa using this

/-- A new name or digest is a given one with chance at most `1 / 2^512`. -/
theorem mean_hashed {x : Call F M} (hx : hashed x = true) (y : B64 ⊕ F.E) :
    mean (ν F M x) (fun a => ind (value x a = y)) ≤ 1 / 2 ^ 512 := by
  cases x with
  | sid rq => exact (mean_hit (f := (Sum.inl : B64 → B64 ⊕ F.E)) Sum.inl_injective y).trans_eq (by rw [card_B64])
  | digest salt s d => exact (mean_hit (f := (Sum.inl : B64 → B64 ⊕ F.E)) Sum.inl_injective y).trans_eq (by rw [card_B64])
  | _ => cases hx
/-- A new coin is a given one with chance at most `coinChance`. -/
theorem mean_coin (s : Sid) (gs : List B64) (cs : List F.E) (y : B64 ⊕ F.E) :
    mean (ν F M (.coin s gs cs)) (fun a => ind (value (.coin s gs cs) a = y)) ≤ coinChance F := by
  show mean (unif (Weights F × F.Point))
    (fun a => ind ((Sum.inr (if cs = [] then firstWeight a.1 else a.2.1) : B64 ⊕ F.E) = y)) ≤ _
  rw [mean_unif_prod]
  by_cases h : cs = []
  · simp only [if_pos h, mean_const]
    rw [mean_firstWeight F fun e => ind ((Sum.inr e : B64 ⊕ F.E) = y)]
    exact (mean_hit Sum.inr_injective y).trans (inv_card_le F)
  · simp only [if_neg h, mean_const]
    rw [mean_point F fun e => ind ((Sum.inr e : B64 ⊕ F.E) = y)]
    have := Check.mean_coin_le _ (nodes_injOn F) (card_field F) {e | (Sum.inr e : B64 ⊕ F.E) = y} 1
      (by exact_mod_cast Set.encard_le_one_iff.2 fun a b (ha : (Sum.inr a : B64 ⊕ F.E) = y)
            (hb : (Sum.inr b : B64 ⊕ F.E) = y) => Sum.inr_injective (ha.trans hb.symm))
    rw [Nat.cast_one] at this
    exact this
theorem coinChance_le_one (F : Field₂) : coinChance F ≤ 1 := by
  have : (1 : ℝ≥0∞) ≤ (Fintype.card F.E - 2 ^ 16 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (card_field F)
  rw [coinChance, one_div]
  exact ENNReal.inv_le_one.2 this

theorem encard_some_le {Z Y : Type} (f : Z → Option Y) (D : Set Z) : {y | ∃ z ∈ D, f z = some y}.encard ≤ D.encard := by
  rw [← (Option.some_injective Y).encard_image]
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le f D)
  rintro _ ⟨y, ⟨z, hz, e⟩, rfl⟩
  exact ⟨z, hz, e⟩

/-- A new name or digest is taken with chance at most `2 n / 2^512`. -/
theorem mean_taken {x : Call F M} (hx : hashed x = true) {n : ℕ} (hn : (entries T).encard ≤ n) :
    mean (ν F M x) (fun a => ind (Taken T x (value x a))) ≤ 2 * n * (1 / 2 ^ 512) := by
  have hc : {y | Taken T x y}.encard ≤ (2 * n : ℕ) := by
    have sub : {y | Taken T x y} ⊆ {y | ∃ z ∈ entries T, (T z).map (value z) = some y} ∪
        {y | ∃ z ∈ entries T, place x z = some y} := by
      rintro y ⟨z, b, c, e, h | h⟩
      · exact .inl ⟨z, ⟨c, by simp [e]⟩, by rw [e, Option.map_some, h]⟩
      · exact .inr ⟨z, ⟨c, by simp [e]⟩, h⟩
    refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
    rw [two_mul, Nat.cast_add]
    exact add_le_add ((encard_some_le _ _).trans hn) ((encard_some_le _ _).trans hn)
  have := mean_ind_mem_le ((ν F M x).map (value x)) (ε := 1 / 2 ^ 512)
    (fun y => by rw [← mean_ind_eq, mean_map]; exact mean_hashed hx y) _ _ hc
  rw [mean_map] at this
  exact this.trans_eq (by push_cast; rfl)

/-- A new point takes a rooted trace out of doom with chance at most `escapeChance`. -/
theorem mean_escapes {D : ℕ} (hS : S.Small D) (hm : ¬ Meet T) (x : Call F M) :
    mean (ν F M x) (fun a => ind (Escapes S T x a)) ≤ escapeChance F D := by
  by_cases ex : ∃ a, Escapes S T x a
  swap
  · exact mean_le _ fun a _ => by rw [ind_neg fun h => ex ⟨a, h⟩]; exact zero_le
  cases x with
  | coin s gs cs =>
    obtain ⟨a₀, t₀, j, hj, es₀, eg₀, ec₀, r₀, -, w₀, -, d₀⟩ := ex
    obtain ⟨fit, len, dg⟩ := hS t₀.rq t₀.s t₀.h r₀.1
    set I := S.inst t₀.rq t₀.s t₀.h with hI
    obtain ⟨R1, R2, R3, -⟩ := Check.roundByRound (Check.Field.ofBit F) (Check.Field.ofBit F).injective (Check.Field.nodes F)
      (nodes_injOn F) (card_field F) I.pr fit I.u I.v I.l₁ I.l₂ (Check.Field.stream F I.st₁) I.pv
    have key : ∀ a : Weights F × F.Point, Escapes (M := M) S T (.coin s gs cs) a → ∃ t : Trace F, t.Gets j a ∧
        ¬ Check.Doomed (Check.Field.ofBit F) (Check.Field.nodes F) I.pr I.u I.v I.l₁ I.l₂ (Check.weights t.w)
          (Check.Field.stream F I.st₁) I.pv (fun i => Check.Field.vals F (t.lv i)) t.pts j ∧
        (∀ i : Fin 5, i.val < j → t.lv i = t₀.lv i) ∧ (0 < j → t.w = t₀.w) ∧
        ∀ k : Fin 5, k.val + 1 < j → t.pts k = t₀.pts k := by
      rintro a ⟨t, j', hj', es, eg, ec, r, g, -, d, -⟩
      obtain rfl : j' = j := by rw [← t.length_csTo hj', ← t₀.length_csTo hj, ec, ec₀]
      obtain ⟨e₁, e₂, e₃⟩ := rooted_same hm hj r r₀ (es.trans es₀.symm) (eg.trans eg₀.symm) (ec.trans ec₀.symm)
      refine ⟨t, g, ?_, e₃⟩
      rw [hI, ← e₁, ← e₂, es₀.trans es.symm]
      exact d
    show mean (unif (Weights F × F.Point)) _ ≤ _
    rw [mean_unif_prod]
    rcases j with _ | k
    · refine le_trans ?_ le_self_add
      refine le_trans ?_ (R2 w₀ (fun i => Check.Field.vals F (t₀.lv i)) t₀.pts)
      rw [← mean_unif_comp (Fin.castLE_injective len)]
      refine mean_mono _ fun w _ => mean_le _ fun p _ => ind_mono fun h => ?_
      obtain ⟨t, g, d, -⟩ := key _ h
      rintro ⟨y, hy, e⟩
      refine d ⟨y, hy, fun e' => e (Eq.trans ?_ e')⟩
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [← g.1 rfl]
      simp only [Check.weights, dif_pos hi', dif_pos (hi'.trans_le len)]
      rfl
    · have hk : k < 5 := by omega
      refine le_trans ?_ le_add_self
      refine mean_le _ fun w _ => ?_
      have b := R3 (Check.weights t₀.w) (fun i => Check.Field.vals F (t₀.lv i)) t₀.pts ⟨k, hk⟩ (d₀ k (by omega))
      rw [← mean_point] at b
      refine le_trans (mean_mono _ fun p _ => ind_mono fun h => ?_)
        (b.trans (ENNReal.div_le_div_right (by exact_mod_cast dg k hk) _))
      obtain ⟨t, g, d, e₁, e₂, e₃⟩ := key _ h
      rw [e₂ (by omega)] at d
      refine fun h' => d ((R1 _ _ _ _ _ (k + 1) fun i hi => ⟨?_, ?_⟩).1 h')
      · rw [e₁ i hi]
      · by_cases hik : i = ⟨k, hk⟩
        · subst hik; rw [update_self]; exact g.2 _ rfl
        · rw [update_of_ne hik, e₃ i (by have : i.val ≠ k := fun e => hik (Fin.ext e); omega)]
  | sid rq => exact ex.elim fun _ h => h.elim
  | digest salt s d => exact ex.elim fun _ h => h.elim
  | weights sd => exact ex.elim fun _ h => h.elim
  | mac k m => exact ex.elim fun _ h => h.elim

/-- A larger table is bad if a table is. -/
theorem BadTable.mono (e : ∀ z v, T z = some v → T' z = some v) (h : BadTable S T) : BadTable S T' := by
  rcases h with ⟨x₁, x₂, b₁, b₂, ne, c₁, c₂, e₁, e₂, v⟩ | ⟨t, j, hj, ⟨r, b, hb, g⟩, hw, hd⟩
  · exact .inl ⟨x₁, x₂, b₁, b₂, ne, c₁, c₂, e _ _ e₁, e _ _ e₂, v⟩
  · exact .inr ⟨t, j, hj, ⟨⟨r.1, e _ _ r.2.1, e _ _ r.2.2.1, fun i hi => e _ _ (r.2.2.2.1 i hi),
      fun i hi => (r.2.2.2.2 i hi).imp fun a h => ⟨e _ _ h.1, h.2⟩⟩, b, e _ _ hb, g⟩, hw, hd⟩

/-! ## The potential -/
theorem mean_tsum {α ι : Type} (p : PMF α) (g : ι → α → ℝ≥0∞) : mean p (fun a => ∑' i, g i a) = ∑' i, mean p (g i) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
/-- What a point other than the new entry `x` may add to the potential after it: 1 if the answer gives it the coin that it
read at `x`, and its old share if `x` is no point of its chain. -/
def share (T : Tab (Call.Reply F M)) (x : Call F M) (a : Call.Reply F M x) (z : Call F M) : ℝ≥0∞ :=
  if Below x z then ind (Fills T x a z) else coinChance F * ind (Open T z)
theorem mean_share (x z : Call F M) : mean (ν F M x) (fun a => share T x a z) ≤ coinChance F * ind (Open T z) := by
  unfold share
  by_cases hb : Below x z
  · simp only [if_pos hb]
    by_cases ho : Open T z
    · rw [ind_pos ho, mul_one]
      obtain ⟨s, gs, cs, i, -, -, rfl⟩ := hb
      rcases hp : place (Call.coin s (gs.take (i + 1)) (cs.take i)) z with _ | y
      · exact mean_le _ fun a _ => by rw [ind_neg fun h => by have := h.2.2; rw [hp] at this; cases this]; exact zero_le
      · exact (mean_ind_mono _ fun a _ h => (Option.some.inj (hp.symm.trans h.2.2)).symm).trans (mean_coin _ _ _ y)
    · exact mean_le _ fun a _ => by rw [ind_neg fun h => ho h.2.1]; exact zero_le
  · simp only [if_neg hb, mean_const]; exact le_rfl
/-- A point other than the new entry that is open after it was open before it, and got its coin if the entry is in its chain. -/
theorem open_le_share {x z : Call F M} {a : Call.Reply F M x} (hne : ∀ z, z ≠ x → T' z = T z) (hx : T' x = some a)
    (h0 : T x = none) (hz : z ≠ x) : coinChance F * ind (Open T' z) ≤ share T x a z := by
  by_cases ho : Open T' z
  swap
  · rw [ind_neg ho, mul_zero]; exact zero_le
  have ho' : Open T z := by
    obtain ⟨h₁, ⟨y, h₂, h₃⟩, h₄⟩ := ho
    refine ⟨hne z hz ▸ h₁, ⟨y, h₂, (hne y ?_).symm.trans h₃⟩, fun y b h₅ h₆ => h₄ y b h₅ ((hne y ?_).trans h₆)⟩
    · rintro rfl; rw [hx] at h₃; cases h₃
    · rintro rfl; rw [h0] at h₆; cases h₆
  unfold share
  split_ifs with hb
  · rw [ind_pos ho, ind_pos ⟨hb, ho', ho.2.2 x a hb hx⟩, mul_one]; exact coinChance_le_one F
  · rw [ind_pos ho, ind_pos ho']
/-- The potential after a new entry, on a table that is not bad. -/
theorem potential_step {x : Call F M} {a : Call.Reply F M x} (hne : ∀ z, z ≠ x → T' z = T z) (hx : T' x = some a)
    (h0 : T x = none) (hT : ¬ BadTable S T) : potential S T' ≤ ∑' z, share T x a z + (ind (Escapes S T x a) +
      (counted x).toNat * coinChance F + ind (hashed x = true ∧ Taken T x (value x a))) := by
  unfold potential
  split_ifs with h
  · rcases bad_step hne hx h0 hT h with h | ⟨z, h⟩ | h
    · rw [ind_pos h]; exact le_add_self.trans le_add_self
    · refine le_trans ?_ ((ENNReal.le_tsum z).trans le_self_add)
      rw [share, if_pos h.1, ind_pos h]
    · rw [ind_pos h]; exact (le_self_add.trans le_self_add).trans le_add_self
  · refine le_trans ?_ (add_le_add le_rfl (le_add_self.trans le_self_add))
    calc ∑' z, coinChance F * ind (Open T' z)
        ≤ ∑' z, (share T x a z + if z = x then (counted x).toNat * coinChance F else 0) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          split_ifs with hz
          · subst hz
            refine le_trans ?_ le_add_self
            by_cases ho : Open T' z
            · obtain ⟨y, ⟨s, gs, cs, i, rfl, -⟩, -⟩ := ho.2.1
              rw [ind_pos ho, mul_one]
              exact (one_mul _).ge.trans_eq (congrArg (· * coinChance F) Nat.cast_one.symm)
            · rw [ind_neg ho, mul_zero]; exact zero_le
          · exact (open_le_share hne hx h0 hz).trans le_self_add
      _ = _ := by rw [ENNReal.tsum_add, tsum_ite_eq]

theorem oneEntry : OneEntry := by
  intro F M S D hS x T n hn
  rcases h : T x with _ | a
  swap
  · rw [ro_some _ h, mean_pure]; exact le_self_add
  rw [ro_none _ h, mean_map]
  by_cases hT : BadTable S T
  · refine le_trans (mean_le _ fun a _ => ?_) le_self_add
    have : BadTable S (update T x (some a)) := hT.mono fun z v e => by
      rwa [update_of_ne (by rintro rfl; rw [h] at e; cases e)]
    rw [potential, potential, if_pos this, if_pos hT]
  refine (mean_mono _ fun a _ => potential_step (fun z hz => update_of_ne hz _ _) (update_self _ _ _) h hT).trans ?_
  rw [mean_add, mean_add, mean_add, mean_const, mean_tsum, potential, if_neg hT]
  refine add_le_add (ENNReal.tsum_le_tsum fun z => mean_share x z) ?_
  cases hx : counted x
  · have h₁ : ∀ a, ¬ Escapes S T x a := fun a e => by cases x <;> first | exact e | cases hx
    have h₂ : ¬ hashed x = true := fun e => absurd ((counted_of_hashed e).symm.trans hx) (by decide)
    simp [h₁, h₂]
  · rw [Bool.toNat_true, Nat.cast_one, one_mul, one_mul]
    refine add_le_add (add_le_add (mean_escapes hS (fun m => hT (.inl m)) x) le_rfl) ?_
    by_cases hh : hashed x = true
    · exact (mean_ind_mono _ fun a _ e => e.2).trans (mean_taken hh hn)
    · exact mean_le _ fun a _ => by rw [ind_neg fun e => hh e.1]; exact zero_le
end Nunatak.Engine.Slips.Dealer
