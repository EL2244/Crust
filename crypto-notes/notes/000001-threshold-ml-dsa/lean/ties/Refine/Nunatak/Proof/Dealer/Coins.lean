import Refine.Nunatak.Proof.Dealer.Defs
import Refine.Nunatak.Proof.CheckGf
import Refine.Mldsa.Proof.Keccak
/-! # The coins of a signer's proof and the keys of their tags -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)
open nunatak.field.Gf256.Insts.NunatakFieldFieldU8

abbrev inclNext := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize
/-- A loop over a..=b. -/
theorem incl_loop {σ β : Type} (body : core.ops.range.RangeInclusive Usize × σ →
    Result (ControlFlow (core.ops.range.RangeInclusive Usize × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (r : core.ops.range.RangeInclusive Usize) (s : σ) (hr : r.exhausted = false) (hab : r.start.val ≤ r.end.val)
    (h0 : I r.start.val s)
    (hs : ∀ (i : Usize) it it' s, r.start.val ≤ i.val → i.val ≤ r.end.val → inclNext it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ x => ∃ s', x = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, inclNext it = ok (none, it') → I (r.end.val + 1) s → body (it, s) ⦃ x => ∃ y, x = .done y ∧ post y ⦄) :
    loop body (r, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => if x.1.exhausted then 0 else r.end.val - x.1.start.val + 1)
    (fun x => x.1.end = r.end ∧ r.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ r.end.val ∧
      I (if x.1.exhausted then r.end.val + 1 else x.1.start.val) x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, by simpa [hr] using h0⟩
  rintro ⟨it, s⟩ ⟨a, b, c, d⟩
  dsimp only at a b c d
  obtain ⟨⟨o, it'⟩, e, n⟩ := WP.spec_imp_exists
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec it)
  simp only [WP.uncurry'_pair] at n
  by_cases x : it.exhausted = true
  · rw [if_pos (.inl x)] at n
    obtain ⟨rfl, rfl⟩ := n
    rw [if_pos x] at d
    exact WP.spec_mono (hd _ _ _ e d) (by rintro _ ⟨y, rfl, p⟩; exact p)
  rw [if_neg x] at d
  rw [if_neg (by rw [a]; simp [x, c])] at n
  by_cases lt : it.start.val < it.end.val
  · rw [if_pos lt] at n
    obtain ⟨rfl, u, v, w⟩ := n
    refine WP.spec_mono (hs _ _ _ _ b c e d) ?_
    rintro _ ⟨s', rfl, p⟩
    simp only [w, x, Bool.false_eq_true, if_false]
    rw [a] at lt v
    exact ⟨⟨v, by omega, by omega, u ▸ p⟩, Nat.succ_lt_succ (Nat.sub_lt_sub_left lt (by omega))⟩
  · rw [if_neg lt] at n
    obtain ⟨rfl, u, v, w⟩ := n
    refine WP.spec_mono (hs _ _ _ _ b c e d) ?_
    rintro _ ⟨s', rfl, p⟩
    simp only [w, x, Bool.false_eq_true, if_false, if_true]
    rw [a] at lt v
    rw [u]
    exact ⟨⟨v, by omega, by omega, (show it.start.val = r.end.val by omega) ▸ p⟩, Nat.succ_pos _⟩

theorem label_at (p : Slice U8) (first : Bool) (h : p.val.length ≤ 2 ^ 20) : nunatak.engine.label p first ⦃ y =>
    bytes y.val = ascii "nunatak/" ++ bytes p.val ++ ascii (if first then "-first" else "-second") ⦄ := by
  unfold nunatak.engine.label
  simp only [core.str.Str.as_bytes]
  cases first <;> step* <;> simp only [*, bytes_append] <;> rfl
theorem label_of (p : String) (first : Bool) (i : Signer) (hi : first = decide (i = 0))
    (h : (p.toList.flatMap String.utf8EncodeChar).length ≤ 2 ^ 20)
    (e : (p.toList.flatMap String.utf8EncodeChar).map (fun b => (⟨b.toNat, b.toNat_lt⟩ : Fin 256)) = ascii p) :
    nunatak.engine.label (Rust.toStr p) first ⦃ y => bytes y.val = labelOf p i ⦄ := by
  have b := toStr_bytes p (by omega)
  refine WP.spec_mono (label_at _ first (by have := congrArg List.length b; simp only [bytes, List.length_map] at this; omega))
    fun y hy => ?_
  rw [hy, b, e, hi, labelOf]
  by_cases z : i = 0 <;> simp [z, ascii, String.toList_append]

theorem gf_bytes {y : nunatak.field.Gf256} {x : Bytes} (l : x.length = 32) (h : Gf.num y = number x) : gf y = fieldAt x 0 := by
  rw [fieldAt, List.drop_zero, List.take_of_length_le l.le, ← h]; rfl
theorem draw_spec (s : mldsa.keccak.Stream) {f i} (h : Mldsa.Gives s f i) :
    draw s ⦃ x s' => gf x = elemAt f i ∧ Mldsa.Gives s' f (i + 32) ⦄ := by
  exact Check.gf_draw_spec s f i h

variable [nunatak.Ext]
/-- The coins hold the model's: the seed of the weights as its bytes, and the five points. -/
def IsCoins (c : nunatak.engine.Coins) (co : Coins gfField) : Prop :=
  fieldAt (bytes c.weights.val) 0 = co.1 ∧ c.points.val.map gf = List.ofFn (points co)
def IsCoinKeys (d : nunatak.field.Gf256) (b : List nunatak.field.Gf256) (κ : CoinKeys gfField) : Prop :=
  gf d = κ.1 ∧ b.map gf = List.ofFn κ.2
theorem coin_spec (W : CoinWords) (s : mldsa.keccak.Stream) {f i a} (h : Mldsa.Gives s f i) (p : PointAt f i a) :
    coin s ⦃ x s' => gf x = elemAt f a ∧ Mldsa.Gives s' f (a + 32) ⦄ := by
  unfold coin
  have := W s f i a h p
  step with this as ⟨x, s', hx, hs⟩
  exact ⟨hx, hs⟩
omit [nunatak.Ext] in
theorem ofFn_take {α : Type} (v : Fin 5 → α) (i : ℕ) (h : i < 5) :
    (List.ofFn v).take (i + 1) = (List.ofFn v).take i ++ [v ⟨i, h⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn, dif_pos h]; rfl
variable {k : Arr 32#usize} {sid : Arr 64#usize} {s : Sid} {seed : Seeds}
theorem hidden_spec (W : CoinWords) (K : Keyed k sid s seed) (i : Signer) (l : Slice U8) (hl : bytes l.val = labelOf "coins" i) :
    nunatak.engine.Coins.hidden k sid l ⦃ c => IsCoins c ((seed s).coins i) ⦄ := by
  unfold nunatak.engine.Coins.hidden
  have st := K.seed.coins s i k sid l 0#u32 rfl K.named hl rfl
  obtain ⟨t, e₀, f, ht, w, a, a0, ha⟩ := WP.spec_imp_exists st
  simp only [e₀, bind_tc_ok]
  step as ⟨s₁, back, h₁, h₂⟩
  step with Mldsa.squeeze_spec as ⟨t', y, len, hy, ht'⟩
  have l' : s₁.val.length = 32 := by rw [h₁]; simp
  have loop : nunatak.engine.Coins.hidden_loop ⟨0#usize, nunatak.params.LEVELS⟩ t' (alloc.vec.Vec.with_capacity _ nunatak.params.LEVELS) ⦃ p =>
      p.val.map gf = List.ofFn (points ((seed s).coins i)) ⦄ := by
    unfold nunatak.engine.Coins.hidden_loop nunatak.params.LEVELS
    refine index_loop (fun y : Span × _ × _ => nunatak.engine.Coins.hidden_loop.body y.1 y.2.1 y.2.2)
      (fun j x => Mldsa.Gives x.1 f (a j + 32) ∧ x.2.val.map gf = (List.ofFn (points ((seed s).coins i))).take j) _ _ _ _
      (by simp) ⟨by simpa [a0, l'] using ht', rfl⟩ ?_ ?_
    · rintro j it it' ⟨u, p⟩ hj e ⟨x, z⟩
      have hj : j.val < 5 := hj
      have : p.val.length ≤ j.val := by
        have := congrArg List.length z
        rw [List.length_map] at this
        exact this.le.trans (List.length_take_le _ _)
      have big : p.val.length < Usize.max := by have := @usize_big; omega
      simp only [nunatak.engine.Coins.hidden_loop.body, e, bind_tc_ok]
      step with coin_spec W u x (ha ⟨j.val, hj⟩).1 as ⟨g, u', hg, hu⟩
      step as ⟨p', hp⟩
      exact ⟨_, rfl, hu, by rw [hp, List.map_append, z, ofFn_take _ _ hj, List.map_singleton, hg]; exact congrArg (_ ++ [·]) (ha ⟨j.val, hj⟩).2.symm⟩
    · rintro it it' ⟨u, p⟩ e ⟨-, z⟩
      simp only [nunatak.engine.Coins.hidden_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, z.trans (List.take_of_length_le (by simp))⟩
  step with loop as ⟨p, hp⟩
  refine ⟨?_, hp⟩
  rw [h₂, Array.from_slice_val _ _ (by scalar_tac), hy, l', w]; rfl
theorem coin_keys_spec (K : Keyed k sid s seed) (i : Signer) (l : Slice U8) (hl : bytes l.val = labelOf "coin-keys" i) :
    nunatak.engine.coin_keys k sid l ⦃ d b => IsCoinKeys d b.val ((seed s).coinKeys i) ⦄ := by
  unfold nunatak.engine.coin_keys
  have st := K.seed.coinKeys s i k sid l 0#u32 rfl K.named hl rfl
  obtain ⟨t, e₀, f, ht, w, ha⟩ := WP.spec_imp_exists st
  simp only [e₀, bind_tc_ok]
  step with draw_spec as ⟨d, t', hd, ht'⟩
  have loop : nunatak.engine.coin_keys_loop ⟨0#usize, nunatak.params.LEVELS⟩ t' (alloc.vec.Vec.with_capacity _ nunatak.params.LEVELS) ⦃ p =>
      p.val.map gf = List.ofFn ((seed s).coinKeys i).2 ⦄ := by
    unfold nunatak.engine.coin_keys_loop nunatak.params.LEVELS
    refine index_loop (fun y : Span × _ × _ => nunatak.engine.coin_keys_loop.body y.1 y.2.1 y.2.2)
      (fun j x => Mldsa.Gives x.1 f (32 * (j + 1)) ∧ x.2.val.map gf = (List.ofFn ((seed s).coinKeys i).2).take j) _ _ _ _
      (by simp) ⟨by simpa using ht', rfl⟩ ?_ ?_
    · rintro j it it' ⟨u, p⟩ hj e ⟨x, z⟩
      have hj : j.val < 5 := hj
      have : p.val.length ≤ j.val := by
        have := congrArg List.length z
        rw [List.length_map] at this
        exact this.le.trans (List.length_take_le _ _)
      have big : p.val.length < Usize.max := by have := @usize_big; omega
      simp only [nunatak.engine.coin_keys_loop.body, e, bind_tc_ok]
      step with draw_spec u x as ⟨g, u', hg, hu⟩
      step as ⟨p', hp⟩
      exact ⟨_, rfl, hu, by rw [hp, List.map_append, z, ofFn_take _ _ hj, List.map_singleton, hg, ha]; rfl⟩
    · rintro it it' ⟨u, p⟩ e ⟨-, z⟩
      simp only [nunatak.engine.coin_keys_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, z.trans (List.take_of_length_le (by simp))⟩
  step with loop as ⟨p, hp⟩
  exact ⟨hd.trans w.symm, hp⟩
omit [nunatak.Ext]
variable {c : nunatak.engine.Coins} {co : Coins gfField}
theorem map_gf_at {l : List nunatak.field.Gf256} {v : Fin 5 → GF} (h : l.map gf = List.ofFn v) :
    l.length = 5 ∧ ∀ (j : ℕ) (hj : j < 5) (hl : j < l.length), gf l[j] = v ⟨j, hj⟩ := by
  have len : l.length = 5 := by simpa using congrArg List.length h
  refine ⟨len, fun j hj hl => ?_⟩
  have := congrArg (·[j]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, dif_pos hj, List.getElem?_eq_getElem hl,
    Option.map_some, Option.some.injEq] at this
  exact this
theorem coins_at_spec (h : IsCoins c co) (level : Usize) (h₁ : 1 ≤ level.val) (h₅ : level.val ≤ 6) :
    nunatak.engine.Coins.at c level ⦃ x => if level.val = 1 then x = .Weights c.weights
      else ∃ y, x = .Point y ∧ gf y = points co ⟨level.val - 2, by omega⟩ ⦄ := by
  obtain ⟨len, at'⟩ := map_gf_at h.2
  unfold nunatak.engine.Coins.at
  split
  · rename_i e; simp [e]
  · rename_i e
    have e' : level.val ≠ 1 := fun x => e (by scalar_tac)
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    rw [if_neg e']
    exact ⟨_, rfl, hy ▸ (at' _ (by omega) _).trans (congrArg _ (Fin.ext hi))⟩
theorem coins_last_spec (h : IsCoins c co) : nunatak.engine.Coins.last c ⦃ y => gf y = points co 4 ⦄ := by
  obtain ⟨len, at'⟩ := map_gf_at h.2
  unfold nunatak.engine.Coins.last nunatak.params.LEVELS
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  exact hy ▸ (at' _ (by omega) _).trans (congrArg _ (Fin.ext hi))
theorem coins_value_spec (h : IsCoins c co) (i : Usize) (hi : i.val < 5) :
    nunatak.engine.Coins.value c i ⦃ y => gf y = Engine.shown co ⟨i.val, hi⟩ ⦄ := by
  obtain ⟨len, at'⟩ := map_gf_at h.2
  unfold nunatak.engine.Coins.value Engine.shown
  split
  · rename_i e
    subst e
    step as ⟨x, hx⟩
    step with Gf.gf_from_bytes_spec as ⟨o, y, ho, hy⟩
    step as ⟨z, hz⟩
    rw [ho]
    exact ((gf_bytes (y := o) (x := bytes c.weights.val) (by simp) (by rw [hy, hx]; simp)).trans h.1).trans (if_pos rfl).symm
  · rename_i e
    have e' : i.val ≠ 0 := fun x => e (by scalar_tac)
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    rw [if_neg (fun x => e' (congrArg Fin.val x))]
    exact hy ▸ (at' _ (by omega) _).trans (congrArg (fun j => (co.2 j).1) (Fin.ext hj))

end Refine.Nunatak.Engine
