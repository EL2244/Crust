import Refine.Seed.Witness.PlayBatchDefs
import Refine.Seed.Witness.BatchTop
import Seed.Proof.Dealing.Hide

/-! # How often the batch of a draw is lucky

Two ciphertexts of the dealings are equal with chance N^4 δ at most, and no view gets a key with chance 1/10 at most.
Under stand-ins for ML-KEM and ML-DSA nothing else fails. -/

noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Finset Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (share)
open SessionTop (Block Ct ofBlock toBlock)

/-! ## Shares -/

section Shares
variable {Ω D ι : Type} [Fintype Ω] [Nonempty Ω]
/-- If the event has chance δ at most over one cell, whatever the others hold, it has chance δ at most. -/
theorem share_lens [Fintype D] [Nonempty D] (get : Ω → D) (put : Ω → D → Ω) (h1 : ∀ ω d, get (put ω d) = d)
    (h2 : ∀ ω d, put (put ω d) (get ω) = ω) (E : Ω → Prop) {δ : ℝ} (h : ∀ ω, share (fun d => E (put ω d)) ≤ δ) :
    share E ≤ δ := by
  have A : share (fun x : Ω × D => E (put x.1 x.2)) ≤ δ :=
    _root_.Seed.Session.Real.share_le (Equiv.refl _) (fun ω d => E (put ω d)) h
  have inv : Function.Involutive fun x : Ω × D => (put x.1 x.2, get x.1) := fun x => Prod.ext (h2 ..) (h1 ..)
  have B : #{x : Ω × D | E (put x.1 x.2)} = #{x : Ω × D | E x.1} :=
    card_bij (fun x _ => (put x.1 x.2, get x.1)) (fun x hx => by simpa using hx) (fun _ _ _ _ e => inv.injective e)
      fun x hx => ⟨(put x.1 x.2, get x.1), by simpa [h2] using hx, inv x⟩
  have C : ({x : Ω × D | E x.1} : Finset _) = (univ.filter E) ×ˢ univ := by ext x; simp
  have hD : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  unfold share at A ⊢
  rw [B, C, card_product,
    card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hD.ne'] at A
  exact A
/-- Markov's bound on the number of events that hold. -/
theorem share_many (s : Finset ι) (P : ι → Ω → Prop) (n : ℕ) {δ : ℝ} (h : ∀ v ∈ s, share (P v) ≤ δ) :
    n * share (fun ω => n ≤ #{v ∈ s | P v ω}) ≤ #s * δ := by
  have c : n * #{ω | n ≤ #{v ∈ s | P v ω}} ≤ ∑ v ∈ s, #{ω | P v ω} := by
    calc _ = ∑ _ω ∈ {ω | n ≤ #{v ∈ s | P v ω}}, n := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ {ω | n ≤ #{v ∈ s | P v ω}}, #{v ∈ s | P v ω} := sum_le_sum fun ω hω => (mem_filter.1 hω).2
      _ ≤ ∑ ω, #{v ∈ s | P v ω} := sum_le_sum_of_subset (filter_subset ..)
      _ = _ := by simp only [card_filter]; exact sum_comm
  have hΩ : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  calc _ = ((n * #{ω | n ≤ #{v ∈ s | P v ω}} : ℕ) : ℝ) / Fintype.card Ω := by
        unfold share; rw [Nat.cast_mul, mul_div_assoc]; congr
    _ ≤ ((∑ v ∈ s, #{ω | P v ω} : ℕ) : ℝ) / Fintype.card Ω := div_le_div_of_nonneg_right (Nat.cast_le.2 c) hΩ.le
    _ = ∑ v ∈ s, share (P v) := by rw [Nat.cast_sum, sum_div]; rfl
    _ ≤ _ := (sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul ..)
omit [Nonempty Ω] in
theorem share_imp {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : share E ≤ share E' := by
  unfold share
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, h z (mem_filter.1 hz).2⟩
theorem share_union (s : Finset ι) (P : ι → Ω → Prop) {δ : ℝ} (h : ∀ v ∈ s, share (P v) ≤ δ) :
    share (fun ω => ∃ v ∈ s, P v ω) ≤ #s * δ := by
  have k := share_many s P 1 h
  rw [Nat.cast_one, one_mul] at k
  exact (share_imp fun ω ⟨v, a, b⟩ => card_pos.2 ⟨v, mem_filter.2 ⟨a, b⟩⟩).trans k
end Shares

theorem few_bad (n : ℕ) (p : ℕ → Bool) (P : Fin n → Prop) [DecidablePred P] (h : ∀ i : Fin n, ¬ P i → p i) :
    n ≤ ((List.range n).filter p).length + #{i | P i} := by
  have a : #{i | P i} + #{i | ¬ P i} = n := (card_filter_add_card_filter_not ..).trans (by simp)
  have b : #{i | ¬ P i} ≤ #((List.range n).filter p).toFinset :=
    card_le_card_of_injOn Fin.val (fun i hi => by simpa using h i (by simpa using hi)) fun _ _ _ _ e => Fin.ext e
  have := List.toFinset_card_le ((List.range n).filter p)
  omega
/-- True squares with at most 32 zeros give a secret. -/
theorem keyed_of (q : List F) (V : Fin 8224 → F) (sq : ∀ i : Fin 8224, q.getD i.val 0 = V i * V i) (P : Fin 8224 → Prop)
    [DecidablePred P] (hP : ∀ i, ¬ P i → V i ≠ 0) (few : ¬ 33 ≤ #{i | P i}) : (secretWith [] q).isSome := by
  have a : ∀ i < 8224, q.getD i 0 = 0 ∨ HasRoot (q.getD i 0) := fun i hi => by
    rw [show q.getD i 0 = _ from sq ⟨i, hi⟩]
    exact (Classical.em _).imp_right Refine.Seed.Proof.VarveKeys.hasRoot_sq
  have b := few_bad 8224 (fun i => q.getD i 0 ≠ 0 ∧ HasRoot (q.getD i 0)) P fun i c => by
    have ne := mul_self_ne_zero.2 (hP i c)
    rw [sq i]
    exact decide_eq_true ⟨ne, Refine.Seed.Proof.VarveKeys.hasRoot_sq ne⟩
  unfold secretWith
  dsimp only
  rw [if_pos ⟨a, le_of_add_le_add_right (a := #{i | P i}) (le_trans (by omega) b)⟩]
  rfl

variable {st : setup.Setup} {G : BatchTop.Given st}
instance : Nonempty (CDraws G) := inferInstance

/-! ## Ciphertexts -/

/-- The joins of the batch, and the cell of the coins with which i encapsulates to l. -/
def joinsOf (y : Y G) : F → Option (Block 1568) := (goesOn y fun _ => none).on (goesOn y fun _ => none).ek
def coinAt (y : Y G) (i l : F) : _root_.Seed.Phase.Real.CoinAt F Key (Block 1568) st.f.val :=
  (((0, G.first), joinsOf y), i, y.1.1 (0, G.first) i, l)
def keyAt (y : Y G) (l : F) : Block 1568 := ((kem G).keygen (y.1.2.1 ((0, G.first), l, y.1.1 (0, G.first) l))).1
def ctAt (y : Y G) (i l : F) : Ct := ((kem G).encaps (keyAt y l) (y.1.2.2 (coinAt y i l))).1

theorem in_A {y : Y G} {l : F} (h : l ∈ (goes y).A) : l ∈ committee st := by
  simp only [Goes.A, mem_sdiff] at h; exact h.1
theorem dealt_ct {y : Y G} {i l : F} {p} (h : p ∈ dealt y i l) : l ∈ committee st ∧ p.1 = ctAt y i l := by
  replace h : _root_.Seed.Phase.parts (goes y).q (goes y).H (goes y).fr i ((goes y).seed i) l = some p := h
  unfold _root_.Seed.Phase.parts at h
  split_ifs at h with c
  have c' : l ∈ (goes y).A := by simp only [mem_erase] at c; exact c.2
  rw [_root_.Seed.Phase.capsule, show (goes y).fr.joins l = _ from Goes.on_pos _ c', Option.map_some, Option.map_some] at h
  cases h
  exact ⟨in_A c', rfl⟩

theorem pair_odds (ok : Ok G) {δ : ℝ} (hδ : Scattered G δ) {i l i' l' : F} (ne : (i, l) ≠ (i', l')) :
    share (fun z : CDraws G => ctAt z.1 i l = ctAt z.1 i' l') ≤ δ := by
  refine share_lens (fun z : CDraws G => z.1.1.2.2 (coinAt z.1 i l)) (fun z d =>
    (((z.1.1.1, z.1.1.2.1, Function.update z.1.1.2.2 (coinAt z.1 i l) d), z.1.2), z.2))
    (fun z d => show Function.update z.1.1.2.2 (coinAt z.1 i l) d (coinAt z.1 i l) = d from Function.update_self ..)
    (fun z d => ?_) _ fun z => ?_
  · show (((z.1.1.1, z.1.1.2.1, Function.update (Function.update z.1.1.2.2 (coinAt z.1 i l) d) (coinAt z.1 i l)
      (z.1.1.2.2 (coinAt z.1 i l))), z.1.2), z.2) = z
    rw [Function.update_idem, Function.update_eq_self]
  · refine le_of_eq_of_le (congrArg share (funext fun d => ?_))
      (hδ (keyAt z.1 l) (ctAt z.1 i' l') (BatchTop.Proof.Cells.valid_key ok _))
    show (((kem G).encaps (keyAt z.1 l) (Function.update z.1.1.2.2 (coinAt z.1 i l) d (coinAt z.1 i l))).1 =
      ((kem G).encaps (keyAt z.1 l') (Function.update z.1.1.2.2 (coinAt z.1 i l) d (coinAt z.1 i' l'))).1) = _
    rw [Function.update_self, Function.update_of_ne fun e => ne (Prod.ext (congrArg (·.2.1) e).symm (congrArg (·.2.2.2) e).symm)]
    rfl

/-- Two parts of the dealings share a ciphertext with chance N^4 δ at most. -/
theorem distinct_odds (ok : Ok G) {δ : ℝ} (hδ : Scattered G δ) (_ : G.first = ∅) :
    share (fun z : CDraws G => ¬ Distinct z.1) ≤ st.n.val ^ 4 * δ := by
  have h0 := BatchTop.Proof.Twins.share_nonneg ok hδ
  have k := share_union (Ω := CDraws G) ((committee st ×ˢ committee st) ×ˢ (committee st ×ˢ committee st))
    (fun v z => v.1 ≠ v.2 ∧ ctAt z.1 v.1.1 v.1.2 = ctAt z.1 v.2.1 v.2.2) (δ := δ) fun v _ => by
      by_cases c : v.1 = v.2
      · exact (share_imp (E' := fun _ => False) fun _ h => h.1 c).trans (by simpa [share] using h0)
      · exact (share_imp fun _ h => h.2).trans (pair_odds ok hδ c)
  have n : #(committee st) = st.n.val := by
    rw [Batch.Proof.committee_eq ok.2.1.2.1, Session.Proof.card_committee ok.2.1.2.1]
  simp only [card_product, n] at k
  refine ((share_imp fun z h => ?_).trans k).trans_eq (by push_cast; ring)
  unfold Distinct at h
  push_neg at h
  obtain ⟨i, hi, i', hi', l, l', p, hp, p', hp', e, ne⟩ := h
  obtain ⟨a1, a2⟩ := dealt_ct hp
  obtain ⟨b1, b2⟩ := dealt_ct hp'
  refine ⟨((i, l), (i', l')), by simp only [mem_product]; exact ⟨⟨hi, a1⟩, hi', b1⟩, fun c => ne ?_, a2.symm.trans (e.trans b2)⟩
  cases c
  exact Option.mem_unique hp hp'

/-! ## Values -/

theorem mem_A (h0 : G.first = ∅) {y : Y G} {l : F} (h : l ∈ committee st) : l ∈ (goes y).A := by
  simp only [Goes.A, mem_sdiff]
  exact ⟨h, by rw [show (goes y).X = G.first from rfl, h0]; exact notMem_empty _⟩

/-- Each shared value is 0 with chance 1/3329 at most. -/
theorem zero_odds (ok : Ok G) (h0 : G.first = ∅) (v : Fin (keys st * 8268)) :
    share (fun z : CDraws G => (goes z.1).values 0 v = 0) ≤ 1 / 3329 := by
  have one : (1 : F) ∈ committee st :=
    (Batch.Proof.mem_committee' ok.2.1.2.1).2 (by have := ok.2.1.1; rw [ZMod.val_one]; omega)
  let cell (y : Y G) : (frame G).τ.Run × F × Key × Batch.Places st :=
    (((0, G.first), joinsOf y), (1 : F), y.1.1 (0, G.first) 1, ((goes y).q.place (goes y).A v).1)
  refine share_lens (fun z : CDraws G => z.1.2.1.1 (cell z.1).1 1 (cell z.1).2.2.1 (cell z.1).2.2.2) (fun z d =>
    ((z.1.1, (fun r i s c => if (r, i, s, c) = cell z.1 then d else z.1.2.1.1 r i s c, z.1.2.1.2), z.1.2.2), z.2))
    (fun z d => if_pos rfl) (fun z d => ?_) _ fun z => ?_
  · refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)) rfl
    funext r i s c
    show (if (r, i, s, c) = cell z.1 then z.1.2.1.1 (cell z.1).1 1 (cell z.1).2.2.1 (cell z.1).2.2.2 else
      if (r, i, s, c) = cell z.1 then d else z.1.2.1.1 r i s c) = z.1.2.1.1 r i s c
    split_ifs with e
    · rw [← e]; cases (congrArg (·.2.1) e : i = 1); rfl
    · rfl
  · refine le_of_le_of_eq (Keyed.share_one _ (fun d d' e => ?_) 0) (by rw [ZMod.card]; norm_num)
    have sum : ∀ d : F, (goes (G := G) (z.1.1, (fun r i s c => if (r, i, s, c) = cell z.1 then d else z.1.2.1.1 r i s c,
        z.1.2.1.2), z.1.2.2)).values 0 v = d + ∑ i ∈ (goes z.1).A.erase 1, i ^ ((goes z.1).q.place (goes z.1).A v).2 *
          z.1.2.1.1 (cell z.1).1 i (z.1.1.1 (0, G.first) i) (cell z.1).2.2.2 := fun d => by
      rw [Goes.values_zero]
      show ∑ i ∈ (goes z.1).A, i ^ ((goes z.1).q.place (goes z.1).A v).2 *
        (if ((cell z.1).1, i, z.1.1.1 (0, G.first) i, (cell z.1).2.2.2) = cell z.1 then d else
          z.1.2.1.1 (cell z.1).1 i (z.1.1.1 (0, G.first) i) (cell z.1).2.2.2) = _
      rw [← add_sum_erase _ _ (mem_A h0 one), if_pos rfl, one_pow, one_mul]
      refine congrArg (d + ·) (sum_congr rfl fun i hi => ?_)
      rw [if_neg fun c => (mem_erase.1 hi).1 (congrArg (·.2.1) c)]
    exact add_right_cancel ((sum d).symm.trans (e.trans (sum d')))

/-- The list of the squares holds the squares of the shared values. -/
theorem squares_at (hs : SetupOk st) (y : Y G) {i : ℕ} (hi : i < keys st * 8224) :
    (squaresList (st := st) (goes y).y).getD i 0 =
      (goes y).values 0 ⟨i, hi.trans_le (Nat.mul_le_mul_left _ (by norm_num))⟩ ^ 2 := by
  have w0 : 0 < width st := Batch.Proof.width_pos (fun e => by simp [e] at hi)
  have lt : i / width st < st.f.val + 1 := by
    have := Nat.lt_div_mul_add (a := keys st * 8224 + st.f.val) (b := st.f.val + 1) (by omega)
    rw [Nat.div_lt_iff_lt_mul w0, Nat.mul_comm]
    unfold width columnsOf
    omega
  have e : i / width st * width st + i % width st = i := Nat.div_add_mod' ..
  rw [squaresList, listAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    dif_pos ⟨lt, Nat.mod_lt _ w0⟩]
  refine (Goes.y_eq (w := goes y) (Keyed.slots hs) _).trans ?_
  show ((square st _).map _).getD 0 = _
  rw [square, dif_pos (by simpa only [e] using hi)]
  simp only [e, Option.map_some, Option.getD_some]

/-- The first 8,224 values. -/
def early (pos : 0 < keys st) (y : Y G) (i : Fin 8224) : F :=
  (goes y).values 0 ⟨i.val, i.isLt.trans_le ((Nat.le_mul_of_pos_left _ pos).trans (Nat.mul_le_mul_left _ (by norm_num)))⟩
theorem first_keyed (hs : SetupOk st) (pos : 0 < keys st) (y : Y G) (P : Fin 8224 → Prop) [DecidablePred P]
    (hP : ∀ i, ¬ P i → early pos y i ≠ 0) (few : ¬ 33 ≤ #{i | P i}) : ranks (st := st) (goes y).y ≠ [] := by
  have k := keyed_of ((squaresList (st := st) (goes y).y).drop (8224 * 0)) (early pos y) (fun i => by
    rw [Nat.mul_zero, List.drop_zero, squares_at hs y (i.isLt.trans_le (Nat.le_mul_of_pos_left _ pos)), sq, early]) P hP few
  unfold ranks
  exact List.ne_nil_of_mem (a := 0) (List.mem_filter.2 ⟨List.mem_range.2 pos, k⟩)

/-- No view gets a key with chance 1/10 at most: the first one gets a key if at most 32 of its values are 0. -/
theorem key_odds (ok : Ok G) (h0 : G.first = ∅) :
    share (fun z : CDraws G => ranks (st := st) (goes z.1).y = []) ≤ 1 / 10 := by
  have pos : 0 < keys st := Nat.pos_of_ne_zero ok.2.2.1
  have k := share_many (Ω := CDraws G) (univ : Finset (Fin 8224)) (fun i z => early pos z.1 i = 0) 33
    fun i _ => zero_odds ok h0 _
  rw [card_univ, Fintype.card_fin] at k
  have m := share_imp (E := fun z : CDraws G => ranks (st := st) (goes z.1).y = [])
    fun z h => by_contra fun few => @first_keyed st G ok.2.1 pos z.1 (fun i => early pos z.1 i = 0)
      (fun _ => propDecidable _) (fun _ c => c) few h
  push_cast at k m
  linarith

/-! ## Stand-ins -/

section StandIn
open Result Rust Keyed
/-- The first 32 bytes. -/
def head32 (c : Slice U8) : Array U8 32#usize :=
  if h : 32 ≤ c.val.length then .from (c.val.take 32) (by simp; omega) else .repeat _ 0#u8
theorem head32_ct (m : Array U8 32#usize) : head32 (ct m).slice = m := by
  have e : (ct m).slice.val = m.val ++ List.replicate 1536 0#u8 := ct_val m
  have l : m.val.length = 32 := m.property
  rw [head32, dif_pos (by rw [e, List.length_append]; omega)]
  refine Aeneas.Std.Array.ext _ _ ?_
  rw [Aeneas.Std.Array.from_val, e, List.take_left' l]
/-- The stand-ins of the honest run, with a KEM whose ciphertext is its coins and zeros, and whose shared key is its
coins. -/
abbrev echo (sk : mldsa.sign.SigningKey) (vk : mldsa.verify.PublicKey) : varve_keys.Ext := { standIn sk vk with
  ext_encapsulate := fun _ m => ok (some (ct m, ⟨m⟩))
  ext_decapsulate := fun _ c => ok (some ⟨head32 c⟩) }
def tb (st : setup.Setup) : table.Table := ⟨⟨st.sid, .repeat _ 0#u8, .new _, .new _, .new _, .new _, .repeat _ 0#u8⟩, .new _, .new _,
  .from [.repeat _ 0#u8, .repeat _ 0#u8] (by scalar_tac)⟩

/-- For each setup with a keyed view that Lengths admits, stand-ins meet Premises and the premises of the game, and under
them no key, signature or ciphertext fails. -/
theorem stand_in (big : 2 ^ 63 ≤ Usize.max) (hst : SetupOk st) (hk : keys st ≠ 0) (hl : Lengths st) :
    ∃ X : varve_keys.Ext, @Premises X ∧ ∃ G : BatchTop.Given st, @Batch.CallsAre X G.base ∧ Ok G ∧ G.first = ∅ ∧
      committee st ⊆ G.holds ∧ Passes G ∧ Scattered G (1 / 2 ^ 256) ∧ ∀ z : CDraws G,
        Keyed G (keysOf G z.2.1) ∧ (goes z.1).Exact ∧ ∀ r, (signWith G z.2.1 r).isSome := by
  obtain ⟨sk, vk, ⟨_, hsk⟩, h0, k0, s0, a0, -⟩ := Witness.stand_in st.n.val hst.1 hst.2.1 st.plan hst.2.2.2.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := h0
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := s0
  obtain ⟨k1, k2, k3, -, -⟩ := k0
  letI X := echo sk vk
  have hh : HashesReturn := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  have hs : SignReturns := ⟨s1, s2, s3, s4, s5, s6⟩
  have hm : KemReturns := ⟨k1, k2, k3, fun _ m => (spec_ok _).2 ⟨fun _ => rfl, by
    rintro _ ⟨⟩; show (ct m).val.length = 1568; rw [ct_val, ctl]⟩, fun _ _ => (spec_ok _).2 fun _ _ => rfl⟩
  have hH := calls_are hh hm hs
  have hL := laws hm hs
  obtain ⟨B, eB, hB⟩ := batches hh hH.1
  obtain ⟨v, hv, -⟩ := spec_imp_exists (Refine.Seed.Proof.Parse.head_to_bytes (tb st).head (by simp [tb]) (by simp [tb])
    (by simp [tb]) (by simp [tb]))
  obtain ⟨root, hx, -⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.root_spec hH.1.2.1 (tb st) v (by simp [tb]) hv)
  obtain ⟨outside, he⟩ := BatchTop.Proof.ext_exists X B hB
  have key : ext.phase_key (zeros .U8 2592#usize).slice = ok (some vk) := congrArg ok (if_pos (zeros_length _ 2592#usize))
  have pub : Log.PublicOk vk := (post (hs.phaseKey _) key vk rfl).2
  obtain ⟨u, ul, pair, expand⟩ : ∃ u : List ℕ, u.length = 2592 ∧ (∀ s, B.S.phasePair s = some ((sk, .MlDsa87), u)) ∧
      B.S.phaseKey u = some vk := by
    rw [eB]
    refine ⟨nats (zeros .U8 2592#usize).slice.val, (nats_length _).trans (zeros_length _ 2592#usize),
      fun s => read_ok (show ext.phase_pair _ = ok _ from rfl) _ _, ?_⟩
    simp only [calls, sl_eq, read_ok key, id]
  have sign : ∀ t c m r, ∃ x, B.S.sign (sk, t) c m r = some x ∧ (t = .MlDsa65 → x.length = 3309) := fun t c m r => by
    rw [eB]
    refine ⟨nats (zeros .U8 (match t with | .MlDsa65 => 3309#usize | _ => 4627#usize)).val, ?_, fun e => ?_⟩
    · simp only [calls, show Log.SigningOk (sk, t) from ⟨_, hsk⟩, if_true, read_ok (show ext.sign (sk, t) _ _ _ = ok _ from rfl)]
      rfl
    · subst e; exact (nats_length _).trans (zeros_length _ 3309#usize)
  have verify : ∀ k c m x, calls.verify k c m x = true := fun k c m x =>
    read_ok (show ext.verify _ _ _ _ = ok true from rfl) _ _
  have enc : ∀ k u, calls.encaps k u = (nats (ct (keyArr u)).val, u) := fun k u => by
    have e : ka u = keyArr u := by rw [← ka_eq (keyArr u), Refine.Seed.Proof.Games.key_keyArr]
    simp only [calls, e, read_ok (show ext.encapsulate _ _ = ok _ from rfl), Option.map_some, Option.getD_some,
      Refine.Seed.Proof.Games.key_keyArr]
  have dec : ∀ d u, calls.decaps d (nats (ct (keyArr u)).slice.val) = u := fun d u => by
    simp only [calls, sl_eq, read_ok (show ext.decapsulate _ _ = ok _ from rfl), Option.map_some, Option.getD_some, head32_ct,
      Refine.Seed.Proof.Games.key_keyArr]
  have back : ∀ u, ofBlock (toBlock 1568 (nats (ct (keyArr u)).val)) = nats (ct (keyArr u)).val := fun u =>
    SessionTop.Proof.Machine.ofBlock_toBlock (Log.Proof.nats_lt _) (by rw [nats_length, ct_val, ctl])
  let G : BatchTop.Given st := ⟨B, fun _ => ((sk, .MlDsa65), vk), fun _ _ _ => 0, outside, tb st, dig root, ∅, 0, committee st, st.f.val⟩
  have ok : Ok G := ⟨big, hst, hk, hl, eB ▸ hL.1, eB ▸ hL.2.1, fun K hK => ⟨(he K hK).1, by
    dsimp only [G]; rw [(he K hK).2, hx]; exact (spec_ok _).2 rfl, rfl⟩, fun _ => ⟨⟨_, hsk⟩, pub⟩, Finset.empty_subset _,
    Nat.zero_le _, le_rfl, 0, fun _ => by simp [G]⟩
  have kemEnc : ∀ ek u, G.base.S.kemValid (ofBlock ek) →
      (kem G).encaps ek u = (some (toBlock 1568 (nats (ct (keyArr u)).val)), u) := fun ek u v => by
    refine (if_pos v).trans ?_
    show (some (toBlock 1568 (B.S.encaps _ u).1), (B.S.encaps _ u).2) = _
    rw [eB, show calls.toSession.encaps _ u = _ from enc _ u]
  refine ⟨X, premises hh hm hs a0, G, hB, ok, rfl, subset_rfl, ⟨fun s c m r x hx => ?_, fun s a ha => ?_⟩,
    of_inj G fun ek v w w' h => ?_, fun z => ⟨fun i _ => ?_, fun i _ j _ _ => ?_, fun r => ?_⟩⟩
  · obtain ⟨x', e, l⟩ := sign .MlDsa65 c m r
    obtain rfl : x' = x := Option.some.inj (e.symm.trans hx)
    exact ⟨l rfl, by show B.S.verify _ _ _ _ = true; rw [eB]; exact verify ..⟩
  · obtain rfl : ((sk, .MlDsa87), u) = a := Option.some.inj ((pair s).symm.trans ha)
    exact ⟨vk, expand, fun c m r x _ => by show B.S.verify _ _ _ _ = true; rw [eB]; exact verify ..⟩
  · dsimp only at h
    rw [kemEnc ek w v, kemEnc ek w' v] at h
    have h3 := Refine.Seed.Proof.nats_injective ((back w).symm.trans ((congrArg ofBlock (Option.some.inj h)).trans (back w')))
    rw [ct_val, ct_val] at h3
    have h4 : keyArr w = keyArr w' := Aeneas.Std.Array.ext _ _ (List.append_cancel_right h3)
    rw [← Refine.Seed.Proof.Games.key_keyArr w, h4, Refine.Seed.Proof.Games.key_keyArr]
  · refine ⟨u, ?_, List.ne_nil_of_length_pos (by omega), Option.isSome_iff_exists.2 ⟨vk, expand⟩⟩
    show some (((B.S.phasePair _).map (·.2)).getD []) = _
    rw [pair]; rfl
  · show (kem G).decaps _ ((kem G).encaps (keyAt z.1 j) (z.1.1.2.2 (coinAt z.1 i j))).1 =
      ((kem G).encaps (keyAt z.1 j) (z.1.1.2.2 (coinAt z.1 i j))).2
    rw [kemEnc (keyAt z.1 j) _ (BatchTop.Proof.Cells.valid_key ok _)]
    show B.S.decaps _ (ofBlock _) = _
    rw [back, eB]
    exact dec ..
  · obtain ⟨⟨j, _ | _⟩, m, c⟩ := r
    · show (((B.S.phasePair _).map (·.1)).bind (B.S.sign · m.1 m.2 c)).isSome
      rw [pair]
      exact Option.isSome_iff_exists.2 ((sign .MlDsa87 m.1 m.2 c).imp fun _ h => h.1)
    · exact Option.isSome_iff_exists.2 ((sign .MlDsa65 m.1 m.2 c).imp fun _ h => h.1)
end StandIn

end Refine.Seed.Witness.PlayBatch
