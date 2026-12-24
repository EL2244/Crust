import Refine.RimeEarned.Proof.Pieces.Keygen.Cells
/-! # Round 2 -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

theorem pair_key_spec (C : Computes φ) (h : Core φ y u) (hr : u.t.round = 2) (dz) (hdz : bytes dz.val = kemSeed φ u.seed) (j : U16)
    (hj : 1 ≤ j.val ∧ j.val ≤ u.t.d.ρ.N) (hne : j.val ≠ u.i) (body : Slice U8) (hb : bytes body.val = u.t.body 1 j.val)
    (hp : part (bytes y.pairs.val) (32 * (j.val - 1)) 32 = u.pair j.val) :
    keygen.KeyGen.pair_key y dz j body ⦃ a => bytes a.val = (u.second φ).1.pair j.val ⦄ := by
  obtain ⟨ei, i1, iN⟩ := h.party
  have hN := h.board.N
  have big := usize_big
  have kv := kem_val
  have len : (u.t.body 1 j.val).length = 64 + 1568 * (u.t.d.ρ.N - 1) := (h.board.lens 1 le_rfl (by omega)).2 _ hj.1 hj.2
  have first := (h.board.first (by omega)).1
  unfold keygen.KeyGen.pair_key
  step as ⟨a, ha⟩
  step as ⟨a1, h1⟩
  simp only [lift, bind_tc_ok]
  have eb : (core.convert.num.FromUsizeBool.from (decide (j < y.i))).val = if j.val < u.i then 1 else 0 := by
    rw [← ei]
    by_cases c : j < y.i
    · rw [decide_eq_true c, if_pos (show j.val < y.i.val from c)]; rfl
    · rw [decide_eq_false c, if_neg (show ¬ j.val < y.i.val from c)]; rfl
  have pa := place_among _ hN.2.2 _ iN _ hj.2 i1 hj.1 hne
  refine spec_bind (Usize.sub_spec (by rw [eb]; split_ifs <;> omega)) fun a3 h3 => ?_
  have e3 : a3.val = (u.t.d.parties.erase j.val).idxOf u.i ∧ a3.val + 2 ≤ u.t.d.ρ.N := by
    have := h3.1
    rw [eb] at this
    refine ⟨by rw [Description.parties, pa]; omega, by split_ifs at this <;> omega⟩
  refine spec_bind (Usize.mul_spec (by rw [kv]; omega)) fun a4 h4 => ?_
  refine spec_bind (Usize.add_spec (by rw [h4, kv]; simp; omega)) fun s hs => ?_
  refine spec_bind (Usize.add_spec (by rw [hs, h4, kv]; simp; omega)) fun e he => ?_
  rw [kv] at h4 he
  have hs : s.val = 64 + 1568 * a3.val := by rw [hs, h4]; rfl
  refine spec_bind (slice_part hb s e he (by omega)) fun ct hct => ?_
  refine spec_bind (C.dec _ _ (by rw [Slice.length, length_of hct]; simp [part]; omega)) fun theirs ht => ?_
  refine spec_bind (own_pair_spec h.lens.1 j hj) fun ours ho => ?_
  rw [hdz, hct, hs, e3.1] at ht
  rw [hp] at ho
  split_ifs with c
  · have c : u.i < j.val := ei ▸ c
    refine spec_mono (C.pair _ _ _ _ _ _) fun r hr => ?_
    rw [hr, h.board.d.did, first, ei, ho, ht]
    simp only [Run.second, if_pos c, min_eq_left c.le, max_eq_right c.le]; rfl
  · have c : ¬ u.i < j.val := ei ▸ c
    refine spec_mono (C.pair _ _ _ _ _ _) fun r hr => ?_
    rw [hr, h.board.d.did, first, ei, ho, ht]
    simp only [Run.second, if_neg c, min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]; rfl
theorem take_pairs_spec (C : Computes φ) (h : Core φ y u) (hp : HasPairs y.pairs.val u) (hr : u.t.round = 2) (v : Slice transcript.Entry)
    (hv : IsClosed u.t v.val) : keygen.KeyGen.take_pairs y v ⦃ y' => ∃ w : alloc.vec.Vec U8, y' = { y with pairs := w } ∧
      w.val.length = 32 * u.t.d.ρ.N ∧ HasPairs w.val (u.second φ).1 ⦄ := by
  have hN := h.board.N
  have big := usize_big
  unfold keygen.KeyGen.take_pairs
  simp only [lift, bind_tc_ok]
  refine spec_bind (C.subSeed64 _ _) fun dz hdz => ?_
  have hdz : bytes dz.val = kemSeed φ u.seed := by rw [hdz, h.seed]; rfl
  refine spec_bind (parties_spec h.board.d) fun n hn => ?_
  step as ⟨n1, hn1⟩
  unfold keygen.KeyGen.take_pairs_loop
  refine spec_bind (span_loop steps16 _ (fun k (s : alloc.vec.Vec U8 × Array U8 64#usize) => s.2 = dz ∧ s.1.val.length = 32 * u.t.d.ρ.N ∧
    ∀ j, 1 ≤ j → j ≤ u.t.d.ρ.N → j ≠ u.i → part (bytes s.1.val) (32 * (j - 1)) 32 = if j < k then (u.second φ).1.pair j else u.pair j)
    (fun w => w.val.length = 32 * u.t.d.ρ.N ∧ HasPairs w.val (u.second φ).1) _ _ _
    ⟨rfl, h.lens.1, fun j a b c => (hp j a b c).trans (if_neg (not_lt.2 a)).symm⟩ ?_ ?_) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · rintro j it it' ⟨w, z⟩ j1 j2 e ⟨rfl, l, I⟩
    have j1 : 1 ≤ j.val := j1
    dsimp only at l I
    unfold keygen.KeyGen.take_pairs_loop.body
    simp only [e, bind_tc_ok, full]
    show (if _ then _ else _ : Result _) ⦃ _ ⦄
    split_ifs with c
    · have c : j.val ≠ u.i := by rw [← h.party.1]; simpa [UScalar.eq_equiv] using c
      step as ⟨a, ha⟩
      step as ⟨a1, h1⟩
      refine spec_bind (closed_at v hv a1 (by omega)) fun x hx => ?_
      rw [hr, show a1.val + 1 = j.val by omega] at hx
      refine spec_bind (pair_key_spec C (h.withPairs w l) hr z hdz j ⟨j1, by omega⟩ c _ hx
        (by rw [I _ j1 (by omega) c, if_neg (lt_irrefl _)])) fun key hk => ?_
      step as ⟨b, hb⟩
      step as ⟨b1, e1⟩
      step as ⟨b2, e2⟩
      step as ⟨b3, e3⟩
      step as ⟨b4, e4⟩
      step as ⟨s, back, _, ls, hback⟩
      step as ⟨s3, h3⟩
      have e2 : b2.val = 32 * (j.val - 1) := by omega
      obtain ⟨k1, k2, k3⟩ := cell_set w (n := j.val - 1) (k := key.val) (by simp) (by omega)
      refine .inl ⟨_, rfl, rfl, ?_⟩
      dsimp only
      rw [hback, h3, e2, Array.val_to_slice]
      refine ⟨k1.trans l, fun m m1 m2 m3 => ?_⟩
      by_cases d : m = j.val
      · rw [d, k2, hk, if_pos (by omega)]
      · rw [k3 _ (by omega), I m m1 m2 m3]
        exact if_congr (by omega) rfl rfl
    · have c : j.val = u.i := by rw [← h.party.1]; simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 (.inl ⟨_, rfl, rfl, l, fun m m1 m2 m3 => ?_⟩)
      rw [I m m1 m2 m3]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨w, z⟩ e ⟨-, l, I⟩
    unfold keygen.KeyGen.take_pairs_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun j a b c => ?_⟩
    rw [I j a b c, if_pos (lt_max_of_lt_right (by have : j ≤ u.t.d.ρ.N := b; omega))]
/-- The sealed seeds for party l. -/
def sealedFor (φ : Fns) (u : Run) (l : ℕ) : Bytes := (u.t.d.ρ.dealt u.i l).flatMap fun m => u.sealed φ l m (u.seeds m)
omit [rime_earned.Ext] in
theorem sealed_le (l m : ℕ) (x : Bytes) : (u.sealed φ l m x).length ≤ 32 := (xor_le _ _).trans (by simp [Fns.HW])
theorem seal_for_spec (C : Computes φ) (h : Core φ y u) (hp : HasPairs y.pairs.val u) (hs : HasSeeds False y.seeds.val u) (l : U16)
    (hl : 1 ≤ l.val ∧ l.val ≤ u.t.d.ρ.N) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 25) :
    keygen.KeyGen.seal_for y l out ⦃ r => bytes r.val = bytes out.val ++ sealedFor φ u l.val ⦄ := by
  have big := usize_big
  have hN := h.board.N
  have hh := h.held_le
  unfold keygen.KeyGen.seal_for
  refine spec_bind (dealt_spec h.board.row _ (by rw [deref_val]; exact h.board.holders) _ l (by rw [h.party.1]; exact h.party.2.1))
    fun pl hpl => ?_
  rw [h.party.1] at hpl
  refine spec_bind (own_pair_spec h.lens.1 l hl) fun key hk => ?_
  have lp : pl.val.length = (u.t.d.ρ.dealt u.i l.val).length := by rw [← hpl, nats_length]
  have ld := dealt_le h.board.row u.i l.val
  unfold keygen.KeyGen.seal_for_loop sealedFor
  generalize hD : u.t.d.ρ.dealt u.i l.val = D at *
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U8 × Array U8 32#usize) => s.1 = y.seeds ∧ s.2.2 = key ∧
    bytes s.2.1.val = bytes out.val ++ (D.take k).flatMap fun m => u.sealed φ l.val m (u.seeds m)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨w, o, z⟩ ha e ⟨rfl, rfl, I⟩
    have ha : a.val < D.length := by simpa [lp] using ha
    dsimp only at I
    have md : D[a.val]! ∈ u.t.d.ρ.dealt u.i l.val := by rw [hD]; exact get_mem ha
    have mh : D[a.val]! ∈ u.held := dealt_held md
    unfold keygen.KeyGen.seal_for_loop.body
    simp only [e, bind_tc_ok, full, full_mut]
    refine spec_bind (vec_index pl a (by omega)) fun m hm => ?_
    have em : m.val = D[a.val]! := by rw [hm, nats_at _ (by omega), hpl]
    refine spec_bind (C.sealing _ _) fun x hx => ?_
    refine spec_bind (vec_index pl a (by omega)) fun m' hm' => ?_
    obtain rfl : m = m' := hm.trans hm'.symm
    refine spec_bind (held_place h m (em ▸ mh)) fun p ⟨hp1, hp2⟩ => ?_
    step as ⟨s, es⟩
    step as ⟨s', es'⟩
    have ly := h.lens.2
    refine spec_bind (vec_part rfl s s' (n := 32) es' (by rw [bytes_length]; omega)) fun c hc => ?_
    have g : u.held[p.val]! = m.val := by rw [hp1]; exact get_idxOf (em ▸ mh)
    have lc : (part (bytes y.seeds.val) s.val 32).length = 32 := by simp [part]; omega
    rw [es] at hc lc
    rw [hs _ hp2 (.inr (by rw [g, em]; exact (mem_dealt.1 md).2.2)), g] at hc lc
    refine spec_bind (pad_xor x c hx hc lc) fun r ⟨hr, _⟩ => ?_
    have b := flat_bound (D.take a.val) fun m => sealed_le (φ := φ) (u := u) l.val m (u.seeds m)
    have b2 : (D.take a.val).length ≤ 18564 := by simp; omega
    refine spec_bind (extend_bytes I hr ?_) fun o' ho' => (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
    · have := xor_le (φ.HW "seal" [bytes z.val, le 8 m.val] (32#usize).val) (u.seeds m.val)
      rw [HW_length] at this
      replace this : _ ≤ 32 := this
      rw [List.length_append, bytes_length]; omega
    · dsimp only
      rw [ho', take_flat _ _ ha, List.append_assoc, hk, hp _ hl.1 hl.2 (mem_dealt.1 md).2.1, em]; rfl
  · rintro it it' ⟨w, o, z⟩ e ⟨-, -, I⟩
    unfold keygen.KeyGen.seal_for_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [lp])] at I
theorem second_spec (C : Computes φ) (h : IsRun φ 1 y u) (hr : u.t.round = 2) (v : Slice transcript.Entry) (hv : IsClosed u.t v.val) :
    keygen.KeyGen.second y v ⦃ b y' => Makes φ 2 u y' b (u.second φ) ⦄ := by
  have big := usize_big
  have hN := h.board.N
  unfold keygen.KeyGen.second
  refine spec_bind (take_pairs_spec C h.toCore h.pairs hr v hv) ?_
  rintro _ ⟨w, rfl, lw, hw⟩
  have c0 := h.toCore.withPairs w lw
  have c : Core φ { y with pairs := w } (u.second φ).1 := ⟨c0.board, c0.seed, c0.party, c0.root, c0.held, c0.lens⟩
  have hs : HasSeeds False y.seeds.val (u.second φ).1 := fun a ha d => h.seeds a ha (d.imp_left False.elim)
  refine spec_bind (sent_spec h.board _ (by rw [h.party.1]; exact h.party.2)) fun s es => ?_
  have := sentOf_le h.board.row y.i.val (u.t.d.ρ.N + 1)
  step as ⟨s1, _⟩
  refine spec_bind (parties_spec h.board.d) fun m hm => ?_
  step as ⟨m1, hm1⟩
  have fl (l : ℕ) : (sealedFor φ (u.second φ).1 l).length ≤ 32 * 18564 :=
    (flat_bound _ fun m => sealed_le _ _ _).trans (Nat.mul_le_mul_left _ (dealt_le h.board.row _ l))
  have fr (k : ℕ) (hk : k ≤ 19) : ((List.range' 1 k).flatMap (sealedFor φ (u.second φ).1)).length ≤ 32 * 18564 * 19 :=
    (flat_le fun j _ _ => fl j).trans (Nat.mul_le_mul_left _ hk)
  unfold keygen.KeyGen.second_loop
  refine spec_bind (append_loop _ (sealedFor φ (u.second φ).1) 1#u16 m1 _ (x := []) (by simp) (by simp; omega) ?_ ?_) fun o ho => ?_
  · intro j it it' o j1 j2 e I
    have j1 : 1 ≤ j.val := j1
    unfold keygen.KeyGen.second_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (seal_for_spec C c hw hs j ⟨j1, by show _ ≤ u.t.d.ρ.N; omega⟩ o ?_) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
    have := fr (j.val - 1) (by omega)
    rw [length_of I]; simp only [List.nil_append]; exact this.trans (by norm_num)
  · intro it it' o e
    unfold keygen.KeyGen.second_loop.body
    simp only [e, bind_tc_ok]; rfl
  · have e : (u.second φ).2 = (List.range' 1 u.t.d.ρ.N).flatMap (sealedFor φ (u.second φ).1) :=
      erase_flat _ u.i (sealedFor φ (u.second φ).1) (by
        rw [sealedFor, List.flatMap_eq_nil_iff]; exact fun m hm => absurd rfl (mem_dealt.1 hm).2.1)
    rw [show m1.val - (1#u16).val = u.t.d.ρ.N by simp; omega] at ho
    refine (spec_ok _).2 ⟨by rw [e]; exact ho, by rw [e]; exact (fr _ hN.2.2).trans (by norm_num),
      ⟨c, hw, fun a ha d => hs a ha (d.imp_left (by omega)), ⟨h.opening.1, by omega⟩, h.mine, h.pledge⟩, rfl⟩
end Refine.RimeEarned.Pieces.Keygen
