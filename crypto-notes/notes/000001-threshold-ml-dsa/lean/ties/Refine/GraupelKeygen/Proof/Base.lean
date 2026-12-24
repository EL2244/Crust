import Refine.GraupelKeygen.Proof.Defs
import Refine.GraupelFhe.Main
import Refine.Graupel.Proof.WireRead
import Refine.GraupelReshare.Proof.Values
import Graupel.Keygen.Checks.Main
/-! # Places, the tables of rows and claims, and small calls -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

/-! ## Lists -/
omit X in @[simp] theorem upTo_length {α : Type} (n) (f : ℕ → α) : (upTo n f).length = n := by simp [upTo]
omit X in @[simp] theorem upTo_getElem {α : Type} (n) (f : ℕ → α) (i) (h : i < (upTo n f).length) : (upTo n f)[i] = f i := by simp [upTo]
omit X in theorem upTo_succ {α : Type} (n) (f : ℕ → α) : upTo (n + 1) f = upTo n f ++ [f n] := by simp [upTo, List.range_succ]
omit X in theorem upTo_congr {α : Type} {n} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : upTo n f = upTo n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
omit X in theorem upTo_add {α : Type} (m n) (f : ℕ → α) : upTo (m + n) f = upTo m f ++ upTo n fun i => f (m + i) := by
  simp [upTo, List.range_add, Function.comp_def]

/-! ## Places -/
omit X in theorem consts : draws.places.MAIN.val = 61440 ∧ draws.places.OPENING.val = 15360 ∧ draws.places.LOCK_KEY.val = 960 ∧
    draws.places.LOCK_KEYS.val = 5 ∧ draws.places.SIGNING.val = 2816 ∧ draws.places.GAMMA.val = 128 ∧
    draws.places.LONG_GROUPS.val = 51 ∧ draws.places.SEED_GROUPS.val = 3 ∧ draws.places.PROJECTION.val = 512 ∧
    draws.places.DIGITS.val = 4364 ∧ claims.ON_SHARES_EACH.val = 10 ∧ graupel_fhe.opening.LIMBS.val = 6 ∧ claims.COIN.val = 12 ∧
    claims.ON_T.val = 6 := by
  simp [global_simps]
omit X in @[step] theorem ok_spec : draws.places.OK ⦃ r => r.start.val = 122880 ∧ r.end.val = 138240 ⦄ := by
  have := consts; unfold draws.places.OK; step*; scalar_tac
omit X in @[step] theorem sk2_spec : draws.places.SK2 ⦃ r => r.start.val = 61440 ∧ r.end.val = 122880 ⦄ := by
  have := consts; unfold draws.places.SK2; step*
omit X in @[step] theorem g_spec : draws.places.G ⦃ r => r.start.val = 138240 ∧ r.end.val = 143040 ⦄ := by
  have := consts; unfold draws.places.G; step*
omit X in @[step] theorem gok_spec : draws.places.G_OK ⦃ r => r.start.val = 143040 ∧ r.end.val = 219840 ⦄ := by
  have := consts; unfold draws.places.G_OK; step*
omit X in @[step] theorem s_spec : draws.places.S ⦃ r => r.start.val = 219840 ∧ r.end.val = 222656 ⦄ := by
  have := consts; unfold draws.places.S; step*
omit X in @[step] theorem a_spec : draws.places.A ⦃ r => r.start.val = 222656 ∧ r.end.val = 222784 ⦄ := by
  have := consts; unfold draws.places.A; step*
omit X in @[step] theorem secrets_spec : draws.places.SECRETS ⦃ n => n.val = 222784 ⦄ := by
  have := consts; unfold draws.places.SECRETS; step*
omit X in @[step] theorem groups_count_spec : draws.places.GROUPS ⦃ n => n.val = 54 ⦄ := by
  have := consts; unfold draws.places.GROUPS; step*
omit X in @[step] theorem bare_m_spec : draws.places.BARE_M ⦃ r => r.start.val = 0 ∧ r.end.val = 28672 ⦄ := by
  have := consts; unfold draws.places.BARE_M; step*
omit X in @[step] theorem bare_m2_spec : draws.places.BARE_M2 ⦃ r => r.start.val = 28672 ∧ r.end.val = 29184 ⦄ := by
  have := consts; unfold draws.places.BARE_M2; step*
omit X in @[step] theorem bare_m3_spec : draws.places.BARE_M3 ⦃ r => r.start.val = 29184 ∧ r.end.val = 29696 ⦄ := by
  have := consts; unfold draws.places.BARE_M3; step*
omit X in @[step] theorem bare_n_spec : draws.places.BARE_N ⦃ r => r.start.val = 29696 ∧ r.end.val = 34060 ⦄ := by
  have := consts; unfold draws.places.BARE_N; step*
omit X in @[step] theorem bare_gamma_spec : draws.places.BARE_GAMMA ⦃ r => r.start.val = 34060 ∧ r.end.val = 34188 ⦄ := by
  have := consts; unfold draws.places.BARE_GAMMA; step*
omit X in @[step] theorem bare_spec : draws.places.BARE ⦃ n => n.val = 34188 ⦄ := by
  have := consts; unfold draws.places.BARE; step*
omit X in @[step] theorem bare_at_spec : claims.BARE_AT ⦃ n => n.val = 222786 ⦄ := by
  have := consts; unfold claims.BARE_AT; step*
omit X in @[step] theorem on_shares_count_spec : claims.ON_SHARES ⦃ n => n.val = 60 ⦄ := by
  have := consts; unfold claims.ON_SHARES; step*
omit X in @[step] theorem all_groups_spec : projection.ALL_GROUPS ⦃ n => n.val = 55 ⦄ := by
  have := consts; unfold projection.ALL_GROUPS; step*
omit X in @[step] theorem point_spec : rounds.POINT ⦃ n => n.val = 15420 ⦄ := by
  have := consts; unfold rounds.POINT; step*
omit X in @[step] theorem point_bytes_spec : rounds.POINT_BYTES ⦃ n => n.val = 323820 ⦄ := by
  unfold rounds.POINT_BYTES; step as ⟨n, hn⟩
  exact spec_mono (Refine.GraupelReshare.length_any n (by omega)) fun r h => by omega
omit X in @[step] theorem forms_count_spec : late.FORMS ⦃ n => n.val = 5390 ⦄ := by
  have := consts; unfold late.FORMS; step*

/-! ## Facts on the tables -/
deriving instance DecidableEq for graupel_keygen.graupel_fhe.table.RowKind
omit X in theorem shapes_length : shapes.length = 72 := by decide +kernel
/-- The place of the first error of a row, by recursion. -/
def filled : ℕ → ℕ | 0 => 0 | r + 1 => filled r + if (shape r).kind = .Seed then 0 else (shape r).count
omit X in theorem offset_eq (r : ℕ) : offset r = if (shape r).kind = .Seed then 61440 * (51 + (shape r).number) else filled r := by
  have : ∀ r, ∑ i ∈ Finset.range r with (shape i).kind ≠ .Seed, (shape i).count = filled r := fun r => by
    induction r with
    | zero => simp [filled]
    | succ r ih => rw [Finset.sum_filter] at ih ⊢; rw [Finset.sum_range_succ, ih, filled]; split <;> simp_all
  rw [offset, ← this]; congr
omit X in theorem shape_fine : ∀ r < 72, (shape r).primes.Nodup ∧ (shape r).primes.length ≤ 34 ∧ (shape r).number < 20 ∧
    (∀ p ∈ (shape r).primes, p ∈ chainPrimes) ∧ (shape r).count = (if r < 24 then 15360 else 61440) ∧
    offset r + (shape r).count ≤ 54 * 61440 ∧ offset r % 15360 = 0 := by
  simp only [offset_eq]; decide +kernel
omit X in theorem prime_chain : List.ofFn prime = chainPrimes := by decide +kernel
omit X in theorem chain_fine : ∀ p ∈ q :: chainPrimes, p.Prime ∧ 2 ^ 22 < p ∧ p < 2 ^ 30 := by
  have h : ∀ p ∈ q :: chainPrimes, 2 ^ 22 < p ∧ p < 2 ^ 30 := by decide +kernel
  refine fun p hp => ⟨?_, h p hp⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · norm_num
  · rw [← prime_chain, List.mem_ofFn] at hp
    obtain ⟨l, rfl⟩ := hp
    exact (Graupel.Keygen.Checks.counts.1 l).1
omit X in theorem primeQ_eq (l : Fin 6) : primeQ l = GraupelFhe.prime l := by revert l; decide +kernel
omit X in theorem targets_length : targets.length = 248 := by decide +kernel
omit X in theorem target_fine : ∀ c < 248, (target c).p ∈ q :: chainPrimes ∧ 15 ≤ (target c).digits ∧ (target c).digits ≤ 19 ∧
    (188 ≤ c → (target c).digits = 18) := by decide +kernel
omit X in theorem firstDigit_succ (c : ℕ) : firstDigit (c + 1) = firstDigit c + (target c).digits := Finset.sum_range_succ _ _
omit X in theorem firstDigit_end : firstDigit 188 = 3284 ∧ firstDigit 248 = 4364 := by decide +kernel
omit X in theorem flat_length (d : ℕ → ℕ) {α : Type} (g : ℕ → ℕ → α) (n : ℕ) :
    ((List.range n).flatMap fun c => upTo (d c) (g c)).length = ∑ i ∈ Finset.range n, d i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]; simp
omit X in theorem flat_getD (d : ℕ → ℕ) {α : Type} (g : ℕ → ℕ → α) (z : α) {n c j : ℕ} (hc : c < n) (hj : j < d c) :
    ((List.range n).flatMap fun c => upTo (d c) (g c)).getD (∑ i ∈ Finset.range c, d i + j) z = g c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · rw [List.getD_append _ _ _ _ ?_, ih h]
      have := Finset.sum_le_sum_of_subset (f := d) (Finset.range_subset_range.2 (show c + 1 ≤ n from h))
      rw [Finset.sum_range_succ] at this
      rw [flat_length]; omega
    · rw [List.getD_append_right _ _ _ _ (by rw [flat_length]; omega), flat_length]
      simp [List.getD_eq_getElem?_getD, hj]
omit X in theorem ofDigit_first {c j} (hc : c < 248) (hj : j < (target c).digits) : ofDigit (firstDigit c + j) = (c, j) :=
  flat_getD (fun c => (target c).digits) (fun c j => (c, j)) (0, 0) hc hj
omit X in theorem limbForms_size : limbForms.length = 1396 ∧ len limbForms < 2 ^ 29 ∧ ∀ f ∈ limbForms, f.Sane ∧ f.bits ≤ 30 := by
  unfold Form.Sane; decide +kernel

/-! ## Small calls -/
omit X in @[step] theorem residues_spec (x : Slice I64) (p : U64) (hp : 2 < p.val ∧ p.val < 2 ^ 30) (hx : ∀ a ∈ x.val, |a.val| < 2 ^ 62) :
    graupel_fhe.dealer.residues x p ⦃ v => nats v.val.val = (ints x.val).map fun a : ℤ => (a : ZMod p.val).val ⦄ := by
  unfold graupel_fhe.dealer.residues
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  have hl : v.slice.val.length = x.val.length := by show v.val.length = _; simp [hv]
  refine spec_bind (GraupelFhe.reduce_slice_spec _ x p hp.1 hp.2 hl.le fun k hk => hx _ ?_) fun s hs => ?_
  · have : k < x.val.length := hl ▸ hk
    rw [getElem!_pos x.val k this]; exact List.getElem_mem _
  · rw [spec_ok]
    have h1 : s.val.length = x.val.length := hs.1.trans hl
    refine List.ext_getElem (by simpa using h1) fun k h2 h3 => ?_
    have hk : k < x.val.length := by simpa using h3
    have := hs.2 k (hl ▸ hk)
    dsimp only at this
    rw [getElem!_pos s.val k (by omega), getElem!_pos x.val k hk] at this
    simpa [nats, ints] using this
omit X in theorem take_succ_nats {ty} (x : List (UScalar ty)) {i} (h : i < x.length) : nats (x.take (i + 1)) = nats (x.take i) ++ [x[i].val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, nats_append]; rfl
omit X in @[step] theorem narrow_spec (x : Slice U64) (h : ∀ a ∈ x.val, a.val < 2 ^ 32) : upload.narrow x ⦃ v => nats v.val = nats x.val ⦄ := by
  unfold upload.narrow upload.narrow_loop
  refine index_loop _ (fun k v => nats v.val = nats (x.val.take k) ∧ k ≤ x.val.length) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, -⟩
    have hi' : i.val < x.val.length := by simpa using hi
    have hl : v.val.length = i.val := by simpa [hi'.le] using congrArg List.length hv
    have := x.property
    simp only [upload.narrow_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, by omega⟩
    have : c.val = x.val[i.val].val := by have := h _ (List.getElem_mem hi'); rw [hc, ha]; scalar_tac
    rw [take_succ_nats _ hi', hw, nats_append, hv, ← this]; rfl
  · rintro it it' v e ⟨hv, -⟩
    simp only [upload.narrow_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using hv⟩
omit X in @[step] theorem widen_spec (x : Slice U32) : upload.widen x ⦃ v => nats v.val = nats x.val ⦄ := by
  unfold upload.widen upload.widen_loop
  refine index_loop _ (fun k v => nats v.val = nats (x.val.take k) ∧ k ≤ x.val.length) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, -⟩
    have hi' : i.val < x.val.length := by simpa using hi
    have hl : v.val.length = i.val := by simpa [hi'.le] using congrArg List.length hv
    have := x.property
    simp only [upload.widen_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, by omega⟩
    have : c.val = x.val[i.val].val := by rw [hc, ha]; scalar_tac
    rw [take_succ_nats _ hi', hw, nats_append, hv, ← this]; rfl
  · rintro it it' v e ⟨hv, -⟩
    simp only [upload.widen_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using hv⟩
omit X in @[step] theorem numbers_spec (n : Usize) : claims.numbers n ⦃ v => nats v.val = List.range' 1 (n.val % 256) ⦄ := by
  unfold claims.numbers claims.numbers_loop
  step as ⟨i, hi⟩; step as ⟨m, hm⟩
  have hm' : m.val = n.val % 256 := by rw [hm]; simp [UScalar.cast_val_eq]
  refine span_loop steps8 _ (fun k v => nats v.val = List.range' 1 k) _ _ _ _ (by simp [nats]) ?_ ?_
  · rintro j it it' v - hj e hv
    have hl : v.val.length = j.val := by simpa using congrArg List.length hv
    have := usize_big
    simp only [claims.numbers_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨w, hw⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [hw, nats_append, hv, List.range'_concat]; simp [nats, ha, Nat.add_comm]
  · rintro it it' v e hv
    simp only [claims.numbers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa [hm'] using hv⟩
omit X in @[step] theorem coin_spec (p : claims.Public) (v : Public) (k : Usize) (h : Holding p.omega.val v.omega)
    (hk : 12 * (k.val + 1) ≤ v.omega.length) : claims.Public.coin p k ⦃ s => Holding s.val (v.coin k.val) ∧ (v.coin k.val).length = 12 ⦄ := by
  have hl : p.omega.val.length = v.omega.length := by simpa using congrArg List.length h
  have := p.omega.property; have := consts
  unfold claims.Public.coin
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
  step as ⟨s, hs⟩
  refine ⟨?_, by simp [Public.coin]; omega⟩
  have e1 : a.val = 12 * k.val := by scalar_tac
  have e2 : c.val - a.val = 12 := by scalar_tac
  unfold Holding at h ⊢
  simp only [Public.coin, List.map_take, List.map_drop, ← h]
  rw [hs, List.slice, e2, e1, nats, nats, List.map_take, List.map_drop]
omit X in @[step] theorem check_spec (a : Stop) (b : Bool) : error.check a b ⦃ r => r = if b then .Ok () else .Err a ⦄ := by
  cases b <;> simp [error.check]
omit X in theorem byChance : ByChance := fun a => by
  cases a with
  | Engine e => cases e <;> simp [error.Abort.by_chance, moulin_mpc.error.Abort.by_chance]
  | _ => simp [error.Abort.by_chance]
omit X in theorem size_clog {m : ℕ} (hm : 2 ≤ m) : (m - 1).size = bitsOf m := by
  refine le_antisymm (Nat.size_le.2 ?_) ((Nat.clog_le_iff_le_pow (by norm_num)).2 ?_)
  · have := Nat.le_pow_clog (b := 2) (by norm_num) m; unfold bitsOf; omega
  · have := Nat.lt_size_self (m - 1); omega
omit X in theorem pack_eq {m : ℕ} (hm : 2 ≤ m) (v : List ℕ) : Refine.Graupel.pack m v = Wire.pack (bitsOf m) v := by
  rw [Refine.Graupel.pack, size_clog hm, Wire.pack, Rust.le, List.ofFn_eq_map]
  apply List.ext_getElem <;> simp
omit X in theorem entry_eq (v : Public) {k i : ℕ} (hk : k < 512) (hi : i < 61440) :
    v.entry U k i = entryOf (U.projection v.sid (v.coin 1)) k i := by
  simp [Public.entry, Public.bits, entryOf, Fin.ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi]
end Refine.GraupelKeygen
