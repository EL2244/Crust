import Refine.FrazilLarge.Proof.Commit.Places
import Refine.FrazilLarge.Proof.View
import Refine.Frazil.Proof.Commit.Add
/-! # The coordinator's sums -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil (IsDigits)
open Refine.Frazil.Proof.Commit (val_of add_val q_pos Low low_of valueAt_lt unpack_facts mapM_succ)
open Refine.Frazil.Proof.View (below_get)

/-- What read values meet. -/
theorem readParts_facts {p a j b u} (h : readParts p a j b = some u) : ∀ x ∈ u.2, x < 2 ^ p.digits.val := by
  unfold readParts at h
  split at h
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (unpack_facts hy).2
  · cases h
/-- e and d hold e₀ and d₀ plus the values u of rank j. -/
def Took (p : Profile) (a j : ℕ) (u : List ℕ × List ℕ) (e₀ d₀ e d : List U32) : Prop := e.length = 1280 ∧ d.length = 1536 ∧
  (∀ i : ℕ, (e[i]!).val = ((e₀[i]!).val + sentAt p 0 a j u.1 i) % q) ∧ ∀ i : ℕ, (d[i]!).val = ((d₀[i]!).val + sentAt p 1 a j u.2 i) % q

theorem take_spec [W : Fact Words64] (p : Profile) (a j : Usize) (b : Slice U8) (e d : Slice U32) (hp : Seated p) (ha : a.val < 2 ^ 32)
    (hj : j.val < p.terms.n.val) (le : e.val.length = 1280) (ld : d.val.length = 1536) (he : Low e.val) (hd : Low d.val) :
    commit.take p (a, j) b e d ⦃ r e' d' => match readParts p a.val j.val (bytes b.val) with
      | some u => r = .Ok () ∧ Took p a.val j.val u e.val d.val e'.val d'.val
      | none => r = .Err .Malformed ⦄ := by
  have h0 : _ ≤ 1280 := sent_le (p := p) (a := 0) (x := a.val) (j := j.val)
  have h1 : _ ≤ 1536 := sent_le (p := p) (a := 1) (x := a.val) (j := j.val)
  have dg := (sizes hp).digits
  unfold commit.take
  refine spec_bind (places_spec p 0#usize a j hp (by simp) ha hj) fun c hc => ?_
  have hc : c.val = (sentPlaces p 0 a.val j.val).length := hc
  refine spec_bind (places_spec p 1#usize a j hp (by simp) ha hj) fun c' hc' => ?_
  have hc' : c'.val = (sentPlaces p 1 a.val j.val).length := hc'
  refine spec_bind (sent_bytes_spec p a j hp ha hj) fun n hn => ?_
  have at0 {T : Type} (x y : T) : Array.index_usize (Array.make 2#usize [x, y]) 0#usize = ok x := rfl
  have at1 {T : Type} (x y : T) : Array.index_usize (Array.make 2#usize [x, y]) 1#usize = ok y := rfl
  simp only [at0, at1, bind_tc_ok]
  split
  · rename_i ne
    have : b.val.length ≠ commitBytes p a.val j.val := by rw [← hn]; simpa [UScalar.eq_equiv] using ne
    rw [readParts, if_neg (by simpa using this), spec_ok]
    rfl
  rename_i eq
  have len : b.val.length = commitBytes p a.val j.val := by rw [← hn]; simpa [UScalar.eq_equiv] using eq
  rw [readParts, if_pos (by simpa using len)]
  refine spec_bind (bytes_spec W.out c 23#usize (by omega) (by simp)) fun k hk => ?_
  have hk : k.val = wideBytes p a.val j.val := by rw [hk, hc, wideBytes]; rfl
  have : k.val ≤ b.val.length := by rw [hk, len, commitBytes]; omega
  step as ⟨s, t, ls, lt, hs, ht⟩
  refine spec_bind (take_residues_spec W.out s c (by omega)) fun r hr => ?_
  rw [hs, bytes_take, hk, hc] at hr
  generalize hu : unpackQ _ _ = u at hr ⊢
  rcases u with _ | u <;> rcases r with v | err <;> simp only [Matches, orElse] at hr
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.bind_some]
  refine spec_bind (take_values_spec W.out t c' p.digits (by omega) (by omega)) fun r' hr' => ?_
  rw [ht, bytes_drop, hk, hc'] at hr'
  generalize hu' : unpack _ _ _ = u' at hr' ⊢
  rcases u' with _ | u' <;> rcases r' with v' | err <;> simp only [Matches, orElse] at hr'
  · subst hr'
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [bind_tc_ok, Option.map_some]
  have f := Option.filter_eq_some_iff.1 hu
  have f1 := unpack_facts f.1
  have f2 : ∀ x ∈ u, x < q := by simpa using f.2
  have f3 := unpack_facts hu'
  have small : 2 ^ p.digits.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) dg.2
  have hr : nats v.val = u := hr
  have hr' : nats v'.val = u' := hr'
  refine spec_bind (spread_spec p 0#usize a j v.deref e hp (by simp) ha hj (by rw [deref_val, ← nats_length, hr]; exact f1.1) le he
    (low_of (by rw [deref_val, hr]; exact f2))) fun e' ⟨l1, e1⟩ => ?_
  refine spec_bind (spread_spec p 1#usize a j v'.deref d hp (by simp) ha hj (by rw [deref_val, ← nats_length, hr']; exact f3.1) ld hd
    (low_of (by rw [deref_val, hr']; exact fun x hx => (f3.2 x hx).trans_le (small.trans (by decide))))) fun d' ⟨l2, e2⟩ => ?_
  rw [deref_val, hr] at e1
  rw [deref_val, hr'] at e2
  exact (spec_ok _).2 ⟨rfl, l1, l2, e1, e2⟩

theorem middle_spec (p : Profile) (d w : Slice U32) (hp : Sizes p) (ld : d.val.length = 1536) (lw : w.val.length = 1536) (hw : Low w.val) :
    commit.middle p d w ⦃ r => r.val.length = 1536 ∧ ∀ i < 1536, (r.val[i]!).val =
      ((w.val[i]!).val + middle p.digits.val (panelSize p 1) (d.val[i]!).val) % q ⦄ := by
  have dg := hp.digits
  have pn := hp.panels 1 (by omega)
  have := hp.n
  have small : 2 ^ p.digits.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) dg.2
  have pos := Nat.two_pow_pos p.digits.val
  have Q := Refine.Mldsa.Q_val
  unfold commit.middle commit.middle_loop
  refine spec_mono (Gr.each_loop _ (fun i (y : U32) => y.val = ((w.val[i]!).val + middle p.digits.val (panelSize p 1) (d.val[i]!).val) % q)
    _ _ (by simp) ?_ ?_) fun r ⟨l, e, _⟩ => ⟨l.trans lw, fun i hi => e i (by simpa [lw] using hi)⟩
  · intro i it it' y hi nx l e
    have hi : i.val < 1536 := by simpa [lw] using hi
    simp only [commit.middle_loop.body, nx, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨one, h1⟩
    have h1 : one.val = 2 ^ p.digits.val := by rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]; simp [U32.size, U32.numBits]; omega
    step as ⟨m, hm⟩
    have low : (UScalar.cast .U64 (x &&& m)).val = (d.val[i.val]!).val % 2 ^ p.digits.val := by
      rw [U32.cast_U64_val_eq, Scalar.and_low (by rw [hm, h1]), hx, getElem!_pos]
    have lt := Nat.mod_lt (d.val[i.val]!).val pos
    step as ⟨t, ht⟩
    step as ⟨n, hn⟩
    have en : (UScalar.cast .U64 n).val = panelSize p 1 := by rw [usize_cast_u64, panelSize, nats_getD!, hn, getElem!_pos]
    step as ⟨tw, htw⟩
    step as ⟨u, hu⟩
    have eq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by rw [U32.cast_U64_val_eq, Q]
    step as ⟨v, hv⟩
    step as ⟨one', h1'⟩
    have h1' : one'.val = 2 ^ p.digits.val := by rw [h1', Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]; simp [U64.size, U64.numBits]; omega
    step as ⟨s, hs⟩
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    have ez : z.val = middle p.digits.val (panelSize p 1) (d.val[i.val]!).val := by
      rw [hz, Nat.shiftRight_eq_div_pow, hs, hv, eq, htw, ht, low, en, h1', hk, middle]
    have zb : z.val < 2 ^ 52 := by rw [hz, Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt (by rw [hs, hv, eq]; omega)
    refine spec_bind (Refine.Mldsa.reduce_spec z zb) fun c hc => ?_
    have eu : u = w.val[i.val]! := by rw [hu, ← e, getElem!_pos]
    refine spec_bind (add_val u c (eu ▸ hw _) (hc ▸ Nat.mod_lt _ q_pos)) fun r hr => ?_
    step as ⟨o, ho⟩
    exact ⟨r, by rw [hr, hc, eu, ez]; exact Nat.add_mod_mod .., by rw [ho]⟩
  · intro it it' y nx
    simp [commit.middle_loop.body, nx]

/-- The sums over the first k ranks. -/
def Summed (p : Profile) (a k : ℕ) (v : List (List ℕ × List ℕ)) (e d : List U32) : Prop := v.length = k ∧ e.length = 1280 ∧ d.length = 1536 ∧
  (∀ i : ℕ, (e[i]!).val = (∑ j ∈ Finset.range k, sentAt p 0 a j v[j]!.1 i) % q) ∧
  (∀ i : ℕ, (d[i]!).val = (∑ j ∈ Finset.range k, sentAt p 1 a j v[j]!.2 i) % q) ∧ ∀ j < k, ∀ i, sentAt p 1 a j v[j]!.2 i < 2 ^ p.digits.val
theorem Summed.step {p a k v e d e' d' u b} (h : Summed p a k v e d) (hu : readParts p a k b = some u) (t : Took p a k u e d e' d') :
    Summed p a (k + 1) (v ++ [u]) e' d' := by
  obtain ⟨l, -, -, h1, h2, h3⟩ := h
  have old (j : ℕ) (hj : j < k) : (v ++ [u])[j]! = v[j]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l ▸ hj)]
  have new : (v ++ [u])[k]! = u := by simp [← l]
  refine ⟨by simp [l], t.1, t.2.1, fun i => ?_, fun i => ?_, fun j hj i => ?_⟩
  · rw [t.2.2.1, h1, Nat.mod_add_mod, Finset.sum_range_succ, new]
    exact congrArg (fun z => (z + _) % q) (Finset.sum_congr rfl fun j hj => by rw [old j (Finset.mem_range.1 hj)])
  · rw [t.2.2.2, h2, Nat.mod_add_mod, Finset.sum_range_succ, new]
    exact congrArg (fun z => (z + _) % q) (Finset.sum_congr rfl fun j hj => by rw [old j (Finset.mem_range.1 hj)])
  · by_cases c : j < k
    · rw [old j c]; exact h3 j c i
    · rw [show j = k by omega, new]; exact valueAt_lt (Nat.two_pow_pos _) (readParts_facts hu)
theorem places0 : Array.index_usize profile.PLACES 0#usize = ok 1280#usize := by unfold profile.PLACES; rfl
theorem places1 : Array.index_usize profile.PLACES 1#usize = ok 1536#usize := by unfold profile.PLACES; rfl

variable [X : frazil.Ext]
theorem sums : Sums := by
  intro hX g p a parts hg part ha hl
  have : Fact Words64 := ⟨hX.words⟩
  have hp : Seated p := ⟨_, hg.row, part⟩
  have sz := sizes hp
  have := sz.n
  unfold commit.add commit.add_loop
  simp only [places0, places1, bind_tc_ok]
  step as ⟨e, he⟩
  step as ⟨d, hd⟩
  let f (j : ℕ) := readParts p a.val j (owned parts.val)[j]!
  let I (k : ℕ) (s : alloc.vec.Vec U32 × alloc.vec.Vec U32 × core.result.Result Unit Abort) : Prop := match (List.range k).mapM f with
    | some v => s.2.2 = .Ok () ∧ Summed p a.val k v s.1.val s.2.1.val
    | none => s.2.2 = .Err .Malformed
  have zero (n i : ℕ) : ((List.replicate n 0#u32)[i]!).val = 0 := by
    by_cases c : i < n
    · rw [getElem!_pos _ i (by simpa using c)]; simp
    · rw [getElem!_neg _ i (by simpa using c)]; rfl
  refine spec_bind (index_loop _ I (I p.terms.n.val) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · exact ⟨rfl, rfl, by rw [he, List.length_replicate], by rw [hd, List.length_replicate], fun i => by rw [he, zero]; rfl,
      fun i => by rw [hd, zero]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro j it it' ⟨x, y, r⟩ hj nx hI
    simp only [commit.add_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    simp only [I, mapM_succ] at hI ⊢
    cases hm : (List.range j.val).mapM f with
    | none =>
      rw [hm] at hI
      obtain rfl : r = _ := hI
      simp [core.result.Result.is_ok]
    | some v =>
      rw [hm] at hI
      obtain ⟨rfl, hs⟩ : r = _ ∧ _ := hI
      simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Option.bind_some]
      step as ⟨b, hb⟩
      have low {l : List U32} {F : ℕ → ℕ} (h : ∀ i : ℕ, (l[i]!).val = F i % q) : Low l := fun i => h i ▸ Nat.mod_lt _ q_pos
      refine spec_bind (take_spec p a j b.deref _ _ hp ha hj hs.2.1 hs.2.2.1 (low hs.2.2.2.1) (low hs.2.2.2.2.1))
        fun ⟨r, e', d'⟩ ht => ?_
      have eb : f j.val = readParts p a.val j.val (bytes b.deref.val) := by
        simp only [f, owned, deref_val, hb]
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_map]
      rw [eb]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      cases hu : readParts p a.val j.val (bytes b.deref.val) with
      | none => simp only [hu] at ht; exact ht
      | some u => simp only [hu] at ht; exact ⟨ht.1, hs.step hu ht.2⟩
  · rintro it it' ⟨x, y, r⟩ nx hI
    simp only [commit.add_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hI⟩
  rintro ⟨x, y, r⟩ hI
  simp only [I] at hI
  unfold addParts
  cases hm : (List.range p.terms.n.val).mapM f with
  | none =>
    rw [hm] at hI
    obtain rfl : r = _ := hI
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, orElse]
  | some v =>
    rw [hm] at hI
    obtain ⟨rfl, -, lx, ly, ex, ey, small⟩ : r = _ ∧ _ := hI
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, Option.map_some, orElse,
      if_true, Nat.one_ne_zero, if_false]
    set E : Vec 5 Common.Fq := fun i => (∑ j ∈ Finset.range p.terms.n.val, sentAt p 0 a.val j v[j]!.1 i.val : ℕ) with hE
    have bx : Below Common.q x.val E := below_get.2 ⟨lx, fun i => by simp only [hE]; rw [ex, ZMod.val_natCast]⟩
    refine spec_bind (((picks_holds hX).2 g hg).2.1 x.deref E (by rwa [deref_val])) fun w hw => ?_
    obtain ⟨lw, ew⟩ := below_get.1 hw
    have low : Low w.val := fun i => by
      by_cases c : i < 6 * 256
      · exact (ew ⟨i, c⟩).trans_lt (ZMod.val_lt _)
      · rw [getElem!_neg w.val i (by omega)]; exact q_pos
    refine spec_bind (middle_spec p y.deref _ sz (by rwa [deref_val]) lw low) fun s ⟨ls, es⟩ => ?_
    refine spec_bind ((picks_holds hX).1 _ (fun i => (middle p.digits.val (panelSize p 1)
      (∑ j ∈ Finset.range p.terms.n.val, sentAt p 1 a.val j v[j]!.2 i.val) : ℕ) + (matrix g).app E i)
      (below_get.2 ⟨by rwa [deref_val], fun i => ?_⟩)) fun o ho => (spec_ok _).2 ⟨bx, ho⟩
    have bound : ∑ j ∈ Finset.range p.terms.n.val, sentAt p 1 a.val j v[j]!.2 i.val < q := by
      have := Finset.sum_le_card_nsmul (Finset.range p.terms.n.val) (fun j => sentAt p 1 a.val j v[j]!.2 i.val) (2 ^ 13) fun j hj =>
        (small j (Finset.mem_range.1 hj) _).le.trans (Nat.pow_le_pow_right (by omega) sz.digits.2)
      rw [Finset.card_range, smul_eq_mul] at this
      show _ < 8380417
      omega
    rw [deref_val] at es ⊢
    refine (es i.val i.isLt).trans ?_
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod, Nat.add_comm, ← ew i]
    exact congrArg (fun z => (middle p.digits.val (panelSize p 1) z + (w.val[i.val]!).val) % q) ((ey i.val).trans (Nat.mod_eq_of_lt bound))

end Refine.FrazilLarge.Commit
