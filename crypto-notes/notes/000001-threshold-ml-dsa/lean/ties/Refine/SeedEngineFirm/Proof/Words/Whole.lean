import Refine.SeedEngineFirm.Proof.Words.Calls
import Refine.SeedEngine.Proof.Images
/-! # The calls give the words -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.words (Ask Rows Swept)
open Common (Bytes)
variable {m size : ℕ} {asks : Slice Ask} {wanted : Slice Bool} {k : keys.Keys} {aes : Cipher}

theorem mul_k (a b : Weights) : (a * b).k = a.k * b.k ∧ (a * b).q = a.q * b.q ∧ (a * b).s = a.s * b.s ∧ (a * b).l 32 = a.l 32 * b.l 32 ∧ (a * b).g = a.g * b.g :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- A map that reads a ring from the weights. -/
structure Reader' {R : Type} [CommRing R] (ρ : Weights → R) : Prop where
  mul : ∀ a b, ρ (a * b) = ρ a * ρ b
  sub : ∀ a b, ρ (a - b) = ρ a - ρ b
  inv : ∀ a, ρ a⁻¹ = Ring.inverse (ρ a)
  prod : ∀ U f, ρ (prodOn U f) = ∏ u ∈ U, ρ (f u)
/-- A fact on each ring of the words gives equal weights. -/
theorem same_of {c : ℕ} (hc : c < 4) (hm : Degree m) {a b : Weights} (h : ∀ (R : Type) [CommRing R] (ρ : Weights → R), Reader' ρ →
    (∀ j u, j + 1 < 2 ^ m → u + 1 < 2 ^ m → j < 32 → u < 32 → j ≠ u → IsUnit (ρ (holderAt m j) - ρ (holderAt m u))) → ρ a = ρ b) : Same c a b :=
  ⟨fun _ => h K (·.k) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ fun j u p q _ _ ne =>
      Rings.isUnit_K (sub_ne_zero.2 fun e => ne (Nat.succ_injective (inE_inj hm p q e))),
    fun _ => h Fq (·.q) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ fun j u _ _ p p' ne =>
      Rings.isUnit_sub_q (by unfold q; omega) (by unfold q; omega) (by omega),
    fun _ => h Fs (·.s) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ fun j u _ _ p p' ne => IsUnit.mk0 _ (sub_ne_zero.2 fun e => by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e; omega),
    fun _ => h (Lam 32) (·.l 32) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ fun j u p q _ _ ne =>
      unit_digitsZ hm (by omega) p q (by omega), by omega⟩
theorem weight_in {c P U j d : ℕ} {σ} (hk : Keyed k) (hc : c < 4) (hj : j < k.terms.n.val) (hU : U < 2 ^ k.terms.n.val) (h : U.testBit j = false) :
    Same c (scaleOf k.terms σ j * (prodOn (members U) (factorOf k P j) * holderAt (degreeOf k.terms) j ^ d)) (wordWeight k.terms P σ j k.me.val U d) := by
  have := hk.valid.2.2.1
  refine same_of hc (degree_of hk.valid).1 fun R _ ρ r un => ?_
  have : members (U &&& P) = (members U).filter fun u => P.testBit u := by ext u; simp [mem_members, and_assoc]
  simp only [wordWeight, scaleOf, r.mul, r.prod, this, prod_filter]
  rw [mul_comm (∏ _ ∈ Ico _ _, _) (∏ _ ∈ members U, _), ← mul_assoc (∏ _ ∈ members U, _), ← prod_mul_distrib, mul_left_comm, mul_assoc]
  refine congrArg (· * _) (prod_congr rfl fun u hu => ?_)
  have lt := mem_range.1 (members_subset hU hu)
  simp only [factorOf]
  split
  · rw [mul_assoc, r.inv, r.sub (holderAt _ j), Ring.inverse_mul_cancel _ (un j u (holder_lt hk hj) (holder_lt hk lt) (by omega) (by omega) fun e => by
      simp [mem_members, ← e, h] at hu), mul_one]
  · rw [r.mul, mul_one]
theorem weight_out {c P U j d : ℕ} {σ} (hk : Keyed k) (hc : c < 4) (hj : j < k.terms.n.val) (ne : j ≠ k.me.val) (h : U.testBit j = true) :
    Same c (wordWeight k.terms P σ j k.me.val U d) (1 - 1) := by
  have := hk.valid.2.2.1
  have := hk.me
  refine same_of hc (degree_of hk.valid).1 fun R _ ρ r un => ?_
  haveI : Nontrivial R ∨ Subsingleton R := (subsingleton_or_nontrivial R).symm
  rcases this with _ | _
  · simp only [wordWeight, r.mul, r.prod, r.sub, r.inv, sub_self]
    rw [prod_eq_zero (mem_members.2 ⟨by omega, h⟩) (by simp), zero_mul, zero_mul]
  · exact Subsingleton.elim ..
theorem pre_sum {J : Job} {x : ℕ → ℕ} (h : ∀ i, (nats J.lens.val)[i]! = x i) (t d : ℕ) : (lensFrom J t)[d]! = x (t + d) ∧ pre (lensFrom J t) d = ∑ i ∈ Ico t (t + d), x i := by
  have e (d) : (lensFrom J t)[d]! = x (t + d) := by rw [lensFrom, get_drop, h]
  refine ⟨e d, ?_⟩
  induction d with
  | zero => simp [pre_zero]
  | succ d ih => rw [pre_succ, ih, e, ← add_assoc, sum_Ico_succ_top (by omega)]
theorem me_out (hk : Seeded k) {i : ℕ} (hi : i < k.sets.val.length) : (nats k.sets.val)[i]! < 2 ^ k.terms.n.val ∧ (nats k.sets.val)[i]!.testBit k.me.val = false := by
  have : (nats k.sets.val)[i]! ∈ sets k.terms.n.val k.terms.f.val (2 ^ k.me.val) := hk.2 ▸ get_of_all (fun _ h => h) (by simpa using hi)
  have h := congrArg (·.testBit k.me.val) (mem_sets.1 this).2.2
  exact ⟨(mem_sets.1 this).1, by simpa using h⟩
theorem word_spec (W : Words64) (hk : Seeded k) {label : Bytes} {P : ℕ} {l : List Ask} (hA : AsksOk k.terms P l) {all : List Usize} (drawn : Slice Drawn)
    (first : Array Usize 4#usize) (a j p : Usize) {i : ℕ} (hi : i < l.length) (h0 : 0 < l[i]!.count.val) (hj : j = all[a.val]! ∧ j.val < k.terms.n.val)
    (hp : p.val = classUnits (degreeOf k.terms) l (classNo l[i]!.«class») (Before l (askSpan l[i]!) i)) {J : Job}
    (hJ : WordJob (degreeOf k.terms) all (lensOf (degreeOf k.terms) (members P).card l (classNo l[i]!.«class»)) (classNo l[i]!.«class») a.val J)
    (hd : (first.val[classNo l[i]!.«class»]!).val + a.val < drawn.val.length ∧ HoldsSums (degreeOf k.terms) J.«class».val (nats J.lens.val)[0]! J.own
      drawn.val[(first.val[classNo l[i]!.«class»]!).val + a.val]! (rowsOf k P J) (fun x => prodOn (members (nats k.sets.val)[x.1]!) (factorOf k P j.val) *
        holderAt (degreeOf k.terms) j.val ^ x.2) (rowUnit aes "seed-engine/firm-word" k label P J)) : firm.words.word k drawn first (a, j) l[i]! p
      ⦃ d => IsVec (degreeOf k.terms) (degreeOf k.terms) (askRing l[i]!) l[i]!.count.val d (wordOf aes k label P l i j.val) ⦄ := by
  have := drawn.property
  have hm := (degree_of hk.1.valid).1
  have f1 := hk.1.valid.1
  obtain ⟨hP, hs, hl⟩ := hA
  obtain ⟨a1, a2, a3, a4⟩ := get_of_all hl hi
  obtain ⟨u1, u2, -, u4, u5⟩ := askUnits_le hm a1
  obtain ⟨⟨j1, j2, j3, j4, j5⟩, j6, -, j7, -, j8⟩ := hJ
  have grow (x) (hx : askSpan l[i]! + x < (members P).card) : p.val + askUnits (degreeOf k.terms) l[i]! ≤ lensOf (degreeOf k.terms) (members P).card l (classNo l[i]!.class) x := by
    have := classUnits_add (m := degreeOf k.terms) (c := classNo l[i]!.class) (p := Before l (askSpan l[i]!) i) (q := Before l (askSpan l[i]!) (i + 1)) hi
      (by simp [Before]) fun a _ h => by simp only [Before]; omega
    rw [if_pos ⟨rfl, by simp [Before]⟩, ← hp] at this
    exact this ▸ classUnits_mono fun a _ h => by unfold Before at h; omega
  unfold firm.words.word
  refine spec_bind (class_no W _) fun c ec => spec_bind (scale_spec hk.1 j hj.2 _ a3) fun u hu => spec_bind (Residue.at_spec _ c (by simp; omega)) fun f ef => ?_
  rw [ec] at ef
  rw [← ef] at hd
  step as ⟨i2, e2⟩
  refine spec_bind (at_slice drawn i2 (by omega)) fun D eD => spec_bind (small_spec _ hk.1.valid) fun e he => spec_bind (ring_at c (by omega)) fun r er => ?_
  obtain rfl : r = askRing l[i]! := by rw [er, ec]; rfl
  have wd : widened (askRing l[i]!) = askRing l[i]! ∧ Served (askRing l[i]!) ∧ ∀ n, askRing l[i]! ≠ .L n := by
    unfold askRing; cases l[i]!.class <;> simp [classNo, unitRing, widened, Served]
  rw [← e2, ← eD, j1, ← u5, j8] at hd
  refine spec_mono ((takesRows W e _ he _ _ _ _ _ _ D _ l[i]!.count p true wd.2.1 hd.2 ((classUnits_lt hm (fun a h => (hl a h).1) hs _ _).trans (by omega)) h0
    (grow 0 (by omega)) fun n h => absurd h (wd.2.2 n)).1 u _ hu (by simp)) fun d h => ?_
  have eq := combine_two (ring := askRing l[i]!) (count := l[i]!.count.val) (wide := true) (I := rowsOf k P J)
    (I' := (range k.sets.val.length ×ˢ range (members P).card).filter fun r => askSpan l[i]! + meetsAt k P r.1 + r.2 < (members P).card)
    (w := fun r => scaleOf k.terms (l[i]!.slots.1.val, l[i]!.slots.2.val) j.val * (prodOn (members (nats k.sets.val)[r.1]!) (factorOf k P j.val) *
      holderAt (degreeOf k.terms) j.val ^ r.2)) (w' := fun r => wordWeight k.terms P (l[i]!.slots.1.val, askSpan l[i]!) j.val k.me.val (nats k.sets.val)[r.1]! r.2)
    (x := fun r u => rowUnit aes "seed-engine/firm-word" k label P J r (p.val + u)) (x' := fun r u => unitAt aes k.terms.long
      (streamKey "seed-engine/firm-word" k label r.1) (classNo l[i]!.class) (wordUnit (degreeOf k.terms) l (members P).card (meetsAt k P r.1) i r.2 + u)) hm wd.2.1
    (fun r h1 h2 => ?_) (fun r h1 h2 u => ?_) fun r h1 h2 => ?_
  · rw [eq, wd.1] at h
    exact h
  all_goals simp only [rowsOf, mem_filter, mem_product, mem_range, j4, InFamily, ← hj.1] at h1 h2
  · obtain ⟨q1, q2⟩ := pre_sum j8 (meetsAt k P r.1) r.2
    refine ⟨u5 ▸ weight_in hk.1 u4 hj.2 (me_out hk h1.1.1).1 (by simpa using h1.2.1.1), fun u hu => ?_⟩
    have := grow (meetsAt k P r.1 + r.2) (by omega)
    show seedRow J _ _ _ _ = _
    rw [seedRow, q1, q2, if_pos (by unfold askUnits at this; omega), j1, j6, wordUnit, hp]
    simp only [unitsOf_eq, add_assoc]
    rfl
  · show seedRow J _ _ _ _ = _
    rw [seedRow, (pre_sum j8 _ _).1, if_neg]
    have : ¬ askSpan l[i]! + meetsAt k P r.1 + r.2 < (members P).card := fun c => h2 ⟨⟨h1.1.1, by omega⟩, c⟩
    have : lensOf (degreeOf k.terms) (members P).card l (classNo l[i]!.class) (meetsAt k P r.1 + r.2) ≤ p.val :=
      hp ▸ classUnits_mono fun a _ h => .inl (by omega)
    omega
  · have := grow (meetsAt k P r.1 + r.2) (by omega)
    have lt : meetsAt k P r.1 + r.2 < J.lens.val.length := by
      by_contra c
      rw [← j8, getElem!_neg (nats J.lens.val) _ (by simpa using c), show (default : ℕ) = 0 from rfl] at this
      have := u2 h0
      omega
    have bit : (nats k.sets.val)[r.1]!.testBit j.val = true := by_contra fun c => h2 ⟨⟨h1.1.1, by omega⟩, ⟨c, by simp⟩, lt⟩
    exact u5 ▸ weight_out hk.1 u4 hj.2 (fun e => by rw [e, (me_out hk h1.1.1).2] at bit; cases bit) bit

/-- What a pass leaves for the words of the provers in all. -/
def IsSwept (aes : Cipher) (k : keys.Keys) (label : Bytes) (P : ℕ) (l : List Ask) (w : List Bool) (all : List Usize) (S : Swept) : Prop :=
  S.«at».val.length = l.length ∧ ∀ i < l.length, (S.«at».val[i]!).val = classUnits (degreeOf k.terms) l (classNo l[i]!.«class») (Before l (askSpan l[i]!) i) ∧
    (w[i]! = true → 0 < l[i]!.count.val → ∀ a < all.length, ∃ J,
      WordJob (degreeOf k.terms) all (lensOf (degreeOf k.terms) (members P).card l (classNo l[i]!.«class»)) (classNo l[i]!.«class») a J ∧
      (S.first.val[classNo l[i]!.«class»]!).val + a < S.drawn.val.length ∧ HoldsSums (degreeOf k.terms) J.«class».val (nats J.lens.val)[0]! J.own
        S.drawn.val[(S.first.val[classNo l[i]!.«class»]!).val + a]! (rowsOf k P J) (fun x => prodOn (members (nats k.sets.val)[x.1]!) (factorOf k P (all[a]!).val) *
          holderAt (degreeOf k.terms) (all[a]!).val ^ x.2) (rowUnit aes "seed-engine/firm-word" k label P J))
theorem swept_all (W : Words64) (hk : Seeded k) {label : Bytes} {P : ℕ} (hA : AsksOk k.terms P asks.val) (hw : asks.val.length ≤ wanted.val.length)
    (all : Slice Usize) (ha : ∀ j ∈ all.val, j.val < k.terms.n.val) (S : Swept) (h : IsSwept aes k label P asks.val wanted.val all.val S) :
    Swept.all S k all asks wanted ⦃ r => r.val.length = all.val.length ∧
      ∀ a < all.val.length, AreWords aes k label P asks.val wanted.val (all.val[a]!).val (r.val[a]!).val ⦄ := by
  have := all.property
  have := asks.property
  unfold Swept.all Swept.all_loop
  refine fill_list _ (fun a (v : alloc.vec.Vec store.Data) => AreWords aes k label P asks.val wanted.val (all.val[a]!).val v.val) _ _ rfl ?_ ?_
  · intro a it it' y ha' nx l
    have ha' : a.val < all.val.length := ha'
    simp only [Swept.all_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice all a ha') fun j ej => spec_bind (Pₘ := fun v : alloc.vec.Vec store.Data =>
      AreWords aes k label P asks.val wanted.val (all.val[a.val]!).val v.val) ?_ fun v hv => ?_
    · unfold Swept.of Swept.of_loop
      refine spec_mono (fill_list _ (fun i d => IsVec (degreeOf k.terms) (degreeOf k.terms) (askRing asks.val[i]!) asks.val[i]!.count.val d
        (if wanted.val[i]! = true ∧ 0 < asks.val[i]!.count.val then wordOf aes k label P asks.val i (all.val[a.val]!).val else .none)) _ _ rfl ?_ ?_)
        fun r ⟨l, g⟩ => ⟨l, fun i hi => getElem!_pos r.val i hi ▸ g i (l ▸ hi)⟩
      · intro i it it' z hi nx lz
        have hi : i.val < asks.val.length := hi
        simp only [Swept.of_loop.body, nx, bind_tc_ok]
        refine spec_bind (at_slice wanted i (by omega)) fun b eb => ?_
        split <;> rename_i c
        · refine spec_bind (at_slice asks i hi) fun x ex => ?_
          split <;> rename_i c'
          · have pos : 0 < asks.val[i.val]!.count.val := by rw [← ex]; scalar_tac
            obtain ⟨J, h1, h2⟩ := (h.2 _ hi).2 (eb ▸ c) pos _ ha'
            refine spec_bind (at_slice asks i hi) ?_
            rintro _ rfl
            refine spec_bind (cell_spec S.at i (h.1 ▸ hi)) fun p ep => spec_bind (word_spec (aes := aes) (label := label) W hk hA S.drawn.deref S.first a j p hi pos
              ⟨ej, ej ▸ get_of_all ha ha'⟩ (ep ▸ (h.2 _ hi).1) h1 (by rwa [deref_val, ej])) fun d hd => ?_
            step as ⟨z', hz⟩
            exact ⟨_, _, rfl, hz, by rwa [if_pos ⟨eb ▸ c, pos⟩, ← ej]⟩
          · step as ⟨z', hz⟩
            exact ⟨_, _, rfl, hz, by rw [if_neg fun d => c' (by rw [ex]; scalar_tac)]; trivial⟩
        · step as ⟨z', hz⟩
          exact ⟨_, _, rfl, hz, by rw [if_neg fun d => c (eb ▸ d.1)]; trivial⟩
      · intro it it' y nx
        simp only [Swept.of_loop.body, nx, bind_tc_ok]; rfl
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, hv⟩
  · intro it it' y nx
    simp only [Swept.all_loop.body, nx, bind_tc_ok]; rfl
theorem prefix_of (s : String) (hs : (text s).length < 32) : lanes.prefix (Rust.toStr "KMAC") (Rust.toStr s)
    ⦃ r => Refine.Mldsa.st r = Fips204.Keccak.absorb 136 (Refine.Mldsa.cshakeHead (text "KMAC") (text s)) ⦄ := by
  have := prefix_spec (Rust.toStr "KMAC") (Rust.toStr s) (toStr_short (by decide)) (toStr_short hs)
  rwa [text_toStr (by decide), text_toStr hs] at this
theorem points_apart (hk : Keyed k) {j u : ℕ} (hj : j < k.terms.n.val) (hu : u < k.terms.n.val) (h : j ≠ u) :
    (holderAt (degreeOf k.terms) j - holderAt (degreeOf k.terms) u).k ≠ 0 :=
  sub_ne_zero.2 fun e => h (Nat.succ_injective (inE_inj (degree_of hk.valid).1 (holder_lt hk hj) (holder_lt hk hu) e))
theorem of_all_spec (W : Words64) [X : Ext] (A : Aes X aes) (hk : Seeded k) (label : Array U8 64#usize) (P Q : U32) (hA : AsksOk k.terms P.val asks.val)
    (h1 : 1 ≤ (members P.val).card) (hw : asks.val.length ≤ wanted.val.length) (hQ : Q.val < 2 ^ k.terms.n.val) : firm.words.of_all k label P asks wanted Q
      ⦃ r => List.Forall₂ (fun d j => AreWords aes k (bytes label.val) P.val asks.val wanted.val j d.val) r.val (listed Q.val) ⦄ := by
  have hv := hk.1.valid
  obtain ⟨v1, v2, v3, -, v5, v6, -⟩ := hk.1.valid
  have hm := (degree_of hv).1
  obtain ⟨hP, hs, hl⟩ := id hA
  have sz : (members P.val).card ≤ 32 := (card_le_card (filter_subset _ (range 32))).trans_eq (card_range 32)
  unfold firm.words.of_all firm.words.under
  refine spec_bind (small_spec _ hv) fun e he => spec_bind (count_members_spec P) fun c ec => ?_
  simp only [lift, bind_tc_ok]
  have es : (UScalar.cast .Usize c).val = (members P.val).card := by rw [← ec]; scalar_tac
  generalize UScalar.cast .Usize c = size at es
  refine spec_bind (members_spec Q) fun all ea => ?_
  have la : all.val.length ≤ 32 := by have := congrArg List.length ea; simpa using this.trans_le (List.length_filter_le ..)
  have ha : ∀ j ∈ all.deref.val, j.val < k.terms.n.val := fun j hj => by
    have : j.val ∈ nats all.val := List.mem_map_of_mem (deref_val all ▸ hj)
    rw [ea] at this
    exact lt_of_not_ge fun d => by simpa [listed, Nat.testBit_lt_two_pow (hQ.trans_le (Nat.pow_le_pow_right (by omega) d))] using this
  refine spec_bind (tables_spec hk.1 P all.deref ha) fun T ⟨lT, hT⟩ => spec_bind (rows_new W he _ size (by omega) (by omega)
    (fun a h => by have := hl a h; exact ⟨this.1, by omega, by omega, by omega⟩) hs hw) fun r hr =>
    spec_bind (jobs_spec W hm r hr (by omega) (fun a h => by have := hl a h; exact ⟨this.1, by omega, by omega⟩) all.deref (fun j h => holder_lt hk.1 (ha j h))
      (by simpa using la)) fun ⟨⟨jobs, first⟩, r'⟩ ⟨g1, g2, g3⟩ => spec_bind (prefix_of _ (by decide)) fun st hst => ?_
  rw [es] at g2 g3 hr
  rw [deref_val] at lT hT g2 g3 ha
  dsimp only at g1 g2 g3
  refine spec_bind (sweeps W X aes A k _ st label P T.deref jobs.deref (fun a => factorOf k P.val (all.val[a]!).val)
    (fun i => holderAt (degreeOf k.terms) (all.val[jobs.val[i]!.table.val]!).val) hk hst (by simp [lT, cap]; omega)
    (fun a h => by have := hT a (by simpa [lT] using h); rwa [← deref_val T, getElem!_pos T.deref.val a h] at this) fun i h => ?_) fun D ⟨lD, hD⟩ => ?_
  · simp only [deref_val] at h ⊢
    obtain ⟨c, hc, a, ⟨j1, j2, j3, j4, j5⟩, j6, j7, j8, j9, j10⟩ := g2 _ (List.getElem_mem h)
    have lt := get_of_all ha j3
    have big (x) : lensOf (degreeOf k.terms) (members P.val).card asks.val c x < 2 ^ 35 := classUnits_lt hm (fun a h => (hl a h).1) hs _ _
    rw [getElem!_pos jobs.val i h, j2]
    refine ⟨by omega, ⟨by omega, by rw [j10]; exact ⟨j9, (big 0).trans (by omega)⟩, j8, all_of_get fun x _ => ?_, ?_, fun p V e => ?_⟩, j7,
      .inr ⟨j5, by omega, fun d => ⟨?_, all_of_get fun x _ => ?_⟩⟩, by simp [j5], fun _ => ⟨?_, fun U hU hF u hu => ?_⟩⟩
    · rw [j10, j10]; exact classUnits_mono fun a _ h => by omega
    · rw [j6, classRange]; interval_cases c <;> decide
    · rw [j4] at e; cases e; omega
    · rw [j6, ← j1, d]; decide
    · rw [j10]
      exact classUnits_dvd fun a h e => (askUnits_le hm (get_of_all hl h).1).2.2.1 (by omega)
    · exact fun z => absurd (inE_inj hm (holder_lt hk.1 lt) (Nat.two_pow_pos _) (z.trans (digits_zero _).symm)) (by omega)
    · obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hU
      obtain ⟨p1, p2⟩ := me_out hk (i := x) (by simpa using hx)
      rw [getElem!_pos _ x hx] at p1 p2
      have lu := mem_range.1 (members_subset p1 hu)
      have bit := (mem_members.1 hu).2
      have n1 := points_apart hk.1 hk.1.me lu fun e => by simp [← e, p2] at bit
      have n2 := points_apart hk.1 lt lu fun e => by rw [j4] at hF; exact hF.1 (e ▸ bit)
      simp only [factorOf]
      split
      · exact n1
      · exact ((Rings.isUnit_K n1).mul (Rings.isUnit_K n2).ringInverse).ne_zero
  simp only [deref_val] at lD hD
  refine spec_mono (swept_all (aes := aes) (label := bytes label.val) W hk hA hw all.deref (by simpa using ha) _ ⟨g1 ▸ hr.place.1, fun i hi =>
    ⟨g1 ▸ hr.place.2 i hi trivial, fun o pos a h => ?_⟩⟩) fun r ⟨l, g⟩ => ?_
  · have c4 := (askUnits_le hm (get_of_all hl hi).1).2.2.2.1
    rw [deref_val] at h ⊢
    obtain ⟨p1, p2⟩ := g3 _ c4 ((hr.used _ c4).2 ⟨i, hi, trivial, rfl, o, pos⟩) a h
    have := hD _ p1 (lD ▸ p1)
    rw [← getElem!_pos jobs.val _ p1, ← getElem!_pos D.val _ (lD ▸ p1), p2.kind.2.1] at this
    exact ⟨_, p2, lD ▸ p1, this⟩
  · rw [← ea, deref_val] at *
    exact List.forall₂_iff_get.2 ⟨by simp [l], fun a p q => by
      have := g a (l ▸ p)
      rw [getElem!_pos r.val a p, ← Gr.nats_at, getElem!_pos _ a q] at this
      simpa using this⟩
theorem wordCalls : WordCalls := fun W => ⟨fun nm g r => by
    unfold firm.words.label
    simp only [lift, bind_tc_ok]
    refine spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun x hx => ?_
    simp only [hx, joined, Rust.parts, to_slice_val, u16_to_le, UScalar.cast_val_eq, wordLabel, Array.make]
    simp [u16_to_le, ← le_mod 2 r.val],
  fun X aes A k label P asks wanted hk hA h1 hw => ⟨fun j hj => by
    have := hk.1.valid.2.2.1
    unfold firm.words.words
    step as ⟨Q, hQ⟩
    have eQ : Q.val = 2 ^ j.val := by
      rw [hQ, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (show 1 < 2 by omega) (show j.val < 32 by omega)
    refine spec_bind (of_all_spec W A hk label P Q hA h1 hw (eQ ▸ Nat.pow_lt_pow_right (by omega) hj)) fun v hv => ?_
    have : listed Q.val = [j.val] := by
      rw [eQ, listed, List.filter_congr (q := (· == j.val)) fun a _ => by rw [Nat.testBit_two_pow, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, eq_comm], List.filter_beq, List.count_range, if_pos (by omega)]; rfl
    rw [this] at hv
    obtain ⟨d, e, hd⟩ : ∃ d, v.val = [d] ∧ AreWords aes k (bytes label.val) P.val asks.val wanted.val j.val d.val := by
      generalize v.val = l at hv; cases hv; cases ‹List.Forall₂ ..›; exact ⟨_, rfl, ‹_›⟩
    simpa [alloc.vec.Vec.swap_remove, e] using hd, fun Q hQ => of_all_spec W A hk label P Q hA h1 hw hQ⟩⟩

end Refine.SeedEngineFirm.Proof.Pass
