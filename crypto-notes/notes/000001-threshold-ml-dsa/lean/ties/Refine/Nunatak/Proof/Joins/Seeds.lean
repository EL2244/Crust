import Refine.Nunatak.Statement.EngineBodies
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The seeds that streams and expansions give -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (bit Slot)

variable {f : Flow} {e : B32 ≃ GF}
theorem flow_read_length (f : Flow) (i n : ℕ) : (Mldsa.read f i n).length = n := by simp [Mldsa.read]
theorem bitIn_flow {i N n : ℕ} (h : n < 8 * N) : bitIn (Mldsa.read f i N) n = bit (f (i + n / 8)).val (n % 8) := by
  have : n / 8 < N := by omega
  simp [bitIn, Mldsa.read, List.getD_eq_getElem?_getD, this]
theorem bits_read {N a n : ℕ} (h : 8 * a + n ≤ 8 * N) : bitsFrom n (Mldsa.read f 0 N) a = Labels.bitsAt f a n :=
  funext fun j => by
    have := j.isLt
    rw [bitsFrom, bitIn_flow (by omega), Labels.bitsAt, show 0 + (8 * a + j.val) / 8 = a + j.val / 8 by omega,
      show (8 * a + j.val) % 8 = j.val % 8 by omega]
theorem read_bits (f : Flow) (i : ℕ) : Mldsa.read f i 32 = b32Bytes (Labels.bitsAt f i 256) := by
  rw [← b32Bytes_toB32 (flow_read_length f i 32)]
  congr 1
  funext j
  have := j.isLt
  rw [toB32, bitsFrom, bitIn_flow (by omega), Labels.bitsAt]; simp
theorem field_read {N a : ℕ} (h : a + 32 ≤ N) : fieldAt (Mldsa.read f 0 N) a = elemAt f a :=
  Agree.field fun n hn => by
    rw [bitIn_flow (by omega), bitIn_flow (by omega), show 0 + (8 * a + n) / 8 = a + (8 * 0 + n) / 8 by omega,
      show (8 * a + n) % 8 = (8 * 0 + n) % 8 by omega]
theorem IsBits.elem (h : IsBits e) (f : Flow) (i : ℕ) : Labels.elemAt e f i = elemAt f i := by
  rw [Labels.elemAt, h, ← read_bits]; rfl
theorem words_read {N a : ℕ} (h : a + 27 ≤ N) : wordsAt (Mldsa.read f 0 N) a = Labels.wordsAt f a :=
  funext fun r => bits_read (by have := r.isLt; omega)
theorem isBits : ∃ e, IsBits e :=
  ⟨⟨fun x => fieldAt (b32Bytes x) 0, fun y => toB32 (fieldBytes y),
    fun x => by simp only [fieldBytes_fieldAt (b32Bytes_length x), toB32_b32Bytes],
    fun y => by simpa only [b32Bytes_toB32 (fieldBytes_length y), List.append_nil] using fieldAt_fieldBytes (y := []) y⟩,
    fun _ => rfl⟩
theorem elem_node (f : Flow) (i : ℕ) : (∀ j, elemAt f i ≠ gfNode j) ↔ 2 ^ 16 ≤ number (Mldsa.read f i 32) := by
  have t : ((Mldsa.read f i 32).drop 0).take 32 = Mldsa.read f i 32 := List.take_of_length_le (by simp [flow_read_length])
  have l : number (Mldsa.read f i 32) < 2 ^ 256 := t ▸ number_take_lt _
  unfold elemAt fieldAt gfNode
  rw [t]
  refine ⟨fun h => Nat.le_of_not_lt fun x => h ⟨_, x⟩ rfl, fun h j x => ?_⟩
  have := gfOf_inj l (j.isLt.trans (by norm_num)) x
  have := j.isLt
  omega
theorem coin_spot (h : IsBits e) (p : Pointed f) (i : ℕ) :
    PointAt f i (i + 32 * (Labels.coin (F := gfField) e).refused f i) := by
  have k (a : ℕ) : (Labels.coin (F := gfField) e).keeps f a ↔ 2 ^ 16 ≤ number (Mldsa.read f a 32) := by
    rw [← elem_node, ← h.elem]; rfl
  obtain ⟨a, m, rfl, x, -⟩ := p i
  have F : (Labels.coin (F := gfField) e).Finds f i := ⟨m, (k _).2 x⟩
  refine ⟨_, rfl, (k _).1 ?_, fun j hj => Nat.lt_of_not_le fun y => ?_⟩
  · rw [Labels.Rule.refused, dif_pos F]; exact Nat.find_spec F
  · rw [Labels.Rule.refused, dif_pos F] at hj; exact Nat.find_min F hj ((k _).2 y)
theorem coins_read (h : IsBits e) (p : Pointed f) : (Labels.coinsOf (F := gfField) e f).1 = elemAt f 0 ∧ ∃ a : ℕ → ℕ, a 0 = 0 ∧
    ∀ k : Fin 5, PointAt f (a k + 32) (a (k + 1)) ∧ ((Labels.coinsOf (F := gfField) e f).2 k).1 = elemAt f (a (k + 1)) := by
  let R := Labels.coin (F := gfField) e
  let a : ℕ → ℕ := fun | 0 => 0 | k + 1 => R.spot f 32 k
  have pl (k : ℕ) : R.place f 32 k = a k + 32 := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Labels.Rule.place, Function.iterate_succ_apply']
      show R.place f 32 k + 32 * (R.refused f (R.place f 32 k) + 1) = R.place f 32 k + 32 * R.refused f (R.place f 32 k) + 32
      omega
  refine ⟨h.elem f 0, a, rfl, fun k => ?_⟩
  have P : PointAt f (a k + 32) (a (k + 1)) := by rw [← pl]; exact coin_spot h p _
  refine ⟨P, ?_⟩
  obtain ⟨m, -, x, -⟩ := P
  have y : ∀ j, Labels.elemAt e f (a (k + 1)) ≠ gfField.nd j := by rw [h.elem]; exact (elem_node _ _).2 x
  show (Labels.pointAt (F := gfField) e f (a (k + 1))).1 = _
  exact (congrArg Subtype.val (dif_pos y)).trans (h.elem _ _)
theorem planeD_eq (s : Side) (l : Slot s.n) : Labels.planeD s l = dealtPlane s l := by cases l <;> rfl
theorem planeA_eq (s : Side) (l : Slot s.n) : Labels.planeA s l = planeA s l := by cases l <;> rfl
theorem planeB_eq (s : Side) (l : Slot s.n) : Labels.planeB s l = planeB s l := by cases l <;> rfl
theorem coords_words (s : Side) : s.coords = 8 * Labels.Side.bytes s := by cases s <;> rfl
theorem drawn (s : Side) {π π' : Slot s.n → Option ℕ} (h : ∀ l, π' l = π l) (f : Flow) :
    Drawn s π (Labels.planesAt s π' f 0 (Labels.Side.bytes s)) f := fun c l P hP => by
  rw [Labels.planesAt, h, Option.mem_def.1 hP, Option.elim, Labels.bitsAt]
  congr 3
  have := coords_words s
  generalize s.coords = C at *
  subst this
  rw [Nat.mul_left_comm, Nat.mul_add_div (by norm_num), Nat.mul_comm, Nat.zero_add]
theorem tail_read (h : IsBits e) {N a n : ℕ} (l : a + 7136 + 86 * n ≤ N) :
    let t := Labels.tailAt (F := gfField) (M := etaMac) e e f a
    (t.1, t.2.1, t.2.2.1, fun b : Fin cap => if b.val < n then t.2.2.2 b else 0) = tailOf n (Mldsa.read f 0 N) a := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun b => ?_)))
  · exact (h.elem _ _).trans (field_read (by omega)).symm
  · exact (h.elem _ _).trans (field_read (by omega)).symm
  · exact (h.elem _ _).trans (field_read (by have := k.isLt; omega)).symm
  · exact (words_read (by have := k.isLt; omega)).symm
  · show (if b.val < n then _ else 0) = if b.val < n then _ else 0
    split
    · exact Prod.ext (words_read (by omega)).symm (Prod.ext (words_read (by omega)).symm
        ((h.elem _ _).trans (field_read (by omega)).symm))
    · rfl
theorem side_read (s : Side) {N a n : ℕ} (l : a + sideLen s n ≤ N) :
    (fun k c x => if k.val < n ∧ Adder.Dealt s.shape x then Labels.dealtAt s n f a k c x else 0) =
      sideOf s n (Mldsa.read f 0 N) a := by
  funext k c x
  unfold sideOf Labels.dealtAt
  by_cases hk : k.val < n
  swap; · simp [hk]
  have e₂ := dealtPlane_dealt s x
  simp only [hk, true_and, if_true, Labels.planesAt]
  rw [planeD_eq s x]
  cases o : dealtPlane s x with
  | none => split <;> rfl
  | some P =>
    rw [if_pos (e₂.1 (by rw [o]; rfl))]
    have lt := dealtPlane_lt o
    have q := sideLen_eq s n
    have z := coords_words s
    have hc := c.isLt
    have b : (P * n + k.val) * s.coords + s.coords ≤ (s.n + s.b) * n * s.coords := by
      rw [← Nat.succ_mul]
      refine Nat.mul_le_mul_right _ ?_
      have : (P + 1) * n ≤ (s.n + s.b) * n := Nat.mul_le_mul_right _ lt
      rw [Nat.succ_mul] at this; omega
    simp only [Option.elim, Labels.bitsAt]
    rw [bitIn_flow (by omega)]
    have w : (P * n + k.val) * s.coords = 8 * (Labels.Side.bytes s * k.val + Labels.Side.bytes s * n * P) := by rw [z]; ring
    rw [w]
    generalize Labels.Side.bytes s * k.val = u
    generalize Labels.Side.bytes s * n * P = v
    rw [show 0 + (8 * a + 8 * (u + v) + c.val) / 8 = a + u + v + c.val / 8 by omega,
      show (8 * a + 8 * (u + v) + c.val) % 8 = c.val % 8 by omega]
theorem pads_read (h : IsBits e) (f : Flow) (rq : Request) (ok : rq.plan.Ok) :
    (Labels.padOneOf (F := gfField) (M := etaMac) e e f).restrict rq = oneOf rq.plan (Mldsa.read f 0 (oneLen rq.plan)) ∧
    (Labels.padTwoOf (F := gfField) (M := etaMac) e e f (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq =
      twoOf rq.plan (Mldsa.read f 0 (twoLen rq.plan)) := by
  refine ⟨Prod.ext (funext fun j => (bits_read ?_).symm) (tail_read h (by unfold oneLen; omega)), ?_⟩
  · have := j.isLt; unfold oneLen; omega
  have a : (toCount rq.plan.fresh).val = rq.plan.fresh := min_eq_left ok.1
  have b : (toCount rq.plan.attempts.length).val = rq.plan.attempts.length := min_eq_left ok.2.2.1
  have s₁ : sideLen .nonce rq.plan.fresh = 5600 * rq.plan.fresh := by
    have := sideLen_eq .nonce rq.plan.fresh; simp only [Side.n, Side.b, Side.coords] at this; omega
  have s₂ : sideLen .commit rq.plan.attempts.length = 6144 * rq.plan.attempts.length := by
    have := sideLen_eq .commit rq.plan.attempts.length; simp only [Side.n, Side.b, Side.coords] at this; omega
  have d : dealtLen rq.plan = dealerSlots rq.plan := by unfold dealtLen dealerSlots; omega
  have v : levelsLen rq.plan = 32 * Check.offset (dealerSlots rq.plan) 5 := by rw [levelsLen, offset_eq]
  unfold Labels.padTwoOf PartTwo.restrict twoOf dealtOf
  simp only [a, b, planShape_sum]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun i => funext fun j => ?_) ?_)
  · exact side_read .nonce (N := twoLen rq.plan) (a := 0) (n := rq.plan.fresh) (by unfold twoLen dealtLen; omega)
  · rw [s₁]; exact side_read .commit (N := twoLen rq.plan) (n := rq.plan.attempts.length) (by unfold twoLen dealtLen; omega)
  · dsimp only
    by_cases x : j.val < Check.count (dealerSlots rq.plan) i.val
    · have : Check.offset (dealerSlots rq.plan) i.val + Check.count (dealerSlots rq.plan) i.val ≤
          Check.offset (dealerSlots rq.plan) 5 := by
        rw [offset_eq, offset_eq, ← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono i.isLt)
      rw [if_pos x, levelOf_pos x, field_read (by unfold twoLen; omega), d]
      refine (if_pos x).trans ((h.elem _ _).trans ?_)
      congr 1
      show dealerSlots rq.plan + 32 * (Check.offset (dealerSlots rq.plan) i.val + j.val) = _
      omega
    · rw [if_neg x, levelOf_neg x]
  · rw [d, v]; exact tail_read h (N := twoLen rq.plan) (a := dealerSlots rq.plan + 32 * Check.offset (dealerSlots rq.plan) 5)
      (by unfold twoLen; omega)

/-- The seed that the streams str and the expansions O give a key at a name. -/
def seedOfFlows (e : B32 ≃ GF) (str : Bytes → Bytes → Bytes → ℕ → Flow) (O : Oracles) (key : Bytes) (s : Sid) :
    Seed gfField etaMac :=
  { Labels.seedOf (F := gfField) (M := etaMac) e e fun l n => str key (b64Bytes s) (Labels.ascii l.text) n with
    nonce := fun j => O.nonce key (b64Bytes s) j, attempt := fun j => O.attempt key (b64Bytes s) j
    eta := fun j => O.eta key (b64Bytes s) j, onlineMac := toB32 (.ofFn (O.link key (b64Bytes s)))
    batchKey := (O.chi key (b64Bytes s), O.keyMasks key (b64Bytes s))
    attemptKey := fun j => ((O.masks key (b64Bytes s) j).1, (O.masks key (b64Bytes s) j).2, O.etaKey key (b64Bytes s) j) }
theorem labelOf_eq (purpose : String) (i : Signer) : labelOf purpose i = Labels.ascii ("nunatak/" ++ purpose ++ Labels.suffix i) := rfl
theorem seeded_of [nunatak.Ext] {str : Bytes → Bytes → Bytes → ℕ → Flow} {O : Oracles} (h : IsBits e) (R : Runs O)
    (streams : ∀ k s l n, nunatak.hash.stream k s l n ⦃ r => Mldsa.Gives r (str (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄)
    (points : ∀ k s i n, Pointed (str k s (labelOf "coins" i) n)) (key : Bytes) : Seeded key (seedOfFlows e str O key) := by
  have rd {s l n P} (l' : Labels.Label) (el : l = Labels.ascii l'.text) (x : P (str key (b64Bytes s) (Labels.ascii l'.text) n)) :
      Reads key s l n P := fun k sid y m a b c d =>
    spec_mono (streams k sid y m) fun r g => ⟨_, g, by rw [a, b, c, d, el]; exact x⟩
  refine { nonce := fun k sid n s j a b c => spec_mono (R.nonce k sid n) fun r x => by rwa [a, b, c] at x
           attempt := fun k sid n s j a b c => spec_mono (R.attempt k sid n) fun r x => by rwa [a, b, c] at x
           eta := fun k sid n s j a b c => spec_mono (R.eta k sid n) fun r x => by rwa [a, b, c] at x
           masks := fun k sid n s j a b c => spec_mono (R.masks k sid n) fun r x => by rwa [a, b, c] at x
           etaKey := fun k sid n s j a b c => spec_mono (R.etaKey k sid n) fun r x => by rwa [a, b, c] at x
           batchKey := fun k sid s a b => ⟨spec_mono (R.chi k sid) fun r x => by rwa [a, b] at x,
             spec_mono (R.keyMasks k sid) fun r x => by rwa [a, b] at x,
             spec_mono (R.link k sid) fun r x => by rw [x, a, b]; exact (b32Bytes_toB32 (by simp)).symm⟩
           halves := fun s side i => rd (.adder side) (by cases side <;> rfl)
             ⟨drawn side (planeA_eq side) _, drawn side (planeB_eq side) _⟩
           salt := fun s => rd .salt rfl (read_bits _ 0)
           proofDealer := fun s => rd .proofDealer rfl fun j => h.elem _ _
           coins := fun s i => rd (.coins i) rfl (coins_read h (points _ _ i _))
           proof := fun s i => rd (.proof i) rfl fun j => h.elem _ _
           coinKeys := fun s i => rd (.coinKeys i) rfl ⟨h.elem _ _, fun k => h.elem _ _⟩
           pads := fun s => rd .dealer rfl (pads_read h _)
           linkMac := fun s => rd .linkMac rfl (read_bits _ 0)
           requestTag := fun s i => rd (.request i) rfl (read_bits _ 0)
           exchangeMac := fun s => rd .exchangeMac rfl (read_bits _ 0) }

end Refine.Nunatak.Engine
