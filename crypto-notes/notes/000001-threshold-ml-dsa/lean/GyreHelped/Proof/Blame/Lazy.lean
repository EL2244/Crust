import GyreHelped.Proof.Blame.Sure
import GyreHelped.Proof.Layer.Kernel
import LowerBounds.Exact.Proof.Law
/-! # Public blame: MAC keys drawn at their first use

A checker's MAC key reaches the adversary only through corrections, and each correction carries a fresh pad. So, given
all that a run has shown, each honest checker's key is uniform, until the checker tests a false value or opens its seed.
This file makes that precise with a kernel (`GyreHelped.Layer.lawWith_kernel`): the public state is the state with the
keys and pads of these checkers forgotten, and the kernel draws the keys afresh and solves the pads from the corrections.
A false value then passes a test with chance `q^-r` at its first test, which bounds the chance that an honest coordinator
takes a false message, and that an honest signer accepts a false sum. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators

variable {N r : ℕ}

/-! ## The true sums and tags -/

/-- The true sum of a row under the challenge `c`: the hand-off with the true messages of all signers. -/
def sumTrue (B : Batch N r) (t : Attempt N r) (row : Row) (c : Fin 256 → ℤ) : Vec 6 Fq :=
  t.pub.handed row + ∑ j ∈ B.S, (message B t j row c).1
/-- The true sum of the tag shares for signer `i`. -/
def tagTrue (B : Batch N r) (t : Attempt N r) (row : Row) (c : Fin 256 → ℤ) (i : Fin N) : Tag r :=
  ∑ j ∈ B.S, (message B t j row c).2.1 i

theorem sumTag_sub (B : Batch N r) (t : Attempt N r) (i : Fin N) (row : Row) (c : Fin 256 → ℤ) (M M' : Vec 6 Fq) :
    sumTag B t i row c M = mac (B.sg i).key (M - M') + sumTag B t i row c M' := by
  simp only [sumTag]
  rw [show M - toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • B.pub.delta j)) =
    (M - M') + (M' - toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • B.pub.delta j))) by abel, mac_add]
  abel

/-- **A signer's test against the truth**: on true public values, a sum passes signer `i`'s test with a tag exactly when the
tag is the true tag plus the key applied to the error. -/
theorem sumTag_eq {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {i : Fin N} (hi : i ∈ B.S)
    (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag B t i row c M = mac (B.sg i).key (M - sumTrue B t row c) + tagTrue B t row c i := by
  rw [sumTag_sub B t i row c M (sumTrue B t row c), sumTrue, sumTag_messages hpub hatt hi]; rfl

theorem macTags_sub (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (t u : Fin N → Tag r) :
    macTags K' S (t - u) = macTags K' S t - macTags K' S u := by
  funext l; simp [macTags, mul_sub, Finset.sum_sub_distrib]

/-- **The coordinator's test against the truth.** -/
theorem shareTag_eq {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {j : Fin N} (hj : j ∈ B.S)
    (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) (tags : Fin N → Tag r) :
    shareTag B t j row c M tags = mac B.co.key (M - (message B t j row c).1) +
      macTags B.co.tagKey B.S (tags - (message B t j row c).2.1) + (message B t j row c).2.2 := by
  rw [← shareTag_message hpub hatt hj row c]
  simp only [shareTag, macTags_sub, mac_sub]
  abel

/-! ## Hidden keys, and the state with keys filled in -/

/-- The coordinator's keys. -/
abbrev CKey (N r : ℕ) := Key r × (Fin r → Fin N → Tag r)
/-- The keys that the kernel draws for one batch: one for each signer, and the coordinator's. -/
abbrev BKeys (N r : ℕ) := (Fin N → Key r) × CKey N r

/-- Signer `i`'s key is hidden: `i` is an honest member of `S`, has not opened its seed, and has accepted true sums alone. -/
def HidS (Γ : Setting N) (B : Batch N r) (i : Fin N) : Prop :=
  i ∈ B.S \ Γ.C ∧ B.cert (some i) = none ∧
    ∀ (a : ℕ) (t : Attempt N r), B.attempts[a]? = some t → ∀ row M, t.took i row = some M →
      M = sumTrue B t row (t.chalOf Γ i)
/-- The honest coordinator's key is hidden: it has not opened its seed, and has taken true messages alone. -/
def HidC (Γ : Setting N) (B : Batch N r) : Prop :=
  B.honest = true ∧ B.cert none = none ∧ ∀ (a : ℕ) (t : Attempt N r), B.attempts[a]? = some t → ∀ j row m,
    t.got j row = some m →
    m.1 = (message B t j row (t.chal0 Γ B.S)).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row (t.chal0 Γ B.S)).2.1 i

/-- Signer `i`'s pads for the key tags, solved from the corrections under the key `K`. -/
def keyPadsOf (B : Batch N r) (i : Fin N) (K : Key r) : Fin 256 → Tag r := fun k =>
  B.pub.keyCorr i k - mac K (toRow (scale (Pi.single k 1) (∑ j ∈ B.S, weight B.S j • (B.sg j).rho))) +
    ∑ j ∈ B.S, ((B.sg j).keyTags k).1 i
/-- The rows that an attempt's public values hand off: the hand-off with the masks that the signers dealt. -/
def rowsOf (B : Batch N r) (t : Attempt N r) (row : Row) : Vec 6 Fq := t.pub.handed row + ∑ j ∈ B.S, ((t.sg j).dealt row).1
/-- Signer `i`'s pads for an attempt, solved from the corrections under the key `K`. -/
def padsOf (B : Batch N r) (t : Attempt N r) (i : Fin N) (K : Key r) : Row → Tag r := fun row =>
  t.pub.corr i row - mac K (rowsOf B t row) + ∑ j ∈ B.S, ((t.sg j).dealt row).2.1 i
/-- The coordinator's pads for the key tags of the signers of `S`, solved under the keys `K`. -/
def keyPads0Of (B : Batch N r) (K : CKey N r) : Fin N → Fin 256 → Tag r := fun j k =>
  if j ∈ B.S then B.pub.keyCorr0 j k - mac K.1 (toRow (scale (Pi.single k 1) (weight B.S j • (B.sg j).rho))) -
    macTags K.2 B.S ((B.sg j).keyTags k).1 + ((B.sg j).keyTags k).2 else B.co.keyPads j k
/-- The coordinator's pads for an attempt, solved under the keys `K`. -/
def coOf (B : Batch N r) (t : Attempt N r) (K : CKey N r) : CoordAtt N r := fun j row =>
  if j ∈ B.S then t.pub.corr0 j row - mac K.1 ((t.sg j).dealt row).1 - macTags K.2 B.S ((t.sg j).dealt row).2.1 +
    ((t.sg j).dealt row).2.2 else t.co j row

/-- The batch with the hidden keys set to `K` and their pads solved from the corrections. -/
def fillB (Γ : Setting N) (B : Batch N r) (K : BKeys N r) : Batch N r :=
  { B with
    sg := fun i => if HidS Γ B i then { B.sg i with key := K.1 i, keyPads := keyPadsOf B i (K.1 i) } else B.sg i
    co := if HidC Γ B then ⟨K.2.1, K.2.2, keyPads0Of B K.2⟩ else B.co
    attempts := B.attempts.map fun t => { t with
      sg := fun i => if HidS Γ B i then { t.sg i with pads := padsOf B t i (K.1 i) } else t.sg i
      co := if HidC Γ B then coOf B t K.2 else t.co } }

/-- The state with the hidden keys of each batch `b` set to `K b`. -/
def fill (Γ : Setting N) (st : State N r) (K : ℕ → BKeys N r) : State N r :=
  st.mapIdx fun b B => fillB Γ B (K b)

/-! ## What filling keeps -/

section FillKeeps
variable {Γ : Setting N} {B : Batch N r} {K : BKeys N r}

@[simp] theorem fillB_S : (fillB Γ B K).S = B.S := rfl
@[simp] theorem fillB_honest : (fillB Γ B K).honest = B.honest := rfl
@[simp] theorem fillB_pub : (fillB Γ B K).pub = B.pub := rfl
@[simp] theorem fillB_requests : (fillB Γ B K).requests = B.requests := rfl
@[simp] theorem fillB_bindings : (fillB Γ B K).bindings = B.bindings := rfl
@[simp] theorem fillB_top : (fillB Γ B K).top = B.top := rfl
@[simp] theorem fillB_cert : (fillB Γ B K).cert = B.cert := rfl
@[simp] theorem fillB_rho (i : Fin N) : ((fillB Γ B K).sg i).rho = (B.sg i).rho := by
  simp only [fillB]; split <;> rfl
@[simp] theorem fillB_keyTags (i : Fin N) : ((fillB Γ B K).sg i).keyTags = (B.sg i).keyTags := by
  simp only [fillB]; split <;> rfl
@[simp] theorem fillB_length : (fillB Γ B K).attempts.length = B.attempts.length := by simp [fillB]

/-- The filled attempt. -/
def fillA (Γ : Setting N) (B : Batch N r) (K : BKeys N r) (t : Attempt N r) : Attempt N r :=
  { t with
    sg := fun i => if HidS Γ B i then { t.sg i with pads := padsOf B t i (K.1 i) } else t.sg i
    co := if HidC Γ B then coOf B t K.2 else t.co }

theorem fillA_take (t : Attempt N r) (i row M) : fillA Γ B K (t.take i row M) = (fillA Γ B K t).take i row M := rfl
theorem fillA_send (t : Attempt N r) (j row m) : fillA Γ B K (t.send j row m) = (fillA Γ B K t).send j row m := rfl
theorem fillB_attempts : (fillB Γ B K).attempts = B.attempts.map (fillA Γ B K) := rfl

theorem fillB_get {a : ℕ} : (fillB Γ B K).attempts[a]? = (B.attempts[a]?).map (fillA Γ B K) := by
  rw [fillB_attempts, List.getElem?_map]

@[simp] theorem fillA_d {t : Attempt N r} : (fillA Γ B K t).d = t.d := rfl
@[simp] theorem fillA_pub {t : Attempt N r} : (fillA Γ B K t).pub = t.pub := rfl
@[simp] theorem fillA_started {t : Attempt N r} : (fillA Γ B K t).started = t.started := rfl
@[simp] theorem fillA_under {t : Attempt N r} : (fillA Γ B K t).under = t.under := rfl
@[simp] theorem fillA_sent {t : Attempt N r} : (fillA Γ B K t).sent = t.sent := rfl
@[simp] theorem fillA_took {t : Attempt N r} : (fillA Γ B K t).took = t.took := rfl
@[simp] theorem fillA_got {t : Attempt N r} : (fillA Γ B K t).got = t.got := rfl
@[simp] theorem fillA_dealt {t : Attempt N r} (i : Fin N) : ((fillA Γ B K t).sg i).dealt = (t.sg i).dealt := by
  simp only [fillA]; split <;> rfl

theorem message_fill {t : Attempt N r} (j : Fin N) (row : Row) (c : Fin 256 → ℤ) :
    message (fillB Γ B K) (fillA Γ B K t) j row c = message B t j row c := by
  simp only [message, fillB_S, fillB_pub, fillB_rho, fillB_keyTags, fillA_dealt]

theorem sumTrue_fill {t : Attempt N r} (row : Row) (c : Fin 256 → ℤ) :
    sumTrue (fillB Γ B K) (fillA Γ B K t) row c = sumTrue B t row c := by
  simp only [sumTrue, message_fill, fillA_pub, fillB_S]

theorem chalOf_fill {t : Attempt N r} (i : Fin N) :
    (fillA Γ B K t).chalOf Γ i = t.chalOf Γ i := rfl

theorem sum_fill {t : Attempt N r} (S : Finset (Fin N)) (row : Row) :
    (fillA Γ B K t).sum S row = t.sum S row := rfl

theorem chal0_fill {t : Attempt N r} (S : Finset (Fin N)) :
    (fillA Γ B K t).chal0 Γ S = t.chal0 Γ S := rfl

theorem mem_fillB {t' : Attempt N r} : t' ∈ (fillB Γ B K).attempts ↔ ∃ t ∈ B.attempts, t' = fillA Γ B K t := by
  rw [fillB_attempts, List.mem_map]; exact ⟨fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩, fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩⟩

theorem hidS_fill (i : Fin N) : HidS Γ (fillB Γ B K) i ↔ HidS Γ B i := by
  unfold HidS
  simp only [fillB_S, fillB_cert]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a t ht row M hM => ?_, fun h a t' ht' row M hM => ?_⟩
  · have := h a (fillA Γ B K t) (by rw [fillB_get, ht]; rfl) row M hM
    rwa [sumTrue_fill, chalOf_fill] at this
  · rw [fillB_get] at ht'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
    rw [sumTrue_fill, chalOf_fill]
    exact h a t ht row M hM

theorem hidC_fill : HidC Γ (fillB Γ B K) ↔ HidC Γ B := by
  unfold HidC
  simp only [fillB_S, fillB_cert, fillB_honest]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a t ht j row m hm => ?_, fun h a t' ht' j row m hm => ?_⟩
  · have := h a (fillA Γ B K t) (by rw [fillB_get, ht]; rfl) j row m hm
    rwa [message_fill, chal0_fill] at this
  · rw [fillB_get] at ht'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
    rw [message_fill, chal0_fill]
    exact h a t ht j row m hm
end FillKeeps

/-! ## Filling twice -/

theorem Batch.ext' {B B' : Batch N r} (h1 : B.S = B'.S) (h2 : B.honest = B'.honest) (h3 : B.sg = B'.sg) (h4 : B.co = B'.co)
    (h5 : B.pub = B'.pub) (h6 : B.attempts = B'.attempts) (h7 : B.requests = B'.requests) (h8 : B.bindings = B'.bindings)
    (h9 : B.top = B'.top) (h10 : B.cert = B'.cert) : B = B' := by
  cases B; cases B'; simp_all

theorem Attempt.ext' {t t' : Attempt N r} (h1 : t.d = t'.d) (h2 : t.sg = t'.sg) (h3 : t.co = t'.co) (h4 : t.pub = t'.pub)
    (h5 : t.started = t'.started) (h6 : t.under = t'.under) (h7 : t.sent = t'.sent) (h8 : t.took = t'.took)
    (h9 : t.got = t'.got) : t = t' := by
  cases t; cases t'; simp_all

section Twice
variable {Γ : Setting N} {B : Batch N r} {K K' : BKeys N r}

theorem fillB_sg_pos {i : Fin N} (h : HidS Γ B i) :
    (fillB Γ B K).sg i = { B.sg i with key := K.1 i, keyPads := keyPadsOf B i (K.1 i) } := by
  simp only [fillB, if_pos h]
theorem fillB_sg_neg {i : Fin N} (h : ¬ HidS Γ B i) : (fillB Γ B K).sg i = B.sg i := by
  simp only [fillB, if_neg h]
theorem fillB_co_pos (h : HidC Γ B) : (fillB Γ B K).co = ⟨K.2.1, K.2.2, keyPads0Of B K.2⟩ := by
  simp only [fillB, if_pos h]
theorem fillB_co_neg (h : ¬ HidC Γ B) : (fillB Γ B K).co = B.co := by
  simp only [fillB, if_neg h]

theorem keyPadsOf_fill (i : Fin N) (K₀ : Key r) : keyPadsOf (fillB Γ B K) i K₀ = keyPadsOf B i K₀ := by
  funext k; simp only [keyPadsOf, fillB_pub, fillB_S, fillB_rho, fillB_keyTags]

theorem keyPads0Of_fill (K₀ : CKey N r) : keyPads0Of (fillB Γ B K) K₀ = keyPads0Of B K₀ := by
  funext j k
  simp only [keyPads0Of, fillB_pub, fillB_S, fillB_rho, fillB_keyTags]
  split
  · rfl
  · rename_i hj
    by_cases hc : HidC Γ B
    · rw [fillB_co_pos hc]; simp [keyPads0Of, hj]
    · rw [fillB_co_neg hc]

theorem padsOf_fill {t : Attempt N r} (i : Fin N) (K₀ : Key r) :
    padsOf (fillB Γ B K) (fillA Γ B K t) i K₀ = padsOf B t i K₀ := by
  funext row; simp only [padsOf, rowsOf, fillB_S, fillA_pub, fillA_dealt]

theorem coOf_fill {t : Attempt N r} (K₀ : CKey N r) :
    coOf (fillB Γ B K) (fillA Γ B K t) K₀ = coOf B t K₀ := by
  funext j row
  simp only [coOf, fillB_S, fillA_pub, fillA_dealt]
  split
  · rfl
  · rename_i hj
    by_cases hc : HidC Γ B
    · simp [fillA, hc, coOf, hj]
    · simp [fillA, hc]

theorem fillA_sg_pos {t : Attempt N r} {i : Fin N} (h : HidS Γ B i) :
    (fillA Γ B K t).sg i = { t.sg i with pads := padsOf B t i (K.1 i) } := by
  simp only [fillA, if_pos h]
theorem fillA_sg_neg {t : Attempt N r} {i : Fin N} (h : ¬ HidS Γ B i) : (fillA Γ B K t).sg i = t.sg i := by
  simp only [fillA, if_neg h]
theorem fillA_co_pos {t : Attempt N r} (h : HidC Γ B) : (fillA Γ B K t).co = coOf B t K.2 := by
  simp only [fillA, if_pos h]
theorem fillA_co_neg {t : Attempt N r} (h : ¬ HidC Γ B) : (fillA Γ B K t).co = t.co := by
  simp only [fillA, if_neg h]

theorem fillA_fillA {t : Attempt N r} :
    fillA Γ (fillB Γ B K) K' (fillA Γ B K t) = fillA Γ B K' t := by
  refine Attempt.ext' rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
  · funext i
    by_cases h : HidS Γ B i
    · rw [fillA_sg_pos ((hidS_fill i).2 h), padsOf_fill, fillA_sg_pos h, fillA_sg_pos h]
    · rw [fillA_sg_neg (fun h' => h ((hidS_fill i).1 h')), fillA_sg_neg h, fillA_sg_neg h]
  · by_cases h : HidC Γ B
    · rw [fillA_co_pos (hidC_fill.2 h), coOf_fill, fillA_co_pos h]
    · rw [fillA_co_neg (fun h' => h (hidC_fill.1 h')), fillA_co_neg h, fillA_co_neg h]

theorem fillB_fillB : fillB Γ (fillB Γ B K) K' = fillB Γ B K' := by
  refine Batch.ext' rfl rfl ?_ ?_ rfl ?_ rfl rfl rfl rfl
  · funext i
    by_cases h : HidS Γ B i
    · rw [fillB_sg_pos ((hidS_fill i).2 h), fillB_sg_pos h, fillB_sg_pos h, keyPadsOf_fill]
    · rw [fillB_sg_neg (fun h' => h ((hidS_fill i).1 h')), fillB_sg_neg h, fillB_sg_neg h]
  · by_cases h : HidC Γ B
    · rw [fillB_co_pos (hidC_fill.2 h), fillB_co_pos h, keyPads0Of_fill]
    · rw [fillB_co_neg (fun h' => h (hidC_fill.1 h')), fillB_co_neg h, fillB_co_neg h]
  · rw [fillB_attempts, fillB_attempts, fillB_attempts, List.map_map]
    congr 1; funext t; exact fillA_fillA
end Twice

/-! ## The kernel -/

instance : Fintype (BKeys N r) := inferInstanceAs (Fintype ((Fin N → Key r) × (Key r × (Fin r → Fin N → Tag r))))
instance : Nonempty (BKeys N r) := inferInstanceAs (Nonempty ((Fin N → Key r) × (Key r × (Fin r → Fin N → Tag r))))
instance : Zero (BKeys N r) := inferInstanceAs (Zero ((Fin N → Key r) × (Key r × (Fin r → Fin N → Tag r))))

section Kern
variable (Γ : Setting N)

theorem fill_length (st : State N r) (K : ℕ → BKeys N r) : (fill Γ st K).length = st.length := List.length_mapIdx
theorem fill_get (st : State N r) (K : ℕ → BKeys N r) (b : ℕ) :
    (fill Γ st K)[b]? = (st[b]?).map fun B => fillB Γ B (K b) := List.getElem?_mapIdx
theorem fill_fill (st : State N r) (K K' : ℕ → BKeys N r) : fill Γ (fill Γ st K) K' = fill Γ st K' := by
  rw [fill, fill, List.mapIdx_mapIdx]
  simp only [Function.comp_def, fillB_fillB]; rfl
theorem fill_nil (K : ℕ → BKeys N r) : fill Γ ([] : State N r) K = [] := rfl

/-- Keys drawn for the first `n` batches, as a function of the index. -/
def extK {n : ℕ} (Kf : Fin n → BKeys N r) : ℕ → BKeys N r := fun b => if h : b < n then Kf ⟨b, h⟩ else 0

/-- Fresh keys for the first `L` batches. -/
def kernAt (L : ℕ) (z : State N r × Hidden) : PMF (State N r × Hidden) :=
  (unif (Fin L → BKeys N r)).map fun Kf => (fill Γ z.1 (extK Kf), z.2)

/-- **The kernel**: the state with fresh keys for the hidden checkers of every batch. -/
def kern (z : State N r × Hidden) : PMF (State N r × Hidden) := kernAt Γ z.1.length z

/-- A result with fresh keys for the hidden checkers of its state. -/
def refill {α : Type} (v : α × (State N r × Hidden)) : PMF (α × (State N r × Hidden)) := (kern Γ v.2).map (v.1, ·)

theorem kern_fill (st : State N r) (X : Hidden) (K : ℕ → BKeys N r) : kern Γ (fill Γ st K, X) = kern Γ (st, X) := by
  unfold kern; rw [fill_length]; unfold kernAt; simp only [fill_fill]

theorem fill_congr (st : State N r) {K K' : ℕ → BKeys N r} (h : ∀ b < st.length, K b = K' b) :
    fill Γ st K = fill Γ st K' := by
  refine List.ext_getElem? fun b => ?_
  rw [fill_get, fill_get]
  by_cases hb : b < st.length
  · rw [h b hb]
  · simp [List.getElem?_eq_none (not_lt.1 hb)]

theorem mem_kern {z s : State N r × Hidden} (hs : s ∈ (kern Γ z).support) : ∃ K, s = (fill Γ z.1 K, z.2) := by
  unfold kern kernAt at hs
  rw [PMF.support_map] at hs
  obtain ⟨Kf, -, rfl⟩ := hs
  exact ⟨_, rfl⟩

theorem fill_mem_kern (z : State N r × Hidden) (K : ℕ → BKeys N r) : (fill Γ z.1 K, z.2) ∈ (kern Γ z).support := by
  unfold kern kernAt
  rw [PMF.support_map]
  refine ⟨fun i => K i, by simp [unif, PMF.support_uniformOfFintype], ?_⟩
  simp only [Prod.mk.injEq, and_true]
  exact fill_congr Γ _ fun b hb => by simp [extK, hb]

theorem bind_congr_supp {α β : Type} (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem refill_refill {α : Type} (v : α × (State N r × Hidden)) : (refill Γ v).bind (refill Γ) = refill Γ v := by
  unfold refill
  rw [PMF.bind_map]
  have : ∀ s ∈ (kern Γ v.2).support, ((fun s => (kern Γ ((v.1, s) : α × (State N r × Hidden)).2).map ((v.1, s).1, ·)) s) =
      (kern Γ v.2).map (v.1, ·) := fun s hs => by
    obtain ⟨Kf, rfl⟩ := mem_kern Γ hs
    simp only; rw [kern_fill]
  rw [Function.comp_def, bind_congr_supp _ this, PMF.bind_const]

/-- A law that is a mixture of refills is kept by refilling. -/
theorem mix_refill {α : Type} (ν : PMF (α × (State N r × Hidden))) :
    (ν.bind (refill Γ)).bind (refill Γ) = ν.bind (refill Γ) := by
  rw [PMF.bind_bind]; exact congrArg ν.bind (funext fun v => refill_refill Γ v)
end Kern

/-! ## Runs under the kernel -/

section Run
variable (Γ : Setting N) {Q α : Type} {R : Q → Type}

/-- **A run of the real host equals a run of the public host with fresh keys at the end**, if each step of the real host,
from fresh keys, gives a mixture of refills, and a property of the states that each step keeps holds of every filling. -/
theorem lazy_run {h : (x : Q) → State N r × Hidden → PMF (R x × (State N r × Hidden))} (P : State N r × Hidden → Prop)
    (hP : ∀ x s, P s → ∀ v ∈ (h x s).support, P v.2)
    (hmix : ∀ x z, (∀ s ∈ (kern Γ z).support, P s) →
      ((kern Γ z).bind (h x)).bind (refill Γ) = (kern Γ z).bind (h x))
    (p : Prog Q R α) {z : State N r × Hidden} (hz : ∀ s ∈ (kern Γ z).support, P s) :
    (kern Γ z).bind (lawWith h p) = (lawWith (fun x z => (kern Γ z).bind (h x)) p z).bind (refill Γ) := by
  refine Layer.lawWith_kernel (kern Γ) (fun z => ∀ s ∈ (kern Γ z).support, P s) (fun x t ht v hv s hs => ?_)
    (fun x t ht => (hmix x t ht).symm) p hz
  have hv' : (v.1, s) ∈ (((kern Γ t).bind (h x)).bind (refill Γ)).support := by
    rw [PMF.mem_support_bind_iff]
    exact ⟨v, hv, by unfold refill; rw [PMF.support_map]; exact ⟨s, hs, rfl⟩⟩
  rw [hmix x t ht, PMF.mem_support_bind_iff] at hv'
  obtain ⟨s₀, hs₀, hr⟩ := hv'
  exact hP x s₀ (ht s₀ hs₀) _ hr

theorem kern_nil (X : Hidden) : kern Γ (([] : State N r), X) = PMF.pure ([], X) := by
  unfold kern kernAt; simp only [fill_nil]; exact PMF.map_const _ _

/-- **Events that ignore the hidden keys** have the same chance in both runs. -/
theorem lazy_mean {h : (x : Q) → State N r × Hidden → PMF (R x × (State N r × Hidden))} (P : State N r × Hidden → Prop)
    (hP : ∀ x s, P s → ∀ v ∈ (h x s).support, P v.2)
    (hmix : ∀ x z, (∀ s ∈ (kern Γ z).support, P s) →
      ((kern Γ z).bind (h x)).bind (refill Γ) = (kern Γ z).bind (h x))
    (p : Prog Q R α) (X : Hidden) (hz : P ([], X)) {F : α × (State N r × Hidden) → ENNReal}
    (hF : ∀ v (K : ℕ → BKeys N r), F (v.1, fill Γ v.2.1 K, v.2.2) = F v) :
    mean (lawWith h p ([], X)) F = mean (lawWith (fun x z => (kern Γ z).bind (h x)) p ([], X)) F := by
  have e := lazy_run Γ P hP hmix p (z := ([], X)) (by rw [kern_nil]; simpa using hz)
  rw [kern_nil, PMF.pure_bind] at e
  rw [e, mean_bind]
  refine mean_congr _ fun v _ => ?_
  unfold refill kern kernAt
  rw [mean_map, mean_map]
  exact (mean_congr _ fun Kf _ => hF v (extK Kf)).trans (mean_const _ _)
end Run

/-! ## Refilling a law -/

section Resample
variable (Γ : Setting N) {α : Type}

/-- The result with the keys `Kf` in the hidden checkers of its state. -/
def refillWith {L : ℕ} (v : α × (State N r × Hidden)) (Kf : Fin L → BKeys N r) : α × (State N r × Hidden) :=
  (v.1, fill Γ v.2.1 (extK Kf), v.2.2)

theorem refill_eq {L : ℕ} (v : α × (State N r × Hidden)) (hL : v.2.1.length = L) :
    refill Γ v = (unif (Fin L → BKeys N r)).map (refillWith Γ v) := by
  subst hL; unfold refill kern kernAt refillWith; rw [PMF.map_comp]; rfl

/-- **Resampling.** A law that is the image of uniform keys, whose refill under fresh keys is its image under a map of the
two keys that keeps the uniform law, is kept by refilling. -/
theorem resample {L : ℕ} (g : (Fin L → BKeys N r) → α × (State N r × Hidden)) (hlen : ∀ Kf, (g Kf).2.1.length = L)
    (m : (Fin L → BKeys N r) → (Fin L → BKeys N r) → (Fin L → BKeys N r))
    (hm : ∀ Kf Kf', refillWith Γ (g Kf) Kf' = g (m Kf Kf'))
    (hu : (unif (Fin L → BKeys N r)).bind (fun Kf => (unif (Fin L → BKeys N r)).map (m Kf)) = unif _) :
    ((unif (Fin L → BKeys N r)).map g).bind (refill Γ) = (unif (Fin L → BKeys N r)).map g := by
  rw [PMF.bind_map]
  have : (refill Γ ∘ g) = fun Kf => (unif (Fin L → BKeys N r)).map (fun Kf' => g (m Kf Kf')) := by
    funext Kf; simp only [Function.comp, refill_eq Γ (g Kf) (hlen Kf)]
    congr 1; funext Kf'; exact hm Kf Kf'
  rw [this]
  calc (unif (Fin L → BKeys N r)).bind (fun Kf => (unif (Fin L → BKeys N r)).map fun Kf' => g (m Kf Kf'))
      = ((unif (Fin L → BKeys N r)).bind fun Kf => (unif (Fin L → BKeys N r)).map (m Kf)).map g := by
        rw [PMF.map_bind]; congr 1; funext Kf; rw [PMF.map_comp]; rfl
    _ = _ := by rw [hu]
end Resample

/-! ## Filling and the updates of a step -/

section Updates
variable {Γ : Setting N}

theorem fill_set (st : State N r) (K : ℕ → BKeys N r) (b : ℕ) (B' : Batch N r) :
    fill Γ (st.set b B') K = (fill Γ st K).set b (fillB Γ B' (K b)) := by
  refine List.ext_getElem? fun b₀ => ?_
  rw [fill_get, List.getElem?_set, List.getElem?_set, fill_get, fill_length]
  by_cases e : b = b₀
  · subst e; split <;> simp
  · simp [e]

theorem fill_append (st : State N r) (K : ℕ → BKeys N r) (B : Batch N r) :
    fill Γ (st ++ [B]) K = fill Γ st K ++ [fillB Γ B (K st.length)] := by
  refine List.ext_getElem? fun b₀ => ?_
  rw [fill_get, List.getElem?_append, List.getElem?_append, fill_length]
  split
  · rw [fill_get]
  · rename_i h
    rw [List.getElem?_singleton, List.getElem?_singleton]
    split
    · rename_i e; simp [show b₀ = st.length by omega]
    · simp

theorem padsOf_congr {B B' : Batch N r} (hS : B'.S = B.S) (t : Attempt N r) (i : Fin N) (K : Key r) :
    padsOf B' t i K = padsOf B t i K := by
  unfold padsOf rowsOf; rw [hS]

theorem coOf_congr {B B' : Batch N r} (hS : B'.S = B.S) (t : Attempt N r) (K : CKey N r) : coOf B' t K = coOf B t K := by
  unfold coOf; rw [hS]

theorem fillA_congr {B B' : Batch N r} (hS : B'.S = B.S) (hs : ∀ i, HidS Γ B' i ↔ HidS Γ B i)
    (hc : HidC Γ B' ↔ HidC Γ B) (K : BKeys N r) : fillA Γ B' K = fillA Γ B K := by
  funext t
  refine Attempt.ext' rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
  · funext i; simp only [fillA, hs i, padsOf_congr hS]
  · simp only [fillA, hc, coOf_congr hS]

/-- Filling commutes with an update of a batch that keeps its fixed parts and the hidden checkers. -/
theorem fillB_update {B B' : Batch N r} (K : BKeys N r) (hS : B'.S = B.S)
    (hsg : B'.sg = B.sg) (hco : B'.co = B.co) (hpub : B'.pub = B.pub) (hs : ∀ i, HidS Γ B' i ↔ HidS Γ B i)
    (hc : HidC Γ B' ↔ HidC Γ B) :
    fillB Γ B' K = { B' with sg := (fillB Γ B K).sg, co := (fillB Γ B K).co, attempts := B'.attempts.map (fillA Γ B K) } := by
  refine Batch.ext' rfl rfl ?_ ?_ rfl ?_ rfl rfl rfl rfl
  · funext i
    by_cases h : HidS Γ B i
    · rw [fillB_sg_pos ((hs i).2 h), fillB_sg_pos h, hsg]
      have : keyPadsOf B' i (K.1 i) = keyPadsOf B i (K.1 i) := by unfold keyPadsOf; rw [hpub, hS, hsg]
      rw [this]
    · rw [fillB_sg_neg (fun h' => h ((hs i).1 h')), fillB_sg_neg h, hsg]
  · by_cases h : HidC Γ B
    · rw [fillB_co_pos (hc.2 h), fillB_co_pos h]
      have : keyPads0Of B' K.2 = keyPads0Of B K.2 := by unfold keyPads0Of; rw [hpub, hS, hsg, hco]
      rw [this]
    · rw [fillB_co_neg (fun h' => h (hc.1 h')), fillB_co_neg h, hco]
  · rw [fillB_attempts, fillA_congr hS hs hc]
end Updates

/-! ## Steps that read no hidden key -/

section Neutral
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

/-- The result of a step, with the hidden keys of its state set to `K`. -/
def fillRes {β : Type} (K : ℕ → BKeys N r) (v : β × (State N r × Hidden)) : β × (State N r × Hidden) :=
  (v.1, fill Γ v.2.1 K, v.2.2)

theorem parties_request (st : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b : ℕ) (β : Binding) :
    parties up Γ (trueEngine A sh) (.inr (.request b β)) (fill Γ st K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.request b β)) (st, X) := by
  simp only [parties, fill_get]
  cases hb : st[b]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some, fillB_honest, fillB_cert, fillB_requests, fillB_get]
    have hc : (∀ a t, (B.attempts[a]?.map (fillA Γ B (K b))) = some t → t.started.isSome = true → a < β.first) ↔
        (∀ a t, B.attempts[a]? = some t → t.started.isSome = true → a < β.first) := by
      constructor
      · intro h a t ht hs; exact h a (fillA Γ B (K b) t) (by rw [ht]; rfl) hs
      · intro h a t ht hs
        obtain ⟨t₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact h a t₀ h₀ hs
    simp only [hc]
    split
    · show pure _ = pure _
      congr 2
      rw [fill_set]
      congr 1
    · rfl
end Neutral

section Hidden
variable {Γ : Setting N}

theorem fill_find (st : State N r) (K : ℕ → BKeys N r) (b a : ℕ) :
    find (fill Γ st K) b a = (find st b a).map fun p => (fillB Γ p.1 (K b), fillA Γ p.1 (K b) p.2) := by
  unfold find
  rw [fill_get]
  cases st[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, Option.bind_some, fillB_get]; cases B.attempts[a]? <;> rfl

/-- Replacing one attempt keeps the hidden checkers if the sums and messages taken stay, a signer whose binding changes
has taken no sum, and a start comes before any message is taken. -/
theorem hid_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) (hd : t'.d = t.d)
    (hpub : t'.pub = t.pub) (hsg : ∀ j, (t'.sg j).dealt = (t.sg j).dealt) (htook : t'.took = t.took) (hgot : t'.got = t.got)
    (hu : ∀ i, t'.under i ≠ t.under i → ∀ row, t.took i row = none)
    (hs : t'.started ≠ t.started → ∀ j row, t.got j row = none) :
    (∀ i, HidS Γ (B.put a t') i ↔ HidS Γ B i) ∧ (HidC Γ (B.put a t') ↔ HidC Γ B) := by
  have hget : ∀ a₀, (B.put a t').attempts[a₀]? = if a = a₀ then some t' else B.attempts[a₀]? := fun a₀ => by
    simp only [Batch.put, List.getElem?_set]
    by_cases e : a = a₀
    · subst e; simp [(List.getElem?_eq_some_iff.1 ha).1]
    · simp [e]
  have hmsg : ∀ j row c, message (B.put a t') t' j row c = message B t j row c := fun j row c => by
    simp only [message, Batch.put, hsg]
  have hsum : ∀ row c, sumTrue (B.put a t') t' row c = sumTrue B t row c := fun row c => by
    simp only [sumTrue, hmsg, hpub]; rfl
  have hsum' : ∀ (u : Attempt N r) row c, sumTrue (B.put a t') u row c = sumTrue B u row c := fun u row c => rfl
  refine ⟨fun i => ?_, ?_⟩
  · unfold HidS
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a₀ => ?_
    rw [hget]
    by_cases e : a = a₀
    · subst e
      simp only [ite_true, ha, Option.some.injEq, forall_eq', htook]
      refine forall₂_congr fun row M => imp_congr_right fun h => ?_
      rw [hsum]
      by_cases eu : t'.under i = t.under i
      · simp only [Attempt.chalOf, hd, eu, htook]
      · simp [hu i eu row] at h
    · simp only [e, ite_false, hsum']
  · unfold HidC
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a₀ => ?_
    rw [hget]
    by_cases e : a = a₀
    · subst e
      simp only [ite_true, ha, Option.some.injEq, forall_eq', hgot]
      refine forall₃_congr fun j row m => imp_congr_right fun h => ?_
      simp only [hmsg]
      by_cases es : t'.started = t.started
      · have : t'.chal0 Γ B.S = t.chal0 Γ B.S := by
          simp only [Attempt.chal0, Attempt.sum, es, hd, hgot, hpub]
        simp only [Batch.put, this]
      · simp [hs es j row] at h
    · simp only [e, ite_false]; rfl
end Hidden

section Neutral2
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

theorem fillB_put {B : Batch N r} {a : ℕ} {t' : Attempt N r} (K : BKeys N r)
    (hs : ∀ i, HidS Γ (B.put a t') i ↔ HidS Γ B i) (hc : HidC Γ (B.put a t') ↔ HidC Γ B) :
    fillB Γ (B.put a t') K = (fillB Γ B K).put a (fillA Γ B K t') := by
  rw [fillB_update (B := B) (B' := B.put a t') K rfl rfl rfl rfl hs hc]
  simp only [Batch.put, List.map_set]; rfl

theorem map_pure' {β γ : Type} (f : β → γ) (v : β) : f <$> (pure v : Prog Q R β) = pure (f v) := rfl

theorem parties_bind (st : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b : ℕ) (j : Fin N) (β : Binding) :
    parties up Γ (trueEngine A sh) (.inr (.bind b j β)) (fill Γ st K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.bind b j β)) (st, X) := by
  simp only [parties, fill_get]
  cases hb : st[b]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some, fillB_S, fillB_cert, fillB_honest, fillB_requests, fillB_bindings, fillB_top]
    by_cases h : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ (B.honest = true → β ∈ B.requests) ∧
        (∀ β' ∈ B.bindings j, β'.counter < β.counter) ∧ B.top j ≤ β.first
    · simp only [eq_true h, if_true, map_pure', fillRes, fill_set]; rfl
    · simp only [eq_false h, if_false, map_pure', fillRes]

theorem parties_start (st : State N r) (X : Hidden) (K : ℕ → BKeys N r) (hR : Real Γ sh (fill Γ st K))
    (hT : Γ.C.card < Γ.T) (b a : ℕ) (β : Binding) :
    parties up Γ (trueEngine A sh) (.inr (.start b a β)) (fill Γ st K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.start b a β)) (st, X) := by
  simp only [parties, fill_find]
  cases hf : find st b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some, fillB_honest, fillB_cert, fillA_started, fillB_requests]
    have hBound : (fillB Γ B (K b)).Bound Γ β ↔ B.Bound Γ β := Iff.rfl
    simp only [hBound]
    split
    · rename_i hcond
      show pure _ = pure _
      congr 2
      rw [fill_set]
      congr 1
      have hfb : (fill Γ st K)[b]? = some (fillB Γ B (K b)) := by rw [fill_get, hb]; rfl
      have hA := (hR b _ hfb).att (fillA Γ B (K b) t) (List.mem_of_getElem? (by rw [fillB_get, ha]; rfl))
      have hng : ∀ j row, t.got j row = none := fun j row =>
        no_got hA hcond.1 ((hR b _ hfb).nonempty hT) hcond.2.2.1 j row
      obtain ⟨hs, hc⟩ := hid_put (Γ := Γ) (t' := { t with started := some β }) ha rfl rfl (fun _ => rfl) rfl rfl
        (fun i h => absurd rfl h) (fun _ => hng)
      rw [fillB_put Γ (K b) hs hc]; rfl
    · rfl
end Neutral2

section Neutral3
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

theorem trueEngine_send (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (X : Hidden) :
    (trueEngine (Q := Q) (R := R) A sh).send id B t j row msg c X = pure (message B t j row c, X) := rfl

theorem pure_bind' {β γ : Type} (v : β) (f : β → Prog Q R γ) : (pure v >>= f) = f v := rfl

theorem parties_first (st : State N r) (X : Hidden) (K : ℕ → BKeys N r) (hR : Real Γ sh (fill Γ st K)) (b a : ℕ)
    (j : Fin N) :
    parties up Γ (trueEngine A sh) (.inr (.first b a j)) (fill Γ st K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.first b a j)) (st, X) := by
  simp only [parties, fill_find]
  cases hf : find st b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some, fillB_bindings]
    cases hβ : (B.bindings j).head? with
    | none => rfl
    | some β =>
      simp only [fillB_S, fillB_cert, fillA_under, fillB_honest, fillA_started]
      have hBound : (fillB Γ B (K b)).Bound Γ β ↔ B.Bound Γ β := Iff.rfl
      by_cases h : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧ B.Bound Γ β ∧
          (B.honest = true → t.started = some β)
      · simp only [hBound, eq_true h, if_true]
        rw [trueEngine_send, trueEngine_send, pure_bind', pure_bind', map_pure']
        simp only [message_fill, fillRes]
        congr 2
        rw [fill_set]
        congr 1
        have hfb : (fill Γ st K)[b]? = some (fillB Γ B (K b)) := by rw [fill_get, hb]; rfl
        have hA := (hR b _ hfb).att (fillA Γ B (K b) t) (List.mem_of_getElem? (by rw [fillB_get, ha]; rfl))
        have hnt : ∀ row, t.took j row = none := fun row => by
          cases e : t.took j row with
          | none => rfl
          | some _ => have := hA.tookUnder j row (by simp [e]); simp [h.2.2.1] at this
        obtain ⟨hs, hc⟩ := hid_put (Γ := Γ) (t' := { t.send j .digits (message B t j .digits 0) with
          under := update t.under j (some β) }) ha rfl rfl (fun _ => rfl) rfl rfl
          (fun i hi => by
            by_cases e : i = j
            · subst e; exact hnt
            · simp [update_of_ne e] at hi) (fun h' => absurd rfl h')
        rw [fillB_update (B := B) (B' := { B.put a { t.send j .digits (message B t j .digits 0) with
          under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }) (K b) rfl rfl rfl rfl
          hs hc]
        simp only [Batch.put, List.map_set]
        rfl
      · simp only [hBound, eq_false h, if_false]; rfl
end Neutral3

section Length
variable (Γ : Setting N) {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (E : Engine Q R N r σ)

/-- Every ask but a new batch keeps the number of batches. -/
theorem parties_length (x : Ask N r) (hx : x.isBatch = false) (z : State N r × σ) :
    Leaves (fun v => v.2.1.length = z.1.length) (parties up Γ E (.inr x) z) := by
  obtain ⟨st, e⟩ := z
  cases x with
  | batch => simp [Ask.isBatch] at hx
  | _ =>
    simp only [parties]
    repeat' (first
      | split
      | exact (rfl : st.length = st.length)
      | exact List.length_set ..
      | refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun ⟨_, _⟩ _ => ?_
      | refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_)

end Length

section Mix
open LowerBounds.Exact (law)
variable (Γ : Setting N) {β : Type}

theorem leaves_law' {P : β → Prop} {p : LowerBounds.Exact.Plain β} (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  exact lawWith_leaves hp _ v hv

/-- The kernel and then a step of a host, written as the step on the public state and then the kernel. -/
theorem kern_bind_commute (host : State N r × Hidden → LowerBounds.Exact.Plain (β × (State N r × Hidden)))
    (z : State N r × Hidden) (hcomm : ∀ K, host (fill Γ z.1 K, z.2) = fillRes Γ K <$> host z)
    (hlen : Leaves (fun v => v.2.1.length = z.1.length) (host z)) :
    (kern Γ z).bind (fun s => law (host s)) = (law (host z)).bind (refill Γ) := by
  unfold kern kernAt
  rw [PMF.bind_map]
  have e1 : ((fun s => law (host s)) ∘ fun Kf : Fin z.1.length → BKeys N r => (fill Γ z.1 (extK Kf), z.2)) =
      fun Kf => (law (host z)).map (fillRes Γ (extK Kf)) := by
    funext Kf; simp only [Function.comp, hcomm, LowerBounds.Exact.law_map]
  rw [e1]
  have e2 : ∀ v ∈ (law (host z)).support, refill Γ v =
      (unif (Fin z.1.length → BKeys N r)).map (fun Kf => fillRes Γ (extK Kf) v) := fun v hv => by
    rw [refill_eq Γ v (leaves_law' hlen v hv)]; rfl
  rw [bind_congr_supp _ e2]
  simp only [PMF.map]
  exact PMF.bind_comm _ _ _

/-- **A step that reads no hidden key is a mixture of refills.** -/
theorem mix_of_commute (host : State N r × Hidden → LowerBounds.Exact.Plain (β × (State N r × Hidden)))
    (z : State N r × Hidden) (hcomm : ∀ K, host (fill Γ z.1 K, z.2) = fillRes Γ K <$> host z)
    (hlen : Leaves (fun v => v.2.1.length = z.1.length) (host z)) :
    ((kern Γ z).bind (fun s => law (host s))).bind (refill Γ) = (kern Γ z).bind (fun s => law (host s)) := by
  rw [kern_bind_commute Γ host z hcomm hlen, mix_refill]
end Mix

/-! ## Checkers whose keys are already in place -/

section Filled
variable {Γ : Setting N}

/-- Signer `i`'s key in the batch is `K`'s, with the pads solved under it. -/
def FilledS (B : Batch N r) (K : BKeys N r) (i : Fin N) : Prop :=
  B.sg i = { B.sg i with key := K.1 i, keyPads := keyPadsOf B i (K.1 i) } ∧
    ∀ t ∈ B.attempts, t.sg i = { t.sg i with pads := padsOf B t i (K.1 i) }
/-- The coordinator's keys in the batch are `K`'s, with the pads solved under them. -/
def FilledC (B : Batch N r) (K : BKeys N r) : Prop :=
  B.co = ⟨K.2.1, K.2.2, keyPads0Of B K.2⟩ ∧ ∀ t ∈ B.attempts, t.co = coOf B t K.2

/-- Filling commutes with an update of a batch that keeps its fixed parts, where a checker whose hidden state changes
already has its key from `K`. -/
theorem fillB_update' {B B' : Batch N r} (K : BKeys N r) (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hco : B'.co = B.co)
    (hpub : B'.pub = B.pub) (hs : ∀ i, (HidS Γ B' i ↔ HidS Γ B i) ∨ FilledS B' K i)
    (hc : (HidC Γ B' ↔ HidC Γ B) ∨ FilledC B' K) :
    fillB Γ B' K = { B' with sg := (fillB Γ B K).sg, co := (fillB Γ B K).co, attempts := B'.attempts.map (fillA Γ B K) } := by
  have kp : ∀ i K₀, keyPadsOf B' i K₀ = keyPadsOf B i K₀ := fun i K₀ => by unfold keyPadsOf; rw [hpub, hS, hsg]
  have kp0 : ∀ K₀, keyPads0Of B' K₀ = keyPads0Of B K₀ := fun K₀ => by unfold keyPads0Of; rw [hpub, hS, hsg, hco]
  refine Batch.ext' rfl rfl ?_ ?_ rfl ?_ rfl rfl rfl rfl
  · funext i
    rcases hs i with h | ⟨hf, -⟩
    · by_cases hi : HidS Γ B i
      · rw [fillB_sg_pos (h.2 hi), fillB_sg_pos hi, hsg, kp]
      · rw [fillB_sg_neg (fun h' => hi (h.1 h')), fillB_sg_neg hi, hsg]
    · have e1 : (fillB Γ B' K).sg i = B'.sg i := by
        by_cases hi : HidS Γ B' i
        · rw [fillB_sg_pos hi]; exact hf.symm
        · rw [fillB_sg_neg hi]
      have e2 : (fillB Γ B K).sg i = B'.sg i := by
        by_cases hi : HidS Γ B i
        · rw [fillB_sg_pos hi, ← kp, ← hsg]; exact hf.symm
        · rw [fillB_sg_neg hi, hsg]
      show (fillB Γ B' K).sg i = (fillB Γ B K).sg i
      rw [e1, e2]
  · rcases hc with h | ⟨hf, -⟩
    · by_cases hi : HidC Γ B
      · rw [fillB_co_pos (h.2 hi), fillB_co_pos hi, kp0]
      · rw [fillB_co_neg (fun h' => hi (h.1 h')), fillB_co_neg hi, hco]
    · have e1 : (fillB Γ B' K).co = B'.co := by
        by_cases hi : HidC Γ B'
        · rw [fillB_co_pos hi]; exact hf.symm
        · rw [fillB_co_neg hi]
      have e2 : (fillB Γ B K).co = B'.co := by
        by_cases hi : HidC Γ B
        · rw [fillB_co_pos hi, ← kp0]; exact hf.symm
        · rw [fillB_co_neg hi, hco]
      show (fillB Γ B' K).co = (fillB Γ B K).co
      rw [e1, e2]
  · rw [fillB_attempts]
    refine List.map_congr_left fun t ht => Attempt.ext' rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
    · funext i
      rcases hs i with h | ⟨-, hf⟩
      · by_cases hi : HidS Γ B i
        · rw [fillA_sg_pos (h.2 hi), fillA_sg_pos hi, padsOf_congr hS]
        · rw [fillA_sg_neg (fun h' => hi (h.1 h')), fillA_sg_neg hi]
      · have e1 : (fillA Γ B' K t).sg i = t.sg i := by
          by_cases hi : HidS Γ B' i
          · rw [fillA_sg_pos hi]; exact (hf t ht).symm
          · rw [fillA_sg_neg hi]
        have e2 : (fillA Γ B K t).sg i = t.sg i := by
          by_cases hi : HidS Γ B i
          · rw [fillA_sg_pos hi, ← padsOf_congr hS]; exact (hf t ht).symm
          · rw [fillA_sg_neg hi]
        rw [e1, e2]
    · rcases hc with h | ⟨-, hf⟩
      · by_cases hi : HidC Γ B
        · rw [fillA_co_pos (h.2 hi), fillA_co_pos hi, coOf_congr hS]
        · rw [fillA_co_neg (fun h' => hi (h.1 h')), fillA_co_neg hi]
      · have e1 : (fillA Γ B' K t).co = t.co := by
          by_cases hi : HidC Γ B'
          · rw [fillA_co_pos hi]; exact (hf t ht).symm
          · rw [fillA_co_neg hi]
        have e2 : (fillA Γ B K t).co = t.co := by
          by_cases hi : HidC Γ B
          · rw [fillA_co_pos hi, ← coOf_congr hS]; exact (hf t ht).symm
          · rw [fillA_co_neg hi]
        rw [e1, e2]
end Filled

section Slots
variable {Γ : Setting N}

theorem put_get {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) (t' : Attempt N r) (a₀ : ℕ) :
    (B.put a t').attempts[a₀]? = if a = a₀ then some t' else B.attempts[a₀]? := by
  simp only [Batch.put, List.getElem?_set]
  by_cases e : a = a₀
  · subst e; simp [(List.getElem?_eq_some_iff.1 ha).1]
  · simp [e]

/-- Replacing an attempt keeps signer `j`'s hidden state if `j`'s sums taken and binding stay. -/
theorem hidS_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) (hd : t'.d = t.d)
    (hpub : t'.pub = t.pub) (hsg : ∀ k, (t'.sg k).dealt = (t.sg k).dealt) {j : Fin N}
    (htook : ∀ row, t'.took j row = t.took j row) (hu : t'.under j = t.under j) :
    HidS Γ (B.put a t') j ↔ HidS Γ B j := by
  have hsum : ∀ row c, sumTrue (B.put a t') t' row c = sumTrue B t row c := fun row c => by
    simp only [sumTrue, message, Batch.put, hsg, hpub]
  unfold HidS
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a₀ => ?_
  rw [put_get ha]
  by_cases e : a = a₀
  · subst e
    simp only [ite_true, ha, Option.some.injEq, forall_eq']
    refine forall₂_congr fun row M => ?_
    rw [htook, hsum]
    have : t'.chalOf Γ j = t.chalOf Γ j := by simp only [Attempt.chalOf, hd, hu, htook]
    rw [this]
  · simp only [e, ite_false]; rfl

/-- Replacing an attempt keeps the coordinator's hidden state if the messages taken and the start stay. -/
theorem hidC_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) (hd : t'.d = t.d)
    (hpub : t'.pub = t.pub) (hsg : ∀ k, (t'.sg k).dealt = (t.sg k).dealt) (hgot : t'.got = t.got)
    (hst : t'.started = t.started) : HidC Γ (B.put a t') ↔ HidC Γ B := by
  have hmsg : ∀ j row c, message (B.put a t') t' j row c = message B t j row c := fun j row c => by
    simp only [message, Batch.put, hsg]
  unfold HidC
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a₀ => ?_
  rw [put_get ha]
  by_cases e : a = a₀
  · subst e
    simp only [ite_true, ha, Option.some.injEq, forall_eq']
    have h0 : t'.chal0 Γ B.S = t.chal0 Γ B.S := by simp only [Attempt.chal0, Attempt.sum, hst, hd, hgot, hpub]
    have hS : (B.put a t').S = B.S := rfl
    rw [hgot]
    refine forall₃_congr fun j row m => imp_congr_right fun _ => ?_
    simp only [hS, h0, hmsg]
  · simp only [e, ite_false]; rfl

theorem filledS_put {B : Batch N r} {K : BKeys N r} {i : Fin N} (hf : FilledS B K i) {a : ℕ} {t t' : Attempt N r}
    (ha : B.attempts[a]? = some t) (hsg : t'.sg = t.sg) (hpub : t'.pub = t.pub) : FilledS (B.put a t') K i := by
  refine ⟨hf.1, fun u hu => ?_⟩
  simp only [Batch.put] at hu
  rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact hf.2 u hu
  · have := hf.2 t (List.mem_of_getElem? ha)
    have e1 : padsOf (B.put a u) u i (K.1 i) = padsOf B t i (K.1 i) := by
      unfold padsOf rowsOf; rw [hpub, hsg]; rfl
    rw [hsg, e1]; exact this

theorem hidS_cert_other {B : Batch N r} {i j : Fin N} (hij : j ≠ i) (x : Stmt N r) :
    HidS Γ { B with cert := update B.cert (some i) (some x) } j ↔ HidS Γ B j := by
  unfold HidS; simp only [update_of_ne (show (some j : Party N) ≠ some i by simpa using hij)]; rfl

theorem hidC_cert_signer {B : Batch N r} {i : Fin N} (x : Stmt N r) :
    HidC Γ { B with cert := update B.cert (some i) (some x) } ↔ HidC Γ B := by
  unfold HidC; simp only [update_of_ne (show (none : Party N) ≠ some i by simp)]; rfl

theorem not_hidS_cert {B : Batch N r} {i : Fin N} (x : Stmt N r) :
    ¬ HidS Γ { B with cert := update B.cert (some i) (some x) } i := by
  unfold HidS; simp
end Slots

section Drops
variable {Γ : Setting N}

theorem fillB_put' {B : Batch N r} {a : ℕ} {t' : Attempt N r} (K : BKeys N r)
    (hs : ∀ j, (HidS Γ (B.put a t') j ↔ HidS Γ B j) ∨ FilledS (B.put a t') K j)
    (hc : (HidC Γ (B.put a t') ↔ HidC Γ B) ∨ FilledC (B.put a t') K) :
    fillB Γ (B.put a t') K = (fillB Γ B K).put a (fillA Γ B K t') := by
  rw [fillB_update' (B := B) (B' := B.put a t') K rfl rfl rfl rfl hs hc]
  simp only [Batch.put, List.map_set]; rfl

theorem filledS_sg {B : Batch N r} {K : BKeys N r} {i : Fin N} (hf : FilledS B K i) {Γ : Setting N} :
    (fillB Γ B K).sg i = B.sg i := by
  by_cases h : HidS Γ B i
  · rw [fillB_sg_pos h]; exact hf.1.symm
  · rw [fillB_sg_neg h]

theorem filledS_pads {B : Batch N r} {K : BKeys N r} {i : Fin N} (hf : FilledS B K i) {Γ : Setting N}
    {t : Attempt N r} (ht : t ∈ B.attempts) : (fillA Γ B K t).sg i = t.sg i := by
  by_cases h : HidS Γ B i
  · rw [fillA_sg_pos h]; exact (hf.2 t ht).symm
  · rw [fillA_sg_neg h]

/-- **A signer's opening commutes with filling**, once its key is in place. -/
theorem drop_fill (st : State N r) (K : ℕ → BKeys N r) (b : ℕ) (B : Batch N r) (i : Fin N)
    (x : Stmt N r) (hf : HidS Γ B i → FilledS B (K b) i) :
    drop (fill Γ st K) b (fillB Γ B (K b)) i x = ((drop st b B i x).1, fill Γ (drop st b B i x).2 K) := by
  have hsg : (fillB Γ B (K b)).sg i = B.sg i := by
    by_cases h : HidS Γ B i
    · exact filledS_sg (hf h)
    · rw [fillB_sg_neg h]
  have hpads : (fillB Γ B (K b)).attempts.map (fun t => (t.sg i).pads) = B.attempts.map (fun t => (t.sg i).pads) := by
    rw [fillB_attempts, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp]
    by_cases h : HidS Γ B i
    · rw [filledS_pads (hf h) ht]
    · rw [fillA_sg_neg h]
  unfold drop
  simp only [hsg, hpads, fill_set, Prod.mk.injEq, true_and]
  congr 1
  rw [fillB_update' (B := B) (B' := { B with cert := update B.cert (some i) (some x) }) (K b) rfl rfl rfl rfl
    (fun j => ?_) (Or.inl (hidC_cert_signer x))]
  · rfl
  · by_cases e : j = i
    · subst e
      by_cases h : HidS Γ B j
      · exact Or.inr (hf h)
      · exact Or.inl ⟨fun h' => absurd h' (not_hidS_cert x), fun h' => absurd h' h⟩
    · exact Or.inl (hidS_cert_other e x)
end Drops

section Second
variable {Γ : Setting N}

theorem message_fillB {B : Batch N r} {K : BKeys N r} (u : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) :
    message (fillB Γ B K) u j row c = message B u j row c := by
  simp only [message, fillB_S, fillB_pub, fillB_rho, fillB_keyTags]

theorem message_att {B : Batch N r} {u u' : Attempt N r} (h : ∀ k, (u.sg k).dealt = (u'.sg k).dealt) (j : Fin N)
    (row : Row) (c : Fin 256 → ℤ) : message B u j row c = message B u' j row c := by
  simp only [message, h]

theorem received_fill {B : Batch N r} {K : BKeys N r} (t : Attempt N r) (row : Row) (i : Fin N)
    (s : Vec 6 Fq × Tag r) : received (fillB Γ B K) (fillA Γ B K t) row i s = received B t row i s := rfl

/-- Taking the sum of the digits: signer `i` stays hidden exactly when the sum is the true one. -/
theorem hidS_take_digits {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) {i : Fin N}
    (htk : ∀ row, t.took i row = none) (M : Vec 6 Fq) (hpub : t'.pub = t.pub)
    (hsg : ∀ k, (t'.sg k).dealt = (t.sg k).dealt) (htook : ∀ row, t'.took i row = if row = .digits then some M else none) :
    HidS Γ (B.put a t') i ↔ HidS Γ B i ∧ M = sumTrue B t .digits 0 := by
  have hsum : ∀ row c, sumTrue (B.put a t') t' row c = sumTrue B t row c := fun row c => by
    simp only [sumTrue, message, Batch.put, hsg, hpub]
  have hdig : ∀ c, sumTrue B t .digits c = sumTrue B t .digits 0 := fun c => by
    simp only [sumTrue]; congr 1
  unfold HidS
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun a₀ t₀ h₀ row M' hM' => ?_⟩, ?_⟩
    · by_cases e : a = a₀
      · subst e; rw [ha] at h₀; cases h₀; simp [htk] at hM'
      · exact h3 a₀ t₀ (by rw [put_get ha, if_neg e]; exact h₀) row M' hM'
    · have := h3 a t' (by rw [put_get ha, if_pos rfl]) .digits M (by rw [htook]; rfl)
      rw [this, hsum, hdig]
  · rintro ⟨⟨h1, h2, h3⟩, hM⟩
    refine ⟨h1, h2, fun a₀ t₀ h₀ row M' hM' => ?_⟩
    rw [put_get ha] at h₀
    by_cases e : a = a₀
    · subst e
      rw [if_pos rfl] at h₀; cases h₀
      rw [htook] at hM'
      split at hM'
      · rename_i er; subst er; cases hM'; rw [hsum, hdig]; exact hM
      · simp at hM'
    · rw [if_neg e] at h₀; exact h3 a₀ t₀ h₀ row M' hM'
end Second

section SecondStep
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

theorem trueEngine_accepts (id : ℕ × ℕ) (row : Row) (M : Vec 6 Fq) (X : Hidden) :
    (trueEngine (N := N) (r := r) (Q := Q) (R := R) A sh).accepts id row M X = True := rfl

/-- **Round 2 commutes with filling**, when the check reads the same under both keys and signer `i`'s key, if the step
reveals it or uses it on a false sum, is already in place. -/
theorem parties_second_fill (s : State N r) (X : Hidden) (K : ℕ → BKeys N r) (b a : ℕ) (i : Fin N)
    (s₁ : Vec 6 Fq × Tag r)
    (hcase : ∀ B t s', find s b a = some (B, t) → (t.under i).isSome → received B t .digits i s₁ = some s' →
      B.cert (some i) = none → t.took i .digits = none →
      sumTag (fillB Γ B (K b)) (fillA Γ B (K b) t) i .digits 0 s'.1 = sumTag B t i .digits 0 s'.1 ∧
      (∀ row, t.took i row = none) ∧
      (HidS Γ B i → FilledS B (K b) i ∨ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = sumTag B t i .digits 0 s'.1))) :
    parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) (fill Γ s K, X) =
      fillRes Γ K <$> parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) (s, X) := by
  simp only [parties, fill_find]
  cases hf : find s b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    obtain ⟨hb, ha⟩ := find_some hf
    simp only [Option.map_some, fillA_under, received_fill]
    cases hu : t.under i with
    | none => rfl
    | some β =>
      cases hr : received B t .digits i s₁ with
      | none => rfl
      | some s' =>
        simp only [fillB_cert, fillA_took]
        by_cases hc : B.cert (some i) = none ∧ t.took i .digits = none
        · obtain ⟨hchk, htk, hslot⟩ := hcase B t s' hf (by simp [hu]) hr hc.1 hc.2
          simp only [eq_true hc, if_true, hchk, trueEngine_accepts, and_true]
          by_cases hp : s'.2 = sumTag B t i .digits 0 s'.1
          · simp only [eq_true hp, if_true]
            rw [trueEngine_send, trueEngine_send, pure_bind', pure_bind', trueEngine_send, trueEngine_send, pure_bind',
              pure_bind', map_pure']
            simp only [fillRes, fill_set]
            have hd1 : ∀ k, (((fillA Γ B (K b) t).take i .digits s'.1).sg k).dealt =
                ((t.take i .digits s'.1).sg k).dealt := fun k => fillA_dealt k
            have hc1 : Attempt.chalOf Γ ((fillA Γ B (K b) t).take i .digits s'.1) i =
                Attempt.chalOf Γ (t.take i .digits s'.1) i := rfl
            rw [hc1, message_fillB, message_att hd1]
            set m₂ := message B (t.take i .digits s'.1) i .nonce (Attempt.chalOf Γ (t.take i .digits s'.1) i)
            have hd2 : ∀ k, ((((fillA Γ B (K b) t).take i .digits s'.1).send i .nonce m₂).sg k).dealt =
                (((t.take i .digits s'.1).send i .nonce m₂).sg k).dealt := fun k => fillA_dealt k
            rw [message_fillB, message_att hd2]
            set m₃ := message B ((t.take i .digits s'.1).send i .nonce m₂) i .rounding
              (Attempt.chalOf Γ (t.take i .digits s'.1) i)
            set t'' := ((t.take i .digits s'.1).send i .nonce m₂).send i .rounding m₃
            have hsg'' : t''.sg = t.sg := rfl
            have hpub'' : t''.pub = t.pub := rfl
            have htook'' : ∀ row, t''.took i row = if row = .digits then some s'.1 else none := fun row => by
              simp only [t'', send_took, take_took, true_and]
              split <;> simp_all
            have hs : ∀ j, (HidS Γ (B.put a t'') j ↔ HidS Γ B j) ∨ FilledS (B.put a t'') (K b) j := fun j => by
              by_cases e : j = i
              · subst e
                have hT := hidS_take_digits (Γ := Γ) ha htk s'.1 hpub'' (fun _ => rfl) htook''
                by_cases hH : HidS Γ B j
                · rcases hslot hH with hfs | ⟨hM, -⟩
                  · exact Or.inr (filledS_put hfs ha hsg'' hpub'')
                  · exact Or.inl (hT.trans ⟨fun h => h.1, fun h => ⟨h, hM⟩⟩)
                · exact Or.inl (hT.trans ⟨fun h => absurd h.1 hH, fun h => absurd h hH⟩)
              · refine Or.inl (hidS_put (t' := t'') (j := j) ha rfl hpub'' (fun _ => rfl) (fun row => ?_) rfl)
                simp only [t'', send_took, take_took, e, false_and, ite_false]
            have hcC : HidC Γ (B.put a t'') ↔ HidC Γ B := hidC_put (t' := t'') ha rfl hpub'' (fun _ => rfl) rfl rfl
            rw [fillB_put' (K b) hs (Or.inl hcC), fillA_send, fillA_send, fillA_take]
          · simp only [eq_false hp, if_false, map_pure', fillRes]
            rw [drop_fill s K b B i _ (fun h => ?_)]
            rcases hslot h with h' | ⟨-, h'⟩
            · exact h'
            · exact absurd h' hp
        · simp only [eq_false hc, if_false]; rfl
end SecondStep

/-! ## Keys that one step decides -/

section Slot
variable {L : ℕ}

/-- The keys with signer `i`'s key of batch `b` replaced by `x`. -/
def updS (Kf : Fin L → BKeys N r) (b : Fin L) (i : Fin N) (x : Key r) : Fin L → BKeys N r :=
  update Kf b (update (Kf b).1 i x, (Kf b).2)
/-- The keys with the coordinator's key of batch `b` replaced by `x`. -/
def updC (Kf : Fin L → BKeys N r) (b : Fin L) (x : CKey N r) : Fin L → BKeys N r :=
  update Kf b ((Kf b).1, x)

/-- Swapping one signer's key between two draws of keys. -/
def swapS (b : Fin L) (i : Fin N) : (Fin L → BKeys N r) × (Fin L → BKeys N r) ≃ (Fin L → BKeys N r) × (Fin L → BKeys N r) where
  toFun p := (updS p.2 b i ((p.1 b).1 i), updS p.1 b i ((p.2 b).1 i))
  invFun p := (updS p.2 b i ((p.1 b).1 i), updS p.1 b i ((p.2 b).1 i))
  left_inv p := by
    obtain ⟨K1, K2⟩ := p
    simp only [updS, update_self, Prod.mk.injEq]
    constructor <;> funext c <;> by_cases e : c = b
    · subst e; simp
    · simp [update_of_ne e]
    · subst e; simp
    · simp [update_of_ne e]
  right_inv p := by
    obtain ⟨K1, K2⟩ := p
    simp only [updS, update_self, Prod.mk.injEq]
    constructor <;> funext c <;> by_cases e : c = b
    · subst e; simp
    · simp [update_of_ne e]
    · subst e; simp
    · simp [update_of_ne e]

/-- Swapping the coordinator's keys between two draws of keys. -/
def swapC (b : Fin L) : (Fin L → BKeys N r) × (Fin L → BKeys N r) ≃ (Fin L → BKeys N r) × (Fin L → BKeys N r) where
  toFun p := (updC p.2 b (p.1 b).2, updC p.1 b (p.2 b).2)
  invFun p := (updC p.2 b (p.1 b).2, updC p.1 b (p.2 b).2)
  left_inv p := by
    obtain ⟨K1, K2⟩ := p
    simp only [updC, update_self, Prod.mk.injEq]
    constructor <;> funext c <;> by_cases e : c = b
    · subst e; simp
    · simp [update_of_ne e]
    · subst e; simp
    · simp [update_of_ne e]
  right_inv p := by
    obtain ⟨K1, K2⟩ := p
    simp only [updC, update_self, Prod.mk.injEq]
    constructor <;> funext c <;> by_cases e : c = b
    · subst e; simp
    · simp [update_of_ne e]
    · subst e; simp
    · simp [update_of_ne e]

theorem unif_updS (b : Fin L) (i : Fin N) :
    (unif (Fin L → BKeys N r)).bind (fun Kf => (unif (Fin L → BKeys N r)).map fun Kf' => updS Kf' b i ((Kf b).1 i)) =
      unif _ := by
  refine ext_mean fun g => ?_
  rw [mean_bind]
  simp only [mean_map]
  have e1 := mean_unif_prod (α := Fin L → BKeys N r) (β := Fin L → BKeys N r) (fun p => g (swapS b i p).1)
  have e2 := mean_unif_equiv (swapS (N := N) (r := r) b i) (fun p => g p.1)
  have e3 := mean_unif_prod (α := Fin L → BKeys N r) (β := Fin L → BKeys N r) (fun p => g p.1)
  simp only [mean_const] at e3
  rw [← e3, ← e2, e1]; rfl


theorem unif_updC (b : Fin L) :
    (unif (Fin L → BKeys N r)).bind (fun Kf => (unif (Fin L → BKeys N r)).map fun Kf' => updC Kf' b (Kf b).2) =
      unif _ := by
  refine ext_mean fun g => ?_
  rw [mean_bind]
  simp only [mean_map]
  have e1 := mean_unif_prod (α := Fin L → BKeys N r) (β := Fin L → BKeys N r) (fun p => g (swapC b p).1)
  have e2 := mean_unif_equiv (swapC (N := N) (r := r) b) (fun p => g p.1)
  have e3 := mean_unif_prod (α := Fin L → BKeys N r) (β := Fin L → BKeys N r) (fun p => g p.1)
  simp only [mean_const] at e3
  rw [← e3, ← e2, e1]; rfl
end Slot

section SlotMix
open LowerBounds.Exact (law)
variable (Γ : Setting N) {β : Type}

theorem fillB_congr_key {B : Batch N r} {K K' : BKeys N r} (h1 : ∀ j, HidS Γ B j → K.1 j = K'.1 j)
    (h2 : HidC Γ B → K.2 = K'.2) : fillB Γ B K = fillB Γ B K' := by
  refine Batch.ext' rfl rfl ?_ ?_ rfl ?_ rfl rfl rfl rfl
  · funext j; by_cases h : HidS Γ B j
    · rw [fillB_sg_pos h, fillB_sg_pos h, h1 j h]
    · rw [fillB_sg_neg h, fillB_sg_neg h]
  · by_cases h : HidC Γ B
    · rw [fillB_co_pos h, fillB_co_pos h, h2 h]
    · rw [fillB_co_neg h, fillB_co_neg h]
  · rw [fillB_attempts, fillB_attempts]
    refine List.map_congr_left fun t _ => Attempt.ext' rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
    · funext j; by_cases h : HidS Γ B j
      · rw [fillA_sg_pos h, fillA_sg_pos h, h1 j h]
      · rw [fillA_sg_neg h, fillA_sg_neg h]
    · by_cases h : HidC Γ B
      · rw [fillA_co_pos h, fillA_co_pos h, h2 h]
      · rw [fillA_co_neg h, fillA_co_neg h]

theorem fill_updS {L : ℕ} (st : State N r) (Kf : Fin L → BKeys N r) (b : Fin L) (i : Fin N) (x : Key r)
    (hn : ∀ B, st[(b : ℕ)]? = some B → ¬ HidS Γ B i) : fill Γ st (extK (updS Kf b i x)) = fill Γ st (extK Kf) := by
  refine List.ext_getElem? fun c => ?_
  rw [fill_get, fill_get]
  cases hc : st[c]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases e : c = b
    · subst e
      refine fillB_congr_key Γ (fun j hj => ?_) (fun _ => ?_)
      · have hji : j ≠ i := fun h => hn B hc (h ▸ hj)
        simp [extK, updS, hji]
      · simp [extK, updS]
    · have : (c : ℕ) ≠ (b : ℕ) := e
      congr 1
      by_cases hcL : c < L
      · have : (⟨c, hcL⟩ : Fin L) ≠ b := fun h => e (by rw [← h])
        simp [extK, hcL, updS, update_of_ne this]
      · simp [extK, hcL]

theorem fill_updC {L : ℕ} (st : State N r) (Kf : Fin L → BKeys N r) (b : Fin L) (x : CKey N r)
    (hn : ∀ B, st[(b : ℕ)]? = some B → ¬ HidC Γ B) : fill Γ st (extK (updC Kf b x)) = fill Γ st (extK Kf) := by
  refine List.ext_getElem? fun c => ?_
  rw [fill_get, fill_get]
  cases hc : st[c]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases e : c = b
    · subst e
      refine fillB_congr_key Γ (fun j _ => ?_) (fun h => absurd h (hn B hc))
      simp [extK, updC]
    · congr 1
      by_cases hcL : c < L
      · have : (⟨c, hcL⟩ : Fin L) ≠ b := fun h => e (by rw [← h])
        simp [extK, hcL, updC, update_of_ne this]
      · simp [extK, hcL]

/-- **A step that decides one signer's key is a mixture of refills**, if it commutes with filling whenever the two keys
of that signer agree. -/
theorem mix_of_slotS (host : State N r × Hidden → LowerBounds.Exact.Plain (β × (State N r × Hidden)))
    (z : State N r × Hidden) (b : Fin z.1.length) (i : Fin N)
    (hcomm : ∀ Kf Kf' : Fin z.1.length → BKeys N r, (Kf' b).1 i = (Kf b).1 i →
      host (fill Γ z.1 (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ z.1 (extK Kf), z.2))
    (hdec : ∀ Kf : Fin z.1.length → BKeys N r, Leaves (fun v => v.2.1.length = z.1.length ∧
      ∀ B, v.2.1[(b : ℕ)]? = some B → ¬ HidS Γ B i) (host (fill Γ z.1 (extK Kf), z.2))) :
    ((kern Γ z).bind (fun s => law (host s))).bind (refill Γ) = (kern Γ z).bind (fun s => law (host s)) := by
  set G : (Fin z.1.length → BKeys N r) → PMF (β × (State N r × Hidden)) :=
    fun Kf => law (host (fill Γ z.1 (extK Kf), z.2))
  have hk : (kern Γ z).bind (fun s => law (host s)) = (unif _).bind G := by
    unfold kern kernAt; rw [PMF.bind_map]; rfl
  rw [hk, PMF.bind_bind]
  have step : ∀ Kf, (G Kf).bind (refill Γ) =
      (unif (Fin z.1.length → BKeys N r)).bind fun Kf' => G (updS Kf' b i ((Kf b).1 i)) := fun Kf => by
    have e1 : ∀ v ∈ (G Kf).support, refill Γ v =
        (unif (Fin z.1.length → BKeys N r)).map fun Kf' => fillRes Γ (extK (updS Kf' b i ((Kf b).1 i))) v := by
      intro v hv
      obtain ⟨hl, hn⟩ := leaves_law' (hdec Kf) v hv
      rw [refill_eq Γ v hl]
      congr 1; funext Kf'
      simp only [refillWith, fillRes, fill_updS Γ v.2.1 Kf' b i _ hn]
    rw [bind_congr_supp _ e1]
    have e2 : ∀ Kf', G (updS Kf' b i ((Kf b).1 i)) = (G Kf).map (fillRes Γ (extK (updS Kf' b i ((Kf b).1 i)))) := by
      intro Kf'
      simp only [G]
      rw [hcomm Kf (updS Kf' b i ((Kf b).1 i)) (by simp [updS]), LowerBounds.Exact.law_map]
    simp only [e2, PMF.map]
    exact PMF.bind_comm _ _ _
  simp only [step]
  conv_rhs => rw [← unif_updS (N := N) (r := r) b i]
  rw [PMF.bind_bind]
  congr 1; funext Kf
  rw [PMF.bind_map]; rfl
end SlotMix

section SlotMixC
open LowerBounds.Exact (law)
variable (Γ : Setting N) {β : Type}

/-- **A step that decides the coordinator's key is a mixture of refills**, as for a signer's key. -/
theorem mix_of_slotC (host : State N r × Hidden → LowerBounds.Exact.Plain (β × (State N r × Hidden)))
    (z : State N r × Hidden) (b : Fin z.1.length)
    (hcomm : ∀ Kf Kf' : Fin z.1.length → BKeys N r, (Kf' b).2 = (Kf b).2 →
      host (fill Γ z.1 (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ z.1 (extK Kf), z.2))
    (hdec : ∀ Kf : Fin z.1.length → BKeys N r, Leaves (fun v => v.2.1.length = z.1.length ∧
      ∀ B, v.2.1[(b : ℕ)]? = some B → ¬ HidC Γ B) (host (fill Γ z.1 (extK Kf), z.2))) :
    ((kern Γ z).bind (fun s => law (host s))).bind (refill Γ) = (kern Γ z).bind (fun s => law (host s)) := by
  set G : (Fin z.1.length → BKeys N r) → PMF (β × (State N r × Hidden)) :=
    fun Kf => law (host (fill Γ z.1 (extK Kf), z.2))
  have hk : (kern Γ z).bind (fun s => law (host s)) = (unif _).bind G := by
    unfold kern kernAt; rw [PMF.bind_map]; rfl
  rw [hk, PMF.bind_bind]
  have step : ∀ Kf, (G Kf).bind (refill Γ) =
      (unif (Fin z.1.length → BKeys N r)).bind fun Kf' => G (updC Kf' b (Kf b).2) := fun Kf => by
    have e1 : ∀ v ∈ (G Kf).support, refill Γ v =
        (unif (Fin z.1.length → BKeys N r)).map fun Kf' => fillRes Γ (extK (updC Kf' b (Kf b).2)) v := by
      intro v hv
      obtain ⟨hl, hn⟩ := leaves_law' (hdec Kf) v hv
      rw [refill_eq Γ v hl]
      congr 1; funext Kf'
      simp only [refillWith, fillRes, fill_updC Γ v.2.1 Kf' b _ hn]
    rw [bind_congr_supp _ e1]
    have e2 : ∀ Kf', G (updC Kf' b (Kf b).2) = (G Kf).map (fillRes Γ (extK (updC Kf' b (Kf b).2))) := by
      intro Kf'
      simp only [G]
      rw [hcomm Kf (updC Kf' b (Kf b).2) (by simp [updC]), LowerBounds.Exact.law_map]
    simp only [e2, PMF.map]
    exact PMF.bind_comm _ _ _
  simp only [step]
  conv_rhs => rw [← unif_updC (N := N) (r := r) b]
  rw [PMF.bind_bind]
  congr 1; funext Kf
  rw [PMF.bind_map]; rfl
end SlotMixC

section SumTagFill
variable {Γ : Setting N}

theorem filledS_fillB {B : Batch N r} {K K' : BKeys N r} {i : Fin N} (hK : K'.1 i = K.1 i) :
    HidS Γ B i → FilledS (fillB Γ B K) K' i := fun h => by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [fillB_sg_pos h, hK, keyPadsOf_fill]
  · obtain ⟨t₀, ht₀, rfl⟩ := mem_fillB.1 ht
    rw [fillA_sg_pos h, hK, padsOf_fill]

/-- Signer `i`'s test reads the same after filling, if `i`'s key, when hidden, is already in place. -/
theorem sumTag_fill {B : Batch N r} {K : BKeys N r} {i : Fin N} (hf : HidS Γ B i → FilledS B K i) {t : Attempt N r}
    (ht : t ∈ B.attempts) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag (fillB Γ B K) (fillA Γ B K t) i row c M = sumTag B t i row c M := by
  have e1 : (fillB Γ B K).sg i = B.sg i := by
    by_cases h : HidS Γ B i
    · exact filledS_sg (hf h)
    · rw [fillB_sg_neg h]
  have e2 : (fillA Γ B K t).sg i = t.sg i := by
    by_cases h : HidS Γ B i
    · exact filledS_pads (hf h) ht
    · rw [fillA_sg_neg h]
  simp only [sumTag, e1, e2, fillB_S, fillB_pub, fillA_pub]

/-- The coordinator's test reads the same after filling, if its key, when hidden, is already in place. -/
theorem shareTag_fill {B : Batch N r} {K : BKeys N r} (hf : HidC Γ B → FilledC B K) {t : Attempt N r}
    (ht : t ∈ B.attempts) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) (tags : Fin N → Tag r) :
    shareTag (fillB Γ B K) (fillA Γ B K t) j row c M tags = shareTag B t j row c M tags := by
  have e1 : (fillB Γ B K).co = B.co := by
    by_cases h : HidC Γ B
    · rw [fillB_co_pos h]; exact (hf h).1.symm
    · rw [fillB_co_neg h]
  have e2 : (fillA Γ B K t).co = t.co := by
    by_cases h : HidC Γ B
    · rw [fillA_co_pos h]; exact ((hf h).2 t ht).symm
    · rw [fillA_co_neg h]
  simp only [shareTag, e1, e2, fillB_S, fillB_pub, fillA_pub]

theorem filledC_fillB {B : Batch N r} {K K' : BKeys N r} (hK : K'.2 = K.2) :
    HidC Γ B → FilledC (fillB Γ B K) K' := fun h => by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [fillB_co_pos h, hK, keyPads0Of_fill]
  · obtain ⟨t₀, ht₀, rfl⟩ := mem_fillB.1 ht
    rw [fillA_co_pos h, hK, coOf_fill]
end SumTagFill

section SecondMix
open LowerBounds.Exact (law)

theorem sumTrue_digits (B : Batch N r) (t : Attempt N r) (c : Fin 256 → ℤ) :
    sumTrue B t .digits c = sumTrue B t .digits 0 := by
  simp only [sumTrue]; congr 1

theorem sumTrue_att {B B' : Batch N r} {t t' : Attempt N r} (hS : B'.S = B.S) (hpub : B'.pub = B.pub)
    (hsg : B'.sg = B.sg) (htpub : t'.pub = t.pub) (htsg : t'.sg = t.sg) (row : Row) (c : Fin 256 → ℤ) :
    sumTrue B' t' row c = sumTrue B t row c := by
  simp only [sumTrue, message, hS, hpub, hsg, htpub, htsg]
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)

/-- In round 2, a signer that takes a false sum or opens its seed is no longer hidden. -/
theorem second_decides (s : State N r) (X : Hidden) (b a : ℕ) (i : Fin N) (s₁ : Vec 6 Fq × Tag r) {B : Batch N r}
    {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {s' : Vec 6 Fq × Tag r}
    (hr : received B t .digits i s₁ = some s') (hc : B.cert (some i) = none ∧ t.took i .digits = none)
    (hnot : ¬ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = sumTag B t i .digits 0 s'.1)) :
    Leaves (fun v => v.2.1.length = s.length ∧ ∀ B', v.2.1[b]? = some B' → ¬ HidS Γ B' i)
      (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hbl : b < s.length := (List.getElem?_eq_some_iff.1 hb).1
  simp only [parties, hf, hu, hr, eq_true hc, if_true, trueEngine_accepts, and_true]
  by_cases hp : s'.2 = sumTag B t i .digits 0 s'.1
  · simp only [eq_true hp, if_true]
    rw [trueEngine_send, pure_bind', trueEngine_send, pure_bind']
    refine ⟨List.length_set .., fun B' hB' => ?_⟩
    rw [List.getElem?_set_self hbl] at hB'
    cases hB'
    have hM : s'.1 ≠ sumTrue B t .digits 0 := fun h => hnot ⟨h, hp⟩
    intro hH
    have := hH.2.2 a _ (by rw [put_get ha, if_pos rfl]) .digits s'.1 (by simp [send_took, take_took])
    exact hM (this.trans ((sumTrue_att (B := B) (t := t) rfl rfl rfl rfl rfl _ _).trans (sumTrue_digits B t _)))
  · simp only [eq_false hp, if_false]
    refine ⟨List.length_set .., fun B' hB' => ?_⟩
    simp only [drop, List.getElem?_set_self hbl, Option.some.injEq] at hB'
    subst hB'
    exact not_hidS_cert _
end SecondMix

section SecondMix2
open LowerBounds.Exact (law)

theorem leaves_mono'' {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) (A : Mat)

theorem sumTag_of_real {s : State N r} (hR : Real Γ sh s) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find s b a = some (B, t)) {i : Fin N} (hi : i ∈ B.S) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag B t i row c M = mac (B.sg i).key (M - sumTrue B t row c) + tagTrue B t row c i := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := hR b B hb
  obtain ⟨X, hX⟩ := (hB.att t (List.mem_of_getElem? ha)).pub
  exact sumTag_eq hB.pub hX hi row c M

theorem sumTag_true_of_real {s : State N r} (hR : Real Γ sh s) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find s b a = some (B, t)) {i : Fin N} (hi : i ∈ B.S) (row : Row) (c : Fin 256 → ℤ) :
    sumTag B t i row c (sumTrue B t row c) = tagTrue B t row c i := by
  rw [sumTag_of_real Γ sh hR hf hi, sub_self, mac_zero, zero_add]

/-- **Round 2 is a mixture of refills.** -/
theorem mix_second (z : State N r × Hidden) (hz : ∀ K, Real Γ sh (fill Γ z.1 K)) (b a : ℕ) (i : Fin N)
    (s₁ : Vec 6 Fq × Tag r) :
    ((kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) s))).bind (refill Γ) =
      (kern Γ z).bind (fun s => law (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) s)) := by
  -- a filled representative of the public state
  set st₀ := fill Γ z.1 (fun _ => 0)
  have hk : kern Γ z = kern Γ (st₀, z.2) := (kern_fill Γ z.1 z.2 _).symm
  have hz₀ : ∀ K, Real Γ sh (fill Γ st₀ K) := fun K => by rw [fill_fill]; exact hz K
  have hR₀ : Real Γ sh st₀ := hz _
  rw [hk]
  set host := fun s => parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) s
  have hlen : Leaves (fun v => v.2.1.length = st₀.length) (host (st₀, z.2)) :=
    parties_length Γ up _ (.second b a i s₁) rfl (st₀, z.2)
  -- the steps that read no hidden key, or read it on the true sum
  have full : (∀ B t s', find st₀ b a = some (B, t) → (t.under i).isSome → received B t .digits i s₁ = some s' →
      B.cert (some i) = none → t.took i .digits = none →
      ¬ HidS Γ B i ∨ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = tagTrue B t .digits 0 i)) →
      ((kern Γ (st₀, z.2)).bind (fun s => law (host s))).bind (refill Γ) =
        (kern Γ (st₀, z.2)).bind (fun s => law (host s)) := fun hfull => by
    refine mix_of_commute Γ host (st₀, z.2) (fun K => ?_) hlen
    refine parties_second_fill Γ sh up A st₀ z.2 K b a i s₁ fun B t s' hf hu hr hc htk => ?_
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hR₀ b B hb).att t (List.mem_of_getElem? ha)
    have htk0 : ∀ row, t.took i row = none := fun row => by
      cases e : t.took i row with
      | none => rfl
      | some _ => have := (hA.tookOrder i row (by simp [e])).1; simp [htk] at this
    have hfb : (fill Γ st₀ K)[b]? = some (fillB Γ B (K b)) := by rw [fill_get, hb]; rfl
    have hfd : find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) := by rw [fill_find, hf]; rfl
    rcases hfull B t s' hf hu hr hc htk with hH | ⟨hM, hT⟩
    · refine ⟨sumTag_fill (fun h => absurd h hH) (List.mem_of_getElem? ha) _ _ _, htk0, fun h => absurd h hH⟩
    · have hiS : i ∈ B.S := (mem_sdiff.1 (hA.under i hu).1).1
      refine ⟨?_, htk0, fun _ => Or.inr ⟨hM, ?_⟩⟩
      · rw [hM, ← sumTrue_fill (Γ := Γ) (K := K b) (t := t), sumTag_true_of_real Γ sh (hz₀ K) hfd hiS,
          sumTrue_fill, sumTag_true_of_real Γ sh hR₀ hf hiS]
        simp only [tagTrue, message_fill, fillB_S]
      · rw [hM, sumTag_true_of_real Γ sh hR₀ hf hiS]; exact hT
  by_cases hact : ∃ B t s', find st₀ b a = some (B, t) ∧ (t.under i).isSome ∧ received B t .digits i s₁ = some s' ∧
      B.cert (some i) = none ∧ t.took i .digits = none ∧ HidS Γ B i ∧
      ¬ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = tagTrue B t .digits 0 i)
  · obtain ⟨B, t, s', hf, hu, hr, hc, htk, hH, hD⟩ := hact
    obtain ⟨hb, ha⟩ := find_some hf
    have hbl : b < st₀.length := (List.getElem?_eq_some_iff.1 hb).1
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
    have hiS : i ∈ B.S := (mem_sdiff.1 hH.1).1
    have hfd : ∀ K, find (fill Γ st₀ K) b a = some (fillB Γ B (K b), fillA Γ B (K b) t) := fun K => by
      rw [fill_find, hf]; rfl
    have htk0 : ∀ row, t.took i row = none := fun row => by
      have hA := (hR₀ b B hb).att t (List.mem_of_getElem? ha)
      cases e : t.took i row with
      | none => rfl
      | some _ => have := (hA.tookOrder i row (by simp [e])).1; simp [htk] at this
    refine mix_of_slotS Γ host (st₀, z.2) ⟨b, hbl⟩ i (fun Kf Kf' hag => ?_) (fun Kf => ?_)
    · show host (fill Γ st₀ (extK Kf'), z.2) = fillRes Γ (extK Kf') <$> host (fill Γ st₀ (extK Kf), z.2)
      rw [← fill_fill Γ st₀ (extK Kf) (extK Kf')]
      refine parties_second_fill Γ sh up A (fill Γ st₀ (extK Kf)) z.2 (extK Kf') b a i s₁
        fun B' t' s'' hf' _ _ _ _ => ?_
      rw [hfd] at hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      have hagree : (extK Kf' b).1 i = (extK Kf b).1 i := by simp [extK, hbl, hag]
      have hfs : HidS Γ (fillB Γ B (extK Kf b)) i → FilledS (fillB Γ B (extK Kf b)) (extK Kf' b) i :=
        fun h => filledS_fillB hagree ((hidS_fill i).1 h)
      refine ⟨sumTag_fill hfs (mem_fillB.2 ⟨t, List.mem_of_getElem? ha, rfl⟩) _ _ _, fun row => ?_,
        fun h => Or.inl (hfs h)⟩
      exact htk0 row
    · have hnot : ¬ (s'.1 = sumTrue (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) .digits 0 ∧
          s'.2 = sumTag (fillB Γ B (extK Kf b)) (fillA Γ B (extK Kf b) t) i .digits 0 s'.1) := by
        rintro ⟨h1, h2⟩
        apply hD
        refine ⟨by rw [h1, sumTrue_fill], ?_⟩
        rw [h2, h1, sumTag_true_of_real Γ sh (hz₀ _) (hfd _) hiS]
        simp only [tagTrue, message_fill, fillB_S]
      have hL := second_decides Γ sh up A (fill Γ st₀ (extK Kf)) z.2 b a i s₁ (s' := s') (hfd _)
        (show (fillA Γ B (extK Kf b) t).under i = some β from hβ) (by rw [received_fill]; exact hr)
        ⟨hc, htk⟩ hnot
      exact leaves_mono'' hL fun v ⟨h1, h2⟩ => ⟨by rw [h1, fill_length], h2⟩
  · refine full fun B t s' hf hu hr hc htk => ?_
    by_cases hH : HidS Γ B i
    · right
      by_contra hD
      exact hact ⟨B, t, s', hf, hu, hr, hc, htk, hH, hD⟩
    · exact Or.inl hH
end SecondMix2
end GyreHelped.Blame
