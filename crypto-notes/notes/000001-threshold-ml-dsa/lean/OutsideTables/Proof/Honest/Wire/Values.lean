import OutsideTables.Proof.Honest.Wire.Pure
import OutsideTables.Proof.Honest.Defs
import OutsideTables.Proof.Wire.Grid
import SeedEngine.Proof.Pads
import Common.Tools.Ring

/-! # What the coordinator reads from true messages -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp Row index statistic)
open OutsideTables.Honest (OfBatch number)
variable {p : Profile} {R : Rings p} (g : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (key : Key) (I : MoulinTables.Vault p.helpers)
  (v : Choices p) (T : Tally R)

/-- What is named, with the points of the key. -/
def namedOf (k : p.Helper → KeyPart R) (ν : Named R) : Named R := { ν with points a := { ν.points a with toKeyPart := k a } }
def ptsAt (a : p.Helper) : Mine R := (truthAt g key I 0).fill C' (namedOf T.key T.ν).slot (namedOf T.key T.ν).points a
/-- The tally holds the true messages, for the noises `u`. -/
structure Faithful (u : p.Helper → Fin p.most → Pair) : Prop where
  handed : ∀ a ∉ C, T.handed a = handAt g C Cs (ptsAt g C' key I T a) (namedOf T.key T.ν) key.1.2 a (u a) 0 v.order
  enrolled : ∀ a ∉ C, T.enrolled a = enrolAt g Cs (ptsAt g C' key I T a) a v.signers
  shows : ∀ i < p.most, ∀ t, let a := p.keeper (.attempt (nameOf 0 i)) t
    T.sealed.1 i t = if a ∈ C then fun b => g (.oracle (.show (nameOf 0 i) a b 0)) else (T.handed a).sealed.1 i t
  seals : ∀ i < p.most, ∀ t, let a := p.keeper (.coin (nameOf 0 i)) t
    T.sealed.2 i t = if a ∈ C then g (.oracle (.commit (nameOf 0 i) a 0)) else (T.handed a).sealed.2 i t
  off : ∀ a i, (a ∉ p.wide (nameOf 0 i) \ C → (beyond (u a) i).1 = 0) ∧ (a ∉ p.narrow (nameOf 0 i) \ C → (beyond (u a) i).2 = 0)
/-- The true values under a label. -/
def heldAt (S : Finset p.Holder) (x : Position) : Held R := fun k => (truthAt g key I 0).vectors (2 * v.stock) (homes (R := R) S x k.group) k
/-- The position names an attempt and a kit of the batch. -/
def Inside (x : Position) : Prop := ∃ i < v.stock, ∃ i' < 2 * v.stock, x.attempt = nameOf 0 i ∧ x.kit = nameOf 0 i'

variable {g C C' Cs key I v T} {u : p.Helper → Fin p.most → Pair} {ε ε' : ℝ}
theorem beyond_lt {β : Type} [Zero β] (f : Fin p.most → β) {i : ℕ} (h : i < p.most) : beyond f i = f ⟨i, h⟩ := dif_pos h
theorem vectors_kits (m : Mine R) {z : Home p} (h : z.group ≠ 2) (n n' : ℕ) : m.vectors n z = m.vectors n' z := by
  cases z
  exacts [rfl, rfl, absurd rfl h]
section True
variable (h : Faithful g C C' Cs key I v T u) (fit : v.order.Fits)
include h fit
theorem Faithful.gift {i : ℕ} (hi : i < v.stock) {a} (ha : a ∉ C) : T.gift (nameOf 0 i) a =
    (giftAt g C Cs (ptsAt g C' key I T a) (namedOf T.key T.ν) key.1.2 a v.signers (nameOf 0 i) (beyond (u a) i)).1 := by
  have lt : i < p.most := hi.trans_le fit.2.1
  simp only [Tally.gift, Nat.unpair_pair, h.handed a ha, handAt, beyond_lt _ lt, gifts]
  rw [if_pos (show i < v.order.attempts from hi)]; rfl
theorem Faithful.rows {x : Position} (hx : Inside v x) (k : Kind) {a} (ha : a ∉ C) (hs : a ∈ R.senders (homes (R := R) v.signers x k.group) k) :
    let z := homes (R := R) v.signers x k.group
    T.rows C v z a k = (ptsAt g C' key I T a).packed (2 * v.stock) z a k - ∑ j ∈ v.signers \ Cs, (g (.rows z) : Streams R) k a j := by
  obtain ⟨i, hi, i', hi', e₁, e₂⟩ := hx
  have key' (z : Home p) (n : ℕ) (hz : k.group = z.group) (hs : a ∈ R.senders z k) (hn : z.group ≠ 2 ∨ n = 2 * v.stock) :
      (ptsAt g C' key I T a).rows n z a (v.signers \ Cs) (g (.rows z)) k =
        (ptsAt g C' key I T a).packed (2 * v.stock) z a k - ∑ j ∈ v.signers \ Cs, (g (.rows z) : Streams R) k a j := by
    rw [Mine.rows, if_pos ⟨hz, hs⟩]
    rcases hn with hn | rfl
    · rw [Mine.packed, Mine.packed, vectors_kits _ hn n (2 * v.stock)]
    · rfl
  intro z
  rw [Tally.rows.eq_def, if_neg ha]
  have c : k.group = 0 ∨ k.group = 1 ∨ k.group = 2 := by cases k <;> simp [Kind.group]
  rcases c with c | c | c
  · have : z = .enrol v.signers := by simp only [z, c]; rfl
    rw [show homes (R := R) v.signers x k.group = z from rfl, this] at hs
    rw [this]; dsimp only
    rw [h.enrolled a ha]; exact key' (.enrol _) 0 c hs (.inl (show (0 : Fin 3) ≠ 2 by decide))
  · have : z = .attempt (nameOf 0 i) := by simp only [z, c, ← e₁]; rfl
    rw [show homes (R := R) v.signers x k.group = z from rfl, this] at hs
    rw [this]; dsimp only
    rw [h.gift fit hi ha, ← key' (.attempt _) 0 c hs (.inl (show (1 : Fin 3) ≠ 2 by decide))]
    unfold giftAt; dsimp only; split_ifs <;> rfl
  · have : z = .kits 0 (i' / R.κ) := by simp only [z, c]; show Home.kits _ _ = _; rw [e₂, Nat.unpair_pair]
    rw [show homes (R := R) v.signers x k.group = z from rfl, this] at hs
    rw [this]; dsimp only
    have lt : i' / R.κ < p.most := (Nat.div_le_self _ _).trans_lt (hi'.trans_le fit.2.2.1)
    rw [h.handed a ha, beyond_lt _ lt, ← key' (.kits ..) (2 * v.stock) c hs (.inr rfl)]
    simp only [handAt]
    rw [if_pos (show _ < v.order.kits from (Nat.mul_div_le _ _).trans_lt hi')]; rfl
theorem Faithful.show {i : ℕ} (hi : i < v.stock) (t : p.Place) (b : Bool) : let n := nameOf 0 i; let a := p.keeper (.attempt n) t
    T.sealed.1 i t b = g (.oracle (.show n a b (if a ∈ C then 0 else (tokenAt g Cs T.ν a v.signers n).2 b))) := by
  intro n a
  have lt : i < p.most := hi.trans_le fit.2.1
  rw [h.shows i lt t]
  by_cases ha : a ∈ C
  · rw [if_pos ha, if_pos ha]
  · rw [if_neg ha, if_neg ha, h.handed a ha]
    simp only [handAt, own, beyond_lt _ lt, gifts]
    rw [if_pos ⟨hi, rfl⟩, if_pos (show i < v.order.attempts from hi), giftAt]
    dsimp only
    rw [if_pos ⟨t, rfl⟩]; rfl
theorem Faithful.seal {i : ℕ} (hi : i < 2) (t : p.Place) : let n := nameOf 0 i; let a := p.keeper (.coin n) t
    T.sealed.2 i t = g (.oracle (.commit n a (if a ∈ C then 0 else seedAt g Cs T.ν a v.signers n))) := by
  intro n a
  have lt : i < p.most := hi.trans_le fit.2.2.2
  rw [h.seals i lt t]
  by_cases ha : a ∈ C
  · rw [if_pos ha, if_pos ha]
  · rw [if_neg ha, if_neg ha, h.handed a ha]
    simp only [handAt, own, beyond_lt _ lt]
    rw [if_pos ⟨hi, rfl⟩, if_pos (show i < v.order.coins from hi), sealAt, if_pos ⟨t, rfl⟩]; rfl
theorem Faithful.own {a} (ha : a ∉ C) : own T.sealed 0 v.order a = (T.handed a).sealed := by
  have e : (T.handed a).sealed = Wire.own (T.handed a).sealed 0 v.order a := by
    rw [h.handed a ha]
    simp only [handAt, Wire.own]
    refine Prod.ext (funext fun i => funext fun t => ?_) (funext fun i => funext fun t => ?_) <;> dsimp only <;> split_ifs <;> rfl
  rw [e]
  refine Prod.ext (funext fun i => funext fun t => ?_) (funext fun i => funext fun t => ?_) <;> simp only [Wire.own] <;> split_ifs with c
  · rw [h.shows i (c.1.trans_le fit.2.1) t, c.2, if_neg ha]
  · rfl
  · rw [h.seals i (c.1.trans_le fit.2.2.2) t, c.2, if_neg ha]
  · rfl
omit fit in
theorem Faithful.mac {a} (ha : a ∉ C) {j} (hj : j ∈ v.signers \ Cs) : (T.handed a).macs j = g (.mac 0 a j (T.handed a).sealed) := by
  rw [h.handed a ha]; exact if_pos hj

variable (fine : Fine C C' Cs R ε ε')
include fine
/-- Shares and weighed rows give the values. -/
theorem Faithful.shares {x : Position} (hx : Inside v x) (k : Kind) {s} (hs : s ∈ k.slots R) : let z := homes (R := R) v.signers x k.group
    ∑ j ∈ v.signers \ Cs, (k.grid R).weigh (R.senders z k) C ((g (.rows z) : Streams R) k · j) s + (k.grid R).weigh (R.senders z k) ∅ (T.rows C v z · k) s =
      heldAt g key I v v.signers x k s := by
  intro z
  rw [← Grid.weigh_sum, Grid.weigh_off, ← Grid.weigh_add]
  refine (Grid.weigh_congr (fun a ha _ => ?_) s).trans
    (Mine.weigh_packed fine.rings (truthAt g key I 0) C' (namedOf T.key T.ν).slot (namedOf T.key T.ν).points fine.card (2 * v.stock) z z k hs)
  by_cases c : a ∈ C
  · rw [if_pos c, zero_add, Tally.rows.eq_def, if_pos c, Mine.fill_mem fine.rings _ _ _ _ (fine.sub c)]; rfl
  · rw [if_neg c, h.rows fit hx k c ha, add_sub_cancel]; rfl
/-- The sum of all true messages under a label, with the weighed rows. -/
theorem Faithful.total {l : Label R} (hS : l.listing.signers = v.signers) (hx : Inside v l.position) :
    T.total C v l ((l.listing.signers \ Cs).toList.map fun j => some ⟨l, sendAt g C Cs j l⟩) = term (heldAt g key I v v.signers l.position)
      (honest C (.attempt l.position.attempt) fun a => streamsAt g Cs a v.signers l.position.attempt)
      (honest C (.coin l.listing.coin) fun a => ∑ j ∈ v.signers \ Cs, g (.seeds l.listing.coin) a j) l := by
  have one (j) : valueAt l (some ⟨l, sendAt g C Cs j l⟩) = sendAt g C Cs j l := dif_pos rfl
  have sum {β : Type} [AddCommMonoid β] (y : Item) (f : p.Helper → p.Holder → β) :
      ∑ j ∈ v.signers \ Cs, honest C y (f · j) = honest C y fun a => ∑ j ∈ v.signers \ Cs, f a j := funext fun t => by
    simp only [Finset.sum_apply, honest]; split_ifs <;> simp
  rw [Tally.total, List.map_map]
  simp only [comp_def, one]
  rw [sum_map_toList]
  simp only [sendAt, sum_add_distrib, Proof.Pad.sum_signed, add_zero, term_sum, hS]
  rw [← term_add, add_zero, add_zero, sum, sum]
  refine term_congr (fun k s hk => ?_) _ _
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, ← h.shares fit fine hx k hk.slots]
  simp only [sharesAt]; rw [hS]
omit fine in
/-- The terms `d_a` of an attempt sum to the image of all noises. -/
theorem Faithful.terms (ok : p.Ok) {i : ℕ} (hi : i < v.stock) : let n := nameOf 0 i
    ((p.narrow n).toList.map fun a => if a ∈ C then image key.1.2 (v.help i a) else (T.gift n a).2.1).sum =
      image key.1.2 (∑ a, beyond (u a) i + v.helped C n) := by
  intro n
  have add (x y : Pair) : image key.1.2 (x + y) = image key.1.2 x + image key.1.2 y := by
    simp only [Common.image, Prod.fst_add, Prod.snd_add, modq_add, app_add]; abel
  let f : Pair →+ Vec 6 Fq := .mk' (image key.1.2) add
  have d (a) (ha : a ∈ p.narrow n \ C) : (T.gift n a).2.1 = f (beyond (u a) i) + ∑ l ∈ (p.narrow n \ C).erase a, signed a l (g (.makers n) s(a, l)).2 := by
    rw [h.gift fit hi (mem_sdiff.1 ha).2, giftAt]
    have e : (∑ l ∈ (p.narrow n \ C).erase a, signed a l (g (.makers n) s(a, l))).2 = ∑ l ∈ (p.narrow n \ C).erase a, signed a l (g (.makers n) s(a, l)).2 := by
      rw [Prod.snd_sum]; exact sum_congr rfl fun l _ => by unfold signed; split_ifs <;> rfl
    dsimp only
    rw [if_pos (mem_sdiff.1 ha).1, e]
    split_ifs <;> rfl
  rw [sum_map_toList, ← sum_inter_add_sum_sdiff _ C, sum_congr rfl fun a ha => if_pos (mem_inter.1 ha).2,
    sum_congr rfl fun a ha => (if_neg (mem_sdiff.1 ha).2).trans (d a ha), sum_add_distrib, Proof.Pad.sum_signed _ fun x => (g (.makers n) x).2, add_zero, add,
    add_comm, ← map_sum, Choices.helped, Nat.unpair_pair]
  refine congrArg₂ _ (congrArg f (sum_subset (subset_univ _) fun a _ ha => Prod.ext ((h.off a i).1 fun c => ha ?_) ((h.off a i).2 ha))) (map_sum f _ _).symm
  exact mem_sdiff.2 ⟨ok.nested _ (mem_sdiff.1 c).1, (mem_sdiff.1 c).2⟩
omit fine in
/-- The messages for `y`, the streams for `y` and the covers sum to the noise. -/
theorem Faithful.covered (ok : p.Ok) {i : ℕ} (hi : i < v.stock) : let n := nameOf 0 i; let κ (a) := tokenAt g Cs T.ν a v.signers n
    ∑ t, (honest C (.attempt n) (fun a => streamsAt g Cs a v.signers n) t).1 + ∑ b ∈ p.wide n \ C, (T.gift n b).2.2.1 +
      ∑ t, honest C (.attempt n) (fun a => (g (.oracle (.cover n a (κ a).1 ((κ a).2 true))) : Vec 5 Fq)) t = modq (∑ a, beyond (u a) i).1 := by
  intro n κ
  let w (a : p.Helper) : Vec 5 Fq := (streamsAt g Cs a v.signers n).1 + g (.oracle (.cover n a (κ a).1 ((κ a).2 true)))
  have d (a) (ha : a ∈ p.wide n \ C) : (T.gift n a).2.2.1 = modq (beyond (u a) i).1 + ∑ l ∈ (p.wide n \ C).erase a, signed a l (g (.makers n) s(a, l)).1 -
      if ∃ t, p.keeper (.attempt n) t = a then w a else 0 := by
    rw [h.gift fit hi (mem_sdiff.1 ha).2, giftAt]
    have e : (∑ l ∈ (p.wide n \ C).erase a, signed a l (g (.makers n) s(a, l))).1 = ∑ l ∈ (p.wide n \ C).erase a, signed a l (g (.makers n) s(a, l)).1 := by
      rw [Prod.fst_sum]; exact sum_congr rfl fun l _ => by unfold signed; split_ifs <;> rfl
    have m := (mem_sdiff.1 ha).1
    dsimp only
    by_cases c : ∃ t, p.keeper (.attempt n) t = a
    · rw [if_pos c, if_pos c]; dsimp only; rw [if_pos m, e, sub_sub]; rfl
    · rw [if_neg c, if_neg c]; dsimp only; rw [if_pos m, e, sub_zero]
  have keep : ∑ a ∈ p.wide n \ C, (if ∃ t, p.keeper (.attempt n) t = a then w a else 0) = ∑ t, honest C (.attempt n) w t := by
    simp only [honest]
    rw [← sum_filter, sum_ite, sum_const_zero, zero_add]
    refine (sum_bij (fun t _ => p.keeper (.attempt n) t) (fun t ht => ?_) (fun a _ b _ e => ok.keepers.1 _ e) (fun a ha => ?_) fun _ _ => rfl).symm
    · exact mem_filter.2 ⟨mem_sdiff.2 ⟨ok.keepers.2 _ _, (mem_filter.1 ht).2⟩, t, rfl⟩
    · obtain ⟨ha, t, rfl⟩ := mem_filter.1 ha
      exact ⟨t, mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 ha).2⟩, rfl⟩
  have split : ∑ t, honest C (.attempt n) w t = ∑ t, (honest C (.attempt n) (fun a => streamsAt g Cs a v.signers n) t).1 +
      ∑ t, honest C (.attempt n) (fun a => (g (.oracle (.cover n a (κ a).1 ((κ a).2 true))) : Vec 5 Fq)) t := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by simp only [honest]; split_ifs <;> simp [w]
  have all : modq (∑ a, beyond (u a) i).1 = ∑ a ∈ p.wide n \ C, modq (beyond (u a) i).1 := by
    rw [Prod.fst_sum, ← sum_subset (subset_univ (p.wide n \ C)) fun a _ ha => (h.off a i).1 ha]
    exact map_sum (AddMonoidHom.mk' (modq (n := 5)) modq_add) _ _
  rw [sum_congr rfl d, sum_sub_distrib, sum_add_distrib, Proof.Pad.sum_signed _ fun x => (g (.makers n) x).1, keep, split, all]; abel
omit fine in
theorem Faithful.wrap {i : ℕ} (hi : i < v.stock) {t} (ha : p.keeper (.attempt (nameOf 0 i)) t ∉ C) : let n := nameOf 0 i; let a := p.keeper (.attempt n) t
    g (.oracle (.wrap n a (tokenAt g Cs T.ν a v.signers n).1)) - (T.gift n a).2.2.2 = (streamsAt g Cs a v.signers n).2.1 := by
  intro n a
  rw [h.gift fit hi ha, giftAt]
  dsimp only
  rw [if_pos ⟨t, rfl⟩]; exact sub_sub_cancel _ _
end True

/-! ## The terms on the true values -/
section Terms
variable {l : Listing p} {i : ℕ} {π : Pick} (fit : v.order.Fits) (hx : Inside v (l.at i)) (π' : p.Place → Parts R) (e : Seeds p)
/-- The verdict bit at a number. -/
def bitAt (I : MoulinTables.Vault p.helpers) (κ : Name) (d : Fp) : R.K := if (I.kits κ).Passes .three (index p.seeds d) then 1 else 0
theorem passes_cell (κ : MoulinTables.Kit p.seeds) (d : Fp) : κ.Passes .three ((cellOf p d).val : ℤ) ↔ κ.Passes .three (index p.seeds d) := by
  have e : ((cellOf p d).val : ℤ) = index p.seeds d % 128 := by simp only [cellOf, Fin.ofNat]; omega
  simp only [MoulinTables.Kit.Passes, e, Row.cells]
  generalize index p.seeds d = j; generalize (κ.cell .three : ℤ) = c; generalize (Row.three.k₀ : ℤ) = k
  have : (c - j % 128 - k - 1) % (128 : ℕ) = (c - j - k - 1) % (128 : ℕ) := by omega
  rw [this]
include fit hx
theorem held_kit : let x := l.at i; let s : Slot R := slotOf x.kit.unpair.2; let σ := heldAt g key I v v.signers x; let G := g (.guards x.kit)
    σ .wiresP s = ((I.kits x.kit).mask, G.1) ∧ σ .wires2 s = G.2 ∧
    σ .prodP s = ((I.kits x.kit).mask • (g .locks).1, fun t => R.circ (G.1.2 t) G.1.1) ∧
    σ .prod2 s = (fun j => (g .locks).2 * if (I.kits x.kit).Passes .three j.val then 1 else 0,
      fun t b => G.2.2 t b * (G.2.1 + if b then 0 else (g .locks).2)) := by
  obtain ⟨a, -, i', hi', -, e₂⟩ := hx
  have lt : i' < p.most := hi'.trans_le fit.2.2.1
  have z : homes (R := R) v.signers (l.at i) 2 = .kits 0 (i' / R.κ) := by show Home.kits _ _ = _; rw [e₂, Nat.unpair_pair]
  simp only [heldAt, Kind.group, z]
  rw [e₂]
  simp only [Nat.unpair_pair, Mine.vectors, div_add_slotOf, if_pos hi', truthAt, truth, beyond_lt _ lt, and_self]
omit fit hx in
theorem held_second (c : MoulinCores.Chal) {V : Type} [AddCommGroup V] (f : Fp → V) (G : Fin 256 → V) (r : V) :
    along (R := R) c (fun s t => f (heldAt g key I v v.signers (l.at i) .second s t)) G r =
      ∑ k, c k • f ((I.nonces (l.at i).attempt).second k) + ∑ k, Negacyclic.mul c (Negacyclic.conj c) k • G k + r := by
  refine congrArg (· + _ + r) (sum_congr rfl fun k _ => congrArg (c k • f ·) ?_)
  show (if h : _ < 256 then _ else 0) = _
  rw [dif_pos (by rw [div_add_slotOf]; exact k.2)]
  exact congrArg (I.nonces (l.at i).attempt).second (Fin.ext (div_add_slotOf _))
omit fit hx in
theorem number_smul {V : Type} [AddCommGroup V] [Module Fp V] (x : V) : ∑ k, π.chal k • (I.nonces (l.at i).attempt).second k • x +
    ∑ k, Negacyclic.mul π.chal (Negacyclic.conj π.chal) k • ((Row.three.gain * MoulinTables.gram key.2 k : Fp) • x) + (I.kits (l.at i).kit).mask • x =
      number key I l i π • x := by
  simp only [number, statistic, add_smul, sum_smul, mul_sum, Int.cast_sum, Int.cast_mul, ← Int.cast_smul_eq_zsmul Fp, smul_smul]
  exact congrArg (_ + · + _) (sum_congr rfl fun k _ => congrArg (· • x) (by ring))
theorem term_mask : term (heldAt g key I v v.signers (l.at i)) π' e (.mask l i π : Label R) = number key I l i π := by
  show along _ (fun s t => id (heldAt g key I v v.signers (l.at i) .second s t)) _ (heldAt g key I v v.signers (l.at i) .wiresP (slotOf (l.at i).kit.unpair.2)).1 = _
  rw [held_second, (held_kit fit hx).1]
  have := number_smul (key := key) (I := I) (l := l) (i := i) (π := π) (1 : Fp)
  simp only [smul_eq_mul, mul_one] at this
  exact this
theorem term_open : let d := number key I l i π; let G := g (.guards (l.at i).kit)
    term (heldAt g key I v v.signers (l.at i)) π' e (.open l i π d : Label R) = (-G.1.1, (g .locks).2 * (1 + bitAt I (l.at i).kit d) - G.2.1) := by
  intro d G
  obtain ⟨a, b, c, f⟩ := held_kit (g := g) (key := key) (I := I) fit hx
  show (along _ (fun s t => (· • (g .locks).1) (heldAt g key I v v.signers (l.at i) .second s t)) _ (heldAt g key I v v.signers (l.at i) .prodP (slotOf (l.at i).kit.unpair.2)).1 - d • (g .locks).1 -
    (heldAt g key I v v.signers (l.at i) .wiresP (slotOf (l.at i).kit.unpair.2)).2.1, (g .locks).2 + (heldAt g key I v v.signers (l.at i) .prod2 (slotOf (l.at i).kit.unpair.2)).1 _ - (heldAt g key I v v.signers (l.at i) .wires2 (slotOf (l.at i).kit.unpair.2)).1) = _
  rw [held_second _ (· • (g .locks).1), a, b, c, f]
  refine Prod.ext ?_ ?_
  · exact (congrArg (· - G.1.1) (sub_eq_zero.2 (number_smul (g .locks).1))).trans (zero_sub _)
  · simp only [passes_cell, bitAt, mul_add, mul_one]; rfl
theorem term_answer (d : Fp) : let G := g (.guards (l.at i).kit); let b₀ : R.K := bitAt I (l.at i).kit d
    term (heldAt g key I v v.signers (l.at i)) π' e (.answer l i π d (-G.1.1, (g .locks).2 * (1 + b₀) - G.2.1) : Label R) = fun t =>
      ((π' t).2.2.1, fun b => (π' t).2.2.2 b + G.2.2 t b * ((g .locks).2 * (1 + b₀) + if b then 0 else (g .locks).2) + ∑ t', (π' t').2.1 t b) := by
  intro G b₀
  obtain ⟨a, b, c, f⟩ := held_kit (g := g) (key := key) (I := I) fit hx
  funext t
  show ((π' t).2.2.1 + R.circ ((heldAt g key I v v.signers (l.at i) .wiresP (slotOf (l.at i).kit.unpair.2)).2.2 t) _ + (heldAt g key I v v.signers (l.at i) .prodP (slotOf (l.at i).kit.unpair.2)).2 t,
    fun b => (π' t).2.2.2 b + (heldAt g key I v v.signers (l.at i) .wires2 (slotOf (l.at i).kit.unpair.2)).2 t b * _ + (heldAt g key I v v.signers (l.at i) .prod2 (slotOf (l.at i).kit.unpair.2)).2 t b + _) = _
  rw [a, b, c, f]
  refine Prod.ext ?_ (funext fun b => ?_)
  · simp [G]
  · dsimp only; ring
omit fit hx in
theorem term_respond (d : Fp) : term (heldAt g key I v v.signers (l.at i)) π' e (.respond l i π d : Label R) = modq (scale π.chal key.2.1) + ∑ t, (π' t).1 := by
  rw [modq_scale]; rfl
end Terms

end OutsideTables.Wire.Calm
