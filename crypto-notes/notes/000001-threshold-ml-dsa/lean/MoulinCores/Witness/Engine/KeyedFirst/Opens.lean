import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Witness.Wire.FirstOpens

/-! # First kind on keys: Open opens what it should, and hand pads need their index -/
noncomputable section
namespace MoulinCores.Run.First.Keyed.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine
open MoulinCores.Wire (Rings)
open MoulinCores.Wire.First (Label Lot Twin Named Products With Job Hidden twinPoint twinWeight joined)
open MoulinCores.Wire.First.Witness (Fits Places weighs places sum_weigh sum_twin split_panel weighs_places)
open MoulinCores.Wire.Witness (Passes wires_pass)
variable {p : Profile} {R : Rings p} {D Q : Type} {A : Q → Type} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {ε : ℝ}
  (k : Sym2 p.Party → (z : Pad p D) → z.Val R) (P : Sets p.Party p.f → Twin R × Twin R × (p.Party → Twin R)) (J : Job R) (g : ℕ → Option D)

variable (C') in
/-- The points of `j` on the values of a job. -/
def share (j : p.Party) : R.Values := J.named.holds.zip J.base.values (R.pointOf C'.1 j)
variable (panel C') in
/-- The deposit of helper `i`, under its hand pads toward all signers, where `k` gives the values under each layer key. -/
def deposit (n : ℕ) (i : p.Party) (y : Lot) : y.Msg R :=
  let pad (l : p.Party) : y.Msg R := handFor (m := Id) (k s(i, l)) i l J.crew g n y
  (products (panel J.crew) J.named.holds (held P i) (share C' J i) i).part y + ∑ l ∈ p.signers J.crew, pad l
/-- The job with the points that the pieces give. -/
def marked : Job R := { J with named := { J.named with blind a l := (held P l).blind a, screen l := (held P l).screen, factor v l := (held P l).factor v } }
/-- The sums of the pieces. -/
def summed : Hidden R := ⟨J.named.tagKey, ∑ U, (P U).1, ∑ U, (P U).2.1, fun v => ∑ U, (P U).2.2 v⟩
theorem twin_eq (h : Fits panel ∅ C'.1 R ε) (j a) (x : Sets p.Party p.f → Twin R) : twinPoint C'.1 j a (fun l =>
      ((R.pts .mask).point (R.slot .mask a) (fun U => (x U).1) l, (R.pts .pass).point (R.slot .pass a) (fun U => (x U).2) l)) (∑ U, x U) =
    ((R.pts .mask).point (R.slot .mask a) (fun U => (x U).1) j, (R.pts .pass).point (R.slot .pass a) (fun U => (x U).2) j) := by
  rw [Points.point_eq_fill (h.rings.slots .mask a) C' _ j, Points.point_eq_fill (h.rings.slots .pass a) C' _ j, ← Prod.fst_sum, ← Prod.snd_sum]
  rfl
theorem products_eq (h : Fits panel ∅ C'.1 R ε) (O j) : products O J.named.holds (held P j) (share C' J j) j =
    MoulinCores.Wire.First.products C'.1 O (marked P J).named (summed P J) (marked P J).base.values j := by
  have b (a) := twin_eq h j a fun U => (P U).1
  have s := twin_eq h j default fun U => (P U).2.1
  have f (v) := twin_eq h j default fun U => (P U).2.2 v
  simp only [MoulinCores.Wire.First.products, marked, summed, held, b, s, f]
  rfl

/-- **Open on keys shows `λ Δ₁ - a` and `λ' Δ' - a'`.** Fix a function under each layer key and the pieces of all seeds. Let all signers and helpers of a crew follow
the code on true points, corrupt ones among them, and hold one list of last digests. Then each signer's message is a value `m j`, and these messages with the deposits sum to
the sums of the pieces of the blinds times the two wires, less the sums of the pieces of the screens. -/
theorem opens (h : Fits panel ∅ C'.1 R ε) (a : Name) (v : View) (d : D) (σ ζ y) (keys : With (R := R) Q A (Twin R)) : ∃ m : p.Party → Twin R,
    (∀ j, send panel J.crew (fun ξ => term panel J.crew J.named.holds (held P j) σ (share C' J j) ζ y ξ j) J.nonce j (.open a v)
      (fun i => padFor (m := With (R := R) Q A) (fun z => pure (k s(j, i) z)) s(j, i) J.crew d (.open a v))
      (fun i => handFor (m := With (R := R) Q A) (fun z => pure (k s(j, i) z)) i j J.crew g v.kit.1) keys = pure (m j)) ∧
    ∑ j ∈ p.signers J.crew, m j + (joined (∑ i ∈ panel J.crew \ p.signers J.crew, deposit panel C' k P J g v.kit.1 i (.pool v.kit.1))
      (∑ i ∈ panel J.crew \ p.signers J.crew, deposit panel C' k P J g v.kit.1 i (.kit v.kit))
      (∑ i ∈ panel J.crew \ p.signers J.crew, deposit panel C' k P J g v.kit.1 i (.nonce J.nonce))).weigh v =
    (∑ U, (P U).1) * (R.upMask (J.base.masked v.chal - v.mask), if Passes J.base v.mask then 0 else 1) - ∑ U, (P U).2.1 := by
  let H := panel J.crew \ p.signers J.crew
  let hand (i j : p.Party) : Places R := (k s(i, j) (.hand i j J.crew (g v.kit.1) none (.pool 0)), k s(i, j) (.hand i j J.crew (g v.kit.1) none (.kit (0, v.kit.2))),
    k s(i, j) (.hand i j J.crew (g v.kit.1) (g J.nonce.1) (.nonce (0, J.nonce.2))))
  let pad (x : Sym2 p.Party) : Twin R := k x (.round x .open J.crew d)
  let own (j : p.Party) := MoulinCores.Wire.First.products C'.1 (panel J.crew) (marked P J).named (summed P J) (marked P J).base.values j
  refine ⟨fun j => (own j).weigh v - twinWeight (p.signers J.crew) j default * (held P j).screen - weighs v (∑ i ∈ H, hand i j) +
    ∑ i ∈ (p.signers J.crew).erase j, signed j i (pad s(j, i)), fun j => ?_, ?_⟩
  · have loop {M : Type} [AddCommMonoid M] (f : p.Party → M) : ((fun h => ∑ i, h i) <$> each p.N fun i =>
        if i ∈ panel J.crew \ p.signers J.crew then (pure (f i) : With (R := R) Q A M) else pure 0) = pure (∑ i ∈ H, f i) := by
      rw [show (fun i => if i ∈ panel J.crew \ p.signers J.crew then (pure (f i) : With (R := R) Q A M) else pure 0) =
        fun i => pure (if i ∈ H then f i else 0) from funext fun i => (apply_ite pure ..).symm, each_pure, map_pure, sum_ite_mem, univ_inter]
    simp only [send, padFor, handFor]
    erw [loop, loop, loop, show (fun i : p.Party => if i = j then (pure 0 : With (R := R) Q A (Twin R)) else pure (pad s(j, i))) =
      fun i => pure (if i = j then 0 else pad s(j, i)) from funext fun i => (apply_ite pure ..).symm, each_pure]
    refine congrArg Prog.ret ?_
    simp only [Label.gather, term, handed, products_eq P J h]
    rw [sub_eq_add_neg _ (weighs v _)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg Neg.neg ?_)) (sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)])
    simp only [weighs, AddMonoidHom.mk'_apply, Places.join, hand, Prod.fst_sum, Prod.snd_sum, Sym2.eq_swap (a := j)]
    rfl
  · have hS : p.f < #(p.signers J.crew) := by have := h.profile.sizes.1; have := h.profile.sizes.2.2 J.crew; omega
    have w := sum_weigh (J := marked P J) h (summed P J) v (Classical.arbitrary _)
    have s := sum_twin h hS default (fun l => (held P l).screen) (∑ U, (P U).2.1)
    rw [← split_panel h, wires_pass, show R.wires _ (marked P J).fixed.lead v (marked P J).base.values 1 .mask = R.upMask (J.base.masked v.chal - v.mask) from by
      change J.base.values.masked v.chal - R.upMask v.mask * 1 = _; rw [MoulinCores.Wire.Sums.values_masked, mul_one, map_sub]] at w
    simp only [held, twin_eq h] at s
    have z := SeedEngine.Proof.Pad.sum_signed (p.signers J.crew) pad
    have e : (joined (∑ i ∈ H, deposit panel C' k P J g v.kit.1 i (.pool v.kit.1)) (∑ i ∈ H, deposit panel C' k P J g v.kit.1 i (.kit v.kit))
        (∑ i ∈ H, deposit panel C' k P J g v.kit.1 i (.nonce J.nonce))).weigh v = weighs v (∑ i ∈ H, (places (own i) + ∑ j ∈ p.signers J.crew, hand i j)) := by
      simp only [weighs, AddMonoidHom.mk'_apply, Places.join, deposit, products_eq P J h, handFor, hand, places, Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add]
      rfl
    rw [e]
    simp only [map_sum, map_add, weighs_places, sum_add_distrib, sum_sub_distrib, z]
    rw [sum_comm (s := H)]
    simp only [sdiff_empty, inter_empty, sum_empty, add_zero] at w
    change _ = (summed P J).blind * _ - _
    erw [← w, ← s]
    simp only [held, own, marked, H]
    abel

/-- **Control.** Let the function under layer keys ignore the index in the label of a hand pad. Then a helper adds the same pads to its deposits for two kits of a
pool, so the difference of the deposits is the difference of its products. -/
theorem shared_hand (blind : ∀ a i l c x y n n', k a (.hand i l c x y (.kit (0, n))) = k a (.hand i l c x y (.kit (0, n')))) (n : ℕ) (i : p.Party) (κ κ' : Name) :
    deposit panel C' k P J g n i (.kit κ) - (products (panel J.crew) J.named.holds (held P i) (share C' J i) i).part (.kit κ) =
      deposit panel C' k P J g n i (.kit κ') - (products (panel J.crew) J.named.holds (held P i) (share C' J i) i).part (.kit κ') := by
  simp only [deposit, add_sub_cancel_left, handFor]
  exact sum_congr rfl fun l _ => blind ..

end MoulinCores.Run.First.Keyed.Witness
