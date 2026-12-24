import LowerBounds.Copies.Proof.PathsAsked
import LowerBounds.Copies.Witness.Paths
/-! # The claim on asked points can be met, and an honest query protects

In a toy format each signature has the commitment `w`, and the hash value at the point of a string is a signature on it.
Keys, strings, digests and coins are elements of one finite set `A`. If the attacker alone asks the point, the forgers win
but for `4 / |A|`. If an honest process asks it, each of them wins with chance at most `1 / |A| + 1 / |Y|`. The last part shows that
the verifier of ML-DSA-65 has the format, and that a forger has fresh material for it. -/
noncomputable section
namespace LowerBounds.Copies.Witness.PathsAsked
open Classical Function Finset LowerBounds.Oracle LowerBounds.Rounds Omit
variable {A W : Type} (Y : Type) (a : A) (w : W)

def toy : PathFormat Unit A A A W Y Unit Unit := ⟨fun _ => ⟨fun _ => (), fun _ _ => some w⟩, fun _ s => s, fun _ k => k, fun _ => True⟩

/-- The forger's key and message are its coin. -/
def own : (toy (A := A) Y w).Own A := ⟨fun r _ => r, fun _ H _ s => (H (s, w), ()), fun _ _ _ _ => ⟨w, (), rfl, rfl⟩, id⟩

/-- The anchor's key `a` signs the string `a` as a certificate. The value in the signature is read by `who`. -/
def signedBy (who : Option (A × Option Unit)) : Tree (Option (A × Option Unit)) (A × W) Y (InHand Unit A A (Y × Unit)) :=
  .ask who (a, w) fun y => .ask (some (a, some ())) (a, w) fun _ => .ret ⟨a, [], a, (y, ()), some ((), []), []⟩

theorem pr_point {B : Type} [Fintype B] (b : B) : pr (· = b) = 1 / Fintype.card B := by
  rw [pr, card_eq_one.2 ⟨b, by ext; simp⟩, Nat.cast_one]

variable [Fintype A]
theorem own_fresh : (own (A := A) Y w).Fresh (1 / Fintype.card A) 0 :=
  ⟨fun κ μ => by rcases κ with ⟨k, _ | x⟩ <;> exact (pr_point μ).le, fun s => (pr_point s).le,
    fun _ k => (pr_point k).le, fun _ a ha b hb _ => (Nat.le_zero.1 ha).trans (Nat.le_zero.1 hb).symm⟩

variable [Fintype W] [Fintype Y] [Nonempty Y]
/-- **Witness.** The premises of `HonestAsks` hold with two queries, the event is certain, and so the two forgers together win
with chance at least `1 - 4 / |A|`. -/
theorem asked_met : let P := signedBy Y a w (some (a, some ()))
    (∀ H, (toy Y w).Omitted P H) ∧ 1 ≤ ∑ t ∈ range 2, pr ((own Y w).Wins P t) + 4 / Fintype.card A := by
  intro P
  have : Nonempty A := ⟨a⟩
  have all : ∀ H, (toy Y w).Omitted P H := fun H =>
    ⟨w, ⟨(), rfl, rfl⟩, ⟨trivial, List.nodup_nil, nofun⟩, by simp [P, signedBy, Tree.tr],
      by simp [P, signedBy, Tree.tr, Tree.run, toy, InHand.known, lastKey], nofun⟩
  have := honestAsks _ _ _ _ _ _ _ _ _ (toy Y w) (own Y w) P 2 2 0 _ (own_fresh Y w)
    (fun H => by simp [P, signedBy, Tree.tr]) (fun H => by simp [P, signedBy, Tree.tr, Tree.run, InHand.planned])
  rw [pr_eq, funext fun H => Oracle.ind_pos (all H), avg_const] at this
  exact ⟨all, this.trans (le_of_eq (by push_cast; ring))⟩

/-- **Control.** Let an honest process read the value in the signature. The signature still verifies in every run, and each
forger wins with chance at most `1 / |A| + 1 / |Y|`. So the claim fails without its condition on honest queries. -/
theorem honest_query_protects (t : ℕ) : let P := signedBy Y a w none
    (∀ H, ((toy Y w).paths H).verify a a (P.run H).sig) ∧
      pr ((own Y w).Wins P t) ≤ 1 / Fintype.card A + 1 / Fintype.card Y := by
  intro P
  have : Nonempty A := ⟨a⟩
  refine ⟨fun H => ⟨w, (), rfl, rfl⟩, ?_⟩
  have step : ∀ z, (own Y w).Wins P t z → z.1 = a ∨ (z.1 ≠ a ∧ z.2 (z.1, w) = z.2 (a, w)) := by
    rintro ⟨r, H⟩ ⟨⟨-, -, h⟩, -⟩
    have e : reroute H ((own Y w).alt r) t P = ⟨a, [], a, (H (a, w), ()), some ((), []), []⟩ := by cases t <;> rfl
    simp only [e] at h
    obtain ⟨⟨w', z, h, h'⟩, -⟩ := h _ (List.mem_cons_self ..)
    obtain rfl : w = w' := Option.some.inj h'
    exact or_iff_not_imp_left.2 fun hr => ⟨hr, (congrArg Prod.fst (Option.some.inj h)).symm⟩
  refine ((pr_mono step).trans (pr_or_le _ _)).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [pr_eq, ← pr_point a, pr_eq]; exact avg_fst fun r => Oracle.ind (r = a)
  · rw [pr_eq, avg_prod]
    refine avg_le fun r => ?_
    by_cases hr : r = a
    · simp [hr, avg_const]
    · rw [avg_update (r, w)]
      refine avg_le fun H => le_of_eq ?_
      simp only [update_self, update_of_ne (show (a, w) ≠ (r, w) by simpa using Ne.symm hr), ne_eq, hr, not_false_iff,
        true_and]
      rw [← pr_eq, pr_point]

/-! ## ML-DSA-65 -/
section Stock
open Common LowerBounds.Copies.Witness.Paths
variable {Fld : Type} (G : Bytes → Out) (expandA : Rho → Mat) (signed : Fld → StockKey → Bytes) (tests : List Fld → Prop)

/-- The first `m` bytes of an answer of the hash. -/
def first (m : ℕ) (hm : m ≤ 256) (o : Out) : Fin m → Fin 256 := fun i => o (i.castLE hm)
theorem ofFn_first (m : ℕ) (hm : m ≤ 256) (o : Out) : List.ofFn (first m hm o) = take m o :=
  List.ext_getElem (by rw [List.length_ofFn, length_take hm]) fun i _ _ => by
    simp only [first, take, List.getElem_take, List.getElem_ofFn]; rfl

theorem pr_inj {A B : Type} [Fintype A] {f : A → B} (hf : Injective f) (b : B) : pr (f · = b) ≤ 1 / Fintype.card A :=
  div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun _ h _ h' =>
    hf ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm))) (by positivity)

/-- Paths under ML-DSA-65. The function `G` gives digests and the stream of SampleInBall. -/
def stockFormat : PathFormat Fld StockKey Bytes Dig (Vec 6 (ZMod 16)) Seed (Fin 256 → ℤ) (Vec 5 Fq × Vec 6 Bool) where
  fmt k := ⟨fun y => sampleInBall (G (List.ofFn y)), fun c r =>
    if size (centred r.1) < 524288 - 196 ∧ weight r.2 ≤ 55 then
      some fun i => useHint (r.2 i) (((expandA k.1).app r.1 - scale c (scaleUp k.2)) i) else none⟩
  digest k s := first 64 (by norm_num) (G (take 64 (G (encode k)) ++ s))
  signed := signed
  tests := tests

/-- **The format is the verifier's.** If `G` also answers at the points, a signature is valid exactly when the stock verifier
accepts it. -/
theorem stock_format (k : StockKey) (m : Bytes) (y : Seed) (z : Vec 5 Fq) (h : Vec 6 Bool) :
    ((stockFormat G expandA signed tests).paths fun p => first 48 (by norm_num) (G (List.ofFn p.1 ++ w1Encode p.2))).verify
      k m (y, z, h) ↔ Accepts G expandA k m ⟨List.ofFn y, z, h⟩ := by
  have pure_iff (p : Prop) : (PMF.pure p = PMF.pure True) ↔ p :=
    ⟨fun e => by simpa using congrArg PMF.support e, fun h => by rw [eq_true h]⟩
  refine Iff.trans ?_ (pure_iff _).symm
  simp only [PathFormat.paths, stockFormat, Format.Valid, Format.Lands, ofFn_first, encode_eq, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, _, ⟨hy, rfl⟩, hc⟩
    have hy' := (congrArg List.ofFn hy).trans (ofFn_first ..)
    rw [← hy'] at hc
    split_ifs at hc with hs
    obtain rfl := Option.some.inj hc
    exact ⟨⟨hs.1, hy'⟩, hs.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hy := List.ofFn_injective (h2.trans (ofFn_first 48 (by norm_num) _).symm)
    exact ⟨_, _, ⟨hy, rfl⟩, by rw [← h2, if_pos ⟨h1, h3⟩]; rfl⟩

/-- The forger's keys have `t₁ = 0` and seeds made from its coin of 32 bytes, and its message is the coin. -/
def stockOwn : (stockFormat G expandA signed tests).Own Rho where
  key r j := (r + (zeroKey j).1, 0)
  sign r H j s := (H ((stockFormat G expandA signed tests).digest (r + (zeroKey j).1, 0) s, fun _ => useHint false 0), 0,
    fun _ => false)
  valid r H j s := ⟨_, _, rfl, by
    have : scaleUp 0 = 0 := by funext i; simp [scaleUp]
    simp [stockFormat, this, app_zero, scale_zero, size, centred, weight]⟩
  message := List.ofFn

/-- **Witness.** Let no digest of the forger's strings have a chance above `δ` over its coin, for any key and fields, where `δ` is
at least `2^-256`. Then its material is fresh for paths of up to 255 further certificates. -/
theorem stock_fresh {δ : ℝ} (hδ : 1 / 2 ^ 256 ≤ δ)
    (spread : ∀ κ μ, pr ((stockOwn G expandA signed tests).alt · κ = μ) ≤ δ) :
    (stockOwn G expandA signed tests).Fresh δ 255 := by
  have one {B : Type} {f : Rho → B} (hf : Injective f) (b : B) : pr (f · = b) ≤ δ := by
    refine (pr_inj hf b).trans ?_
    rwa [show (Fintype.card Rho : ℝ) = 2 ^ 256 by simp; norm_num]
  refine ⟨spread, fun s => ?_, fun j => one fun a b e => add_right_cancel (Prod.mk.inj e).1, fun r i hi j hj e => ?_⟩
  · simp only [stockOwn]; exact one List.ofFn_injective s
  have := congrArg Fin.val (congrFun (add_left_cancel (Prod.mk.inj e).1) 0)
  simp only [zeroKey, Fin.val_ofNat, Set.mem_Iic] at this hi hj
  omega
end Stock
end LowerBounds.Copies.Witness.PathsAsked
