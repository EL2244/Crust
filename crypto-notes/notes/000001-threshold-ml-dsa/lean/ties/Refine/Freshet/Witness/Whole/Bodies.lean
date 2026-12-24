import Refine.Freshet.Statement.Prepare.Bodies
import Refine.Freshet.Proof.Game.Verifier
import Refine.Freshet.Proof.Carry.Win
import Refine.Freshet.Witness.Calls.Bodies
import Fips204.Proof.Model
/-! # The crate's verifier and hashes beside the game from Hello on -/
noncomputable section
namespace Refine.Freshet.Whole.Sound
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Fips204
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open Refine.Nilas.Witness (vecOf vecOf_bytes)
open Refine.RangeKeys (A64)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Mldsa (used)

/-! ## The verifier -/

/-- The verifier of the games hashes keys, digests behind a zero byte and short strings alone. -/
theorem accepts_congr {h h' : Bytes → Out} (e : ∀ x, Hashed x → h x = h' x) (k : PK) (M : Bytes) {s : Sig} (hs : s.ct.length ≤ 1952) :
    Common.fixed h (accepts (call : Bytes → P Out) 55 k (Nilas.formatted [] M) s) =
      Common.fixed h' (accepts (call : Bytes → P Out) 55 k (Nilas.formatted [] M) s) := by
  have run (h : Bytes → Out) : Common.fixed h (accepts (call : Bytes → P Out) 55 k (Nilas.formatted [] M) s) =
      PMF.pure ((Common.size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (h (take 64 (h (take 64 (h k.encode) ++ Nilas.formatted [] M)) ++
        Common.w1Encode fun i => Common.useHint (s.h i) ((k.A.app s.z - scale (Common.sampleInBall (h s.ct))
          fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ Common.weight s.h ≤ 55) := rfl
  rw [run, run, e k.encode (.inl k.length_encode.le), e s.ct (.inl hs),
    e (_ ++ Nilas.formatted [] M) (.inr (by rw [List.getElem?_append_right (length_take64 _).le, length_take64]; rfl)),
    e (_ ++ Common.w1Encode _) (.inl (by rw [List.length_append, length_take64, length_w1Encode]; norm_num))]
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat}
/-- On a key whose matrix exists, FIPS 204's Verify is the judge of the game, where SampleInBall ends. -/
theorem stock_iff (h : Standard T a) {pk : Bytes} (l : pk.length = 1952) {A} (hA : A ∈ expandA ml65 real used (pkDecode ml65 pk).1) (M σ : Bytes) :
    Stock pk M σ ↔ Accepts T a pk M σ ∧ (Fips204.sampleInBall ml65 real used (σ.take 48)).isSome := by
  have st : Stock pk M σ ↔ verifyInternal ml65 real used pk (Nilas.formatted [] M) σ = some true := by
    show (some <$> verifyInternal ml65 real used pk (Nilas.formatted [] M) σ = _) ↔ _
    generalize verifyInternal _ _ _ _ _ _ = o
    cases o <;> simp
  have key : Refine.Nilas.Code.keyOf (based Y a).mat pk = toPK pk A := by
    rw [Refine.Nilas.Code.keyOf, h.2 (fix 32 pk) A (by rwa [show List.ofFn (fix 32 pk) = _ from rho_toPK l A])]; rfl
  have ct : (sigDecode ml65 σ).1 = σ.take 48 := by rw [sigDecode_form]; rfl
  have acc : Accepts T a pk M σ ↔ σ.length = 3309 ∧ ∃ ct z H, sigDecode ml65 σ = (ct, z, some H) ∧
      Common.fixed real.out (accepts (call : Bytes → P Out) 55 (toPK pk A) (Nilas.formatted [] M) (toSig ct z H)) = PMF.pure True := by
    rw [Accepts, key, accepts_congr h.1 _ _ (show (sigOf σ).ct.length ≤ 1952 by
      rw [show (sigOf σ).ct = (sigDecode ml65 σ).1 from rfl, ct, List.length_take]; omega), sigOf]
    rcases sigDecode ml65 σ with ⟨ct, z, _ | H⟩ <;> simp
  rw [st, acc]
  refine ⟨fun v => ?_, fun v => (Fips204.agrees real used _ _ _ A (by decide) l hA (by rewrite [ct]; exact v.2)).2 v.1⟩
  obtain ⟨lp, ls, hH, -⟩ := Refine.Mldsa.Verifier.verifyMu_needs v
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.1 hH
  obtain ⟨c, hc, -⟩ := (Refine.Mldsa.Verifier.verifyMu_iff lp ls hA hH.symm).1 v
  have ends := Option.isSome_iff_exists.2 ⟨c, hc⟩
  exact ⟨(Fips204.agrees real used _ _ _ A (by decide) l hA (by rewrite [ct]; exact ends)).1 v, ends⟩
omit [Lock] in
theorem judges : Judges := by
  refine fun Y => ⟨fun T a c M fin hw hs h hc hM => spec_mono (Code.carded_verify hw hs hc M fin hM) fun b hb => hb.trans ?_, fun st ρ => ?_⟩
  · have each {p} (hp : (cardedOf c).terms.viewOf (bytes M.val) >>= (cardedOf c).terms.place = .ok p) (m σ) :
        Stock ((cardedOf c).terms.keyFor p) m σ ↔ Accepts T a ((cardedOf c).terms.keyFor p) m σ ∧
          (Fips204.sampleInBall ml65 real used (σ.take 48)).isSome := by
      have lt : p / (termsOf c.terms).span < c.keys.val.length := hc.2.1 ▸ (hc.1.sizes hs).2.2.2.2.2.2 p (Win.placed hp).2.2.2
      obtain ⟨set, pub⟩ := hc.2.2 _ _ (List.getElem?_eq_getElem lt)
      have := And.intro pub.1 (pub.2.1.imp fun _ e => e.1)
      rw [set] at this
      obtain ⟨l, A, hA⟩ := this
      exact stock_iff h l hA m σ
    exact ⟨fun ⟨p, hp, l, v⟩ => ⟨⟨p, hp, l, ((each hp _ _).1 v).1⟩, ((each hp _ _).1 v).2⟩,
      fun ⟨⟨p, hp, l, v⟩, e⟩ => ⟨p, hp, l, (each hp _ _).2 ⟨v, e⟩⟩⟩
  · refine ⟨fun z => match z with | .h x => real.out x | z => blank Y z, Y.O.mat ρ, fun _ _ => rfl, fun ρ' A hA => Eq.trans ?_ (st.mat ρ' A hA)⟩
    show (if ρ' = ρ then _ else _) = _
    split
    · next e => rw [e]
    · rfl

/-! ## The bodies -/

omit [Lock] in
theorem score_fits (w t : List ℕ) : rowScore w t < 2 ^ 32 := by
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (737 ^ 2) fun j _ => Nat.pow_le_pow_left ?_ 2) (by simp)
  have := Nat.mod_lt (w[j]! + t[j]!) (show 0 < 2 ^ 16 by norm_num)
  omega
omit [Lock] in
theorem bodiesFit : BodiesFit := by
  have big := usize_big
  have len : (vecOf (zeros 1568)).val.length = 1568 := by
    rw [← bytes_length, vecOf_bytes (by simp only [zeros, List.length_replicate]; omega)]; exact List.length_replicate
  refine ⟨⟨⟨fun _ => ok (vecOf (zeros 1568)), fun _ => ok true, fun _ _ => ok none, fun _ _ => ok (arr 32#usize 0)⟩,
    ⟨fun _ => (spec_ok _).2 len, fun _ => (spec_ok _).2 trivial, fun _ _ => (spec_ok _).2 nofun, fun _ _ => (spec_ok _).2 trivial⟩,
    fun _ _ => (spec_ok _).2 trivial⟩, fun hq K Q hK => ?_⟩
  obtain ⟨O, isReal, R, L⟩ := Refine.RangeKeys.joins hq K.kem hK.1
  let D (s c : Bytes) : Bytes := if h : ∃ e : A64 × Slice U8, bytes e.1.val = s ∧ bytes e.2.val = c then
    (value (K.decaps h.choose.1 h.choose.2)).elim (zeros 32) fun k => bytes k.val else zeros 32
  have dec (s : A64) (c : Slice U8) : K.decaps s c ⦃ k => bytes k.val = D (bytes s.val) (bytes c.val) ⦄ := by
    obtain ⟨k, e, -⟩ := spec_imp_exists (hK.2 s c)
    have h : ∃ e : A64 × Slice U8, bytes e.1.val = bytes s.val ∧ bytes e.2.val = bytes c.val := ⟨(s, c), rfl, rfl⟩
    rw [e]
    refine (spec_ok _).2 ?_
    simp only [D]
    rw [dif_pos h, Refine.RangeKeys.array_inj h.choose_spec.1, Refine.RangeKeys.slice_inj h.choose_spec.2, value_ok e]; rfl
  have size (s c : Bytes) : (D s c).length = 32 := by
    simp only [D]
    split
    · cases value _ with
      | none => exact List.length_replicate
      | some k => exact (bytes_length _).trans k.property
    · exact List.length_replicate
  let O' : Oracles := ⟨{ O with decaps := D }, rowScore⟩
  have runs : Runs (made K Q) O' := ⟨⟨R.nilas, R.values, R.opens, R.valid, R.kemKey, R.encaps,
    fun s c => to_slice_val c ▸ dec s c.to_slice, R.once, R.made, R.taken⟩, R.valid, R.kemKey, R.encaps, dec, row_score_spec⟩
  have L' : Refine.RangeKeys.Code.Lengths O'.toRange := ⟨L.kemKey, L.encaps, size, L.keys, L.once, L.made, L.full, L.taken⟩
  refine ⟨O', isReal, rfl, runs, L', score_fits, fun Y ok => ⟨fun U => if U = O' then made K Q else Y.X U, if_pos rfl,
    ok.wide, ok.size, ok.corrupt, ok.keys, ok.row, ok.shapes, ok.coords, ok.onto, L', score_fits, fun U l s => ?_⟩⟩
  show Runs (if U = O' then _ else _) U
  split
  · next e => exact e ▸ runs
  · exact ok.runs U l s

end Refine.Freshet.Whole.Sound
