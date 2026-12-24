import Refine.RimeWider.Proof.Load
import Refine.RimeWider.Proof.Dealer
import Refine.AllLive.Proof.Party.Load
/-! # Load from a parcel -/
noncomputable section
namespace Refine.RimeWider.Keys
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_to slice_from slice_part vec_part vec_from)

theorem need_pos {p : Prop} {w : Why} (h : p) : need p w = .ok () := if_pos h
theorem need_neg {p : Prop} {w : Why} (h : ¬ p) : need p w = .error w := if_neg h
theorem ok_bind' {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem first_length (o : Stream) (n : ℕ) : (first o n).length = n := by simp [first]
theorem vec_to {T : Type} (s : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ x => x.val = s.val.take b.val ⦄ :=
  slice_to s.slice b hb
theorem slice_ne [rime_wider.Ext] (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (rime_wider.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) :=
  ne_of_eq _ (slice_eq a b)
/-- The step of a question mark, on both sides. -/
theorem try_gives {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {u : Except Why β} (h : Gives P r u)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {k : β → Except Why δ} (hc : ∀ v z, P v z → f (.Continue v) ⦃ (Gives Q · (k z)) ⦄)
    (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e)) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (u >>= k)) ⦄ := by
  rcases r with v | e <;> rcases u with w | z <;> try exact h.elim
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact hc v z h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hb]; exact (spec_ok _).2 h
theorem residual_eq {γ : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual γ
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem holders_wide {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) : ∀ S ∈ ρ.holders φ, S ⊆ Finset.Icc 1 64 := fun _ h =>
  (holders_mem hF hρ h).2.trans (Finset.Icc_subset_Icc le_rfl (tame hρ).sizes.2.2.1)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
  (seed : Array U8 64#usize) (i : U16)
include hX hg
theorem opened_spec (hi : i.val ∈ g.ρ.parties) (parcel : Slice U8) : party.opened x seed i parcel ⦃ (Gives (fun v z =>
    v.val.length = 32 * (g.ρ.held φ i.val).length + 64 ∧ bytes (v.val.take (32 * (g.ρ.held φ i.val).length)) = z) ·
      (unwrap φ g (bytes seed.val) i.val (bytes parcel.val))) ⦄ := by
  have hρ := hg.row.listed
  have big := usize_big
  have ⟨i1, iN⟩ := mem_parties.1 hi
  have hN := (tame hρ).sizes.2.2.1
  have hm := (held_length (φ := φ) hρ i.val).trans (tame hρ).counts.1
  obtain ⟨-, -, -, hlen, -⟩ := on_ok hg.read
  unfold party.opened unwrap
  refine spec_bind (one_spec i ⟨i1, by omega⟩) fun s hs => ?_
  refine spec_bind (holding_spec _ s (l := g.ρ.holders φ) (by simpa using hg.holders) (holders_wide hg.fills hρ)) fun v hv => ?_
  rw [hs] at hv
  have hc : v.val.length = (g.ρ.held φ i.val).length := by simpa [Row.held] using congrArg List.length hv
  generalize (g.ρ.held φ i.val).length = n at *
  have hcount : (alloc.vec.Vec.len v).val = n := by simpa using hc
  generalize alloc.vec.Vec.len v = count at hcount
  rw [KEM_val]
  step as ⟨e, ee⟩
  have ee' : e.val = 32 * n := by omega
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨sl, esl⟩
  have esl' : sl.val = 1568 + 32 * n + 64 := by omega
  step as ⟨i5, e5⟩
  have e5' : i5.val = 1568 + 32 * n + 64 + 32 := by omega
  split
  · rename_i c
    have c' : ¬ (bytes parcel.val).length = 1568 + 32 * n + 64 + 32 := by
      simp only [bne_iff_ne, ne_eq, UScalar.neq_to_neq_val, Slice.len_val] at c
      rw [bytes_length]; simpa [e5'] using c
    rw [need_neg c']; exact (spec_ok _).2 rfl
  rename_i c
  have c' : parcel.val.length = 1568 + 32 * n + 64 + 32 := by
    simp only [bne_iff_ne, ne_eq, UScalar.neq_to_neq_val, Slice.len_val, not_not] at c
    simpa [e5'] using c
  rw [need_pos (by rw [bytes_length]; exact c')]
  step as ⟨i6, e6⟩
  simp only [lift, bind_tc_ok]
  have e7 : (core.convert.num.FromUsizeU16.from i6).val = i.val - 1 := by simp [e6]
  generalize core.convert.num.FromUsizeU16.from i6 = i7 at e7
  step as ⟨a, ea⟩
  step as ⟨a', ea'⟩
  have hd : x.digests.val.length = 64 * g.ρ.N := by
    rw [← bytes_length, hg.digests, List.length_drop]; omega
  refine spec_bind (vec_part x.digests a a' 64 ea' (by omega)) fun s1 hs1 => ?_
  refine spec_bind (slice_to parcel sl (by omega)) fun front hf => spec_bind (hX.parcel front) fun d hd' => ?_
  rw [hf, bytes_take, esl'] at hd'
  have full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) d () =
    ok d.to_slice := rfl
  rw [full, bind_tc_ok, slice_ne, bind_tc_ok]
  have e1 : bytes s1.val = g.digest i.val := by
    rw [hs1, bytes_take, bytes_drop, hg.digests, List.drop_drop, Group.digest, part, ea, e7]
  have eq : s1.val = d.to_slice.val ↔ g.digest i.val = φ.H "parcel" [(bytes parcel.val).take (1568 + 32 * n + 64)] := by
    rw [← e1, ← bytes_inj, to_slice_val, hd']; rfl
  by_cases c2 : g.digest i.val = φ.H "parcel" [(bytes parcel.val).take (1568 + 32 * n + 64)]
  swap
  · rw [decide_eq_false (mt eq.1 c2), need_neg c2]; exact (spec_ok _).2 rfl
  rw [decide_eq_true (eq.2 c2), need_pos c2]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  refine spec_bind (hX.subSeed64 seed _) fun kem hkem => ?_
  have ek : bytes kem.val = kemSeed φ (bytes seed.val) := by rw [hkem]; rfl
  refine spec_bind (slice_to parcel _ (by simp; omega)) fun s4 hs4 => ?_
  refine spec_bind (hX.dec kem s4 (by simp [hs4]; omega)) fun w hw => ?_
  have ew : bytes w.val = φ.dec (kemSeed φ (bytes seed.val)) ((bytes parcel.val).take 1568) := by
    rw [hw, ek, hs4, bytes_take]; rfl
  step as ⟨i10, e10⟩
  have e10' : i10.val = 32 * n + 64 := by omega
  refine spec_bind (hX.parcelPad w i10 (by omega)) fun seeds hseeds => ?_
  have ls : seeds.val.length = 32 * n + 64 := by
    rw [← bytes_length, show bytes seeds.val = _ from hseeds, Fns.H, first_length, e10']
  simp only [alloc.vec.Vec.deref_mut]
  refine spec_bind (slice_part parcel _ sl (32 * n + 64) (by simp; omega) (by omega)) fun s6 hs6 => ?_
  refine spec_bind (xor_spec _ s6 (by show seeds.val.length ≤ _; simp [hs6]; omega)) fun s7 ⟨l7, hs7⟩ => ?_
  have l7' : s7.val.length = 32 * n + 64 := l7.trans ls
  have ex : bytes s7.val = Rime.xorBytes (φ.H "parcel-pad" [φ.dec (kemSeed φ (bytes seed.val)) ((bytes parcel.val).take 1568)]
      (32 * n + 64)) (part (bytes parcel.val) 1568 (32 * n + 64)) := by
    rw [hs7, hs6, bytes_take, bytes_drop, ← ew, ← e10']
    congr 1
  rw [← ex]
  refine spec_bind (vec_to _ e (by simp; omega)) fun s8 hs8 => ?_
  refine spec_bind (hX.seedsTag x.head i s8) fun t ht => ?_
  refine spec_bind (vec_from _ e (by simp; omega)) fun s10 hs10 => ?_
  refine spec_bind (same_spec _ s10) fun b hb => ?_
  have eq2 : b = true ↔ φ.H "seeds" [g.head φ, le 2 i.val, (bytes s7.val).take (32 * n)] = (bytes s7.val).drop (32 * n) := by
    rw [hb, ← bytes_inj, to_slice_val, ht, hs10, hs8, hg.head, bytes_drop, bytes_take, ee']; rfl
  split
  · rename_i c3
    rw [need_pos (eq2.1 c3)]
    refine spec_bind (hX.recordTag w i x.gid) fun tag htag => spec_bind (slice_from parcel sl (by omega)) fun s13 hs13 => ?_
    refine spec_bind (same_spec _ s13) fun b2 hb2 => ?_
    have eq3 : b2 = true ↔ φ.H "record-tag" [φ.dec (kemSeed φ (bytes seed.val)) ((bytes parcel.val).take 1568), le 2 i.val, g.gid φ] 32 =
        (bytes parcel.val).drop (1568 + 32 * n + 64) := by
      rw [hb2, ← bytes_inj, to_slice_val, htag, hs13, bytes_drop, esl', ew, hg.gid]; rfl
    split
    · rename_i c4
      rw [ok_bind', need_pos (eq3.1 c4)]
      exact (spec_ok _).2 ⟨l7', bytes_take _ _⟩
    · rename_i c4
      rw [ok_bind', need_neg (mt eq3.2 c4)]; exact (spec_ok _).2 rfl
  · rename_i c3
    rw [need_neg (mt eq2.2 c3)]; exact (spec_ok _).2 rfl

theorem load_group_spec (parcel : Slice U8) : party.Signer.load_group x seed i parcel ⦃ (Gives (IsSigner φ) · (do
    need (i.val ∈ g.ρ.parties) .refused
    assemble φ g i.val (← unwrap φ g (bytes seed.val) i.val (bytes parcel.val)))) ⦄ := by
  have hn := hg.row.sizes.2.2.1
  unfold party.Signer.load_group
  split
  · rename_i c
    rw [need_neg (by rw [mem_parties, c]; simp)]; exact (spec_ok _).2 rfl
  rename_i c
  split
  · rename_i c'
    rw [need_neg (by rw [mem_parties]; scalar_tac)]; exact (spec_ok _).2 rfl
  rename_i c'
  have hi : i.val ∈ g.ρ.parties := by rw [mem_parties]; scalar_tac
  rw [need_pos hi]
  refine spec_bind (opened_spec hX hg seed i hi parcel) fun r hr => ?_
  refine try_gives hr ?_ residual_eq
  rintro v _ ⟨l, rfl⟩
  dsimp only
  step as ⟨k, hk⟩
  refine spec_bind (vec_to v k (by scalar_tac)) fun s hs => ?_
  have hk' : k.val = 32 * (g.ρ.held φ i.val).length := by scalar_tac
  rw [hk'] at hs
  refine spec_mono (assemble_spec hX hg i hi s (by rw [hs, List.length_take]; omega)) fun r h => ?_
  rw [hs] at h; exact h

omit hg in
theorem load_on_spec {y : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow y ρ) (record : Slice U8) (e : Values) (parcel : Slice U8) :
    party.Signer.load_on y seed i record e parcel
      ⦃ (Gives (IsSigner φ) · (load φ ρ (bytes seed.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ := by
  unfold party.Signer.load_on load
  refine spec_bind (clone_spec h) ?_
  rintro _ rfl
  refine spec_bind (Dealer.trusted_spec hX hF h record e) fun r hr => try_gives hr ?_ residual_eq
  rintro x g ⟨hg, rfl⟩
  exact load_group_spec hX hg seed i parcel
omit [rime_wider.Ext] hX hg in
theorem tested_eq {y : params.Row} {ρ : Row} (h : IsRow y ρ) : y.tested = ok true := by
  have ht := h.test
  unfold params.Row.tested
  cases e : y.test <;> rw [e] at ht
  · simp
  · simp
  · exact ht.elim
omit hg in
theorem load_spec {y : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow y ρ) (record : Slice U8) (e : Values) (parcel : Slice U8) :
    party.Signer.load y seed i record e parcel
      ⦃ (Gives (IsSigner φ) · (load φ ρ (bytes seed.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄ := by
  unfold party.Signer.load
  simp only [tested_eq h, bind_tc_ok, if_true]
  exact load_on_spec hX seed i hF h record e parcel
end Refine.RimeWider.Keys
