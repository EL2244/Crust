import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.High.Witness.Playable
import Aggregate.More.Statement
import Aggregate.Outer.Proof.Decoder.All
import Aggregate.Outer.Witness.Accepts
import Aggregate.RingForm.Proof.Outer
import Aggregate.RingForm.Statement
import Common.Hops.Proof.Eval
import Common.Threshold.Proof.Fixed
open Aggregate.Iop.Decoder Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.Keccak

/-! # The ring form: the solver and the controls -/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Reader.Wit Fips204 Digest.Family
open Aggregate.Iop.CompileOuter (pinOf kindOf)
open Aggregate.Iop.Fields (K)

theorem Outer.koetterServes : Outer.KoetterServes := by
  intro b kd hk lv hl
  obtain ⟨l, rest, m, B, M, low, h1, hx, -, h2, -⟩ := ext_pins _ (CompileOuter.pin_mem hk)
  have e : kd.levels = l :: rest := h1
  rw [e] at hl
  cases hl
  have one : ∀ x ∈ choices, choices.find? (·.1 = x.1) = some x := by decide
  refine ⟨m, B, M, h2.2, ?_⟩
  simp only [Aggregate.Outer.koetter, one _ hx, Option.elim_some]
  exact koetter_solves _ _ _ m B M _ h2.1

/-- The twelve systems are those that `Aggregate.More.ring` lists, whose rows a program compares with the build's files. -/
theorem Outer.listed : More.ring.map (·.pin.byte) = [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] ∧
    ∀ c ∈ More.ring, pinOf (.ofNat _ c.pin.byte) = c.pin ∧ CompileOuter.kindOf (.ofNat _ c.pin.byte) = some c.kind := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [More.ring, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The check accepts some input, at zero matrices and a constant hash function. -/
theorem Outer.accepts : Outer.Accepts := by
  obtain ⟨sol, hs⟩ := solver_exists
  refine ⟨closed F0 sol, fun _ => some u0, ⟨com0, com0, .one [], o0.bytes⟩, Outer.fid_pinned F0 sol,
    extOk_pinned F0 _ hs, u0, rfl, u0, rfl, ?_⟩
  have h : (parse (closed F0 sol) u0 ⟨com0, .one [], o0.bytes⟩).on g0 ≠ none := Option.isSome_iff_ne_none.1 Wit.accepts
  rw [← eq_true h]
  exact Aggregate.Outer.ends_const _ (· ≠ none) _ _

/-- Some digits in range unpack to a valid signature under some key. Under each of the two saltings, and for one message
as for a list of pairs, some submission on that key and the empty message is admitted and meets the relation. The witness
has a published key, the byte 17 and matrices of zeros, where the bounds give nothing. The two parts share the key alone. -/
def Playable : Prop := ∃ pk M X, InRange (ring 4096) X ∧ ∀ b,
  (∀ F S, Valid (mldsa65 real b) pk M ((form F b S).unpack pk M X)) ∧
  ∀ S ∈ [Built.onRequest, Built.shown], ∀ call ∈ [Call.one [], .each [[(0, [])]]],
    ∃ F₀ sol T lists s₀ o w, sol.Ok ∧ let F := form (closed F₀ sol) b S
      Sub.call o = call ∧ F.admitted T lists o ∧ F.proof.rel (F.stmt T s₀ o) w ∧ (pk, []) ∈ F.asserts o

/-- At matrices of zeros each statement has a witness. -/
theorem zero_witness (st : List Word) : ∃ W, (sysOf F0 17 st).Witness W := by
  let ly := (pinOf 17).ly
  have r1 : 64 * 2 ^ ly.lu * (ly.nb + ly.na) ≤ ly.top - 2 ^ ly.sl := by decide
  have r2 : 2 ^ ly.sl ≤ ly.top := by decide
  let W (u : ℕ) : K := if u < 64 * 2 ^ ly.lu * (ly.nb + ly.na) then Wit.tableOf β ly Wit.honest u
    else if h : ∃ i < 2 ^ ly.sl, ly.phys (ly.top - 2 ^ ly.sl + i) = u then (sysOf F0 17 st).stmt.getD h.choose 0 else 0
  have up (u : ℕ) (hu : ly.top - 2 ^ ly.sl ≤ u) : ¬ ly.phys u < 64 * 2 ^ ly.lu * (ly.nb + ly.na) :=
    not_lt.2 (CoreWit.le_phys _ (r1.trans hu))
  refine ⟨W, fun u hu => ?_, ⟨⟨fun x _ _ => ?_, fun xh _ => ?_⟩, fun x _ => ?_, fun i hi => ?_⟩,
    CoreWit.item5_congr (fun u hu => if_pos hu) (Wit.honest_item5 β ly)⟩
  · change ly.top ≤ u at hu
    refine (if_neg (up u ((Nat.sub_le _ _).trans hu))).trans (dif_neg ?_)
    rintro ⟨i, hi, e⟩
    have : ly.top - 2 ^ ly.sl + i = u := Front.phys_injective ly e
    omega
  iterate 3 simp [Sys.MW, sysOf, Pin.sys, F0]
  · have h : ∃ j < 2 ^ ly.sl, ly.phys (ly.top - 2 ^ ly.sl + j) = ly.phys (ly.top - 2 ^ ly.sl + i) := ⟨i, hi, rfl⟩
    refine (if_neg (up _ (Nat.le_add_right _ _))).trans ((dif_pos h).trans ?_)
    exact congrArg ((sysOf F0 17 st).stmt.getD · 0) (Nat.add_left_cancel (Front.phys_injective ly h.choose_spec.2))

theorem zero_relation (sol : Solver) (call : Call)
    (hc : ∀ es : ℕ → Entry, es 0 = entryOf [0, 1] → (each F0).steps ⟨8, 8⟩ 1 1 call es) :
    ∃ w, Outer.Relation (closed F0 sol) ⟨com0, com0, call, 17 :: 0 :: 1 :: List.replicate (8 * 172) 0⟩ w := by
  have hn : listSize com0 = 1 := by decide +kernel
  set x : Outer.Claim := ⟨com0, com0, call, 17 :: 0 :: 1 :: List.replicate (8 * 172) 0⟩
  have e0 : x.entries 0 = entryOf [0, 1] := by simp only [x, Outer.Claim.entries, hn]; rfl
  have ea : x.acc (closed F0 sol) = fun _ => 0 := by
    simp only [x, Outer.Claim.acc, hn]
    exact (congrArg pt (wordsOf_zeros 172)).trans (pt_zeros 172)
  have en : x.names (closed F0 sol) = (each F0).names ⟨8, 8⟩ call x.entries := by
    simp only [x, Outer.Claim.names, hn]; rfl
  have st := hc _ e0
  obtain ⟨w, hw⟩ := zero_witness (stmtFor F0 (each F0) com0 17 ((each F0).names ⟨8, 8⟩ call x.entries) fun _ => 0)
  refine ⟨w, rfl, hn ▸ st, ?_⟩
  rw [Outer.Claim.bundle, ea, en]
  have sv : (each F0).Serves 17 (listSize com0) := by
    rw [hn]; exact ⟨(by decide : ([(17, 8, 8, 1)] : List (ℕ × ℕ × ℕ × ℕ)).lookup 17 ≠ none), rfl, le_rfl, by norm_num⟩
  rw [← hn] at st
  refine ⟨sv, fun c hc => ⟨st.2.2.1 c hc, ?_, Outer.roll_short st.2.1 _ _⟩,
    fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _), ⟨hw.1, hw.2.1.1, hw.2.1.2.1, hw.2.2⟩, trivial, accTrue _⟩
  show (Call.msgList _ _ (x.entries c)).length = #(x.entries c).bm
  simp [Call.msgList]

theorem playable : Playable := by
  obtain ⟨pk, M, X, hX, h⟩ := High.playable
  let F : High.Fixed := ⟨fun _ _ _ => 0, 0, fun _ _ _ _ _ => 0⟩
  let E : High.Engine := ⟨Unit, Unit, fun _ => .ret True, fun _ _ _ => 0⟩
  refine ⟨pk, M, X, hX, fun b => ⟨fun _ _ => (h E b).1 F, ?_⟩⟩
  obtain ⟨b', hv⟩ := (h E b).1 F
  have parts : pk.length = 1952 ∧ ∃ A, expandA ml65 real b' (pkDecode ml65 pk).1 = some A := by
    simp only [verifyInternal, verifyMu, bind, pure] at hv
    split_ifs at hv with hl
    · cases hv
    refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), ?_⟩
    split at hv
    · exact (Option.bind_eq_some_iff.1 hv).imp fun A a => a.1
    · cases hv
  obtain ⟨len, A, hA⟩ := parts
  obtain ⟨x, hx⟩ := High.some_pair
  obtain ⟨sol, hs⟩ := solver_exists
  have com (ps) : build (closed F0 sol) 0x77 [(pk, 1)] ps 0 = com0 := by
    apply Subtype.ext
    simp only [build, List.mem_singleton, forall_eq, if_true, List.length_singleton]
    show (wd (0x77 + 2 ^ 8 * 1 + 2 ^ 32 * 1) :: List.ofFn (0 : Dig7) ++
      (MessageClaim.chunks8 (List.ofFn (0 : Salt))).map BitVec.toFin ++ []).take Nw = com0.1
    decide +kernel
  have hn : listSize com0 = 1 := by decide +kernel
  have taken : Taken (fun _ => x) [(pk, 1)] := ⟨by simp [Refuses, len], fun k hk => by
    obtain rfl := List.mem_singleton.1 hk
    exact ⟨hx, b', by rw [hA]; rfl⟩⟩
  intro S hS call hc
  have both : (∃ w, Outer.Relation (closed F0 sol) ⟨com0, com0, call, 17 :: 0 :: 1 :: List.replicate (8 * 172) 0⟩ w) ∧
      (0, []) ∈ Sub.pairs ⟨[(pk, 1)], 0, com0, call, 17 :: 0 :: 1 :: List.replicate (8 * 172) 0⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨zero_relation sol _ steps0, List.mem_map.2 ⟨0, (mem_sort _).2 (mem_biUnion.2
        ⟨0, mem_range.2 Nat.one_pos, ?_⟩), rfl⟩⟩
      simp only [Sub.entry, Sub.shape, hn]
      exact mem_image.2 ⟨0, by show 0 ∈ (entryOf [0, 1]).bm; decide, rfl⟩
    · refine ⟨zero_relation sol _ fun es h => ⟨by simp [Call.Ok], by simp [Short207], (steps0 es h).2.2.1,
        fun c hc => ?_, fun r hr => ?_⟩, List.mem_singleton.2 rfl⟩
      · obtain rfl : c = 0 := by omega
        rw [h]; decide
      · obtain rfl : r = 0 := by simpa using hr
        rw [range_one, filter_singleton, if_pos (by rw [h]; decide), singleton_biUnion, h]
        decide
  obtain ⟨⟨w, hw⟩, hp⟩ := both
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · refine ⟨F0, sol, fun _ => x, [(.inl [(pk, 1)], (0 : Salt))], (0 : Salt), ⟨[(pk, 1)], 0, com0, call, _⟩, w, hs, rfl,
      ⟨.inl (List.mem_singleton.2 rfl), taken⟩, ?_, List.mem_map.2 ⟨_, hp, rfl⟩⟩
    simp only [form, Built.onRequest, if_true, Sub.claim, com]; exact hw
  · refine ⟨F0, sol, fun _ => x, [], fun _ => (0 : Salt), ⟨[(pk, 1)], 0, com0, call, _⟩, w, hs, rfl, ⟨trivial, taken⟩, ?_,
      List.mem_map.2 ⟨_, hp, rfl⟩⟩
    simp only [form, Built.shown, if_true, Sub.claim, com]; exact hw

end Aggregate.RingForm
