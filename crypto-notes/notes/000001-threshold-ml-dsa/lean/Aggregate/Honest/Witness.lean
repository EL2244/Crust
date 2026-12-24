import Aggregate.Circuit.Proof.Fidelity.ModBuilt
import Aggregate.Honest.Proof.Kernel.Join
import Aggregate.Honest.Proof.Served
import Aggregate.Honest.Statement
import Aggregate.Outer.Proof.Fields.Points
open Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Indices Aggregate.Outer.Proof Aggregate.Reader.Mod

/-! # Controls on the claims on honest provers -/

noncomputable section
namespace Aggregate.Outer
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader Aggregate.Hashed Aggregate.Honest Common
open Aggregate.Iop.Mod.Scheme

theorem congr_rel (F : Mod.Scheme.Fixed Nw) (com call b) (es es' : ℕ → Entry) (acc acc' : ℕ → Word) (w)
    (he : ∀ c < innerCount b, es' c = es c) (ha : ∀ j < 4 * (Mod.Scheme.cz b + 24), acc' j = acc j)
    (h : Steps (shape b) (listSize com) (innerCount b) call es' ∧ Passes F com ⟨b, names (shape b) call es', acc', w⟩) :
    Steps (shape b) (listSize com) (innerCount b) call es ∧ Passes F com ⟨b, names (shape b) call es, acc, w⟩ := by
  obtain ⟨hs, hserve, h4, hh, hr, hacc⟩ := h
  have same : Mod.Scheme.statement F com b (names (shape b) call es') acc' = Mod.Scheme.statement F com b (names (shape b) call es) acc := by
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
    · exact Built.Toy.acc_congr' _ (free_count _ hserve.1) _ _ ha
    · exact List.flatMap_congr fun c hc => by simp only [names, he c (List.mem_range.1 hc)]
  refine ⟨⟨hs.1, hs.2.1, fun c hc => he c hc ▸ hs.2.2.1 c hc, ?_⟩, hserve, fun c hc => ?_, same ▸ hh, hr, ?_⟩
  · have h5 := hs.2.2.2
    cases call with
    | one M => exact fun c hc => by rw [← he c hc]; exact h5 c hc
    | each pairLists =>
      refine ⟨fun c hc => by rw [← he c hc]; exact h5.1 c hc, fun r hr => (h5.2 r hr).trans ?_⟩
      ext j
      simp only [mem_biUnion, mem_filter, mem_range]
      exact exists_congr fun c => ⟨fun h => by rw [he c h.1.1] at h; exact h, fun h => by rw [he c h.1.1]; exact h⟩
  · have := h4 c hc
    simp only [names, he c hc] at this ⊢
    exact this
  · show AccTrue F b (Mod.Scheme.statement F com b (names (shape b) call es) acc) _
    rw [← same]
    refine Eq.trans ?_ hacc
    congr 2
    exact List.flatMap_congr fun c hc => by simp only [names, he c (List.mem_range.1 hc)]

theorem formed_rel (F : Mod.Scheme.Fixed Nw) (x : Claim) (w) (hf : x.Formed) (h : (opened F).rel x w) : Relation F x w := by
  obtain ⟨π, e, h⟩ := h
  obtain ⟨com, shown, call, bytes⟩ := x
  obtain rfl : shown = com := e
  obtain ⟨-, hl⟩ := hf
  cases bytes with
  | nil => simp at hl
  | cons b t =>
    change (b :: t).length = 1 + innerCount b * Mod.entryLen (listSize shown) + 32 * (Mod.Scheme.cz b + 24) at hl
    refine ⟨rfl, congr_rel F shown call b _ _ _ _ w (fun c hc => ?_) (fun j hj => ?_) h⟩
    · have := Nat.mul_le_mul_right (Mod.entryLen (listSize shown)) (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at this
      show entryOf (((b :: t ++ bytesOf π).drop (1 + c * Mod.entryLen (listSize shown))).take (Mod.entryLen (listSize shown))) =
        entryOf (((b :: t).drop (1 + c * Mod.entryLen (listSize shown))).take (Mod.entryLen (listSize shown)))
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · show pt (wordsOf ((b :: t ++ bytesOf π).drop (1 + innerCount b * Mod.entryLen (listSize shown)))) j =
        pt (wordsOf ((b :: t).drop (1 + innerCount b * Mod.entryLen (listSize shown)))) j
      have hw : (wordsOf ((b :: t).drop (1 + innerCount b * Mod.entryLen (listSize shown)))).length = 4 * (Mod.Scheme.cz b + 24) := by
        rw [wordsOf, List.length_map, chunks8_length _ _ rfl, List.length_drop]; omega
      rw [List.drop_append_of_le_length (by omega), words_append (4 * (Mod.Scheme.cz b + 24)) _ _ (by rw [List.length_drop]; omega)]
      exact List.getD_append _ _ _ _ (hw ▸ hj)

theorem apart : Apart := fun F x w hf =>
  ⟨formed_rel F x w hf, fun h => ⟨[], by
    have : x.proved [] = x := by simp [Claim.proved, bytesOf]
    show Relation F (x.proved []) w
    rwa [this]⟩⟩

theorem refused : Refused := by
  intro F sol x n ε hs hf no ⟨P, hP, h⟩
  refine le_trans (by simpa using h) (le_trans ?_ (controls.2.2 F sol hs n ((fun π => (x, π)) <$> P) (Hashed.calls_map _ hP)))
  simp only [ProofSystem.cheats, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [map_eq, bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret]
  exact wp_mono _ fun _ => wp_mono _ fun _ => ind_mono fun h => ⟨h, fun r => no _ (formed_rel _ _ _ hf r)⟩

set_option maxRecDepth 100000 in
theorem barren : Barren := by
  obtain ⟨sol, hs⟩ := closed.1
  let ly := (Mod.Compiled.pinOf own 16).ly
  let F₀ : Mod.Scheme.Fixed Nw := { Mod.Wit.F0 with Ms := fun _ _ _ _ y => if y = CoreWit.first ly then 1 else 0 }
  have hn : listSize Mod.Wit.com0 = 1 := by decide +kernel
  refine ⟨F₀, sol, ?_⟩
  generalize hG : closedForm F₀ sol = G
  obtain ⟨⟨f, hf⟩, -⟩ := acc_either G 16 Mod.Wit.com0 (namesOf 16 (.one []) fun _ => entryOf [0, 1]) (free_count 16 ready.2.1)
  have hw0 := Built.Toy.words_enc ((List.range 172).map f)
  have hl : (((List.range 172).map f).flatMap Built.Toy.enc).length = 1376 := by
    simp only [List.length_flatMap, Built.Toy.enc_len, List.map_const', List.length_map, List.length_range, List.sum_replicate]; rfl
  generalize ((List.range 172).map f).flatMap Built.Toy.enc = tail at hw0 hl
  generalize Mod.Wit.com0 = com, Mod.Wit.opens0 = ho at hn hf
  let x : Claim := ⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩
  have el : Mod.entryLen 1 = 2 := by decide
  have lv : innerCount 16 = 1 := rfl
  have cl : x.cls = 16 := rfl
  have e0 : x.entries 0 = entryOf [0, 1] := by simp only [x, Claim.entries, hn, el]; rfl
  have ea : ∀ j < 172, x.acc j = f j := fun j hj => by
    simp only [Claim.acc, cl, lv, show x.shown = com from rfl, hn, el]
    show pt (wordsOf tail) j = _
    rw [hw0, pt, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  have n0 : namesOf 16 (.one []) x.entries 0 = namesOf 16 (.one []) (fun _ => entryOf [0, 1]) 0 := by simp only [namesOf, e0]
  have st : statement G com 16 (namesOf 16 (.one []) x.entries) x.acc =
      statement G com 16 (namesOf 16 (.one []) fun _ => entryOf [0, 1]) f := by
    unfold Mod.Scheme.statement Mod.Scheme.payload
    rw [Built.Toy.acc_congr _ _ ea, lv]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, n0]
  refine ⟨x, hs, ⟨ho, ?_⟩, rfl, ?_, ?_, ?_, fun w h => ?_⟩
  · show tail.length + 3 = 1 + innerCount 16 * Mod.entryLen (listSize com) + 32 * (Mod.Scheme.cz 16 + 24)
    rw [hl, hn]; decide +kernel
  · show Steps _ (listSize com) _ _ _
    rw [hn]; exact Mod.Wit.steps0 (Nat.zero_le _) _ e0
  · show Serves 16 (listSize com)
    rw [hn]; exact ready.2.2.2.1
  · show AccTrue G 16 (statement G com 16 (namesOf 16 (.one []) x.entries) x.acc) (namesOf 16 (.one []) x.entries)
    rw [st]
    unfold Mod.Scheme.AccTrue at hf ⊢
    rw [lv] at hf ⊢
    simp only [mtEntries, List.range_one, List.flatMap_cons, List.flatMap_nil, n0] at hf ⊢
    exact hf
  · obtain ⟨-, -, -, -, holds, rows, -⟩ := h
    have one : w (ly.phys (CoreWit.first ly)) = 1 := by
      have h0 := holds 0 (Nat.two_pow_pos _)
      have s0 : ∀ b nm a, (Mod.Scheme.statement G com b nm a).getD 0 0 = 1 := fun _ _ _ => by simp [Mod.Scheme.statement]
      rw [show x.com = com from rfl, s0, Nat.add_zero] at h0
      exact h0.trans KeyLists.word_one
    subst hG
    have zero : ∑ y ∈ range (2 ^ ly.mu), (if y = CoreWit.first ly then (1 : E4) else 0) * algebraMap K E4 (w (ly.phys y)) = 0 :=
      rows.2.2.1 0 (Nat.two_pow_pos _)
    rw [sum_eq_single (CoreWit.first ly) (fun y _ hy => by rw [if_neg hy, zero_mul])
      (fun h => absurd (mem_range.2 (by decide +kernel)) h), if_pos rfl, one_mul, one] at zero
    exact one_ne_zero ((map_eq_zero _).1 zero)
end Aggregate.Outer

namespace Aggregate.Honest
open Fips204

theorem Reg.expands_of {pk mu sig} (h : verifyMu ml65 real .least pk mu sig = some true) :
    (expandA ml65 real .least (pkDecode ml65 pk).1).isSome = true ∧ pk.length = 1952 := by
  unfold verifyMu at h
  split_ifs at h with l
  · cases h
  refine ⟨?_, not_not.1 (not_or.1 l).1⟩
  cases e : expandA ml65 real .least (pkDecode ml65 pk).1 with
  | some A => rfl
  | none =>
    simp only [e] at h
    split at h
    · cases h
    · cases h

theorem Reg.expands : (Reg.matrix (pkDecode ml65 Sample.key0).1).isSome = true ∧ Sample.key0.length = 1952 := by
  have := Witness.verifies_spec (.inr (.inl rfl)) Sample.signed0
  rw [verify, if_neg (by decide)] at this
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 this
  rw [Reg.matrix_eq]
  exact expands_of (hv.trans e)

attribute [local irreducible] Sample.key0 in
theorem Reg.fits (n least : ℕ) (h : least ≤ n) : Reg.Fit [(Sample.key0, n)] least Sample.key0 :=
  ⟨List.cons_ne_nil _ _, by simp, by simp, by simp [expands.2, h], by simp [expands.1]⟩

set_option maxRecDepth 100000 in
theorem Reg.met : Reg.Met := by
  refine ⟨fun keys absent σ h => ?_, fun v keys absent σ h => ?_, ?_, ?_⟩
  · refine ⟨_, Bool.and_eq_true_iff.2 ⟨?_, decide_eq_true rfl⟩⟩
    obtain ⟨a, b, c, d, e⟩ := h
    rw [List.forall_mem_map] at d
    simpa [and_assoc, Function.comp_def] using And.intro a (And.intro b (And.intro c (And.intro d e)))
  · refine ⟨_, Bool.and_eq_true_iff.2 ⟨?_, decide_eq_true rfl⟩⟩
    obtain ⟨a, b, c, d, e⟩ := h
    rw [List.forall_mem_map] at d
    simpa [and_assoc, Function.comp_def] using And.intro a (And.intro b (And.intro c (And.intro d e)))
  · exact fits _ _ (by decide +kernel)
  · exact fits _ _ (by decide +kernel)

end Aggregate.Honest

namespace Aggregate.Honest.Sample
open Aggregate.Iop Aggregate.Reader Aggregate.Hashed Aggregate.Built Fips204 Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End

attribute [local irreducible] Sample.absent in
set_option maxRecDepth 100000 in
theorem beside (file P sol) (hp : Passed file P) (hs : Kernel.Shown (file 18)) :
    ∃ F₀ w, Premises F₀ file P ∧ F₀.absent = Sample.absent ∧ Outer.Relation (fixed F₀ file P sol) Sample.claim w := by
  let F₀ : Iop.Mod.Scheme.Fixed Reader.Nw := { Reader.Mod.Wit.F0 with
    key := fun b i => if b = 18 then (Sample.words.getD (2 + i) 0).toFin else ⟨b.val, lt_trans b.2 (by norm_num)⟩,
    eA := Built.expand, absent := Sample.absent }
  obtain ⟨⟨w, hw⟩, -⟩ := hs F₀ file P sol rfl fun _ => by simp only [F₀, if_true]
  refine ⟨F₀, w, ⟨hp, fun a ha b hb e => ?_, rfl⟩, rfl, hw⟩
  have e0 := congrFun e 0
  have e1 : (F₀.key (Fin.ofNat _ a) 0).val = (F₀.key (Fin.ofNat _ b) 0).val :=
    Fields.word_injOn (F₀.key (Fin.ofNat _ a) 0).2 (F₀.key (Fin.ofNat _ b) 0).2 e0
  have key : ∀ a ∈ [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54], ∀ b ∈ [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54],
      (if (Fin.ofNat 256 a) = 18 then (Sample.words.getD 2 0).toNat else (Fin.ofNat 256 a).val) =
      (if (Fin.ofNat 256 b) = 18 then (Sample.words.getD 2 0).toNat else (Fin.ofNat 256 b).val) → a = b := by decide +kernel
  have bs : bytes = [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54] := by decide
  refine key a (bs ▸ ha) b (bs ▸ hb) ?_
  simp only [F₀, apply_ite Fin.val] at e1
  exact e1

theorem squeeze_eq (M : Common.Bytes) (n : ℕ) : (Reg.squeeze 136 M n).toList = real.h M n := by
  have l : (Reg.squeeze 136 M n).size = n := by simp only [Reg.squeeze, Array.size_ofFn]
  apply List.ext_getElem
  · rw [Array.length_toList, l, Xof.h, List.length_ofFn]
  · intro i h1 h2
    have hi : i < n := by rwa [Array.length_toList, l] at h1
    have := Reg.squeeze_get 136 M hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (l.symm ▸ hi), Option.getD_some] at this
    rw [Array.getElem_toList, this]
    simp only [Xof.h, List.getElem_ofFn]
    exact (congrFun₂ Keccak.shake256_form M i).symm

theorem joined : Joined := by
  refine ⟨fun file P sol hs => ⟨fun hp => beside file P sol hp hs, fun x F₀ b ht hk he ha => ?_⟩, squeeze_eq _ _⟩
  intro G
  obtain ⟨w, hw⟩ := (hs F₀ file P sol rfl hk).1
  obtain ⟨⟨T, hT⟩, ⟨Pr, hP, hc⟩, h⟩ := served.2 F₀ file P sol b w x he ha hw ht
  refine ⟨T, fun s₀ => ⟨fun π => (h T s₀ π hT).1, Pr, hP, ?_⟩⟩
  have e : ∀ π, G.stmt T s₀ (whole π) = claim.proved π := fun π => (h T s₀ π hT).2.2
  simp only [ProofSystem.apart, e]
  exact hc
end Aggregate.Honest.Sample
