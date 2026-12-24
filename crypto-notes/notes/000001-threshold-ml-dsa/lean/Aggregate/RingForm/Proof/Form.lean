import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.Main
import Aggregate.RingForm.Proof.Outer
import Aggregate.RingForm.Statement
import Common.Hops.Proof.Eval
import Common.Threshold.Proof.Fixed
open Aggregate.Iop.MessageClaim

/-! # Two-layer Moraine with the ring digest: the bounds -/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Form Aggregate.Iop.KeyLists.Form Digest.Family Aggregate.Lazy
open Aggregate.Iop.CompileOuter (Words)
open Common (Bytes)
open Fips204 (real)

theorem Proof.decodes : Decodes := by
  have hN : Fintype.card Addr = 2 ^ 64 := by simp
  have h := Streams.carries source Addr
  obtain ⟨-, hw⟩ := ringTails Addr hN (ring 4096, 2800) (by simp)
  exact ⟨h.1 (Digest.Main.members.2 4096).1, h.2.1.trans hw⟩

theorem hides (test) : digest.gap test ≤ Streams.lweOf source test := (Streams.carries source Addr).2.2.1 test

theorem Proof.headline : Headline := fun F₀ sol hs b S U n A hA =>
  (twoLayer _ _ _ (form (closed F₀ sol) b S) U A.machine addr fun _ _ => rfl).trans (add_le_add
    (extraction _ _ _ (form (closed F₀ sol) b S) U A n _ (extracts_closed.2 F₀ sol hs).1 hA)
    (sum_le_sum fun _ _ => add_le_add (add_le_add (hides _) le_rfl) le_rfl))

theorem Proof.headlineQuantum : HeadlineQuantum := by
  intro F₀ sol hs b S U W _ K G i g A q d n a e ha he hA M aim
  exact (Quantum.twoLayer G U W K A _ _ q d n addr (fun _ _ => rfl)
    (@(extracts_closed.2 F₀ sol hs).2 i g a e ha he) hA).trans
    (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add (add_le_add (hides _) le_rfl) le_rfl))

/-! ## Lists and commitments -/

variable {l : Lst}
theorem short (h : ¬ Refuses l) : l.length ≤ 16320 := by_contra fun a => h (.inr (.inl (not_le.1 a)))
theorem keys_length : (keys l).length = l.length := List.length_map _

variable (F : Fixed Nw)

theorem weight_build (h : ¬ Refuses l) (ps σ) {j} (hj : j < l.length) :
    weightOf (build F 0x77 l ps σ) j = (l.getD j ([], 0)).2 := by
  have hs := short h
  have h7 : ((chunks8 (List.ofFn σ)).map BitVec.toFin).length = 7 := by
    rw [List.length_map, chunks8_length 56 _ List.length_ofFn]
  have unit : unitOf (build F 0x77 l ps σ) ↔ ∀ x ∈ l, x.2 = 1 := by
    have e : ((build F 0x77 l ps σ).at 0).val =
        (0x77 + 2 ^ 8 * (if ∀ x ∈ l, x.2 = 1 then 1 else 0) + 2 ^ 32 * l.length) % 2 ^ 64 := rfl
    rw [unitOf, e]
    split_ifs with a
    · exact ⟨fun _ => a, fun _ => by omega⟩
    · exact ⟨fun b => by omega, fun b => (a b).elim⟩
  rw [weightOf, List.getD_eq_getElem _ _ hj]
  split_ifs with u
  · exact (unit.1 u _ (List.getElem_mem _)).symm
  · have u' := _root_.mt unit.2 u
    have lt : l[j].2 < 2 ^ 64 := lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.getElem_mem _))) (not_le.1 fun a => h (.inr (.inr (.inr (.inl (.inr a))))))
    simp only [build, Words.«at», if_neg u', zero_ne_one, if_false]
    generalize (chunks8 (List.ofFn σ)).map BitVec.toFin = sg at h7
    rw [List.take_of_length_le (by simp [h7, Nw]; omega), List.getD_append_right _ _ _ _ (by simp [h7]),
      List.getD_eq_getElem _ _ (by simp [h7]; omega)]
    simpa [h7, wd] using lt

theorem empty_fails (x : Outer.Claim) (w) : ¬ Outer.Relation F { x with bytes := [] } w := fun h =>
  h.2.2.1.1 (by simp only [Outer.Claim.bundle, Outer.Claim.cls, List.headD_nil]; rfl)

/-! ## Reductions on demand -/

theorem form_local (b S) : Local (F := form F b S) named := by
  intro T T' o h
  have hk : ∀ pk ∈ keys o.list, T (addr pk) = T' (addr pk) := fun pk hp =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
  have hc : o.claim F T = o.claim F T' := by
    have : pairs T o.list = pairs T' o.list := List.map_congr_left fun pk hp => by
      simp only [Streams.matrices, hk pk hp]
    simp only [Sub.claim, this]
  refine ⟨fun s => by simp only [form, hc], fun _ => and_congr_right' (and_congr_right'
    (forall₂_congr fun pk hp => by rw [hk pk hp])), fun K w e _ => ?_⟩
  change Table at T T'
  suffices a : ∑ β ∈ (o.indices (o.leaf e)).image fun j => addr (key o.list j), Streams.matrices source T β =
      ∑ β ∈ (o.indices (o.leaf e)).image fun j => addr (key o.list j), Streams.matrices source T' β from
    congrArg (fun G => signatureOf real e.1 e.2 (Digest.Family.spread (limit := 4096)
      (decode (ring 4096) K G (Ring.read (limit := 4096) (shownWords F o.cls w (o.leaf e)))))) a
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
  simp only [Streams.matrices]
  by_cases hj : j < (keys o.list).length
  · rw [hk _ (by rw [key, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)]
  · rw [key, List.getD_eq_default _ _ (not_lt.1 hj), h _ List.mem_cons_self]

theorem Proof.onDemand : OnDemand := by
  intro F₀ sol hs b S U n B hn aim P solver
  have c := Streams.carries source Addr
  have hl := form_local (closed F₀ sol) b S
  refine ⟨(((Lazy.Proof.bounds (names := named) B c.2.2.2.1 (fun test => (c.2.2.2.2 test).1) n _ hl hn).1 addr
    fun _ _ => rfl).1 (extracts_closed.2 F₀ sol hs).1).trans_eq ?_, fun t L u h => ?_⟩
  · exact congrArg _ (sum_congr rfl fun u _ => by rw [Fin.sum_univ_one]; rfl)
  · have := (c.2.2.2.2 _).2 0 _ ((Lazy.same Addr U P named B c.2.2.2.1 hl (aim u) (· = u)
      (Outer.Relation (closed F₀ sol)) u).2 t L h).1
    rwa [one_mul] at this

theorem Proof.saltsOnRequest : OnRequest := by
  intro F b U t c B aim
  refine ⟨fun hR u => ((Lazy.same Addr U (Streams.pointwise source Addr) named B (Streams.carries source Addr).2.2.2.1
    (form_local F b _) (aim u) (· = u) (Outer.Relation F) u).2 t 16321 hR).2,
    fun h => ⟨Lazy.Proof.salts B h, fun u => Lazy.Proof.playing_salts B h _ _⟩, ?_⟩
  exact (Nat.card_fun (α := Fin 56) (β := Fin 256)).trans (by rw [Nat.card_fin, Nat.card_fin])

end Aggregate.RingForm
