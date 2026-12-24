import Aggregate.High.Proof.Digest
import Aggregate.High.Proof.Headline
import Aggregate.High.Statement.Inner
open Aggregate.High.Proof Aggregate.Iop.KeyLists

/-! # The form near category 3: fidelity and events, from what the circuit forces -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Form Digest.Family
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked value rowsOf)
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real Bound expandA ml65)

variable {F₀ : Fixed} {file : ℕ → List UInt8} {P : ℕ → Fidelity.Tie.Cert}

theorem asked_some {A : List Input} {x u} (d : asked limbs A x = some u) : x ∈ A ∧ u = Fidelity.Built.value limbs x := by
  unfold asked at d
  split_ifs at d with a
  exact ⟨a, (Option.some.inj d).symm⟩

theorem clash_iff (A : List Input) : (proofs F₀ file).system.ST (asked limbs A) ↔
    (firstClash F₀ file A).1 ≠ (firstClash F₀ file A).2 ∧
      hash F₀ file (firstClash F₀ file A).1 = hash F₀ file (firstClash F₀ file A).2 := by
  unfold firstClash
  cases hf : List.find? _ (A ×ˢ A) with
  | none =>
    refine ⟨?_, fun a => (a.1 rfl).elim⟩
    rintro ⟨x, x', u, u', ne, d1, d2, lab, key'⟩
    obtain ⟨a1, rfl⟩ := asked_some d1
    obtain ⟨a2, rfl⟩ := asked_some d2
    exact absurd (decide_eq_true ⟨ne, Prod.ext lab key'⟩)
      (List.find?_eq_none.1 hf (x, x') (List.mem_product.2 ⟨a1, a2⟩))
  | some z =>
    have h1 := List.find?_some hf
    have h2 := List.mem_product.1 (List.mem_of_find?_eq_some hf)
    have h1 := of_decide_eq_true h1
    exact ⟨fun _ => h1, fun _ => ⟨z.1, z.2, _, _, h1.1, if_pos h2.1, if_pos h2.2, (Prod.ext_iff.1 h1.2).1,
      (Prod.ext_iff.1 h1.2).2⟩⟩

theorem fidelity_of (hF : Forces) : Fidelity := by
  intro F₀ file P E b hP h ⟨o, w, e⟩ ⟨⟨hreg, ht⟩, hr, hmem⟩
  dsimp only at hreg ht hr hmem
  change Relation (fixed F₀ file) (o.claim (fixed F₀ file) h.table) w at hr
  change Taken h.table o.list at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hmem
  rw [mem_sort] at hj
  obtain ⟨y, -, fits, -⟩ := hr.2
  have n : listSize o.shown = o.list.length := (congrArg listSize hr.1).trans (seats_build ht.2.1)
  have sub : o.seen.signers ⊆ range o.list.length := n ▸ fits.2.2.2.2.1
  have sig : ∀ i ∈ o.seen.signers, (key o.list (((keys o.list).map addr).idxOf (addr (key o.list i))), o.msg) =
      (key o.list i, o.msg) := fun i hi => by rw [idx_addr ht.1 (mem_range.1 (sub hi))]
  refine ⟨mem_image.2 ⟨j, hj, rfl⟩, card_image_le.trans ((card_le_card sub).trans ((card_range _).trans_le ht.2.1)),
    sig j hj, ?_⟩
  rcases hF F₀ file P hP h.table o w ht hr with a | a | a
  · exact .inl ⟨hreg, ⟨ht, sub, fits.2.2.2.2.2.1, rfl, sig⟩, a⟩
  · refine .inr (.inl ?_)
    simp only [Layers.Collides, layers]
    exact (clash_iff _).1 a
  · refine .inr (.inr ?_)
    simp only [Layers.Misfolds, layers]
    exact a

theorem below_of (hF : Forces) : Below := fun F₀ file P E b Z h =>
  let s := splits _ _ _ _ _ Z (fidelity_of hF F₀ file P E b h)
  ⟨s.1, (s.2.2 _ tail.1).trans (add_le_add tail.2 le_rfl)⟩

theorem joined_of (hF : Forces) : Joined := fun F₀ file P b U n A h hA =>
  (headline _ b U n A hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl
    (below_of hF F₀ file P _ b _ h).1))

theorem joinedQuantum_of (hF : Forces) : JoinedQuantum := by
  intro F₀ file P b U W _ K F i g A q d n a e ha he h hA M aim
  exact (@headlineQuantum F b U W _ K i g A q d n a e ha he hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ =>
    add_le_add le_rfl (below_of hF F₀ file P _ b _ h).1))

theorem joinedOnDemand_of (hF : Forces) : JoinedOnDemand := fun F₀ file P b U n B h hB =>
  (onDemand _ b U n B hB).1.trans (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl
    (below_of hF F₀ file P _ b _ h).1))

theorem half_values (G : KeyMatrix (ring 1024)) {x : ℕ} (hx : x < 4096) :
    KeyLists.half (values G) 0 x = Ring.upper G x ∧ KeyLists.half (values G) 4096 x = Ring.lower G x := by
  have lt (z : ZMod Digest.P) : z.val % RingPair.P = z.val := Nat.mod_eq_of_lt (ZMod.val_lt z)
  constructor
  · rw [KeyLists.half, dif_pos ⟨hx, by omega⟩]
    simp only [values, Nat.zero_add, if_pos hx, Fin.val_ofNat, lt, Ring.upper]
  · rw [KeyLists.half, dif_pos ⟨hx, by omega⟩]
    simp only [values, if_neg (show ¬ 4096 + x < 4096 by omega), Fin.val_ofNat, lt, Ring.lower]
    congr 3
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

theorem opens_image {p : Params} {A : Type} [DecidableEq A] {s : Finset ℕ} {f : ℕ → A} (inj : Set.InjOn f s)
    {M : A → KeyMatrix p} {D X} (h : Opens p (fun j => M (f j)) s D X) :
    ∃ Y, Opens p M (s.image f) D Y ∧ ∀ j ∈ s, Y (f j) = X j := by
  let Y : A → Digits p := fun α => if h : ∃ j ∈ s, f j = α then X h.choose else 0
  have hY : ∀ j ∈ s, Y (f j) = X j := fun j hj => by
    have h : ∃ i ∈ s, f i = f j := ⟨j, hj, rfl⟩
    simp only [Y, dif_pos h]
    rw [inj h.choose_spec.1 hj h.choose_spec.2]
  refine ⟨Y, ⟨fun α hα => ?_, fun t g u b hb => ?_⟩, hY⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hα
    rw [hY j hj]; exact h.1 j hj
  · rw [sum_image inj, sum_congr rfl fun j hj => by rw [hY j hj]]
    exact h.2 t g u b hb

/-- A good table on the registered rows opens the shown digest over the signers' addresses, with valid signatures. -/
theorem opens_of_good {T} {π : InnerProof} {places signer} (hn : Names T π places signer) {R clear table}
    (hD : Decode.Derived Built.expand (shard (keys π.list) (pairs T π.list)) ⟨R, π.signers, fun _ => π.msg, clear⟩)
    (hG : Decode.InnerStmt.Good ⟨R, π.signers, fun _ => π.msg, clear⟩ table) (b : Bound) :
    ∃ X, digest.Opens T places (shownPart clear) X ∧ ∀ β ∈ places, Valid (mldsa65 real b) (signer β).1 (signer β).2
      (signatureOf real (signer β).1 (signer β).2 (spread (limit := 1024) (X β))) := by
  obtain ⟨⟨hl, -, hkeys⟩, sub, -, rfl, hsig⟩ := hn
  have lt : ∀ j ∈ π.signers, j < π.list.length := fun j hj => mem_range.1 (sub hj)
  have mem : ∀ j ∈ π.signers, key π.list j ∈ keys π.list := fun j hj => by
    rw [key_eq (lt j hj)]; exact List.getElem_mem _
  have pr : ∀ j ∈ π.signers, (pairs T π.list).getD j 0 = values (Streams.matrices source T (addr (key π.list j))) :=
    fun j hj => by
      rw [key_eq (lt j hj), List.getD_eq_getElem _ _ (by rw [pairs, List.length_map, keys_length]; exact lt j hj)]
      simp only [pairs, List.getElem_map]
  have inj : Set.InjOn (fun j => addr (key π.list j)) π.signers := fun j hj j' hj' e =>
    (idx_addr hl (lt j hj)).symm.trans ((congrArg (fun β => ((keys π.list).map addr).idxOf β) e).trans
      (idx_addr hl (lt j' hj')))
  have op := opens π.signers (fun j => Streams.matrices source T (addr (key π.list j)))
    (fun j => Decode.blk (table (Decode.InnerStmt.slot ⟨R, π.signers, fun _ => π.msg, clear⟩ j))) (fun k => Decode.blk (table k))
    (fun k i => if 144 ≤ i ∧ i < 240 ∨ 352 ≤ i ∧ i < 400 ∧ k < 11 then clear k i else 0) R
    (fun h hh j hj k hk u hu => by
      have := hD.pairs h hh j hj k hk u hu
      have e := half_values (Streams.matrices source T (addr (key π.list j))) (x := 16 * u + k) (by omega)
      simp only [shard, Decode.part, pr j hj] at this
      exact ⟨this.1.trans (congrArg (· % _) e.1), this.2.trans (congrArg (· % _) e.2)⟩) hG.2.1
    fun k hk x => ite_congr rfl (fun h => (hG.2.2 k hk x (by simp only [mem_union, mem_Icc]; omega)).symm) fun _ => rfl
  obtain ⟨Y, h1, h2⟩ := opens_image (M := Streams.matrices source T) inj op
  refine ⟨Y, ⟨fun α hα => ?_, by convert h1 using 2; rfl⟩, fun β hβ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hα
    exact (hkeys _ (mem j hj)).1
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hβ
    have ends := (hkeys _ (mem j hj)).2
    have := valid hD hG hj (b := reach real (key π.list j))
      (A := (expandA ml65 real ends.choose _).get ends.choose_spec)
      (by rw [show (shard _ _).pk j = key π.list j from rfl, reach, dif_pos ends, Option.some_get])
      (by rw [← Built.Std.pkDecode_fst]; funext k m i; exact dif_pos ends)
    rw [hsig j hj, h2 j hj, Ring.spread_digits]
    exact this

theorem events_of (hO : Outside) : Events := by
  intro F₀ file P E b hP F L
  rintro p ⟨o, w, e⟩ x (⟨h, hno⟩ | h | h)
  · by_contra no
    obtain ⟨clear, table, hD, hG, hd⟩ := (hO F₀ file hP.1).1 _ _ _ h.2.1.1 h.2.1.2.2.1 h.2.2 no
    refine hno ?_
    rw [show x.digest = shownPart clear from hd]
    exact opens_of_good h.2.1 hD hG b
  · refine .inl ((clash_iff _).2 ?_)
    simp only [L, Layers.Collides, layers] at h
    exact h
  · have := mt ((hO F₀ file hP.1).2 _ _ _ h.1 h.2.1) fun all => h.2.2.elim fun c hc => hc.2 (all c hc.1)
    rw [not_not] at this
    obtain ⟨c, hc, -⟩ := h.2.2
    change c ∈ (foldRun F₀ file P p.1 o w).1 at hc
    change Bad F₀ file (asked limbs (foldRun F₀ file P p.1 o w).2.1.calls) at this
    unfold foldRun at hc this
    generalize (native F₀ file P o.seen.cls w) = r at hc this
    rcases r with _ | r
    · cases hc
    · rw [Option.bind_some] at hc this
      dsimp only at hc this
      generalize (Fidelity.OneMessage.foldReader (belows F₀ file)).fold (r.fold _).start = f at hc this
      rcases f with _ | f
      · cases hc
      · exact this

end Aggregate.High
