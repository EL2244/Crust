-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Own.Claims
import Refine.Flat203.Proof.Same.HeldDigest
import Refine.Flat203.Proof.Same.HeldPlain
import Refine.Flat203.Proof.Same.Keys
import Refine.Flat203.Proof.Same.Words
import Refine.Flat203.Proof.Same.Run
import Refine.Flat.Proof.Math.Words
import Refine.Aggregate.Proof.FramesBytes
/-! # The tests before the proof, the hashes of messages, and the statement -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Aggregate.Iop (Word)
open Aggregate.Flat (Addr addr Digested digestedOf pub)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Reader (wordsOf)
open Fips204 (real)
open Common (Bytes)
open Rust (index_loop span_scan stepsSize)
variable [X : Ext]

section
variable {pin : pins.Pin} {dig : Bool} {S : Digested}
omit X in
theorem StIs.count_spec {st : statement.held.Statement} (h : StIs st dig S) : st.count ⦃ r => r.val = S.s ⦄ :=
  (WP.spec_ok _).2 h.count
omit X in
theorem StIs.slots_spec {st : statement.held.Statement} (h : StIs st dig S) : st.slots ⦃ r => r.val = S.slots ⦄ :=
  WP.spec_bind h.count_spec fun r hr => h.pin.slots_spec r hr
omit X in
theorem PinIs.shape_spec (h : PinIs pin dig S) (s : Usize) (hs : s.val = S.slots) :
    link.Shape.new pin s ⦃ r => ShapeIs r S ⦄ := (WP.spec_ok _).2 ⟨h.n, h.r, hs⟩
end

variable {T : Addr → Stream} {pks : List Bytes} {kept : keys.Held} {M R : Type} {tx : statement.held.Texts M} {m : M}
  {count : Option ℕ} {text : ℕ → Bytes} {s : Finset ℕ} {indices : Slice Usize}

/-- The index of signer j. -/
def indexOf (s : Finset ℕ) (j : ℕ) : ℕ := (s.sort (· ≤ ·)).getD j 0
/-- The message representative of index i. -/
def repOf (pks : List Bytes) (text : ℕ → Bytes) (i : ℕ) : Bytes := real.h (real.h (pks.getD i []) 64 ++ text i) 64
/-- The hashes of the messages, and of the values w1. -/
def HashedIs (h : statement.held.Hashed) (pks : List Bytes) (text : ℕ → Bytes) (s : Finset ℕ)
    (w1 : Slice (Array U8 768#usize)) : Prop :=
  h.mu.val.map (fun a => bytes a.val) = (List.range #s).map (fun j => repOf pks text (indexOf s j)) ∧
    h.challenges.val.map (fun a => bytes a.val) =
      (List.range w1.length).map fun j => real.h (repOf pks text (indexOf s j) ++ bytes w1.val[j]!.val) 48

omit X in
theorem signer_at (hk : List.Forall₂ (IsKey T) pks kept.keys.val) (hi : indices.val.map (·.val) = s.sort (· ≤ ·))
    (hs : s ⊆ range pks.length) {j : ℕ} (hj : j < indices.val.length) : indices.val[j].val = indexOf s j ∧ indexOf s j ∈ s ∧
      ∃ h : indices.val[j].val < kept.keys.val.length, IsKey T (pks.getD (indexOf s j) []) kept.keys.val[indices.val[j].val] := by
  have e : indices.val[j].val = indexOf s j := by rw [indexOf, ← hi, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
  have hm : indexOf s j ∈ s := by rw [← e, ← mem_sort (· ≤ ·), ← hi]; exact List.mem_map_of_mem (List.getElem_mem hj)
  have hl := mem_range.1 (hs hm)
  refine ⟨e, hm, by rw [e, ← hk.length_eq]; exact hl, ?_⟩
  rw [List.getD_eq_getElem _ _ hl]
  simp only [e]
  exact hk.get hl (hk.length_eq ▸ hl)
omit X in
theorem count_eq (hi : indices.val.map (·.val) = s.sort (· ≤ ·)) : indices.val.length = #s := by
  simpa using congrArg List.length hi
omit X in
theorem forall_index (P : ℕ → Prop) : (∀ j < #s, P (indexOf s j)) ↔ ∀ i ∈ s, P i := by
  refine ⟨fun h i hi => ?_, fun h j hj => h _ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hi)
    have := h j (by simpa using hj)
    rwa [indexOf, List.getD_eq_getElem _ _ hj] at this
  · rw [indexOf, List.getD_eq_getElem _ _ (by simpa), ← mem_sort (· ≤ ·)]; exact List.getElem_mem _

section
omit X
variable (hk : List.Forall₂ (IsKey T) pks kept.keys.val) (hi : indices.val.map (·.val) = s.sort (· ≤ ·)) (hs : s ⊆ range pks.length)
include hk hi hs
theorem listed_spec (n : Usize) (hn : n.val = pks.length) : statement.held.listed indices n ⦃ b => b = true ⦄ := by
  unfold statement.held.listed statement.held.listed_loop
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
  · rintro i it it' - hi' e -
    obtain ⟨e1, -, h1, -⟩ := signer_at hk hi hs (j := i.val) hi'
    have := hk.length_eq
    unfold statement.held.listed_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [if_neg (by rw [hx]; scalar_tac)]
    exact (WP.spec_ok _).2 (.inl (by simp))
  · rintro it it' e -
    unfold statement.held.listed_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
theorem with_matrices_spec : statement.held.with_matrices kept indices ⦃ b =>
    b = true ↔ ∀ i ∈ s, (Aggregate.Flat.Ring.read (T (addr (pks.getD i [])))).isSome ⦄ := by
  rw [← funext fun b : Bool => congrArg (b = true ↔ ·) (propext (forall_index _)), ← count_eq hi]
  unfold statement.held.with_matrices statement.held.with_matrices_loop
  refine span_scan stepsSize _ (fun k => ∀ j < k, (Aggregate.Flat.Ring.read (T (addr (pks.getD (indexOf s j) [])))).isSome)
    _ _ _ (by simp) ?_ ?_
  · rintro i it it' - hi' e h
    obtain ⟨e1, -, h1, h2⟩ := signer_at hk hi hs (j := i.val) hi'
    unfold statement.held.with_matrices_loop.body keys.Held.impl.keys
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain rfl : x = indices.val[i.val] := hx
    step with Slice.index_usize_spec _ _ (show _ < kept.keys.deref.length by simpa using h1) as ⟨key, hkey⟩
    obtain rfl : key = kept.keys.val[indices.val[i.val].val] := by simpa using hkey
    simp only [h2.2.2.1, bind_tc_ok]
    split
    · exact (WP.spec_ok _).2 (.inr ⟨_, rfl, iff_of_false nofun fun c => by have := c _ hi'; simp_all⟩)
    · refine (WP.spec_ok _).2 (.inl ⟨rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact h j c
      · simp_all [Option.isSome_iff_ne_none]
  · rintro it it' e h
    unfold statement.held.with_matrices_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, iff_of_true rfl (by simpa using h)⟩
theorem addresses_spec : statement.held.addresses kept indices ⦃ v =>
    v.val.Nodup ↔ Set.InjOn (fun i => addr (pks.getD i [])) s ⦄ := by
  unfold statement.held.addresses statement.held.addresses_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.length ≤ k ∧ v.val.map (fun x => le 8 x.val) =
    ((s.sort (· ≤ ·)).take k).map fun i => List.ofFn (addr (pks.getD i []))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi' e ⟨h0, h⟩
    obtain ⟨e1, -, h1, h2⟩ := signer_at hk hi hs (j := i.val) hi'
    unfold statement.held.addresses_loop.body keys.Held.impl.keys keys.Key.address
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain rfl : x = indices.val[i.val] := hx
    step with Slice.index_usize_spec _ _ (show _ < kept.keys.deref.length by simpa using h1) as ⟨key, hkey⟩
    obtain rfl : key = kept.keys.val[indices.val[i.val].val] := by simpa using hkey
    step with address_spec _ _ h2.1 as ⟨y, hy⟩
    step as ⟨w, hw⟩
    have hl : i.val < (s.sort (· ≤ ·)).length := by rw [length_sort, ← count_eq hi]; exact hi'
    refine ⟨w, rfl, by simp [hw]; scalar_tac, ?_⟩
    rw [hw, List.map_append, h, List.take_succ_eq_append_getElem hl, List.map_append, List.map_singleton, List.map_singleton, hy,
      indexOf, List.getD_eq_getElem _ _ hl]
  · rintro it it' v e ⟨-, h⟩
    unfold statement.held.addresses_loop.body
    simp only [e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [← count_eq hi])] at h
    rw [← List.nodup_map_iff (f := fun x : U64 => le 8 x.val) fun x y c =>
      UScalar.eq_of_val_eq (le_inj (by have := x.hBounds; scalar_tac) (by have := y.hBounds; scalar_tac) c), h,
      List.nodup_map_iff_inj_on (sort_nodup _ _)]
    simp only [mem_sort, List.ofFn_inj]
    exact ⟨fun c x hx y hy => c x hx y hy, fun c x hx y hy => c hx hy⟩
theorem admit_spec {pin : pins.Pin} {dig : Bool} (hd : pin.digested = ok dig) (hR : Reads tx m s count text) :
    statement.held.admit tx pin kept indices m ⦃ out => match out with
      | .Ok _ => (¬ ∃ c ∈ count, c ≠ pks.length) ∧ (dig → Placed T pks s)
      | .Err e => (e = .Unsupported ∧ ∃ c ∈ count, c ≠ pks.length) ∨
        (e = .Address ∧ (¬ ∃ c ∈ count, c ≠ pks.length) ∧ ¬ (dig → Placed T pks s)) ⦄ := by
  unfold statement.held.admit keys.Held.impl.keys
  simp only [bind_tc_ok]
  have hl : (Slice.len kept.keys.deref).val = pks.length := by simp [hk.length_eq]
  step with hR.1 as ⟨o, ho⟩
  refine WP.spec_bind (Pₘ := fun b => b = true ↔ ¬ ∃ c ∈ count, c ≠ pks.length)
    (by subst ho; cases o <;> simp [UScalar.eq_equiv, hl]) fun b hb => ?_
  split
  swap
  · exact (WP.spec_ok _).2 (.inl ⟨rfl, not_not.1 fun c => ‹¬ _› (hb.2 c)⟩)
  have hb := hb.1 ‹_›
  step with listed_spec hk hi hs _ hl as ⟨c, hc⟩
  simp only [hc, if_true, hd, bind_tc_ok]
  split
  swap
  · exact (WP.spec_ok _).2 ⟨hb, fun c => absurd c ‹_›⟩
  step with addresses_spec hk hi hs as ⟨v, hv⟩
  step with apart_spec as ⟨d, hd'⟩
  split
  swap
  · exact (WP.spec_ok _).2 (.inr ⟨rfl, hb, fun c => ‹¬ d = true› (hd'.2 (hv.2 (c ‹_›).1))⟩)
  step with with_matrices_spec hk hi hs as ⟨f, hf⟩
  split
  · exact (WP.spec_ok _).2 ⟨hb, fun _ => ⟨hv.1 (hd'.1 ‹_›), hf.1 ‹_›⟩⟩
  · exact (WP.spec_ok _).2 (.inr ⟨rfl, hb, fun c => ‹¬ f = true› (hf.2 (c ‹_›).2)⟩)
end

omit X in
theorem hashed_new_spec (runner : run.Runner R) (r : R) {pin : pins.Pin} {dig : Bool} {S : Digested} (hp : PinIs pin dig S)
    (hS : S.s = #s) (hk : List.Forall₂ (IsKey T) pks kept.keys.val) (_hn : pks.length ≤ 1024) (hR : Reads tx m s count text)
    (hi : indices.val.map (·.val) = s.sort (· ≤ ·)) (hs : s ⊆ range pks.length) (w1 : Slice (Array U8 768#usize))
    (ct : Slice U8) {cb : ℕ} (hcb : primes.ct_bytes pin ⦃ x => x.val = cb ⦄) :
    statement.held.Hashed.new runner tx r pin kept indices m w1 ct ⦃ out =>
      let sized := w1.length = (match pin.form with | .Half => #s | .Whole => 0) ∧ ct.length = cb
      match out with
      | .Ok h => (¬ ∃ c ∈ count, c ≠ pks.length) ∧ (dig → Placed T pks s) ∧ sized ∧ HashedIs h pks text s w1
      | .Err .Unsupported => ∃ c ∈ count, c ≠ pks.length
      | .Err .Address => (¬ ∃ c ∈ count, c ≠ pks.length) ∧ ¬ (dig → Placed T pks s)
      | .Err (.Proof _) => (¬ ∃ c ∈ count, c ≠ pks.length) ∧ (dig → Placed T pks s) ∧ ¬ sized
      | .Err _ => False ⦄ := by
  have hc := count_eq hi
  have h1 := hp.slots
  have h10 := hp.small
  unfold statement.held.Hashed.new
  step as ⟨b, hb⟩
  rw [if_neg (by rw [hb, Slice.length]; omega)]
  step with hp.slots_spec indices.len (by simp [hS, hc]) as ⟨sl, hsl⟩
  step with one_shl pin.n (by have := hp.n; omega) as ⟨t, ht⟩
  rw [if_neg (by rw [hp.n] at ht; scalar_tac)]
  step with admit_spec hk hi hs hp.digested hR as ⟨o, ho⟩
  rcases o with u | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h
  simp only [branch_ok, form_half, bind_tc_ok]
  generalize hcl : (match pin.form with | .Half => #s | .Whole => 0) = c
  refine WP.spec_bind (Pₘ := fun x => x.val = c) (by rw [← hcl]; cases pin.form <;> simp [hc]) fun cl h2 => ?_
  have hcs : c ≤ #s := by rw [← hcl]; split <;> omega
  split
  · exact (WP.spec_ok _).2 ⟨ho.1, ho.2, fun c => by simp_all [UScalar.eq_equiv]⟩
  step with hcb as ⟨k, h3⟩
  split
  · exact (WP.spec_ok _).2 ⟨ho.1, ho.2, fun c => by simp_all [UScalar.eq_equiv]⟩
  have hw : w1.length = c := by simp_all [UScalar.eq_equiv]
  have hct : ct.length = cb := by simp_all [UScalar.eq_equiv]
  step with representatives_spec runner r tx m text kept indices fun i hi' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi'
    obtain ⟨e1, e2, h4, -⟩ := signer_at hk hi hs hj
    refine ⟨h4, hR.2 _ (e1 ▸ e2) fun c hc => ?_⟩
    have := mem_range.1 (hs e2)
    have : c = pks.length := by_contra fun x => ho.1 ⟨c, hc, x⟩
    omega as ⟨mu, hmu, hmu'⟩
  have hrep : ∀ j < #s, bytes mu.val[j]!.val = repOf pks text (indexOf s j) := fun j hj => by
    obtain ⟨e1, -, h4, h5⟩ := signer_at hk hi hs (hc ▸ hj)
    obtain ⟨key, h6, h7⟩ := hmu' j (hc ▸ hj)
    rw [Option.mem_def, List.getElem?_eq_getElem h4, Option.some.injEq] at h6
    rw [h7, ← h6, h5.1, e1, repOf]
  have hml : mu.val.length = #s := by rw [← hc]; exact hmu
  step with challenges_spec runner r mu.deref w1 (by simp only [Slice.length, Rust.deref_val] at *; omega) as ⟨ch, h8, h9⟩
  refine ⟨ho.1, ho.2, hw, hct, List.ext_getElem (by simp [hml]) fun j a _ => ?_, List.ext_getElem (by simpa using h8) fun j a a' => ?_⟩
  · have a : j < mu.val.length := by simpa using a
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hrep j (hml ▸ a), getElem!_pos mu.val j a]
  · have a : j < ch.val.length := by simpa using a
    have a' : j < w1.length := by simpa using a'
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← hrep j (by omega), ← getElem!_pos ch.val j a, h9 j a']
    simp

/-- The data S are those of the signers' keys, of the words mu and of the digest ct. -/
structure DataIs (T : Addr → Stream) (pks : List Bytes) (s : Finset ℕ) (mu : ℕ → Bytes) (ct : Bytes) (dig : Bool) (S : Digested) :
    Prop where
  count : S.s = #s
  rows : ∀ j < #s, S.A j = Aggregate.Built.expand (Fips204.pkDecode Fips204.ml65 (pks.getD (indexOf s j) [])).1
  last : ∀ j < #s, ∀ (k : Fin 6) (i : Fin 256), S.t j k i = Aggregate.Flat.transform
    (fun u => if h : u < 256 then 2 ^ 13 * (Fips204.pkDecode Fips204.ml65 (pks.getD (indexOf s j) [])).2[k.val][u] else 0) i
  mat : dig → ∀ h, ∀ j < #s, ∀ t, S.mat h j t = Aggregate.Streams.matrices Aggregate.Flat.Ring.source T
    (addr (pks.getD (indexOf s j) [])) (Aggregate.Flat.half h) 0 (.ofNat _ t)
  reps : ∀ j < #s, ∀ i : Fin 8, S.mu j i = (wordsOf (mu j)).getD i 0
  shown : dig → ct.length = 8 * Aggregate.Flat.digestWords S.rounded ∧ S.shown = Aggregate.Flat.coefficient S.rounded (wordsOf ct)
omit X in
attribute [local irreducible] Aggregate.Flat.Ring.read in
theorem matrices_eq {α : Addr} {M} (h : Aggregate.Flat.Ring.read (T α) = some M) :
    Aggregate.Streams.matrices Aggregate.Flat.Ring.source T α = M := congrArg (·.getD 0) h
omit X in
theorem ofNat_eq {t : ℕ} (h : t < 4096) : (Fin.ofNat _ t : Fin Aggregate.flatRing.n) = ⟨t, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
omit X in
theorem stIs_of {st : statement.held.Statement} {dig : Bool} {S : Digested} {mu : ℕ → Bytes} (hp : PinIs st.pin dig S)
    (hD : DataIs T pks s mu (bytes st.ct.val) dig S) (hk : List.Forall₂ (IsKey T) pks st.held.keys.val)
    (hi : st.indices.val.map (·.val) = s.sort (· ≤ ·)) (hs : s ⊆ range pks.length) (hd : dig → Placed T pks s)
    (hm : st.mu.val.map (fun a => bytes a.val) = (List.range #s).map mu) : StIs st dig S := by
  have hc := count_eq hi
  have hl : st.mu.val.length = #s := by simpa using congrArg List.length hm
  refine ⟨hp, hc.trans hD.count.symm, fun j hj => ?_, ⟨hl.trans hD.count.symm, fun j hj i => ?_⟩, fun d => ?_⟩
  · rw [hD.count] at hj
    obtain ⟨e1, e2, h1, h2⟩ := signer_at hk hi hs (hc ▸ hj)
    unfold statement.held.Statement.signer keys.Held.impl.keys
    simp only [bind_tc_ok]
    step with Slice.index_usize_spec _ _ (show j.val < st.indices.length from hj.trans_eq hc.symm) as ⟨x, hx⟩
    subst hx
    step with Slice.index_usize_spec _ _ (show _ < st.held.keys.deref.length by simpa using h1) as ⟨key, hkey⟩
    obtain rfl : key = st.held.keys.val[st.indices.val[j.val].val] := by simpa using hkey
    refine ⟨fun k m i hk hi hm => WP.spec_mono (h2.2.1 k m i hk hi hm) fun x hx => ?_, fun d h t hh ht => ?_⟩
    · rw [hx, hD.rows j hj, hD.last j hj]
    · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 ((hd d).2 _ e2)
      refine WP.spec_mono (h2.2.2.2 M hM h t hh ht) fun x hx => ?_
      rw [hx, hD.mat d _ j hj]
      rw [matrices_eq hM, ofNat_eq ht]
  · rw [hD.reps j (hl ▸ hj)]
    have := congrArg (·[j]?) hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range (hl ▸ hj), Option.map_some,
      Option.some.injEq] at this
    rw [this]
  · exact ⟨by simpa using (hD.shown d).1, (hD.shown d).2⟩
omit X in
theorem statement_new_eq (pin : pins.Pin) (b : Slice U8) (w1 : Slice (Array U8 768#usize)) (ct : Slice U8)
    (h : statement.held.Hashed) : statement.held.Statement.new pin kept b indices w1 ct h =
      ok ⟨pin, kept, b, indices, h.mu.deref, w1, h.challenges.deref, ct⟩ := rfl

omit X in
theorem put_representatives_spec (out : alloc.vec.Vec U64) (mu : Slice (Array U8 64#usize))
    (h : out.length + 8 * mu.length ≤ Usize.max) : statement.held.put_representatives out mu ⦃ r =>
      wds r.val = wds out.val ++ (mu.val.map fun a => bytes a.val).flatMap wordsOf ⦄ := by
  unfold statement.held.put_representatives statement.held.put_representatives_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.length = out.length + 8 * k ∧
    wds v.val = wds out.val ++ ((mu.val.take k).map fun a => bytes a.val).flatMap wordsOf) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h0, h1⟩
    have hi : i.val < mu.val.length := hi
    unfold statement.held.put_representatives_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hl : b.length = 64 := by simp [hb]
    step with put_words_spec v b (by omega) (by scalar_tac) as ⟨w, hw⟩
    refine ⟨w, rfl, ?_, ?_⟩
    · have := congrArg List.length hw
      simp [length_words, hl] at this ⊢; scalar_tac
    · rw [hw, h1, List.take_succ_eq_append_getElem hi, List.map_append, List.flatMap_append, hb, ha]; simp [-List.map_take]
  · rintro it it' v e ⟨-, h⟩
    unfold statement.held.put_representatives_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h⟩
omit X in
theorem put_clear_spec (out : alloc.vec.Vec U64) (ch : Slice (Array U8 48#usize)) (w1 : Slice (Array U8 768#usize))
    (hl : ch.length = w1.length) (h : out.length + 102 * w1.length ≤ Usize.max) : statement.held.put_clear out ch w1 ⦃ r =>
      wds r.val = wds out.val ++ (List.range w1.length).flatMap fun j =>
        wordsOf (bytes ch.val[j]!.val) ++ wordsOf (bytes w1.val[j]!.val) ⦄ := by
  unfold statement.held.put_clear statement.held.put_clear_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.length = out.length + 102 * k ∧ wds v.val = wds out.val ++
    (List.range k).flatMap fun j => wordsOf (bytes ch.val[j]!.val) ++ wordsOf (bytes w1.val[j]!.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h0, h1⟩
    have hi : i.val < w1.val.length := hi
    have hi' : i.val < ch.val.length := by scalar_tac
    unfold statement.held.put_clear_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have h2 : b.length = 48 := by simp [hb]
    step with put_words_spec v b (by omega) (by scalar_tac) as ⟨w, hw⟩
    have h3 : w.length = v.length + 6 := by simpa [length_words, h2] using congrArg List.length hw
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    have h4 : b'.length = 768 := by simp [hb']
    step with put_words_spec w b' (by omega) (by scalar_tac) as ⟨w', hw'⟩
    have h5 : w'.length = w.length + 96 := by simpa [length_words, h4] using congrArg List.length hw'
    refine ⟨w', rfl, by omega, ?_⟩
    rw [hw', hw, h1, List.range_succ, hb, ha, hb', ha']; simp [hi, hi']
  · rintro it it' v e ⟨-, h⟩
    unfold statement.held.put_clear_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Flat203.Code
