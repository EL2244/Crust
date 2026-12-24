import Refine.Frazil.Proof.Honest.Base
/-! # Forms on a family -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Polynomial
open seed_engine.keys (Keys)
open seed_engine.family (Family)
open Common (Bytes)
variable {F : Family} {all : Keys} {k : ℕ → Keys}

theorem family_nodup (ok : Kin.Ok F) : (nats F.sets.val).Nodup := ok.rising.1.imp Nat.ne_of_lt
theorem held_sets (h : DealtOn F all k) {j : ℕ} (hj : j < F.n.val) : nats (k j).sets.val = (nats F.sets.val).filter (!·.testBit j) := by
  obtain ⟨fit, -, me, -⟩ := h.held j hj
  rw [fit.sets, me]; rfl
theorem key_on (ok : Kin.Ok F) (h : DealtOn F all k) (title : Bytes) {j a : ℕ} (hj : j < F.n.val) (ha : a < (k j).sets.val.length) :
    pieceKey (k j) title a = keyOfSet all title (nats (k j).sets.val)[a]! := by
  obtain ⟨fit, nm, -, sub⟩ := h.held j hj
  have h1 : a < (nats (k j).sets.val).length := by simpa [nats] using ha
  have h2 : a < (keyList (k j).seeds).length := by simpa [keyList, fit.seeds] using ha
  have m : ((nats (k j).sets.val)[a], (keyList (k j).seeds)[a]) ∈ (nats all.sets.val).zip (keyList all.seeds) :=
    sub (by rw [← List.getElem_zip (h := by simp only [List.length_zip]; omega)]; exact List.getElem_mem _)
  obtain ⟨b, hb, e⟩ := List.getElem_of_mem m
  rw [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, lt_min_iff] at hb
  rw [keyOfSet, getElem!_pos _ a h1, ← e.1, List.Nodup.idxOf_getElem (h.sets ▸ family_nodup ok), pieceKey, pieceKey, nm,
    getElem!_pos (nats (k j).sets.val) a h1, getElem!_pos (keyList (k j).seeds) a h2, getElem!_pos (nats all.sets.val) b hb.1,
    getElem!_pos (keyList all.seeds) b hb.2, e.1, e.2]
/-- The set V_S of a member V. -/
def signedOf (F : Family) (V : ℕ) : ℕ := (nats F.signed.val)[(nats F.sets.val).idxOf V]!
theorem zip_signed (ok : Kin.Ok F) (ne : F.signers.val ≠ 0) :
    (nats F.sets.val).zip (nats F.signed.val) = (nats F.sets.val).map fun V => (V, signedOf F V) := by
  have l : (nats F.signed.val).length = (nats F.sets.val).length := by rw [nats_length, nats_length, ok.signed, if_neg ne]
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  have hi : i < (nats F.sets.val).length := by simpa using h2
  rw [List.getElem_zip, List.getElem_map, signedOf, List.Nodup.idxOf_getElem (family_nodup ok), getElem!_pos _ i (by omega)]
theorem signed_on (ok : Kin.Ok F) (ne : F.signers.val ≠ 0) (h : DealtOn F all k) (aes title) {j a : ℕ} (hj : j < F.n.val)
    (ha : a < (k j).sets.val.length) : Source.signed ⟨aes, k j, title⟩ a = signedOf F (Source.set ⟨aes, k j, title⟩ a) := by
  obtain ⟨fit, -, me, -⟩ := h.held j hj
  have e : nats (k j).tag.signed.val = (nats (k j).sets.val).map (signedOf F) := by
    rw [fit.tag.2.2.2, held_sets h hj, me]
    simp only [Option.elim_some, zip_signed ok ne, List.filter_map, List.map_map]
    rfl
  have h1 : a < (nats (k j).sets.val).length := by simpa [nats] using ha
  have l := congrArg List.length e
  rw [nats_length, List.length_map] at l
  rw [Source.signed, if_neg (fun c => by dsimp only at c; rw [c, List.length_nil] at l; omega), Source.set]
  dsimp only
  rw [e, getElem!_pos _ a (by simpa using h1), List.getElem_map, getElem!_pos _ a h1]

variable {R : Type} [CommRing R] (aes : Cipher) (title : Bytes) (φ : Bytes → R) (owner : ℕ)
theorem total_on (ok : Kin.Ok F) (h : DealtOn F all k) : Source.total ⟨aes, all, title⟩ owner (φ <| pieceKey all title ·) =
    ∑ U ∈ (nats F.sets.val).toFinset.filter (· &&& owner = 0), φ (keyOfSet all title U) := by
  have nd : (nats all.sets.val).Nodup := h.sets ▸ family_nodup ok
  rw [← h.sets, ← sum_places nd, Source.total, Source.giving, nats_length]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a < (nats all.sets.val).length := by simpa [nats] using Finset.mem_range.1 (Finset.mem_filter.1 ha).1
  rw [keyOfSet, getElem!_pos _ a ha', List.Nodup.idxOf_getElem nd]
theorem sum_on (ok : Kin.Ok F) (h : DealtOn F all k) {j : ℕ} (hj : j < F.n.val) (w : ℕ → R) :
    ∑ a ∈ Source.giving ⟨aes, k j, title⟩ owner, φ (pieceKey (k j) title a) * w (Source.set ⟨aes, k j, title⟩ a) =
    ∑ U ∈ (nats F.sets.val).toFinset.filter (fun U => U &&& owner = 0 ∧ U.testBit j = false), φ (keyOfSet all title U) * w U := by
  have e : (nats (k j).sets.val).toFinset.filter (· &&& owner = 0) =
      (nats F.sets.val).toFinset.filter (fun U => U &&& owner = 0 ∧ U.testBit j = false) := by
    ext U; simp only [held_sets h hj, Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.not_eq_true']; tauto
  rw [← e, ← sum_places (held_sets h hj ▸ (family_nodup ok).filter _) _ fun U => φ (keyOfSet all title U) * w U, Source.giving, nats_length]
  exact Finset.sum_congr rfl fun a ha => by rw [key_on ok h title hj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)]; rfl
/-- A sum of pieces under the weights of sets w U of at most d members, which hold the members of U in S. -/
theorem shares_on (ok : Kin.Ok F) (h : DealtOn F all k) {π : ℕ → R} {z : R} (hx : Apart π z F.n.val) {S d : ℕ} (hS : S < 2 ^ F.n.val)
    (w : ℕ → ℕ) (hw : ∀ U ∈ nats F.sets.val, w U < 2 ^ F.n.val ∧ (members (w U)).card ≤ d ∧ members U ∩ members S ⊆ members (w U)) :
    Shares π z d S (fun j => ∑ a ∈ Source.giving ⟨aes, k j, title⟩ owner,
      φ (pieceKey (k j) title a) * phi π z (w (Source.set ⟨aes, k j, title⟩ a)) j) (Source.total ⟨aes, all, title⟩ owner (φ <| pieceKey all title ·)) := by
  rw [total_on aes title φ owner ok h]
  refine (Shares.sum _ (f := fun U j => φ (keyOfSet all title U) * phi π z (w U) j) fun U hU => ?_).congr (fun j hj => ?_) rfl
  · have hU := hw U (List.mem_toFinset.1 (Finset.mem_filter.1 hU).1)
    have : Shares π z d S (fun j => phi π z (w U) j) 1 :=
      ⟨SeedEngine.Interp.zeros π z (members (w U)), (SeedEngine.Interp.natDegree_zeros ..).trans hU.2.1,
        by rw [SeedEngine.Interp.eval_zeros, SeedEngine.Interp.prod_self _ _ _ fun u hu => (hx u (member_lt hU.1 hu)).1],
        fun j _ => SeedEngine.Interp.eval_zeros ..⟩
    simpa using this.mul_left (φ (keyOfSet all title U))
  · rw [sum_on aes title φ owner ok h (member_lt hS hj) (fun U => phi π z (w U) j), ← Finset.filter_filter, Finset.sum_filter (s := Finset.filter _ _)]
    refine Finset.sum_congr rfl fun U hU => ?_
    cases c : U.testBit j
    · simp
    · have m := (hw U (List.mem_toFinset.1 (Finset.mem_filter.1 hU).1)).2.2
        (Finset.mem_inter.2 ⟨mem_members.2 ⟨(mem_members.1 hj).1, c⟩, hj⟩)
      have : phi π z (w U) j = 0 := Finset.prod_eq_zero m (by rw [sub_self, zero_mul])
      simp [this]

theorem formsOn_holds : FormsOn := by
  intro R _ π z aes F all k title φ owner ok h hx total
  refine ⟨(shares_on aes title φ owner ok h hx (Nat.sub_lt (Nat.two_pow_pos _) one_pos) id fun U hU =>
    ⟨(ok.rising.2 U hU).1, (ok.rising.2 U hU).2, Finset.inter_subset_left⟩).congr (fun j hj => ?_) rfl, fun l hl e => ?_, fun ne lt hs => ?_⟩
  · rw [Source.form, show Source.me ⟨aes, k j, title⟩ = j from (h.held j (members_all hj)).2.2.1]; rfl
  · subst e
    have := sum_on aes title φ (2 ^ l) ok h hl fun _ => 1
    simp only [mul_one] at this
    show Source.total _ _ _ = Source.total _ _ _
    rw [total_on aes title φ _ ok h, Source.total, this]
    exact Finset.sum_congr (Finset.filter_congr fun U _ => by rw [avoid, and_self]) fun _ _ => rfl
  · have m : ∀ U ∈ nats F.sets.val, (U, signedOf F U) ∈ (nats F.sets.val).zip (nats F.signed.val) := fun U hU => by
      rw [zip_signed ok ne]; exact List.mem_map_of_mem hU
    refine (shares_on aes title φ owner ok h hx lt (signedOf F) fun U hU =>
      ⟨ok.below _ (List.of_mem_zip (m U hU)).2, hs _ (m U hU)⟩).congr (fun j hj => ?_) rfl
    have hj := member_lt lt hj
    rw [Source.signersForm, show Source.me ⟨aes, k j, title⟩ = j from (h.held j hj).2.2.1]
    exact Finset.sum_congr rfl fun a ha => by rw [signed_on ok ne h aes title hj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)]

end Refine.Frazil.Honest
