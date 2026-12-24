import Refine.Chain.Proof.Real
import Refine.Chain.Witness.Vectors.Check
import Refine.Chain.Witness.Vectors.Statement
/-! # From facts on bytes to the model's tests, and from these to the replies of the code -/
namespace Refine.Chain.Witness.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_core Refine.Chain
open Fips204 (Bytes real part ml65)
open _root_.Consensus (Suite Header Term Cert Subject Signs Passes ascii be digest length_be)

attribute [local instance] realExt

/-- The suite of the code. -/
noncomputable abbrev S : Suite := screened _root_.Consensus.deterministic
theorem hA : Agrees S := (real_primitives _).1
theorem more_used : Fips204.Bound.least.Le Refine.Mldsa.used := by unfold Fips204.Bound.Le; decide

theorem hex_length (n N : ℕ) : (Fips204.Witness.hex n N).length = n := by
  simp [Fips204.Witness.hex, Fips204.integerToBytes]
theorem hash_val (l : String) (x : Bytes) : (S.hash (ascii l) x).1 = labelled l x := List.Vector.toList_ofFn _
theorem verify_of {pk M sig : Bytes} {v : Bool} (h : Fips204.Witness.verifies ml65 pk M sig [] v = true)
    (f : v = true → Mldsa.Filled ml65 pk) :
    S.verify pk (0 :: 0 :: M) sig = v := by
  have e := (Fips204.monotone ml65 real pk M sig [] []).2.2.1 _ _ more_used _
    (Fips204.Witness.verifies_spec (.inr (.inl rfl)) h)
  beta_reduce at e
  cases v <;> simp [screened, _root_.Consensus.standard, _root_.Consensus.unformat, e, f]

/-- The keys of the vectors pass the test on listed keys. -/
theorem filled : (Mldsa.Filled ml65 keyA0 ∧ Mldsa.Filled ml65 keyA1 ∧ Mldsa.Filled ml65 keyA2 ∧ Mldsa.Filled ml65 keyA3) ∧
    Mldsa.Filled ml65 keyB2 ∧ Mldsa.Filled ml65 keyB3 ∧ Mldsa.Filled ml65 keyB4 ∧ Mldsa.Filled ml65 keyB5 := by
  simp only [Mldsa.filled_iff]; decide +kernel

/-! ## Headers, terms and lists -/

/-- The header H has the height n, the domain d, the next committee k and the digest g. -/
structure Is (H : Header) (n : _root_.Consensus.U64) (d k g : Bytes) : Prop where
  height : H.height = n
  domain : H.domain.1 = d
  next : H.next.1 = k
  digest : (digest S H).1 = g
theorem is_of {H : Header} {x d k g : Bytes} {n : _root_.Consensus.U64} (e : H.input = x) (e1 : x.take 8 = be 8 n)
    (e2 : part x 56 48 = d) (e3 : part x 104 48 = k) (e4 : labelled "simplex-lists/header" x = g) : Is H n d k g := by
  subst e e2 e3 e4
  have l1 := H.parent.2
  have l2 := H.domain.2
  have a : H.input = be 8 H.height ++ (H.parent.1 ++ H.domain.1 ++ H.next.1 ++ H.body.1) := by simp [Header.input]
  have b : H.input = be 8 H.height ++ H.parent.1 ++ (H.domain.1 ++ (H.next.1 ++ H.body.1)) := by simp [Header.input]
  have c : H.input = be 8 H.height ++ H.parent.1 ++ H.domain.1 ++ (H.next.1 ++ H.body.1) := by simp [Header.input]
  refine ⟨Fin.ext (_root_.Consensus.be_inj 8 _ _ H.height.2 n.2 ?_), ?_, ?_, hash_val ..⟩
  · rw [← e1, a, List.take_left' (length_be ..)]
  · rw [b, part, List.drop_left' (by simp only [List.length_append, length_be, l1]), List.take_left' l2]
  · rw [c, part, List.drop_left' (by simp only [List.length_append, length_be, l1, l2]), List.take_left' H.next.2]

/-- The term T has the domain d and four members with these keys. -/
def Seats (T : Term) (d : Bytes) (keys : List Bytes) : Prop :=
  (T.domain S).1 = d ∧ T.seats.map (·.key) = keys ∧ T.size = 4

variable {T : Term} {H : Header} {n : _root_.Consensus.U64} {d k g dom l : Bytes} {keys : List Bytes} {s : Subject}
  {count : ℕ} {c : Cert}

theorem Seats.signs (h : Seats T dom keys) {j : ℕ} {key sig : Bytes} {v : Bool} (hk : keys[j]? = some key)
    (e : Fips204.Witness.verifies ml65 key (signed dom j s) sig [] v = true)
    (f : v = true → Mldsa.Filled ml65 key := by simp [filled]) : Signs S T j s sig ↔ v = true := by
  rw [← h.2.1, List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨m, hm, rfl⟩ := hk
  rw [← verify_of e f, ← h.1]
  exact ⟨fun ⟨m', hm', y⟩ => by cases hm.symm.trans hm'; exact y, fun y => ⟨m, hm, y⟩⟩

theorem listed (c : Cert) (m : Fin 256) (hb : bitmap 4 (c.map (·.1)) = [m]) (hp : (c.map (·.1)).Pairwise (· < ·))
    (h4 : ∀ i ∈ c.map (·.1), i < 4) (hx : ∀ s ∈ c.map (·.2), s.length = 3309) :
    Listed 4 c.length (listOf m (c.map (·.2))) c :=
  ⟨by omega, rfl, List.pairwise_map.1 hp, fun x h => ⟨h4 _ (List.mem_map_of_mem h), hx _ (List.mem_map_of_mem h)⟩, by
    rw [encodeList, hb, List.flatMap_def]; rfl⟩
/-- Some list of count signatures on s stands in the bytes l and passes in T. -/
def Good (T : Term) (count : ℕ) (s : Subject) (l : Bytes) : Prop := ∃ c, Listed 4 count l c ∧ Passes S T s c
theorem good (h : Listed 4 count l c) (e : ∀ x ∈ c, Signs S T x.1 s x.2) : Good T count s l := ⟨c, h, h.2.2.1, e⟩
theorem bad (h : Listed 4 count l c) {x} (hx : x ∈ c) (e : ¬ Signs S T x.1 s x.2) : ¬ Good T count s l :=
  fun ⟨_, h', p⟩ => e (p.2 x (listed_unique h h' ▸ hx))

theorem same_domain (hT : Seats T dom keys) (hH : Is H n d k g) : H.domain = T.domain S ↔ d = dom := by
  rw [← hT.1, ← hH.domain]; exact Subtype.ext_iff
theorem finalizes_iff (hT : Seats T dom keys) (hH : Is H n d k g) (v u : _root_.Consensus.U64) :
    Finalizes S 10 T H v u l ↔ d = dom ∧ Good T 3 (.finalize ⟨.ofNat _ (n / 10), v, u, g⟩) l := by
  rw [Finalizes, same_domain hT hH, hT.2.2, hH.height, hH.digest]; rfl
theorem attests_iff (hT : Seats T dom keys) (hH : Is H n d k g) :
    Attests S T H count l ↔ 1 < count ∧ count ≤ 3 ∧ d = dom ∧ Good T count (.attest n g) l := by
  rw [Attests, same_domain hT hH, hT.2.2, hH.height, hH.digest]; rfl
theorem turn_iff (hH : Is H n d k g) : H.IsTurn ↔ k ≠ List.replicate 48 0 := by
  rw [← hH.next]; exact not_congr Subtype.ext_iff

/-- The bytes x encode a committee that the header H seats. -/
def Names (H : Header) (x : Bytes) : Prop := ∃ K : _root_.Consensus.Committee, K.input = x ∧ Term.Fits S ⟨H, K⟩
theorem not_names (hH : Is H n d k g) {x : Bytes} (e : labelled "simplex-lists/committee" x ≠ k) : ¬ Names H x := by
  rintro ⟨K, rfl, h⟩
  exact e ((hash_val ..).symm.trans ((congrArg Subtype.val h.2.1).symm.trans hH.next))
/-- Four members with distinct identities, whose encoding hashes to the next committee of H. -/
theorem names (hH : Is H n d k g) (hk : k ≠ List.replicate 48 0) {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ x : Bytes}
    (e : x = [0, 4] ++ i₀ ++ k₀ ++ i₁ ++ k₁ ++ i₂ ++ k₂ ++ i₃ ++ k₃) (hx : labelled "simplex-lists/committee" x = k)
    (li : ∀ i ∈ [i₀, i₁, i₂, i₃], i.length = 48) (lk : ∀ y ∈ [k₀, k₁, k₂, k₃], y.length = 1952)
    (nd : [i₀, i₁, i₂, i₃].Nodup) :
    Names H x ∧ ∀ K : _root_.Consensus.Committee, K.input = x → Term.Fits S ⟨H, K⟩ → Seats ⟨H, K⟩ g [k₀, k₁, k₂, k₃] := by
  let K : _root_.Consensus.Committee := [⟨⟨i₀, li _ (by simp)⟩, k₀⟩, ⟨⟨i₁, li _ (by simp)⟩, k₁⟩, ⟨⟨i₂, li _ (by simp)⟩, k₂⟩,
    ⟨⟨i₃, li _ (by simp)⟩, k₃⟩]
  have hK : K.input = x := by
    simp only [e, K, _root_.Consensus.Committee.input, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
    exact congrArg (· ++ _) (show be 2 4 = [0, 4] from rfl)
  have keys : ∀ m ∈ K, m.key.length = 1952 := fun m hm => lk _ (List.mem_map_of_mem (f := (·.key)) hm)
  refine ⟨⟨K, hK, (turn_iff hH).2 hk, Subtype.ext ?_, by show 1 ≤ 4; omega, by show 4 ≤ 1024; omega,
    List.Nodup.of_map Subtype.val nd, keys⟩, fun K' hK' fit => ?_⟩
  · exact hH.next.trans (hx.symm.trans (hK ▸ (hash_val ..).symm))
  · obtain rfl : K' = K := _root_.Consensus.Committee.input_inj fit.2.2.2.2.2 keys fit.2.2.2.1 (by show 4 ≤ 1024; omega)
      (hK'.trans hK.symm)
    exact ⟨hH.digest, rfl, rfl⟩

/-! ## The calls on bytes -/

theorem slice_ok (x : Bytes) (h : x.length ≤ 10000) : ∃ s, slice x = ok s ∧ Rust.bytes s.val = x := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (Rust.vec_spec x (by have := Rust.usize_big; omega))
  exact ⟨v.deref, by simp only [slice, e, bind_tc_ok], by rw [Rust.deref_val, hv]⟩
theorem read_ok (x : Bytes) (h : x.length = 200) : ∃ y, read x = ok y ∧ (toHeader y).input = x := by
  obtain ⟨s, es, rfl⟩ := slice_ok x (by omega)
  obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (header_decode_spec s)
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 (by simpa using h))
  exact ⟨y, by simp only [read, es, e, bind_tc_ok], h2 y rfl⟩

variable {a : client.Client} {top : ℕ} {x K : Bytes} {y : header.Header}

theorem start_some (hy : read x = ok y) (hK : K.length ≤ 10000) (h : Names (toHeader y) K) : ∃ a, start x K = ok (some a) ∧
    ∃ K' : _root_.Consensus.Committee, K'.input = K ∧ InTerm S a 10 ⟨toHeader y, K'⟩ y.height.val := by
  obtain ⟨s, es, rfl⟩ := slice_ok K hK
  obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (client_start_spec hA 10#u64 y s)
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨by decide, h⟩)
  exact ⟨a, by simp only [start, hy, es, e, bind_tc_ok], h2 a rfl⟩
theorem start_none (hy : read x = ok y) (hK : K.length ≤ 10000) (h : ¬ Names (toHeader y) K) : start x K = ok none := by
  obtain ⟨s, es, rfl⟩ := slice_ok K hK
  obtain ⟨r, e, h1, -⟩ := spec_imp_exists (client_start_spec hA 10#u64 y s)
  cases r with
  | none => simp only [start, hy, es, e, bind_tc_ok]
  | some a => exact absurd (h1.1 rfl).2 h

theorem finalized_eq (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (v u : U64) (b : Bool)
    (h : b = true ↔ Finalizes S 10 T (toHeader y) (num v) (num u) l) : finalized a x v u l = ok b := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨r, e, hr⟩ := spec_imp_exists (finalized_spec hA a 10 T top y v u s ha)
  simp only [finalized, hy, es, e, bind_tc_ok, Bool.eq_iff_iff.2 (hr.trans h.symm)]
theorem attested_eq (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (m : Usize) (b : Bool)
    (h : b = true ↔ Attests S T (toHeader y) m.val l) : attested a x m l = ok b := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨r, e, hr⟩ := spec_imp_exists (attested_spec hA a 10 T top y m s ha)
  simp only [attested, hy, es, e, bind_tc_ok, Bool.eq_iff_iff.2 (hr.trans h.symm)]

theorem step_true (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (v u : U64)
    (h : Finalizes S 10 T (toHeader y) (num v) (num u) l ∧ top < y.height.val ∧ ¬ (toHeader y).IsTurn) :
    ∃ b, step a x v u l = ok (true, b) ∧ InTerm S b 10 T y.height.val := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨⟨r, b⟩, e, h1, h2⟩ := spec_imp_exists (step_spec hA a 10 T top y v u s ha)
  obtain rfl : r = true := h1.2 h
  exact ⟨b, by simp only [step, hy, es, e, bind_tc_ok], h2⟩
theorem step_stays (ha : InTerm S a 10 T top) (v u : U64) (s : Slice U8) :
    client.Client.step a y v u s ⦃ r => r.1 = false → r.2 = a ⦄ := by
  unfold client.Client.step
  refine spec_bind (finalized_spec hA a 10 T top y v u s ha) fun b _ => ?_
  split
  · exact spec_mono (climb_spec a y) fun r hr e => by rw [hr.2, e]; rfl
  · exact (spec_ok _).2 fun _ => rfl
theorem step_false (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (v u : U64)
    (h : ¬ (Finalizes S 10 T (toHeader y) (num v) (num u) l ∧ top < y.height.val ∧ ¬ (toHeader y).IsTurn)) :
    step a x v u l = ok (false, a) := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨⟨r, b⟩, e, h1, -⟩ := spec_imp_exists (step_spec hA a 10 T top y v u s ha)
  obtain rfl : r = false := Bool.eq_false_iff.2 fun z => h (h1.1 z)
  have z := step_stays (y := y) ha v u s
  rw [e, spec_ok] at z
  obtain rfl : b = a := z rfl
  simp only [step, hy, es, e, bind_tc_ok]

theorem told_true (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (m : Usize)
    (h : Attests S T (toHeader y) m.val l ∧ top < y.height.val ∧ ¬ (toHeader y).IsTurn) :
    ∃ b, stepAttested a x m l = ok (true, b) ∧ InTerm S b 10 T y.height.val := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨⟨r, b⟩, e, h1, h2⟩ := spec_imp_exists (step_attested_spec hA a 10 T top y m s ha)
  obtain rfl : r = true := h1.2 h
  exact ⟨b, by simp only [stepAttested, hy, es, e, bind_tc_ok], h2⟩
theorem told_stays (ha : InTerm S a 10 T top) (m : Usize) (s : Slice U8) :
    client.Client.step_attested a y m s ⦃ r => r.1 = false → r.2 = a ⦄ := by
  unfold client.Client.step_attested
  refine spec_bind (attested_spec hA a 10 T top y m s ha) fun b _ => ?_
  split
  · exact spec_mono (climb_spec a y) fun r hr e => by rw [hr.2, e]; rfl
  · exact (spec_ok _).2 fun _ => rfl
theorem told_false (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (m : Usize)
    (h : ¬ (Attests S T (toHeader y) m.val l ∧ top < y.height.val ∧ ¬ (toHeader y).IsTurn)) :
    stepAttested a x m l = ok (false, a) := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨⟨r, b⟩, e, h1, -⟩ := spec_imp_exists (step_attested_spec hA a 10 T top y m s ha)
  obtain rfl : r = false := Bool.eq_false_iff.2 fun z => h (h1.1 z)
  have z := told_stays (y := y) ha m s
  rw [e, spec_ok] at z
  obtain rfl : b = a := z rfl
  simp only [stepAttested, hy, es, e, bind_tc_ok]

theorem accuses_eq (ha : InTerm S a 10 T top) (j : Usize) (v : U64) {sig sig' : Bytes} (h1 : sig.length ≤ 10000)
    (h2 : sig'.length ≤ 10000) (b : Bool)
    (h : b = true ↔ _root_.Consensus.Evidence S T j.val (.nullify 0 (num v)) sig vote9 sig') : accuses a j v sig sig' = ok b := by
  have big := Rust.usize_big
  have l9 : digest9.length = 48 := hex_length ..
  obtain ⟨s, es, rfl⟩ := slice_ok sig h1
  obtain ⟨t, et, rfl⟩ := slice_ok sig' h2
  obtain ⟨p, ep, hp⟩ := spec_imp_exists (Rust.vec_spec digest9 (by omega))
  have lp : p.val.length = 48 := by rw [← Rust.bytes_length, hp, l9]
  obtain ⟨r, e, -, hr⟩ := spec_imp_exists (evidence_check_spec hA a.committee a.domain j (.Nullify 0#u64 v)
    (.Finalize ⟨0#u64, 12#u64, 11#u64, p⟩) s t (by show 0 + 90 ≤ _; omega) (by show p.val.length + 90 ≤ _; omega))
  replace hr := hr T ha.2.2.2.2.1 ha.2.2.2.1
  rw [show toSubject (.Finalize ⟨0#u64, 12#u64, 11#u64, p⟩) = vote9 by rw [vote9, ← hp]; rfl] at hr
  simp only [accuses, es, et, ep, e, bind_tc_ok, Bool.eq_iff_iff.2 (hr.trans h.symm)]

theorem repeats_false (ha : InTerm S a 10 T top) (j : Usize) {sig : Bytes} (h1 : sig.length ≤ 10000) :
    repeats a j sig = ok false := by
  have big := Rust.usize_big
  have l9 : digest9.length = 48 := hex_length ..
  obtain ⟨s, es, rfl⟩ := slice_ok sig h1
  obtain ⟨p, ep, hp⟩ := spec_imp_exists (Rust.vec_spec digest9 (by omega))
  have lp : p.val.length = 48 := by rw [← Rust.bytes_length, hp, l9]
  obtain ⟨r, e, hr, -⟩ := spec_imp_exists (evidence_check_spec hA a.committee a.domain j (.Finalize ⟨0#u64, 12#u64, 11#u64, p⟩)
    (.Finalize ⟨0#u64, 12#u64, 11#u64, p⟩) s s (by show p.val.length + 90 ≤ _; omega) (by show p.val.length + 90 ≤ _; omega))
  obtain rfl : r = false := Bool.eq_false_iff.2 fun z => let ⟨⟨_, c⟩, _⟩ := hr.1 z; c.2.2.2 rfl
  simp only [repeats, es, ep, e, bind_tc_ok]

theorem turn_true (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (hK : K.length ≤ 10000)
    (h : Attests S T (toHeader y) (_root_.Consensus.quorum T.size) l ∧ Names (toHeader y) K) :
    ∃ b, turn a x l K = ok (true, b) ∧
      ∃ K' : _root_.Consensus.Committee, K'.input = K ∧ InTerm S b 10 ⟨toHeader y, K'⟩ y.height.val := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨t, et, rfl⟩ := slice_ok K hK
  obtain ⟨⟨r, b⟩, e, h1, h2, -⟩ := spec_imp_exists (turn_spec hA a 10 T top y s t ha)
  obtain rfl : r = true := h1.2 h
  exact ⟨b, by simp only [turn, hy, es, et, e, bind_tc_ok], h2 rfl⟩
theorem turn_false (ha : InTerm S a 10 T top) (hy : read x = ok y) (hl : l.length ≤ 10000) (hK : K.length ≤ 10000)
    (h : ¬ (Attests S T (toHeader y) (_root_.Consensus.quorum T.size) l ∧ Names (toHeader y) K)) :
    turn a x l K = ok (false, a) := by
  obtain ⟨s, es, rfl⟩ := slice_ok l hl
  obtain ⟨t, et, rfl⟩ := slice_ok K hK
  obtain ⟨⟨r, b⟩, e, h1, -, h3⟩ := spec_imp_exists (turn_spec hA a 10 T top y s t ha)
  obtain rfl : r = false := Bool.eq_false_iff.2 fun z => h (h1.1 z)
  obtain rfl : b = a := h3 rfl
  simp only [turn, hy, es, et, e, bind_tc_ok]

end Refine.Chain.Witness.Vectors
