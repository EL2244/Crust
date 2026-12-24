import Refine.SeedEngineFirm.Proof.Message.Toward
/-! # The vectors of a round, in order -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r : ℕ} {l : Load} {α : Type}

/-- The places of round r that are not packed. -/
def unpacked (P : Plan) (r : ℕ) : List ℕ := (places P r).filter fun p => (step P p).packed = none
/-- Each word bears the count of the words before it. -/
def Numbered (out : List Load) : Prop := ∀ i (h : i < out.length), ∀ a ∈ out[i].word, a = ((out.take i).filter (·.word.isSome)).length

theorem single_word {p w a : ℕ} (h : a ∈ (single P p w).word) : a = w := by
  unfold single at h
  dsimp only at h
  split_ifs at h <;> cases h <;> rfl
theorem fold_split (L : List ℕ) (init : List Load) (h : Numbered init) : ∃ S, L.foldl (init := init) (fun out p =>
    out ++ [single P p (out.filter (·.word.isSome)).length]) = init ++ S ∧ List.Forall₂ (fun l p => ∃ w, l = single P p w) S L ∧
      Numbered (init ++ S) := by
  induction L generalizing init with
  | nil => exact ⟨[], by simp, .nil, by simpa using h⟩
  | cons p L ih =>
    obtain ⟨S, e, f, n⟩ := ih (init ++ [single P p (init.filter (·.word.isSome)).length]) fun i hi a ha => by
      by_cases c : i < init.length
      · rw [List.getElem_append_left c] at ha
        rw [List.take_append_of_le_length c.le]
        exact h i c a ha
      · obtain rfl : i = init.length := by simp at hi; omega
        rw [List.take_left' rfl]
        exact single_word (by simpa using ha)
    exact ⟨_ :: S, by rw [List.foldl_cons, e, List.append_assoc]; rfl, .cons ⟨_, rfl⟩ f, by simpa using n⟩
theorem bundles_word (hl : l ∈ bundles P r) : l.word.isSome = P.run := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
  cases P.run <;> rfl
theorem loads_split (P : Plan) (r : ℕ) : ∃ S, loads P r = bundles P r ++ S ∧
    List.Forall₂ (fun l p => ∃ w, l = single P p w) S (unpacked P r) ∧ Numbered (loads P r) := by
  obtain ⟨S, e, f, n⟩ := fold_split (P := P) (unpacked P r) (bundles P r) fun i hi a ha => by
    have run : P.run = true := by rw [← bundles_word (List.getElem_mem hi), Option.mem_def.1 ha]; rfl
    rw [List.filter_eq_self.2 fun l hl => (bundles_word (List.mem_of_mem_take hl)).trans run, List.length_take, min_eq_left hi.le]
    simpa [bundles, run, eq_comm] using ha
  exact ⟨S, e, f, by rw [loads]; exact e ▸ n⟩

/-- The word of vector i. -/
theorem worded_at (h1 : 1 ≤ r) {i a : ℕ} (hi : i < (loads P r).length) (e : (loads P r)[i]!.word = some a) : let l := (loads P r)[i]!
    a < (worded P r).length ∧ (worded P r)[a]! = askFor l.ring l.count l.slots := by
  obtain ⟨-, -, -, n⟩ := loads_split P r
  rw [getElem!_pos _ i hi] at e ⊢
  have ea := n i hi a e
  have : (loads P r).filter (·.word.isSome) = ((loads P r).take i).filter (·.word.isSome) ++ (loads P r)[i] ::
      ((loads P r).drop (i + 1)).filter (·.word.isSome) := by
    conv_lhs => rw [← List.take_append_drop i (loads P r), List.drop_eq_getElem_cons hi]
    rw [List.filter_append, List.filter_cons_of_pos (by simp [e])]
  rw [worded, if_neg (by omega), this, ea]
  simp

theorem bundleOn_places {ring first len} (e : bundleOn P r ring first len = some l) :
    l.slots = (first, len) ∧ ∃ s, l.carry = .packed s ∧ s ≠ [] ∧ ∀ a ∈ s, a.1 ∈ places P r := by
  unfold bundleOn at e
  extract_lets all lanes most count at e
  split at e
  · cases e
  rename_i z
  obtain rfl := Option.some.inj e
  refine ⟨rfl, _, rfl, fun c => z ((Finset.sup_eq_bot_iff _ _).2 fun s _ => by simp [lanes, List.mapIdx_eq_nil_iff.1 c]), fun a ha => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 ha
  obtain ⟨p, hp, c⟩ := List.mem_filterMap.1 (List.getElem_mem hk)
  obtain ⟨_, -, c⟩ := Option.map_eq_some_iff.1 c
  exact c ▸ hp
theorem bundles_places (hl : l ∈ bundles P r) : (∃ k, l.slots = (span P * k, min (span P) (P.terms.slots.val - span P * k))) ∧
    ∃ s, l.carry = .packed s ∧ s ≠ [] ∧ ∀ a ∈ s, a.1 ∈ places P r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hl
  obtain ⟨k, -, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
  obtain ⟨ring, -, c⟩ := List.mem_filterMap.1 c
  exact ⟨⟨k, (bundleOn_places c).1⟩, (bundleOn_places c).2⟩
theorem bundles_le (h : Laid P) : (bundles P r).length ≤ 16 * 67 := by
  have := h.toFramed.slots_bounds
  have u : upto P.terms.slots.val (span P) ≤ P.terms.slots.val := by
    have := Nat.le_mul_of_pos_right P.terms.slots.val h.span.1
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h.span.1).2 (by rw [Nat.succ_mul]; omega))
  rw [bundles, List.length_mapIdx, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 67 fun a ha => ?_).trans (by simp; omega)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  exact (List.length_filterMap_le ..).trans (by simp)

theorem mem_loads (hl : l ∈ loads P r) : l ∈ bundles P r ∨ ∃ p ∈ unpacked P r, ∃ w, l = single P p w := mem_fold _ _ hl
theorem loads_flatMap (g : Load → List α) (f : ℕ → List α) (hb : ∀ l ∈ bundles P r, g l = [])
    (hs : ∀ p ∈ unpacked P r, ∀ w, g (single P p w) = f p) : (loads P r).flatMap g = (unpacked P r).flatMap f := by
  obtain ⟨S, e, F, -⟩ := loads_split P r
  rw [e, List.flatMap_append, List.flatMap_eq_nil_iff.2 hb, List.nil_append]
  generalize unpacked P r = L at F hs
  clear e
  induction F with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨w, rfl⟩ := a
    rw [List.flatMap_cons, List.flatMap_cons, hs _ (by simp), ih fun p hp => hs p (by simp [hp])]
theorem loads_sum (g : Load → ℕ) (f : ℕ → ℕ) (hb : ∀ l ∈ bundles P r, g l = 0) (hs : ∀ p ∈ unpacked P r, ∀ w, g (single P p w) = f p) :
    ((loads P r).map g).sum = ((unpacked P r).map f).sum := by
  simpa [List.length_flatMap] using congrArg List.length (loads_flatMap (fun l => List.replicate (g l) ()) (fun p => List.replicate (f p) ())
    (fun l hl => by rw [hb l hl]; rfl) fun p hp w => by rw [hs p hp])

/-! ## One place -/
section
variable {p w : ℕ}
theorem single_list (h : IsList (step P p)) : (single P p w).carry = .list p ∧ (single P p w).word = none ∧ (single P p w).bytes = size (step P p) := by
  unfold single; unfold IsList at h; dsimp only; rw [if_pos h]; exact ⟨rfl, rfl, rfl⟩
theorem single_bare (h : ¬ IsList (step P p)) (b : IsBare P p) : (single P p w).carry = .bare p ∧ (single P p w).word = none := by
  unfold single; unfold IsList at h; dsimp only; rw [if_neg h, if_pos b]; exact ⟨rfl, rfl⟩
theorem single_run (h : ¬ IsList (step P p)) (b : ¬ IsBare P p) (run : P.run = true) : let s := step P p
    (single P p w).carry = .plain p ∧ (single P p w).word = some w ∧ (single P p w).count = wordCount (deg P) s.ring s.count.val ∧
      (single P p w).bytes = if s.ring = .Bit then (upto s.count.val (deg P) * deg P + 7) / 8 else size s := by
  unfold single; unfold IsList at h; dsimp only; rw [if_neg h, if_neg b, if_pos run]
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp only
  split <;> rename_i c
  · rw [c]; rfl
  · rfl
theorem size_eq {s : Step} (h : ∀ k, s.kind ≠ .Cut k) : size s = ringBytes s.ring s.count.val := by
  unfold Batch.size; split
  · exact (h _ ‹_›).elim
  · rfl
theorem single_batch (h : ¬ IsList (step P p)) (b : ¬ IsBare P p) (run : P.run = false) : let s := step P p
    (single P p w).carry = .plain p ∧ (single P p w).word = none ∧ (single P p w).bytes = size s ∧
      ((∀ k, s.kind ≠ .Cut k) → Padded s.ring → (single P p w).count = padCount s.ring s.count.val) := by
  unfold single; unfold IsList at h; dsimp only; rw [if_neg h, if_neg b, if_neg (by simp [run])]
  refine ⟨rfl, rfl, rfl, fun c d => ?_⟩
  rw [size_eq c]
  rcases d with (e | e | e | e) | (e | e) | ⟨n, e | e, -⟩ <;> rw [e] <;> rfl
/-- The place of a vector that is no bundle. -/
def one (l : Load) : List ℕ := match l.carry with
  | .packed _ => []
  | .plain p | .bare p | .list p => [p]
theorem one_single : one (single P p w) = [p] := by
  unfold single; dsimp only; split_ifs <;> rfl
theorem single_fields : (single P p w).ring = (step P p).ring ∧ (single P p w).senders = (step P p).senders.val := by
  unfold single; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
end
theorem one_bundle (hl : l ∈ bundles P r) : one l = [] := by
  obtain ⟨-, s, e, -⟩ := bundles_places hl
  rw [one, e]
theorem ones (P : Plan) (r : ℕ) : (loads P r).flatMap one = unpacked P r := by
  rw [loads_flatMap one (fun p => [p]) (fun _ => one_bundle) fun _ _ _ => one_single]; simp
/-- A vector with a place is the vector of that place. -/
theorem of_one (hl : l ∈ loads P r) {p : ℕ} (hp : p ∈ one l) : p ∈ unpacked P r ∧ ∃ w, l = single P p w := by
  rcases mem_loads hl with c | ⟨q, hq, w, rfl⟩
  · simp [one_bundle c] at hp
  · obtain rfl : p = q := by simpa [one_single] using hp
    exact ⟨hq, w, rfl⟩

variable (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem mem_unpacked {p : ℕ} (hp : p ∈ unpacked P r) : p ∈ places P r ∧ p < P.steps.val.length ∧ (step P p).packed = none :=
  have := List.mem_filter.1 hp
  ⟨this.1, ((h.toFramed.mem_places h1 h2).1 this.1).1, of_decide_eq_true this.2⟩
theorem unpacked_nodup : (unpacked P r).Nodup := ((h.toFramed.places_sorted h1 h2).imp Nat.ne_of_lt).filter _
/-- A place lies in one vector. -/
theorem apart {i j p : ℕ} (hi : i < (loads P r).length) (hj : j < (loads P r).length) (a : p ∈ one (loads P r)[i]!) (b : p ∈ one (loads P r)[j]!) :
    i = j := by
  have nd := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 (ones P r ▸ unpacked_nodup h h1 h2)).2
  rw [getElem!_pos _ i hi] at a
  rw [getElem!_pos _ j hj] at b
  rcases lt_trichotomy i j with c | c | c
  exacts [(nd i j hi hj c a b).elim, c, (nd j i hj hi c b a).elim]
theorem bundle_is (hl : l ∈ bundles P r) : ∃ s most, IsBundle P l s most ∧ s ≠ [] ∧ ∀ a ∈ s, a.1 ∈ places P r := by
  obtain ⟨-, s, e, c⟩ := bundles_places hl
  obtain ⟨S, e', -⟩ := loads_split P r
  obtain ⟨s', most, B⟩ := packed_is (spaced h.laid) h1 h2 (e' ▸ List.mem_append_left _ hl) ⟨s, e⟩
  obtain rfl : s' = s := by have := B.carry; rw [e] at this; cases this; rfl
  exact ⟨_, most, B, c⟩
omit h1 h2 in
theorem no_cut {p : ℕ} (hp : p < P.steps.val.length) (k) : (step P p).kind ≠ .Cut k := h.laid.span.2 _ (step_eq hp ▸ List.getElem_mem hp) k
omit h1 h2 in
theorem padded {p : ℕ} (hp : p < P.steps.val.length) : Padded (step P p).ring := by
  have := h.rings.1
  rcases (step_eq hp ▸ (h.places _ (List.getElem_mem hp)).1 : FirmRing _ (step P p).ring) with c | c | ⟨n, -, ⟨c, d⟩ | ⟨c, d⟩⟩
  exacts [.inl c, .inr (.inl c), .inr (.inr ⟨n, .inl c, by omega⟩), .inr (.inr ⟨n, .inr c, by omega⟩)]

omit h h1 h2 in
theorem upto_le {a m : ℕ} (h : 0 < m) : upto a m ≤ a := by
  have := Nat.le_mul_of_pos_right a h
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 (by rw [Nat.succ_mul]; omega))
/-- The bytes of all vectors, and their count. -/
theorem bytes_lt : ((loads P r).map (·.bytes)).sum < 2 ^ 57 ∧ (loads P r).length < 2 ^ 33 := by
  obtain ⟨S, e, F, -⟩ := loads_split P r
  have nb := bundles_le (r := r) h.laid
  have hd := h.toFramed.deg_bounds
  have c := cap_eq
  obtain ⟨c1, c2⟩ := counts_lt (spaced h.laid) h1 h2 (L := unpacked P r) List.filter_sublist
  have a : ((bundles P r).map (·.bytes)).sum ≤ (bundles P r).length * 2 ^ 46 := by
    refine (List.sum_le_card_nsmul _ (2 ^ 46) fun a ha => ?_).trans (by rw [List.length_map, smul_eq_mul])
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, most, B, -⟩ := bundle_is h h1 h2 hl
      have ok : RingOk l.ring := B.ring.elim (·.ok) fun ⟨n, e, n1, n2⟩ => e ▸ okZ n1 n2
      have := B.full.2
      have u := upto_le (a := most) (m := deg P) (by omega)
      rw [B.bytes]
      refine (ringBytes_le ok _).trans ?_
      split <;> rename_i d
      · have : l.count ≤ most := by rw [B.count]; rcases d with d | ⟨n, d⟩ <;> rw [d] <;> exact u
        have := Nat.mul_le_mul hd.2 this
        omega
      · omega
  have b : (S.map (·.bytes)).sum ≤ 1312 * ((unpacked P r).map fun p => (step P p).count.val).sum := by
    have mem := fun p (hp : p ∈ unpacked P r) => (mem_unpacked h h1 h2 hp).2.1
    generalize unpacked P r = L at F mem
    clear e c1 c2
    induction F with
    | nil => simp
    | @cons l p _ _ a _ ih =>
      obtain ⟨w, rfl⟩ := a
      have := ih fun q hq => mem q (by simp [hq])
      have z := (h.toFramed.sized (mem p (by simp))).size_le
      have u := Nat.mul_le_mul (upto_le (a := (step P p).count.val) (m := deg P) (by omega)) hd.2
      have : (single P p w).bytes ≤ 1312 * (step P p).count.val := by
        unfold single; dsimp only
        split_ifs with _ _ _ d <;> try exact z
        rw [d]; simp only [wordCount]; omega
      simp only [List.map_cons, List.sum_cons]; omega
  rw [e, List.map_append, List.sum_append, List.length_append, F.length_eq]
  have := Nat.mul_le_mul_right (2 ^ 46) nb
  omega
theorem senders_lt (hl : l ∈ loads P r) : l.senders < 2 ^ P.terms.n.val := by
  rcases mem_loads hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨_, _, B, -⟩ := bundle_is h h1 h2 c
    exact B.senders ▸ h.toFramed.preparers_lt
  · exact single_fields.2 ▸ Gather.senders_lt h.toFramed (mem_unpacked h h1 h2 hp).2.1
theorem narrow (hl : l ∈ loads P r) {n : Usize} (e : l.ring = .Z n) : n.val ≤ 32 := by
  obtain ⟨p, hp, c⟩ : ∃ p < P.steps.val.length, (step P p).ring = .Z n := by
    rcases mem_loads hl with c | ⟨p, hp, w, rfl⟩
    · obtain ⟨s, _, B, ne, -⟩ := bundle_is h h1 h2 c
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨_, (B.places a ha).1, (B.places a ha).2.1.trans e⟩
    · exact ⟨p, (mem_unpacked h h1 h2 hp).2.1, single_fields.1.symm.trans e⟩
  rcases c ▸ padded h hp with d | d | ⟨k, d | d, le⟩
  · exact ((d.narrow n).1 rfl).elim
  · rcases d with d | d <;> cases d
  · cases d; exact le
  · cases d

/-! ## Batches -/
theorem plain_batch (run : P.run = false) (hl : l ∈ loads P r) {p : ℕ} (e : l.carry = .plain p) : p ∈ unpacked P r ∧ l.word = none ∧
    l.count = padCount (step P p).ring (step P p).count.val := by
  obtain ⟨hp, w, rfl⟩ := of_one hl (show p ∈ one l by simp [one, e])
  have lt := (mem_unpacked h h1 h2 hp).2.1
  by_cases c : IsList (step P p)
  · rw [(single_list c).1] at e; cases e
  · obtain ⟨-, a, -, b⟩ := single_batch (w := w) c ((h.batch run).alone.2.1 p) run
    exact ⟨hp, a, b (no_cut h lt) (padded h lt)⟩
theorem same_slots (run : P.run = false) {l l' : Load} (hl : l ∈ loads P r) (hl' : l' ∈ loads P r) (a : l.Packed) (b : l'.Packed) :
    l.slots = l'.slots := by
  suffices key : ∀ l ∈ loads P r, l.Packed → l.slots = (0, min (span P) P.terms.slots.val) from (key l hl a).trans (key l' hl' b).symm
  intro l hl ⟨s, e⟩
  rcases mem_loads hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨s, _, B, ne, -⟩ := bundle_is h h1 h2 c
    obtain ⟨⟨k, ek⟩, -⟩ := bundles_places c
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨lt, -, pk, le, -⟩ := B.places a ha
    obtain ⟨j, ej, ea⟩ := Option.map_eq_some_iff.1 pk
    have := ((h.batch run).packed _ (step_eq lt ▸ List.getElem_mem lt) j ej).2
    rw [ek] at le ⊢
    obtain rfl : k = 0 := by
      by_contra z
      have := Nat.le_mul_of_pos_right (span P) (Nat.pos_of_ne_zero z)
      dsimp only at le; omega
    simp
  · have := one_single (P := P) (p := p) (w := w)
    simp [one, e] at this
/-- The count of values of vector i, if it has one place. -/
def countAt (P : Plan) (r i : ℕ) : ℕ := (step P ((one (loads P r)[i]!).headD 0)).count.val
theorem paddable (run : P.run = false) (me : ℕ) : Paddable (loads P r) me (countAt P r) := by
  refine ⟨fun i hi ⟨⟨p, e⟩, _⟩ => ?_, fun c hc => ?_⟩
  · have mem : (loads P r)[i]! ∈ loads P r := by rw [getElem!_pos _ i hi]; exact List.getElem_mem hi
    obtain ⟨hp, -, k⟩ := plain_batch h h1 h2 run mem e
    obtain ⟨-, w, ew⟩ := of_one mem (show p ∈ one _ by rw [one, e]; exact List.mem_singleton_self p)
    have lt := (mem_unpacked h h1 h2 hp).2.1
    have z := h.toFramed.sized lt
    have pad := padded h lt
    rw [countAt, one, e, List.headD_cons, k, show (loads P r)[i]!.ring = (step P p).ring by rw [ew]; exact single_fields.1]
    refine ⟨pad, z.count, ?_, rfl⟩
    have := z.pos
    rcases z.ring.cases with d | d | d | d | ⟨n, d, n1, -⟩ | ⟨n, d, n1, -⟩ | d | d | d | d | d | d <;> rw [d] <;> simp only [padCount] <;>
      first | omega | (have : 0 < units n.val := by unfold units upto; omega); positivity
  · have le : ∀ {L : List ℕ} {a}, a ∈ L → a ≤ Build.most L := fun {L a} ha => List.le_max_of_le' 0 ha le_rfl
    have := ((h.batch run).search.reach c hc).trans' (le (List.mem_map_of_mem (f := (reachIn P · c))
      (show r ∈ List.range' 1 (rounds P) from List.mem_range'_1.2 ⟨h1, by omega⟩)))
    have := (le_max_left _ _).trans this
    unfold streamEnd at this
    split_ifs at this <;> omega

end Refine.SeedEngineFirm.Proof.Message
