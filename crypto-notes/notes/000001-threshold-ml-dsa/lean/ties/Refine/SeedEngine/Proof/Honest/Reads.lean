import Refine.SeedEngine.Proof.Honest.Sending
/-! # What a target reads from the reply of the coordinator -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Honest
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

theorem drop_flat {α : Type} (f : ℕ → List α) (len : ℕ → ℕ) {n i : ℕ} (hi : i < n) (hl : ∀ j < n, (f j).length = len j) :
    ∃ rest, ((List.range n).flatMap f).drop ((List.range i).map len).sum = f i ++ rest := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
  refine ⟨((List.range c).map (i + 1 + ·)).flatMap f, ?_⟩
  rw [show i + c + 1 = i + 1 + c by omega, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc,
    List.drop_left']
  · simp
  · rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j hj => hl j (by have := List.mem_range.1 hj; omega))
theorem take_places (l : List ℕ) {i : ℕ} (hi : i ≤ l.length) : l.take i = (List.range i).map (l[·]!) :=
  List.ext_getElem (by simp [hi]) fun j h1 h2 => by
    have : j < l.length := by simp at h1; omega
    simp [this]

theorem ownAt_length (h : OnFields P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {v : ℕ} (hv : v ∈ ranks P) :
    (ownAt P r (holder P v) m[v]! i).length = ownBytes (step P (places P r)[i]!) (holder P v) := by
  have hp := place_lt h h1 h2 hi
  refine piece_length (len := ownBytes (step P (places P r)[i]!) (holder P v)) ?_
  by_cases c : Sends (step P (places P r)[i]!) (holder P v)
  · have := part_fits hi c
    refine le_trans (Nat.add_le_add_left ?_ _) (this.trans ((hf v hv).1 ▸ Nat.le_add_right ..))
    have hs := sent_of_kind h hp
    rw [ownBytes, if_pos c]
    cases hk : (step P (places P r)[i]!).kind with
    | Input j => simp only [hk] at hs; exact (hs nofun nofun).ge
    | Note j => simp only [hk] at hs; exact (hs nofun nofun).ge
    | Cut k => exact (list_length h h1 h2 hf hi hk (mem_senders.2 ⟨hv, c⟩)).1
    | _ => exact Nat.zero_le _
  · rw [ownBytes, if_neg c, (hf v hv).1]
    exact (sentBy_mono r _ (List.take_sublist _ _)).trans (Nat.le_add_right ..)

/-- The bytes of a place at a target that gets it. -/
def view (a : Answer) : Bytes := if IsLoose a.place then a.sum else chained [a]

theorem entry_eq (h : OnFields P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {A : ℕ → Answer}
    (hA : ∀ i < (places P r).length, answer P r m i = some (A i)) {v : ℕ} (hv : v ∈ ranks P) {y : Party} (e1 : y.plan = P)
    (e2 : y.me = holder P v) (e3 : y.done + 1 = r) (e4 : y.lists = ownLists P r (holder P v) m[v]!) {i : ℕ} (hi : i < (places P r).length)
    (hg : IsLoose (step P (places P r)[i]!) → Gets (step P (places P r)[i]!) (holder P v)) :
    y.entry (replyTo P ((List.range (places P r).length).map A) v) i = view (A i) := by
  have f1 : replyTo P ((List.range (places P r).length).map A) v = (List.range (places P r).length).flatMap fun i => replyTo P [A i] v := by
    rw [replyTo, List.flatMap_map]; simp only [replyTo, List.flatMap_singleton]
  obtain ⟨a, ea⟩ := drop_flat (fun i => replyTo P [A i] v) (fun i => replied (step P (places P r)[i]!) (holder P v)) hi
    fun j hj => (answer_length h h1 h2 hf hj (hA j hj) hv).2
  obtain ⟨b, eb⟩ := drop_flat (ownAt P r (holder P v) m[v]!) (fun i => ownBytes (step P (places P r)[i]!) (holder P v)) hi
    fun j hj => ownAt_length h h1 h2 hf hj hv
  have len := answer_length h h1 h2 hf hi (hA i hi) hv
  unfold Party.entry view
  simp only [e1, e2, e3, e4, take_places _ hi.le, List.map_map, Function.comp_def, f1, ea, len.1]
  split
  · rename_i c
    rw [List.take_left' len.2, replyTo, List.flatMap_singleton, len.1, if_pos (hg c),
      (whole_answer h h1 h2 hi (hA i hi) fun k hk => by obtain ⟨t, ht⟩ := c; rw [hk] at ht; cases ht).2.1]
    rfl
  · have := place_splits h h1 h2 hf hi (hA i hi) hv [] a b
    rw [List.append_nil, rebuild, List.append_nil] at this
    rw [← this, ← eb]
    rfl

theorem fills_sumOf (hm : Degree (deg P)) {ring : Ring} (hr : PlainRing ring) {c : ℕ} {parts : List Bytes} {v : Vec}
    (e : sumOf ring c parts = some v) : v.Fills (deg P) 1 ring c := by
  obtain ⟨l, e', rfl⟩ := Option.map_eq_some_iff.1 e
  rw [mapM_some] at e'
  have all : ∀ x ∈ l, x.Fills (deg P) 1 ring c := fun x hx => by
    have : some x ∈ parts.map (decode ring c) := e' ▸ List.mem_map_of_mem hx
    obtain ⟨b, -, hb⟩ := List.mem_map.1 this
    exact .of_decode _ hr hb
  have fold (l : List Vec) (z : Vec) (hz : z.Fills (deg P) 1 ring c) (all : ∀ x ∈ l, x.Fills (deg P) 1 ring c) :
      (l.foldl Vec.add z).Fills (deg P) 1 ring c := by
    induction l generalizing z with
    | nil => exact hz
    | cons x l ih => exact ih _ (hz.add hm (.inl rfl) (all x (by simp))) fun y hy => all y (by simp [hy])
  exact fold l _ (.zero _ _ hr c) all
theorem fills_unpacked (r : ℕ) (m : List Bytes) (i : ℕ)
    (hr : (step P (places P r)[i]!).ring = .Bit ∨ (step P (places P r)[i]!).ring = .Residue) :
    (unpacked P r m i).Fills (deg P) 1 (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val := by
  unfold unpacked
  generalize step P (places P r)[i]! = s at *
  rcases hr with c | c
  · simp only [c, if_true]
    refine ⟨by simp, .inr ⟨rfl, fun y hy => ?_⟩⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    generalize Nat.testBit _ _ = b
    cases b
    · exact ⟨0, by norm_num, by simp [inE]⟩
    · exact ⟨1, by norm_num, by simp [inE]⟩
  · simp [c, Vec.Fills]

/-- A place that is not cut opens to the vector of the coordinator. -/
theorem opens_whole (h : OnFields P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} {i : ℕ} (hi : i < (places P r).length) {a : Answer}
    (e : answer P r m i = some a) (hk : ∀ k, (step P (places P r)[i]!).kind ≠ .Cut k) :
    ∃ v, (if (step P (places P r)[i]!).packed.isSome then some (unpacked P r m i) else sumOf (step P (places P r)[i]!).ring
        (step P (places P r)[i]!).count.val ((sendersOf P (step P (places P r)[i]!)).map (partIn P r m i))) = some v ∧
      ∀ j, (IsLoose (step P (places P r)[i]!) → Gets (step P (places P r)[i]!) j) →
        Party.opened (step P (places P r)[i]!) j (view a) = some (v, .none) := by
  have hp := place_lt h h1 h2 hi
  have hpk := (h.stepsF _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold answer at e
  dsimp only at e
  split at e
  · exact absurd ‹_› (hk _)
  obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨v, e', fun j hj => ?_⟩
  have fv : v.Fills (deg P) 1 (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val := by
    split at e'
    · rename_i c
      obtain ⟨k, c⟩ := Option.isSome_iff_exists.1 c
      cases e'
      exact fills_unpacked r m i (hpk k c).2.2.2.2.1
    · exact fills_sumOf h.degree (h.step_ring hp) e'
  have ev : view ⟨step P (places P r)[i]!, [], encode (deg P) (step P (places P r)[i]!).ring v,
      if (step P (places P r)[i]!).mask = none then put (step P (places P r)[i]!).public v else id⟩ =
      encode (deg P) (step P (places P r)[i]!).ring v := by
    unfold view chained
    by_cases c : IsLoose (step P (places P r)[i]!) <;> simp only [c, if_true, if_false, List.flatMap_singleton, List.flatMap_nil, List.nil_append]
  rw [ev]
  unfold Party.opened
  split
  · exact absurd ‹_› (hk _)
  · rw [if_neg fun c => c.2 (hj c.1), fv.decode_encode h.degree]; rfl

/-- A cut place opens to one vector at all targets. -/
theorem opens_cut (h : OnFields P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {m : List Bytes} (hf : Fits P r m) {i : ℕ}
    (hi : i < (places P r).length) {a : Answer} (e : answer P r m i = some a) {k : Cut} (hk : (step P (places P r)[i]!).kind = .Cut k) :
    ∃ v, ∀ j, Party.opened (step P (places P r)[i]!) j (view a) = some v := by
  have hp := place_lt h h1 h2 hi
  have ll := fun j => list_length h h1 h2 hf hi hk (j := j)
  have sl : (listed (step P (places P r)[i]!).senders.val).length = (sendersOf P (step P (places P r)[i]!)).length := by
    rw [← senders_holders h hp, List.length_map]
  unfold answer at e
  simp only [hk] at e
  obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [mapM_some] at el
  generalize step P (places P r)[i]! = s at *
  generalize sendersOf P s = L at *
  have nl : ¬ IsLoose s := by rintro ⟨t, ht⟩; rw [hk] at ht; cases ht
  set B : List Bytes := L.map fun j => (partIn P r m i j).take (listBytes s k) with hB
  have lenB : ∀ x ∈ B, x.length = listBytes s k := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact (ll j hj).2
  have cntB : B.length = L.length := by simp [hB]
  have flat := flatten_length lenB
  unfold Party.opened view chained
  simp only [hk, if_neg nl, List.flatMap_singleton, List.map_map, List.flatMap_map, Function.comp_def, sl]
  rw [show (L.flatMap fun j => (partIn P r m i j).take (listBytes s k)) = B.flatten by rw [hB, List.flatMap_def]]
  generalize hV : ((List.range s.count.val).map fun a => rounded k (l.map (·.2[a]!)).sum) = V
  have hV1 : V.length = s.count.val := by simp [← hV]
  have hV2 : ∀ x ∈ V, x < 2 ^ k.kept.val := fun x hx => by
    rw [← hV] at hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ (by positivity)
  rw [List.drop_left' (by rw [flat, cntB, Nat.mul_comm]), ← hV1, unpack_pack hV2, hV1]
  have each : (List.range L.length).mapM (fun j => unpackBits (s.count.val / k.group.val)
      (piece (B.flatten ++ pack k.kept.val V) (j * listBytes s k) (listBytes s k))) = some (l.map (·.1)) := by
    have ln : l.length = L.length := by simpa using (congrArg List.length el).symm
    rw [mapM_some]
    refine List.ext_getElem (by simp [ln]) fun j j1 j2 => ?_
    have jl : j < L.length := by simpa using j1
    have ej := congrArg (·[j]?) el
    simp only [List.getElem?_map, List.getElem?_eq_getElem jl, List.getElem?_eq_getElem (ln ▸ jl : j < l.length), Option.map_some,
      Option.some.injEq, cellsOf] at ej
    obtain ⟨u, eu, ej⟩ := Option.bind_eq_some_iff.1 ej
    obtain ⟨w, -, ej⟩ := Option.map_eq_some_iff.1 ej
    have : piece (B.flatten ++ pack k.kept.val V) (j * listBytes s k) (listBytes s k) = B[j]'(cntB ▸ jl) := by
      have le : listBytes s k * j + listBytes s k ≤ B.flatten.length := by
        rw [flat, cntB, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ jl
      rw [piece, Nat.mul_comm, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp only [List.length_drop]; omega),
        chunk_flatten lenB]
    simp only [List.getElem_map, List.getElem_range, this, ← ej]
    simp only [hB, List.getElem_map, eu]
  rw [each]
  exact ⟨_, fun _ => rfl⟩

end Refine.SeedEngine.Batch.Proof.Honest
