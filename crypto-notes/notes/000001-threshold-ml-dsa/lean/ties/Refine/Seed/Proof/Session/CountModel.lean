import Refine.Seed.Proof.Session.Sharing
import Refine.Seed.Proof.Session.CountCode

/-! # The check of a point, parts and statements, as the machine reads them -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs Dealing dom members dealers missing nodes runOf checked said reopens share Whole)
open Refine.Seed.Log (Message bytesOf)
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {π : Process}

theorem carried_responses {s : deal.Sharing} (hz : s.zero = false) {M : Finset F} {i : F}
    (hn : (0 :: following st.f.val M i).Nodup) (d : Dealing (F := F) (types st)) (j : F) :
    carried s (0 :: following st.f.val M i) (responses M i d) 36 j =
      List.ofFn (n := 36) (through (0 :: following st.f.val M i).toFinset d.2 j) := by
  have := mix_vals (M := Fin 36 → F) (List.ofFn fun c : Fin 36 => .proj c) hn d.2 j (n := 36) (by simp)
  simp only [vals_ofFn, LinearMap.proj_apply] at this
  rw [List.take_of_length_le (by simp)] at this
  rw [carried, skip, hz]
  exact this

theorem restOf_bytes (h : PlanOk st.plan) {b : List ℕ} (hb : ∀ x ∈ b, x < 256) {r} (e : restOf st b = some r) :
    restBytes r = b := by
  unfold restOf at e
  split at e
  · cases e; simp [restBytes, *]
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨-, a, c⟩ := unpackF_some hl
    rw [restBytes, Option.map_some, Option.getD_some, list_pointOf h l a, c hb]

theorem nodes_list (m : Member (model st) (types st)) (nd : ℕ) (i : F) : nodes (plan H st nd) (env H st π) m i =
    (0 :: following st.f.val (members (env H st π) m) i).toFinset := by
  ext j; simp [nodes, plan]

/-- The code's test of a point is the machine's check. -/
theorem points_checked (h : PlanOk st.plan) {m : Member (model st) (types st)} (nd : ℕ) {s : deal.Sharing}
    (hz : s.zero = false) (hlen : s.len.val = dealtLen st) {i : F}
    (hn : (0 :: following st.f.val (members (env H st π) m) i).Nodup) (j : F) (d : Dealing (F := F) (types st)) (κ : Key)
    (rest : List ℕ)
    (hs : (H.stream (runOf (plan H st nd) (env H st π) m).1 0 i.val j.val κ (dealtLen st + 36)).length = dealtLen st + 36) :
    pointsL H (runOf (plan H st nd) (env H st π) m).1 i.val j.val s
        ((0 :: following st.f.val (members (env H st π) m) i).map ZMod.val) ((parties st).map d.1)
        (responses (members (env H st π) m) i d) κ rest =
      ((restOf st rest).bind (checked (plan H st nd) (env H st π) m i j d κ)).map rowList := by
  have hj : j.val ∈ (0 :: following st.f.val (members (env H st π) m) i).map ZMod.val ↔
      j ∈ nodes (plan H st nd) (env H st π) m i := by
    rw [List.mem_map_of_injective (ZMod.val_injective 3329), ← List.mem_toFinset, nodes_list]
  have test : ∀ (y : Point (model st) (types st)) (u : ℕ) (P : Prop) [Decidable P], P →
      (if sumAt (H.weigh (runOf (plan H st nd) (env H st π) m).1 0 i.val ((parties st).map d.1) (dealtLen st + 35))
          (pointList y) (dealtLen st) = carried s (0 :: following st.f.val (members (env H st π) m) i)
            (responses (members (env H st π) m) i d) 36 j then some ((pointList y).take (dealtLen st), u) else none) =
      ((if P ∧ through (nodes (plan H st nd) (env H st π) m i) d.2 j = y.2 + (plan H st nd).check
        ((env H st π).weigh (runOf (plan H st nd) (env H st π) m) i d.1) y.1 then some y.1 else none).map rowList).map
          (·, u) := fun y u P _ hP => by
    rw [sumAt_point h, carried_responses hz hn, pointList, List.take_left' (row_length h _), ← nodes_list m nd]
    split <;> rename_i c
    · rw [if_pos ⟨hP, (List.ofFn_injective c).symm⟩]; rfl
    · rw [if_neg fun e => c (congrArg List.ofFn e.2.symm)]; rfl
  have kept : ∀ (o o' : Option (List F)) (u : ℕ), o = o' →
      (o.map (·, u)).bind (fun z => if z.2 = u then some z.1 else none) = o' := fun o _ u e => by cases o <;> simp [← e]
  have pos : 0 < packedLen (dealtLen st + 36) := by unfold packedLen; omega
  unfold pointsL pointL restOf
  simp only [hlen, cast_vals, cast_val, hj]
  generalize hy : H.stream (runOf (plan H st nd) (env H st π) m).1 0 i.val j.val κ (dealtLen st + 36) = y at hs
  have ey : (env H st π).stream (runOf (plan H st nd) (env H st π) m) i j κ = pointOf st y := by rw [← hy]; rfl
  by_cases c : j ∈ nodes (plan H st nd) (env H st π) m i
  · rw [if_pos c, Option.bind_some, ← list_pointOf h y hs, test _ 0 (((none : Option (Point (model st) (types st))) = none) ↔
      j ∈ nodes (plan H st nd) (env H st π) m i) (by simpa)]
    by_cases e : rest = []
    · subst e
      simp only [checked, ey, if_true, Option.bind_some, Option.getD_none, add_zero]
      exact kept _ _ _ (by simp)
    · rw [if_neg e]
      have : ∀ o : Option (List F), (o.map (·, 0)).bind (fun z => if z.2 = rest.length then some z.1 else none) = none :=
        fun o => by cases o <;> simp; exact e
      rw [this]
      cases unpackF rest (dealtLen st + 36) <;> simp [checked, c]
  rw [if_neg c]
  by_cases e : rest.length = packedLen (dealtLen st + 36)
  · rw [if_neg (by omega), if_neg (fun k => by simp [k] at e; omega), ← e, List.take_length]
    rcases hl : unpackF rest (dealtLen st + 36) with _ | l
    · rfl
    have ll := (unpackF_some hl).2.1
    have add : List.zipWith (· + ·) y l = pointList (pointOf st y + pointOf st l) := by
      rw [pointList_eq, vals_add, ← pointList_eq, ← pointList_eq, list_pointOf h y hs, list_pointOf h l ll]
    simp only [Option.map_some, Option.bind_some, add]
    rw [test _ _ ((some (pointOf st l) = none) ↔ j ∈ nodes (plan H st nd) (env H st π) m i) (by simpa)]
    simp only [checked, ey, Option.getD_some]
    exact kept _ _ _ (by simp)
  · have right : (((if rest = [] then some none else (unpackF rest (dealtLen st + 36)).map fun x => some (pointOf st x)).bind
        (checked (plan H st nd) (env H st π) m i j d κ)).map rowList) = none := by
      split
      · simp [checked, c]
      · rcases hl : unpackF rest (dealtLen st + 36) with _ | l
        exacts [rfl, absurd (unpackF_some hl).1 e]
    rw [right]
    split
    · rfl
    cases unpackF (rest.take (packedLen (dealtLen st + 36))) (dealtLen st + 36)
    · rfl
    simp only [Option.map_some, Option.bind_some]
    split
    · simp [Ne.symm e]
    · rfl

/-! ## A dealer's post -/

/-- A held post of the machine with its tally, as the code holds it. -/
def viewOf (H : Calls) (st : setup.Setup) (π : Process) (m : Member (model st) (types st)) (tl : F → ℕ × Finset F)
    (y : F × Dealing (F := F) (types st) × Option (model st).Row) : HeldV :=
  (y.1.val, (planOf H st π m).id (runOf (planOf H st π m) (env H st π) m) y.1 y.2.1, (parties st).map y.2.1.1,
    (responses (members (env H st π) m) y.1 y.2.1).map residues, y.2.2.map fun x => [residues (rowList x)],
    (tl y.1).1, numbers (tl y.1).2)

/-- The sums in a dealing's body. -/
def sumsV (st : setup.Setup) (b : List ℕ) : Option (List (List ℕ)) :=
  (unpackF b ((st.f.val + 1) * 36)).map fun l => (chunks l (st.f.val + 1)).map residues
/-- The points that reader j finds under a held post, from a shared key and the rest of a part. -/
def pointsV (H : Calls) (run : Dig) (ms : List ℕ) (s : deal.Sharing) (h : HeldV) (j : ℕ) (κ : Key) (rest : List ℕ) :
    Option (List F) := pointsL H run h.1 j s (nodesL ms (ms.idxOf h.1) s.degree.val) h.2.2.1
      (h.2.2.2.1.map (·.map Nat.cast)) κ rest

theorem chunks_flatten (l : List F) (c : ℕ) (h : l.length = c * 36) : (chunks l c).flatten = l := by
  have := (flatMap_slices l (36 * ·) (fun _ => 36) c fun k _ => by ring).1
  rw [chunks, ← List.flatMap_def, this]
  simp [h, Nat.mul_comm]

theorem responses_chunks {M : Finset F} {i : F} (hn : (0 :: following st.f.val M i).Nodup) (g : F → Dig) {l : List F}
    (hl : l.length = (st.f.val + 1) * 36) :
    responses (st := st) M i (g, fun y c => if y ∈ 0 :: following st.f.val M i then
      l.getD (36 * (0 :: following st.f.val M i).idxOf y + c.val) 0 else 0) = chunks l (st.f.val + 1) := by
  have len : (0 :: following st.f.val M i).length = st.f.val + 1 := by simp [following_length]
  unfold responses chunks
  generalize 0 :: following st.f.val M i = xs at hn len
  refine List.ext_getElem (by simp [len]) fun k h1 h2 => ?_
  have hk : k < xs.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_mem, if_true, hn.idxOf_getElem]
  exact ofFn_getD l (36 * k) 36 (by rw [hl]; nlinarith)

theorem parties_digests (hn : st.n.val ≤ 128) {l : List Dig} (hl : l.length = st.n.val) :
    (parties st).map (digestsOf H st l) = l := by
  refine List.ext_getElem (by simp [parties_length, hl]) fun k h1 h2 => ?_
  have e : (parties st)[k]'(by simpa using h1) = ((1 + k : ℕ) : F) := by simp [parties]
  rw [List.getElem_map, digestsOf, if_pos (List.getElem_mem _), e, val_cast (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ h2]

theorem partOf_bytes (h : PlanOk st.plan) (P : Prop) {b : List ℕ} (hb : ∀ x ∈ b, x < 256) :
    partBytes (some (partOf st P b)) = b := by
  unfold partOf
  split
  · rename_i r e
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    rw [partBytes, if_pos (by simp; omega), restOf_bytes h (fun x hx => hb x (List.mem_of_mem_drop hx)) e,
      List.take_append_drop]
  · rename_i e
    rw [partBytes, if_neg fun c => by simp [c, restOf] at e]

theorem pointsV_view (hs : SetupOk st) {m : Member (model st) (types st)} {s : deal.Sharing} (hz : s.zero = false)
    (hd : s.degree = st.f) (hlen : s.len.val = dealtLen st) (hT : st.t.val ≤ #(members (env H st π) m)) tl
    (y : F × Dealing (F := F) (types st) × Option (model st).Row) (hi : y.1 ∈ members (env H st π) m) (j : F) (κ : Key)
    (rest : List ℕ) (hl : (H.stream (runOf (planOf H st π m) (env H st π) m).1 0 y.1.val j.val κ (dealtLen st + 36)).length =
      dealtLen st + 36) :
    pointsV H (runOf (planOf H st π m) (env H st π) m).1 (numbers (members (env H st π) m)) s (viewOf H st π m tl y) j.val κ
      rest = ((restOf st rest).bind (checked (planOf H st π m) (env H st π) m y.1 j y.2.1 κ)).map rowList := by
  have := points_checked hs.2.2.2.2 (dealers (env H st π) m).card hz hlen (nodes_nodup hs (dom_sub _) hT hi) j y.2.1 κ rest hl
  simp only [pointsV, viewOf, hd, nodes_eq hi, List.map_map, Function.comp_def, cast_residues, List.map_id']
  exact this

/-- The verdict as a byte. -/
def verdictV : Option Bool → ℕ | none => 0 | some true => 1 | some false => 2

open _root_.Seed.Session (receive sharing) in
theorem received_eq (hs : SetupOk st) {m : Member (model st) (types st)} (hl : m.last = some .deal) {keys b ps x}
    (h : Reads H st (runOf (planOf H st π m) (env H st π) m).1 2 keys b ps x) (hf : Fits H π.me x) {s : deal.Sharing}
    (hz : s.zero = false) (hd : s.degree = st.f) (hlen : s.len.val = dealtLen st) (hT : st.t.val ≤ #(members (env H st π) m))
    (h1 : 1 ≤ π.me) (h2 : π.me ≤ st.n.val) {i : F} (hi : i ∈ members (env H st π) m)
    (hst : ∀ κ, (H.stream (runOf (planOf H st π m) (env H st π) m).1 0 i.val (π.me : F).val κ (dealtLen st + 36)).length =
      dealtLen st + 36) :
    receivedV st.n.val π.me [residues (rowList (sharing (planOf H st π m) (env H st π) m π.me).1)] (sumsV st)
      (fun h c => (if c.length < 1568 then none else pointsV H (runOf (planOf H st π m) (env H st π) m).1
        (numbers (members (env H st π) m)) s h π.me (H.decaps (H.kemExpanded (env H st π).seed) (c.take 1568))
        (c.drop 1568)).map fun y => [residues y]) x i.val =
    (receive (planOf H st π m) (env H st π) m (inboxOf H st π m x) i).map fun z =>
      (viewOf H st π m (fun _ => (0, ∅)) (i, z.1), verdictV z.2) := by
  have hn := hs.2.1
  have mv : (π.me : F).val = π.me := val_cast (by omega)
  have nd : (0 :: following st.f.val (members (env H st π) m) i).Nodup := nodes_nodup hs (dom_sub _) hT hi
  unfold receivedV holdV receive
  rw [cast_val]
  rcases e : x i with _ | y
  · simp [inboxOf, e]
  simp only [Option.bind_some, sumsV]
  by_cases c : y.parts.length = st.n.val
  swap
  · simp [inboxOf, e, bodyOf, hl, c]
  rw [if_pos c]
  rcases eu : unpackF y.body ((st.f.val + 1) * 36) with _ | l
  · simp [inboxOf, e, bodyOf, hl, c, eu]
  obtain ⟨p, hp, ei, rfl⟩ := (h.inbox _ _).1 e
  obtain ⟨-, ll, pk⟩ := unpackF_some eu
  obtain ⟨d, hX, d1, rc⟩ : ∃ d : Dealing (F := F) (types st), inboxOf H st π m x i = some (.deal d, (msgOf b.val p).part.map
      (partOf st ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i)), none) ∧
      d.1 = digestsOf H st (msgOf b.val p).parts ∧ responses (members (env H st π) m) i d = chunks l (st.f.val + 1) :=
    ⟨_, by simp only [inboxOf, e, bodyOf, hl, c, eu, Option.bind_some, if_true, Option.map_some], rfl,
      responses_chunks nd (digestsOf H st (msgOf b.val p).parts) ll⟩
  have pd := parties_digests (H := H) hn c
  rw [← d1] at pd
  rw [hX]
  simp only [Option.map_some]
  have hid : (planOf H st π m).id (runOf (planOf H st π m) (env H st π) m) i d = (msgOf b.val p).id := by
    rcases h.shape p hp with ⟨a, -⟩ | ⟨a, -⟩
    · rw [a, c, ← pd, ← pk (span_lt _ _), ← chunks_flatten l _ ll, ← rc, ← h.pt_val hn hp, ei, List.flatMap_map]; rfl
    · rw [a] at c; have := hs.1; simp at c; omega
  have v : ∀ o, viewOf H st π m (fun _ => (0, ∅)) (i, d, o) = (i.val, (msgOf b.val p).id, (msgOf b.val p).parts,
      (chunks l (st.f.val + 1)).map residues, o.map fun x => [residues (rowList x)], 0, []) := fun o => by
    simp only [viewOf, hid, pd, rc, numbers, rising_empty, List.map_nil]
  rw [if_neg (not_not.2 hi)]
  by_cases c1 : i = π.me
  · rw [if_pos (by rw [c1, mv]), if_pos (show i = (env H st π).me from c1), Option.map_some, v]; rfl
  rw [if_neg (fun k => c1 (by rw [← k, cast_val])), if_neg (show ¬ i = (env H st π).me from c1)]
  rcases ec : (msgOf b.val p).part with _ | z
  · simp only [Option.map_none, Option.filter_none, Option.map_some, v]; rfl
  have zb : ∀ t ∈ z, t < 256 := by
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 ec; exact span_lt _ _
  have fit : (planOf H st π m).part (some (partOf st ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i) z)) =
      d.1 (env H st π).me := by
    have := hf i _ e z ec
    rw [← pd, List.getElem?_map] at this
    obtain ⟨a, ha, this⟩ := Option.map_eq_some_iff.1 this
    obtain rfl : (π.me : F) = a := by
      simp only [parties, List.getElem?_map, List.getElem?_range' (show π.me - 1 < st.n.val by omega), Option.map_some,
        Option.some.injEq] at ha
      rw [← ha]; congr 1; omega
    exact (congrArg H.part (partOf_bytes hs.2.2.2.2 _ zb)).trans this.symm
  simp only [Option.map_some, Option.filter_some, fit, decide_true, if_true, v]
  have key : (if z.length < 1568 then none else pointsV H (runOf (planOf H st π m) (env H st π) m).1
      (numbers (members (env H st π) m)) s (i.val, (msgOf b.val p).id, (msgOf b.val p).parts,
        (chunks l (st.f.val + 1)).map residues, none, 0, []) π.me (H.decaps (H.kemExpanded (env H st π).seed) (z.take 1568))
        (z.drop 1568)) = (checked (planOf H st π m) (env H st π) m i (env H st π).me d
        ((planOf H st π m).kem.decaps ((planOf H st π m).kem.keygen (env H st π).seed).2
          (partOf st ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i) z).1)
        (partOf st ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i) z).2).map rowList := by
    have bad : ∀ κ [Decidable ((π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i)], checked (planOf H st π m) (env H st π) m i (env H st π).me d κ
        (if (π.me : F) ∈ 0 :: following st.f.val (members (env H st π) m) i then some 0 else none) = none := fun κ _ =>
      if_neg fun k => by
        have := k.1
        rw [planOf, nodes_list, List.mem_toFinset] at this
        change _ ↔ (π.me : F) ∈ _ at this
        split at this <;> simp_all
    have := pointsV_view hs hz hd hlen hT (fun _ => (0, ∅)) (i, d, none) hi π.me
      (H.decaps (H.kemExpanded (env H st π).seed) (z.take 1568)) (z.drop 1568) (hst _)
    rw [v, mv] at this
    unfold partOf
    split
    · rw [if_neg (by omega)]; dsimp only; rw [bad]; rfl
    · rw [if_pos (by omega)]
      refine this.trans ?_
      cases restOf st (z.drop 1568)
      · dsimp only; rw [bad]; rfl
      · rfl
  simp only [key]
  generalize checked (planOf H st π m) (env H st π) m i (env H st π).me d _ _ = r
  cases r <;> rfl

/-! ## The tally -/

theorem sayers_eq (hn : st.n.val ≤ 128) {m : Member (model st) (types st)} (hl : m.last = some .state) {run keys b ps x}
    (h : Reads H st run 3 keys b ps x) {ms : List U16} (hm : nats ms = numbers (members (env H st π) m)) {i : F}
    (hi : i ∈ members (env H st π) m) (d : Dealing (F := F) (types st)) (v : Bool) :
    sayers ms ps b.val ((rising (members (env H st π) m)).idxOf i)
        ((planOf H st π m).id (runOf (planOf H st π m) (env H st π) m) i d) (verdictV (some v)) =
      numbers (said (planOf H st π m) (env H st π) m (inboxOf H st π m x) i d v) := by
  have lm : ms.length = #(members (env H st π) m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  generalize hid : (planOf H st π m).id (runOf (planOf H st π m) (env H st π) m) i d = id
  have mem : ∀ p ∈ ps, p.sender ∈ ms ↔ pt p.sender ∈ members (env H st π) m := fun p hp => by
    have := h.range p hp
    rw [pt, fv, ← mem_numbers (by omega), ← hm, nats, List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq]
  unfold sayers numbers
  rw [rising_eq (M := said _ _ _ _ _ _ _) (l := (ps.filter fun p => p.sender ∈ ms ∧ saidV ms.length (msgOf b.val p).body
      ((rising (members (env H st π) m)).idxOf i) id = verdictV (some v)).map fun p => pt p.sender)
    ((h.rises hn).sublist (List.filter_sublist.map _)) fun j => ?_, List.map_map]
  · exact List.map_congr_left fun p hp => (h.pt_val hn (List.mem_of_mem_filter hp)).symm
  have say : ∀ s : List ℕ, saidV ms.length s ((rising (members (env H st π) m)).idxOf i) id = verdictV (some v) ↔
      (if s.length = 49 * #(members (env H st π) m) ∧ i ∈ members (env H st π) m ∧
        (s.getD (49 * (rising (members (env H st π) m)).idxOf i) 0 = 1 ∨
          s.getD (49 * (rising (members (env H st π) m)).idxOf i) 0 = 2) then
        some (decide (s.getD (49 * (rising (members (env H st π) m)).idxOf i) 0 = 1),
          digIn s (49 * (rising (members (env H st π) m)).idxOf i + 1)) else none) = some (v, id) := fun s => by
    rw [saidV, lm]
    generalize s.getD (49 * (rising (members (env H st π) m)).idxOf i) 0 = a
    generalize digIn s (49 * (rising (members (env H st π) m)).idxOf i + 1) = g
    cases v <;> simp only [verdictV, hi, true_and] <;> split_ifs <;> simp_all
    omega
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, said, mem_filter, hid, say]
  constructor
  · rintro ⟨p, ⟨hp, a, c⟩, rfl⟩
    exact ⟨(mem p hp).1 a, _, none, none, by simp only [inboxOf, h.at hn hp, Option.bind_some, bodyOf, hl]; rfl, c⟩
  · rintro ⟨a, y, u, w, e, c⟩
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p, hp, rfl, rfl⟩ := (h.inbox _ _).1 hz
    simp only [bodyOf, hl, Option.some.injEq, Prod.mk.injEq, _root_.Seed.Session.Body.state.injEq] at e
    exact ⟨p, ⟨hp, (mem p hp).2 a, (congrFun e.1 i).trans c⟩, rfl⟩

theorem numbers_filter (M : Finset F) (P : ℕ → Bool) : (numbers M).filter P = numbers {j ∈ M | P j.val} := by
  rw [numbers, numbers, List.filter_map, rising_eq (M := {j ∈ M | P j.val}) ((rising_rises M).filter (P ∘ ZMod.val))
    fun j => by simp [mem_rising]]

/-- The machine's tally of the statements x. -/
noncomputable def tallyOf (H : Calls) (st : setup.Setup) (π : Process) (m : Member (model st) (types st)) (x : F → Option Message) (i : F) :
    ℕ × Finset F := match m.held i with
  | some d => (#(said (planOf H st π m) (env H st π) m (inboxOf H st π m x) i d.1 true),
      @erase F (fun a b => propDecidable (a = b)) (said (planOf H st π m) (env H st π) m (inboxOf H st π m x) i d.1 false) i)
  | none => (0, ∅)

theorem tallied_eq (hn : st.n.val ≤ 128) {m : Member (model st) (types st)} (hl : m.last = some .state) {run keys b ps x}
    (h : Reads H st run 3 keys b ps x) {ms : List U16} (hm : nats ms = numbers (members (env H st π) m)) {y}
    (hy : y ∈ present (rising (members (env H st π) m)) m.held) :
    talliedV ms ps b.val (viewOf H st π m (fun _ => (0, ∅)) y) = viewOf H st π m (tallyOf H st π m x) y := by
  obtain ⟨a, e⟩ := mem_present.1 hy
  have hi := mem_rising.1 a
  have ix : (nats ms).idxOf? y.1.val = some ((rising (members (env H st π) m)).idxOf y.1) := by
    rw [hm, ← idxOf_numbers, List.idxOf?_eq_some_iff]
    have : y.1.val ∈ numbers (members (env H st π) m) := List.mem_map_of_mem a
    exact ⟨List.idxOf_lt_length_of_mem this, List.getElem_idxOf _, fun j hj => List.not_of_lt_findIdx hj |> fun c => by simpa using c⟩
  have s1 := sayers_eq hn hl h hm hi y.2.1 true
  have s2 := sayers_eq hn hl h hm hi y.2.1 false
  simp only [verdictV] at s1 s2
  simp only [talliedV, viewOf, ix, s1, s2, tallyOf, e, numbers_length, numbers_filter, Nat.zero_add, Prod.mk.injEq, true_and]
  rw [numbers, rising_empty, List.map_nil, List.nil_append]
  congr 1
  ext j
  simp [(ZMod.val_injective 3329).eq_iff, and_comm]

theorem flatMap_none {β γ : Type} (L : List (F × β)) (a : F) (A : List γ) (h : a ∉ L.map (·.1)) :
    (L.flatMap fun y => if y.1 = a then A else []) = [] :=
  List.flatMap_eq_nil_iff.2 fun y hy => if_neg fun c => h (List.mem_map.2 ⟨y, hy, c⟩)

theorem flatMap_one {β γ : Type} {L : List (F × β)} (hn : (L.map (·.1)).Nodup) {a : F} {b : β} (h : (a, b) ∈ L)
    (A : List γ) : (L.flatMap fun y => if y.1 = a then A else []) = A := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hn
  rw [List.flatMap_append, List.flatMap_cons, flatMap_none s a A hn.1.1, flatMap_none t a A hn.1.2]; simp

theorem present_nodup {α : Type} {l : List F} (h : Rises l) (x : F → Option α) : ((present l x).map (·.1)).Nodup := by
  rw [present_fst]; exact h.nodup.filter _

open _root_.Seed.Session (parts) in
/-- The part to another member is its ciphertext, then the rest. -/
theorem part_split (hL : Laws H) {m : Member (model st) (types st)} (hv : Inv H st π m) {j : F}
    (hj : j ∈ members (env H st π) m) (hne : j ≠ π.me) :
    ∃ c r, parts (planOf H st π m) (env H st π) m j = some (c, r) ∧ c.length = 1568 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hj).2
  refine ⟨_, _, by
    rw [_root_.Seed.Session.parts, if_pos (by simp only [mem_erase]; exact ⟨hne, hj⟩), _root_.Seed.Session.capsule, hk, Option.map_some, Option.map_some], ?_⟩
  exact hL.2.1 _ _ (hv.joined j k hk).2.2.1

theorem rest_length (h : PlanOk st.plan) (r : Option (Point (model st) (types st))) : (restBytes r).length ≤ 2 ^ 28 := by
  have := dealtLen_le h
  cases r with
  | none => simp [restBytes]
  | some y => rw [restBytes, Option.map_some, Option.getD_some, packF_length, point_length h, packedLen]; omega

open _root_.Seed.Session (parts) in
theorem answers_eq (hn : st.n.val ≤ 128) (hL : Laws H) {m : Member (model st) (types st)} (hv : Inv H st π m)
    (h2 : π.me ≤ st.n.val) (tl : F → ℕ × Finset F)
    (ht : ∀ i, (∀ j ∈ (tl i).2, j ∈ members (env H st π) m ∧ j ≠ i) ∧ (m.held i = none → tl i = (0, ∅))) :
    (((present (rising (members (env H st π) m)) m.held).map (viewOf H st π m tl)).flatMap fun h =>
      if h.1 = π.me ∧ h.2.2.2.2.2.2.length ≤ st.f.val then
        answersV (H.drawKey π.seed π.me (runOf (planOf H st π m) (env H st π) m).1 1)
          ((parties st).map fun j => partBytes (parts (planOf H st π m) (env H st π) m j)) h.2.2.2.2.2.2 else []) =
    (present (parties st) fun j => if j ∈ (tl π.me).2 ∧ #(tl π.me).2 ≤ st.f.val then
      (parts (planOf H st π m) (env H st π) m j).map fun y =>
        ((env H st π).dealCoins (runOf (planOf H st π m) (env H st π) m) j, y.2) else none).flatMap
      fun y => y.1.val :: (keyBytes y.2.1 ++ Log.frame (restBytes y.2.2)) := by
  have mv : (π.me : F).val = π.me := val_cast (by omega)
  rw [List.flatMap_map, List.flatMap_congr (g := fun y : F × _ => if y.1 = (π.me : F) then (if #(tl π.me).2 ≤ st.f.val then
      answersV (H.drawKey π.seed π.me (runOf (planOf H st π m) (env H st π) m).1 1)
        ((parties st).map fun j => partBytes (parts (planOf H st π m) (env H st π) m j)) (numbers (tl π.me).2) else [])
      else []) fun y _ => by
    by_cases c : y.1 = π.me
    · simp only [viewOf, c, mv, numbers_length, true_and, if_true]
    · rw [if_neg c, if_neg fun k => c (by rw [← k.1]; exact (cast_val _).symm)]]
  rcases e : m.held π.me with _ | d
  · rw [flatMap_none _ _ _ fun c => by
      obtain ⟨y, hy, c⟩ := List.mem_map.1 c
      have := (mem_present.1 hy).2
      rw [c, e] at this; cases this]
    simp [(ht _).2 e, present]
  rw [flatMap_one (present_nodup (rising_rises _) _) (mem_present.2 ⟨mem_rising.2 (hv.held _ (by rw [e]; rfl)), e⟩)]
  split
  swap
  · simp [present, *]
  rename_i c
  rw [present_congr (parties_rises hn) (rising_rises (tl π.me).2) (y := fun j => some
      ((env H st π).dealCoins (runOf (planOf H st π m) (env H st π) m) j,
        ((parts (planOf H st π m) (env H st π) m j).map (·.2)).getD none)) fun j a => ?_,
    present_total _ _ _ fun _ _ => rfl, List.flatMap_map, answersV, numbers, List.flatMap_map]
  · refine List.flatMap_congr fun j hj => ?_
    obtain ⟨a, b⟩ := (ht _).1 j (mem_rising.1 hj)
    obtain ⟨u, r, e, l⟩ := part_split hL hv a b
    rw [parties_getD hn _ _ (dom_sub _ a), e, partBytes, if_pos l, List.drop_left' l]; rfl
  · rw [mem_rising]
    by_cases k : j ∈ (tl π.me).2
    · obtain ⟨a, b⟩ := (ht _).1 j k
      obtain ⟨u, r, e, l⟩ := part_split hL hv a b
      simp [k, c, e, (mem_parties hn).2 (dom_sub _ a)]
    · simp [k]

/-! ## The answers -/

theorem answerTo_sub {b : List ℕ} {j a : ℕ} {y} (e : answerTo b j a = some y) : ∀ t ∈ y.2, t ∈ b := by
  induction a using answerTo.induct b j with
  | case1 a h1 h2 =>
    rw [answerTo, if_pos h1, if_pos h2] at e
    cases e
    exact fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)
  | case2 a h1 h2 ih => rw [answerTo, if_pos h1, if_neg h2] at e; exact ih e
  | case3 a h1 => rw [answerTo, if_neg h1] at e; cases e

/-- Whether the coins and the rest in an answer to j reopen the part under a held post. -/
def reopenV (H : Calls) (run : Dig) (ms : List ℕ) (keys : List (List ℕ)) (s : deal.Sharing) (h : HeldV) (j : ℕ) (κ : Key)
    (rest : List ℕ) : Bool :=
  let c := H.encaps (keys.getD (ms.idxOf j) []) κ
  (if H.part (c.1 ++ rest) = h.2.2.1.getD (j - 1) 0 then pointsV H run ms s h j c.2 rest else none).isSome

theorem settled_eq [varve.Ext] (hH : CallsAre H) (hL : Laws H) (hs : SetupOk st) {m : Member (model st) (types st)}
    (hv : Inv H st π m) (hl : m.last = some .answer) {run keys b ps x} (h : Reads H st run 4 keys b ps x) {fr s}
    (hf : FrameIs H st π m fr s) {y} (hy : y ∈ present (rising (members (env H st π) m)) m.held) :
    settledV (reopenV H (dig fr.run) (nats fr.members.val) (fr.keys.val.map octets) s) x (viewOf H st π m m.tally y) =
      viewOf H st π m (fun i => ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i,
        reopens (planOf H st π m) (env H st π) m (inboxOf H st π m x) i j d.1})) y := by
  have hn := hs.2.1
  obtain ⟨a, e⟩ := mem_present.1 hy
  have hi := mem_rising.1 a
  have big := usize_big
  have dl := dealtLen_le hs.2.2.2.2
  have sm : ∀ j ∈ members (env H st π) m, j.val < 256 := fun j hj => by have := (mem_committee hn).1 (dom_sub _ hj); omega
  unfold settledV
  rw [show (((viewOf H st π m m.tally y).1 : ℕ) : F) = y.1 from cast_val _]
  rcases ex : x y.1 with _ | z
  · simp only [viewOf, Prod.mk.injEq, true_and]
    congr 1
    exact (filter_true_of_mem fun j _ ⟨d, _, u, v, w, r, k, c, _⟩ => by simp [inboxOf, ex] at c).symm
  obtain ⟨p, hp, -, rfl⟩ := (h.inbox _ _).1 ex
  simp only [numbers_filter, show (viewOf H st π m m.tally y).2.2.2.2.2.2 = numbers (m.tally y.1).2 from rfl]
  refine congrArg (fun S => (_, _, _, _, _, _, numbers S)) (filter_congr fun j hj => ?_)
  obtain ⟨jm, -⟩ := (hv.told _).1 j hj
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (mem_dom.1 jm).2
  have hX : inboxOf H st π m x y.1 = some (.answer fun j => (answerTo (msgOf b.val p).body j.val 0).bind fun y =>
      (restOf st y.2).map (y.1, ·), none, none) := by simp only [inboxOf, ex, Option.bind_some, bodyOf, hl]
  have ro : ∀ κ rest, (∀ t ∈ rest, t < 256) →
      (reopenV H (dig fr.run) (nats fr.members.val) (fr.keys.val.map octets) s (viewOf H st π m m.tally y) j.val κ rest ↔
      ∃ r ∈ restOf st rest, (planOf H st π m).part (some ((H.encaps k.1 κ).1, r)) = y.2.1.1 j ∧
        (checked (planOf H st π m) (env H st π) m y.1 j y.2.1 (H.encaps k.1 κ).2 r).isSome) := fun κ rest hr => by
    have cl := hL.2.1 k.1 κ (hv.joined j k hk).2.2.1
    have pv := pointsV_view hs hf.zero hf.deg hf.len (hv.enough (by rw [hl]; decide)).1 m.tally y hi j (H.encaps k.1 κ).2 rest
      (hf.run ▸ stream_length hH fr.run (sm _ hi) (sm _ jm) _ (by omega))
    rw [reopenV, hf.key j k hk, hf.run, hf.members, pv,
      show (viewOf H st π m m.tally y).2.2.1 = (parties st).map y.2.1.1 from rfl, parties_getD hn _ _ (dom_sub _ jm)]
    rcases er : restOf st rest with _ | r
    · simp
    have : (planOf H st π m).part (some ((H.encaps k.1 κ).1, r)) = H.part ((H.encaps k.1 κ).1 ++ rest) := by
      rw [← restOf_bytes hs.2.2.2.2 hr er]; exact congrArg H.part (if_pos cl)
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', this, Option.bind_some]
    split <;> simp [*]
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  refine not_congr ⟨fun c => ?_, ?_⟩
  · obtain ⟨u, hu, c⟩ := (Option.any_eq_true _ _).1 c
    obtain ⟨r, hr, c1, c2⟩ := (ro u.1 u.2 fun t ht => span_lt _ _ t (answerTo_sub hu t ht)).1 c
    exact ⟨y.2, e, _, none, none, (u.1, r), k, hX, by simp [hu, Option.mem_def.1 hr], hk, c1, c2⟩
  · rintro ⟨d, hd, g, u, v, r, k', c0, c1, c2, c3, c4⟩
    obtain rfl : y.2 = d := Option.some.inj (e.symm.trans hd)
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans c2)
    rw [hX] at c0
    cases c0
    obtain ⟨u, hu, c1⟩ := Option.bind_eq_some_iff.1 c1
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 c1
    exact (Option.any_eq_true _ _).2 ⟨u, hu, (ro u.1 u.2 fun t ht => span_lt _ _ t (answerTo_sub hu t ht)).2 ⟨r', hr, c3, c4⟩⟩

end Refine.Seed.Session.Proof
