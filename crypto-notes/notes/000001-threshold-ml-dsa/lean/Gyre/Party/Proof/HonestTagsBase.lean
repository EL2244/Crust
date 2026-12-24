import Gyre.Party.Proof.HonestFrames
import Gyre.Party.Proof.Formats
/-! # An honest batch: rows of equal pieces, interpolation, and tags -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

/-! ## Rows of equal pieces -/
theorem length_flatMap_const {α β : Type} (F : α → List β) (n : ℕ) : ∀ l : List α, (∀ x ∈ l, (F x).length = n) →
    (l.flatMap F).length = n * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp), length_flatMap_const F n l fun x hx => h x (by simp [hx]),
      List.length_cons]; ring
theorem cut_flatMap {α : Type} (F : α → Bytes) (n : ℕ) : ∀ (l : List α), (∀ x ∈ l, (F x).length = n) → ∀ (pre post : Bytes) (k : ℕ)
    (hk : k < l.length), cut (pre ++ l.flatMap F ++ post) (pre.length + n * k) n = F l[k]
  | [], _, _, _, _, hk => by simp at hk
  | a :: l, h, pre, post, 0, _ => by
    simp only [cut, List.flatMap_cons, Nat.mul_zero, Nat.add_zero, List.append_assoc, List.drop_left, List.getElem_cons_zero]
    exact List.take_left' (h a (by simp))
  | a :: l, h, pre, post, k + 1, hk => by
    have := cut_flatMap F n l (fun x hx => h x (by simp [hx])) (pre ++ F a) post k (by simpa using hk)
    rw [List.length_append, h a (by simp)] at this
    rw [List.flatMap_cons, ← List.append_assoc pre, show pre.length + n * (k + 1) = pre.length + n + n * k by ring, this]
    rfl
theorem mapM_some {α β : Type} (g : α → Option β) (h : α → β) : ∀ l : List α, (∀ x ∈ l, g x = some (h x)) → l.mapM g = some (l.map h)
  | [], _ => rfl
  | a :: l, e => by rw [List.mapM_cons, e a (by simp), mapM_some g h l fun x hx => e x (by simp [hx])]; rfl
theorem filter_ne_length {l : List ℕ} (nd : l.Nodup) {i : ℕ} (hi : i ∈ l) : (l.filter (· ≠ i)).length + 1 = l.length := by
  have : l.filter (· ≠ i) = l.erase i := by rw [nd.erase_eq_filter]; congr; funext x; by_cases h : x = i <;> simp [h]
  rw [this, List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega
theorem filter_ne_le {l : List ℕ} (nd : l.Nodup) (i : ℕ) : l.length ≤ (l.filter (· ≠ i)).length + 1 := by
  by_cases hi : i ∈ l
  · exact (filter_ne_length nd hi).ge
  · rw [List.filter_eq_self.2 fun x hx => by simpa using fun e : x = i => hi (e ▸ hx)]; omega
/-- The place of `i` in a rising list once `j` has left it. -/
theorem place_without : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {i j : ℕ}, i ∈ l → j ∈ l → i ≠ j →
    (l.filter (· ≠ j))[l.idxOf i - if j < i then 1 else 0]? = some i
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, rise, i, j, hi, hj, ne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 rise
    by_cases ej : a = j
    · subst ej
      have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left ne
      have keep : l.filter (· ≠ a) = l := List.filter_eq_self.2 fun x hx => by simpa using (h1 x hx).ne'
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, h1 i hi', if_true,
        List.idxOf_cons_ne _ (Ne.symm ne), Nat.succ_sub_one]
      simp only [ne_eq] at keep
      rw [keep]; exact List.getElem?_idxOf hi'
    · have hj' : j ∈ l := (List.mem_cons.1 hj).resolve_left (Ne.symm ej)
      by_cases ei : a = i
      · subst ei
        simp [List.filter_cons, ej]
      · have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm ei)
        have ih := place_without h2 hi' hj' ne
        have pos : j < i → 1 ≤ l.idxOf i := fun lt => by
          obtain _ | ⟨b, l⟩ := l
          · simp at hi'
          · by_cases eb : b = i
            · subst eb
              rcases List.mem_cons.1 hj' with e | e
              · omega
              · have := (List.pairwise_cons.1 h2).1 j e; omega
            · rw [List.idxOf_cons_ne _ eb]; omega
        have e : (a :: l).idxOf i - (if j < i then 1 else 0) = (l.idxOf i - if j < i then 1 else 0) + 1 := by
          rw [List.idxOf_cons_ne _ ei]; split_ifs with c
          · have := pos c; omega
          · omega
        rw [e, List.filter_cons_of_pos (by simpa using ej), List.getElem?_cons_succ]; exact ih

/-! ## Interpolation on shares -/
theorem through_take (P : List ℕ) (v : List (List Fq)) (x n : ℕ) : through P v x n = through P (v.take P.length) x n := by
  have : P.zip v = P.zip (v.take P.length) := by
    apply List.ext_getElem <;> simp
  simp only [through, this]
theorem getD_pt (v : List Two) (a c : ℕ) : (v.map (pt a)).getD c 0 = (v.getD c 0).1.eval (a : Fq) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[c]? <;> simp [pt]
theorem through_pt {P : List ℕ} (h : Points P) {v : List Two} (low : ∀ a ∈ v, a.1.natDegree < P.length) (x : ℕ) :
    through P (P.map fun a => v.map (pt a)) x v.length = v.map (pt x) := by
  rw [through_interp h.1 (by simp)]
  apply List.ext_getElem (by simp)
  intro c h1 h2
  have hc : c < v.length := by simpa using h2
  have : v[c].1 = interp P (P.map fun a => v.map (pt a)) c := by
    refine Lagrange.eq_interpolate_of_eval_eq _ h.injOn ?_ fun a ha => ?_
    · rw [List.toFinset_card_of_nodup h.1]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast low _ (List.getElem_mem hc))
    · rw [entry_map _ (List.mem_toFinset.1 ha), getD_pt, List.getD_eq_getElem _ _ hc]
  simp [← this, pt]

/-! ## Tags -/
theorem Cast.Fine.small (hK : K.Fine O) {l : List ℕ} (h : l.Sublist K.L) :
    l.length < 256 ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, 0 < x ∧ x < 256 ∧ x ∈ K.L :=
  ⟨by have := h.length_le; have := hK.few; omega, hK.rise.sublist h,
    fun x hx => have := hK.range x (h.subset hx); ⟨by omega, by omega, h.subset hx⟩⟩
theorem length_tag (hK : K.Fine O) (i l : ℕ) (y : Bytes) : (K.tag O i l y).length = 32 := hK.sound.short.2.2.2.2.2.2.2 ..
theorem length_tags (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) (y : Bytes) : (K.tags O i y).length = 32 * (K.L.length - 1) := by
  rw [Cast.tags, length_flatMap_const _ 32 _ fun x _ => length_tag hK .., ← filter_ne_length hK.nodup hi]; rfl
/-- The senders other than `l`, each with its tag for `l` on its own statement. -/
def Cast.relayed (O : Oracles) (K : Cast) (Y : ℕ → Bytes) (l : ℕ) : Bytes :=
  putParties (K.L.filter (· ≠ l)) ++ (K.L.filter (· ≠ l)).flatMap fun j => K.tag O j l (Y j)
theorem length_relayed (hK : K.Fine O) (Y : ℕ → Bytes) (l : ℕ) : (K.relayed O Y l).length = 1 + 33 * (K.L.filter (· ≠ l)).length := by
  rw [Cast.relayed, List.length_append, length_putParties, length_flatMap_const _ 32 _ fun x _ => length_tag hK ..]; ring
theorem tagsFor_all (hK : K.Fine O) {d : Lead} (hm : d.members = K.L) (pre Y : ℕ → Bytes) (s : ℕ) (hs : ∀ j ∈ K.L, (pre j).length = s)
    {l : ℕ} (hl : l ∈ K.L) : d.tagsFor (K.L.map fun j => (j, pre j ++ K.tags O j (Y j))) s l = K.relayed O Y l := by
  simp only [Lead.tagsFor, Cast.relayed, List.filter_map, List.map_map, List.flatMap_map, Function.comp_def, List.map_id', hm]
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨hj, ne⟩ := List.mem_filter.1 hj
  have ne : l ≠ j := fun e => by simp [e] at ne
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (place_without hK.rise hl hj ne)
  have := cut_flatMap (K.tag O j · (Y j)) 32 _ (fun x _ => length_tag hK ..) (pre j) [] _ lt
  rw [List.append_nil, hs j hj, e] at this
  exact this
theorem proofs_relayed (hK : K.Fine O) (pre : Bytes) (Y : ℕ → Bytes) (l : ℕ) (r : Run) (hr : r.members = K.L) :
    Member.proofs r (pre ++ K.relayed O Y l) pre.length = some ((K.L.filter (· ≠ l)).map fun j => (j, K.tag O j l (Y j))) := by
  obtain ⟨h1, h2, h3⟩ := hK.small (List.filter_sublist (p := (· ≠ l)) (l := K.L))
  have hp : parties (pre ++ K.relayed O Y l) pre.length r.members = some (K.L.filter (· ≠ l)) := by
    rw [Cast.relayed, ← List.append_assoc, hr]; exact parties_putParties _ _ h1 h2 h3
  have hl : (pre ++ K.relayed O Y l).length = pre.length + 1 + (1 + 32) * (K.L.filter (· ≠ l)).length := by
    rw [List.length_append, length_relayed hK]; ring
  simp only [Member.proofs, hp, Option.bind_eq_bind, Option.bind_some, List.find?_cons, hl, decide_true, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro k k1 k2
  have hk : k < (K.L.filter (· ≠ l)).length := by simpa using k2
  have := cut_flatMap (fun j => K.tag O j l (Y j)) 32 _ (fun x _ => length_tag hK ..) (pre ++ putParties (K.L.filter (· ≠ l))) [] k hk
  rw [List.append_nil, List.length_append, length_putParties, ← Nat.add_assoc, List.append_assoc] at this
  simp only [List.getElem_mapIdx, List.getElem_map, Cast.relayed, this]
theorem vouched_tag (hK : K.Fine O) {i j : ℕ} {y : Member} (hy : K.Is O i y) (ne : j ≠ i) (Y : Bytes) : y.Vouched O j (K.tag O j i Y) Y := by
  refine ⟨hy.me ▸ ne, ?_⟩
  rw [if_pos (length_tag hK ..)]
  simp only [Cast.tag, Cast.key, Member.made, hy.me, hy.seed, hy.batch]
/-- All other members count, if each statement is the one that the member expects. -/
theorem count_all (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) {y : Member} (hy : K.Is O i y) (Y : ℕ → Bytes) :
    1 + ((K.L.filter (· ≠ i)).map fun j => (j, K.tag O j i (Y j))).countP (fun a => decide (y.Vouched O a.1 a.2 (Y a.1))) = K.L.length := by
  rw [List.countP_eq_length.2, List.length_map, ← filter_ne_length hK.nodup hi, add_comm]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  exact decide_eq_true (vouched_tag hK hy (by simpa using (List.mem_filter.1 hj).2) _)
theorem statement_eq {i : ℕ} {y : Member} (hy : K.Is O i y) (V : Bytes) (P : Plan Fq) (locked : Bool) (n kind : ℕ) (hk : kind ≠ 7)
    (body : Bytes) : y.statement O (K.run O i V P locked n) kind body = K.stmt O V kind body := by
  simp only [Member.statement, Cast.run, Cast.stmt, hy.batch, if_neg hk]
theorem quorum_all (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) {y : Member} (hy : K.Is O i y) (V : Bytes) (P : Plan Fq) (locked : Bool)
    (n kind : ℕ) (hk : kind ≠ 7) : y.Quorum O (K.run O i V P locked n) kind (K.relayed O (fun _ => K.stmt O V kind (zeros 64)) i) := by
  refine ⟨_, proofs_relayed hK [] _ i _ rfl, ?_⟩
  rw [statement_eq hy _ _ _ _ _ hk, count_all hK hi hy fun _ => K.stmt O V kind (zeros 64), hy.task]
  exact hK.many.2
/-- The part of a member in the message that opens `v`: `f` vectors of others, and all tags. -/
def Cast.opener (O : Oracles) (K : Cast) (V : Bytes) (kind : ℕ) (v : List Two) (l : ℕ) : Bytes :=
  let base := ((K.L.take (K.B.f + 1)).filter (· ≠ l)).take K.B.f
  putParties base ++ base.flatMap (fun j => pack (v.map (pt j))) ++
    K.relayed O (fun j => K.stmt O V kind (O.digest 19 (pack (v.map (pt j))))) l
theorem base_spec (hK : K.Fine O) (l : ℕ) : let base := ((K.L.take (K.B.f + 1)).filter (· ≠ l)).take K.B.f
    base.Sublist K.L ∧ base.length = K.B.f ∧ l ∉ base := by
  refine ⟨(List.take_sublist ..).trans (List.filter_sublist.trans (List.take_sublist ..)), ?_,
    fun h => by simpa using (List.mem_filter.1 (List.mem_of_mem_take h)).2⟩
  have h1 := filter_ne_le (hK.nodup.sublist (List.take_sublist (K.B.f + 1) K.L)) l
  have := hK.many
  rw [List.length_take] at h1 ⊢
  omega
theorem length_opener (hK : K.Fine O) (V : Bytes) (kind : ℕ) {v : List Two} (hv : v.length ≤ 2 ^ 24) (l : ℕ) :
    (K.opener O V kind v l).length < 2 ^ 32 - 1 := by
  obtain ⟨-, h2, -⟩ := base_spec hK l
  have h3 : (K.L.filter (· ≠ l)).length ≤ 128 := (List.length_filter_le ..).trans hK.few
  have h4 : K.B.f ≤ 63 := by have := hK.many; have := hK.few; omega
  have h5 : packedLen v.length ≤ 48234496 := by unfold packedLen; omega
  have h6 := Nat.mul_le_mul h5 h4
  simp only [Cast.opener, List.length_append, length_putParties, length_relayed hK]
  rw [length_flatMap_const _ (packedLen v.length) _ fun x _ => by simp [pack_length], h2]
  omega
theorem opened_all (hK : K.Fine O) {i : ℕ} (hi : i ∈ K.L) {y : Member} (hy : K.Is O i y) (V : Bytes) (P : Plan Fq) (locked : Bool)
    (n kind : ℕ) (hk : kind ≠ 7) {v : List Two} (low : ∀ a ∈ v, a.1.natDegree ≤ K.B.f) :
    y.opened O (K.run O i V P locked n) kind (v.map (pt i)) (K.opener O V kind v i) = some (v.map (pt 0)) := by
  obtain ⟨h1, h2, h3⟩ := base_spec hK i
  unfold Cast.opener
  generalize ((K.L.take (K.B.f + 1)).filter (· ≠ i)).take K.B.f = base at h1 h2 h3 ⊢
  obtain ⟨s1, s2, s3⟩ := hK.small h1
  have hf : y.task.who.f = base.length := by rw [hy.task, ← hK.f, h2]
  have each : ∀ x ∈ base, (pack (v.map (pt x))).length = packedLen v.length := fun x _ => by simp [pack_length]
  have hlen : (putParties base ++ base.flatMap fun j => pack (v.map (pt j))).length = 1 + base.length + base.length * packedLen v.length := by
    rw [List.length_append, length_putParties, length_flatMap_const _ _ _ each]; ring
  generalize hY : (fun j => K.stmt O V kind (O.digest 19 (pack (v.map (pt j))))) = Y
  have hp := parties_putParties [] (base.flatMap (fun j => pack (v.map (pt j))) ++ K.relayed O Y i) s1 s2 s3
  have hq := proofs_relayed hK (putParties base ++ base.flatMap fun j => pack (v.map (pt j))) Y i (K.run O i V P locked n) rfl
  rw [hlen] at hq
  rw [List.nil_append, ← List.append_assoc, List.length_nil] at hp
  have hu := mapM_some (fun k => unpack (putParties base ++ (base.flatMap fun j => pack (v.map (pt j))) ++ K.relayed O Y i)
      (1 + base.length + k * packedLen v.length) v.length) (fun k => v.map (pt (base.getD k 0))) (List.range base.length) fun k hk => by
    have hk := List.mem_range.1 hk
    have hc := cut_flatMap _ _ base each (putParties base) (K.relayed O Y i) k hk
    rw [length_putParties, mul_comm] at hc
    have := unpack_pack_at _ _ (v.map (pt base[k])) (by rw [List.length_map]; exact hc) (by
      rw [List.length_append, hlen]; have := Nat.mul_le_mul_right (packedLen v.length) hk.le; omega)
    rw [List.getD_eq_getElem _ _ hk]
    simpa using this
  have hv : (List.range base.length).map (fun k => v.map (pt (base.getD k 0))) ++ [v.map (pt i)] =
      (base ++ [i]).map fun a => v.map (pt a) := by
    rw [List.map_append]; congr 1
    apply List.ext_getElem (by simp)
    intro k k1 _
    have : k < base.length := by simpa using k1
    simp [this]
  have pts : Points (base ++ [i]) := points_of_le (by
      rw [List.nodup_append]; exact ⟨s2.imp ne_of_lt, by simp, fun a ha b hb e => h3 (by simp at hb; exact hb ▸ e ▸ ha)⟩)
    fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (s3 a ha).2.1
      · have := hK.range i hi; simp at ha; omega
  have ht := through_pt pts (v := v) fun a ha => by have := low a ha; simp [h2]; omega
  have hc := count_all hK hi hy Y
  have hm : (K.run O i V P locked n).members = K.L := rfl
  simp only [Member.opened, hf, List.length_map, hm, hp, hq, hu, hv, ht, hy.me, h3, Option.bind_eq_bind, Option.bind_some, ne_eq,
    not_true_eq_false, or_self, if_false, statement_eq hy _ _ _ _ _ hk]
  rw [← hY] at hc ⊢
  have := hK.many
  simp only [] at hc
  rw [if_pos (by rw [hc]; omega)]
end Gyre.Party
