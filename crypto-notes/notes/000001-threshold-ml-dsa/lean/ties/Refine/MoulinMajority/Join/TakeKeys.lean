import Refine.MoulinMajority.Join.TakeKey
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables)

theorem getD_gotW (pv : (MoulinMajority.Field G × Party G) × Bytes → Bytes) (j : Party G) (old : ℕ) :
    ∀ (ps : List ((MoulinMajority.Field G × Party G) × Bytes)) (pairs : List Bytes),
      (pairs ++ ps.map pv).getD (((gotW ps pairs.length).lookup j).getD old) [] =
        ((ps.map fun z => (z.1.2, pv z)).lookup j).getD ((pairs ++ ps.map pv).getD old [])
  | [], pairs => by simp [gotW]
  | z :: zs, pairs => by
    simp only [gotW, List.map_cons, List.lookup_cons]
    by_cases hj : j = z.1.2
    · subst hj; simp
    · have e : (j == z.1.2) = false := by simpa using hj
      simp only [e]
      have := getD_gotW pv j old zs (pairs ++ [pv z])
      rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
      exact this
theorem gotW_lt (j : Party G) : ∀ (ps : List ((MoulinMajority.Field G × Party G) × Bytes)) (n m : ℕ), (gotW ps n).lookup j = some m →
    m < n + ps.length
  | [], n, m, h => by simp [gotW] at h
  | z :: zs, n, m, h => by
    simp only [gotW, List.lookup_cons] at h
    by_cases hj : j = z.1.2
    · subst hj; simp at h; simp; omega
    · have e : (j == z.1.2) = false := by simpa using hj
      simp only [e] at h
      have := gotW_lt j zs (n + 1) m h
      simp; omega
theorem gotW_none (j : Party G) : ∀ (ps : List ((MoulinMajority.Field G × Party G) × Bytes)) (n : ℕ),
    (gotW ps n).lookup j = none ↔ ∀ z ∈ ps, z.1.2 ≠ j
  | [], n => by simp [gotW]
  | z :: zs, n => by
    simp only [gotW, List.lookup_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hj : j = z.1.2
    · subst hj; simp
    · have e : (j == z.1.2) = false := by simpa using hj
      simp only [e, gotW_none j zs (n + 1)]
      exact ⟨fun h => ⟨Ne.symm hj, h⟩, fun h => h.2⟩
theorem lookup_map_none {β : Type} (v : (MoulinMajority.Field G × Party G) × Bytes → β) (j : Party G) :
    ∀ (ps : List ((MoulinMajority.Field G × Party G) × Bytes)), (ps.map fun z => (z.1.2, v z)).lookup j = none ↔ ∀ z ∈ ps, z.1.2 ≠ j
  | [] => by simp
  | z :: zs => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hj : j = z.1.2
    · subst hj; simp
    · have e : (j == z.1.2) = false := by simpa using hj
      simp only [e, lookup_map_none v j zs]
      exact ⟨fun h => ⟨Ne.symm hj, h⟩, fun h => h.2⟩
theorem getD_gotI (rv : Party G → Bytes) (j : Party G) :
    ∀ (js : List (Party G)) (names : List Bytes), j ∈ js →
      (names ++ js.map rv).getD (((gotI js names.length).lookup j).getD 0) [] = ((js.map fun i => (i, rv i)).lookup j).getD []
  | [], _, h => (List.not_mem_nil h).elim
  | i :: is, names, h => by
    simp only [gotI, List.map_cons, List.lookup_cons]
    by_cases hj : j = i
    · subst hj; simp
    · have e : (j == i) = false := by simpa using hj
      simp only [e]
      have := getD_gotI rv j is (names ++ [rv i]) ((List.mem_cons.1 h).resolve_left hj)
      rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
      exact this

theorem taskPart_same {l l' : Link G} (hS : Same l l') : taskPart X l = taskPart X l' := by
  unfold taskPart; rw [hS.t, hS.parts]
theorem pairW_eq (l : Link G) (H : Here G) (y : Bytes) (kems : List Bytes) (r : KemState G) (h : Host) (ht : l.task = H.l.task)
    (hst : l.party = H.l.party)
    (hK : X.K = k.K) (hseed : h.seed = r.1 (k.host l.party)) (z : (MoulinMajority.Field G × Party G) × Bytes)
    (hsent : (l.sent z.1.2).1 = (H.sent z.1.2).1) (hkem : kems.getD (l.sent z.1.2).2 [] = List.ofFn (H.sent z.1.2).2) :
    pairW k X l y kems r z = pairL X H y h z := by
  rcases z with ⟨⟨fd, j⟩, ct⟩
  unfold pairW pairL k1Parts Host.dec
  simp only at hsent hkem ⊢
  rw [hK, hseed, hsent, hkem, ht, hst]
theorem keys_after (ps : List ((MoulinMajority.Field G × Party G) × Bytes)) (pv pl : (MoulinMajority.Field G × Party G) × Bytes → Bytes)
    (hp : ∀ z ∈ ps, pv z = pl z) (pairs : List Bytes) (oldW : ℕ) (oldL : Bytes) (j : Party G)
    (hold : (∃ z ∈ ps, z.1.2 = j) ∨ pairs.getD oldW [] = oldL ∧ oldW < pairs.length) :
    (pairs ++ ps.map pv).getD (((gotW ps pairs.length).lookup j).getD oldW) [] =
        ((ps.map fun z => (z.1.2, pl z)).lookup j).getD oldL ∧
      ((gotW ps pairs.length).lookup j).getD oldW < (pairs ++ ps.map pv).length := by
  have hm : (ps.map fun z => (z.1.2, pv z)) = ps.map fun z => (z.1.2, pl z) :=
    List.map_congr_left fun z hz => by rw [hp z hz]
  rw [getD_gotW, hm]
  rcases hold with ⟨z, hz, rfl⟩ | ⟨h1, h2⟩
  · have hw : (gotW ps pairs.length).lookup z.1.2 ≠ none := fun h => (gotW_none z.1.2 ps _).1 h z hz rfl
    have hl : (ps.map fun z => (z.1.2, pl z)).lookup z.1.2 ≠ none := fun h => (lookup_map_none pl z.1.2 ps).1 h z hz rfl
    obtain ⟨m, hm'⟩ := Option.ne_none_iff_exists'.1 hw
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hl
    rw [hm', hv]
    refine ⟨rfl, ?_⟩
    have := gotW_lt z.1.2 ps _ m hm'
    simpa using this
  · rcases hw : (gotW ps pairs.length).lookup j with _ | m
    · have hn : ∀ z ∈ ps, z.1.2 ≠ j := (gotW_none j ps _).1 hw
      rw [(lookup_map_none pl j ps).2 hn]
      refine ⟨?_, by simp; omega⟩
      simp only [Option.getD_none]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, ← List.getD_eq_getElem?_getD, h1]
    · have hl : (ps.map fun z => (z.1.2, pl z)).lookup j ≠ none := fun h => by
        have h' := (gotW_none j ps pairs.length).2 ((lookup_map_none pl j ps).1 h)
        rw [hw] at h'; exact absurd h' (by simp)
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hl
      rw [hv]
      refine ⟨rfl, ?_⟩
      have := gotW_lt j ps _ m hw
      simpa using this

theorem runs_after (js : List (Party G)) (rvW rvL : Party G → Bytes) (hr : ∀ i ∈ js, rvW i = rvL i) (names : List Bytes)
    (j : Party G) (hj : j ∈ js) :
    (names ++ js.map rvW).getD (((gotI js names.length).lookup j).getD 0) [] = ((js.map fun i => (i, rvL i)).lookup j).getD [] := by
  rw [getD_gotI rvW j js names hj]
  congr 2
  exact List.map_congr_left fun i hi => by rw [hr i hi]
theorem gotI_lt (j : Party G) : ∀ (js : List (Party G)) (n m : ℕ), (gotI js n).lookup j = some m → m < n + js.length
  | [], n, m, h => by simp [gotI] at h
  | i :: is, n, m, h => by
    simp only [gotI, List.lookup_cons] at h
    by_cases hj : j = i
    · subst hj; simp at h; simp; omega
    · have e : (j == i) = false := by simpa using hj
      simp only [e] at h
      have := gotI_lt j is (n + 1) m h
      simp; omega
end Refine.Moulin
