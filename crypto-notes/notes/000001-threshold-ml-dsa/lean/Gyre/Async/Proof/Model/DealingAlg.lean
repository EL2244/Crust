import Gyre.Async.Proof.Lemmas.Slices

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {keys : List (List A)} {sh : Share A}

theorem committeeOk_spec {r : Committee P} (h : c.committeeOk r = true) :
    r.ps.Nodup ∧ 1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.t ∧ r.t ≤ r.n ∧ 2 * r.n ≤ c.I.N ∧ (r.ps.filter c.cor).length ≤ r.f := by
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, -⟩, h3, h4, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h3, h4, h5, h6, h7⟩

theorem sized (hr : c.committeeOk s.committee = true) : 1 ≤ s.f ∧ 2 * s.f + 1 ≤ s.t ∧ s.t ≤ s.n ∧ 2 * s.n ≤ c.I.N := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := committeeOk_spec hr
  exact ⟨h1, h2, h3, h4⟩

theorem le_N (hr : c.committeeOk s.committee = true) {l : ℕ} (hl : l ≤ s.n) : l ≤ c.I.N := by
  have := (sized hr).2.2.2
  omega

theorem f_le_N (hr : c.committeeOk s.committee = true) : s.f ≤ c.I.N := by
  have := sized hr
  omega

theorem mem_positions {j : ℕ} : j ∈ s.positions ↔ 1 ≤ j ∧ j ≤ s.n := by
  simp only [Sid.positions, List.mem_range'_1]
  omega

theorem positions_nodup : s.positions.Nodup := by
  simp [Sid.positions, List.nodup_range']

theorem positions_length : s.positions.length = s.n := by
  simp [Sid.positions]

theorem members_nodup : s.members.Nodup := positions_nodup.filter _

theorem members_positions {j : ℕ} (h : j ∈ s.members) : j ∈ s.positions := (List.mem_filter.1 h).1

theorem members_bounds {j : ℕ} (h : j ∈ s.members) : 1 ≤ j ∧ j ≤ s.n := mem_positions.1 (members_positions h)

theorem positions_map_get {β : Type} (g : ℕ → β) {j : ℕ} (hj : j ∈ s.positions) : (s.positions.map g)[j - 1]? = some (g j) := by
  have h := mem_positions.1 hj
  have e : 1 + (j - 1) = j := by omega
  simp [Sid.positions, show j - 1 < s.n by omega, e]

theorem members_map_get {β : Type} (g : ℕ → β) {h : ℕ} (hh : h ∈ s.members) :
    (s.members.map g)[s.members.idxOf h]? = some (g h) := by
  have hlt : s.members.idxOf h < s.members.length := List.idxOf_lt_length_iff.2 hh
  rw [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  rfl

theorem positionSet_spec {n : ℕ} {js : List ℕ} : positionSet n js = true ↔ js.Nodup ∧ ∀ j ∈ js, 1 ≤ j ∧ j ≤ n := by
  simp [positionSet, List.all_eq_true]

theorem memberSet_spec {js : List ℕ} : memberSet s js = true ↔ js.Nodup ∧ ∀ j ∈ js, j ∈ s.members := by
  simp [memberSet, List.all_eq_true]

theorem after_spec {n i k : ℕ} (hk : k < n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (after n i k).Nodup ∧ ∀ x ∈ after n i k, 1 ≤ x ∧ x ≤ n ∧ x ≠ i := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · unfold after
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    have h1 : (i + a) % n = (i + b) % n := Nat.add_right_cancel hab
    have h2 : a % n = b % n := Nat.ModEq.add_left_cancel' i h1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  · intro x hx
    unfold after at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have ha' := List.mem_range.1 ha
    have hlt := Nat.mod_lt (i + a) hn
    refine ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt hlt, ?_⟩
    intro he
    have h1 : (i - 1 + (a + 1)) % n = (i - 1 + 0) % n := by
      have e1 : i - 1 + (a + 1) = i + a := by omega
      have e2 : (i + a) % n = i - 1 := by omega
      rw [e1, e2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have h3 : (a + 1) % n = 0 % n := Nat.ModEq.add_left_cancel' (i - 1) h1
    rw [Nat.mod_eq_of_lt (by omega : a + 1 < n), Nat.zero_mod] at h3
    omega

theorem mem_after {n i l : ℕ} (hin : i ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n) (hli : l ≠ i) (hi1 : 1 ≤ i) :
    l ∈ after n i (n - 1) := by
  unfold after
  by_cases h : i < l
  · refine List.mem_map.2 ⟨l - i - 1, List.mem_range.2 (by omega), ?_⟩
    rw [show i + (l - i - 1) = l - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · refine List.mem_map.2 ⟨n - i + l - 1, List.mem_range.2 (by omega), ?_⟩
    rw [show i + (n - i + l - 1) = (l - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyc_spec (hi : i ∈ s.members) : (s.cyc i).Nodup ∧ ∀ l, l ∈ s.cyc i ↔ l ∈ s.members ∧ l ≠ i := by
  obtain ⟨hi1, hin⟩ := members_bounds hi
  obtain ⟨hnd, hin'⟩ := after_spec (n := s.n) (i := i) (k := s.n - 1) (by omega) hi1 hin
  refine ⟨hnd.filter _, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact ⟨by simpa using h2, (hin' l h1).2.2⟩
  · obtain ⟨hl1, hln⟩ := members_bounds h.1
    exact List.mem_filter.2 ⟨mem_after hin hl1 hln h.2 hi1, by simpa using h.1⟩

theorem cyc_length (hi : i ∈ s.members) : (s.cyc i).length = s.m - 1 := by
  obtain ⟨hnd, hmem⟩ := cyc_spec hi
  have hp : (s.cyc i).Perm (s.members.erase i) := by
    rw [List.perm_ext_iff_of_nodup hnd (members_nodup.erase i)]
    intro l
    rw [hmem, members_nodup.mem_erase_iff]
    exact and_comm
  rw [hp.length_eq, List.length_erase_of_mem hi]
  rfl

theorem nOk_spec (h : nOk s i N = true) : N.Nodup ∧ (∀ j ∈ N, j ∈ s.members) ∧ N.length = s.f ∧ i ∉ N := by
  simp only [nOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hl, hi⟩ := h
  exact ⟨(memberSet_spec.1 hs).1, (memberSet_spec.1 hs).2, hl, hi⟩

theorem nextOut_spec (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (hN : nOk s i N = true) :
    nextOut s i N ∉ N ∧ nextOut s i N ∈ s.members ∧ nextOut s i N ≠ i := by
  obtain ⟨-, -, hlen, -⟩ := nOk_spec hN
  obtain ⟨hnd, hmem⟩ := cyc_spec hi
  have hsz := sized hr
  have hex : ∃ l ∈ s.cyc i, l ∉ N := by
    by_contra hc
    have hsub : s.cyc i ⊆ N := fun l hl => by
      by_contra hlN
      exact hc ⟨l, hl, hlN⟩
    have hle := (List.subperm_of_subset hnd hsub).length_le
    rw [cyc_length hi] at hle
    omega
  obtain ⟨l, hl, hlN⟩ := hex
  have hsome : ((s.cyc i).find? fun l => decide (l ∉ N)).isSome := List.find?_isSome.2 ⟨l, hl, by simpa using hlN⟩
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 hsome
  have h1 := List.find?_some hl'
  have h2 := (hmem l').1 (List.mem_of_find?_eq_some hl')
  simp only [decide_eq_true_eq] at h1
  have e : nextOut s i N = l' := by
    unfold nextOut
    rw [hl']
    rfl
  rw [e]
  exact ⟨h1, h2⟩

theorem strPositions_spec (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (hN : nOk s i N = true)
    (v : Val) : (Ctx.strPositions s i N v).Nodup ∧ ∀ x ∈ Ctx.strPositions s i N v, x ∈ s.members ∧ x ≠ i := by
  obtain ⟨hnd, hin, -, hiN⟩ := nOk_spec hN
  obtain ⟨ho, ho1, hoi⟩ := nextOut_spec hr hm hi hN
  have hNs : ∀ x ∈ N, x ∈ s.members ∧ x ≠ i := fun x hx => ⟨hin x hx, fun e => hiN (e ▸ hx)⟩
  unfold Ctx.strPositions
  split
  · refine ⟨?_, fun x hx => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      simp only [List.mem_singleton]
      intro a ha b' hb' e
      subst hb'
      subst e
      exact ho ha
    · rcases List.mem_append.1 hx with hx | hx
      · exact hNs x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨ho1, hoi⟩
  · exact ⟨hnd, hNs⟩

theorem strPositions_length (hN : nOk s i N = true) (v : Val) :
    (Ctx.strPositions s i N v).length = if v.free then s.f + 1 else s.f := by
  obtain ⟨-, -, hlen, -⟩ := nOk_spec hN
  unfold Ctx.strPositions
  split <;> simp [hlen]

theorem zero_N_spec (hr : c.committeeOk s.committee = true) (hN : nOk s i N = true) :
    (0 :: N).Nodup ∧ ∀ x ∈ (0 :: N), x ≤ c.I.N := by
  obtain ⟨hnd, hin, -, -⟩ := nOk_spec hN
  refine ⟨List.nodup_cons.2 ⟨fun h0 => by have := (members_bounds (hin 0 h0)).1; omega, hnd⟩, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Nat.zero_le _
  · exact le_N hr (members_bounds (hin x hx)).2

theorem countP_range'_party (cor : P → Bool) : ∀ (r : List P) (k : ℕ),
    (List.range' (k + 1) r.length).countP (fun j => (r[j - (k + 1)]?).any cor) = r.countP cor
  | [], k => by simp
  | a :: r, k => by
    rw [List.length_cons, List.range'_succ, List.countP_cons, List.countP_cons]
    have ih := countP_range'_party cor r (k + 1)
    have hc : (List.range' (k + 1 + 1) r.length).countP (fun j => ((a :: r)[j - (k + 1)]?).any cor) =
        (List.range' (k + 1 + 1) r.length).countP (fun j => (r[j - (k + 1 + 1)]?).any cor) := by
      apply List.countP_congr
      intro j hj
      have hj' := (List.mem_range'_1.1 hj).1
      have e : j - (k + 1) = (j - (k + 1 + 1)) + 1 := by omega
      rw [e, List.getElem?_cons_succ]
    rw [hc, ih]
    simp

theorem positions_corrupt (hr : c.committeeOk s.committee = true) : s.positions.countP (fun j => !c.honest s j) ≤ s.f := by
  obtain ⟨-, -, -, -, -, hf⟩ := committeeOk_spec hr
  have e : s.positions = List.range' (0 + 1) s.committee.ps.length := rfl
  have h1 : s.positions.countP (fun j => !c.honest s j) =
      (List.range' (0 + 1) s.committee.ps.length).countP (fun j => (s.committee.ps[j - (0 + 1)]?).any c.cor) := by
    rw [e]
    apply List.countP_congr
    intro j hj
    have hj' := List.mem_range'_1.1 hj
    have hj0 : j ≠ 0 := by omega
    rw [List.getElem?_eq_getElem (by omega : j - (0 + 1) < s.committee.ps.length)]
    simp [Ctx.honest, Sid.party, Committee.party, hj0,
      List.getElem?_eq_getElem (by omega : j - 1 < s.committee.ps.length)]
  rw [h1, countP_range'_party, List.countP_eq_length_filter]
  exact hf

theorem corrupt_le (hr : c.committeeOk s.committee = true) {a : List ℕ} (ha : a.Nodup) (has : ∀ x ∈ a, x ∈ s.positions)
    (hc : ∀ x ∈ a, c.honest s x = false) : a.length ≤ s.f := by
  have h1 := (List.subperm_of_subset ha has).countP_le fun j => !c.honest s j
  have h2 : a.countP (fun j => !c.honest s j) = a.length := List.countP_eq_length.2 fun x hx => by simp [hc x hx]
  have h3 := positions_corrupt hr
  omega

theorem honest_of_quorum (hr : c.committeeOk s.committee = true) {a : List ℕ} (ha : a.Nodup)
    (has : ∀ x ∈ a, x ∈ s.positions) (hat : s.t ≤ a.length) : s.f < (a.filter fun j => c.honest s j).length := by
  have h1 := corrupt_le hr (a := a.filter fun j => !c.honest s j) (ha.filter _)
    (fun x hx => has x (List.mem_filter.1 hx).1) fun x hx => by simpa using (List.mem_filter.1 hx).2
  have h2 := List.length_eq_length_filter_add (l := a) fun j => c.honest s j
  have h3 := sized hr
  omega

def KeysOk (s : Sid P A) (keys : List (List A)) : Prop := keys.length = s.n ∧ ∀ g ∈ keys, g.length = s.f + 1

def ShareOk (c : Ctx K A P) (s : Sid P A) (j : ℕ) (sh : Share A) : Prop :=
  ∀ k < s.chunks, (sh.getD k 0).2 * (sh.getD k 0).2 = (sh.getD k 0).2 ∧ Ctx.comOf s j k = some (c.com (sh.getD k 0))

theorem keyOf_len (hk : KeysOk s keys) {l : ℕ} (hl : l ∈ s.positions) : (Ctx.keyOf keys l).length = s.f + 1 := by
  have h := mem_positions.1 hl
  unfold Ctx.keyOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hk.1]; omega)]
  exact hk.2 _ (List.getElem_mem _)

theorem dealPt_isPoly (hN : nOk s i N = true) (v : Val) : IsPoly K s.f (c.dealPt s i prev N keys sh v) := by
  have hlen := strPositions_length hN v
  obtain ⟨-, -, hNl, -⟩ := nOk_spec hN
  by_cases hv : v.free = true
  · have h := interp_isPoly c.I (Ctx.strPositions s i N v) (c.strPt s i prev keys v)
    rw [hlen, if_pos hv, Nat.add_sub_cancel] at h
    have e : c.dealPt s i prev N keys sh v = c.I.interp (Ctx.strPositions s i N v) (c.strPt s i prev keys v) := by
      funext x
      rw [Ctx.dealPt, if_pos hv, Ctx.freePt]
    rw [e]
    exact h
  · have h := interp_isPoly c.I (0 :: N)
      (fun y => if y = 0 then c.dealTot s i prev N keys sh v else c.strPt s i prev keys v y)
    rw [List.length_cons, Nat.add_sub_cancel, hNl] at h
    have e : c.dealPt s i prev N keys sh v = c.I.interp (0 :: N)
        (fun y => if y = 0 then c.dealTot s i prev N keys sh v else c.strPt s i prev keys v y) := by
      funext x
      rw [Ctx.dealPt, if_neg hv]
    rw [e]
    exact h

theorem dealPt_str (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (hN : nOk s i N = true)
    {v : Val} {l : ℕ} (hl : l ∈ Ctx.strPositions s i N v) :
    c.dealPt s i prev N keys sh v l = c.strPt s i prev keys v l := by
  obtain ⟨hnd, hin⟩ := strPositions_spec hr hm hi hN v
  have hl1 := (members_bounds (hin l hl).1).1
  by_cases hv : v.free = true
  · rw [Ctx.dealPt, if_pos hv, Ctx.freePt]
    exact interp_node c.I hnd (fun x hx => le_N hr (members_bounds (hin x hx).1).2) _ hl
  · have hs : Ctx.strPositions s i N v = N := by simp [Ctx.strPositions, hv]
    rw [hs] at hl
    obtain ⟨hnd0, hN0⟩ := zero_N_spec hr hN
    rw [Ctx.dealPt, if_neg hv, interp_node c.I hnd0 hN0 _ (List.mem_cons_of_mem _ hl)]
    have : l ≠ 0 := by omega
    simp [this]

theorem dealPt_zero (hr : c.committeeOk s.committee = true) (hN : nOk s i N = true) (v : Val) :
    c.dealPt s i prev N keys sh v 0 = c.dealTot s i prev N keys sh v := by
  by_cases hv : v.free = true
  · rw [Ctx.dealPt, if_pos hv]
    cases v with
    | a r => rfl
    | mask k => rfl
    | _ => simp [Val.free] at hv
  · obtain ⟨hnd0, hN0⟩ := zero_N_spec hr hN
    rw [Ctx.dealPt, if_neg hv, interp_node c.I hnd0 hN0 _ (List.mem_cons_self ..)]
    simp

theorem claims_dealTot (hsh : ShareOk c s i sh) : c.Claims s i prev (c.dealTot s i prev N keys sh) :=
  fun _ k hk => hsh k hk

theorem getD_map_idxOf {α β : Type} [DecidableEq α] (g : α → β) (d : β) :
    ∀ {L : List α} {a : α}, a ∈ L → (L.map g).getD (L.idxOf a) d = g a
  | [], _, h => absurd h List.not_mem_nil
  | b :: L, a, h => by
    by_cases hab : b = a
    · subst hab
      simp [List.idxOf_cons_self]
    · have ha : a ∈ L := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hab
        · exact h
      have e : (b :: L).idxOf a = L.idxOf a + 1 := by simp [hab]
      rw [e, List.map_cons, List.getD_cons_succ]
      exact getD_map_idxOf g d ha

theorem itemAt_mkItem (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (hN : nOk s i N = true)
    {l : ℕ} {v : Val} (hv : v ∈ c.layout s prev) :
    c.itemAt s i prev N l (c.mkItem s i prev N keys sh l) v = c.dealPt s i prev N keys sh v l - c.strPt s i prev keys v l := by
  unfold Ctx.itemAt
  split_ifs with hs
  · rw [dealPt_str hr hm hi hN hs, sub_self]
  · exact getD_map_idxOf _ _ (List.mem_filter.2 ⟨hv, by simpa using hs⟩)

theorem ptFrom_honest (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (hN : nOk s i N = true)
    {l : ℕ} {v : Val} (hv : v ∈ c.layout s prev) :
    c.ptFrom s i (c.mkHeader s i prev N keys sh) l (Ctx.keyOf keys l) (c.mkItem s i prev N keys sh l) v =
      c.dealPt s i prev N keys sh v l := by
  have h := itemAt_mkItem (keys := keys) (sh := sh) (l := l) hr hm hi hN hv
  change c.strPt s i prev keys v l + c.itemAt s i prev N l (c.mkItem s i prev N keys sh l) v = _
  rw [h, add_sub_cancel]

theorem form_isPoly {d : ℕ} (φ : Form K A Val) (G : Val → ℕ → A) (hG : ∀ v, IsPoly K d (G v)) :
    IsPoly K d (fun x => φ.ev fun v => G v x) := by
  choose a ha using hG
  have hpi : IsPoly K d (fun x => (fun v => G v x : Val → A)) := by
    refine ⟨fun k v => a v k, fun x => ?_⟩
    funext v
    simp only [ha v x, Finset.sum_apply, Pi.smul_apply]
  have h := (hpi.map φ.lin).add (isPoly_const (R := K) d φ.cst)
  simpa [Form.ev] using h

theorem evalAt_isPoly (f : ℕ) (g : List A) : IsPoly K f (c.evalAt f g) := by
  have h := interp_isPoly c.I (List.range (f + 1)) (fun y => g.getD y 0)
  simp only [List.length_range, Nat.add_sub_cancel] at h
  exact h

theorem evalAt_map {f : ℕ} (hN : f ≤ c.I.N) {F : ℕ → A} (hF : IsPoly K f F) (x : ℕ) :
    c.evalAt f ((List.range (f + 1)).map F) x = F x := by
  unfold Ctx.evalAt
  rw [interp_congr c.I (v' := F) (fun m hm => ?_)]
  · exact interp_of_isPoly c.I List.nodup_range (fun l hl => by have := List.mem_range.1 hl; omega) hF
      (by simp) x
  · have := List.mem_range.1 hm
    simp [List.getD_eq_getElem?_getD, List.getElem?_range this]

theorem range_map_evalAt {f : ℕ} {key : List A} (hN : f ≤ c.I.N) (hk : key.length = f + 1) :
    (List.range (f + 1)).map (c.evalAt f key) = key := by
  apply List.ext_getElem (by simp [hk])
  intro m h1 _
  have hm : m < f + 1 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  unfold Ctx.evalAt
  rw [interp_node c.I List.nodup_range (fun l hl => by have := List.mem_range.1 hl; omega) _ (List.mem_range.2 hm)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < key.length)]

theorem headD_range_map {m : ℕ} (F : ℕ → A) : ((List.range (m + 1)).map F).headD 0 = F 0 := by
  simp [List.range_succ_eq_map]

def positionRoots (c : Ctx K A P) (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A))
    (sh : Share A) : List (List (Leaf P A)) :=
  s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
    c.mkRoot s i prev N l (Ctx.keyOf keys l) (c.mkItem s i prev N keys sh l) else []

theorem roots_mkHeader : (c.mkHeader s i prev N keys sh).roots = positionRoots c s i prev N keys sh ++
    [s.members.map fun l => if l = i ∨ c.itemVals s i prev N l = [] then Ctx.totLeaf s (prev.length + 1) i 0 [] else
      Ctx.totLeaf s (prev.length + 1) i l (c.total (c.colW s i prev N (positionRoots c s i prev N keys sh)) s prev
        (c.itemAt s i prev N l (c.mkItem s i prev N keys sh l)))] := rfl

theorem positionRoots_length : (positionRoots c s i prev N keys sh).length = s.n := by
  simp [positionRoots, positions_length]

theorem take_roots_mkHeader : (c.mkHeader s i prev N keys sh).roots.take s.n = positionRoots c s i prev N keys sh := by
  rw [roots_mkHeader, List.take_left' positionRoots_length]

theorem rootOf_mkHeader {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) : Ctx.rootOf (c.mkHeader s i prev N keys sh) l =
    c.mkRoot s i prev N l (Ctx.keyOf keys l) (c.mkItem s i prev N keys sh l) := by
  have hb := members_bounds hl
  rw [Ctx.rootOf, List.getD_eq_getElem?_getD, roots_mkHeader,
    List.getElem?_append_left (by rw [positionRoots_length]; omega), positionRoots, positions_map_get _ (members_positions hl),
    Option.getD_some, if_pos ⟨hl, hli⟩]

theorem shown_mkHeader {k : ℕ} (hk : k < 3) : (c.mkHeader s i prev N keys sh).shown.getD k [] =
    (List.range (s.f + 1)).map fun x => (c.forms s i prev N (c.mkHeader s i prev N keys sh).roots
      (c.mkHeader s i prev N keys sh).masked k).ev fun v => c.dealPt s i prev N keys sh v x := by
  change (((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
      (c.forms s i prev N (c.mkHeader s i prev N keys sh).roots (c.mkHeader s i prev N keys sh).masked k).ev
        fun v => c.dealPt s i prev N keys sh v x) ++ _).getD k [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk), List.getElem?_map,
    List.getElem?_range hk]
  rfl

theorem sigma_mkHeader : (c.mkHeader s i prev N keys sh).shown.getD 3 [] =
    (List.range (s.f + 1)).map fun x => c.score s i (c.mkHeader s i prev N keys sh)
      (c.total (c.weighs s i (c.mkHeader s i prev N keys sh)) s prev fun v => c.dealPt s i prev N keys sh v x) := by
  rw [Ctx.weighs, take_roots_mkHeader]
  rfl

theorem totalAt_mkHeader {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) :
    c.totalAt s i (c.mkHeader s i prev N keys sh) l = some (c.total (c.weighs s i (c.mkHeader s i prev N keys sh)) s prev
      (c.itemAt s i prev N l (c.mkItem s i prev N keys sh l))) := by
  rw [Ctx.weighs, take_roots_mkHeader]
  change (if c.itemVals s i prev N l = [] then _ else
    (((((c.mkHeader s i prev N keys sh).roots.getD s.n [])[s.members.idxOf l]?).filter fun lf =>
      decide (lf = Ctx.totLeaf s (prev.length + 1) i l lf.frag ∧ lf.frag.length = s.f + 1)).map (·.frag))) = some
        (c.total (c.colW s i prev N (positionRoots c s i prev N keys sh)) s prev _)
  split_ifs with he
  · rw [← Slices.total_zero c s prev (c.colW s i prev N (positionRoots c s i prev N keys sh))]
    refine congrArg some (Slices.total_congr c s prev _ fun v _ => ?_)
    simp [Ctx.itemAt, Ctx.mkItem, he]
  · rw [List.getD_eq_getElem?_getD, roots_mkHeader, List.getElem?_append_right positionRoots_length.le, positionRoots_length,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, members_map_get _ hl, if_neg (by simp [hli, he])]
    simp [Ctx.totLeaf, Slices.total_length]

theorem mkRoot_key {l : ℕ} {key item : List A} :
    (c.mkRoot s i prev N l key item)[s.m]? = some (Ctx.keyLeaf s (prev.length + 1) i l (key.headD 0)) := by
  rw [Ctx.mkRoot, List.getElem?_append_right (by simp [Sid.m])]
  simp [Sid.m]

theorem score_isPoly {d : ℕ} (w : ℕ → A) (W : ℕ → A →ₗ[K] A) (G : Val → ℕ → A) (hG : ∀ v, IsPoly K d (G v)) :
    IsPoly K d fun x => weighted w (c.total W s prev fun v => G v x) := by
  simpa [Form.ev, Slices.scoreL_apply] using form_isPoly ⟨Slices.scoreL c s prev w W, 0⟩ G hG

structure HonestWith (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) (keys : List (List A)) (sh : Share A) :
    Prop where
  hd : H = c.mkHeader s i H.prev H.N keys sh
  ros : c.committeeOk s.committee = true
  many : s.t ≤ s.m
  mem : i ∈ s.members
  hkeys : KeysOk s keys
  hN : nOk s i H.N = true
  hshare : ShareOk c s i sh

theorem honest_totalAt {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) :
    c.totalAt s i H l = some (c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l (c.mkItem s i H.prev H.N keys sh l))) := by
  have h := totalAt_mkHeader (c := c) (prev := H.prev) (N := H.N) (keys := keys) (sh := sh) hl hli
  rwa [← hH.hd] at h

theorem honest_keyLeaf {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) :
    (Ctx.rootOf H l)[s.m]? = some (Ctx.keyLeaf s H.b i l ((Ctx.keyOf keys l).headD 0)) := by
  have h := rootOf_mkHeader (c := c) (prev := H.prev) (N := H.N) (keys := keys) (sh := sh) hl hli
  rw [← hH.hd] at h
  rw [h, mkRoot_key]
  rfl

theorem honest_agree {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) :
    c.agree s i H l ((Ctx.keyOf keys l).headD 0) = true := by
  have hs := sigma_mkHeader (c := c) (s := s) (i := i) (prev := H.prev) (N := H.N) (keys := keys) (sh := sh)
  rw [← hH.hd] at hs
  simp only [Ctx.agree, honest_keyLeaf hH hl hli, honest_totalAt hH hl hli, decide_true, Bool.true_and, Option.any_some,
    decide_eq_true_eq, hs, Ctx.score]
  rw [evalAt_map (f_le_N hH.ros) (score_isPoly _ _ _ fun v => dealPt_isPoly hH.hN v), ← Slices.weighted_total_add]
  refine congrArg _ (Slices.total_congr c s H.prev _ fun v hv => ?_)
  rw [Pi.add_apply, itemAt_mkItem hH.ros hH.many hH.mem hH.hN hv]
  exact sub_add_cancel _ _

theorem honest_totalOk {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members) (hli : l ≠ i) :
    c.totalOk s i H l (Ctx.keyOf keys l) (c.mkItem s i H.prev H.N keys sh l) = true := by
  have hs := sigma_mkHeader (c := c) (s := s) (i := i) (prev := H.prev) (N := H.N) (keys := keys) (sh := sh)
  rw [← hH.hd] at hs
  simp [Ctx.totalOk, honest_totalAt hH hl hli, honest_agree hH hl hli, hs, -List.headD_eq_head?_getD,
    -List.getD_eq_getElem?_getD]

theorem honest_pass (hG : c.Good) {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members)
    (hli : l ≠ i) : c.pass s i H l (Ctx.keyOf keys l) (c.mkItem s i H.prev H.N keys sh l) = true := by
  have ht := honest_totalOk hH hl hli
  obtain ⟨hd, hr, hm, hi, hk, hN, hsh⟩ := hH
  generalize H.prev = prev at hd ht ⊢
  generalize H.N = N at hd hN ht ⊢
  subst hd
  unfold Ctx.pass
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨ht, hli, hl, keyOf_len hk (members_positions hl), by simp [Ctx.mkItem, Ctx.mkHeader]⟩, hN⟩,
    rootOf_mkHeader hl hli⟩, fun k hk3 => ?_⟩, ?_⟩
  · rw [shown_mkHeader hk3]
    refine ⟨by simp, ?_⟩
    rw [evalAt_map (f_le_N hr) (form_isPoly _ _ fun v => dealPt_isPoly hN v) l]
    simp only [Form.ev]
    congr 1
    exact hG.forms_dealt _ _ _ _ _ _ _ _ _ fun v hv => (ptFrom_honest hr hm hi hN hv).symm
  · rw [shown_mkHeader (by norm_num), shown_mkHeader (by norm_num), shown_mkHeader (by norm_num)]
    simp only [headD_range_map]
    have hz : (fun v => c.dealPt s i prev N keys sh v 0) = c.dealTot s i prev N keys sh :=
      funext fun v => dealPt_zero hr hN v
    rw [hz]
    exact hG.complete s i prev N _ _ (claims_dealTot hsh)

theorem HonestWith.ptFrom {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} {v : Val}
    (hv : v ∈ c.layout s H.prev) : c.ptFrom s i H l (Ctx.keyOf keys l) (c.mkItem s i H.prev H.N keys sh l) v =
      c.dealPt s i H.prev H.N keys sh v l := by
  have h := ptFrom_honest (keys := keys) (sh := sh) (l := l) hH.ros hH.many hH.mem hH.hN hv
  rwa [← hH.hd] at h

theorem HonestWith.rootOf {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} (hl : l ∈ s.members)
    (hli : l ≠ i) : Ctx.rootOf H l = c.mkRoot s i H.prev H.N l (Ctx.keyOf keys l) (c.mkItem s i H.prev H.N keys sh l) := by
  have h := rootOf_mkHeader (c := c) (prev := H.prev) (N := H.N) (keys := keys) (sh := sh) hl hli
  rwa [← hH.hd] at h

theorem find_place {lvs : List (Leaf P A)} {h : ℕ} (hh : h ∈ lvs.map (·.h)) :
    ∃ lf ∈ lvs, lf.h = h ∧ (lvs.find? fun lf => decide (lf.h = h)) = some lf := by
  obtain ⟨lf, hlf1, hlf2⟩ := List.mem_map.1 hh
  obtain ⟨lf', hlf'⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun lf : Leaf P A => decide (lf.h = h))).2 ⟨lf, hlf1, by simp [hlf2]⟩)
  exact ⟨lf', List.mem_of_find?_eq_some hlf', by simpa using List.find?_some hlf', hlf'⟩

theorem keyFrom_parts (hr : c.committeeOk s.committee = true) {key : List A} {lvs : List (Leaf P A)}
    (hkey : key.length = s.f + 1) (hnd : (lvs.map (·.h)).Nodup) (hin : ∀ lf ∈ lvs, lf.h ∈ s.members)
    (hlen : lvs.length = s.f + 1) (hlf : ∀ lf ∈ lvs, lf.part = c.evalAt s.f key lf.h) : c.keyFrom s lvs = key := by
  have hx : ∀ x, c.I.interp (lvs.map (·.h))
      (fun h => ((lvs.find? fun lf => decide (lf.h = h)).map (·.part)).getD 0) x = c.evalAt s.f key x := by
    intro x
    rw [interp_congr c.I (v' := c.evalAt s.f key) ?_]
    · refine interp_of_isPoly c.I hnd (fun l hl => ?_) (evalAt_isPoly s.f key) (by simp [hlen]) x
      obtain ⟨lf, h1, rfl⟩ := List.mem_map.1 hl
      exact le_N hr (members_bounds (hin lf h1)).2
    · intro h hh
      obtain ⟨lf, h1, h2, h3⟩ := find_place hh
      rw [h3, Option.map_some, Option.getD_some, hlf lf h1, h2]
  calc c.keyFrom s lvs = (List.range (s.f + 1)).map (c.evalAt s.f key) := List.map_congr_left fun x _ => hx x
    _ = key := range_map_evalAt (f_le_N hr) hkey

theorem itemFrom_slices (hr : c.committeeOk s.committee = true) {H : Header P A} {l : ℕ} {x : Val → A}
    {lvs : List (Leaf P A)} (hnd : (lvs.map (·.h)).Nodup) (hin : ∀ lf ∈ lvs, lf.h ∈ s.members)
    (hlen : lvs.length = s.f + 1) (hlf : ∀ lf ∈ lvs, lf.frag = c.slice s H.prev x lf.h) :
    c.itemFrom s i H l lvs = (c.itemVals s i H.prev H.N l).map x := by
  refine List.map_congr_left fun v hv => ?_
  rw [Slices.fromSlices_congr c s H.prev (vec' := c.slice s H.prev x) fun h hh => ?_]
  · refine Slices.fromSlices_slice c s H.prev hr hnd (fun h hh => ?_) (by simpa using hlen) x (List.mem_filter.1 hv).1
    obtain ⟨lf, h1, rfl⟩ := List.mem_map.1 hh
    exact members_bounds (hin lf h1)
  · obtain ⟨lf, h1, h2, h3⟩ := find_place hh
    rw [h3, Option.map_some, Option.getD_some, hlf lf h1, h2]

theorem layout_nodup : (c.layout s prev).Nodup := by
  have inj : ∀ (g : ℕ → Val) (n : ℕ), Function.Injective g → ((List.range n).map g).Nodup :=
    fun g n hg => List.nodup_range.map hg
  unfold Ctx.layout
  split_ifs <;> simp [List.nodup_append, inj _ _ fun _ _ => Val.a.inj, inj _ _ fun _ _ => Val.share.inj,
    inj _ _ fun _ _ => Val.opn.inj, inj _ _ fun _ _ => Val.mask.inj, or_imp, forall_and]

theorem map_itemAt {l : ℕ} {item : List A} (hitem : item.length = (c.itemVals s i prev N l).length) :
    (c.itemVals s i prev N l).map (c.itemAt s i prev N l item) = item := by
  refine List.ext_getElem (by simp [hitem]) fun k h1 h2 => ?_
  have hk : k < (c.itemVals s i prev N l).length := by omega
  have hv := (List.mem_filter.1 (List.getElem_mem hk)).2
  have hnd : (c.itemVals s i prev N l).Nodup := layout_nodup.filter _
  rw [List.getElem_map, Ctx.itemAt, if_neg (by simpa using hv), hnd.idxOf_getElem k hk, List.getD_eq_getElem _ _ h2]

theorem rebuild_of_leaves (hr : c.committeeOk s.committee = true) {H : Header P A} {l : ℕ}
    {key item : List A} {lvs : List (Leaf P A)} (hkey : key.length = s.f + 1)
    (hitem : item.length = (c.itemVals s i H.prev H.N l).length) (hnd : (lvs.map (·.h)).Nodup)
    (hin : ∀ lf ∈ lvs, lf.h ∈ s.members) (hlen : lvs.length = s.f + 1)
    (hlf : ∀ lf ∈ lvs, lf.part = c.evalAt s.f key lf.h ∧
      lf.frag = c.slice s H.prev (c.itemAt s i H.prev H.N l item) lf.h) :
    c.keyFrom s lvs = key ∧ c.itemFrom s i H l lvs = item :=
  ⟨keyFrom_parts hr hkey hnd hin hlen fun lf h => (hlf lf h).1,
    (itemFrom_slices hr hnd hin hlen fun lf h => (hlf lf h).2).trans (map_itemAt hitem)⟩

theorem stubOk_spec {H : Header P A} {l h : ℕ} {lf : Leaf P A} (hok : Ctx.stubOk Faults.none s i H l h lf = true) :
    l ∈ s.members ∧ l ≠ i ∧ h ∈ s.members ∧ Ctx.leafAt s H l h = some lf ∧
      lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h := by
  simp only [Ctx.stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2.1, hok.1.1.2.2, hok.1.2, hok.2⟩

theorem leafOk_stubOk {H : Header P A} {l h : ℕ} {lf : Leaf P A} (hok : c.leafOk Faults.none s i H l h lf = true) :
    Ctx.stubOk Faults.none s i H l h lf = true := by
  simp only [Ctx.leafOk, Bool.and_eq_true] at hok
  exact hok.1.1

theorem leafOk_spec {H : Header P A} {l h : ℕ} {lf : Leaf P A} (hok : c.leafOk Faults.none s i H l h lf = true) :
    l ∈ s.members ∧ l ≠ i ∧ h ∈ s.members ∧ Ctx.leafAt s H l h = some lf ∧
      lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h :=
  stubOk_spec (leafOk_stubOk hok)

theorem leafOk_total {H : Header P A} {l h : ℕ} {lf : Leaf P A} (hok : c.leafOk Faults.none s i H l h lf = true) :
    c.sliceOk s i H l lf.frag = true ∧
      ∃ tot, c.totalAt s i H l = some tot ∧ Ctx.weighCols (c.weighs s i H) lf.frag = evalCol tot h := by
  simp only [Ctx.leafOk, Faults.none, Bool.false_or, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.2, hok.2⟩

theorem leavesOk_spec {H : Header P A} {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.leavesOk Faults.none s i H l lvs = true) :
    (lvs.map (·.h)).Nodup ∧ lvs.length = s.f + 1 ∧ ∀ lf ∈ lvs, c.leafOk Faults.none s i H l lf.h lf = true := by
  simp only [Ctx.leavesOk, Ctx.placesOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.false_eq_true, if_false] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

theorem stubsOk_spec {H : Header P A} {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.stubsOk Faults.none s i H l lvs = true) :
    (lvs.map (·.h)).Nodup ∧ lvs.length = s.f + 1 ∧ (∀ lf ∈ lvs, Ctx.stubOk Faults.none s i H l lf.h lf = true) ∧
      (c.totalAt s i H l).isSome = true := by
  simp only [Ctx.stubsOk, Ctx.placesOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.false_eq_true, if_false] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

theorem stubsOk_of_leavesOk {H : Header P A} {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.leavesOk Faults.none s i H l lvs = true) : c.stubsOk Faults.none s i H l lvs = true := by
  obtain ⟨-, hlen, hlf⟩ := leavesOk_spec hok
  obtain ⟨lf0, h0⟩ := List.exists_mem_of_length_pos (by omega : 0 < lvs.length)
  obtain ⟨-, tot, ht, -⟩ := leafOk_total (hlf lf0 h0)
  simp only [Ctx.leavesOk, Bool.and_eq_true] at hok
  simp only [Ctx.stubsOk, Bool.and_eq_true, List.all_eq_true, ht, Option.isSome_some, and_true]
  exact ⟨hok.1, fun lf h => leafOk_stubOk (hlf lf h)⟩

theorem leafAt_root {H : Header P A} {l h : ℕ} {key item : List A} (hh : h ∈ s.members)
    (hroot : Ctx.rootOf H l = c.mkRoot s i H.prev H.N l key item) :
    Ctx.leafAt s H l h = some (c.mkLeaf s i H.prev H.N l key item h) := by
  rw [Ctx.leafAt, if_pos hh, hroot, Ctx.mkRoot,
    List.getElem?_append_left (by simpa using List.idxOf_lt_length_of_mem hh), members_map_get _ hh]

theorem stub_root {H : Header P A} {l h : ℕ} {key item : List A} {lf : Leaf P A}
    (hroot : Ctx.rootOf H l = c.mkRoot s i H.prev H.N l key item) (hok : Ctx.stubOk Faults.none s i H l h lf = true) :
    lf = c.mkLeaf s i H.prev H.N l key item h := by
  obtain ⟨-, -, hh, hat, -⟩ := stubOk_spec hok
  rw [leafAt_root hh hroot] at hat
  exact (Option.some.inj hat).symm

theorem honest_stubs_agree {H : Header P A} (hH : HonestWith c s i H keys sh) {l : ℕ} {lvs : List (Leaf P A)}
    (hok : c.stubsOk Faults.none s i H l lvs = true) : c.agreeOn s i H l lvs = true := by
  obtain ⟨hnd, hlen, hlf, -⟩ := stubsOk_spec hok
  obtain ⟨lf0, h0⟩ := List.exists_mem_of_length_pos (by omega : 0 < lvs.length)
  obtain ⟨hl, hli, -⟩ := stubOk_spec (hlf lf0 h0)
  rw [Ctx.agreeOn, keyFrom_parts hH.ros (keyOf_len hH.hkeys (members_positions hl)) hnd
    (fun lf h => (stubOk_spec (hlf lf h)).2.2.1) hlen fun lf h => congrArg Leaf.part (stub_root (hH.rootOf hl hli) (hlf lf h))]
  exact honest_agree hH hl hli

theorem pass_spec {H : Header P A} {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) :
    l ≠ i ∧ l ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N l).length ∧
      Ctx.rootOf H l = c.mkRoot s i H.prev H.N l key item := by
  unfold Ctx.pass at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1.1.1.1.2.1, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1, hp.1.1.1.1.2.2.2.2, hp.1.1.2⟩

theorem pass_total {H : Header P A} {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) :
    c.totalOk s i H l key item = true ∧ nOk s i H.N = true := by
  unfold Ctx.pass at hp
  simp only [Bool.and_eq_true] at hp
  exact ⟨hp.1.1.1.1.1, hp.1.1.1.2⟩

theorem totalOk_spec {H : Header P A} {l : ℕ} {key item : List A} (h : c.totalOk s i H l key item = true) :
    c.totalAt s i H l = some (c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l item)) ∧
      (H.shown.getD 3 []).length = s.f + 1 ∧ c.agree s i H l (key.headD 0) = true := by
  simp only [Ctx.totalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem agree_spec {H : Header P A} {l : ℕ} {k : A} (h : c.agree s i H l k = true) :
    (Ctx.rootOf H l)[s.m]? = some (Ctx.keyLeaf s H.b i l k) ∧ ∃ tot, c.totalAt s i H l = some tot ∧
      c.score s i H tot + c.score s i H (c.total (c.weighs s i H) s H.prev fun v => c.stream s H.b i l [k] (.point v)) =
        c.evalAt s.f (H.shown.getD 3 []) l := by
  simpa only [Ctx.agree, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] using h

theorem sliceOk_itemAt {H : Header P A} {l : ℕ} (item : List A) (h : ℕ) :
    c.sliceOk s i H l (c.slice s H.prev (c.itemAt s i H.prev H.N l item) h) = true := by
  simp only [Ctx.sliceOk, Slices.slice_length, decide_true, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Ctx.slice, Ctx.colVals, List.map_map, List.zip_map_right, List.mem_map, List.length_map]
  rintro _ ⟨⟨col, col'⟩, hz, rfl⟩
  have e : col' = col := by
    obtain ⟨k, h1, h2⟩ := List.getElem_of_mem hz
    simp only [List.getElem_zip, Prod.mk.injEq] at h2
    rw [← h2.1, ← h2.2]
  subst e
  refine or_iff_not_imp_left.2 fun hn => ?_
  simp only [Prod.map, id, Function.comp, Opening.evalCol_eq (K := K), Slices.getD_map_elim]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hg' : g < col'.length := by simpa using hg
  cases hv : col'.getD g none with
  | none => simp
  | some v =>
    have hm : some v ∈ col' := by rw [← hv, List.getD_eq_getElem _ _ hg']; exact List.getElem_mem _
    have : l ∈ Ctx.strPositions s i H.N v := by
      by_contra hl
      exact hn (by simpa using ⟨some v, hm, by simpa using hl⟩)
    simp [Ctx.itemAt, this]

theorem pass_leaf {H : Header P A} {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) {h : ℕ}
    (hh : h ∈ s.members) : c.leafOk Faults.none s i H l h (c.mkLeaf s i H.prev H.N l key item h) = true ∧
      c.agree s i H l (key.headD 0) = true := by
  obtain ⟨hli, hl, -, -, hroot⟩ := pass_spec hp
  obtain ⟨ht, -, ha⟩ := totalOk_spec (pass_total hp).1
  refine ⟨?_, ha⟩
  simp only [Ctx.leafOk, Ctx.stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, ht,
    Option.any_some]
  exact ⟨⟨⟨⟨⟨hl, hli, hh⟩, leafAt_root hh hroot⟩, rfl, rfl, rfl, rfl, rfl⟩, sliceOk_itemAt item h⟩,
    Slices.weighCols_slice c s H.prev _ _ h⟩

theorem pass_key {H : Header P A} {l : ℕ} {key item : List A} (hp : c.pass s i H l key item = true) :
    (Ctx.rootOf H l)[s.m]? = some (Ctx.keyLeaf s H.b i l (key.headD 0)) :=
  (agree_spec (totalOk_spec (pass_total hp).1).2.2).1

end Dealing

end Gyre.Async
