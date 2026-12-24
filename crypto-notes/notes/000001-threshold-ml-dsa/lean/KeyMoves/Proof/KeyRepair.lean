import KeyMoves.Proof.KeyFacts

/-! # The move of the keys: repairs and named points -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

theorem cellMove_zero {sg : Sign T} {name} (h : hid D C K j = 0 ∨ hid D C K u = 0) : sg.cellMove D C κ name K j u = 0 := by
  unfold Sign.cellMove
  split
  · rcases h with h | h <;> simp [h]
  · rfl
theorem bound_salt (hH : Injective D.H) {sg : Sign T} {rid} (hp : D.named p = false) (hK : K.Admissible D) : (sg.plan D C κ).bound (saltOf D p rid K u) =
    (hid D C K (K.index p) * hid D C K u) • sg.cell D κ rid := by
  simp only [Sign.plan, saltOf, Design.word_H hH]; exact if_pos ⟨hp, hK⟩
theorem bound_plus (hH : Injective D.H) {sg : Sign T} {rid} (hu : u ∈ C.plus K) : (sg.plan D C κ).bound (saltOf D p rid K u) = 0 := by
  simp only [Sign.plan, saltOf, Design.word_H hH, hid_plus hu, mul_zero, zero_smul, ite_self]
theorem Trace.seat_good (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).seat = some (K, j)) : j ∈ K.all \ K.bad D := by
  obtain ⟨a, b, -⟩ := h.seat_ok hs e
  exact mem_sdiff.2 ⟨Com.mem_all_of_line b, by simp [Com.bad, a, b]⟩
theorem answer_tags {y o s'} (h : Can (answer D s p y) (o, s')) : ∃ j a z, (s.place p).seat = some (y.K, j) ∧
    s'.logs.tags = s.logs.tags ++ [(y.ct.open p, D.H (.answer y z a))] ∧ ∀ ct ∈ a.ct, ct = (s.place p).toward p y.K y.asker := by
  simp only [answer, State.member, State.seat, can_bind, can_guard, can_some?, can_pure] at h
  obtain ⟨_, ⟨⟨K, j⟩, ⟨-, -, e⟩, G, -, rfl⟩, -, rfl, cells, -, h⟩ := h
  cases h
  exact ⟨j, _, _, e, rfl, fun ct hc => by simp only [Option.mem_def] at hc; split_ifs at hc; exact (Option.some.inj hc).symm⟩

theorem planned_answer (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {y} (H : At D C k t st tr s pre (.answer p y)) :
    Planned D C κ k t st tr s (.answer p y) := by
  intro acc K j hK _ hl z _ _ _
  obtain ⟨o, s', can, -⟩ := H.taken acc
  obtain ⟨j', -, -, e, -⟩ := answer_tags can
  obtain ⟨rfl, rfl⟩ : K = y.K ∧ j = j' := by simpa using hK.symm.trans e
  obtain ⟨na, li, -, ad⟩ := H.trace.seat_ok H.mem hK
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hl
  intro ct
  rw [delta_eq hD.names fun kn => by
    have : y.asker ∈ y.K.bad D := by_contra fun n => H.trace.kept_hidden hD.names na (mem_sdiff.2 ⟨Com.mem_all_of_line hx, n⟩) kn
    simp only [Sign.amount, cellMove_zero (.inr (hid_bad hC ad this)), neg_zero]; rfl]
  simp only [Sign.amount, Sign.plan, ofCell, seat_eq hD.names H.trace H.mem hK, show y.K.index p = j from index_eq ad.1 li]

theorem planned_file (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {a} (H : At D C k t st tr s pre (.file p n a)) :
    Planned D C κ k t st tr s (.file p n a) := by
  rintro acc y j K u hy hK rfl ct hct z _ _
  obtain ⟨o, s', can, -⟩ := H.taken acc
  have tag : s.Tagged D y.ct.secret (.answer y (a.ct.map fun _ => p) a) := by
    simp only [step, file, can_bind, can_guard, can_some?] at can
    obtain ⟨-, -, _, e, -, g, -⟩ := can
    cases hy.symm.trans e
    exact g.1
  obtain ⟨na, li, -, ad⟩ := H.trace.seat_ok H.mem hK
  obtain ⟨-, ask, ⟨x, hx, tg⟩, -⟩ := H.trace.asked_ok H.mem hy hK
  rw [if_pos rfl] at ask
  have ix : y.K.index y.ct.target = j := tg ▸ index_eq ad.1 hx
  rw [delta_eq hD.names fun kn => by
    have : j ∈ y.K.bad D := by_contra fun n => by
      obtain ⟨q, out, s₀, s₁, -, -, -, lq, -, v, tags⟩ := Trace.answer_good hD.names H.before hy n tag
      obtain ⟨-, a', z', -, tags', c⟩ := answer_tags (.of_val v)
      have := hD.names (Prod.ext_iff.1 (List.singleton_injective (List.append_cancel_left (tags.symm.trans tags')))).2
      cases this
      obtain rfl := c ct hct
      refine H.trace.kept_hidden hD.names (c := ((s₀.place q).kept y.K u).getD (s₀.place q).count) (Com.good_line lq n).2 (H.trace.seat_good H.mem hK) ?_
      simpa only [Ct.open, Local.toward, ask, li, Option.getD_some, if_true] using kn
    simp only [Sign.amount, ix, cellMove_zero (.inl (hid_bad hC ad this)), neg_zero]; rfl]
  simp only [Sign.amount, Sign.plan, ofCell, seat_eq hD.names H.trace H.mem hK, ix, ask, neg_neg]

theorem lookup_shift (l : List (Key T × Cell T)) (g : Key T → Cell T) (key : Key T) :
    (l.map fun y => (y.1, y.2 + g y.1)).lookup key = (l.lookup key).map (· + g key) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    by_cases e : key = a
    · subst e; simp
    · simp [List.lookup_cons, ih, beq_false_of_ne e]
theorem planned_point (hD : D.Ok e₁ e₂ e₃) (_ : C.Ok D) {name} (_ : At D C k t st tr s pre (.point p name)) :
    Planned D C κ k t st tr s (.point p name) := by
  rintro K j G - - ⟨v, _ | ⟨row, sh⟩⟩ -
  · rfl
  funext u
  by_cases hu : u ∈ C.plus K
  · simp only [namedPoints, Stored.shift, State.shift, Option.map_some, lookup_shift, bound_plus hD.names hu, add_zero,
      Option.map_id']
  · simp only [namedPoints, hu, not_false_eq_true, if_true]

/-- A test of a cell against a listed hash is the same after the move, if the cell moves as the cell under this hash does. -/
theorem meets_shift {σ : Shift T} {sh : Sheet T} {salt c} {d : Cell T} (h : ∀ y ∈ (sh.seals.lookup j).bind (·.lookup u),
    (y = .honest salt → ∀ c', (salt, c') ∈ s.bound → σ.bound salt = d) ∧ ∀ c', y = .named salt c' → d = 0) :
    sh.meets (s.shift σ) j u salt (c + d) = sh.meets s j u salt c := by
  unfold Sheet.meets
  refine decide_eq_decide.2 (exists_congr fun y => and_congr_right fun hy => or_congr (and_congr_right fun e => ?_) ⟨fun e => ?_, fun e => ?_⟩)
  · simp only [State.shift, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, c'⟩, m, rfl, e'⟩
      rw [(h y hy).1 e c' m] at e'
      exact add_right_cancel e' ▸ m
    · exact fun m => ⟨_, m, rfl, by rw [(h y hy).1 e c m]⟩
  · rwa [(h y hy).2 _ e, add_zero] at e
  · rwa [(h y hy).2 _ e, add_zero]
/-- A cell under a salt that the adversary knows does not move. -/
theorem bound_known (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) {salt} (kn : st.Knows D salt) :
    ((signOf (st :: tr)).plan D C κ).bound salt = 0 := by
  simp only [Sign.plan]
  split
  · split
    · rename_i p label _ rid K u e
      split_ifs with c
      · rw [← Design.H_word e nofun] at kn
        rcases h.salt_known hD.names c.1 kn with b | ⟨n', r', w', h2, e', -, ns⟩
        · rw [hid_bad hC c.2 b, mul_zero, zero_smul]
        · rw [cell_unpassed fun hp => ns (h.shut hD.names w' h2 (e' ▸ hp)), smul_zero]
      · rfl
    · rfl
  · rfl
theorem planned_openSeal (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {salt} (H : At D C k t st tr s pre (.openSeal salt)) :
    Planned D C κ k t st tr s (.openSeal salt) := by
  intro acc
  obtain ⟨o, s', can, -⟩ := H.taken acc
  exact bound_known hD hC H.trace ((H.trace.earlier hD.names H.mem).knows (Can.guard can).1)
/-- In a passed run a line outside `C` has listed its own hashes. -/
theorem Trace.seal_good (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr q m r) (e : r.Rows old K) (h8 : 8 ≤ r.step) (hj : j ∉ K.bad D) {y}
    (hy : y ∈ (r.seals.lookup j).bind (·.lookup u)) : ∃ p, K.line j = some (p, p) ∧ y = .honest (saltOf D p r.rid K u) := by
  obtain ⟨hash, hs⟩ := h.seals_listed a e (by omega)
  obtain ⟨-, -, who, hw, -⟩ := h.passed hH a e h8
  obtain ⟨l, hl, hy⟩ := Option.bind_eq_some_iff.1 hy
  have hj' : j ∈ r.sets.2 := by_contra fun n => by simp [hs, lookup_listed, n] at hl
  obtain ⟨w, me, s7, ri, th⟩ := hw ⟨true, j⟩ (by simp [Run.cast, roles, mem_rising, hj']) (by simpa only [Run.Good, e.side.2] using hj)
  have iv := (h.same_rid hH w a (by omega) (by omega) ri).1
  have ro : (who ⟨true, j⟩).2.2.Rows old K := by simpa only [Run.Rows, iv] using e
  have own := (h.own_seals w ro (by omega) (by rw [me])).1
  rw [((h.same_th hH w a (by omega) (by omega) th).2 (by omega)).2.1, hs, me, ri] at own
  rw [hs, lookup_listed, if_pos hj'] at hl
  rw [← Option.some.inj hl, ← (mem_listed.1 own).2, lookup_map_pair] at hy
  refine ⟨_, by simpa only [me, ro.side.2] using (h.fine w).line, ?_⟩
  split_ifs at hy
  exact (Option.some.inj hy).symm
/-- Claims of `f + 1` lines on a sheet show that its run has passed. -/
theorem Trace.sheet_run (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) (hK : K.Admissible D) {sh : Sheet T} {X : Finset ℕ} {g}
    (hX : K.f + 1 ≤ #X) (cl : ∀ j ∈ X, (K, j, D.H (.sheet sh), g) ∈ (s.place p).claims) : ∃ q m r P, Was tr q m r ∧ r.Rows sh.old K ∧ r.step = 10 ∧
      r.rid = sh.rid ∧ r.task = some (.rows r.sets.1 sh.set sh.key P) ∧ r.seals = sh.seals ∧ r.coin = sh.coin := by
  obtain ⟨j, hj, good⟩ : ∃ j ∈ X, j ∉ K.bad D := by
    by_contra! n
    have := (card_le_card n).trans hK.2
    omega
  obtain ⟨q, s', hs', G, ⟨v, _ | ⟨row, sh'⟩⟩, se, ge, -, m⟩ := h.claim_row hH hs (cl j hj) good
  · obtain ⟨-, b, -, e, -⟩ := h.stored_first hH hs' m se ge
    cases hH e
  · obtain ⟨e, -, -, -, q', m', r, P, a, b, c, d, f, g', i, -⟩ := h.stored_row hH hs' m se ge
    cases hH e
    exact ⟨q', m', r, P, a, b, c, d, f, g', i⟩

/-- The tests of a filed cell are the same after the move. -/
theorem cell_tests (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (hK : (s.place p).seat = some (K, u)) {sh : Sheet T}
    {X : Finset ℕ} {g} (hX : K.f + 1 ≤ #X) (cl : ∀ j ∈ X, (K, j, D.H (.sheet sh), g) ∈ (s.place p).claims) {c}
    (hc : c ∈ (s.place p).cells (D.H (.sheet sh)) j) : let σ := (signOf (st :: tr)).plan D C κ; let d := σ.filed p (D.H (.sheet sh)) j
    (D.at p).Comb sh.coin d = 0 ∧ (∀ salt ∈ c.2, sh.meets (s.shift σ) j u salt (c.1 + d) = sh.meets s j u salt c.1) ∧
      sh.meets (s.shift σ) u j (saltOf D p sh.rid K j) (c.1 + d) = sh.meets s u j (saltOf D p sh.rid K j) c.1 := by
  intro σ d
  have hH := hD.names
  obtain ⟨na, li, -, ad⟩ := h.seat_ok hs hK
  obtain ⟨q, m, r, P, w, ro, s10, ri, ta, se, co⟩ := h.sheet_run hH hs ad hX cl
  have fi : d = (hid D C K j * hid D C K u) • (signOf (st :: tr)).cell D κ r.rid := by
    simp only [d, σ, Sign.plan, seat_eq hH h hs hK, Sign.cellMove, Design.word_H hH, ri]
  obtain ⟨old, pr, -⟩ := h.passed hH w ro (by omega)
  have rg := ring_eq h hs hK
  refine ⟨?_, fun salt hs' => meets_shift fun y hy => ?_, meets_shift fun y hy => ?_⟩
  · have := cell_comb (κ := κ) hH h w (by omega) (hid D C K j * hid D C K u)
    rwa [(h.fine w).ring, old, ro.side.1, Design.ring, pr, co, ← fi, ← Design.ring, ← rg] at this
  · by_cases b : j ∈ K.bad D
    · rw [fi, hid_bad hC ad b, zero_mul, zero_smul]
      exact ⟨fun _ _ _ => bound_known hD hC h ((h.cell_origin hH hs hc hK).2 b salt hs'), fun _ _ => rfl⟩
    · obtain ⟨q', lq, rfl⟩ := h.seal_good hH w ro (by omega) b (se ▸ hy)
      refine ⟨fun e _ _ => ?_, fun _ e => nomatch e⟩
      cases e
      rw [bound_salt hH (Com.good_line lq b).2 ad, fi, show K.index q' = j from index_eq ad.1 lq]
  · obtain ⟨q', lq, rfl⟩ := h.seal_good hH w ro (by omega) (mem_sdiff.1 (h.seat_good hs hK)).2 (se ▸ hy)
    refine ⟨fun _ _ _ => ?_, fun _ e => nomatch e⟩
    rw [bound_salt hH na ad, fi, show K.index p = u from index_eq ad.1 li, ri, mul_comm]
theorem planned_testCell (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {sh X} (H : At D C k t st tr s pre (.testCell p sh X j)) :
    Planned D C κ k t st tr s (.testCell p sh X j) := fun _ _ _ hK _ _ hX cl _ hc => cell_tests hD hC H.trace H.mem hK hX cl hc
theorem planned_mend (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {sh X Q} (H : At D C k t st tr s pre (.mend p sh X Q)) :
    Planned D C κ k t st tr s (.mend p sh X Q) := by
  intro K u G hK hG name key hX cl
  have h := H.trace
  have hH := hD.names
  obtain ⟨na, li, -, ad⟩ := h.seat_ok H.mem hK
  obtain ⟨q, m, r, P, w, ro, s10, ri, ta, se, co⟩ := h.sheet_run hH H.mem ad hX cl
  have mv (a b) : (signOf (st :: tr)).cellMove D C κ name K a b = (hid D C K a * hid D C K b) • (signOf (st :: tr)).cell D κ r.rid := by
    simp only [name, Sign.cellMove, Design.word_H hH, ri]
  have fi (j) : ((signOf (st :: tr)).plan D C κ).filed p name j = (hid D C K j * hid D C K u) • (signOf (st :: tr)).cell D κ r.rid := by
    simp only [Sign.plan, seat_eq hH h H.mem hK, mv]
  have ce (y) : ((signOf (st :: tr)).plan D C κ).cells p name y = (hid D C K u * hid D C K y) • (signOf (st :: tr)).cell D κ r.rid := by
    simp only [Sign.plan, seat_eq hH h H.mem hK, mv]
  have rg := ring_eq h H.mem hK
  refine ⟨fun j _ c hc => cell_tests hD hC h H.mem hK hX cl hc, fun acc => ⟨fun y => ?_, ?_⟩⟩
  · obtain ⟨o, s', can, -⟩ := H.taken acc
    have hQ : #Q = K.f + 1 ∧ Q ⊆ K.all := by
      simp only [step, mend, State.member, State.seat, can_bind, can_guard, can_some?, can_pure] at can
      obtain ⟨_, ⟨_, ⟨-, -, e⟩, G', -, rfl⟩, -, -, -, ⟨a, b⟩, -⟩ := can
      cases hK.symm.trans e
      exact ⟨a, fun j hj => let ⟨_, hc, _⟩ := b j hj; (h.cell_origin hH H.mem hc hK).1⟩
    have dg := ((D.ring K).deg_offAt (C.plus K)).smul (Deg.const 0 (hid D C K u • (signOf (st :: tr)).cell D κ r.rid))
    have := (hD.rings _).through_deg (ad.1.lines hQ.2).points (by rw [(hC.plus K ad).2.2, hQ.1]; omega) dg ((D.ring K).pt y)
    rw [ce, rg, mul_comm, mul_smul, funext fi]
    simp only [mul_smul]
    exact this.symm
  · have := (names_eq hH h w (by omega)).1
    rw [ta] at this
    rw [ce, hid_zero hD hC ad, mul_one, Prod.smul_fst, cell_fst ⟨q, m, r, _, _, w, ro, rfl, by omega⟩, ← Option.some.inj this]
    exact (own_eq hH h H.mem hK).trans (by rw [kappa_eq hH h H.mem hK hG, ← key]; rfl)

end KeyMoves
