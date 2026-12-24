import MoulinTables.Proof.Two.Wire.Ends.Relay.Known

/-! # The hosts below the two sides, and the walk along released positions -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {α : Type}

variable (g C C' Q key)
theorem below_post (z : Bytes) (t) : lawWith (below (R := R) g C C') (post (.inl z)) t = .pure (g z, t) :=
  (lawWith_call ..).trans (below_hash g C C' z t)
theorem below_early (c : Code p α) (V : Vault p) (t) : lawWith (below (R := R) g C C') (c.serve (early (fun z => post (.inl z)) key) V) t =
    (lawWith (beside g (half key)) c V).map (·, t) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [serve_seq, serve_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · simp only [early, lawWith_map]; erw [below_post]; simp only [beside, PMF.pure_map, PMF.pure_bind]; exact ih _ _
    · simp only [early, beside, half]
      split_ifs
      · simp only [lawWith_sample, PMF.bind_map, comp_def, ih]
      · simp only [lawWith_pure, PMF.pure_bind, ih]
theorem below_call (x : Post R) (t) : lawWith (below g C C') (post (.inr x)) t =
    (lawWith (both Table.law (byG g)) (lockBoard C C' x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem above_hash (z : Bytes) (u) : lawWith (above (R := R) g C C' Q key) (pass (.inl z)) u = .pure (g z, u) := by
  simp only [pass, lawWith_call, above, both, ideal', PMF.pure_map]
theorem above_call (x : Call p) (u) : lawWith (above (R := R) g C C' Q key) (pass (.inr x)) u =
    (lawWith (beside g (Vault.answer key)) (Book.step C C' Q x u.2.1) u.2.2).map fun o => (o.1.1, u.1, o.1.2, o.2) := by
  simp only [pass, lawWith_call, above, both, ideal', PMF.map_comp]; rfl
theorem above_via (k : Option Public) (c : Code p α) (T B V) (hk : B.key ≠ none) :
    lawWith (above (R := R) g C C' Q key) (copy k c) (T, B, V) = (lawWith (beside g (echoed key k)) c V).map fun o => (o.1, T, B, o.2) := by
  unfold copy
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z f ih =>
    rw [via_bind, via_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · erw [above_hash]; simp only [beside, PMF.pure_bind]; exact ih _ _
    · have pl (κ l i) : lawWith (above (R := R) g C C' Q key) (pass (.inr (.plus κ l i))) (T, B, V) =
          (Vault.answer key (.plus κ l i) V).map fun o => (o.1, T, B, o.2) := by
        obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
        rw [above_call]; simp only [Book.step, e, act, lawWith_map, PMF.map_comp]; erw [law_vault]; rfl
      cases z with
      | plus => exact (congrArg (PMF.bind · _) (pl ..)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun o => ih _ _)))
      | _ => simp only [beside, echoed, lawWith_pure, PMF.pure_bind]; exact ih _ _
theorem above_copy (F) (x : Call p) (k) (D : Book p) (T B V) (hk : D.key ≠ none → B.key ≠ none) :
    lawWith (above (R := R) g C C' Q key) (copy k (Book.step C F Q x D)) (T, B, V) =
      (lawWith (beside g (echoed key k)) (Book.step C F Q x D) V).map fun o => (o.1, T, B, o.2) := by
  by_cases e : D.key = none
  · simp only [copy, Book.step, e]
    cases x with
    | key =>
      dsimp only; split_ifs
      · simp only [via_pure, lawWith_pure, PMF.pure_map]
      · simp only [via_map, vault, via_call, lawWith_map, lawWith_call, beside, echoed, lawWith_pure, PMF.pure_map]
    | _ => simp only [via_pure, lawWith_pure, PMF.pure_map]
  · exact above_via g C C' Q key k _ T B V (hk e)
/-- The translator picks as the party does. -/
theorem above_picks (W : Desk R) (hW : ∀ k ∈ W.book.key, k = key.pub) (l T B V) (hk : W.book.key ≠ none → B.key ≠ none) :
    lawWith (above (R := R) g C C' Q key) (copy none (W.picks l)) (T, B, V) =
      (lawWith (beside g (half key)) (W.picks l) V).map fun o => (o.1, T, B, o.2) := by
  cases l with
  | step v =>
    cases e : W.book.key with
    | none => simp only [Desk.picks, e, Option.elim, copy, via_pure, lawWith_pure, PMF.pure_map]
    | some k =>
      obtain rfl := hW k e
      rw [above_via g C C' Q key _ _ T B V (hk (by simp [e]))]
      simp only [Desk.picks, e, Option.elim]
      congr 1
      generalize List.range v.steps.sum = is
      induction is generalizing V with
      | nil => rfl
      | cons i is ih =>
        have : lawWith (beside g (echoed key none)) (pick key.pub v.list v.toss i) V = lawWith (beside g (half key)) (pick key.pub v.list v.toss i) V := by
          cases hx : v.list.positions[i]? with
          | none => simp only [pick, hx, lawWith_pure]
          | some x => rw [law_pick' g key (h := echoed key none) (fun _ _ _ _ => rfl) hx, law_pick' g key (h := half key) (fun _ _ _ _ => rfl) hx]
        simp only [List.mapM_cons, lawWith_seq, lawWith_map, this, ih, lawWith_pure]
  | _ => simp only [Desk.picks, copy, via_pure, lawWith_pure, PMF.pure_map]

/-! ## The walk -/
def askR (j : p.Party) (v : View p) (M : Notes R) (i : Fin 16) : Relay R (Notes R) :=
  if Released v i ∧ (v.list.signers \ C).erase j ⊆ M.who (.step v) then
    (fun z => { M with answers := update M.answers v (update (M.answers v) i z) }) <$> pass (.inr (.ask v.list.coin))
  else pure M
variable {g C C' Q key} {B : Book p} {V : Vault p} {M : Notes R} {v : View p} {j : p.Party}
theorem law_ask {n r x c} (hk : B.key ≠ none) (hr : B.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hy : r.ready[r.asked]? = some c)
    (a : ¬ r.passed) : lawWith (beside g (Vault.answer key)) (Book.step C C' Q (.ask n) B) V = .pure ((some (told key V x.attempt c),
      { B.note n { r with asked := r.asked + 1, passed := (told key V x.attempt c).2.isSome } with
        passed := if (told key V x.attempt c).2.isSome then insert x.attempt B.passed else B.passed }), V) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, e, act, hr, Option.elim, hx, hy, if_neg a, lawWith_map]
  erw [law_vault]; exact PMF.pure_map ..
theorem ask_refused {n} (a : ∀ r, B.records n = some r → r.passed ∨ r.ready.length ≤ r.asked) : Book.step C C' Q (.ask n) B = pure (none, B) := by
  unfold Book.step
  cases B.key with
  | none => rfl
  | some k =>
    simp only [act]
    cases hr : B.records n with
    | none => rfl
    | some r =>
      simp only [Option.elim]
      split
      · next x c _ hc => exact if_pos ((a r hr).resolve_right (not_le.2 (List.getElem?_eq_some_iff.1 hc).1))
      · rfl
theorem ask_idle {i : Fin 16} (h : ¬ (Released v i ∧ (v.list.signers \ C).erase j ⊆ M.who (.step v)) ∨
    ∀ r, B.records v.list.coin = some r → r.passed ∨ r.ready.length ≤ r.asked) (hM : M.answers v i = none) (T) :
    lawWith (above g C C' Q key) (askR C j v M i) (T, B, V) = .pure (M, T, B, V) := by
  rw [askR]
  split_ifs with e
  · rw [lawWith_map]; erw [above_call]
    rw [ask_refused (h.resolve_left fun u => u e)]
    simp only [lawWith_pure, PMF.pure_map, ← hM, update_eq_self]
  · rfl
/-- Nothing is answered. -/
theorem walk_idle (h : ¬ (v.list.signers \ C).erase j ⊆ M.who (.step v) ∨ ∀ r, B.records v.list.coin = some r → r.passed ∨ r.ready.length ≤ r.asked)
    (hM : ∀ i, M.answers v i = none) (l : List (Fin 16)) (T) :
    lawWith (above g C C' Q key) (l.foldlM (askR C j v) M) (T, B, V) = .pure (M, T, B, V) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, lawWith_seq, ask_idle (h.imp_left fun u e => u e.2) (hM i), PMF.pure_bind]; exact ih

variable (g C C' key) in
/-- The state of the walk along the view `v` before position `n`. -/
structure Walked (J : Job R) (v : View p) (V : Vault p) (B₀ : Book p) (M₀ : Notes R) (n : ℕ) (B : Book p) (M : Notes R) : Prop where
  book : ∃ ρ P, B = { B₀ with records := ρ, passed := P }
  stay : Stay B₀ B ∧ B₀.passed ⊆ B.passed
  ideal : Ideal C C' B
  known : Known g key B V M₀.toss (upto v.list.coin (sent v) n)
  record : ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.toss = v.toss ∧ r.ready.length = v.steps.sum
  notes : M = { M₀ with answers := update M₀.answers v fun i => if i < n ∧ Released v i ∧ J.Live v i then some (J.number v i, J.answer v i) else none }
  passed : ∀ (i : Fin 16) x z, M.answers v i = some (x, some z) → attemptAt v i ∈ B.passed
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {W : Desk R} {cs : List Chal} (pk : Picked g key V v cs) {B₀ : Book p} {M₀ : Notes R}
  (hk : B₀.key ≠ none) (all : (v.list.signers \ C).erase j ⊆ M₀.who (.step v))
include ok hC hf pk hk all
theorem walk_one (i : Fin 16) (h : Walked g C C' key (listJob key W V v.list cs) v V B₀ M₀ i B M) (T) :
    ∃ B' M', lawWith (above g C C' Q key) (askR C j v M i) (T, B, V) = .pure (M', T, B', V) ∧
      Walked g C C' key (listJob key W V v.list cs) v V B₀ M₀ (i + 1) B' M' := by
  obtain ⟨r, hr, rl, rt, rn⟩ := h.record
  set J := listJob key W V v.list cs with hJ
  have an (k) : M.answers v k = if k < i ∧ Released v k ∧ J.Live v k then some (J.number v k, J.answer v k) else none := by
    rw [h.notes]; simp only [update_self, Fin.lt_def]
  have sl : sent v ≤ v.steps.sum := (List.dropLast_sublist _).sum_le_sum fun _ _ => Nat.zero_le _
  have b := h.known _ r hr
  have tv : v.toss = V.coins v.list.coin := by rw [← rt, b.toss.1, rl]
  have idle (a : ¬ Released v i ∨ r.passed) (a' : ¬ (Released v i ∧ J.Live v i)) : ∃ B' M', lawWith (above g C C' Q key) (askR C j v M i) (T, B, V) =
      .pure (M', T, B', V) ∧ Walked g C C' key J v V B₀ M₀ (i + 1) B' M' := by
    refine ⟨B, M, ask_idle (a.imp (fun u e => u e.1) fun u r' e => .inl (by rwa [← Option.some.inj (hr.symm.trans e)])) (by simp [an]) T,
      h.book, h.stay, h.ideal, h.known.shift fun n r' c => ?_, h.record, h.notes.trans ?_, h.passed⟩
    · simp only [upto]
      split_ifs with e
      · obtain rfl : r' = r := Option.some.inj (by rw [← c, e, hr])
        refine ⟨by omega, by omega, fun u => ?_⟩
        have := a.resolve_right u
        simp only [Released] at this; omega
      · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
    · congr 2; funext k
      refine if_congr (and_congr_left fun u => ⟨Nat.lt_succ_of_lt, fun e => lt_of_le_of_ne (Nat.le_of_lt_succ e) fun z => a' ?_⟩) rfl rfl
      rwa [← z]
  by_cases hi : Released v i
  swap
  · exact idle (.inl hi) fun e => hi e.1
  by_cases np : r.passed
  · refine idle (.inr np) fun e => b.undead (rl ▸ ((job_live pk hi.2.le).1 e.2).2) ⟨np, b.under.1.trans ?_⟩
    have := hi.1; simp only [upto, if_true]; omega
  obtain ⟨x, hx, px⟩ := picked_at pk hi.2
  have hx' : r.list.positions[i.val]? = some x := by rw [rl, hx]
  have hy := List.getElem?_eq_getElem (show i.val < r.ready.length from rn ▸ hi.2)
  replace hy : r.ready[i.val]? = some (cs.getD i 0) := hy.trans (pickAt_unique hx px (by have := b.ready _ _ hy; rwa [rl, rt] at this)).symm
  obtain ⟨ra, kn⟩ := h.known.ask h.ideal.1 hr ⟨hi.1, rn ▸ hi.2⟩ np hx' hy
    (if (told key V x.attempt (cs.getD i 0)).2.isSome then insert x.attempt B.passed else B.passed)
  have lv : J.Live v i := (job_live pk hi.2.le).2 ⟨tv, by have := b.live np; rwa [ra, rl] at this⟩
  have bk : B.key ≠ none := by obtain ⟨ρ, P, e⟩ := h.book; rw [e]; exact hk
  have hxa : r.list.positions[r.asked]? = some x := by rw [ra]; exact hx'
  have hya : r.ready[r.asked]? = some (cs.getD i 0) := by rw [ra]; exact hy
  have law := law_ask (g := g) (C := C) (C' := C') (Q := Q) (key := key) (V := V) bk hr hxa hya np
  have gs : Goes g key (Vault.answer key) C C' Q B V (.ask v.list.coin) _ _ V :=
    .ask (z := told key V x.attempt (cs.getD i 0)) hr hxa hya np ((PMF.mem_support_pure_iff ..).2 rfl)
  have sub : B.passed ⊆ if (told key V x.attempt (cs.getD i 0)).2.isSome then insert x.attempt B.passed else B.passed := by
    split_ifs; exacts [Set.subset_insert .., le_rfl]
  have law' : lawWith (above g C C' Q key) (askR C j v M i) (T, B, V) = .pure
      ({ M with answers := update M.answers v (update (M.answers v) i (some (told key V x.attempt (cs.getD i 0)))) }, T,
        { B.note v.list.coin { r with asked := r.asked + 1, passed := (told key V x.attempt (cs.getD i 0)).2.isSome } with
          passed := if (told key V x.attempt (cs.getD i 0)).2.isSome then insert x.attempt B.passed else B.passed }, V) := by
    rw [askR, if_pos ⟨hi, by rw [h.notes]; exact all⟩, lawWith_map]; erw [above_call]
    rw [law, PMF.pure_map, PMF.pure_map]
  refine ⟨_, _, law', ?_, ⟨h.stay.1.trans (.note hr rfl rfl), h.stay.2.trans sub⟩, goes_ideal ok hC hf h.ideal gs, kn,
    ⟨_, (note_records ..).trans (if_pos rfl), rl, rt, rn⟩, ?_, fun k y z e => ?_⟩
  · obtain ⟨ρ, P, e⟩ := h.book; subst e; exact ⟨_, _, rfl⟩
  · rw [h.notes]
    simp only [update_self, update_idem]
    congr 2; funext k
    by_cases z : k = i
    · subst z; rw [update_self, if_pos ⟨Nat.lt_succ_self _, hi, lv⟩, job_told hx]
    · rw [update_of_ne z]
      exact if_congr (and_congr_left' ⟨Nat.lt_succ_of_lt, fun e => lt_of_le_of_ne (Nat.le_of_lt_succ e) fun u => z (Fin.ext u)⟩) rfl rfl
  · simp only [update_self] at e
    by_cases u : k = i
    · subst u
      rw [update_self] at e
      show _ ∈ ite _ _ _
      rw [Option.some.inj e, attemptAt_at hx]; exact Set.mem_insert ..
    · rw [update_of_ne u] at e; exact sub (h.passed k y z e)
theorem walk (l : List (Fin 16)) (n : ℕ) (hl : l.map Fin.val = List.range' n l.length)
    (h : Walked g C C' key (listJob key W V v.list cs) v V B₀ M₀ n B M) (T) :
    ∃ B' M', lawWith (above g C C' Q key) (l.foldlM (askR C j v) M) (T, B, V) = .pure (M', T, B', V) ∧
      Walked g C C' key (listJob key W V v.list cs) v V B₀ M₀ (n + l.length) B' M' := by
  induction l generalizing n B M with
  | nil => exact ⟨B, M, rfl, h⟩
  | cons i l ih =>
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hl
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨B₁, M₁, a, b⟩ := walk_one (Q := Q) ok hC hf pk hk all i h T
    obtain ⟨B₂, M₂, c, d⟩ := ih _ hl b
    exact ⟨B₂, M₂, by rw [List.foldlM_cons, lawWith_seq, a, PMF.pure_bind]; exact c, by rwa [List.length_cons, ← add_assoc, add_right_comm]⟩

end MoulinTables.Two.Wire.Ends.Relay
