import HostLayer.QuietLosses
/-! A core with no ask loses sync and syncList once a held note is older than the tag epoch. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w v : World c}
theorem no_session (na : ∀ a b d e f g h, c.ask a b d e f g h = none) {a m md lo hi bi t d} : session E w a m md lo hi bi t d = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun z h => ?_
  replace h := bind_some h; obtain ⟨n, -, h⟩ := h
  replace h := bind_some h; obtain ⟨v, r, h⟩ := h
  replace h := bind_some h; obtain ⟨q, hq, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g, -⟩ := h
  replace r := bind_some r; obtain ⟨v1, s1, r⟩ := r
  replace r := bind_some r; obtain ⟨v2, s2, r⟩ := r
  cases r
  replace s2 := bind_some s2; obtain ⟨_, -, s2⟩ := s2
  replace s2 := bind_some s2; obtain ⟨_, -, s2⟩ := s2
  have e : v.asks = v1.asks := by cases s2; rfl
  replace s1 := bind_some s1; obtain ⟨_, -, s1⟩ := s1
  replace s1 := bind_some s1; obtain ⟨_, -, s1⟩ := s1
  cases s1
  rw [e] at hq
  simp only [World.emit, World.save, getLast?_concat, Option.bind_some] at hq
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨_, -, hy⟩ := Option.bind_eq_some_iff.1 hy
  cases (na ..).symm.trans hy
theorem none_runQ (na : ∀ a b d e f g h, c.ask a b d e f g h = none) (nil : ∀ ch, c.txs (c.mkBlk ch []) = []) (pos : 0 < c.E) {k} (lt : k + c.lag + c.E < 2 ^ 24)
    (sv : ∀ ms w, run E (World.start c) ms = some w → win mde E w .survive = false)
    (sw : ∀ ms w t n y, run E (World.start c) ms = some w → fair mde w = true → w.nodes[t]? = some n → y ∈ held w n → sweep E w y.1 y.2.1 t 0 = true)
    {ms} (qt : any ms noisy = false) (h : (run E (World.start c) ms).any (aged mde · k) = true) : ∃ ms w, any ms noisy = false ∧ run E (World.start c) ms = some w ∧
      win mde E w .sync = true ∧ win mde E w .syncList = true := by
  have go : ∀ j, k + j < 2 ^ 24 → ∃ ms w, any ms noisy = false ∧ run E (World.start c) ms = some w ∧ aged mde w (k + j) = true := fun j => by
    induction j with
    | zero => exact fun _ => let ⟨w, h⟩ := (Option.any_eq_true ..).1 h; ⟨ms, w, qt, h⟩
    | succ j ih =>
      intro l
      obtain ⟨ms, w, qt, r, a⟩ := ih (by omega)
      obtain ⟨t, v, s, a⟩ := aged_step nil (sv ms w r) l a
      exact ⟨ms ++ [.mine t []], v, q_app qt, by unfold run at r ⊢; simp [foldlM_append, r, s], a⟩
  obtain ⟨ms, w, qt, r, h⟩ := go (c.lag + c.E) (by omega)
  simp only [aged, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨fr, ⟨n, t⟩, m, ⟨⟨a, p⟩, e⟩, y, hy, yt⟩ := h
  have hn := mem_zipIdx_iff_getElem?.1 m
  have ep : 0 < tagEpoch c n := Nat.div_pos (by dsimp only at a; omega) pos
  have : ∀ md, synced E w md y.1 y.2.1 y.2.2 t n = false := fun md => by
    refine any_eq_false.2 fun _ _ => Bool.eq_false_iff.1 (any_eq_false.2 fun x mx => ?_)
    dsimp only
    have z : x.epoch = 0 := beq_iff_eq.1 (all_eq_true.1 e x (mem_filter.1 mx).1)
    rw [z, if_neg (by omega)]
    intro h
    have := all_eq_true.1 h t (mem_filter.2 ⟨contains_iff_mem.1 p, decide_eq_true yt⟩)
    simp only [hn, Option.all_some, no_session na] at this
    simp at this; omega
  refine ⟨ms, w, qt, r, ?_, ?_⟩ <;> refine Bool.and_eq_true_iff.2 ⟨fr, any_eq_true.2 ⟨_, m, any_eq_true.2 ⟨y, hy, ?_⟩⟩⟩ <;> rw [sw ms w t n y r fr hn hy, this] <;> simp
end LedgerRules
namespace LedgerRules.ChainCircuits.Boxed
open Safe List SortingForm
variable {P : Par} {Hs : Hist} {mde : Mode}
theorem none_Q [Flo P Hs] {Y : X.Kind P Hs} {lt} (t : StrictTotal lt) (L : Variants.Lv (Y Term (symOps lt)))
    (hP : P.Ok) (pv : P.Live) (law : Law (symOps lt) P Hs) (du : ∀ ok, Decl law ok) (lg : P.lag + P.E + 2 < 2 ^ 24) (h : ready Y lt mde = true)
    (na : ∀ a b d e f g h, (Y Term (symOps lt)).ask a b d e f g h = none) : ¬ QuietG Y.design mde .sync ∧ ¬ QuietG Y.design mde .syncList := by
  have ev : EnvOk _ (env lt) := envOk_sym t
  let N : Slot _ P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have lv := fun mde g (hg : g ∈ lively) ms w (r : run (env lt) (World.start _) ms = some w) => Variants.live_X (mde := mde) (N := N) L law (du _) pv.n pv.win ev
    ⟨nc_sym lt _, ev.num, hP⟩ r hg (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
  obtain ⟨_, qt, h⟩ := aged_startQ rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ ch _ _ _ _ _ z e => by
      obtain ⟨_, e, _⟩ := L.inv e
      obtain ⟨_, _, _, _, q, _⟩ := prove_mem e
      have u := congrArg (fun b : Blk Term => b.flatten.map Prod.fst) ((L.mk1 ch ch z.1).1.trans (congrArg ([·]) q))
      exact ⟨_, u, rfl⟩)
    (forall_mem_cons.2 ⟨lv _ _ (by decide), forall_mem_cons.2 ⟨fun _ _ r => X.no_win (N := N) L.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev _ _ (by decide),
      forall_mem_singleton.2 (lv _ _ (by decide))⟩⟩) rfl h
  obtain ⟨ms, w, qt, r, z⟩ := none_runQ na (fun ch => congrArg (fun b : Blk Term => b.flatten.map (·.1)) (L.mk0 ch).1) P.E_pos (show 1 + (P.lag + 1) + P.E < _ by omega)
    (lv _ _ (by decide)) (fun _ _ _ _ _ r f hn hy => Variants.swept (N := N) L law (du _) ev pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ (run_inv r) f
      (subset_append_left _ _) hn hy (subset_append_right _ _)) qt h
  exact ⟨fun k => Bool.eq_false_iff.1 (k lt _ _ ms w t qt r) z.1, fun k => Bool.eq_false_iff.1 (k lt _ _ ms w t qt r) z.2⟩
end LedgerRules.ChainCircuits.Boxed
