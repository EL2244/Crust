import LedgerRules.QuadSlotEvidence
/-! hQuad meets the duties of the history slot. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} {two cv : Bool} (hP : P.Ok) (hl : two = true → P.lag = 0) {d m K : Nat}

def Win.strip (w : Win W) : Win W := { w with shut := [], cur := [] }
theorem nxt_le (w) : nxt two w ≤ w := by unfold nxt; split <;> omega
theorem chQuad_congr {f g : Nat → List W} : ∀ n, (∀ w, w < n → f w = g w) → chQuad o two f n = chQuad o two g n
  | 0, _ => by rw [chQuad, chQuad]
  | w+1, h => by rw [chQuad, chQuad, h w (by omega), chQuad_congr (nxt two w) fun v l => h v (by have := nxt_le (two := two) w; omega)]
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (nxt_le _)
/-- files linked before block t -/
def nlink (P : Par) (two : Bool) (t : Nat) : Nat := if two then nshut P two t else (t - 1 - P.lag / 2) / P.E
theorem nlink_le (t) : nlink P two t ≤ nshut P two t := by
  cases two
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.le_refl _
structure Ch.Is (P : Par) (two : Bool) (c : Ch W) (vs : List (View W)) : Prop where
  base : c.base.getD (zero o) = chQuad o two (setOf P two vs) (nxt two (nlink P two vs.length))
  last : c.last.getD (zero o) = chQuad o two (setOf P two vs) (nlink P two vs.length)
  cur : c.cur.getD (zero o) = chQuad o two (setOf P two vs) (P.x vs.length - two.toNat)
include hP
theorem stepQd {t} {v : View W} (f : ∀ g ∈ v.pairs, P.fit two t g) (w : Win W) (c : Ch W) :
    (∀ s', (hQuad P two cv d m K).step o (w.strip, c) t v = .ok s' → ∃ w', Win.step o P two w t v = .ok w' ∧
      s' = (w'.strip, c.step o P two t (w.add P two t v.pairs))) ∧
    (∀ w', Win.step o P two w t v = .ok w' → ∃ s', (hQuad P two cv d m K).step o (w.strip, c) t v = .ok s') := by
  have fo := fun s s' => fold_ok (s := s) (s' := s') two hP fun g m => fit_idx two hP (f g m)
  simp only [hQuad, Win.step]
  cases e : v.pairs.foldlM (Win.file P two t) w.strip with
  | error x =>
    refine ⟨fun _ q => (by cases q), fun w' q => ?_⟩
    cases e1 : v.pairs.foldlM (Win.file P two t) w with
    | error y => rw [e1] at q; cases q
    | ok y => have := (fo w.strip _).2 ⟨rfl, ((fo w y).1 e1).2⟩; rw [e] at this; cases this
  | ok y =>
    obtain ⟨rfl, a⟩ := (fo _ _).1 e
    refine ⟨fun s' q => ?_, fun _ _ => ⟨_, rfl⟩⟩
    rw [(fo w _).2 ⟨rfl, a⟩]
    cases q
    refine ⟨_, rfl, ?_⟩
    by_cases z : (t + 1) % P.E = 0 <;> simp [Win.roll, Win.strip, Win.add, z, Ch.step]
include hl
theorem nlink_succ (t) : (shuts P two t = true → t / P.E ≠ 0 ∧ t ≤ P.exp two (t / P.E - 1) ∧ nlink P two t = t / P.E - 1 ∧
      nlink P two (t+1) = t / P.E - 1 + 1) ∧ (¬ shuts P two t = true → nlink P two (t+1) = nlink P two t) ∧
    (P.turn t = true → nlink P two (if two then t else t+1) = P.x (t+1) - two.toNat) := by
  have c := cut_lag two hP hl; have b := ep_bounds (P := P) t
  have xp := fun h => exp_prev (T := t / P.E) two hP h
  rw [turn_iff]
  cases two
  · have m := Nat.div_add_mod t P.E
    rw [Nat.mul_comm] at m
    have k : ∀ u, u ≤ P.E → (t - u) / P.E = if u ≤ t % P.E then t / P.E else t / P.E - 1 := fun u h => by
      split
      · exact ep_eq (by omega) (by omega)
      · exact ep_eq (by rw [Nat.sub_mul]; omega) (by rw [Nat.sub_mul]; omega)
    have z : P.E ≤ t ↔ t / P.E ≠ 0 := by rw [Ne, Nat.div_eq_zero_iff]; omega
    simp only [shuts, nlink, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.add_sub_cancel,
      Nat.sub_sub, Par.cut, z, Bool.toNat_false, Nat.sub_zero] at *
    refine ⟨?_, ?_, fun q => ep_eq (by omega) (by omega)⟩ <;> rw [k _ (by omega), k _ (by omega)] <;>
      generalize t / P.E = T at * <;> split <;> split <;> omega
  · have n0 := ep_add (P := P) t (P.cut true) (by omega)
    have n1 := ep_add (P := P) t (1 + P.cut true) (by omega)
    simp only [shuts, nlink, ite_true, drops_iff true hP, nshut]
    refine ⟨?_, ?_, fun q => by rw [ep_eq (T := P.x (t+1)) (by omega) (by omega)]⟩ <;>
      simp only [Nat.add_assoc t, n0, n1, Bool.toNat_true] <;> generalize t / P.E = T at * <;> split <;> split <;> omega
theorem Ch.Is.step {vs} {v : View W} {c : Ch W} {u : Win W} (i : c.Is o P two vs) (ff : ∀ g ∈ v.pairs, P.fit two vs.length g)
    (hs : vs.length / P.E ≠ 0 → vs.length ≤ P.exp two (vs.length / P.E - 1) → u.s0 = setOf P two (vs ++ [v]) (vs.length / P.E - 1)) :
    (c.step o P two vs.length u).Is o P two (vs ++ [v]) := by
  have st : ∀ n, n ≤ nshut P two vs.length → chQuad o two (setOf P two vs) n = chQuad o two (setOf P two (vs ++ [v])) n :=
    fun n h => chQuad_congr o n fun y l => by
      rw [setOf_snoc, fil_none P two fun g mg => pick_shut two hP (ff g mg) (by omega)]; rfl
  obtain ⟨i1, i2, i3⟩ := i
  rw [st _ (Nat.le_trans (nxt_le _) (nlink_le _))] at i1; rw [st _ (nlink_le _)] at i2; rw [st _ (x_shut two _)] at i3
  obtain ⟨n1, n2, n3⟩ := nlink_succ hP hl vs.length
  simp only [Ch.step]
  generalize he : (if shuts P two vs.length = true then _ else c : Ch W) = y
  have ⟨y1, y2, y3⟩ : y.base.getD (zero o) = chQuad o two (setOf P two (vs ++ [v])) (nxt two (nlink P two (vs.length + 1))) ∧
      y.last.getD (zero o) = chQuad o two (setOf P two (vs ++ [v])) (nlink P two (vs.length + 1)) ∧ y.cur = c.cur := by
    subst he
    split
    · next q =>
      have ⟨z1, z2, m1, m2⟩ := n1 q
      have s0 := hs z1 z2
      rw [m1] at i1
      simp only [s0, i1, m2]
      generalize vs.length / P.E - 1 = y at *
      refine ⟨?_, by rw [chQuad]; rfl, trivial⟩
      split
      · next u => rw [u, chQuad]; rfl
      · next u => rw [show nxt two (y+1) = nxt two y by cases two <;> simp [nxt] at u ⊢ <;> omega]; exact i1
    · next q => rw [n2 q]; exact ⟨i1, i2, rfl⟩
  have ln : (vs ++ [v]).length = vs.length + 1 := by simp
  split
  · next q =>
    refine ⟨ln ▸ y1, ln ▸ y2, ?_⟩
    rw [ln, ← n3 q]
    cases two
    · exact y2
    · exact i2
  · next q => exact ⟨ln ▸ y1, ln ▸ y2, by rw [ln, ← x_eq _ q, y3]; exact i3⟩
theorem runQuad_hist {vs s} (r : Run o P (hQuad P two cv d m K) vs s) :
    ∃ w, Run o P (hGap P two 0) vs w ∧ s.1 = w.strip ∧ s.2.Is o P two vs := by
  induction r with
  | nil =>
    have : P.cut two / P.E = 0 := Nat.div_eq_of_lt (cut_lt two hP)
    refine ⟨_, .nil, rfl, ?_, ?_, ?_⟩ <;> simp [hQuad, nlink, nshut, this, Par.x, chQuad, nxt]
  | @snoc vs s v s' _ f e ih =>
    obtain ⟨w, r, a, i⟩ := ih
    obtain ⟨s1, c⟩ := s
    cases a
    have ff : ∀ g ∈ v.pairs, P.fit two vs.length g := f.2.2
    obtain ⟨w', e1, rfl⟩ := (stepQd o hP ff w c).1 _ e
    exact ⟨w', .snoc r f e1, rfl, i.step o hP hl ff fun z1 z2 => by
      rw [(run_inv o two hP r).st, add_winOf o two hP ff]; exact if_pos (And.intro z1 z2)⟩
omit hl in
theorem x62 {vs w} (i : Inv o P two vs w) : P.x vs.length < 2 ^ 62 := by
  have := x_lt hP i.len; have := hP.d
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show P.dH - P.lgE ≤ 62 by omega); omega

omit hP hl in
theorem filesCQuad_mono {f : Nat → List W} {a b} (h : a ≤ b) : filesCQuad o two f a ⊆ filesCQuad o two f b := fun _ m =>
  have ⟨w, p, q⟩ := List.mem_flatMap.1 m
  List.mem_flatMap.2 ⟨w, List.mem_range.2 (Nat.lt_of_lt_of_le (List.mem_range.1 p) h), q⟩

theorem hQuad_once (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) {D vs s} (r : Run o P (hQuad P two cv d m K) vs s)
    (nc : NC o.H (zero o) D) (fc : filesCQuad o two (setOf P two vs) (P.x vs.length) ⊆ D) :
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o (hQuad P two cv d m K) mk g.2 →
      Shows o (hQuad P two cv d m K) mk g'.2 → (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length →
      P.x n = g'.2.1 → Run o P (hQuad P two cv d m K) (vs.take n) sn → (true, mk, b) ∈ ps → ps.length = P.C →
      rowsC o d (rows.drop (m + P.C)) ⊆ D → ¬ HistOk o P (hQuad P two cv d m K) sn g'.2.1 ps rows := by
  obtain ⟨w, r, _, _⟩ := runQuad_hist o hP hl r
  have i := run_inv o two hP r
  refine i.apart.imp_of_mem fun {a a'} ma ma' ⟨le, ap⟩ mk b n sn ps rows sh sh' ⟨n1, l1, x1, hb⟩ hn' hx rn hm pl c ⟨hs, ok⟩ => ?_
  have b1 : (n1 - 1) / P.E ≤ a.1 / P.E := Nat.div_le_div_right (by omega)
  have b2 : two = true → (n1 - 1) / P.E = a.2.1 := fun e => by rw [← x1, Par.x, hl e]; rfl
  have xm : P.x n ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  have xl := x62 o hP i
  obtain ⟨_, _, _, j⟩ := runQuad_hist o hP hl rn
  have rt : (hQuad P two cv d m K).root o sn = chQuad o two (setOf P two vs) (a'.2.1 - two.toNat) := by
    refine j.cur.trans ?_
    rw [List.length_take, Nat.min_eq_left hn', hx]
    exact chQuad_congr o _ fun y l => set_stable two hP i.fit hn' (Nat.lt_of_lt_of_le (hx ▸ l) (x_shut two n))
  rw [rt] at ok
  have snd := chkQuad_sound o two cv d m hP ho hn sp nc (fun _ y => fc (filesCQuad_mono o (by omega) y)) (by omega) hm
    (by have := congrArg List.length hs; simp [hQuad] at this; omega) c ok
  have i1 := fit_idx two hP (i.fit a ma); have i2 := fit_idx two hP (i.fit a' ma')
  have tm : a.1 / P.E ≤ a'.1 / P.E := Nat.div_le_div_right le
  have pk := fun w p q => pick_shows (K := 0) (t := a.1) (w := w) o two sh p q
  have inS := fun w p q => (mem_setOf P two).2 ⟨a, ma, pk w p q⟩
  have far : ∀ w, (two = true ∨ a.1 / P.E = w) → (a.2.1 = w ∨ a.2.1 + 1 = w) → w ≠ a'.2.1 ∧ w ≠ a'.2.1 + 1 := fun w p q =>
    ⟨fun e => ap (w, nfAt o P mk w) (by rw [shows_dated (K := 0) o two sh', e]; simp) (pk w p q),
     fun e => ap (w, nfAt o P mk w) (by rw [shows_dated (K := 0) o two sh', e]; simp) (pk w p q)⟩
  generalize a.1 / P.E = T1 at *
  generalize a'.1 / P.E = T2 at *
  cases two
  · have := far T1 (.inr rfl) i1
    exact snd T1 (by simp; omega) (by omega) (.inl rfl) (inS T1 (.inr rfl) i1)
  · have := far _ (.inl rfl) (.inl rfl); have := far _ (.inl rfl) (.inr rfl); have := b2 rfl
    simp only [Bool.toNat_true] at snd
    by_cases q : a.2.1 % 2 = 1 ∨ a.2.1 + 1 = a'.2.1 - 1
    · exact snd _ (by omega) (by omega) (.inr q) (inS _ (.inl rfl) (.inl rfl))
    · exact snd (a.2.1 + 1) (by omega) (by omega) (.inr (by omega)) (inS _ (.inl rfl) (.inr rfl))

/-- Soundness holds for every d, m, K. -/
def hQuad_sound (d m K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) : Sound o P (hQuad P two cv d m K) where
  cut := P.cut two
  nfC := (hGap_sound o two hP 0 ho hn hl).nfC
  chkC _ _ _ rows := rowsC o d (rows.drop (m + P.C))
  fileC vs := filesCQuad o two (setOf P two vs) (P.x vs.length)
  exp := (hGap_sound o two hP 0 ho hn hl).exp
  nf_tag := (hGap_sound o two hP 0 ho hn hl).nf_tag
  nf_inj := (hGap_sound o two hP 0 ho hn hl).nf_inj
  once r nc fc _ := hQuad_once o hP hl ho hn sp r nc fc

omit hl in
/-- every file fits the row -/
theorem file_fits {vs w} (i : Inv o P two vs w) (h : ∀ v ∈ vs, v.pairs.length ≤ wideQuad P two d) (y) :
    (setOf P two vs y).length / 3 < 4^(d+1) := by
  have := Nat.le_trans (set_cap two hP i.fit h y) (Nat.mul_div_le _ _)
  have := Nat.pow_pos (n := d+1) (show 0 < 4 by omega)
  omega
/-- the builder's rows check, for any bound on the files -/
theorem hQuad_build_ok {vs s ps rows} (r : Run o P (hQuad P two cv d m K) vs s) (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) (l : ps.length = P.C)
    (fit : ∀ y, (setOf P two vs y).length / 3 < 4^(d+1)) (e : (hQuad P two cv d m K).build o vs ps = some rows) :
    HistOk o P (hQuad P two cv d m K) s (P.x vs.length) ps rows := by
  obtain ⟨w, r, _, j⟩ := runQuad_hist o hP hl r
  have := buildQuad_ok o two cv d m hP fit (Nat.le_trans (Nat.le_of_lt (x_lt hP (run_inv o two hP r).len))
    (Nat.pow_le_pow_right (by omega) hw)) l hm e
  rw [← j.cur] at this; exact this
/-- capacity: the pooled reads fit, and no tag to read is a sentinel -/
def capQuad (P : Par) (two : Bool) (K x : Nat) (ps : Ps W) : Prop := nReads two x ps ≤ K ∧ ∀ p ∈ ps, p.1 = true →
  ∀ w, w < x → o.lt (zero o) (nfAt o P p.2.1 w) = true ∧ o.lt (nfAt o P p.2.1 w) (oneQuad (val o)) = true

def hQuad_law (d m K : Nat) (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) (hm : P.C ≤ m)
    (hw : P.dH - P.lgE ≤ 24) : Law o P (hQuad P two cv d m K) where
  toSound := hQuad_sound o hP hl d m K ho hn sp
  back := 1 + two.toNat
  size := (8, 1 + two.toNat)
  cap x ps := capQuad o P two K x ps
  wide := wideQuad P two d
  live {vs s v} r f n h := by
    obtain ⟨w, r', a, _⟩ := runQuad_hist o hP hl r
    obtain ⟨s1, c⟩ := s; cases a
    obtain ⟨w', e⟩ := win_live o two hP r' f n h
    exact (stepQd o hP f.2.2 w c).2 w' e
  build_ok {vs s ps rows} r l _ e h := by
    obtain ⟨w, r', _⟩ := runQuad_hist o hP hl r
    exact hQuad_build_ok o hP hl r hm hw l (file_fits o hP (run_inv o two hP r') h) e
  build_some {vs s ps} _ c h _ := by
    obtain ⟨rs, e, l⟩ := poolQuad_some o two cv d m ho (files := setOf P two vs) (x := P.x vs.length) ps 0 fun p mp t w u => by
      rw [sp]; exact ⟨fun q => h p mp t w (by omega) (setOf_shown P two q), c.2 p mp t w (by omega)⟩
    simp [hQuad, buildQuad, e, l, c.1]
  undo {vs s v s'} r f e := by
    obtain ⟨w, r', a, _⟩ := runQuad_hist o hP hl r
    obtain ⟨s1, c⟩ := s; cases a
    obtain ⟨w', e1, rfl⟩ := (stepQd o hP f.2.2 w c).1 _ e
    have u := congrArg Win.strip (win_undo o two hP r' f e1)
    refine Prod.ext (Eq.trans ?_ u) rfl
    simp only [hQuad, hGap, Win.undo, Win.strip]; split <;> rfl
  small {vs s} r := by
    obtain ⟨w, r, a, _⟩ := runQuad_hist o hP hl r
    have := words_le o two hP (run_inv o two hP r)
    have q : ∀ y : Option W, y.toList.length ≤ 1 := fun y => by cases y <;> simp
    have := q s.2.base; have := q s.2.last; have := q s.2.cur
    simp only [hQuad, a, Win.strip, Doc.list, Doc.bag, Doc.ws, Doc.size, size_ws, Fr.doc, List.map_nil, words, base, Bool.toNat_true, List.length_cons,
      List.length_nil, Nat.reduceAdd] at *
    omega
omit hP hl in
/-- The slot's calls are of one family (tags 64..66), and hQuad_once holds for any list that has them: no claw is used. -/
theorem hQuad_family (f : Nat → List W) (n) (rs : Rows W) : ∀ c ∈ filesCQuad o two f n ++ rowsC o d rs, 64 ≤ c.1 ∧ c.1 ≤ 66 := by
  have t : ∀ l, 64 ≤ tagQuad l ∧ tagQuad l ≤ 66 := fun l => by unfold tagQuad; split <;> decide
  intro c h
  simp only [filesCQuad, treeCQuad, rowsC, rowCQuad, linkC, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at h
  rcases h with ⟨_, _, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ <;> first | exact t _ | simp [DomainTagNumber.record]
omit hP hl in
theorem capQuad_of (e : Ends o) {x} {ps : Ps W} (c : nReads two x ps ≤ K)
    (h : ∀ p ∈ ps, p.1 = true → ∀ w, w < x → nfAt o P p.2.1 w ≠ zero o ∧ nfAt o P p.2.1 w ≠ oneQuad (val o)) : capQuad o P two K x ps :=
  ⟨c, fun p m t w l => ⟨(e _).1 (h p m t w l).1, (e _).2 (h p m t w l).2⟩⟩
omit hP hl in
/-- up to the declared index the reads fit; the other declared constants are hGap's -/
theorem hQuad_cap {x} {ps : Ps W} (l : ps.length ≤ P.C) (h : x ≤ (hQuad P two cv d m K).cap) : nReads two x ps ≤ K := hGap_cap two l h
omit hP hl in
/-- Changing the format of the evidence at a branch leaves the validator as it is. -/
theorem hQuad_state (cv' d' m' K') : (hQuad P two cv d m K).step o = (hQuad P two cv' d' m' K').step o ∧
    (hQuad P two cv d m K).root o = (hQuad P two cv' d' m' K').root o := ⟨rfl, rfl⟩
omit hP hl in
theorem hQuad_start (st : (hQuad P two cv d m K).start = true) :
    (two = true → P.lag = 0) ∧ P.C ≤ m ∧ P.dH - P.lgE ≤ 24 ∧ P.room ≤ wideQuad P two d := by
  simp only [hQuad, Bool.and_eq_true, decide_eq_true_eq] at st
  exact ⟨fun t => by simpa [t] using st.1.1.1, st.1.1.2, st.1.2, st.2⟩
/-- the constants that the slot declares to the games are those of the law -/
theorem hQuad_decl (ho : Gap.Ord o.lt) (hn : NumInj o) (sp : Split o P cv) (hm : P.C ≤ m) (hw : P.dH - P.lgE ≤ 24) (e : Ends o) :
    let l := hQuad_law o hP hl d m K ho hn sp hm hw
    (hQuad P two cv d m K).early = l.cut ∧ (hQuad P two cv d m K).kept = l.back + 1 ∧ l.size.1 ≤ 8 ∧ l.size.2 ≤ 2 ∧ l.wide = wideQuad P two d ∧
    ∀ x ps, ps.length ≤ P.C → x ≤ (hQuad P two cv d m K).cap →
      (∀ p ∈ ps, p.1 = true → ∀ w, w < x → nfAt o P p.2.1 w ≠ zero o ∧ nfAt o P p.2.1 w ≠ oneQuad (val o)) → l.cap x ps :=
  ⟨rfl, by simp only [hQuad, hGap, hQuad_law]; omega, Nat.le_refl _, by cases two <;> simp [hQuad_law], rfl,
    fun _ _ a b h => capQuad_of o e (hQuad_cap a b) h⟩
-- default dials start, under both rules
example : (hQuad { dI := 25, lag := 512, L := 0 } false true 13 8 4096).start = true := by decide
example : (hQuad { dI := 25, L := 512 } true true 13 8 4096).start = true := by decide
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.hQuad_law
