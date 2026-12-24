import Extraction.Cases
/-! Step (3): the record of the extractor changes on a set of density (n + ū)η. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable [Fintype W] [Fintype Cu] [Fintype (Φ →ₗ[F] Y)] (J : Finset Pt) (T : Finset Cu) (a : (Pt → Option Y) × (Cu → Option Y))
  (cs : List (Kid St Cl W Blk Co))
def topNd : Nd W Y (Kid St Cl W Blk Co) :=
  ⟨(univ.filter fun w => ¬ S.App w ∧ a.2 (S.bits w) ≠ none).toList.map fun w => (w, univ.filter fun y => a.2 (S.bits w) = some y),
    cs.filter (S.Accepted J T a), [], []⟩
variable {S J T a cs} {η : ℝ} {D : DB S.cl Y} {lg : Finset W}
lemma mem_top {t} : t ∈ (S.topNd J T a cs).ts ↔
    ¬ S.App t.1 ∧ a.2 (S.bits t.1) ≠ none ∧ t.2 = univ.filter fun y => a.2 (S.bits t.1) = some y := by
  simp only [topNd, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
  exact ⟨by rintro ⟨w, h, rfl⟩; exact ⟨h.1, h.2, rfl⟩, fun h => ⟨t.1, ⟨h.1, h.2.1⟩, Prod.ext rfl h.2.2.symm⟩⟩
lemma top_inv (hη : S.Z.Eta η) : S.Inv D lg (S.q0 a.2) η (S.topNd J T a cs) := by
  have sb : ∀ q : Db W Y, (∀ t ∈ (S.topNd J T a cs).ts, ∃ y ∈ t.2, q t.1 = some (S.Z.o t.1 + y)) → (S.q0 a.2).Sub q := fun q h w y e => by
    unfold q0 at e
    split_ifs at e with n
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, b, c⟩ := h (w, univ.filter fun y => a.2 (S.bits w) = some y) (mem_top.2 ⟨n, by simp [e'], rfl⟩)
    rw [c, Option.some.inj (e'.symm.trans (mem_filter.1 b).2)]
  have ac : ∀ k ∈ (S.topNd J T a cs).kids, S.Accepted J T a k := fun k m => by simpa using (List.mem_filter.1 m).2
  refine ⟨fun t m => ⟨(mem_top.1 m).1, ?_⟩, fun _ m => by simp [topNd] at m, fun k m q h => (ac k m).1.mono (sb q h),
    fun ps => ⟨sb _ ps, fun k m => (ac k m).2.1.imp id fun h ν => ?_⟩, fun _ m => by simp [topNd] at m, fun t m b i y hy y' hy' _ _ => ?_⟩
  · obtain ⟨-, b, c⟩ := mem_top.1 m
    obtain ⟨z, b⟩ := Option.ne_none_iff_exists'.1 b
    refine (P_mono fun y hy => ?_).trans (S.Z.fib hη t.1 (S.Z.hh t.1 z))
    rw [c, b] at hy
    rw [Option.some.inj (mem_filter.1 hy).2]
  · obtain ⟨r, b, c⟩ := h ν
    exact ⟨r, b.mono (sb _ ps), c.mono (sb _ ps)⟩
  · rw [(mem_top.1 m).2.2] at hy hy'
    rw [Option.some.inj ((mem_filter.1 hy).2.symm.trans (mem_filter.1 hy').2)]
lemma top_true {f} (h : S.tbl f J T = a) : S.TrueIn f (S.topNd J T a cs) := by
  refine ⟨fun t m => ?_, fun k m => (by simpa using (List.mem_filter.1 m).2 : S.Accepted J T a k).2.2 f h⟩
  obtain ⟨-, b, c⟩ := mem_top.1 m
  subst h
  rw [c, mem_filter]
  simp only [tbl] at b ⊢
  split_ifs at b ⊢
  · simp [S.r_eq]
  · exact absurd rfl b
variable (S D lg) in
def note (q0 : Db W Y) (nd : Nd W Y (Kid St Cl W Blk Co)) : Option (Cu × Finset Y) × Prop × Finset (Option W × DB S.cl Y) :=
  ((nd.ts.find? fun t => ¬ S.Hit D t).map fun t => (S.bits t.1, t.2),
    S.Pass D nd.ts ∧ ∃ k ∈ nd.kids, ¬ S.Good D lg q0 nd (fun _ _ => True) k,
    univ.filter fun x => ∃ w, w ∉ lg ∧ S.Z.hd w = w ∧ (Tested nd.up w ∨ S.Pass D nd.ts ∧ Tested nd.ts w) ∧ x = (some w, S.under D w))
omit [Fintype Cu] [Fintype W] [Fintype (Φ →ₗ[F] Y)] in
lemma find_same {α : Type} {p p' : α → Bool} {l : List α} (h : ∀ x, p' x → p x) (k : ∀ x, l.find? p = some x → p' x) :
    l.find? p' = l.find? p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases c : p x
    · simp [c, k x (by simp [c])]
    · have : ¬ p' x := fun d => c (h x d)
      simp only [List.find?_cons, Bool.eq_false_iff.2 c, Bool.eq_false_iff.2 this] at k ⊢
      exact ih k
lemma record_thin (η0 : 0 ≤ η) (hη : S.Z.Eta η) (hδ : S.Z.O.δ ≤ η) {q0 top} (h0 : ∀ D, S.Inv D lg q0 η top) (D : DB S.cl Y) (b : W) {n : ℕ}
    (hn : #(insert (some b) (dom none D)) ≤ n) : Thin (fun o => (S.star (Function.update D (some b) o) lg q0 top).map
      (S.note (Function.update D (some b) o) lg q0)) (n * η) := by
  have c := (ents_card D b).trans hn
  have e : Function.update D (some b) none (some b) = none := by simp
  generalize hD : Function.update D (some b) none = D0 at c e
  have up : ∀ o, Function.update D (some b) o = Function.update D0 (some b) o := fun o => by rw [← hD, Function.update_idem]
  rw [card_insert_of_notMem fun m => by
    obtain ⟨y, i⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 m).2.2
    exact q_ne e i (mem_filter.1 m).2.1] at c
  let E : Val S.cl Y (some b) → Prop := fun v => ∃ nd t, S.star D0 lg q0 top = some nd ∧
    (nd.ts.find? fun t => ¬ S.Hit D0 t) = some t ∧ S.Z.hd t.1 = b ∧ S.val v t.1 ∈ t.2
  have dE : P E ≤ η := by
    by_cases x : ∃ v, E v
    · obtain ⟨-, nd, t, s, ft, hb, -⟩ := x
      obtain ⟨n1, n2⟩ := ((star_some s).1.1.inv hδ (h0 _)).ts t (List.mem_of_find?_eq_some ft)
      have l : S.cl (S.bits t.1) = some b := by rw [S.cl_bits n1, hb]
      refine (P_mono (B := fun v => v ⟨_, l⟩ ∈ t.2) ?_).trans (P_coord ⟨_, l⟩ _ fun v => by simpa using n2)
      rintro v ⟨nd', t', s', ft', -, m⟩
      rw [s] at s'; cases s'; rw [ft] at ft'; cases ft'
      rwa [val, dif_pos l] at m
    · exact (P_mono fun v h => x ⟨v, h⟩).trans (P_false.trans_le η0)
  refine thin_of (fun v => (S.Live b ∧ Fills D0 b v) ∨ E v) ((P_or _ _).trans ((add_le_add (fills_dens η0 hη) dE).trans ?_)) fun v h => ?_
  · rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) η0
  simp only [up, show Function.update D0 (some b) none = D0 from by rw [← e, Function.update_eq_self]]
  rw [not_or, not_and] at h
  have fs : ∀ nd, S.star D0 lg q0 top = some nd → (nd.ts.find? fun t => ¬ S.Hit (Function.update D0 (some b) (some v)) t) =
      nd.ts.find? fun t => ¬ S.Hit D0 t := fun nd s => find_same
    (fun t x => by
      rw [decide_eq_true_eq] at x ⊢
      exact fun ⟨y, c1, c2⟩ => x ⟨y, c1, q_sub e _ _ _ c2⟩) fun t ft => by
      rw [decide_eq_true_eq]
      rintro ⟨y, c1, c2⟩
      by_cases hb : S.Z.hd t.1 = b
      · rw [q_here (q_some c2).1 hb] at c2
        exact h.2 ⟨nd, t, s, ft, hb, add_left_cancel (Option.some.inj c2) ▸ c1⟩
      · have := List.find?_some ft
        rw [decide_eq_true_eq] at this
        exact this ⟨y, c1, (q_put hb _).symm.trans c2⟩
  have pp : ∀ nd, S.star D0 lg q0 top = some nd → (S.Pass (Function.update D0 (some b) (some v)) nd.ts ↔ S.Pass D0 nd.ts) := fun nd s => by
    have : ∀ D, S.Pass D nd.ts ↔ (nd.ts.find? fun t => ¬ S.Hit D t) = none := fun D => by simp [Pass]
    rw [this, this, fs nd s]
  rw [star_put e h.1 fun nd s n => mt (pp nd s).1 n]
  cases s : S.star D0 lg q0 top with
  | none => rfl
  | some nd =>
    have I := (star_some s).1.1.inv hδ (h0 _)
    simp only [Option.map_some, note, fs nd s, pp nd s]
    refine congrArg some (Prod.ext rfl (Prod.ext (propext (and_congr_right fun ps => ?_)) (filter_congr fun x _ => ?_)))
    · simp only [good_put e h.1 ps]
    · refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun t => ?_
      rw [under_keep e h.1 (.inl (t.elim I.up.ent fun t => t.1.ent t.2))]
variable (S) in
def record {M : Type} (log : M → Finset W) (J : M → Finset Pt) (T : M → Finset Cu)
    (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co)) (n : ℕ)
    (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η) :
    (S.ana n hB hη hδ0 hδ).Record (fun m : M × (Pt → Option Y) × (Cu → Option Y) => log m.1) (fun m f => S.tbl f (J m.1) (T m.1) = m.2)
      (Option (Option (Cu × Finset Y) × Prop × Finset (Option W × DB S.cl Y))) ((n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η) where
  ϖ m D := (S.star D (log m.1) (S.q0 m.2.2) (S.topNd (J m.1) (T m.1) m.2 (claims m))).map (S.note D (log m.1) (S.q0 m.2.2))
  fail r := r ≠ none
  miss r := r.bind (·.1)
  unc r := ∃ x, r = some x ∧ x.2.1
  lst r := r.elim ∅ (·.2.2)
  thin m D i h1 h2 h3 := by
    cases i with
    | none => exact absurd h1 h2
    | some b => exact record_thin (hδ0.trans hδ) hη hδ (fun _ => top_inv hη) D b h3
  lst_ok m D x h := by
    cases s : S.star D (log m.1) (S.q0 m.2.2) (S.topNd (J m.1) (T m.1) m.2 (claims m)) with
    | none => simp [s] at h
    | some nd =>
      rw [s] at h
      obtain ⟨w, b, c, t, rfl⟩ := (mem_filter.1 h).2
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (t.elim ((star_some s).1.1.inv hδ (top_inv hη)).up.ent fun t => t.1.ent t.2)
      exact ⟨mt S.mem_out.1 b, c ▸ (q_some e).2, rfl⟩
  miss_ok m D w A h := by
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨nd, s, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨t, ft, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨n1, n2⟩ := ((star_some s).1.1.inv hδ (top_inv hη)).ts t (List.mem_of_find?_eq_some ft)
    refine ⟨by rw [S.cl_bits n1]; exact Option.some_ne_none _, by simpa [P] using n2, fun v e m => ?_⟩
    have := List.find?_some ft
    rw [decide_eq_true_eq] at this
    exact this ⟨_, m, by rw [q, if_neg n1, raw, e]; rfl⟩
  unc_ok m D := by
    rintro ⟨x, e, h⟩
    obtain ⟨nd, s, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ps, k, mk, n⟩ := h
    exact by_contra fun c => n (((star_some s).1.1.inv hδ (top_inv hη)).good ps c mk)
  cases m D f ha fl ag tp := by
    cases s : S.star D (log m.1) (S.q0 m.2.2) (S.topNd (J m.1) (T m.1) m.2 (claims m)) with
    | none => simp [s] at fl
    | some nd =>
      obtain ⟨r, no⟩ := (star_some s).1
      have I := r.inv hδ (top_inv hη)
      by_contra c
      simp only [not_or] at c
      obtain ⟨c1, c2, c3⟩ := c
      have tr := r.true hδ (top_inv hη) (top_true tp) fun w b d t x => c1 ⟨(some w, S.under D w), mem_filter.2 ⟨mem_univ _, w, b, d, .inl t, rfl⟩, x⟩
      have ps : S.Pass D nd.ts := by_contra fun n => by
        cases ft : nd.ts.find? fun t => ¬ S.Hit D t with
        | none => exact n (by simpa [Pass] using ft)
        | some t => exact c2 ⟨S.bits t.1, t.2, by simp only [Option.map_some, Option.bind_some, note, ft],
            S.r_eq f _ ▸ tr.1 t (List.mem_of_find?_eq_some ft)⟩
      refine no ⟨ps, fun k mk => ?_⟩
      obtain ⟨t, g⟩ : S.Good D (log m.1) (S.q0 m.2.2) nd (fun _ _ => True) k := by_contra fun n => c3 ⟨_, rfl, ps, k, mk, n⟩
      refine ⟨t, g.imp id fun ⟨n, p, fi, _⟩ => ⟨n, p, fi, ?_⟩⟩
      obtain ⟨v, gt⟩ := I.sound ps tr (fun w b d t x => c1 ⟨(some w, S.under D w),
        mem_filter.2 ⟨mem_univ _, w, b, d, .inr ⟨ps, t⟩, rfl⟩, x⟩) mk fi
      refine ⟨(S.valid _ _ _ _ v).1, fun γ mγ w ap e => ?_⟩
      have := ag (S.cl (S.bits w)) (by rw [S.cl_app ap]; exact ha)
      rw [HH, tab, this, Option.map_some, Option.getD_some, cellOf, S.r_eq, Locator.e, ← e]
      exact gt γ mγ
end Sys
end QueryPcd
