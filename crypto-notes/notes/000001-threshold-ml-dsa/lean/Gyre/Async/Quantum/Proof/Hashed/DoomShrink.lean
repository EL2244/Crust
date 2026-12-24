import Gyre.Async.Quantum.Proof.Hashed.DoomMove
open Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Luck.Deal Classical
open Gyre.Async.Hashed.Opening (Tabled)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {h : In (V L) → Ans L} {D : Db L} {B : Base L} {x₀ x : In (V L)}
  {ws : List (List (V L))} {es : List (In (V L) × Ans L)}

theorem shape_of (hc : Chain D x₀ ws es x) (hx : (x, h x) ∈ D) {c : ℕ}
    (hp : ∀ n e, (es ++ [(x, h x)])[n]? = some e → part e.1 = some (c + n)) (ex : Option (In (V L) × Ans L))
    (he : ∀ e ∈ ex, e ∈ D ∧ part e.1 = some 30 ∧ c + ws.length < 30 ∧ (e.2.1 : ℕ) ∈ names x₀) {R T} (hT : Grove h D R T)
    (hR : ∀ d ∈ R, ∃ b ∈ es.map (·.1) ++ [x], d ∈ names b) (hl : T.length ≤ 3 * 128 * 64 * 385 + 1) :
    ∃ W ⊆ D, Shape W x ∧ (x, h x) ∈ W ∧ (∀ e ∈ es, e ∈ W.erase (x, h x)) ∧ (∀ e ∈ ex, e ∈ W.erase (x, h x)) ∧
      ∀ y ∈ T, (y, h y) ∈ W.erase (x, h x) := by
  let cs := es ++ [(x, h x)]
  let W : Db L := (cs ++ ex.toList ++ T.map fun y => (y, h y)).toFinset
  have mem {a} : a ∈ W ↔ a ∈ cs ∨ a ∈ ex ∨ ∃ y ∈ T, (y, h y) = a := by
    simp only [W, List.mem_toFinset, List.mem_append, Option.mem_toList, List.mem_map, or_assoc, Option.mem_def]
  have len := hc.len
  have idx {a} (k : a ∈ cs) : ∃ n ≤ ws.length, cs[n]? = some a ∧ part a.1 = some (c + n) := by
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem k
    have e' : cs[n]? = some a := e ▸ List.getElem?_eq_getElem hn
    exact ⟨n, by simp [cs] at hn; omega, e', hp n a e'⟩
  have px : part x = some (c + ws.length) := hp ws.length (x, h x) (by simp [← len])
  have point {b} {n : ℕ} (k : (es.map (·.1) ++ [x])[n]? = some b) : ∃ v, cs[n]? = some (b, v) := by
    rw [show es.map (·.1) ++ [x] = cs.map (·.1) by simp [cs], List.getElem?_map] at k
    obtain ⟨e, k', rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨e.2, k'⟩
  obtain ⟨v₀, n₀, k₀⟩ : ∃ v, ∃ n : ℕ, cs[n]? = some (x₀, v) := by
    obtain ⟨n, k⟩ := List.getElem?_of_mem hc.first
    exact (point k).imp fun _ k => ⟨n, k⟩
  have m₀ := List.mem_of_getElem? k₀
  obtain ⟨n₁, l₁, -, p₀⟩ := idx m₀
  refine ⟨W, fun a ha => ?_, ⟨by simp [px], fun a ha b hb k e => ?_, ?_, fun a ha hne => ?_⟩, mem.2 (.inl (by simp [cs])),
    fun e k => Finset.mem_erase.2 ⟨fun e' => ?_, mem.2 (.inl (List.mem_append_left _ k))⟩,
    fun e k => Finset.mem_erase.2 ⟨fun e' => ?_, mem.2 (.inr (.inl k))⟩,
    fun y k => Finset.mem_erase.2 ⟨fun e' => ?_, mem.2 (.inr (.inr ⟨y, k, rfl⟩))⟩⟩
  · rcases mem.1 ha with k | k | ⟨y, k, rfl⟩
    · exact (List.mem_append.1 k).elim (hc.mem a) fun k => List.mem_singleton.1 k ▸ hx
    · exact (he a k).1
    · exact (hT y k).1
  · rcases mem.1 ha with ka | ka | ⟨y, ka, rfl⟩
    · obtain ⟨n, a1, a2, a3⟩ := idx ka
      rcases mem.1 hb with kb | kb | ⟨y, kb, rfl⟩
      · obtain ⟨n', -, b2, b3⟩ := idx kb
        obtain rfl : n = n' := by have := Option.some.inj (a3.symm.trans (e.trans b3)); omega
        exact Option.some.inj (a2.symm.trans b2)
      · have := Option.some.inj (a3.symm.trans (e.trans (he b kb).2.1))
        have := (he b kb).2.2.1
        omega
      · cases a3.symm.trans (e.trans (hT y kb).2.1)
    · rcases mem.1 hb with kb | kb | ⟨y, kb, rfl⟩
      · obtain ⟨n', b1, -, b3⟩ := idx kb
        have := Option.some.inj ((he a ka).2.1.symm.trans (e.trans b3))
        have := (he a ka).2.2.1
        omega
      · exact Option.some.inj (ka.symm.trans kb)
      · cases (he a ka).2.1.symm.trans (e.trans (hT y kb).2.1)
    · simp [(hT y ka).2.1] at k
  · refine le_trans (Finset.card_le_card (t := (T.map fun y => (y, h y)).toFinset) fun a ha => ?_)
      ((List.toFinset_card_le _).trans (by rwa [List.length_map]))
    obtain ⟨ha, e⟩ := Finset.mem_filter.1 ha
    rcases mem.1 ha with k | k | k
    · obtain ⟨_, -, -, k⟩ := idx k
      cases e.symm.trans k
    · cases e.symm.trans (he a k).2.1
    · exact List.mem_toFinset.2 (List.mem_map.2 k)
  · rcases mem.1 ha with k | k | ⟨y, k, rfl⟩
    · obtain ⟨n, kn⟩ := List.getElem?_of_mem ((List.mem_append.1 k).resolve_right fun k => hne (by rw [List.mem_singleton.1 k]))
      obtain ⟨b, b1, b2⟩ := hc.linked n a kn
      obtain ⟨v, b3⟩ := point b1
      refine ⟨(b, v), mem.2 (.inl (List.mem_of_getElem? b3)), fun e => ?_, b2⟩
      have a1 := hp n a ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 kn).1).trans kn)
      have := Option.some.inj ((hp _ _ b3).symm.trans ((congrArg part e).trans a1))
      omega
    · refine ⟨_, mem.2 (.inl m₀), fun e => ?_, (he a k).2.2.2⟩
      have := Option.some.inj (p₀.symm.trans ((congrArg part e).trans (he a k).2.1))
      have := (he a k).2.2.1
      omega
    · rcases (hT y k).2.2 with r | ⟨b, b1, b2, b3⟩
      · obtain ⟨b, b1, b2⟩ := hR _ r
        obtain ⟨n, b1⟩ := List.getElem?_of_mem b1
        obtain ⟨v, b1⟩ := point b1
        exact ⟨_, mem.2 (.inl (List.mem_of_getElem? b1)),
          fun e => (nomatch (hp _ _ b1).symm.trans ((congrArg part e).trans (hT y k).2.1)), b2⟩
      · exact ⟨_, mem.2 (.inr (.inr ⟨b, b1, rfl⟩)), b2, b3⟩
  · obtain ⟨n, kn⟩ := List.getElem?_of_mem k
    have lt := (List.getElem?_eq_some_iff.1 kn).1
    have := Option.some.inj ((hp n e ((List.getElem?_append_left lt).trans kn)).symm.trans ((congrArg (part ·.1) e').trans px))
    omega
  · have := Option.some.inj ((he e k).2.1.symm.trans ((congrArg (part ·.1) e').trans px))
    have := (he e k).2.2.1
    omega
  · cases (hT y k).2.1.symm.trans ((congrArg (part ·.1) e').trans px)
theorem parts_of (hc : Chain D x₀ ws es x) (h0 : part x₀ = some 0) (hl : ws.length ≤ 30) (n e)
    (k : (es ++ [(x, h x)])[n]? = some e) : part e.1 = some (0 + n) := by
  obtain ⟨h1, h2⟩ := hc.parts h0 hl
  rw [Nat.zero_add]
  by_cases hn : n < es.length
  · exact h2 n e ((List.getElem?_append_left hn).symm.trans k)
  · have lt := (List.getElem?_eq_some_iff.1 k).1
    obtain rfl : n = es.length := by simp at lt; omega
    obtain rfl : (x, h x) = e := by simpa using k
    rw [h1, hc.len]
theorem opened_grove (hf : Tabled h D) (hD : Apart D) {s Ds} (ho : B.Opened D s Ds) : ∃ T, T.length ≤ 3 * 128 * 64 * 385 ∧
    Grove h D (dealDigs s Ds) T ∧ ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → Alike B D D' s Ds := by
  let zs := (List.range 3).flatMap fun b => (counted .none s (b + 1) (Ds.getD b [])).flatMap fun d =>
    (positionsU B.c s (Ds.getD b []) d.1 d.2).map fun l => (d.1, d.2, l)
  have cnt b : (counted .none s (b + 1) (Ds.getD b [])).length ≤ 128 := (List.length_filterMap_le ..).trans
    ((List.length_filter_le ..).trans (by simpa [Sid.positions] using ho.1))
  obtain ⟨T, h1, h2, h3⟩ := grove_of (B := B) (s := s) hf hD (dealDigs s Ds) zs fun z hz => by
    simp only [zs, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨b, hb, d, hd, l, hl, rfl⟩ := hz
    exact ⟨ho.2.2.2 b d hd l hl, fun v hv => List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2
      ⟨d, by rwa [List.take_of_length_le (cnt b)], List.filterMap_subset _ (by
        rw [List.take_take, min_comm, ← List.take_take]; exact List.take_subset ..) hv⟩⟩⟩
  refine ⟨T, h1.trans (Nat.mul_le_mul_right _ ?_), h2, fun D' hs hT b d hd l hl => h3 D' hs hT (d.1, d.2, l) ?_⟩
  · have big {α β : Type} (l : List α) (f : α → List β) (n) (e : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
      rw [List.length_flatMap, ← smul_eq_mul, ← List.length_map (f := fun a => (f a).length)]
      exact List.sum_le_card_nsmul _ _ fun _ k => (List.mem_map.1 k).elim fun a k => k.2 ▸ e a k.1
    refine (big _ _ (128 * 64) fun b _ => (big _ _ 64 fun d _ => ?_).trans (Nat.mul_le_mul_right _ (cnt b))).trans (by simp)
    rw [List.length_map, positionsU, List.length_take]
    have := ho.2.1
    omega
  · have hb : b < 3 := by
      by_contra k
      rw [List.getD_eq_default _ _ (by have := ho.2.2.1; omega)] at hd
      simp [counted, countedAt] at hd
    simp only [zs, List.mem_flatMap, List.mem_map]
    exact ⟨b, List.mem_range.2 hb, d, hd, l, hl, rfl⟩
theorem keeps_grove (hf : Tabled h D) (hD : Apart D) (r k) {R} (e : r ≠ [] → digsOf [r] ⊆ R) : ∃ T, T.length ≤ 10 ∧ Grove h D R T ∧
    ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → Keeps D D' r k := by
  by_cases a : ∃ lf, (openRoot D r)[k]? = some lf ∧ lf.l ≠ 0 ∧ lf.h < 130 ∧ lf.frag.length < 2 ^ 30
  · obtain ⟨lf, a, a1, a2, a3⟩ := a
    obtain ⟨T, t1, t0, t2, t3⟩ := entry_grove hf hD a a1 a2 a3
    exact ⟨T, t1, by simpa using t2.append (T' := []) (R' := []) (fun _ k => nomatch k) (e t0) (List.nil_subset _),
      fun D' hs hT lf' b _ _ _ => Option.some.inj (a.symm.trans b) ▸ t3 D' hs hT⟩
  · exact ⟨[], Nat.zero_le _, fun _ k => (nomatch k), fun _ _ _ lf b b1 b2 b3 => absurd ⟨lf, b, b1, b2, b3⟩ a⟩
theorem position_grove (hf : Tabled h D) (hD : Apart D) {s : Sd L} {i n Hd} {o : Option (ℕ × ℕ)} (hn : s.n ≤ 128) (_hf : s.f ≤ 128)
    (hx : ∀ y ∈ o, y.1 ∈ s.members) (_f : ∀ y ∈ o, B.Found D s i n Hd y.1 y.2) {R}
    (r1 : digsOf ((Hd.roots.take s.n).take 128) ⊆ R) (r2 : n ≠ 0 → digsOf ((Hd.roots.drop s.n).take 1) ⊆ R) :
    ∃ T, T.length ≤ 20 ∧ Grove h D R T ∧ ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → ∀ y ∈ o, Kept D D' s n Hd y.1 y.2 := by
  rcases o with _ | ⟨x, y⟩
  · exact ⟨[], Nat.zero_le _, fun _ k => (nomatch k), fun _ _ _ _ k => nomatch k⟩
  have m := Dealing.members_bounds (hx _ rfl)
  rw [List.take_take, min_eq_right hn] at r1
  have e k := keeps_grove hf hD (rootOf Hd x) k fun e => List.Subset.trans (digs_root m.1 m.2 e) r1
  obtain ⟨T, t1, t2, t3⟩ := e s.m
  obtain ⟨T', u1, u2, u3⟩ : ∃ T, T.length ≤ 10 ∧ Grove h D R T ∧ ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → if n = 0 then
      Keeps D D' (rootOf Hd x) (s.members.idxOf y) else Keeps D D' (Hd.roots.getD s.n []) (s.members.idxOf x) := by
    split_ifs with k
    · exact e _
    · refine keeps_grove hf hD _ _ fun e => List.Subset.trans ?_ (r2 k)
      rw [List.getD_eq_getElem?_getD] at e ⊢
      cases k' : Hd.roots[s.n]? with
      | none => simp [k'] at e
      | some r => exact List.filterMap_subset _ (List.cons_subset.2 ⟨List.mem_of_getElem? (i := 0) (by simpa using k'), List.nil_subset _⟩)
  exact ⟨T ++ T', by rw [List.length_append]; omega, t2.append u2 (List.Subset.refl _) (List.Subset.refl _),
    fun D' hs hT _ k => Option.some.inj k ▸ ⟨t3 D' hs fun y k => hT y (List.mem_append_left _ k),
      u3 D' hs fun y k => hT y (List.mem_append_right _ k)⟩⟩
theorem shrink (hf : Tabled h D) (hD : Apart D) (hx : (x, h x) ∈ D) (hb : B.Bad D x (h x).2) : ∃ W ⊆ D, wit B W x := by
  have sub {W : Db L} (k : W ⊆ D) : W.erase (x, h x) ⊆ D := (Finset.erase_subset ..).trans k
  rcases hb with ⟨s, i, Hd, ws, es, t, h1, h2, h3, h0, h4, h5, h6, h7, h8⟩ | ⟨dg, rfl, h2, h3, h4⟩ |
    ⟨s, st, j, dg, y, ts, ws, es, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨s, ds, st, j, hs, hs', ws, es, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · have hs := Dealing.sized h4.ok
    have hn : s.n ≤ 128 := (Basic.committeeOk_spec h4.ok).2.1.2
    let R := digsOf ((Hd.roots.take s.n).take 128) ++ if ws = [] then [] else digsOf ((Hd.roots.drop s.n).take 1)
    obtain ⟨T, t1, t2, t3⟩ := grove_of (B := B) (s := s) hf hD R (t.1.map fun l => (i, Hd, l))
      fun z hz => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz; exact ⟨h6 l hl, List.subset_append_left ..⟩
    obtain ⟨T', u1, u2, u3⟩ := position_grove hf hD hn (by omega) (fun y hy => (((Dealing.cyc_spec h4.mem).2 _).1 (h7 y hy).1).1)
      (fun y hy => (h7 y hy).2.2) (R := R) (List.subset_append_left ..) fun k => by
        rw [show R = _ from congrArg _ (if_neg fun e => k (by simp [e]))]
        exact List.subset_append_right ..
    obtain ⟨W, w1, w2, w3, w4, -, w6⟩ := shape_of h1 hx (parts_of h1 rfl h3) none (by simp)
      (t2.append u2 (List.Subset.refl _) (List.Subset.refl _)) (fun d k => (List.mem_append.1 k).elim
        (fun k => ⟨_, h1.first, List.mem_toFinset.2 k⟩) fun k => by
          split_ifs at k with e
          · cases k
          · exact (h0 e).elim fun _ a => ⟨_, List.mem_of_getElem? a, List.mem_toFinset.2 (List.mem_cons_of_mem _ k)⟩)
      (by rw [List.length_map, (List.mem_sublistsLen.1 h5).2] at t1; rw [List.length_append]; omega)
    exact ⟨W, w1, w2, _, w3, .inl ⟨s, i, Hd, ws, es, t, h1.sub w4, h2, h3, h0, h4, h5, bad_open h4
      (fun l hl => t3 _ (sub w1) (fun y k => w6 y (List.mem_append_left _ k)) _ (List.mem_map_of_mem hl))
      (u3 _ (sub w1) fun y k => w6 y (List.mem_append_right _ k)) h6 h7 h8⟩⟩
  · obtain ⟨T, t1, t2, t3⟩ := opened_grove hf hD h2
    obtain ⟨W, w1, w2, w3, -, -, w6⟩ := shape_of (c := 30) .zero hx (fun n e k => by
      rcases n with _ | n <;> simp at k
      exact k ▸ rfl) none (by simp) t2 (fun _ k => ⟨.kings dg, by simp, List.mem_toFinset.2 k⟩) (by omega)
    have e := t3 _ (sub w1) w6
    exact ⟨W, w1, w2, _, w3, .inr (.inl ⟨dg, rfl, e.opened h2, h3, by rw [e.at']; exact h4⟩)⟩
  · obtain ⟨T, t1, t2, t3⟩ := opened_grove hf hD h6
    obtain ⟨W, w1, w2, w3, w4, w5, w6⟩ := shape_of h1 hx (parts_of h1 rfl (by omega)) (some (.kings dg, y))
      (fun e k => by cases k; exact ⟨h2, rfl, by omega, List.mem_toFinset.2 List.mem_cons_self⟩) t2
      (fun _ k => ⟨_, h1.first, List.mem_toFinset.2 (List.mem_cons_of_mem _ k)⟩) (by omega)
    have e := t3 _ (sub w1) w6
    exact ⟨W, w1, w2, _, w3, .inr (.inr (.inl ⟨s, st, j, dg, y, ts, ws, es, h1.sub w4, w5 _ rfl, h3, h4, h5, e.opened h6,
      by rw [e.at']; exact h7⟩))⟩
  · obtain ⟨T, t1, t2, t3⟩ := opened_grove hf hD h4
    obtain ⟨vs, v1, v2, v3⟩ : ∃ vs : List (In (V L)), vs.length ≤ 1 ∧ (∀ y ∈ vs, (y, h y) ∈ D ∧ part y = none ∧
        ((h y).1 : ℕ) ∈ (hs.take 128).map (·.2)) ∧ ∀ n e, hs'[n]? = some e → e.1 ≠ [] → hs[n]? = some e ∨ n < 128 ∧
          ∃ y : Ans L, hs[n]? = some ([], (y.1 : ℕ)) ∧ In.vec (s, st, j, n + 1) e ∈ vs ∧ y = h (.vec (s, st, j, n + 1) e) := by
      by_cases k : ∃ (n : ℕ) (e : List (V L) × ℕ), hs'[n]? = some e ∧ e.1 ≠ [] ∧ hs[n]? ≠ some e
      swap
      · exact ⟨[], by simp, by simp, fun n e a b => .inl (not_not.1 fun c => k ⟨n, e, a, b, c⟩)⟩
      obtain ⟨n, e, a, b, c⟩ := k
      obtain ⟨lt, y, y1, y2⟩ := (h5 n e a b).resolve_left c
      obtain rfl : y = h (.vec (s, st, j, n + 1) e) := hf _ y2
      refine ⟨[.vec (s, st, j, n + 1) e], le_rfl, fun z hz => ?_, fun n' e' a' b' => ?_⟩
      · cases List.mem_singleton.1 hz
        exact ⟨y2, rfl, List.mem_map.2 ⟨_, List.mem_of_getElem? ((List.getElem?_take_of_lt lt).trans y1), rfl⟩⟩
      · obtain rfl := h6 n n' e e' a a' b b'
        cases a.symm.trans a'
        exact .inr ⟨lt, _, y1, List.mem_singleton_self _, rfl⟩
    obtain ⟨W, w1, w2, w3, w4, -, w6⟩ := shape_of h1 hx (parts_of h1 rfl h3) none (by simp)
      (R := (hs.take 128).map (·.2) ++ dealDigs s ds) (T := vs ++ T) (fun y hy => (List.mem_append.1 hy).elim
        (fun k => ⟨(v2 y k).1, (v2 y k).2.1, .inl (List.mem_append_left _ (v2 y k).2.2)⟩) fun k => ⟨(t2 y k).1, (t2 y k).2.1,
          (t2 y k).2.2.imp (List.mem_append_right _) fun ⟨b, b1, b2⟩ => ⟨b, List.mem_append_right _ b1, b2⟩⟩)
      (fun _ k => ⟨_, h1.first, List.mem_toFinset.2 k⟩) (by rw [List.length_append]; omega)
    have e := t3 _ (sub w1) fun y k => w6 y (List.mem_append_right _ k)
    exact ⟨W, w1, w2, _, w3, .inr (.inr (.inr ⟨s, ds, st, j, hs, hs', ws, es, h1.sub w4, h2, h3, e.opened h4,
      fun n e a b => (v3 n e a b).imp_right fun ⟨c, y, y1, y2, y3⟩ => ⟨c, y, y1, y3 ▸ w6 _ (List.mem_append_left _ y2)⟩,
      h6, h7, by rw [e.at']; exact h8⟩))⟩
end Gyre.Async.Hashed.Doom
