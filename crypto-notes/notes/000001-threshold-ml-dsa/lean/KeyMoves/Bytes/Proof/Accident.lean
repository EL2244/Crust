import KeyMoves.Bytes.Proof.AccidentAims

/-! # Accidents are rare -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {F : Frame T} {σ τ η α : Type}

section
variable {G : Scene F} {ω : (z : Spot T) → Spot.Val F z} {b : Book F} {t : Term T} {s : ℕ}
theorem Book.Of.shows (o : b.Of ω) : b.Shows G t s ↔ b.Has t ∧ G.shown t (ω (.inr t)) = some s :=
  ⟨fun ⟨r, a, e⟩ => ⟨Option.isSome_iff_exists.2 ⟨r, a⟩, o t r a ▸ e⟩, fun ⟨a, e⟩ => let ⟨r, a⟩ := Option.isSome_iff_exists.1 a; ⟨r, a, (o t r a).symm ▸ e⟩⟩
theorem Book.Of.sums (o : b.Of ω) {x y} : b.Sums G x y s ↔ G.Mates x y ∧ b.Has (.key x) ∧ b.Has (.key y) ∧
    (ω (.inr (.key x))).str.val ^^^ (ω (.inr (.key y))).str.val = s := by
  simp only [Book.Sums, o.shows, Scene.shown, Option.some.injEq]
  exact ⟨fun ⟨m, _, _, ⟨a, e⟩, ⟨c, e'⟩, f⟩ => ⟨m, a, c, e ▸ e' ▸ f⟩, fun ⟨m, a, c, f⟩ => ⟨m, _, _, ⟨a, rfl⟩, ⟨c, rfl⟩, f⟩⟩
theorem Seen.True.mem {l : Seen F} (a : l.True ω) (m : t ∈ l.map (·.1)) : (t, ω (.inr t)) ∈ l := by
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  exact a.2 y m' ▸ m'
theorem Seen.True.sum {l : Seen F} (a : l.True ω) {x y u} (p : G.Pair x y) (m : .key x ∈ l.map (·.1)) (m' : .key y ∈ l.map (·.1)) :
    (ω (.inr (.key x))).str.val ^^^ (ω (.inr (.key y))).str.val ^^^ u ∈ G.sums l u := by
  refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨a.mem m, rfl⟩, ?_⟩
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z : Term T × Raw F => z.1 = .key y)).2 ⟨_, a.mem m', by simp⟩)
  have e' : z.1 = .key y := by simpa using List.find?_some e
  simp only [Scene.mate_eq p, e, Option.map_some, Option.getD_some, a.2 z (List.mem_of_find?_eq_some e)]
  rw [e']

/-- An accident in a book shows at the first read of some term. -/
theorem accident {u : Store F} {e : Desk F} {L : Seen F} (a : Tracks G ω u.book.got u.named (fun _ => False) L) (bad : ¬ (G.case ω e).Good u.book)
    (E : Term T → Desk F) (logs : ∀ c, ∀ s ∈ e.log c, ∃ x : Book F, x.Of ω ∧ x.Fails G c s ∧ ∀ t, G.finds t → ¬ x.Has t → s ∈ (E t).log c) :
    (∃ y ∈ e.guess, F.suite.secretBits (ω (.inr (.sec y.1))).secret = y.2) ∨ ∃ t r l, (t, r) :: l <:+ L ∧
      ∃ s ∈ G.aims t.isCap (E t) l (ω (.inr (G.mate t))), G.shown t (ω (.inr t)) = some s := by
  have o : u.book.Of ω := a.of
  have mem {t} (h : u.book.Has t) := (a.named t h).2
  have tr {t r l} (h : (t, r) :: l <:+ L) : Seen.True ω l :=
    have s := (List.suffix_cons ..).trans h; ⟨a.true.1.sublist (s.sublist.map _), fun y m => a.true.2 y (s.subset m)⟩
  have at_ {t} (h : u.book.Has t) : ∃ r l, (t, r) :: l <:+ L := by
    obtain ⟨_, r, l, x, rfl, -⟩ := newest (S := (· = t)) ⟨t, mem h, rfl⟩; exact ⟨r, l, x⟩
  refine or_iff_not_imp_left.2 fun ng => by_contra fun n => bad ⟨fun t t' s h h' => by_contra fun ne => ?_, fun s m t h => ?_,
    fun x y x' y' s h h' => by_contra fun ne => ?_, fun s m x y h => ?_, fun y m h => ng ⟨y, m, h⟩⟩
  · replace h := o.shows.1 h; replace h' := o.shows.1 h'
    obtain ⟨k, r, l, x, c, rest⟩ := newest (S := fun k => k = t ∨ k = t') ⟨t, mem h.1, .inl rfl⟩
    refine n ⟨k, r, l, x, s, List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ?_)), by rcases c with rfl | rfl; exacts [h.2, h'.2]⟩
    rcases c with rfl | rfl
    exacts [⟨_, (tr x).mem (rest _ (mem h'.1) (.inr rfl) (Ne.symm ne)), h'.2⟩, ⟨_, (tr x).mem (rest _ (mem h.1) (.inl rfl) ne), h.2⟩]
  · replace h := o.shows.1 h
    obtain ⟨x, ox, f, up⟩ := logs true s m
    obtain ⟨r, l, c⟩ := at_ h.1
    refine n ⟨t, r, l, c, s, List.mem_append_left _ (List.mem_append_right _ (up t (Scene.finds_of h.2) fun has => ?_)), h.2⟩
    have : ∃ t, x.Shows G t s := ⟨t, ox.shows.2 ⟨has, h.2⟩⟩
    simp [Book.Fails, Book.find, this] at f
  · replace h := o.sums.1 h; replace h' := o.sums.1 h'
    have main {x y x' y' r l} (p : G.Pair x y) (p' : G.Pair x' y') (c : (Term.key x, r) :: l <:+ L) (m : .key x' ∈ l.map (·.1)) (m' : .key y' ∈ l.map (·.1))
        (e : (ω (.inr (.key x))).str.val ^^^ (ω (.inr (.key y))).str.val = (ω (.inr (.key x'))).str.val ^^^ (ω (.inr (.key y'))).str.val) : False := by
      refine n ⟨_, r, l, c, _, List.mem_append_right _ (List.mem_append_left _ ((tr c).sum p' m m')), congrArg some ?_⟩
      rw [Scene.mate_eq p, ← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have p : G.Pair x y := .inl h.1
    have p' : G.Pair x' y' := .inl h'.1
    have n1 : x' ≠ x := by rintro rfl; exact ne ⟨rfl, p.unique p'⟩
    have n2 : y' ≠ y := by rintro rfl; exact ne ⟨Scene.Pair.unique p.symm p'.symm, rfl⟩
    have n3 : y' ≠ x := by rintro rfl; exact h.1.once h'.1
    have n4 : x' ≠ y := by rintro rfl; exact h'.1.once h.1
    have e := h.2.2.2.trans h'.2.2.2.symm
    obtain ⟨k, r, l, c, is, rest⟩ := newest (S := fun k => k = .key x ∨ k = .key y ∨ k = .key x' ∨ k = .key y') ⟨_, mem h.2.1, .inl rfl⟩
    rcases is with rfl | rfl | rfl | rfl
    · exact main p p' c (rest _ (mem h'.2.1) (by simp) (by simpa)) (rest _ (mem h'.2.2.1) (by simp) (by simpa)) e
    · exact main p.symm p' c (rest _ (mem h'.2.1) (by simp) (by simpa)) (rest _ (mem h'.2.2.1) (by simp) (by simpa)) (Nat.xor_comm .. ▸ e)
    · exact main p' p c (rest _ (mem h.2.1) (by simp) (by simpa using n1.symm)) (rest _ (mem h.2.2.1) (by simp) (by simpa using n4.symm)) e.symm
    · exact main p'.symm p c (rest _ (mem h.2.1) (by simp) (by simpa using n3.symm)) (rest _ (mem h.2.2.1) (by simp) (by simpa using n2.symm))
        (Nat.xor_comm .. ▸ e.symm)
  · replace h := o.sums.1 h
    obtain ⟨z, oz, f, up⟩ := logs false s m
    have main {x y} (p : G.Pair x y) (has : u.book.Has (.key x)) (no : ¬ z.Has (.key x))
        (e : (ω (.inr (.key x))).str.val ^^^ (ω (.inr (.key y))).str.val = s) : False := by
      obtain ⟨r, l, c⟩ := at_ has
      refine n ⟨_, r, l, c, _, List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨s, up _ rfl no, rfl⟩)), congrArg some ?_⟩
      rw [Scene.mate_eq p, ← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    by_cases hx : z.Has (.key x)
    · refine main (.inr h.1) h.2.2.1 (fun hy => ?_) (Nat.xor_comm .. ▸ h.2.2.2)
      have : ∃ w : Key (On T) × Key (On T), z.Sums G w.1 w.2 s := ⟨(x, y), oz.sums.2 ⟨h.1, hx, hy, h.2.2.2⟩⟩
      simp [Book.Fails, Book.sum, this] at f
    · exact main (.inl h.1) h.2.1 hx h.2.2.2
end

theorem rare_dies (G : Scene F) {γ : ℝ} (hγ : F.suite.Spread γ) {h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)}
    {g : @Move T → σ → Prog (Told F) Told.Ans (@Answer T × σ)} {g' : @Move T → τ → Tr F (@Answer T × τ)} (hh : ∀ x z, NoDraw (h x z))
    (hg : ∀ m z, NoDraw (g m z)) (hg' : ∀ m z, NoDraw (g' m z)) {w : @Move T → ℕ} (hw : ∀ m z, (g' m z).Spent Beg.cost (w m))
    {A : Prog (@Move T) (fun _ => @Answer T) α} (hA : NoDraw A) {held : ℕ} (hA' : Weighs w A held) (N M : ℕ) (s : σ) (v : τ) (z : η) :
    Rare G.laws (fun ω => Dies G h g g' N M ω A (s, {}) (v, {}, z))
      (N * (2 * N + held + 2) / 2 ^ F.bits + M * (N + held + 1) * .ofReal γ + held / 2 ^ 256) := by
  have nJ := serve_noDraw' (joint_noDraw (G := G) hh hg hg') hA ((s, {}), v, {}, z)
  have nT := serve_noDraw' (inner_noDraw (G := G) hh) (serve_noDraw' hg' hA v) ({}, z)
  have later (ω) := last_later (G := G) (h := h) (ω := ω) (serve_spent hw hA' v) ({}, z)
  have spied (cap K n) {ε : ℝ≥0∞} (one : ∀ t, G.cls cap t → ∀ s, mean (G.law t) (fun v => ind (G.shown t v = some s)) ≤ ε) :=
    Rare.exists n fun i _ => rare_spy (cls := G.cls cap) (i := i) (W := fun a => G.Hits cap K a.2.2.2.1) G
      (fun t c => Scene.mate_ne (Bool.and_eq_true_iff.1 c).1) (fun _ _ t _ c => hits_rare (one t c)) nJ
  obtain ⟨ε, hε, rare⟩ : ∃ ε : ℝ≥0∞, (2 ^ 256)⁻¹ = ε ∧ ∀ k s, mean (G.laws (.inr (.sec k))) (fun v => ind (F.suite.secretBits v.secret = s)) ≤ ε :=
    ⟨_, rfl, fun k => secret_rare (G := G) (t := .sec k)⟩
  have guessed := Rare.exists (ν := G.laws) (ε := ε) held fun j _ => rare_last (ν := G.laws) nT (serve_avoids inner_avoids _ _)
    (fun a => .inr (.sec ((a.2.1.guess[j]?.map (·.1)).getD .common))) (fun _ => ⟨_, rfl⟩)
    (fun a r => F.suite.secretBits r.secret = (a.2.1.guess[j]?.map (·.2)).getD 0) fun _ => rare _ _
  refine (((spied false (2 * N + held + 2) N fun _ => str_rare).or (spied true (N + held + 1) M fun _ => cap_rare hγ)).or guessed).mono (fun ω d => ?_)
    (le_of_eq (by simp only [div_eq_mul_inv, mul_assoc, hε]; push_cast; rfl))
  obtain ⟨u, e, L, suf, a, hN, hM, bad, logs, guess⟩ := dies_shape (l := []) d ⟨⟨List.nodup_nil, nofun⟩, nofun, nofun, nofun⟩
  have early (c) (s) (m : s ∈ e.log c) : ∃ x : Book F, x.Of ω ∧ x.Fails G c s ∧
      ∀ t, G.finds t → ¬ x.Has t → s ∈ (last G h (reset ω (.inr t) (Raw.zero F)) (A.serve g' v) ({}, z)).log c := by
    rcases logged (y := ({}, z)) _ nofun (logs c m) with x | ⟨x, o, f, -, up⟩
    · exact ⟨{}, nofun, by cases c <;> simp [Book.Fails, Book.find, Book.sum, Book.Sums, Book.Shows], fun t _ _ => last_log _ _ c x⟩
    · exact ⟨x, o, f, fun t => up t _⟩
  rcases accident a bad _ early with ⟨y, m, hit⟩ | ⟨t, r, l, c, hit⟩
  · obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.1 (guess m)
    refine .inr ⟨j, lt.trans_le (by simpa using (later ω).guesses), ?_⟩
    have : (solve ω ((A.serve g' v).serve (inner G h) ({}, z))).2.1.guess[j]? = some _ := List.getElem?_eq_getElem lt
    rw [this]; exact hit
  · have f : G.finds t := let ⟨_, _, e⟩ := hit; Scene.finds_of e
    have cl : G.cls t.isCap t := by simp [Scene.cls, f]
    have few := (a.count ((List.suffix_cons ..).trans c) (p := G.finds) (q := G.finds) fun _ h => ⟨h, h⟩).trans hN
    have hits {K} (len : (G.aims t.isCap (last G h (reset ω (.inr t) (Raw.zero F)) (A.serve g' v) ({}, z)) l (ω (.inr (G.mate t)))).length ≤ K) :=
      spy_hits (cls := G.cls t.isCap) (other := G.mate) (W := fun a => G.Hits t.isCap K a.2.2.2.1) nJ (c.trans suf) (Nat.zero_le _) ⟨List.nodup_nil, nofun⟩ cl rfl
        (by rw [joint_last]; exact ⟨len, hit⟩)
    have l1 := (later (reset ω (.inr t) (Raw.zero F))).logs
    have l2 := (later (reset ω (.inr t) (Raw.zero F))).miss
    have cnt {q n} (x : u.named.countP q ≤ n) (i : ∀ k, G.cls t.isCap k → q k) : l.countP (G.cls t.isCap ·.1) < n := by
      have := (a.count c (p := G.cls t.isCap) (q := q) fun k y => ⟨(Bool.and_eq_true_iff.1 y).1, i k y⟩).trans x
      rwa [List.countP_cons_of_pos (by exact cl)] at this
    refine .inl ?_
    cases cap : t.isCap <;> simp only [cap, Scene.aims, List.length_append, Scene.strings_length, Scene.sums, List.length_map, ← List.countP_eq_length_filter,
      Bool.false_eq_true, if_false, if_true, List.length_cons, List.length_nil] at hits cnt l1 l2
    · exact .inl ⟨_, cnt hN fun k y => (Bool.and_eq_true_iff.1 y).1, hits (by omega)⟩
    · exact .inr ⟨_, cnt hM fun k y => by cases k <;> simp [Scene.cls, Term.isCap] at y ⊢, hits (by omega)⟩

end KeyMoves.Bytes
