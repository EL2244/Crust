import Pingo.Game.Honest.Witness.Toy

/-! # Pingo, an honest run: witnesses

The printed network reaches a valid signature of the toy family with a chance above zero on random oracles, with any four of the five
signers corrupt (`Reaches`). The proof reads nothing of the run but the claims, so they leave no other reason to stop. Key and nonce are
zero, so anyone can form this signature, and the family is not proper. If the shares miss the key, some run breaks the clause on the
sum of the responses (`MissedKey`), and a signature can still form. `Witness/Keyed` has proper families with a key that is not zero. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {g : Table Γ}

/-! ## The game keeps the public values, the tapes and the fair bits -/
theorem answer_keeps (bad who) (x : Ask Γ) (z : Ideal Γ) :
    (z.answer bad who x).2.tapes = z.tapes ∧ (z.answer bad who x).2.fair = z.fair := by
  cases x <;> simp only [Ideal.answer, and_self]
  split_ifs <;> exact ⟨rfl, rfl⟩
theorem move_keeps {M : Model (scheme Γ)} {x : Move (scheme Γ)} {c c' : Config (scheme Γ)} {r : x.Reply}
    (h : Can (fix g) (M.answer x c) () (r, c') ()) :
    c'.log.pub = c.log.pub ∧ c'.shared.tapes = c.shared.tapes ∧ c'.shared.fair = c.shared.fair := by
  cases x with
  | oracle z => obtain ⟨_, -, e⟩ := can_map.1 h; cases (Prod.mk.inj e).2; exact ⟨rfl, rfl, rfl⟩
  | step i n y =>
    rw [Model.answer] at h
    split_ifs at h
    · replace h := can_draw.1 h
      obtain ⟨_, -, h⟩ := h
      replace h := can_bind.1 h
      obtain ⟨⟨⟨y, s⟩, z⟩, _, k, h⟩ := h
      cases (Prod.mk.inj (can_pure.1 h).1).2
      refine ⟨rfl, (can_serve.1 k).keeps (I := fun u => u.1.tapes = c.shared.tapes ∧ u.1.fair = c.shared.fair)
        (fun x s r t e k => ?_) ⟨rfl, rfl⟩⟩
      cases x with
      | inl o => obtain ⟨_, -, q⟩ := can_map.1 k; rw [(Prod.mk.inj q).2]; exact e
      | inr a =>
        have q : t.1 = (s.1.answer _ _ a).2 := congrArg Prod.snd (can_pure.1 k).1
        rw [q, (answer_keeps ..).1, (answer_keeps ..).2]; exact e
    · cases (Prod.mk.inj (can_pure.1 h).1).2; exact ⟨rfl, rfl, rfl⟩
  | corrupt i =>
    have e := (can_pure.1 h).1
    split_ifs at e <;> cases (Prod.mk.inj e).2 <;> exact ⟨rfl, rfl, rfl⟩
  | ideal who a =>
    rw [Model.answer] at h
    split_ifs at h
    · obtain ⟨_, k, e⟩ := can_map.1 h
      cases (Prod.mk.inj e).2; cases (can_pure.1 k).1
      exact ⟨rfl, answer_keeps ..⟩
    · cases (Prod.mk.inj (can_pure.1 h).1).2; exact ⟨rfl, rfl, rfl⟩
theorem exists_play {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id) (A : Adversary S α)
    {g : (x : O) → RO x} {y} (h : Can (fix g) S.setup () y ()) : ∃ r ∈ (fixed g (M.play C A)).support,
    ∃ st, Can (fix g) ((A (y.1, st)).serve M.answer ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩) () r () := by
  obtain ⟨r, k⟩ := (fixed g ((A (y.1, fun i => if i ∈ C then some (y.2.1 i) else none)).serve M.answer
    ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).support_nonempty
  exact ⟨r, mem_fixed.2 (can_bind.2 ⟨y, (), h, mem_fixed.1 k⟩), _, mem_fixed.1 k⟩
/-- For each value of the set-up there is a run that begins with it. -/
theorem exists_run (J : Job Γ) (C : Finset (Party Γ)) {y} (h : Can (fix g) (scheme Γ).setup () y ()) :
    ∃ r ∈ (fixed g (J.run C)).support, r.2.log.pub = y.1 ∧ r.2.shared.tapes = y.2.2.tapes ∧ r.2.shared.fair = y.2.2.fair := by
  obtain ⟨r, m, _, k⟩ := exists_play (Model.static fun _ => Γ.row.f) C J.network h
  refine ⟨r, m, (can_serve.1 (show Can _ _ _ (r.1, r.2) _ from k)).keeps
    (I := fun u => u.1.log.pub = y.1 ∧ u.1.shared.tapes = y.2.2.tapes ∧ u.1.shared.fair = y.2.2.fair)
    (fun x s r t e k => ?_) ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨a, b, c⟩ := move_keeps k
  exact ⟨a.trans e.1, b.trans e.2.1, c.trans e.2.2⟩
theorem pure_inj {α : Type} {a b : α} (h : (pure a : PMF α) = pure b) : a = b :=
  (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl : a ∈ (pure b : PMF α).support)

namespace Toy
variable {v o : Vec 5 Fq}
/-- FIPS 204's hash gives one answer at all inputs. The other oracles give any values that they can take. -/
def table {Γ : Family} : Table Γ
  | .other (.fips _) => answer
  | z => (Folding.answers (unif Dig) (unif F) Other.law z).support_nonempty.some
theorem table_mem (z : Ora Γ) : table z ∈ (Folding.answers (unif Dig) (unif F) Other.law z).support := by
  rcases z with _ | _ | _ | _ | z
  iterate 4 exact Set.Nonempty.some_mem _
  cases z
  iterate 5 exact Set.Nonempty.some_mem _
  exact PMF.mem_support_uniformOfFintype (α := Out) _
/-- The matrix and the key are zero. -/
def pub : Public Unit := ⟨((0, 0), image 0 0), ()⟩
theorem image_zero (A : Mat) : image A 0 = 0 := by
  have z (n) : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
  simp [Common.image, z, app_zero]
theorem run_exists (C : Finset (Party (toy v))) : ∃ r ∈ (fixed table ((job v o).run C)).support,
    r.2.log.pub = pub ∧ r.2.shared.tapes = tapes ∧ r.2.shared.fair = fair :=
  exists_run (job v o) C (y := (pub, fun _ => ⟨pub, fun _ => part v, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩,
    ⟨tapes, fair, fun _ _ _ => False, fun _ _ _ => none⟩)) <|
  can_draw.2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl,
    can_draw.2 ⟨tapes, PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨fair, PMF.mem_support_uniformOfFintype _, can_pure.2 ⟨rfl, rfl⟩⟩⟩⟩⟩

/-! ## No reason to stop -/
/-- The end of a run on the chosen values. -/
structure Chosen (e : End (toy v)) : Prop where
  (g : e.g = table) (pub : e.pub = pub) (tapes : e.ideal.tapes = tapes) (fair : e.ideal.fair = fair) (s : e.s = 0)
  (part : ∀ i A, (e.state i).part A = part v)
variable {e : End (toy v)} {x : Ready (toy v)} {b k : Serial} {u : Opened (toy v)} {a : Slot (toy v) → Secret (toy v)}
theorem Chosen.ready (h : Chosen e) {m : Made (toy v)} (p : e.Pooled (job v o) m) : ∃ x, m = .ready x := by
  rcases m with _ | _ | x
  · exact p.elim
  · obtain ⟨⟨j, hj⟩, p⟩ := p
    obtain ⟨n, t, -, -, p⟩ := p j hj
    rw [h.tapes, piece_one, End.part, h.part] at p
    exact (p (fits (m := 14) (D := 0) (show 44 ≤ 50 by decide) (by norm_num) (mask_small (show 5 ≤ 17 by decide) j))).elim
  · exact ⟨x, rfl⟩
theorem Chosen.opens (h : Chosen e) (p : e.Opens (job v o) x b k u a) : u.sum k = 0 ∧ u.pick k = some (0, ⟨JointTest.seedOf answer, challenge⟩) ∧
    ∀ i, (a i).leaf = leaf ∧ (a i).nonce = 0 ∧ (a i).score = 0 := by
  have n i : (a i).leaf = leaf ∧ (a i).nonce = 0 := by
    obtain ⟨_, _, l, y, -⟩ := p.drawn i
    exact ⟨congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 l), congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 y)⟩
  have s : u.sum k = 0 := p.sum.trans (sum_eq_zero fun i _ => by
    rw [(n i).2, show JointTest.parts (0 : Nonce) = 0 from rfl, image_zero]; funext i; simp [JointTest.cells])
  have H : e.hash = fun _ => answer := funext fun _ => by rw [End.hash, h.g]; rfl
  have c : u.pick k = some (0, ⟨JointTest.seedOf answer, challenge⟩) := by
    refine (pure_inj (p.choice.symm.trans ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed)).trans ?_
    rw [H, s, chooseOf]
    simp only [ball]
    rw [JointTest.Rules.pick, if_pos (show ((0 : Pad 10) 0).val % 16 = 0 from rfl), List.finRange_succ, List.filter_cons_of_pos (by simpa using fit), List.head?_cons, Option.map_some]
  refine ⟨s, c, fun i => ⟨(n i).1, (n i).2, ?_⟩⟩
  obtain ⟨_, _, -, -, y⟩ := p.drawn i
  exact congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 (y _ c id))
theorem filled_sent (x : Squares.Secrets) (r c M σ) {s s' : Coin.Score} (h : (s.val + x.mask - x.n) / 2 ^ 13 = (s'.val + x.mask - x.n) / 2 ^ 13) :
    x.filled r ⟨c, M, σ, s⟩ = x.filled r ⟨c, M, σ, s'⟩ :=
  congrArg (Relation.Shared.mk _ _ · _) (funext fun e => by cases e <;> first | exact h | rfl)
theorem Chosen.proves (h : Chosen e) (p : e.Opens (job v o) x b k u a) (c i) : ¬ e.Excused (job v o) x b k u c i (a i) := by
  obtain ⟨l, -, s⟩ := (h.opens p).2.2 i
  rintro (f | ⟨ϱ, hϱ, f⟩)
  · exact f
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hϱ
  have z := base_lengths (v := v) (c := c.2.c) (L := (job v o).L) (j := (job v o).seat b i) (End.name (job v o) x b k u c i)
  unfold Failing at f
  rw [h.tapes, End.part, h.part, l, s] at f
  rw [masks_toy] at f z
  refine f.elim (· base_passes) fun f => f ?_
  have m : (base 0).mask = 0 := by simp [Squares.Secrets.mask, base]
  have q (s : Coin.Score) : (s.val + (base 0).mask - (base 0).n) / 2 ^ 13 = 0 := by
    have : s.val < 8192 := ZMod.val_lt s
    rw [m, show (base 0).n = 0 from rfl]; omega
  exact filled_sent (base 0) row _ _ _ ((q _).trans (q (u.o k i)).symm) ▸ z
theorem rounded_zero (c : Challenge) (z : Vec 5 Fq) : rounded pub.key.pk c z = 0 := by
  have h : scaleUp (high (0 : Vec 6 Fq)) = 0 := funext fun _ => by simp [scaleUp, high_form, modpm]
  have a : Mat.app 0 z = 0 := funext fun _ => by simp [Mat.app, ringMul]
  simp only [rounded, pub, KeyOnly.Public.pk, PK.of, image_zero, h, a, scale_zero, sub_zero]
theorem high_zero : (JointTest.Rules.spec 3 20250).high pub.key 0 0 = 0 := funext fun i => by
  have a (z) : Mat.app 0 z = 0 := funext fun _ => by simp [Mat.app, ringMul]
  have p : (JointTest.Rules.spec 3 20250).point pub.key 0 = fun _ => 12276 := by
    rw [JointTest.Rules.point, show pub.key.1.2 = 0 from rfl, a, add_zero]
    funext i; show (8184 * ((0 : ZMod (2 ^ 10)).val : Fq) + 4092 * ((3 : ℕ) : Fq)) = _; simp; norm_num
  have m : (JointTest.Rules.spec 3 20250).move pub.key 0 0 i = 0 := if_neg (by simp)
  rw [JointTest.Rules.high, p, m, highBits_form]
  show useHint false 12276 + _ = (0 : ZMod 16)
  decide +kernel
theorem Chosen.signs (h : Chosen e) {c w} (p : e.Opens (job v o) x b k u a) (hc : u.pick k = some c)
    (q : e.Answers (job v o) x b k u c w a) : ((job v o).signature e.pub b (.answered u k c w)).isSome := by
  obtain ⟨s, c', n⟩ := h.opens p
  obtain rfl := Option.some.inj (hc.symm.trans c')
  have y : ∑ i, JointTest.parts (a i).nonce = 0 := sum_eq_zero fun i _ => by rw [(n i).2.1]; rfl
  have f := q.forms
  have z := q.response
  rw [y, h.s] at z
  dsimp only at f
  rw [z, s, h.pub, rounded_zero, high_zero] at f
  rw [h.pub, f ((size_centred_modq _).trans_lt ?_) ?_ ?_]
  · rfl
  · refine lt_of_le_of_lt (size_le_iff_abs.2 fun i => ?_ : _ ≤ 1) (by norm_num)
    simp only [Prod.fst_zero, scale_zero, add_zero, offset, JointTest.offsetVec]
    split_ifs <;> simp
  · refine lt_of_le_of_lt (size_le_iff_abs.2 fun i => ?_ : _ ≤ 0) (by norm_num)
    simp [centred]
  · have : useHint false 0 = 0 := by decide +kernel
    simp [weight, hints, highBits_form, this]
/-- Each block that is taken ends with all answers and a signature. -/
theorem Chosen.answered (h : Chosen e) {t} (p : e.Ends (job v o) x b t) :
    ∃ u k c w a, t = .answered u k c w ∧ e.Opens (job v o) x b k u a ∧ u.pick k = some c ∧ e.Answers (job v o) x b k u c w a := by
  rcases t with _ | u | ⟨u, k, c, π⟩ | ⟨u, k, c, w⟩
  · exact p.elim
  · obtain ⟨⟨a, p⟩, n⟩ := p 0 (show (0 : Serial) < 1 by decide)
    obtain ⟨-, c, s⟩ := h.opens p
    refine (n ⟨by rw [c]; rfl, ?_⟩).elim
    rw [p.window (by rw [c]; rfl) fun _ => id, sum_eq_zero fun i _ => (s i).2.2, h.fair]
    exact coin_window ..
  · obtain ⟨-, a, p, ⟨i, hi⟩, n⟩ := p
    exact (h.proves p c i (n i hi)).elim
  · obtain ⟨n, a, p, q⟩ := p
    exact ⟨u, k, c, w, a, rfl, p, n.2.1, q⟩
/-- A run on the chosen values takes its block, if it meets the claims. -/
theorem Chosen.taken (h : Chosen e) {r : Report (toy v)} (p : e.Good (job v o) r) :
    ∃ x, (∀ t ∈ r.tried, e.Ends (job v o) x t.1 t.2) ∧ ∃ t, t ∈ r.tried := by
  obtain ⟨x, m⟩ := h.ready p.1
  obtain ⟨p, -, n | ⟨t, n, -⟩⟩ := p.2.2 x m
  · refine ⟨x, p, List.exists_mem_of_ne_nil _ fun z => ?_⟩
    rw [z] at n; exact absurd (congrArg List.length n) (by rw [Job.numbers, List.length_ofFn]; exact zero_ne_one)
  · exact ⟨x, p, t, n⟩
theorem chosen (h : Completes) {C : Finset (Party (toy v))} (few : #C < 5) : ∃ r ∈ (fixed table ((job v (3 • v)).run C)).support,
    Chosen (End.of table r 0) ∧ (End.of table r 0).Good (job v (3 • v)) r.1.1 := by
  obtain ⟨r, m, a, b, c⟩ := run_exists (o := 3 • v) C
  obtain ⟨d, hd, dealt, good⟩ := h _ _ C table (job_fit few) r m
  have deals := job_deals d hd
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  have part i : ((End.of table r 0).state i).part = fun _ => part v := dealt.2.2.2 i
  refine ⟨r, m, ⟨rfl, a, b, c, rfl, fun i A => congrFun (part i) A⟩, good fun n => ?_⟩
  simp only [End.part, part]
  exact ⟨(deals n).1, (deals n).2 _⟩

/-! ## The witnesses -/
/-- **The network reaches a signature.** The toy family lies on a row, its strings fit, and it meets the premises of the claims. With
any set of at most four corrupt parties, the network forms a valid signature with a chance above zero on random oracles. -/
def Reaches : Prop := ∀ (v : Vec 5 Fq) (C : Finset (Party (toy v))), #C < 5 →
  (toy v).row ∈ Coin.rows ∧ (toy v).tw.Fit ∧ (job v (3 • v)).Fit C ∧ (job v (3 • v)).Deals ∧
  0 < (Model.static fun _ => (toy v).row.f : Model (scheme (toy v))).adv (rom (toy v)) C (job v (3 • v)).signed (job v (3 • v)).network
theorem reaches_of (h : Completes) : Reaches := fun v C few => by
  refine ⟨row_mem, strings_fit, job_fit few, job_deals, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  obtain ⟨r, m, c, good⟩ := chosen h few
  obtain ⟨x, ends, t, ht⟩ := c.taken good
  refine (PMF.mem_support_iff ..).1 (to_random table_mem (mem_fixed.2 (can_bind.2 ⟨r, (), mem_fixed.1 m, ?_⟩)))
  refine (Gives.mapM (w := True) fun σ hσ => ?_).seq.2 (can_pure.2 ⟨(eq_true ?_).symm, rfl⟩)
  · obtain ⟨t, ht, hσ⟩ := List.mem_filterMap.1 hσ
    obtain ⟨u, k, c, w, a, e, -, -, q⟩ := c.answered (ends t ht)
    exact .of_fixed (q.accepts σ (e ▸ hσ))
  · obtain ⟨u, k, c', w, a, e, p, hc, q⟩ := c.answered (ends t ht)
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (c.signs p hc q)
    exact ⟨True, List.mem_map.2 ⟨σ, List.mem_filterMap.2 ⟨t, ht, e ▸ hσ⟩, rfl⟩, trivial⟩

/-- With one block, the public vector does not change the moves of the network. -/
theorem run_eq (C : Finset (Party (toy v))) (o o' : Vec 5 Fq) : (job v o).run C = (job v o').run C := by
  have b (p x) (o) : (job v o).blocks p x (job v o).numbers = (fun t => [(0, t)]) <$> (job v 0).block p x 0 := by
    show (job v o).blocks p x [0] = _
    rw [Job.blocks, ← bind_pure_comp]
    exact congrArg _ (funext fun t => ite_self _)
  have c (p) : (job v o).coordinate p = (job v o').coordinate p := by
    simp only [Job.coordinate, b]; rfl
  unfold Job.run Job.network
  simp only [c]
/-- **A control.** Let each share have the constant 1 in its first polynomial, while the key and the public vector are zero. The job
still fits, and some run at a fixed table breaks the claims. -/
def MissedKey : Prop := let v : Vec 5 Fq := Pi.single 0 1
  ∀ C : Finset (Party (toy v)), #C < 5 → (job v 0).Fit C ∧
    ∃ g, ∃ r ∈ (fixed g ((job v 0).run C)).support, ∀ d ∈ (toy v).deal.support, ¬ (End.of g r d.1).Good (job v 0) r.1.1
theorem missedKey_of (h : Completes) : MissedKey := fun C few => by
  obtain ⟨r, m, c, good⟩ := chosen h few
  refine ⟨job_fit few, table, r, run_eq C _ 0 ▸ m, fun d hd bad => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  obtain ⟨x, ends, t, ht⟩ := c.taken good
  obtain ⟨x', ends', -⟩ := c.taken bad
  obtain ⟨u, k, y, w, a, e, p, hc, q⟩ := c.answered (ends t ht)
  obtain ⟨_, _, _, _, a', e', p', -, q'⟩ := c.answered (ends' t ht)
  cases e.symm.trans e'
  obtain rfl := Option.some.inj (hc.symm.trans (c.opens p).2.1)
  have y : ∑ i, JointTest.parts (a i).nonce = 0 := sum_eq_zero fun i _ => by rw [((c.opens p).2.2 i).2.1]; rfl
  have y' : ∑ i, JointTest.parts (a' i).nonce = 0 := sum_eq_zero fun i _ => by rw [((c.opens p').2.2 i).2.1]; rfl
  have s := q.sum.symm.trans q'.sum
  rw [y, y', add_right_inj, scale_add, scale_add, add_right_inj] at s
  have z : scale challenge (3 • Pi.single 0 1 : Vec 5 Fq) 0 = 0 := (congrFun s 0).trans (congrFun (scale_zero _) 0)
  revert z
  decide +kernel
end Toy
end Pingo.Honest
