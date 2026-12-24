import Cost.Proof.Recipe.Runs
import Common.Ladder.Proof.Verify
/-! # The counted recipe -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Common.KeyOnly Val Cost.Mldsa Circuit Shape
open Data (code)
variable {O : Oracles} {F : Signer} [Coded F] {α' : Type} {c c' : Code} {B : Bounds} {ok : Val → Prop}

/-- The first step keeps the instance's code, makes the key, and starts the table and the simulator at 0. -/
def startCode : Code := .pair (.num 0) (.pair (.num 0) (.pair .id (.pair key_made.code (.num 0))))
def recording (c c' : Code) : Reduction := ⟨startCode, readCode, hostCode c, c'⟩
theorem size_recording (c c' : Code) : (recording c c').size ≤ c.size + c'.size + 11500 := by
  have := size_hostCode c; have := Sized.out (c := readCode); have := Sized.out (c := key_made.code)
  simp only [recording, Reduction.size, startCode, Code.size, Nat.size_zero]; omega
theorem start_ev (h : ok (num 0)) (i : Instance) : Ev O.library (code i) ((), (i, num 0, [], []))
    (both (sized 1) fun (s : Mem) t => memory ok s t ∧ s.2.2.2 = []) startCode 9600008 :=
  (((ev_num 0 1).two ((ev_num 0 1).two ((ev_id (r := asCode) rfl).two ((key_made.spec _ i).two (ev_num 0 1))))).as
    fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, u, _, e₄, p₄, p₅⟩ => by
      obtain rfl := p₁.1; obtain rfl := p₂.1; obtain rfl := p₅.1; subst e₁ e₂ e₃ e₄ p₃
      exact ⟨⟨rfl, le_rfl⟩, ⟨_, u, rfl, Tbl.blank, p₄, h⟩, rfl⟩).le (by omega)
def layerBy (O : Oracles) (F : Signer) [Coded F] (c : Code) (last : Bytes × Sig → PK → Prog O.Q O.R α') :
    Layer Unit (Replies F) (Bytes × Sig) Instance O.R α' :=
  ⟨Mem, Empty, Void, fun _ => .pure (), fun i => (pure ((), (i, num 0, [], [])) : Prog O.Q O.R _).via (up O),
    fun x s => (hostBy O F c x s).via (up O), fun a s => (last a (.of s.1.1 s.1.2)).via (up O)⟩
theorem run_layerBy (last : Bytes × Sig → PK → Prog O.Q O.R α') (A : Forger F) (i : Instance) : (layerBy O F c last).run (fun _ => A) i =
    A.serve (hostBy O F c) (i, num 0, [], []) >>= fun r => last r.1 (.of r.2.1.1 r.2.1.2) := by
  refine .trans (congrArg (aside _) ?_) (aside_up (fun _ => .pure ()) _)
  exact .trans (congrArg (Prog.bind · fun r : (Bytes × Sig) × Mem => (last r.1 (.of r.2.1.1 r.2.1.2)).via (up O))
    (serve_via' (up O) (hostBy O F c) A (i, num 0, [], []))) (Cost.via_bind _ _ _).symm
theorem records_of (hc : Bounded O F c B ok) {s : Mem} {t : Val} (hs : memory ok s t) {n : ℕ} (hn : s.2.2.2.length ≤ n) :
    O.Records F (recording c c') n (B.attempts * B.candidates) t := by
  obtain ⟨tbl, u, rfl, h1, h2, h3⟩ := hs
  refine ⟨?_, fun a => wired_read rfl h1 a _, kept_form h1 fun f x => value_comp (c := overlayCode) rfl, ⟨n * cellBits, ?_, (h1.mono hn).2.2.2, trivial⟩, ?_⟩
  · rintro (y | y) hy
    · exact ((read_ex (F := F) h1 y).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ =>
        ⟨by clear * - l l'; beta_reduce; omega, ⟨a, p.1.symm⟩, p.2⟩
    · cases hy
  · rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right (by decide)
  · rintro (y | y) hy
    · cases hy
    · refine Ends.mono ?_ ((answer_sim hc y h1 h2 h3).ends (grounded O) 0)
      rintro r - ⟨_, _, ⟨⟨-, -, q⟩, -⟩, -⟩
      exact ⟨_, by beta_reduce; rw [show cellBits = 32768 from rfl]; omega, q.2.2, trivial⟩
variable [Data α'] [Nonempty α'] [Faithful α']
theorem recorded (hc : Bounded O F c B ok) (h0 : ok (num 0)) {last : Bytes × Sig → PK → Prog O.Q O.R α'} {b q w T : ℕ} {n' : ℕ → ℕ}
    (h' : ∀ a k u, pkey k u → Ex O.library 0 O.port (pair (code a) u) (last a k) (sized b) c' (n' (code a).size))
    (hT : ∀ k ≤ w, 9600009 + 2 ^ 18 + (q * O.perCall B w + (n' k + 12 + k + b)) ≤ T) {A : Forger F} (hA : Capped A q w) :
    let M := recording c (.comp c' (.pair .fst (.comp .fst (.comp .snd (.comp .snd .snd)))))
    O.RunsRecorded F α' M A B q T ∧ ∀ i, Ladder.Same ((O.around F α' M).run (fun _ => A) i)
      (A.serve (hostBy O F c) (i, num 0, [], []) >>= fun r => last r.1 (.of r.2.1.1 r.2.1.2)) := by
  intro M
  have ρ := O.hash_fits
  have start (i : Instance) := lifted (Ex.pure (δ := 0) (J := O.port) (h := start_ev (O := O) h0 i)).out
  have C : Certified O.library 0 M Sum.isLeft (layerBy O F c last) (low O) (fun k s t => k = 0 ∧ memory ok s t)
      (2 ^ 18) (9600009 + 2 ^ 18) (B.reply + O.ρ) (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15)
      (fun x => O.perCall B (code x).size) fun a => n' (code a).size + 12 + (code a).size + b := ⟨
    fun i hi => (start i).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.1, h1.2.trans (by omega)⟩, 0, ⟨rfl, h2.1⟩, by omega⟩,
    by
      rintro (y | m) s _ k hx ⟨-, tbl, u, rfl, h1, -⟩
      · exact lifted ((read_ex h1 y).out.left (·, s) fun r z g ⟨u, u'⟩ => ⟨⟨u.1, u.2.trans (Nat.le_add_left _ _)⟩, rfl, by omega⟩)
      · exact (Bool.noConfusion hx),
    by
      rintro (y | m) s _ k hx ⟨rfl, tbl, u, rfl, h1, h2, h3⟩
      · exact absurd rfl hx
      · exact (lifted (answer_sim hc m h1 h2 h3)).mono fun y z g ⟨u, u'⟩ =>
          ⟨⟨u.1.1, u.1.2.trans (by omega)⟩, 0, ⟨rfl, u.2.1⟩, by omega⟩,
    by
      rintro a s _ k ⟨rfl, tbl, u, rfl, h1, h2, h3⟩
      exact (lifted ((h' a _ u h2).after (k := 9) rfl).out).mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have top : 9600009 + 2 ^ 18 + q * O.perCall B w ≤ T := by have := hT 0 (Nat.zero_le _); omega
  have charged : Charged Sum.isLeft (fun x : Bytes ⊕ F.Call => O.perCall B (code x).size)
      (fun a => n' (code a).size + 12 + (code a).size + b) A (q * O.perCall B w + (T - (9600009 + 2 ^ 18 + q * O.perCall B w))) :=
    Charged.of_calls (fun x hx hb => O.perCall_mono B (by cases x <;> simp_all)) (by simpa using hA.1) hA.2.1
      (spends_mono (fun a (u : (code a).size ≤ w) => by have := hT _ u; omega) hA.2.2)
  have G : Grounded O.library O.R O.ρ (low O) := low_grounded
  have own (p : Forger F) : ∀ (s : Mem) t N j, memory ok s t → Charged Sum.isLeft (fun x : Bytes ⊕ F.Call => O.perCall B (code x).size)
      (fun a => n' (code a).size + 12 + (code a).size + b) p N → ∀ i, N ≤ i → Law.Calls Sum.isRight p j →
      s.2.2.2.length + j * (B.attempts * B.candidates) ≤ q * (B.attempts * B.candidates) → M.Own α' O.R O.library Sum.isLeft O.ρ
        (B.reply + O.ρ) (O.Records F M (q * (B.attempts * B.candidates)) (B.attempts * B.candidates)) p t i := by
    induction p with
    | ret a => exact fun s t N j hs hN i hi _ hj => ⟨records_of hc hs (by omega), (C.own G (ok := fun _ => True)
        (fun _ _ _ _ => trivial) (.ret a) s t 0 N i ⟨rfl, hs⟩ hN hi).2⟩
    | draw l f ih => exact fun s t N j hs hN i hi hk hj =>
        ⟨records_of hc hs (by omega), fun y hy => ih y s t N j hs (hN y hy) i hi (hk y hy) hj⟩
    | ask x f ih =>
      refine fun s t N j hs hN i hi hk hj => ⟨records_of hc hs (by omega), ?_⟩
      cases x with
      | inl y => exact fun r => ih r s t N j hs (hN r) i hi (hk.2 r) hj
      | inr m =>
        obtain ⟨tbl, u, rfl, h1, h2, h3⟩ := hs
        have a : O.perCall B (code (.inr m : Bytes ⊕ F.Call)).size ≤ N := hN.1
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have : 1 ≤ j := hk.1; omega⟩
        refine Ends.mono ?_ ((answer_sim hc m h1 h2 h3).ends (grounded O) _)
        rintro z j' ⟨y, g, ⟨u, u'⟩, hj'⟩
        have := u.2.2.2.1
        exact ⟨by omega, ⟨⟨_, u.1.1.symm⟩, u.1.2.trans (by omega)⟩, ih _ y.2 _ (N - O.perCall B (code (.inr m : Bytes ⊕ F.Call)).size) j
          u.2.1 (hN.2 _) _ (by omega) (hk.2 _) (by rw [Nat.succ_mul] at hj; omega)⟩
  refine ⟨⟨fun i hi => Ends.mono ?_ ((start i).ends G _), ?_⟩, fun i => ?_⟩
  · rintro z j ⟨y, g, ⟨⟨h1, h2, h3⟩, h4⟩, hj⟩
    exact ⟨by omega, ⟨⟨_, h1.1.symm⟩, h1.2.trans (by omega)⟩, own _ y.2 _ _ q h2 charged _ (by omega) hA.1 (by rw [h3]; simp)⟩
  · exact M.pointwise_below Sum.isLeft (m := anyCall) (show Plain anyCall M.ans 1 from (inferInstance : Plain anyCall readCode 1))
      (show readCode.simple by decide)
  · rw [← run_layerBy]
    have H := (C.sound (A := fun _ => A) Lands.rfl (fun z => z.elim) (fun z => z.elim) fun _ => charged).2 i (size_instance i)
    rw [zero_mul] at H
    exact (same_of_close H).symm
omit [Data α'] [Nonempty α'] [Faithful α']
/-- The host on the machine's states has the law of the recipe's host. -/
theorem served {state : Val → F.Sim} (hc : Bounded O F c B ok) (h0 : ok (num 0)) (e0 : state (num 0) = F.simStart)
    (law : ∀ (k : Public) x v, ok v → Ladder.Same ((fun r => (decode r.fst, state r.snd)) <$> O.result c (pair (code k) (pair (code x) v)))
      ((F.sim k x (state v)).via fun ct => O.hash (List.ofFn ct))) (A : Forger F) (i : Instance) (f : Bytes × Sig → PK → Prog O.Q O.R α') :
    Ladder.Same (A.serve (hostBy O F c) (i, num 0, [], []) >>= fun r => f r.1 (.of r.2.1.1 r.2.1.2))
      ((toNma F A i).via O.hash >>= fun a => f a (.of i.1 i.2)) := by
  have H := serve_same (h := hostBy O F c) (h' := fun x s => (fun r => (r.1, s.1, r.2)) <$> (KeyOnly.simHost F s.1 x s.2).via O.hash)
    (fun s : Mem => (s.1, state s.2.1, s.2.2.1, tableOf s.2.2.2)) (fun s => ok s.2.1) ?_ ?_ A (i, num 0, [], []) h0
  · refine .trans (.of_eq (Law.map_bind (fun r : _ × Mem => (r.1, r.2.1, state r.2.2.1, r.2.2.2.1, tableOf r.2.2.2.2)) _
      fun r => f r.1 (.of r.2.1.1 r.2.1.2)).symm) (.trans (H.left _) (.of_eq ?_))
    have keep (p : Forger F) : ∀ s, p.serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> (KeyOnly.simHost F s.1 x s.2).via O.hash) (i, s) =
        (fun r => (r.1, i, r.2)) <$> (p.serve (KeyOnly.simHost F i) s).via O.hash := by
      induction p with
      | ret a => exact fun _ => rfl
      | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
      | ask x k ih =>
        intro s
        refine (Law.map_bind _ ((KeyOnly.simHost F i x s).via O.hash) _).trans ((congrArg _ (funext fun r : Replies F x × _ => ih r.1 r.2)).trans ?_)
        exact (bind_bind _ _ _).symm.trans (congrArg (Prog.bind · _) (Cost.via_bind _ _ _).symm)
    change Prog.bind (A.serve _ (i, state (num 0), [], tableOf [])) _ = _
    rw [keep, e0, toNma, Common.via_map]
    exact (Law.map_bind ..).trans (Law.map_bind Prod.fst ((A.serve (KeyOnly.simHost F i) (F.simStart, [], fun _ => none)).via O.hash)
      fun a => f a (.of i.1 i.2)).symm
  · rintro (x | x) s hs
    · refine .of_eq ?_
      change _ = (fun r => (r.1, s.1, r.2)) <$> ((·, _) <$> KeyOnly.read (tableOf s.2.2.2) x).via O.hash
      rw [Common.via_map, read_hash, ← overlay_layered (ν := fun z => .pure (O.some z).some)]
      exact (bind_bind (O.overlay s.2.2.2 x) _ _).trans (bind_bind (O.overlay s.2.2.2 x) (fun o => .ret (o, state s.2.1, s.2.2.1, tableOf s.2.2.2))
        fun r => .ret (r.1, s.1, r.2)).symm
    · have e : ((F.sim s.1 x (state s.2.1)).via fun ct => (call (List.ofFn ct) : P Out)).via O.hash =
          (F.sim s.1 x (state s.2.1)).via fun ct => O.hash (List.ofFn ct) := by
        generalize F.sim s.1 x (state s.2.1) = p
        induction p with
        | ret a => rfl
        | draw l k ih => exact congrArg _ (funext ih)
        | ask y k ih => exact congrArg _ (funext ih)
      simp only [KeyOnly.simHost, hostBy, answerBy, Common.via_bind, Common.via_pure, e, record_hash, map_bind, map_pure, bind_map_left,
        Functor.map_map]
      refine .trans (.of_eq ?_) ((law s.1 x s.2.1 hs).left _)
      rw [bind_map_left]
      exact bind_congr fun r => map_eq_pure_bind ..
  · rintro (x | x) s hs
    · exact spends_map (G := fun r : Out × Mem => ok r.2.2.1) (·, s) (fun _ _ => hs) (spends_any (O.overlay s.2.2.2 x))
    · obtain ⟨p, p'⟩ := hc s.1 x s.2.1 hs
      refine spends_bind' (p := O.result c (pair (code s.1) (pair (code x) s.2.1))) (F := fun r : Val => ok r.snd)
        (G := fun r : F.Reply x × Mem => ok r.2.2.1) (fun r hr => spends_map (G := fun r : F.Reply x × Mem => ok r.2.2.1) _ (fun _ _ => hr) (spends_any _)) ?_
      rw [result_eq]
      exact spends_map (G := fun r : Val => ok r.snd) Prod.fst (fun _ h => h) (spends_self (P := fun r : Val × ℕ => ok r.1.snd) (Ends.mono (fun _ _ h => h.2.1) p') p)
theorem last_sum {x y z a b c k d e e' f : ℕ} (p : x ≤ y) (p' : e + d + (z + 1 + k + f) ≤ a + b + c) (h : e' + 12 ≤ e) :
    e' + d + (x + (z + 1 + 12 + k + f)) ≤ y + a + b + c := by omega
theorem Oracles.recipe_ge (O : Oracles) (B : Bounds) (ha : B.attempts < 2 ^ 64) (hm : B.candidates < 2 ^ 64) (q : ℕ) {k w : ℕ} (h : k ≤ w) :
    9600009 + 2 ^ 18 + (q * O.perCall B w + (330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1 + 12 + k +
      50000)) ≤ O.recipeSteps B q w := by
  have := total O h
  have s1 := Nat.size_le.2 ha; have s2 := Nat.size_le.2 hm
  have e : 2 * O.toll (B.message + w + 2 ^ 14) = O.g * (2 * ((B.message + w + 2 ^ 14) / 1088)) + 2 * O.fix := by
    unfold Oracles.toll Oracles.fix; ring
  have h1 := O.slope_le (16200 + (B.message + w))
  have g1 : O.g * ((16200 + (B.message + w)) / 1088 + 1) ≤ O.g * (2 * ((B.message + w + 2 ^ 14) / 1088)) := Nat.mul_le_mul_left _ (by omega)
  have g2 := Nat.mul_le_mul_left B.candidates (show 3213400 + B.candidates.size + 23 ≤ 2 ^ 22 by omega)
  have g3 := Nat.mul_le_mul_left B.attempts (show O.perAttempt (B.message + w) B.candidates + B.attempts.size + 23 ≤
      2 ^ 23 + 2 ^ 5 * (B.message + w) + 2 * O.toll (B.message + w + 2 ^ 14) + B.candidates * 2 ^ 22 by
    unfold Oracles.perAttempt; rw [Nat.mul_add O.slope] at h1; omega)
  have g4 := Nat.mul_le_mul_left q (show O.perCall B w ≤ B.steps + (B.rate + 1) * w + 2 ^ 7 + B.attempts *
      (2 ^ 23 + 2 ^ 5 * (B.message + w) + 2 * O.toll (B.message + w + 2 ^ 14) + B.candidates * 2 ^ 22) by
    unfold Oracles.perCall; rw [Nat.add_one_mul B.rate]; omega)
  exact last_sum g4 this (by decide)
theorem recipe_of (h : Ordinary) : Recipe := fun c => by
  refine ⟨recording c (.comp (.comp (accepts_made 55 (by decide)).code argsCode) (.pair .fst (.comp .fst (.comp .snd (.comp .snd .snd))))),
    recording c (.comp (.comp target_made.code argsCode) (.pair .fst (.comp .fst (.comp .snd (.comp .snd .snd))))),
    (size_recording ..).trans ((Nat.add_le_add_right (Nat.add_le_add_left Sized.out _) _).trans (by omega)),
    (size_recording ..).trans ((Nat.add_le_add_right (Nat.add_le_add_left Sized.out _) _).trans (by omega)),
    fun O F _ B ⟨state, ok, h0, e0, hs⟩ ha hm A q w hA => ?_⟩
  have hc : Bounded O F c B ok := fun k x v hv => ⟨link_eq (R' := O.R) c _ ▸ (hs k x v hv).1, (hs k x v hv).2.1⟩
  have one := recorded (α' := Prop) hc h0 (last := fun a k => accepts O.hash 55 k a.1 a.2) (b := 50000)
    (n' := fun k => 330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1)
    (fun a k t u => by
      have := Ex.from (args (E := O.library) u) ((accepts_made 55 (by decide)).spec O (code a).size k a.1 a.2)
      exact this.mono (fun _ _ => sized_le (by decide)) le_rfl)
    (fun k => O.recipe_ge B ha hm q) hA
  have two := recorded (α' := World.Target) hc h0
    (last := fun a k => recompute O.hash k a.1 a.2 >>= fun r => pure (r.1, r.2.1, a.2.z)) (b := 50000)
    (n' := fun k => 330004 + (447000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) + 1)
    (fun a k t u => Ex.from (args u) (target_made.spec O _ k a.1 a.2)) (fun k => O.recipe_ge B ha hm q) hA
  refine ⟨one.1, two.1, fun ν χ => ?_⟩
  have e₁ := mlwe_same (W := .romWith ν) (χ := χ) (D' := toMlwe (.romWith ν) true 55 fun k => (toNma F A k).via O.hash) fun a t =>
    (one.2 (a, t)).trans (served hc h0 e0 (fun k x v hv => (hs k x v hv).2.2) A (a, t) fun a k => accepts O.hash 55 k a.1 a.2)
  have e₂ := stmsis_same (W := .romWith ν) (b₁ := 724481) (b₂ := 724481)
    (B' := toStmsis (.romWith ν) true fun k => (toNma F A k).via O.hash) fun a t =>
    (two.2 (a, t)).trans (served hc h0 e0 (fun k x v hv => (hs k x v hv).2.2) A (a, t)
      fun a k => recompute O.hash k a.1 a.2 >>= fun r => pure (r.1, r.2.1, a.2.z))
  have bound := (nma_hash ν χ (toNma F A)).le.trans (((keyOnlyForgery (.romWith ν) true χ 55 _).1 (worlds.2.1 _ _ ν).1).trans
    (add_le_add e₁.ge e₂.ge))
  exact ⟨bound, fun C good stages κ y v u p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p =>
    h F C χ good stages κ y A v q u p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ (le_trans (by gcongr) p)⟩
end Cost.Ladder
