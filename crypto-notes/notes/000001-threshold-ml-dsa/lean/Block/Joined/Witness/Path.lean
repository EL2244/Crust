import Block.Joined.Proof.Path.Game
/-! # The joined protocol signs with a block, and its goal can be reached

Two honest parties hold the key at `T = 2`, with caps of one block and one attempt. The relay plays under the rules of `admit`. It passes on
the messages of the engine's runs and of the rounds that follow. It reads the coin and the public part of the nonce from the value of
toss 1 and the replies of the block, and it stops at a refused move or a missing sum. The signature must be built from the sums of the
four online rounds. The chances below are shown to be positive along one path, on which the key, the matrix and the nonce are 0, the
hash is constant and toss 1 holds the public signs `level`. They show that each step of both halves can run in turn, and nothing on how
often. No party is corrupt on these paths, and no resharing is played. -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Joined.Layout (opened)
open Block.Witness (caps Relay table com gen oracle look level sig0 mem_pure mem_then mem_mapM mem_true mem_of_eq party accepts_table)
set_option linter.unusedSectionVars false
variable [Params]

/-- Key generation on the engine, and the rounds that open the key. -/
def opening : OptionT Player Key := do OptionT.mk (session 0 made ⟨0, Witness.key0, 0, 0⟩); later keygen
/-- Then a block of 238 attempts on the engine, its load, and attempt 0, which party 0 coordinates in its run 6. -/
def relay (msg : Bytes) : Player (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 6⟩, request k msg (0 : Tn))) <$> OptionT.run do
    let key ← opening
    let y ← batched 2 loaded ⟨2, key, 0, 0⟩ (0 : Tn)
    later (sign key y.1 (0 : Tn) y.2 msg); pure key
/-- The forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def bet (key : Key) (msg : Bytes) : Relay (Forgery τ) := do
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- It does so after key generation. -/
def forger (msg : Bytes) : Player (Forgery τ) :=
  (·.getD ⟨⟨default, com⟩, msg, [], 0, fun _ => false⟩) <$> OptionT.run do later (bet (← opening) msg)
/-- An honest run through both halves can end in a valid signature that the honest coordinator notes, and that is built from the
signers' own nonce and the sums of their four rounds. -/
def Signed : Prop := ∀ msg, 0 < played caps pair ∅ 2 built 4 fun _ => relay msg
omit [Params] in
/-- **The joined protocol signs**, at both parameter sets. -/
def Delivers : Prop := @Signed .small ∧ @Signed .large
omit [Params] in
/-- **The goal of the joined claims is no empty event.** -/
def Forges : Prop := ∀ [Params] msg, 0 < forgery caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => forger msg

/-! ## The relay asks for no coin -/
abbrev Bare {α : Type} (p : Relay α) : Prop := p.Calls isCoin 0
theorem Bare.bind {α β : Type} {p : Relay α} {f : α → Relay β} (h : Bare p) (h' : ∀ a, Bare (f a)) : Bare (p >>= f) := Prog.Calls.bind h h'
theorem bare_go (i n x) : Bare (go i n x) := .map (.call_zero rfl 0)
theorem bare_look (y) : Bare (look y) := .call_zero rfl 0
theorem bare_round (n x p) : Bare (round n x p) :=
  .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => .bind (bare_look _) fun _ => trivial
theorem bare_vow (n x p) : Bare (vow n x p) := .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => .bind (bare_look _) fun _ =>
  .bind (bare_look _) fun _ => .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => trivial
theorem bare_both (n x) : Bare (both n x) := .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => trivial
theorem bare_keygen : Bare keygen := .bind (bare_round ..) fun _ => .bind (bare_round ..) fun _ => .bind (bare_vow ..) fun _ =>
  .bind (bare_round ..) fun _ => .bind (bare_vow ..) fun _ => .bind (bare_both ..) fun _ => trivial
theorem bare_sign (key k a pub msg) : Bare (sign key k a pub msg) := .bind (bare_round ..) fun _ => .bind (bare_vow ..) fun _ =>
  .bind (bare_both ..) fun _ => .bind (bare_round ..) fun _ => .bind (bare_round ..) fun _ => .bind (bare_round ..) fun _ =>
  .bind (bare_round ..) fun _ => .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => trivial
theorem bare_bet (key msg) : Bare (bet key msg) := .bind (.call_zero rfl 0) fun _ =>
  .bind (Prog.Calls.via (k := 0) (fun _ => .call_zero rfl _) (.none _ 0)) fun _ => .bind (.call_zero rfl 0) fun _ => trivial

/-! ## The path -/
variable {x : Keying} {c : kit.Pub} {a : Slot} {msg : Bytes} {w : Log (scheme caps)} {k notes}
theorem fit0 : Fit (· ∈ (∅ : Finset ℕ)) com :=
  ⟨le_rfl, show 2 ≤ #({0, 1} : Finset ℕ) by decide, show #({0, 1} : Finset ℕ) ≤ 128 by decide, by simp [com]⟩
theorem name0 : enrol caps false ∅ .empty 0 gen =
    { Prep.empty with named := update Prep.empty.named 0 (some (gen, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 0) } :=
  congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, fit0, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 0, 1) by decide, trivial⟩)
abbrev keys (key : Key) : List (ℕ × ℕ × Note τ) := [(1, 0, .key key), (0, 0, .key key)]
/-- The state after the rounds that open the key. -/
def Opened (key : Key) (t : ℕ × Under caps pair ∅ 2) : Prop := ∃ x f B, key = keyOn x ∧ Keyed f x ∧ Fresh B 16 ∧ t.1 = 0 ∧
    MoulinBlock.Engine.Witness.Used t.2.1 {made} 1 ∧ t.2.1.runs.length = 2 ∧ t.2.2.2.length ≤ 1 ∧ ∃ b : Prep, b.named 2 = none ∧
      b.count = (1, 0, 0) ∧ (∀ i, (i, 2, false) ∉ b.fetched) ∧
      ∀ msg, At (cmd x level (0 : Tn) msg) t.2.2.1.1 [(1, 0), (0, 0)] (keys key) (two (held f x 0) (held f x 1)) b B
theorem leads_opening : Leads str 4 opening.run (0, start caps pair ∅ 2) fun r t => ∃ key, r = some key ∧ Opened key t := by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_passed (t := made) ⟨fun _ h => by cases h; exact on_eq ▸ le_rfl, trivial⟩ nofun on_eq
    (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) (show 0 + 2 ≤ 4 by decide)
  obtain ⟨f, hf, x, K⟩ := keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  have go := (go ⟨0, Witness.key0, 0, 0⟩ (fun _ _ => False) [] 0 (fun _ g => g = (start caps pair ∅ 2).2.1.1) _ f two_pos nofun (fun _ _ _ _ => id) rfl
    (by rintro _ rfl; rw [task_made]; exact ⟨rfl, by erw [name0]; simp⟩) hf).1
  refine go.then ?_
  rintro _ _ ⟨rfl, _, _, rfl, q, rfl⟩
  show Leads str 4 (later keygen).run _ _
  obtain rfl := q nofun
  simp only [entered, task_made, start, name0]
  refine ((can_keygen K (one (x := x) (k := level) (a := (0 : Tn)) []) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by simp) (by simp) rfl
    ⟨⟨funext fun i => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩, rfl, rfl⟩).leads bare_keygen 0 w _).mono ?_
  · simp [Log.Corrupt, clean]
  · simp [Log.Started]
  · simp [Log.Noted]
  rintro _ t ⟨_, rfl, g, ⟨rfl, B, F, A⟩, rfl⟩
  refine ⟨_, rfl, x, f, B, rfl, K, F, rfl, by simpa [MoulinBlock.Engine.Task.to] using u, hw, by simpa [MoulinBlock.Engine.Task.to] using hl, _, ?_, rfl,
    fun i => ?_, fun msg => ⟨⟨A.told.corrupt, fun i n c => (A.told.started i n c).trans (and_congr_right fun h => ?_), A.told.noted⟩, A.state, A.shared⟩⟩
  · simp [Prep.give, Prep.empty]
  · simp [Prep.give, Prep.empty]
  · obtain rfl : n = 0 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; exact h.elim (·.2) (·.2)
    rfl
theorem honest (T : Told (cmd x c a msg) w k notes) (h j) : (model caps).Honest w h j := ⟨party.2 trivial, fun q => (T.corrupt ▸ (party.1 q).1 : clean _)⟩
theorem stays (T : Told (cmd x c a msg) w k notes) {s new} : ¬ (model caps).Agreed w s (hold x) new := fun ⟨aux, ag⟩ => by
  have no (j n) : ¬ w.Started j n (.reshare (hold x) new aux) := fun e => by
    have := ((T.started ..).1 e).2; rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> cases this
  cases s
  · obtain ⟨c, _, p⟩ := ag; exact let ⟨n, e⟩ := party.1 p; no c n e
  · refine absurd ag (not_le.2 ((card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ p => ?_)).trans_lt two_pos))
    exact p.elim (fun p => let ⟨n, e⟩ := party.1 p; no c n e) (· (honest T _ _))
theorem line (T : Told (cmd x c a msg) w k notes) {s h} (l : (model caps).Line w s (hold x) h) : h = hold x := by
  induction l with
  | first => rfl
  | next _ a _ _ ih => exact absurd (ih ▸ a) (stays T)
theorem bears {P : ℕ → Prop} {i : DecidablePred P} (h : ∀ c, ¬ P c) : (model caps).tolerates com (@filter _ P i com.parties) :=
  Witness.bears fun c p => (h c p).elim
theorem protects (T : Told (cmd x c a msg) w k notes) (hk : (0, 0) ∈ k) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) : (model caps).Protects w s (hold x) := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (T.started ..).2 ⟨hk, rfl⟩, (T.noted ..).2 hn⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold x := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (stays T)
  exact bears fun c p => p (honest T _ _)
theorem fixed_verify (key : Key) (k) : fixed table ((scheme caps).verify () key msg (sig0 k)) = .pure True :=
  (Hop.fixed_eval table (p := (scheme caps).verify () key msg (sig0 k)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ k))))
theorem forges : Forges := fun msg => chance_pos (win := (model caps).unanswered 4) (.map (leads_opening.goes (by
  rintro _ ⟨m, w, ⟨g, live⟩, coins⟩ ⟨x, f, B, rfl, -, -, -, -, -, -, b, -, -, -, A⟩
  have T := (A msg).told
  have new : (model caps).New g.log g.log.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line T l
    refine absurd e (not_le.2 (bears fun y p => p.elim (fun ⟨y, p⟩ => ?_) (· (honest T _ _))).1)
    obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p
  refine (Can.leads (live := live) (g := g) (P := fun a c => True ∈ (fixed table ((model caps).unanswered 4 a c)).support)
    ((can_oracle _).then (by
      rintro _ _ ⟨rfl, rfl⟩
      refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
      refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
      exact .pure (mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T (by simp) (by simp) _⟩))
        (mem_true ⟨trivial, new⟩)))) (bare_bet _ msg) m w coins).mono fun _ _ ⟨_, e, _, h, e'⟩ => e ▸ e' ▸ h)))
abbrev tokens (key : Key) : List (ℕ × ℕ × Note τ) := (1, 3, .token ()) :: (0, 2, .token ()) :: keys key
/-- After key generation, both parties join, and the block runs on the engine. -/
theorem leads_loaded (hA : Accepts row (2 ^ 41) 0) (msg) {key t} (o : Opened key t) : ∃ x, key = keyOn x ∧ ∃ f G X B, Keyed f x ∧
    Tried (0 : Tn) G X ∧ Fresh B 16 ∧ Leads str 4 (batched 2 loaded ⟨2, key, 0, 0⟩ (0 : Tn)).run t fun r z =>
      ∃ y, r = some y ∧ y = (level, (G 0).pub (0 : Tn)) ∧ z.2.2.1.2 2 (0 : Tn) ∧ ∃ b : Prep,
        b.named 2 = some (bat x level, ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧ b.drawn 2 = some G ∧ (∀ i, (i, 2, false) ∉ b.fetched) ∧
        At (cmd x level (0 : Tn) msg) z.2.2.1.1 joinedRuns (tokens key) (two (held f x 0) (held f x 1)) b B := by
  obtain ⟨m, w₀, ⟨g, live⟩, coins⟩ := t
  obtain ⟨x, f, B, rfl, K, F, rfl, u, hw, hc, b, b₁, b₂, b₃, A⟩ := o
  replace hw : w₀.runs.length = 2 := hw
  obtain ⟨e, l, w, he, -, h2, -, -, -, go⟩ := leads_passed (t := loaded) ⟨nofun, on_eq ▸ Subset.rfl, le_rfl, rfl⟩ nofun rfl (w₀ := w₀) u nofun nofun (by omega)
  obtain ⟨lev, lv, G, hG, X, Tr⟩ := tried hA x 2 he (h2 rfl)
  let b₀ := (b.join 2).join 3
  have nm : enrol caps false ∅ b₀ 2 (bat x level) =
      { b₀ with named := update b.named 2 (some (bat x level, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1) } := by
    simp only [enrol, Prep.name, b₀, Prep.join, b₂]
    rw [if_pos ⟨b₁, ⟨fit0, Subset.rfl, le_rfl⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 0, 1) ≤ (1, 0, 1) by decide, rfl⟩]; rfl
  let M := two (held f x 0) (held f x 1)
  let J : ℕ → Config (scheme caps) → Prop
    | 0, g => At (cmd x level (0 : Tn) msg) g [(1, 0), (0, 0)] (keys (keyOn x)) M b B
    | 1, g => At (cmd x level (0 : Tn) msg) g [(0, 2), (1, 0), (0, 0)] ((0, 2, .token ()) :: keys (keyOn x)) M (b.join 2) B
    | _, g => At (cmd x level (0 : Tn) msg) g joinedRuns (tokens (keyOn x)) M b₀ B
  have hJ : Joins 2 loaded live J := fun i j g hi h => by
    rw [seats_pair rfl] at hi
    rcases i with _ | _ | i <;> cases hi
    · obtain ⟨g', m, A⟩ := can_join (live := live) (i := 0) (n := 2) (one msg) h rfl (by decide) (by simp [M, two_zero, stored_0])
      exact ⟨_, g', List.mem_singleton_self _, A, m⟩
    · obtain ⟨g', m, A⟩ := can_join (live := live) (i := 1) (n := 3) (one msg) h rfl (by decide) (by simp [M, two_one, stored_0])
      exact ⟨_, g', List.mem_singleton_self _, A, m⟩
  rw [hw] at go
  have gb {g} (h : J 2 g) : g.shared.1.1 = b₀ := congrArg (·.1.1) h.shared
  refine ⟨x, rfl, f, G, X, B, K, Tr, F, ((go ⟨2, keyOn x, 0, 0⟩ live coins 0 J g G (Nat.lt_succ_of_le hc) (fun _ => ⟨rfl, one_pos⟩) hJ (A msg)
    (fun g h => by rw [lev, task_loaded, gb h]; exact ⟨b₁, by rw [nm]; simp⟩) hG).2 rfl _).mono ?_⟩
  rintro _ _ ⟨rfl, m', g', j, -, rfl⟩
  simp only [entered, lev, task_loaded, gb j, nm]
  refine ⟨_, rfl, rfl, by rw [update_self]; exact lv, _, ?_, ?_, ?_, j.told, j.state, Prod.ext rfl (congrArg Prod.snd j.shared :)⟩
  exacts [by simp, by simp, b₃]
theorem noted {g : Config (scheme caps)} {j rest} (T : Told (cmd x c a msg) g.log allRuns
    ((0, 6, .signature (sig0 j)) :: (rest ++ tokens (keyOn x)))) (h : ∀ y ∈ rest, y.2 = (5, .release [])) :
    True ∈ (fixed table ((model caps).delivered (⟨hold x, 0, 6⟩, request (keyOn x) msg a) g)).support := by
  have notes (y) : y ∈ g.log.notes 0 6 ↔ y = .signature (sig0 j) := by
    have : g.log.Noted 0 6 y ↔ y = .signature (sig0 j) := (T.noted 0 6 y).trans (by simpa using fun q => nomatch h _ q)
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have cl (y : ℕ) : g.log.Clean y := ⟨party.2 trivial, fun q => (T.corrupt ▸ party.1 q : clean _)⟩
  have lv : (model caps).Live g.log true ⟨hold x, 0, 6⟩ (request (keyOn x) msg a) := by
    refine ⟨T.corrupt ▸ id, (T.started ..).2 ⟨by simp, rfl⟩, ⟨Subset.rfl, le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      bears fun y p => p (cl y), protects T (by simp) (by simp) _, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨by rcases hy with rfl | rfl <;> simp, rfl⟩),
      (T.noted ..).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨5, (T.started ..).2 ⟨by rcases hy with rfl | rfl <;> simp, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; cases h _ (by simpa using (T.noted ..).1 p)
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify _ j))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (mem_true ⟨lv, trivial⟩)
theorem signed (hA : Accepts row (2 ^ 41) 0) : Signed := fun msg => chance_pos (.map (leads_opening.goes fun _ _ o => by
  obtain ⟨x, rfl, f, G, X, B, K, Tr, F, go⟩ := leads_loaded hA msg o
  refine Leads.goes go ?_
  rintro _ ⟨m, w, ⟨g, live⟩, coins⟩ ⟨rfl, lv, b, b₁, b₂, b₃, A⟩
  refine Leads.goes ((can_sign msg K Tr lv b₁ b₂ b₃ F A (by simp)).leads (bare_sign ..) m w coins) ?_
  rintro _ _ ⟨c, ⟨⟨k, T⟩, tied⟩, rfl⟩
  exact .pure (mem_then True (noted (rest := [_, _]) T (by simp)) (mem_true ⟨trivial, T.corrupt ▸ tied⟩))))
omit [Params] in
theorem delivers : Delivers := ⟨@signed .small (@admitted .small).1, @signed .large (@admitted .small).2⟩
end Block.Joined.Path
