import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Final.Password
import Sylvanite.Witness.PrfTools
/-! Single clauses of the games against servers, on small inputs: each fails if the clause is loosened in the scheme's favour. -/
namespace Sylvanite.Witness.ServerClauses
open Final Scheme Model
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)

/-- The random oracle repeats its answer. -/
theorem ro_repeats [DecidableEq Q] (D : ∀ q, PMF (R q)) (q L) : ∀ o ∈ (ro D q L).support, ro D q o.2 = PMF.pure o := by
  intro o h
  unfold ro at h ⊢
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    simp [*]
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp

/-! ### The book -/

/-- A refused request, a repeated one and an honest client's are not counted. -/
theorem refused_free (b i t r l) : (S.note b (.eval i t r) (l, none)).cnt = b.cnt := rfl
theorem repeat_free (i t r l y) :
    (S.note (S.note {} (.eval i t r) (l, some y)) (.eval i t r) (l, some y)).cnt i t = 1 := by
  simp [note, Book.answer]
theorem started_free (i t xs r l y) :
    (S.note (S.note {} (.start i t xs) (l, some r)) (.eval i t r) (l, some y)).cnt i t = 0 := by
  simp [note, Book.answer]
theorem watched_free (i t xs r l y z) :
    (S.note (S.note {} (.session i t xs false) (l, some r, z)) (.eval i t r) (l, some y)).cnt i t = 0 := by
  simp [note, Book.answer]

/-- An answer counts for its own key and tag only. -/
theorem count_own (t r l y) : let b := S.note {} (.eval 0 t r) (l, some y)
    b.cnt 1 t = 0 ∧ b.cnt 0 (0 :: t) = 0 := by simp [note, Book.answer]

/-- A key that is not yet made cannot be corrupted. -/
theorem corrupt_early : (S.note {} (.corrupt 0) none).corrupt = [] := by simp [note]

/-- An input still counts after a test, after sessions that hide their outputs, and after its value under another key or tag. -/
theorem still_counts (t x y l r v) :
    S.OneMore (S.note {} (.check 0 t x y) (l, true)) (0, t, [(x, y)]) ∧
    S.OneMore (S.note {} (.session 0 t [x] false) (l, r)) (0, t, [(x, y)]) ∧
    S.OneMore (S.note {} (.start 0 t [x]) (l, v)) (0, t, [(x, y)]) ∧
    S.OneMore (S.note {} (.value 1 t x) (l, v)) (0, t, [(x, y)]) ∧
    S.OneMore (S.note {} (.value 0 (0 :: t) x) (l, v)) (0, t, [(x, y)]) := by
  simp [OneMore, note]

/-! ### What the servers show -/

variable (sk : S.SK) (pk : Final.Bytes)

theorem corrupt_shows : (·.1) <$> S.servers (.corrupt 0) { keys := [some (sk, pk)] } = pure (some (S.secret sk)) := rfl

/-- Each call hands over its leakage and its result. -/
theorem calls_show (t x y) (l : Leak) (o) (v) :
    (S.blindEval sk t x = pure (l, o) → (·.1) <$> S.servers (.eval 0 t x) { keys := [some (sk, pk)] } = pure ([l], o)) ∧
    (S.evaluate sk t x = pure (l, o) → (·.1) <$> S.servers (.value 0 t x) { keys := [some (sk, pk)] } = pure ([l], o)) ∧
    (S.verify sk t x y = pure (l, v) → (·.1) <$> S.servers (.check 0 t x y) { keys := [some (sk, pk)] } = pure ([l], v)) ∧
    (S.upkeep sk = pure (l, o) → (·.1) <$> S.servers (.upkeep 0) { keys := [some (sk, pk)] } = pure ([l], o)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; simp only [servers, onKey, List.getElem?_cons_zero, h]; rfl)

/-- A key under a label comes from the scheme's own derivation. -/
theorem key_shows (m label seed) (l : Leak) (d : S.derive m label = pure seed)
    (k : S.keyGen seed = pure (l, some (sk, pk))) (H) :
    ((·.1) <$> S.servers (.key (some (0, label))) { masters := [⟨0, m⟩] }).eval H = PMF.pure ([l], some (pk, S.ref sk)) := by
  have : ro (fun _ : ℕ => S.master) 0 [⟨0, m⟩] = PMF.pure (m, [⟨0, m⟩]) := rfl
  simp [servers, newSeed, this, d, k, PMF.pure_map]

theorem sessions_show (t xs ck req st st' resp out b) (l₀ l₁ l₂ l₃ : Leak)
    (v : S.validate pk (some (S.ref sk)) = pure (l₀, some ck)) (c : S.blind ck t xs = pure (l₁, some (req, st)))
    (e : S.blindEval sk t req = pure (l₂, some resp)) (f : S.finalize st resp = pure ((l₃, some out), st')) :
    (·.1) <$> S.servers (.session 0 t xs b) { keys := [some (sk, pk)] } =
      pure ([l₀, l₁, l₂, l₃], some req, some resp, if b then some out else none) ∧
    (·.1) <$> S.servers (.start 0 t xs) { keys := [some (sk, pk)] } = pure ([l₀, l₁], some req) ∧
    (·.1) <$> S.servers (.finish 0 resp) { sessions := [some st] } = pure ([l₃], true) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [servers, onKey, session, request, List.getElem?_cons_zero, v, c, e, f, pure_bind, map_pure]; try rfl)

/-! ### The ideal world of POPRF -/

variable {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak)

/-- No point is free under another key or tag than the request's, nor under an honest key beside a corrupt one, nor because its value
was handed out. -/
theorem no_ticket (t x r) (b) (hb : b = ({} : Book).answer (1, t, r) ∨ b = ({} : Book).answer (0, 0 :: t, r) ∨ b = { corrupt := [1] } ∨
    b = { given := [(0, t, x)], tested := [(0, t, x)] }) :
    S.limited (Q' := Q') (R' := R') b (0, t, x) {} = pure (none, { refused := true }) := by
  rcases hb with rfl | rfl | rfl | rfl <;> simp [limited, Book.answer]

/-- The points of a request are used up. -/
theorem tickets_end (t x x' r) (n : S.nOut = 1) (h : x ≠ x') :
    S.limited (Q' := Q') (R' := R') (({} : Book).answer (0, t, r)) (0, t, x) { used := [(0, t, x')] } =
      pure (none, { used := [(0, t, x')], refused := true }) := by
  simp [limited, Book.answer, n, h]

/-- The simulator decides on a request before it has the points for it. -/
theorem accept_first (b i t r s l s') (h : S.simStep X b (.inr (.accept i t r)) s = pure ((l, false), s')) :
    S.idealCall X b (.eval i t r) s = pure ((l, none), s') := by
  simp only [idealCall, h]; rfl

/-- Of an honest input it is told only the length. -/
theorem told_lengths (b i t s) (xs xs' : List Final.Bytes) (h : xs.map List.length = xs'.map List.length) :
    S.idealCall X b (.start i t xs) s = S.idealCall X b (.start i t xs') s ∧
    S.idealCall X b (.session i t xs false) s = S.idealCall X b (.session i t xs' false) s := by
  constructor <;> (simp only [idealCall, Bool.and_false, Bool.not_false, if_true]; erw [h])

theorem told_length (b i t s l s') (x : Final.Bytes) (h : S.simStep X b (.inr (.permit i t x.length)) s = pure ((l, false), s')) :
    S.idealCall X b (.value i t x) s = pure ((l, none), s') := by
  simp only [idealCall, h]; rfl

theorem told_verdict (b i t s l s') (x y : Final.Bytes) (h : S.simStep X b (.inr (.permit i t x.length)) s = pure ((l, false), s')) :
    S.idealCall X b (.check i t x y) s = Comp.coin (S.rand (i, t, x) s'.2) >>= fun o =>
      (fun o => ((o.1, false), o.2)) <$> S.simStep X b (.inr (.verdict i t x.length y.length false)) (s'.1, o.2) := by
  simp only [idealCall, h]; rfl

/-- A value that is handed out, directly or by a session, is read from the function and gives the simulator no point. -/
theorem handed_unpaid (b i t s l s') (x : Final.Bytes) :
    (S.simStep X b (.inr (.permit i t x.length)) s = pure ((l, true), s') → S.idealCall X b (.value i t x) s =
      (fun o => ((l, some o.1), s'.1, o.2)) <$> Comp.coin (S.rand (i, t, x) s'.2)) ∧
    (∀ q r, S.simStep X b (.inr (.session i t [x.length])) s = pure ((l, q, r, true), s') → S.idealCall X b (.session i t [x] true) s =
      (fun o => ((l, q, r, some o.1), s'.1, o.2)) <$> Comp.coin (S.rands i t [x] s'.2)) ∧
    (∀ p f, ∀ o ∈ (S.rand p f).support, o.2.used = f.used) ∧ ∀ f, ∀ o ∈ (S.rands i t [x] f).support, o.2.used = f.used := by
  have r : ∀ p f, ∀ o ∈ (S.rand p f).support, o.2.used = f.used := fun p f o h => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
  refine ⟨fun h => by simp only [idealCall, h]; rfl, fun _ _ h => by simp only [idealCall, List.map]; erw [h]; rfl, r, fun f o h => ?_⟩
  simp only [rands, PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨u, m, rfl⟩ := h
  exact r _ _ _ m

/-! ### Passwords -/

/-- Only calls under a stolen key and tag are guesses. -/
theorem guesses_own (t r x) (b) (hb : b = ({} : Book).answer (1, t, r) ∨ b = ({} : Book).answer (0, 0 :: t, r) ∨
    b = { given := [(1, t, x), (0, 0 :: t, x)], tested := [(1, t, x), (0, 0 :: t, x)] }) : S.guesses b [(0, t)] = 0 := by
  rcases hb with rfl | rfl | rfl <;> simp [guesses, Book.answer]

/-- The victim's client shows its leakage, its request and its verdict. -/
theorem victim_shows (x k t j r s) : S.pwClient x (.start k t ()) s = S.clients ⊤ (.start k t (List.replicate S.nOut x)) s ∧
    (fun o => (o.1.1, o.1.2.isSome)) <$> S.pwClient x (.finish j r) s =
      (fun o => (o.1.1, o.1.2.isSome)) <$> S.clients ⊤ (.finish j r) s := by
  simp [pwClient]

/-- That client runs on the password. -/
theorem client_on_pw (x D q c) : S.victim (M := M) (.cli q) { pw := some (x, D), clients := c } =
    (fun r => (r.1, { pw := some (x, D), clients := r.2 })) <$> alone (hon (S.pwClient x q c)) := rfl

/-- A theft shows the value and leaves the book as it is. -/
theorem theft_free (x D i t) : S.victim (M := M) (.steal i t) { pw := some (x, D) } =
    (·, { pw := some (x, D), stolen := [(i, t)] }) <$> call (RG := Srv.Ans Leak) (.value i t x) := rfl

/-- A watched session runs on the password, shows all but its outputs and is no guess. -/
theorem watch_free (x D i t b) : (∀ xs r k, S.guesses (S.note b (.session i t xs false) r) k = S.guesses b k) ∧
    S.victim (M := M) (.watch i t) { pw := some (x, D), book := b } =
      (fun r => (r.1, { pw := some (x, D), book := r.2 })) <$> S.noted (.session i t (List.replicate S.nOut x) false) b :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- A relayed session runs on the password, shows its request and is no guess. -/
theorem relay_free (x D i t b) : (∀ xs r k, S.guesses (S.note b (.start i t xs) r) k = S.guesses b k) ∧
    S.victim (M := M) (.start i t) { pw := some (x, D), book := b } =
      (fun r => (r.1, { pw := some (x, D), book := r.2 })) <$> S.noted (.start i t (List.replicate S.nOut x)) b :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- Naming the password wins when another key than the stolen one is corrupt. -/
theorem guess_beside_corrupt (x t) : Always (· = true) (S.pw (M := M) 0 1
    (.query (.inr (.enrol (PMF.pure x))) fun _ => .query (.inr (.srv (.key none))) fun _ => .query (.inr (.srv (.key none))) fun _ =>
      .query (.inr (.srv (.corrupt 1))) fun _ => .query (.inr (.steal 0 t)) fun _ => .pure x)) := by
  intro y hy _ _ _ _
  obtain rfl : y = x := by simpa using hy
  refine @decide_eq_true _ (_) ⟨⟨_, rfl, ⟨y.length, by simp⟩, fun _ _ => Privacy.Pr_le_one ..⟩, ?_, ?_⟩ <;> simp [guesses, note]

end Sylvanite.Witness.ServerClauses
