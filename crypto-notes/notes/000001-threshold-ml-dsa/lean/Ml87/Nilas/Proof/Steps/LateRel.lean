import Ml87.Nilas.Proof.Steps.LateBase
-- A copy of `Nilas.Proof.Steps.LateRel` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # How the late box of all runs and the one-signer game match -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {IK : Type} {b : ℕ} {P : Params} {a : Rho × Mat}

/-! ## Runs without their secrets and openings -/
def wipeNonce (e : Nonce b) : Nonce b := ⟨0, 0, e.cm, e.bound⟩
def wipe (r : Run IK b) : Run IK b :=
  { r with s := 0, op := 0, nonces := fun n => (r.nonces n).map wipeNonce, spent := r.spent.map wipeNonce }
theorem wipe_update (f : ℕ → Option (Nonce b)) (n : ℕ) (v : Option (Nonce b)) :
    (fun k => (update f n v k).map wipeNonce) = update (fun k => (f k).map wipeNonce) n (v.map wipeNonce) := by
  funext k; by_cases e : k = n
  · subst e; simp
  · simp [update_of_ne e]
theorem open_wipe (S ds salt sum terms) (r : Run IK P.b) : «open» P S ds salt sum terms (wipe r) =
    (fun x => (x.1.map fun _ => 0, wipe x.2)) <$> «open» P S ds salt sum terms r := by
  unfold «open»
  simp only [apply_ite (Functor.map _)]
  rfl
theorem finish_wipe (ops) (r : Run IK P.b) : finish P a ops (wipe r) = (fun x => (x.1, wipe x.2)) <$> finish P a ops r := by
  obtain ⟨p, L, h, i, s, op, cm, k, t, ns, m, c, an, le, sp⟩ := r
  cases k <;> cases t <;> try rfl
  simp only [finish, wipe, apply_ite (Functor.map _), _root_.map_bind]
  rfl
theorem reveal_wipe (n salt ds sum ctx M) (r : Run IK P.b) : reveal P a n salt ds sum ctx M (wipe r) =
    (fun x => (x.1.map fun _ => 0, wipe x.2)) <$> reveal P a n salt ds sum ctx M r := by
  obtain ⟨p, L, h, i, s, op, cm, k, t, ns, m, c, an, le, sp⟩ := r
  cases k <;> cases t <;> try rfl
  cases e : ns n <;> simp only [reveal, wipe, e, Option.map_none, Option.map_some, apply_ite (Functor.map _),
    _root_.map_bind, map_pure, wipe_update] <;> rfl
theorem answer_wipe (n ops) (r : Run IK P.b) : answer P a n ops (wipe r) =
    (fun x => (x.1.map fun _ => 0, wipe x.2)) <$> answer P a n ops r := by
  obtain ⟨p, L, h, i, s, op, cm, k, t, ns, m, c, an, le, sp⟩ := r
  cases k
  · rfl
  rcases e : ns n with _ | ⟨y, op', cm', _ | β⟩
  · simp only [answer, wipe, e, Option.map_none, map_pure]; rfl
  · simp only [answer, wipe, e, Option.map_some, wipeNonce, map_pure]; rfl
  have z (g g' : ZMod 512) (c : Fin 256 → ℤ) : rot g (0 : Pair).1 + scale c (rot g' (0 : Pair).1) = 0 := by
    simp only [Prod.fst_zero, Negacyclic.rot_eq, scale_zero, add_zero]
  simp only [answer, wipe, e, Option.map_some, wipeNonce, apply_ite (Functor.map _), _root_.map_bind, map_pure,
    wipe_update, z]
  rfl
/-- Two records of one run may differ in secrets and openings alone. -/
theorem wipe_cases {r r' : Run IK b} (h : wipe r' = wipe r) : ∃ s op ns sp,
    r' = { r with s := s, op := op, nonces := ns, spent := sp } ∧ ∀ n, (ns n).map wipeNonce = (r.nonces n).map wipeNonce := by
  obtain ⟨p, L, h', i, s, op, cm, k, t, ns, m, c, an, le, sp⟩ := r'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r
  simp only [wipe, Run.mk.injEq, true_and] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, e, rfl, rfl, rfl, rfl, -⟩ := h
  exact ⟨s, op, ns, sp, rfl, congrFun e⟩
theorem wipe_some {x : Option (Nonce b)} {e : Nonce b} (h : x.map wipeNonce = (some e).map wipeNonce) :
    ∃ y op, x = some ⟨y, op, e.cm, e.bound⟩ := by
  rcases x with _ | ⟨y, op, cm, β⟩
  · cases h
  · simp only [Option.map_some, wipeNonce, Option.some.injEq, Nonce.mk.injEq, true_and] at h
    exact ⟨y, op, by rw [h.1, h.2]⟩
/-- A step that reads no secret gives one refusal or one pass on both records. -/
theorem both {α γ : Type} {o : (x : Point IK P.b) → x.Ans} {f : Run IK P.b → Code IK P.b (Result IK P.b α)}
    {m : Except Abort α → γ} {m' : Except Abort α → Except Abort α} (hf : ∀ r, f (wipe r) = (fun x => (m' x.1, wipe x.2)) <$> f r)
    {r r' : Run IK P.b} (h : wipe r' = wipe r) :
    m' (eval o (f r')).1 = m' (eval o (f r)).1 ∧ wipe (eval o (f r')).2 = wipe (eval o (f r)).2 := by
  have e := congrArg (fun x => eval o (f x)) h
  simp only [hf, eval_map] at e
  exact Prod.mk.inj e
theorem othersOf_congr {S : Type} [CommRing S] {pad pad' : ℕ → Dig → Vec 8 S} {seats ds r place}
    (h : ∀ x ∈ seats.zip ds, pad x.1 x.2 = pad' x.1 x.2) : othersOf pad seats ds r place = othersOf pad' seats ds r place :=
  congrArg List.sum (List.map_congr_left fun x m => by rw [h x.1 (List.fst_mem_of_mem_zipIdx m)])

/-! ## The relation -/
variable {I : SigScheme Bytes fun _ => Out} {U : ℕ} (g : Table P I)
def keyOf (d : Desk P I) (r : Run I.PK P.b) (o : Opened) (pd : Vec 8 Fq) : Vec 8 Fq :=
  o.sum - othersOf (fun j => padNow g d (.share r.h j)) o.S o.ds o.r (r.place o.S) - rot (turn o.r (r.place o.S)) pd
def chOf (d : Desk P I) (A : Mat) (o : Opened) (place : ℕ) (β : Binding P.b) (pd : Pad P.b) : Fin 256 → ℤ :=
  chAt (bare g) β.mu (steered P.R A (dec (β.sum - othersOf (fun j => padNow g d (.nonce o.kid j)) o.S β.ds β.g place -
    rot (turn β.g place) pd)))
/-- Run `u` against the box, the desk and the signer. `D` holds the answered slots and `msgs` the slots' messages. -/
structure Live (u : ℕ) (a : Rho × Mat) (r : Run I.PK P.b) (log : List (ℕ × Vouch × Bytes)) (b : VBox P U) (d : Desk P I)
    (st : ShortLived.State (signer P)) (D : Finset ℕ) (msgs : ℕ → Bytes) : Prop where
  closed : r.opened = none → Holds b u 0 ⟨.share r.h r.i, r.cm, d.body u, P.share, image a.2⟩ ∧ st.t = none ∧ r.key = none
  opened : ∀ o, r.opened = some o → o.ds[r.place o.S]? = some r.cm ∧ st.s = r.s ∧ st.r = turn o.r (r.place o.S) ∧
    (∀ x ∈ o.S.zip o.ds, (Label.share r.h x.1, x.2) ∈ b.noted) ∧
    ∃ pd, ⟨.share r.h r.i, r.cm, pd⟩ ∈ b.known ∧ st.t = some (keyOf g d r o pd) ∧ ∀ t, r.key = some t → st.t = some t
  nonces : ∀ n e, r.nonces n = some e → n < r.made ∧ ∃ o, r.opened = some o ∧
    (e.bound = none → Holds b u (n + 1) ⟨.nonce o.kid r.i, e.cm, d.bodies (u, n), P.nonce, fun y => enc P.b (image a.2 y)⟩) ∧
    ∀ β, e.bound = some β → β.ds[r.place o.S]? = some e.cm ∧ d.slots n < r.count ∧ d.slots n ∉ D ∧
      (∀ x ∈ o.S.zip β.ds, (Label.nonce o.kid x.1, x.2) ∈ b.noted) ∧
      ∃ pd, ⟨.nonce o.kid r.i, e.cm, pd⟩ ∈ b.known ∧
        st.sessions (d.slots n) = some ⟨β.mu, chOf g d a.2 o (r.place o.S) β pd, e.y.1, turn β.g (r.place o.S)⟩
  slots : ∀ n n' e e', r.nonces n = some e → e.bound ≠ none → r.nonces n' = some e' → e'.bound ≠ none →
    d.slots n = d.slots n' → n = n'
  unused : ∀ k, r.count ≤ k → st.sessions k = none
  light : ∀ k e, st.sessions k = some e → Light e.c
  ledger : D ⊆ range r.count ∧ #D = r.answered ∧ ∀ j, ∑ i ∈ D, ((st.sessions i).elim worst fun e => charge e.c j) ≤ r.ledger j
  early : r.key = none → r.count = 0
  log : ∀ v, r.vouch a = some v → (∀ k e, st.sessions k = some e → e.mu = muAt (bare g) v.pk (msgs k)) ∧
    ∀ m, #{k ∈ range r.count | msgs k = m} ≤ log.count (r.p, v, m)
/-- Another run: its record `r` beside the box holds what was shown, and the desk's record `r'` holds the secrets that the box
keeps. `X k` says that a corruption has shown commitment number `k`. -/
structure Other (X : ℕ → Prop) (a : Rho × Mat) (ℓ : ℕ) (r r' : Run I.PK P.b) (b : VBox P U) (d : Desk P I) : Prop where
  spent : r.spent = r'.spent
  shown : r'.opened ≠ none ∨ X 0 → r.s = r'.s ∧ r.op = r'.op
  held : r'.opened = none → ¬ X 0 → Holds b ℓ 0 ⟨.share r'.h r'.i, r'.cm, d.body ℓ, .pure r'.s, image a.2⟩ ∧
    (d.pads (.share r'.h r'.i, r'.cm)).isSome
  shown' : ∀ k e, r'.nonces k = some e → e.bound ≠ none ∨ X (k + 1) → r.nonces k = some e
  held' : ∀ k e, r'.nonces k = some e → k < r'.made ∧ ∃ o, r'.opened = some o ∧ (e.bound = none → ¬ X (k + 1) →
    Holds b ℓ (k + 1) ⟨.nonce o.kid r'.i, e.cm, d.bodies (ℓ, k), .pure e.y, fun y => enc P.b (image a.2 y)⟩ ∧
    (d.pads (.nonce o.kid r'.i, e.cm)).isSome)
structure Match (X : ℕ → ℕ → Prop) (u : ℕ) (s : Held P I) (b : VBox P U) (d : Desk P I) (st : ShortLived.State (signer P)) :
    Prop where
  keys : s.1.2 = s.2.keys
  same : d.g.keys = s.2.keys ∧ d.g.corrupt = s.2.corrupt ∧ d.g.next = s.2.next ∧ d.g.log = s.2.log
  good : s.2.Good
  runs : ∀ ℓ, (d.g.runs ℓ).map wipe = (s.2.runs ℓ).map wipe
  below : ∀ ℓ r, s.2.runs ℓ = some r → ℓ < U ∧ (s.2.keys[r.p]?).isSome
  cells : d.cells = b.cells
  used : ∀ h ∈ b.used, ∃ r, s.2.runs h.1.val = some r ∧ h.2.val ≤ r.made
  written : ∀ x n dg pd, b.cells (x, n) = some (dg, pd) → ⟨x, dg, pd⟩ ∈ b.known
  kept : ∀ x dg pd, d.pads (x, dg) = some pd → ⟨x, dg, pd⟩ ∈ b.known
  known : ∀ x dg pd, ⟨x, dg, pd⟩ ∈ b.known → (d.pads (x, dg)).isSome ∨ ∃ r, s.2.runs u = some r ∧ x.place = r.i
  others : ∀ ℓ r r', ℓ ≠ u → s.2.runs ℓ = some r → d.g.runs ℓ = some r' → Other (X ℓ) s.1.1 ℓ r r' b d
  fresh : s.2.runs u = none → st.t = none ∧ ∀ k, st.sessions k = none
  live : ∀ r, s.2.runs u = some r → ∃ D msgs, Live g u s.1.1 r s.2.log b d st D msgs
/-- Between moves, a corruption has shown all commitments of the corrupt parties' runs and no others. -/
def Exposed (G : State P I) (ℓ _k : ℕ) : Prop := ∃ r, G.runs ℓ = some r ∧ r.p ∈ G.corrupt
/-- What a step of run `ℓ` keeps for the other runs. -/
structure Grows (ℓ : ℕ) (b b' : VBox P U) (d d' : Desk P I) : Prop where
  made : ∀ h : Handle P U, h.1.val ≠ ℓ → b'.made h = b.made h
  known : ∀ x ∈ b.known, x ∈ b'.known
  noted : ∀ x ∈ b.noted, x ∈ b'.noted
  pads : ∀ p ∈ b.noted, d'.pads p = d.pads p
  some : ∀ p, (d.pads p).isSome → (d'.pads p).isSome
  body : ∀ k, k ≠ ℓ → d'.body k = d.body k ∧ ∀ n, d'.bodies (k, n) = d.bodies (k, n)

variable {g} {u ℓ : ℕ} {X X' : ℕ → ℕ → Prop} {s : Held P I} {c c' : VBox P U} {d d' : Desk P I}
  {st st' : ShortLived.State (signer P)} {r r' : Run I.PK P.b}
theorem Grows.holds (k : Grows ℓ c c' d d') {m n v} (ne : m ≠ ℓ) (h : Holds c m n v) : Holds c' m n v :=
  let ⟨x, e, e'⟩ := h; ⟨x, e, (k.made x ((handle_eq.1 e).1 ▸ ne)).trans e'⟩
theorem Other.grows {Y m} (h : Other Y a m r r' c d) (k : Grows ℓ c c' d d') (ne : m ≠ ℓ) : Other Y a m r r' c' d' :=
  ⟨h.spent, h.shown, fun e n => ⟨(k.body m ne).1 ▸ k.holds ne (h.held e n).1, k.some _ (h.held e n).2⟩, h.shown', fun n e hn =>
    let ⟨l, o, ho, f⟩ := h.held' n e hn
    ⟨l, o, ho, fun x y => ⟨(k.body m ne).2 n ▸ k.holds ne (f x y).1, k.some _ (f x y).2⟩⟩⟩
theorem keyOf_same {o pd} (n : ∀ x ∈ o.S.zip o.ds, (Label.share r.h x.1, x.2) ∈ c.noted) (k : ∀ p ∈ c.noted, d'.pads p = d.pads p) :
    keyOf g d' r o pd = keyOf g d r o pd := by
  rw [keyOf, keyOf, othersOf_congr (pad' := fun j => padNow g d (.share r.h j)) fun x m => by rw [padNow, k _ (n x m)]; rfl]
theorem chOf_same {A o pl β pd} (n : ∀ x ∈ o.S.zip β.ds, (Label.nonce o.kid x.1, x.2) ∈ c.noted)
    (k : ∀ p ∈ c.noted, d'.pads p = d.pads p) : chOf g d' A o pl β pd = chOf g d A o pl β pd := by
  rw [chOf, chOf, othersOf_congr (pad' := fun j => padNow g d (.nonce o.kid j)) fun x m => by rw [padNow, k _ (n x m)]; rfl]
theorem Live.grows {log log' D msgs} (h : Live g u a r log c d st D msgs) (k : Grows ℓ c c' d d') (ne : u ≠ ℓ)
    (sl : d'.slots = d.slots) (l : ∀ e, log.count e ≤ log'.count e) : Live g u a r log' c' d' st D msgs := by
  refine ⟨fun e => ⟨(k.body u ne).1 ▸ k.holds ne (h.closed e).1, (h.closed e).2⟩, fun o e => ?_, fun n e hn => ?_,
    sl ▸ h.slots, h.unused, h.light, h.ledger, h.early, fun v hv => ⟨(h.log v hv).1, fun m => ((h.log v hv).2 m).trans (l _)⟩⟩
  · obtain ⟨a1, a2, a3, a4, pd, a5, a6, a7⟩ := h.opened o e
    exact ⟨a1, a2, a3, fun x m => k.noted _ (a4 x m), pd, k.known _ a5, by rw [keyOf_same a4 k.pads]; exact a6, a7⟩
  · obtain ⟨lt, o, ho, n1, n2⟩ := h.nonces n e hn
    refine ⟨lt, o, ho, fun x => (k.body u ne).2 n ▸ k.holds ne (n1 x), fun β hβ => ?_⟩
    obtain ⟨a1, a2, a3, a4, pd, a5, a6⟩ := n2 β hβ
    rw [sl]
    exact ⟨a1, a2, a3, fun x m => k.noted _ (a4 x m), pd, k.known _ a5, by rw [chOf_same a4 k.pads]; exact a6⟩
theorem Match.pair (h : Match g X u s c d st) (hr : s.2.runs ℓ = some r) : ∃ r', d.g.runs ℓ = some r' ∧ wipe r' = wipe r := by
  have e := h.runs ℓ
  rw [hr] at e
  cases k : d.g.runs ℓ with
  | none => rw [k] at e; cases e
  | some r' => rw [k] at e; exact ⟨r', rfl, Option.some.inj e⟩
theorem Match.none (h : Match g X u s c d st) (hr : s.2.runs ℓ = none) : d.g.runs ℓ = none := by
  have e := h.runs ℓ
  rw [hr] at e; exact Option.map_eq_none_iff.1 e
/-- The state after a step that makes or changes run `ℓ` alone. -/
theorem Match.put (h : Match g X u s c d st) {q q' : Run I.PK P.b} {log next}
    (old : ∀ r, s.2.runs ℓ = some r → q.i = r.i ∧ r.made ≤ q.made) (good : ℓ < next ∧ s.2.next ≤ next ∧ q.Good P)
    (below : ℓ < U ∧ (s.2.keys[q.p]?).isSome) (w : wipe q' = wipe q)
    (state : d'.g = { d.g with runs := update d.g.runs ℓ (some q'), next := next, log := log }) (cells : d'.cells = c'.cells)
    (k : Grows ℓ c c' d d') (used : ∀ x ∈ c'.used, x ∈ c.used ∨ (x.1.val = ℓ ∧ x.2.val ≤ q.made))
    (written : ∀ x n dg pd, c'.cells (x, n) = some (dg, pd) → c.cells (x, n) = some (dg, pd) ∨ ⟨x, dg, pd⟩ ∈ c'.known)
    (kept : ∀ x dg pd, d'.pads (x, dg) = some pd → d.pads (x, dg) = some pd ∨ ⟨x, dg, pd⟩ ∈ c'.known)
    (known : ∀ x dg pd, ⟨x, dg, pd⟩ ∈ c'.known → ⟨x, dg, pd⟩ ∈ c.known ∨ (d'.pads (x, dg)).isSome ∨ (ℓ = u ∧ x.place = q.i))
    (l : ∀ e, s.2.log.count e ≤ log.count e) (x : ∀ m, m ≠ ℓ → X' m = X m)
    (other : ℓ ≠ u → st' = st ∧ d'.slots = d.slots ∧ Other (X' ℓ) s.1.1 ℓ q q' c' d')
    (live : ℓ = u → ∃ D msgs, Live g u s.1.1 q log c' d' st' D msgs) :
    Match g X' u (s.1, { s.2 with runs := update s.2.runs ℓ (some q), next := next, log := log }) c' d' st' := by
  have at' {m r} (e : update s.2.runs ℓ (some q) m = some r) : (m = ℓ ∧ r = q) ∨ (m ≠ ℓ ∧ s.2.runs m = some r) := by
    by_cases c : m = ℓ
    · subst c; exact .inl ⟨rfl, (put_some e).symm⟩
    · exact .inr ⟨c, (update_of_ne c ..).symm.trans e⟩
  have keep {m r} (e : s.2.runs m = some r) : ∃ r', update s.2.runs ℓ (some q) m = some r' ∧ r'.i = r.i ∧ r.made ≤ r'.made := by
    by_cases c : m = ℓ
    · subst c; exact ⟨q, update_self .., old r e⟩
    · exact ⟨r, (update_of_ne c ..).trans e, rfl, le_rfl⟩
  refine ⟨h.keys, by rw [state]; exact ⟨h.same.1, h.same.2.1, rfl, rfl⟩, fun m r e => ?_, fun m => ?_, fun m r e => ?_, cells,
    fun y hy => ?_, fun x n dg pd e => (written x n dg pd e).elim (fun e => k.known _ (h.written x n dg pd e)) id,
    fun x dg pd e => (kept x dg pd e).elim (fun e => k.known _ (h.kept x dg pd e)) id, fun x dg pd e => ?_,
    fun m r r' ne e e' => ?_, fun e => ?_, fun r e => ?_⟩
  · rcases at' e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact ⟨good.1, good.2.2⟩
    · exact ⟨(h.good m r e).1.trans_le good.2.1, (h.good m r e).2⟩
  · rw [state]; dsimp only
    by_cases c : m = ℓ
    · subst c; rw [update_self, update_self, Option.map_some, Option.map_some, w]
    · rw [update_of_ne c, update_of_ne c]; exact h.runs m
  · rcases at' e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact below
    · exact h.below m r e
  · rcases used y hy with m | ⟨e, m⟩
    · obtain ⟨r, e, m⟩ := h.used y m
      obtain ⟨r', e', -, m'⟩ := keep e
      exact ⟨r', e', m.trans m'⟩
    · exact ⟨q, by rw [e]; exact update_self .., m⟩
  · rcases known x dg pd e with e | e | ⟨rfl, e⟩
    · rcases h.known x dg pd e with e | ⟨r, e, p⟩
      · exact .inl (k.some _ e)
      · obtain ⟨r', e', i, -⟩ := keep e
        exact .inr ⟨r', e', p.trans i.symm⟩
    · exact .inl e
    · exact .inr ⟨q, update_self .., e⟩
  · rw [state] at e'
    rcases at' e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · obtain rfl := put_some e'
      exact (other ne).2.2
    · rw [x m c]
      exact (h.others m r r' ne e ((update_of_ne c ..).symm.trans e')).grows k c
  · have c : u ≠ ℓ := fun c => by subst c; dsimp only at e; rw [update_self] at e; cases e
    rw [(other c.symm).1]
    exact h.fresh ((update_of_ne c ..).symm.trans e)
  · rcases at' e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · exact live rfl
    · obtain ⟨D, msgs, lv⟩ := h.live r e
      rw [(other c.symm).1]
      exact ⟨D, msgs, lv.grows k c (other c.symm).2.1 l⟩
end Nilas.Steps
