import Ml87.ShortLived.Proof.Plan
import Common.Hops.Statement.Rules
import Ml87.ShortLived.Proof.SetsBase
import Ml87.Common.Tools.Encoding
import Ml87.Common.Tools.Mean
-- A copy of `ShortLived.Proof.Sets` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The step `Sets`: each session's point gets a fresh value

The game is read as a player of the game on set points. A session computes `μ` first, then names the distribution of its
point `μ ‖ w₁` with its nonce, and reads the commitment hash there. Where nothing is set this is the real game, and where
each drawn point gets a new value it is `setGame`. A point's mass is that of a value of `w₁`. The step holds under the rule
on set points (`SetsRule`), so for any adversary that meets the rule; `Sets` is its case for `q` calls. -/
noncomputable section
namespace ShortLived.Sets
open Common Classical Function Plan
open scoped ENNReal
variable (S : Signer) (a : Rho × Mat)

/-! ## The player -/
/-- The point of a session with its nonce, once `μ` is fixed. -/
def pointOf (g : ZMod 512) (o : S.Off) (mu : Bytes) (y : Pair) : Bytes × Pair :=
  (mu ++ w1Encode (S.point o (S.form (image a.2 (rotP g y)))), y)
def opening (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (st : State S) (t : Vec 8 Fq) :
    Pl Pair (Option S.X × State S) :=
  (up (digest call (PK.of a t) msg)).bind fun mu => .ask (.set (S.nonce.map (pointOf S a g o mu))) fun z =>
    .ask (.ask z.1) fun out => .ask (.ask (take 64 out)) fun c => .ret (some (S.form (image a.2 (rotP g z.2))),
      { st with sessions := update st.sessions k (some ⟨mu, sampleInBall c, z.2.1, g⟩) })
def stepD : (x : Move S.X S.Off) → State S → Pl Pair (x.Reply × State S)
  | .open k msg g o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then opening S a k msg g o st t else .ret (none, st)
    | _, _ => .ret (none, st)
  | x, st => up (step S a x st)
def last (out : Bytes × List Sig) (st : State S) : Pl Pair Bool :=
  (fun b : Prop => decide b) <$> up (winsWith S call a out st.t st.sessions)
def rest (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (st : State S) : Pl Pair Bool :=
  (p.serve (stepD S a) st).bind fun r => last S a r.1 r.2
def player (𝒜 : Adversary S) : Pl Pair Bool :=
  .draw (unif (Rho × Mat)) fun a => .draw S.share fun s => rest S a (𝒜 a) ⟨s, none, 0, fun _ => none⟩
/-- The relay that makes the player of the framed adversary. -/
def relay : Relay (Q := Frame (Move S.X S.Off) (Bytes × List Sig)) (Frame.Reply Move.Reply (Rho × Mat))
    (Reprogram.Call.Reply (X := Bytes) (S := Pair) Out) where
  σ := (Rho × Mat) × State S
  Z := Empty
  V _ := Unit
  ν e := e.elim
  start := ((0, 0), ⟨0, none, 0, fun _ => none⟩)
  answer
    | .start, _ => lift (.draw (unif (Rho × Mat)) fun a => .draw S.share fun s => .ret (a, a, ⟨s, none, 0, fun _ => none⟩))
    | .call x, u => lift ((fun r => (r.1, u.1, r.2)) <$> stepD S u.1 x u.2)
    | .finish out, u => lift ((·, u) <$> last S u.1 out u.2)
abbrev framing {Q α I : Type} {R : Q → Type} (p : Prog Q R α) : Prog (Frame Q α) (Frame.Reply R I) Bool :=
  (p.serve (Q' := Frame Q α) (R' := Frame.Reply R I) (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret
theorem go_framing (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (st : State S) (T) :
    (relay S).go (framing p) (a, st) T = rest S a p st := by
  induction p generalizing st with
  | ret out =>
    exact (down_lift_bind _ ((·, (a, st)) <$> last S a out st) T _).trans ((Law.map_bind ..).trans (bind_ret _))
  | draw p k ih => exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    refine (down_lift_bind _ ((fun r => (r.1, a, r.2)) <$> stepD S a x st) T _).trans ((Law.map_bind ..).trans ?_)
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc (stepD S a x st) _ _).symm
theorem run_relay (𝒜 : Adversary S) : (relay S).run (framed 𝒜) = player S 𝒜 := by
  rw [Relay.run_eq]
  exact congrArg _ (funext fun a => congrArg _ (funext fun s => go_framing S a (𝒜 a) _ _))

/-! ## Counts -/
/-- The slots that are still free. -/
def free (st : State S) : ℕ := ((Finset.range S.cap).filter fun k => st.sessions k = none).card
theorem free_le (st : State S) : free S st ≤ S.cap := (Finset.card_filter_le _ _).trans (by simp)
theorem free_open {st : State S} {k : ℕ} (hk : k < S.cap) (hs : st.sessions k = none) (e : Session) :
    free S { st with sessions := update st.sessions k (some e) } + 1 = free S st := by
  unfold free
  rw [← Finset.card_erase_add_one (s := (Finset.range S.cap).filter fun k => st.sessions k = none) (a := k) (by simp [hk, hs])]
  congr 2
  ext i
  by_cases h : i = k <;> simp [h, update_apply]
theorem calls_wins (out : Bytes × List Sig) (t sessions) :
    Law.Calls (fun _ => true) (winsWith S call a out t sessions) (7 * out.2.length + 2) := by
  cases t with
  | none => trivial
  | some t =>
    refine Law.calls_mono (calls_bind_le (calls_mapM (calls_accepts 75 _ out.1) out.2) fun _ =>
      calls_bind_le (calls_mapM (n := 3) (fun s => Law.calls_map.2 (calls_recompute _ out.1 s)) out.2) fun _ =>
        calls_bind_le (n := 0) (calls_digest _ out.1) fun _ => trivial) (by omega)
theorem own_call {x : Move S.X S.Off} (hx : x.isHash = false) {k : x.Reply → Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)}
    {st : State S} {n : ℕ} (h : Law.Spends isAsk (stepD S a x st) n fun r m => Law.Own (Frame.mark Move.isHash)
      (Sum.elim isAsk fun _ => false) (relay S).answer (framing (k r.1)) (a, r.2) m) :
    Law.Own (Frame.mark Move.isHash) (Sum.elim isAsk fun _ => false) (relay S).answer (framing (.ask x k)) (a, st) n := by
  show (if x.isHash = true then _ else _)
  rw [if_neg (by simp [hx])]
  exact spends_lift (Law.spends_map.2 h)
theorem step_answer (j : ℕ) (st : State S) : ∃ z, step S a (.answer j) st = .ret (z, st) := by
  simp only [step]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem step_key (r : ZMod 512) (o : Vec 8 Fq) (st : State S) :
    ∃ z st', step S a (.key r o) st = .ret (z, st') ∧ st'.sessions = st.sessions := by
  obtain ⟨s, _ | t, r', ss⟩ := st <;> exact ⟨_, _, rfl, rfl⟩
theorem free_congr {st st' : State S} (h : st'.sessions = st.sessions) : free S st' = free S st := by simp only [free, h]
theorem own_framing {w : ℕ} (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (hp : Leaves (fun r => r.2.length ≤ w) p)
    (st : State S) : Law.Own (Frame.mark Move.isHash) (Sum.elim isAsk fun _ => false) (relay S).answer (framing p) (a, st)
      (4 * free S st + (7 * w + 2)) := by
  induction p generalizing st with
  | ret out =>
    show Law.Spends _ (lift ((·, (a, st)) <$> last S a out st)) _ _
    have : out.2.length ≤ w := hp
    refine spends_lift (Law.spends_map.2 (Law.spends_map.2 (spends_up ?_)))
    exact Law.spends_of_calls (calls_wins S a out _ _) (by omega) fun _ _ _ => True.intro
  | draw p k ih => exact fun b _ => ih b (hp b) st
  | ask x k ih =>
    have ih' r st := ih r (hp r) st
    cases x with
    | hash y => exact fun r => ih' r st
    | key r o =>
      obtain ⟨z, st', e, hs⟩ := step_key S a r o st
      refine own_call S a rfl ?_
      show Law.Spends _ (up (step S a (.key r o) st)) _ _
      rw [e, ← free_congr S hs]
      exact ih' _ _
    | answer j =>
      obtain ⟨z, e⟩ := step_answer S a j st
      refine own_call S a rfl ?_
      show Law.Spends _ (up (step S a (.answer j) st)) _ _
      rw [e]
      exact ih' _ _
    | «open» j msg g o =>
      refine own_call S a rfl ?_
      simp only [stepD]
      split
      · rename_i t ht hs
        split
        · rename_i hk
          have f := fun e => free_open S hk hs e
          have pos : 1 ≤ free S st := by have := f ⟨[], 0, 0, 0⟩; omega
          refine Law.spends_bind.2 (spends_up (Law.spends_of_calls (k := 2) (calls_digest _ msg) (by omega) fun mu m hm => ?_))
          refine ⟨Nat.zero_le _, fun z => ⟨by show 1 ≤ m - 0; omega, fun out => ⟨by show 1 ≤ m - 0 - 1; omega, fun c => ?_⟩⟩⟩
          refine (ih' _ _).mono ?_
          show _ ≤ m - 0 - 1 - 1
          have := f ⟨mu, sampleInBall c, z.2.1, g⟩
          dsimp only
          omega
        · exact ih' _ _
      · exact ih' _ _
theorem fits {w : ℕ} (𝒜 : Adversary S) (hw : ∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) :
    (relay S).Fits (Frame.mark Move.isHash) isAsk isAsk (framed 𝒜) 1 (4 * S.cap + 8 * w + 4) := by
  refine fits_of_own _ (fun x u hx => ?_) fun a _ s _ => ?_
  · rcases x with _ | (y | _ | _ | _) | _ <;> try cases hx
    exact ⟨.ask (.inl (.ask y)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · refine (own_framing S a (𝒜 a) (hw a) _).mono ?_
    have := free_le S ⟨s, none, 0, fun _ => none⟩
    omega

/-! ## Masses -/
/-- The largest mass of a value of `w₁`, under the matrix `A`. -/
def top (A : Mat) : ℝ≥0∞ := ⨆ (o : S.Off) (g : ZMod 512) (w : Vec 8 (ZMod 16)),
  S.nonce.toOuterMeasure {y | S.point o (S.form (image A (rotP g y))) = w}
theorem mass_point (g : ZMod 512) (o : S.Off) (mu x : Bytes) :
    (S.nonce.map (pointOf S a g o mu)).map Prod.fst x ≤ top S a.2 := by
  rw [PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  by_cases h : ∃ w, mu ++ w1Encode w = x
  · obtain ⟨w, rfl⟩ := h
    refine le_trans (MeasureTheory.OuterMeasure.mono _ fun y hy => ?_) (le_iSup_of_le o (le_iSup_of_le g (le_iSup_of_le w le_rfl)))
    exact w1Encode_injective (List.append_cancel_left hy)
  · have : (Prod.fst ∘ pointOf S a g o mu) ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => h ⟨_, hy⟩
    rw [this, MeasureTheory.measure_empty]
    exact zero_le
theorem few_rest (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (st : State S) {m : ℕ} (hm : free S st ≤ m) :
    Few (top S a.2) (rest S a p st) m := by
  induction p generalizing st m with
  | ret out => exact few_up (leaves_true _) fun _ _ => trivial
  | draw p k ih => exact fun b _ => ih b st hm
  | ask x k ih =>
    show Few _ (((stepD S a x st).bind _).bind _) m
    rw [Law.bind_assoc]
    cases x with
    | hash y => exact fun r => ih r st hm
    | key r o =>
      obtain ⟨z, st', e, hs⟩ := step_key S a r o st
      show Few _ ((up (step S a (.key r o) st)).bind _) m
      rw [e]
      exact ih _ _ ((free_congr S hs).trans_le hm)
    | answer j =>
      obtain ⟨z, e⟩ := step_answer S a j st
      show Few _ ((up (step S a (.answer j) st)).bind _) m
      rw [e]
      exact ih _ _ hm
    | «open» j msg g o =>
      simp only [stepD]
      split
      · rename_i t ht hs
        split
        · rename_i hk
          have f := fun e => free_open S hk hs e
          unfold opening
          rw [Law.bind_assoc]
          refine few_up (leaves_true _) fun mu _ => ⟨by have := f ⟨[], 0, 0, 0⟩; omega, mass_point S a g o mu,
            fun z out c => ih _ _ ?_⟩
          have := f ⟨mu, sampleInBall c, z.2.1, g⟩
          dsimp only
          omega
        · exact ih _ _ hm
      · exact ih _ _ hm
theorem calls_set (𝒜 : Adversary S) : Law.Calls isSet (player S 𝒜) S.cap :=
  fun a _ _ _ => (few_rest S a (𝒜 a) _ (free_le S _)).calls
theorem masses_le {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Adversary S) :
    Reprogram.masses (player S 𝒜) (fun _ => none) ≤ .ofReal (S.cap * μ) := by
  have one (a : Rho × Mat) : mean S.share (fun s => Reprogram.masses (rest S a (𝒜 a) ⟨s, none, 0, fun _ => none⟩) fun _ => none) ≤
      S.cap * top S a.2 := mean_le _ fun s _ => Reprogram.massesLe _ _ _ _ _ _ _ _ (few_rest S a (𝒜 a) _ (free_le S _)).sets
  refine (mean_mono (unif (Rho × Mat)) fun a _ => one a).trans ?_
  rw [mean_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mean_unif_prod]
  exact mul_le_mul_right (mean_le _ fun _ _ => fit.mass) _

/-! ## The two worlds -/
abbrev H : (z : Bytes) → PMF Out := fun _ => unif Out
theorem via_wins (h : Bytes → Prg Out) (out : Bytes × List Sig) (t sessions) :
    (winsWith S call a out t sessions).via (R := fun _ => Out) h = winsWith S h a out t sessions := by
  cases t with
  | none => rfl
  | some t => simp only [winsWith, points, via_bind, via_pure, via_mapM, via_map, via_accepts, via_recompute, via_digest]
/-- A world of the game on set points, from a host that it follows. -/
theorem law_rest {τ : Type} (new : Bool) (h' : (x : Move S.X S.Off) → τ → Prg (x.Reply × τ)) (φ : τ → State S × (Bytes → Option Out))
    (e : ∀ x t T, lazyT H (Law.nest (stepD S a) (overlay new) x (φ t)) T = lazyT H ((fun r => (r.1, φ r.2)) <$> h' x t) T)
    (p : Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (t : τ) (T) :
    lazy H (Prod.fst <$> (rest S a p (φ t).1).serve (overlay new) (φ t).2) T =
      lazy H ((fun b : Prop => decide b) <$> (p.serve h' t >>= fun r =>
        winsWith S (look (φ r.2).2) a r.1 (φ r.2).1.t (φ r.2).1.sessions)) T := by
  have split : (p.serve (stepD S a) (φ t).1).serve (overlay new) (φ t).2 =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (Law.nest (stepD S a) (overlay new)) (φ t) := by
    rw [show φ t = ((φ t).1, (φ t).2) from rfl, Law.serve_serve, Functor.map_map]
    exact (id_map _).symm
  unfold rest
  rw [Law.serve_bind, split, Law.map_bind, ← bind_eq, _root_.map_bind, _root_.map_bind, lazy_bind, lazy_bind, follows _ h' φ e,
    lazyT_map, PMF.bind_map]
  refine congrArg _ (funext fun r => congrArg (lazy H · r.2) ?_)
  show Prod.fst <$> (((up _).bind _).serve _ _) = _
  rw [Law.serve_bind, serve_up, Law.map_bind, via_wins, ← bind_eq, _root_.map_bind]
  rfl
theorem nest_up (new : Bool) {x : Move S.X S.Off} {st : State S} {z : x.Reply} {st' : State S}
    (e : step S a x st = .ret (z, st')) (hx : stepD S a x st = up (step S a x st)) (F : Bytes → Option Out) :
    Law.nest (stepD S a) (overlay new) x (st, F) = .ret (z, st', F) := by
  unfold Law.nest
  rw [hx, e]
  rfl
theorem nest_hash (new : Bool) (y : Bytes) (st : State S) (F : Bytes → Option Out) :
    Law.nest (stepD S a) (overlay new) (.hash y) (st, F) = (·, st, F) <$> look F y := by
  show _ <$> (up _).serve _ _ = _
  rw [serve_up, Functor.map_map]
  show _ <$> ((look F y).bind _) = _
  rw [← bind_eq, _root_.map_bind]
  rfl
theorem look_self (F : Bytes → Option Out) (x : Bytes) (v : Out) : look (update F x (some v)) x = pure v := by
  simp [look]
theorem look_none : look (fun _ => none) = call := rfl
theorem serve_opening (new : Bool) (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (st : State S) (t : Vec 8 Fq)
    (F : Bytes → Option Out) : (opening S a k msg g o st t).serve (overlay new) F =
      (digest (look F) (PK.of a t) msg).bind fun mu => .draw (S.nonce.map (pointOf S a g o mu)) fun z => .draw (unif Out) fun v =>
        (look (if new then update F z.1 (some v) else F) z.1).bind fun out =>
          (look (if new then update F z.1 (some v) else F) (take 64 out)).bind fun c =>
            .ret ((some (S.form (image a.2 (rotP g z.2))),
              ({ st with sessions := update st.sessions k (some ⟨mu, sampleInBall c, z.2.1, g⟩) } : State S)),
              if new then update F z.1 (some v) else F) := by
  unfold opening
  rw [Law.serve_bind, serve_up, Law.map_bind, via_digest]
  simp only [serve_set, serve_ask, serve_ret]
  rfl
theorem lazyT_look_point (F : Bytes → Option Out) (g : ZMod 512) (o : S.Off) (mu : Bytes) (y : Pair) (v : Out) (T) :
    lazyT H (look (update F (pointOf S a g o mu y).1 (some v)) (pointOf S a g o mu y).1) T = PMF.pure (v, T) := by
  rw [look_self]; rfl
theorem lazyT_pbind {α} {γ : Type} (p : Prg γ) (f : γ → Prg α) (T) :
    lazyT H (Prog.bind p f) T = (lazyT H p T).bind fun r => lazyT H (f r.1) r.2 := lazyT_bind p f T
theorem lazyT_pdraw {α} {γ : Type} (p : PMF γ) (k : γ → Prg α) (T) : lazyT H (Prog.draw p k) T = p.bind fun b => lazyT H (k b) T :=
  rfl
theorem lazyT_pret {α} (x : α) (T) : lazyT H (Prog.ret x) T = PMF.pure (x, T) := rfl
theorem lazyT_sample {γ : Type} (p : PMF γ) (T) : lazyT H (sample p) T = p.bind fun b => PMF.pure (b, T) := rfl
/-- Where nothing is set, the player's host follows the real signer. -/
theorem step_false (x : Move S.X S.Off) (st : State S) (T) :
    lazyT H (Law.nest (stepD S a) (overlay false) x (st, fun _ => none)) T =
      lazyT H ((fun r => (r.1, r.2, fun _ => none)) <$> step S a x st) T := by
  cases x with
  | hash y => rw [nest_hash]; rfl
  | key r o => obtain ⟨z, st', e, -⟩ := step_key S a r o st; rw [nest_up S a false e rfl, e]; rfl
  | answer j => obtain ⟨z, e⟩ := step_answer S a j st; rw [nest_up S a false e rfl, e]; rfl
  | «open» j msg g o =>
    unfold Law.nest
    rcases ht : st.t with _ | t <;> rcases hs : st.sessions j with _ | e <;> simp only [stepD, step, ht, hs] <;> try rfl
    by_cases hk : j < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    rw [serve_opening]
    simp only [look_none, Bool.false_eq_true, if_false, lazyT_map, lazyT_bind, lazyT_pbind, lazyT_pdraw, lazyT_pret, lazyT_sample,
      lazyT_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.pure_map, challengeOf, PMF.bind_const,
      Function.comp_def]
    rw [PMF.bind_comm]
    simp only [pointOf, ht]
set_option maxRecDepth 20000 in
/-- Where each drawn point gets a new value, it follows the signer of `setGame`. -/
theorem step_true (x : Move S.X S.Off) (u : Setting S) (T) :
    lazyT H (Law.nest (stepD S a) (overlay true) x (u.st, u.table)) T =
      lazyT H ((fun r => (r.1, r.2.st, r.2.table)) <$> setStep S a x u) T := by
  cases x with
  | hash y => rw [nest_hash]; simp only [setStep, Functor.map_map]
  | key r o => obtain ⟨z, st', e, -⟩ := step_key S a r o u.st; rw [nest_up S a true e rfl]; simp only [setStep, e]; rfl
  | answer j => obtain ⟨z, e⟩ := step_answer S a j u.st; rw [nest_up S a true e rfl]; simp only [setStep, e]; rfl
  | «open» j msg g o =>
    unfold Law.nest
    rcases ht : u.st.t with _ | t <;> rcases hs : u.st.sessions j with _ | e <;> simp only [stepD, setStep, ht, hs] <;> try rfl
    by_cases hk : j < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    rw [serve_opening]
    simp only [if_true, lazyT_map, lazyT_bind, lazyT_pbind, lazyT_pdraw, lazyT_pret, lazyT_sample, lazyT_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.pure_map, Function.comp_def, lazyT_look_point]
    rw [PMF.bind_comm]
    simp only [pointOf, ht]
theorem chance_eq {G : Prg Prop} {new : Bool} {D : Pl Pair Bool}
    (e : lazy H (Prod.fst <$> D.serve (overlay new) fun _ => none) (fun _ => none) =
      lazy H ((fun b : Prop => decide b) <$> G) fun _ => none) : Reprogram.chance new D = Pr G := by
  rw [Reprogram.chance, overlaid, e, lazy_map, map_decide, Pr, older.1]
theorem two_draws {A B : Type} (new : Bool) (p : PMF A) (q : PMF B) (L : A → B → Pl Pair Bool) (G : A → B → Prg Prop)
    (h : ∀ a b, lazy H (Prod.fst <$> (L a b).serve (overlay new) fun _ => none) (fun _ => none) =
      lazy H ((fun b : Prop => decide b) <$> G a b) fun _ => none) :
    lazy H (Prod.fst <$> (Prog.draw p fun a => Prog.draw q fun b => L a b).serve (overlay new) fun _ => none) (fun _ => none) =
      lazy H ((fun b : Prop => decide b) <$> (sample p >>= fun a => sample q >>= fun b => G a b)) fun _ => none := by
  simp only [Prog.serve]
  show (p.bind fun a => q.bind fun b => _) = (p.bind fun a => q.bind fun b => _)
  exact congrArg _ (funext fun a => congrArg _ (funext fun b => h a b))
theorem chance_false (𝒜 : Adversary S) : Reprogram.chance false (player S 𝒜) = chance S 𝒜 := by
  refine chance_eq (two_draws false _ _ _ _ fun a s => ?_)
  exact law_rest S a false (step S a) (fun st => (st, fun _ => none)) (step_false S a) (𝒜 a) _ _
theorem chance_true (𝒜 : Adversary S) : Reprogram.chance true (player S 𝒜) = Pr (setGame S 𝒜) := by
  refine chance_eq (two_draws true _ _ _ _ fun a s => ?_)
  exact law_rest S a true (setStep S a) (fun u => (u.st, u.table)) (step_true S a) (𝒜 a) ⟨_, _⟩ _
end ShortLived.Sets

namespace ShortLived.Plan
open Common
/-- The step `Sets` under the rule on set points: one call below for a call, `4 cap + 8 w + 4` calls of the relay's own, at
most `cap` sets, and masses that add up to `cap · μ` in the mean. -/
def SetsRule : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (w : ℕ) (e : ℝ),
  (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) →
  Reprogram.Resists (Frame.mark Move.isHash) (framed 𝒜) 1 (4 * S.cap + 8 * w + 4) S.cap (S.cap * μ) e →
  chance S 𝒜 ≤ Pr (setGame S 𝒜) + e
theorem setsRule : SetsRule := fun S _ _ _ fit 𝒜 _ _ hw h => by
  have g := h _ _ _ (Sets.relay S) (by convert Sets.fits S 𝒜 hw <;> rename_i x <;> cases x <;> rfl)
    (by rw [Sets.run_relay]; convert Sets.calls_set S 𝒜; rename_i x; cases x <;> rfl)
    (by rw [Sets.run_relay]; exact Sets.masses_le S fit 𝒜)
  rw [Sets.run_relay, Reprogram.gap, Sets.chance_false, Sets.chance_true] at g
  linarith [le_abs_self (chance S 𝒜 - Pr (setGame S 𝒜))]
/-- The step `Sets` for an adversary that meets the rules `v`. -/
def SetsRules : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (w : ℕ) (v : Rules),
  (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) → v.Bounds Move.isHash 𝒜 →
  chance S 𝒜 ≤ Pr (setGame S 𝒜) + v.set 1 (4 * S.cap + 8 * w + 4) S.cap (S.cap * μ)
theorem setsRules : SetsRules := fun S W eS μ fit 𝒜 w _ hw hv =>
  setsRule S W eS μ fit 𝒜 w _ hw (hv.2 1 _ S.cap _ (mul_nonneg (Nat.cast_nonneg _) fit.mass_nonneg))
theorem sets : Sets := fun S W eS μ fit 𝒜 q w hc => by
  have pos : 0 ≤ S.cap * μ := mul_nonneg (Nat.cast_nonneg _) fit.mass_nonneg
  refine (setsRule S W eS μ fit 𝒜 w _ hc.2 ((counted.2.2 _ _ _ _ q 1 _ S.cap 0 _
    (relayed.2 _ _ _ _ 𝒜 _ q fun a => Sets.calls_law (hc.1 a))).1 pos)).trans (le_of_eq ?_)
  push_cast
  ring
end ShortLived.Plan
