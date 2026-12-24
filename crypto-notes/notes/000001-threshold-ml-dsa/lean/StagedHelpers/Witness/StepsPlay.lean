import StagedHelpers.Statement.Steps
import Nunatak.Witness.Play
/-! # The game over the ideal steps can be played, won and lost

One forger asks for a nonce and for `N` attempts on it, all on one common message, and all are served. With no bound on its work it then finds a signature that the stock
verifier accepts. On another message this wins both games for sure. On the message of the attempts it loses the ordinary game and wins the strong one. A signature that
fails loses both. A second forger opens its attempt truly and returns the signature that the opening gives. It is valid with a positive chance, and it wins neither game. -/
noncomputable section
namespace StagedHelpers.Witness
open Classical Function Common Nunatak
open LowerBounds.Exact (fixedHash law)
open Gyre.Online (Closed Short law_bind law_pure law_sample law_map)
open Nunatak.Witness (piece0 valid_exists accepted_draw)
variable {α β : Type}

/-! ## Results that can occur -/
/-- The program can end with `a`. -/
def Can (p : Closed α) (a : α) : Prop := a ∈ (law p).support
theorem can_pure {a b : α} : Can (pure a) b ↔ b = a := by rw [Can, law_pure, PMF.mem_support_pure_iff]
theorem can_bind {p : Closed α} {f : α → Closed β} {b : β} : Can (p >>= f) b ↔ ∃ a, Can p a ∧ Can (f a) b := by
  rw [Can, law_bind, PMF.mem_support_bind_iff]; rfl
theorem can_map {p : Closed α} {f : α → β} {b : β} : Can (f <$> p) b ↔ ∃ a, Can p a ∧ f a = b := by
  rw [Can, law_map, PMF.mem_support_map_iff]; rfl
theorem can_sample {p : PMF α} {a : α} : Can (sample p) a ↔ a ∈ p.support := by rw [Can, law_sample]
theorem pr_one {p : Closed Prop} (h : ∀ r, Can p r → r) : Env.closed.Pr p = 1 := by
  have e : law p True = 1 := by
    rw [← mean_ind_true]
    exact (mean_congr _ fun r hr => ind_pos (h r hr)).trans (mean_const _ 1)
  rw [Gyre.Online.pr_eq_law, e, ENNReal.toReal_one]
theorem pr_zero {p : Closed Prop} (h : ∀ r, Can p r → ¬ r) : Env.closed.Pr p = 0 := by
  rw [Gyre.Online.pr_eq_law, (PMF.apply_eq_zero_iff _ _).2 fun t => h True t trivial, ENNReal.toReal_zero]
theorem pr_pos {p : Closed Prop} {r : Prop} (h : Can p r) (hr : r) : 0 < Env.closed.Pr p :=
  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (eq_true hr ▸ h)) (PMF.apply_ne_top _ _)

section Game
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The stock verifier accepts the pair under the key. -/
def Valid (pk : Key) (o : Bytes × Sig) : Prop := accepts (fixedHash H) 55 (.of pk.1 pk.2) o.1 o.2 = pure True
theorem accepts_valid (pk : Key) (o : Bytes × Sig) : accepts (fixedHash H) 55 (.of pk.1 pk.2) o.1 o.2 = pure (Valid H pk o) := by
  obtain ⟨P, e⟩ : ∃ P, accepts (fixedHash H) 55 (.of pk.1 pk.2) o.1 o.2 = pure P := ⟨_, rfl⟩
  rw [Valid, e]
  exact congrArg pure (propext ⟨fun h => by rw [eq_true h], fun h => of_eq_true (Prog.ret.inj h)⟩)
/-- A signature on `m` that the stock verifier accepts under the key, if there is one. -/
def forgeryOn (pk : Key) (m : Bytes) : Sig := epsilon fun σ => Valid H pk (m, σ)
theorem valid_forgeryOn (a : Rho × Mat) {s : Pair} (hs : Short s) (m : Bytes) : Valid H (a, image a.2 s) (m, forgeryOn H (a, image a.2 s) m) :=
  epsilon_spec (p := fun σ => Valid H (a, image a.2 s) (m, σ)) (valid_exists H a hs m)
/-- A signature whose hash `c~` is empty. -/
def blank : Sig := ⟨[], 0, fun _ => false⟩
theorem not_valid_blank (pk : Key) (m : Bytes) : ¬ Valid H pk (m, blank) := fun h => by
  have e : ([] : Bytes) = take 48 _ := (of_eq_true (Prog.ret.inj h)).1.2
  have e' := congrArg List.length e
  rw [take, List.length_take, List.length_ofFn] at e'
  exact absurd e' (by decide)

abbrev Reply := Two (fun _ : Empty => Unit) Steps.Ask.Reply
abbrev Asker := Prog (Empty ⊕ Steps.Ask) Reply
/-- The ideal steps of the game, under fixed functions. -/
def steps (a : Rho × Mat) (s : Pair) (x : Empty ⊕ Steps.Ask) (st : Steps.State) : Closed (Reply x × Steps.State) := Steps.parties (.plain H E) a s 0 none x st
/-- The run of a forger against them, with the last state. -/
def served (B : Key → Asker (Bytes × Sig)) (a : Rho × Mat) (s : Pair) : Closed ((Bytes × Sig) × Steps.State) := (B (a, image a.2 s)).serve (steps H E a s) {}
/-- The event that the stock verifier accepts the forger's output, whatever was signed. -/
def verifies (W : World) (B : Steps.Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), _) ← (B (a, image a.2 s)).serve (Steps.parties W a s 0 none) {}
  accepts W.hash 55 (.of a (image a.2 s)) m σ
/-- The test on the log. -/
def Fresh (strong : Bool) (o : Bytes × Sig) (st : Steps.State) : Prop :=
  (if strong then (o.1, some o.2) ∉ st.log else o.1 ∉ st.log.map Prod.fst) ∧ st.stopped = false
variable {H E}
theorem can_game {strong : Bool} {B : Steps.Forger (.plain H E)} {r : Prop} (h : Can (Steps.game (.plain H E) strong B) r) :
    ∃ a s y, Short s ∧ Can (served H E B a s) y ∧ (r ↔ Valid H (a, image a.2 s) y.1 ∧ Fresh strong y.1 y.2) := by
  obtain ⟨a, -, h⟩ := can_bind.1 h
  obtain ⟨s, hs, h⟩ := can_bind.1 h
  obtain ⟨⟨⟨m, σ⟩, st⟩, hy, h⟩ := can_bind.1 h
  obtain ⟨v, hv, h⟩ := can_bind.1 h
  obtain rfl := can_pure.1 ((accepts_valid H (a, image a.2 s) (m, σ)) ▸ hv)
  exact ⟨a, s, _, Stock.key_short (can_sample.1 hs), hy, (can_pure.1 h) ▸ Iff.rfl⟩
theorem can_verifies {B : Steps.Forger (.plain H E)} (rho : Rho) {s : Pair} (hs : s ∈ Stock.key.support) {y} (hy : Can (served H E B (rho, E rho) s) y) :
    Can (verifies (.plain H E) B) (Valid H ((rho, E rho), image (E rho) s) y.1) :=
  can_bind.2 ⟨(rho, E rho), can_map.2 ⟨rho, can_sample.2 (PMF.mem_support_uniformOfFintype _), rfl⟩, can_bind.2 ⟨s, can_sample.2 hs,
    can_bind.2 ⟨y, hy, (congrArg (Can · _) (accepts_valid H ((rho, E rho), image (E rho) s) y.1)).mpr (can_pure.2 rfl)⟩⟩⟩
end Game

/-! ## The steps -/
section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair)
def askFor (x : Steps.Ask) : Asker x.Reply := call (R := Reply) (.inr x)
theorem serve_askFor (x : Steps.Ask) (f : x.Reply → Asker α) (st : Steps.State) :
    (askFor x >>= f).serve (steps H E a s) st = steps H E a s (.inr x) st >>= fun r => (f r.1).serve (steps H E a s) r.2 := rfl
theorem steps_nonce (J : Piece) (X : Piece → NoncePiece) (st : Steps.State) : steps H E a s (.inr (.nonce J X)) st =
    (sample (unif NoncePiece) >>= fun x => pure (gOf (update X J x), { st with nonces := st.nonces ++ [{ J, X := update X J x }] }) : Closed _) := rfl
/-- The state after a common attempt on the one nonce `r`, with the pieces `P`. -/
def afterAttempt (st : Steps.State) (r : Steps.NonceRec) (P : Piece → AttemptPiece) (m : Bytes) : Steps.State :=
  { st with
    nonces := [{ r with sealed := false, last := some st.attempts.length }]
    attempts := st.attempts ++ [{ nonce := 0, msg := some m, early := false, low := lowSum (commit a.2 r.X P)
                                  out := settleOut H a.2 s r.J r.X P (Gyre.Online.muOf H (.of a (image a.2 s)) m) }]
    log := (m, none) :: st.log }
theorem steps_attempt (P : Piece → AttemptPiece) (m : Bytes) (st : Steps.State) (r : Steps.NonceRec) (h : st.nonces = [r]) (hr : r.Takes false) :
    steps H E a s (.inr (.attempt 0 P (some m) false)) st = (sample (unif AttemptPiece) >>= fun p =>
      pure (some (w1Of (commit a.2 r.X (update P r.J p)), 0), afterAttempt H a s st r (update P r.J p) m) : Closed _) := by
  have e : refresh (Q := Empty) (R := fun _ => Unit) 0 r.J r.X r.last = pure r.X := by
    unfold refresh
    rw [if_neg]
    cases r.last <;> simp
  simp only [steps, Steps.parties, h, List.getElem?_cons_zero, if_pos hr]
  erw [e]
  simp [afterAttempt, h]
  rfl

theorem steps_low (st : Steps.State) (t : Steps.AttemptRec) (h : st.attempts = [t]) (h1 : t.msg ≠ none) (h2 : t.early = false) (h3 : t.shown = none) :
    steps H E a s (.inr (.low 0 none)) st = pure (some t.out.1.1.2.1, { st with attempts := [{ t with shown := some true }] }) := by
  have e : t.Shows none := ⟨h2, by simp [h1, h3]⟩
  simp only [steps, Steps.parties, h, List.getElem?_cons_zero, if_pos e]
  rfl
theorem steps_reveal (st : Steps.State) (t : Steps.AttemptRec) (r : Steps.NonceRec) (h : st.attempts = [t]) (h' : st.nonces = [r]) (e : t.Opens 0 r.toMarks)
    (h0 : t.nonce = 0) : steps H E a s (.inr (.reveal 0)) st = pure (some (t.out.1.1.2.2, t.out.1.2), {
      nonces := [{ r with spent := true }], attempts := [{ t with shown := some true }]
      log := (t.msg.bind fun m => t.out.2.map fun σ => (m, some σ)).toList ++ st.log, stopped := st.stopped }) := by
  simp only [steps, Steps.parties, h, h', h0, List.getElem?_cons_zero, Option.bind_some, Option.map_some, if_pos e]
  simp
  rfl

/-! ## Attempts on one message -/
/-- `n` attempts on nonce 0, on the common message `m`. -/
def tries (m : Bytes) : ℕ → Asker Unit
  | 0 => pure ()
  | n + 1 => askFor (.attempt 0 (fun _ => piece0) (some m) false) >>= fun _ => tries m n
/-- Asks for a nonce and for `N` attempts on it, and outputs `o`. -/
def busy (N : ℕ) (m : Bytes) (o : Key → Bytes × Sig) (pk : Key) : Asker (Bytes × Sig) :=
  askFor (.nonce 0 0) >>= fun _ => tries m N >>= fun _ => pure (o pk)
theorem tries_calls (m : Bytes) (n : ℕ) : (tries m n).Calls (Sum.elim (fun _ => false) Steps.Ask.isAttempt) n ∧
    (tries m n).Calls (Sum.elim (fun _ => false) Steps.Ask.isEarly) 0 := by
  induction n with
  | zero => exact ⟨trivial, trivial⟩
  | succ n ih => exact ⟨Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => ih.1) (by omega),
      Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => ih.2) le_rfl⟩
theorem busy_counts (N : ℕ) (m : Bytes) (o : Key → Bytes × Sig) : Steps.Starts (.plain H E) (busy N m o) N ∧ Steps.NoEarly (.plain H E) (busy N m o) :=
  ⟨fun _ => Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => Prog.Calls.bind_le (tries_calls m N).1 (fun _ => Prog.Calls.pure _ 0) le_rfl) (by omega),
    fun _ => Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => Prog.Calls.bind_le (tries_calls m N).2 (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl⟩
/-- One free nonce, and `k` served attempts on the message `m`. -/
def Busy (m : Bytes) (k : ℕ) (st : Steps.State) : Prop :=
  (∃ r, st.nonces = [r] ∧ r.Takes false) ∧ st.attempts.length = k ∧ st.log = List.replicate k (m, none) ∧ st.stopped = false
theorem busy_tries (m : Bytes) (n k : ℕ) (st : Steps.State) (h : Busy m k st) (y) (hy : Can ((tries m n).serve (steps H E a s) st) y) : Busy m (k + n) y.2 := by
  induction n generalizing k st with
  | zero => exact (can_pure.1 hy) ▸ h
  | succ n ih =>
    obtain ⟨⟨r, h1, h2⟩, h3, h4, h5⟩ := h
    rw [tries, serve_askFor, steps_attempt H E a s _ m st r h1 h2] at hy
    obtain ⟨z, hz, hy⟩ := can_bind.1 hy
    obtain ⟨p, -, hz⟩ := can_bind.1 hz
    obtain rfl := can_pure.1 hz
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih (k + 1) (afterAttempt H a s st r _ m) ⟨⟨_, rfl, h2.1, rfl, by simp⟩, by simp [afterAttempt, h3], by rw [List.replicate_succ, ← h4]; rfl, h5⟩ hy
/-- **All attempts are served.** Each run ends with the forger's output, `N` attempts and `N` entries on `m` in the log. -/
theorem busy_served (N : ℕ) (m : Bytes) (o : Key → Bytes × Sig) (y) (hy : y ∈ (Env.closed.law (served H E (busy N m o) a s)).support) :
    y.1 = o (a, image a.2 s) ∧ y.2.attempts.length = N ∧ y.2.log = List.replicate N (m, none) ∧ y.2.stopped = false := by
  replace hy : Can (served H E (busy N m o) a s) y := hy
  rw [served, busy, serve_askFor, steps_nonce] at hy
  obtain ⟨z, hz, hy⟩ := can_bind.1 hy
  obtain ⟨x, -, hz⟩ := can_bind.1 hz
  obtain rfl := can_pure.1 hz
  rw [serve_seq] at hy
  obtain ⟨w, hw, hy⟩ := can_bind.1 hy
  obtain rfl := can_pure.1 hy
  have := busy_tries H E a s m N 0 _ ⟨⟨_, rfl, rfl, rfl, by simp⟩, rfl, rfl, rfl⟩ w hw
  rw [zero_add] at this
  exact ⟨rfl, this.2⟩

/-! ## A true opening -/
/-- Opens one attempt on `m` truly. It holds zero pieces and lacks piece 0. It returns the signature that the opening gives, and a blank one if the test fails. -/
def opener (m : Bytes) (pk : Key) : Asker (Bytes × Sig) := do
  let g ← askFor (.nonce 0 0)
  let w ← askFor (.attempt 0 (fun _ => piece0) (some m) false)
  let low ← askFor (.low 0 none)
  let o ← askFor (.reveal 0)
  let w1 := (w.getD 0).1; let mu := Gyre.Online.muOf H (.of pk.1 pk.2) m
  pure (m, (o.bind fun o => o.2.map fun r => signature pk.1.2 pk.2 (ctOf H mu w1) (cOf H mu w1) g (w1, low.getD 0, o.1)
    (ditherSum (update 0 0 r.1)) (maskSum (update (fun _ => piece0) 0 r.2))).getD blank)
/-- The signature of the attempt on the hidden pieces `x` and `p`. -/
def given (m : Bytes) (x : NoncePiece) (p : AttemptPiece) : Option Sig :=
  (settleOut H a.2 s 0 (update 0 0 x) (update (fun _ => piece0) 0 p) (Gyre.Online.muOf H (.of a (image a.2 s)) m)).2
/-- The last state of that run. -/
def opened (m : Bytes) (x : NoncePiece) (p : AttemptPiece) : Steps.State where
  nonces := [{ spent := true, last := some 0, J := 0, X := update 0 0 x }]
  attempts := [{ nonce := 0, msg := some m, early := false, shown := some true, low := lowSum (commit a.2 (update 0 0 x) (update (fun _ => piece0) 0 p))
                 out := settleOut H a.2 s 0 (update 0 0 x) (update (fun _ => piece0) 0 p) (Gyre.Online.muOf H (.of a (image a.2 s)) m) }]
  log := ((given H a s m x p).map fun σ => (m, some σ)).toList ++ [(m, none)]
theorem opener_run (m : Bytes) : served H E (opener H m) a s = sample (unif NoncePiece) >>= fun x => sample (unif AttemptPiece) >>= fun p =>
    pure ((m, (given H a s m x p).getD blank), opened H a s m x p) := by
  rw [served, opener, serve_askFor, steps_nonce, bind_assoc]
  refine congrArg _ (funext fun x => ?_)
  rw [pure_bind, serve_askFor, steps_attempt H E a s _ m _ _ rfl ⟨rfl, rfl, by simp⟩, bind_assoc]
  refine congrArg _ (funext fun p => ?_)
  rw [pure_bind, serve_askFor, steps_low H E a s _ _ rfl (Option.some_ne_none _) rfl rfl, pure_bind, serve_askFor,
    steps_reveal H E a s _ _ _ rfl rfl ⟨Option.some_ne_none _, by simp, rfl, rfl⟩ rfl, pure_bind, serve_pure]
  refine congrArg pure (Prod.ext (Prod.ext rfl ?_) rfl)
  have e : (fun K => dither (update (0 : Piece → NoncePiece) 0 x K)) = update (0 : Piece → Vec 5 (ZMod 8)) 0 (dither x) := by
    funext K
    by_cases h : K = 0
    · rw [h, update_self, update_self]
    · rw [update_of_ne h, update_of_ne h]; rfl
  simp only [given, settleOut, Option.getD_some, Option.bind_some]
  split_ifs
  · simp only [Option.map_some, update_self, e]
  · rfl
end Steps

/-! ## The claims -/
variable (H : Bytes → Out) (E : Rho → Mat)

/-- **The game can be played and won.** The forger asks for `N` attempts on `m`, none early, and outputs a signature on another message `m'`. -/
theorem steps_winnable (strong : Bool) (N : ℕ) (m m' : Bytes) (h : m' ≠ m) : let B : Steps.Forger (.plain H E) := busy N m fun pk => (m', forgeryOn H pk m')
    Steps.Starts _ B N ∧ Steps.NoEarly _ B ∧ (World.plain H E).Pr (Steps.game _ strong B) = 1 := by
  refine ⟨(busy_counts H E N m _).1, (busy_counts H E N m _).2, pr_one fun r hr => ?_⟩
  obtain ⟨a, s, y, hs, hy, e⟩ := can_game hr
  obtain ⟨e1, -, e3, e4⟩ := busy_served H E a s N m _ y hy
  rw [e, e1, Fresh, e3]
  refine ⟨valid_forgeryOn H a hs m', ?_, e4⟩
  cases strong <;> simp [h]
/-- **A signed message counts.** A valid signature on the message of common attempts loses the ordinary game, and wins the strong one since no opening gave it. -/
theorem steps_signed_message (N : ℕ) (hN : 0 < N) (m : Bytes) : let B : Steps.Forger (.plain H E) := busy N m fun pk => (m, forgeryOn H pk m)
    (World.plain H E).Pr (Steps.game _ false B) = 0 ∧ (World.plain H E).Pr (Steps.game _ true B) = 1 := by
  refine ⟨pr_zero fun r hr => ?_, pr_one fun r hr => ?_⟩
  all_goals
    obtain ⟨a, s, y, hs, hy, e⟩ := can_game hr
    obtain ⟨e1, -, e3, e4⟩ := busy_served H E a s N m _ y hy
    rw [e, e1, Fresh, e3]
  · simp [hN.ne']
  · exact ⟨valid_forgeryOn H a hs m, by simp, e4⟩
/-- **A signature that fails loses,** whatever the forger asks. -/
theorem steps_blank_loses (strong : Bool) (B : Steps.Forger (.plain H E)) :
    (World.plain H E).Pr (Steps.game _ strong fun pk => (fun o => (o.1, blank)) <$> B pk) = 0 := by
  refine pr_zero fun r hr => ?_
  obtain ⟨a, s, y, -, hy, e⟩ := can_game hr
  obtain ⟨z, -, rfl⟩ := can_map.1 ((congrArg (Can · y) (serve_map (steps H E a s) (B (a, image a.2 s)) (fun o => (o.1, blank)) {})).mp hy)
  exact fun h => not_valid_blank H _ _ (e.1 h).1
/-- **A given signature counts.** The forger that returns the signature of a true opening outputs a valid pair with a positive chance, and wins neither game. -/
theorem steps_given_signature (m : Bytes) : Steps.Starts (.plain H E) (opener H m) 1 ∧ 0 < (World.plain H E).Pr (verifies (.plain H E) (opener H m)) ∧
    ∀ strong, (World.plain H E).Pr (Steps.game (.plain H E) strong (opener H m)) = 0 := by
  refine ⟨fun pk => ?_, ?_, fun strong => pr_zero fun r hr => ?_⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · obtain ⟨s, hs⟩ := Stock.key.support_nonempty
    let a : Rho × Mat := (0, E 0)
    have hs' : Short s := Stock.key_short hs
    obtain ⟨x, -, -, σ, hσ⟩ := accepted_draw H a.2 s 0 0 0 (fun _ => piece0) (Gyre.Online.muOf H (.of a (image a.2 s)) m) hs'
    have hg : given H a s m x piece0 = some σ := hσ
    refine pr_pos (can_verifies 0 hs (y := ((m, σ), opened H a s m x piece0)) ?_) (Gyre.Online.passOut_valid hs' (passOut_of_settle hs' hσ))
    rw [opener_run]
    refine can_bind.2 ⟨x, can_sample.2 (PMF.mem_support_uniformOfFintype _), can_bind.2 ⟨piece0, can_sample.2 (PMF.mem_support_uniformOfFintype _), ?_⟩⟩
    rw [hg]
    exact can_pure.2 rfl
  · obtain ⟨a, s, y, -, hy, e⟩ := can_game hr
    rw [opener_run] at hy
    obtain ⟨x, -, hy⟩ := can_bind.1 hy
    obtain ⟨p, -, hy⟩ := can_bind.1 hy
    obtain rfl := can_pure.1 hy
    simp only [e, Fresh, opened]
    rcases given H a s m x p with _ | σ
    · exact fun h => not_valid_blank H _ _ h.1
    · cases strong <;> simp

end StagedHelpers.Witness
