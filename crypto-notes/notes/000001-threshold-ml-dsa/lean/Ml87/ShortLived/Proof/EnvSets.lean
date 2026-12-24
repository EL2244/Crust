import Ml87.ShortLived.Proof.EnvSteps
import Ml87.ShortLived.Proof.Sets
import Ml87.Common.Tools.Prog
import Ml87.ShortLived.Proof.Defer
-- A copy of `ShortLived.Proof.EnvSets` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The step from game 1 to game 2 of the real half: each session's point gets a fresh value

The game of `Env` with the clearing signer is read as a player of the game on set points, whose relay keeps the table of
writes `W` and reads `H` through it. A session clears its point from `W`, names the distribution of its point with its
nonce, and reads the commitment hash there. Where nothing is set this is `clearGame`; where each drawn point gets a new
value, writes and sets together make the one table of `setGameE`, in which the later one counts. -/
noncomputable section
namespace ShortLived.Env.SetsE
open Common Classical Function ShortLived ShortLived.Plan ShortLived.Sets ShortLived.Env.Steps
open scoped ENNReal
variable (S : Signer) (a : Rho × Mat) {α β γ : Type} (fin : Env.Test α)
abbrev Tb := Bytes → Option Out

/-! ## Reads through the writes -/
/-- Code on the hash, read through the writes. -/
def upW (W : Tb) (p : P β) : Pl Pair β := up (p.via (R := fun _ => Out) (look W))
theorem calls_via_look (W : Tb) {p : P β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (fun _ => true) (p.via (R := fun _ => Out) (look W)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    show Law.Calls _ ((look W x).bind fun r => (k r).via _) n
    unfold look; rcases W x with _ | v
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact Law.calls_mono (ih v (h.2 v)) (Nat.sub_le _ _)
theorem calls_upW (W : Tb) {p : P β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls isAsk (upW W p) n :=
  Law.calls_iff.2 (spends_up (Law.calls_iff.1 (calls_via_look W h)))
theorem leaves_via_look (W : Tb) {E : β → Prop} {p : P β} (h : Leaves E p) : Leaves E (p.via (R := fun _ => Out) (look W)) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    show Leaves E ((look W x).bind fun r => (k r).via _)
    unfold look; rcases W x with _ | v
    · exact fun r => ih r (h r)
    · exact ih v (h v)
theorem few_upW {ε : ℝ≥0∞} {m : ℕ} {E : β → Prop} (W : Tb) {p : P β} (h : Leaves E p) {f : β → Pl Pair γ}
    (h' : ∀ b, E b → Few ε (f b) m) : Few ε ((upW W p).bind f) m := few_up (leaves_via_look W h) h'
/-- The table of `setGameE`: the writes, and under them the set points. -/
def merge (W F : Tb) : Tb := fun x => (W x).elim (F x) some
theorem look_via (W F : Tb) (x : Bytes) :
    (look W x).via (R := fun _ => Out) (fun y => (F y).elim (call y) pure) = look (merge W F) x := by
  unfold look merge
  rcases W x with _ | v
  · simp only [Option.elim]; exact Common.via_call _ _
  · rfl
/-- Code read through the writes and served by the host of set points reads the merged table. -/
theorem serve_upW (new : Bool) (W : Tb) (p : P β) (F : Bytes → Option Out) :
    (upW W p).serve (overlay new) F = (·, F) <$> p.via (R := fun _ => Out) (look (merge W F)) := by
  rw [upW, serve_up, via_via]
  exact congrArg _ (congrArg (Prog.via · p) (funext (look_via W F)))
theorem merge_empty (W : Tb) : merge W (fun _ => none) = W := funext fun x => by unfold merge; rcases W x <;> rfl
theorem merge_write (x : Bytes) (v : Out) (W F : Tb) : merge (write x v W) F = write x v (merge W F) := funext fun z => by
  unfold merge write; split
  · by_cases c : z = x
    · subst c; simp
    · simp [update_of_ne c]
  · rfl
theorem merge_set (z : Bytes) (v : Out) (W F : Tb) :
    merge (update W z none) (update F z (some v)) = update (merge W F) z (some v) := funext fun y => by
  unfold merge; by_cases c : y = z
  · subst c; simp
  · simp [update_of_ne c]

/-! ## The player -/
def openingE (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (st : State S) (W : Tb) (t : Vec 8 Fq) :
    Pl Pair (Option S.X × State S × Tb) :=
  (upW W (digest call (PK.of a t) msg)).bind fun mu => .ask (.set (S.nonce.map (pointOf S a g o mu))) fun z =>
    (upW (update W z.1 none) (call z.1)).bind fun out => (upW (update W z.1 none) (call (take 64 out))).bind fun c =>
      .ret (some (S.form (image a.2 (rotP g z.2))),
        { st with sessions := update st.sessions k (some ⟨mu, sampleInBall c, z.2.1, g⟩) }, update W z.1 none)
def stepD : (x : Env.Move S.X S.Off) → State S × Tb → Pl Pair (x.Reply × State S × Tb)
  | .core (.open k msg g o), (st, W) => match st.t, st.sessions k with
    | some t, none => if k < S.cap then openingE S a k msg g o st W t else .ret (none, st, W)
    | _, _ => .ret (none, st, W)
  | .core m, (st, W) => (fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a m st)
  | .program x v, (st, W) => .ret ((), st, write x v W)
def last (out : α) (u : State S × Tb) : Pl Pair Bool :=
  (fun b : Prop => decide b) <$> upW u.2 (fin out u.1.t (Env.digests u.1.sessions))
def rest (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (u : State S × Tb) : Pl Pair Bool :=
  (p.serve (stepD S a) u).bind fun r => last S fin r.1 r.2
def player (𝒜 : Env.Adversary S α) : Pl Pair Bool :=
  .draw (unif (Rho × Mat)) fun a => .draw S.share fun s => rest S a fin (𝒜 a) (⟨s, none, 0, fun _ => none⟩, fun _ => none)

/-! ## The relay -/
/-- The relay that makes the player of the framed adversary. -/
def relay : Relay (Q := Frame (Env.Move S.X S.Off) α) (Frame.Reply Env.Move.Reply (Rho × Mat))
    (Reprogram.Call.Reply (X := Bytes) (S := Pair) Out) where
  σ := (Rho × Mat) × State S × Tb
  Z := Empty
  V _ := Unit
  ν e := e.elim
  start := ((0, 0), ⟨0, none, 0, fun _ => none⟩, fun _ => none)
  answer
    | .start, _ => lift (.draw (unif (Rho × Mat)) fun a => .draw S.share fun s =>
        .ret (a, a, ⟨s, none, 0, fun _ => none⟩, fun _ => none))
    | .call x, u => lift ((fun r => (r.1, u.1, r.2)) <$> stepD S u.1 x u.2)
    | .finish out, u => lift ((·, u) <$> last S fin out u.2)
theorem go_framing (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (u : State S × Tb) (T) :
    (relay S fin).go (framing p) (a, u) T = rest S a fin p u := by
  induction p generalizing u with
  | ret out =>
    exact (down_lift_bind _ ((·, (a, u)) <$> last S fin out u) T _).trans ((Law.map_bind ..).trans (bind_ret _))
  | draw p k ih => exact congrArg _ (funext fun b => ih b u)
  | ask x k ih =>
    refine (down_lift_bind _ ((fun r => (r.1, a, r.2)) <$> stepD S a x u) T _).trans ((Law.map_bind ..).trans ?_)
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc (stepD S a x u) _ _).symm
theorem run_relay (𝒜 : Env.Adversary S α) : (relay S fin).run (framed 𝒜) = player S fin 𝒜 := by
  rw [Relay.run_eq]
  exact congrArg _ (funext fun a => congrArg _ (funext fun s => go_framing S a fin (𝒜 a) _ _))

/-! ## Counts -/
theorem own_callE {x : Env.Move S.X S.Off} (hx : isHash x = false) {k : x.Reply → Prog (Env.Move S.X S.Off) Env.Move.Reply α}
    {u : State S × Tb} {n : ℕ} (h : Law.Spends isAsk (stepD S a x u) n fun r m => Law.Own (Frame.mark isHash)
      (Sum.elim isAsk fun _ => false) (relay S fin).answer (framing (k r.1)) (a, r.2) m) :
    Law.Own (Frame.mark isHash) (Sum.elim isAsk fun _ => false) (relay S fin).answer (framing (.ask x k)) (a, u) n := by
  show (if isHash x = true then _ else _)
  rw [if_neg (by simp [hx])]
  exact spends_lift (Law.spends_map.2 h)
theorem upW_ret (W : Tb) (b : β) : upW W (.ret b : P β) = .ret b := rfl
theorem own_framing {w : ℕ} (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α)
    (hp : Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) p) (u : State S × Tb) :
    Law.Own (Frame.mark isHash) (Sum.elim isAsk fun _ => false) (relay S fin).answer (framing p) (a, u)
      (4 * free S u.1 + w) := by
  induction p generalizing u with
  | ret out =>
    show Law.Spends _ (lift ((·, (a, u)) <$> last S fin out u)) _ _
    refine spends_lift (Law.spends_map.2 (Law.spends_map.2 ?_))
    exact Law.spends_of_calls (calls_upW u.2 (calls_law (hp _ _))) (by omega) fun _ _ _ => True.intro
  | draw p k ih => exact fun b _ => ih b (hp b) u
  | ask x k ih =>
    have ih' r u := ih r (hp r) u
    obtain ⟨st, W⟩ := u
    cases x with
    | program x v => exact own_callE S a fin rfl (ih' () (st, write x v W))
    | core m =>
    cases m with
    | hash y => exact fun r => ih' r (st, W)
    | key r o =>
      obtain ⟨z, st', e, hs⟩ := step_key S a r o st
      refine own_callE S a fin rfl ?_
      show Law.Spends _ ((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a (ShortLived.Move.key r o) st)) _ _
      rw [e, upW_ret, ← free_congr S hs]
      exact ih' _ _
    | answer j =>
      obtain ⟨z, e⟩ := step_answer S a j st
      refine own_callE S a fin rfl ?_
      show Law.Spends _ ((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a (ShortLived.Move.answer j) st)) _ _
      rw [e, upW_ret]
      exact ih' _ _
    | «open» j msg g o =>
      refine own_callE S a fin rfl ?_
      simp only [stepD]
      split
      · rename_i t ht hs
        split
        · rename_i hk
          have f := fun e => free_open S hk hs e
          have pos : 1 ≤ free S st := by have := f ⟨[], 0, 0, 0⟩; omega
          unfold openingE
          refine Law.spends_bind.2 (Law.spends_of_calls (k := 2) (calls_upW W (calls_digest _ msg)) (by omega) fun mu m hm => ?_)
          refine ⟨Nat.zero_le _, fun z => ?_⟩
          show Law.Spends _ _ (m - 0) _
          rw [Nat.sub_zero]
          refine Law.spends_bind.2 (Law.spends_of_calls (k := 1) (calls_upW _ (calls_call _)) (by omega)
            fun out m' hm' => ?_)
          refine Law.spends_bind.2 (Law.spends_of_calls (k := 1) (calls_upW _ (calls_call _)) (by omega) fun c m'' hm'' => ?_)
          refine (ih' _ _).mono ?_
          have := f ⟨mu, sampleInBall c, z.2.1, g⟩
          dsimp only
          omega
        · exact ih' _ _
      · exact ih' _ _

theorem plain_upW_call (W : Tb) (y : Bytes) :
    Law.Plain (Sum.elim isAsk fun _ => true) (lift (G := Reprogram.Call Bytes Pair)
      (RG := Reprogram.Call.Reply (X := Bytes) (S := Pair) Out) (upW W (call y))) 1 := by
  show Law.Plain _ (lift (up ((call y : P Out).via (look W)))) 1
  rw [Common.via_call]
  unfold look; rcases W y with _ | v
  · exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  · trivial
theorem fits {w : ℕ} (𝒜 : Env.Adversary S α)
    (hw : ∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) :
    (relay S fin).Fits (Frame.mark isHash) isAsk isAsk (framed 𝒜) 1 (4 * S.cap + w + 4) := by
  refine fits_of_own _ (fun x u hx => ?_) fun a _ s _ => ?_
  · rcases x with _ | ((y | _ | _ | _) | _) | _ <;> try cases hx
    refine ⟨lift (upW u.2.2 (call y)), plain_upW_call u.2.2 y, ?_⟩
    obtain ⟨a', st, W⟩ := u
    show lift ((fun r => (r.1, a', r.2)) <$> ((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a' (.hash y) st))) = _
    simp only [ShortLived.step, upW, up, lift, Common.via_map, Functor.map_map]
    rfl
  · refine (own_framing S a fin (𝒜 a) (hw a) _).mono ?_
    have := free_le S ⟨s, none, 0, fun _ => none⟩
    dsimp only
    omega

/-! ## Masses -/
theorem few_rest (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (u : State S × Tb) {m : ℕ} (hm : free S u.1 ≤ m) :
    Few (top S a.2) (rest S a fin p u) m := by
  induction p generalizing u m with
  | ret out => exact few_upW _ (leaves_true _) fun _ _ => trivial
  | draw p k ih => exact fun b _ => ih b u hm
  | ask x k ih =>
    show Few _ (((stepD S a x u).bind _).bind _) m
    rw [Law.bind_assoc]
    obtain ⟨st, W⟩ := u
    have hm' : free S st ≤ m := hm
    cases x with
    | program x v => exact ih () (st, write x v W) hm
    | core m' =>
    cases m' with
    | hash y =>
      show Few _ ((((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a (.hash y) st))).bind _) m
      rw [Law.map_bind]
      exact few_upW W (E := fun r => r.2 = st) (ShortLived.Steps.leaves_map _ fun _ => rfl) fun r hr => by
        rw [hr]; exact ih _ _ hm
    | key r o =>
      obtain ⟨z, st', e, hs⟩ := step_key S a r o st
      show Few _ ((((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a (ShortLived.Move.key r o) st))).bind _) m
      rw [e, upW_ret]
      exact ih _ _ ((free_congr S hs).trans_le hm)
    | answer j =>
      obtain ⟨z, e⟩ := step_answer S a j st
      show Few _ ((((fun r => (r.1, r.2, W)) <$> upW W (ShortLived.step S a (ShortLived.Move.answer j) st))).bind _) m
      rw [e, upW_ret]
      exact ih _ _ hm
    | «open» j msg g o =>
      simp only [stepD]
      split
      · rename_i t ht hs
        split
        · rename_i hk
          have f := fun e => free_open S hk hs e
          unfold openingE
          rw [Law.bind_assoc]
          refine few_upW _ (leaves_true _) fun mu _ => ⟨by have := f ⟨[], 0, 0, 0⟩; omega, mass_point S a g o mu, fun z => ?_⟩
          dsimp only
          rw [Law.bind_assoc]
          refine few_upW _ (leaves_true _) fun out _ => ?_
          rw [Law.bind_assoc]
          refine few_upW _ (leaves_true _) fun c _ => ih _ _ ?_
          have := f ⟨mu, sampleInBall c, z.2.1, g⟩
          dsimp only
          omega
        · exact ih _ _ hm
      · exact ih _ _ hm
theorem calls_set (𝒜 : Env.Adversary S α) : Law.Calls isSet (player S fin 𝒜) S.cap :=
  fun a _ _ _ => (few_rest S a fin (𝒜 a) _ (free_le S _)).calls
theorem masses_le {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) (𝒜 : Env.Adversary S α) :
    Reprogram.masses (player S fin 𝒜) (fun _ => none) ≤ .ofReal (S.cap * μ) := by
  have one (a : Rho × Mat) : mean S.share (fun s => Reprogram.masses (rest S a fin (𝒜 a) (⟨s, none, 0, fun _ => none⟩, fun _ => none))
      fun _ => none) ≤ S.cap * top S a.2 :=
    mean_le _ fun s _ => Reprogram.massesLe _ _ _ _ _ _ _ _ (few_rest S a fin (𝒜 a) _ (free_le S _)).sets
  refine (mean_mono (unif (Rho × Mat)) fun a _ => one a).trans ?_
  rw [mean_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mean_unif_prod]
  exact mul_le_mul_right (mean_le _ fun _ _ => fit.mass) _

/-! ## The two worlds -/
theorem serve_openingE (new : Bool) (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : S.Off) (st : State S) (W : Tb) (t : Vec 8 Fq)
    (F : Tb) : (openingE S a k msg g o st W t).serve (overlay new) F =
      (digest (look (merge W F)) (PK.of a t) msg).bind fun mu => .draw (S.nonce.map (pointOf S a g o mu)) fun z =>
        .draw (unif Out) fun v =>
          (look (merge (update W z.1 none) (if new then update F z.1 (some v) else F)) z.1).bind fun out =>
            (look (merge (update W z.1 none) (if new then update F z.1 (some v) else F)) (take 64 out)).bind fun c =>
              .ret ((some (S.form (image a.2 (rotP g z.2))),
                ({ st with sessions := update st.sessions k (some ⟨mu, sampleInBall c, z.2.1, g⟩) } : State S),
                update W z.1 none), if new then update F z.1 (some v) else F) := by
  unfold openingE
  rw [Law.serve_bind, serve_upW, Law.map_bind, Common.via_digest]
  refine congrArg _ (funext fun mu => ?_)
  simp only [serve_set]
  refine congrArg _ (funext fun z => congrArg _ (funext fun v => ?_))
  rw [Law.serve_bind, serve_upW, Law.map_bind, Common.via_call]
  refine congrArg _ (funext fun out => ?_)
  rw [Law.serve_bind, serve_upW, Law.map_bind, Common.via_call]
  rfl
theorem via_step (h : Bytes → Prg Out) (m : ShortLived.Move S.X S.Off) (st : State S) (hm : ∀ k msg g o, m ≠ .open k msg g o) :
    (ShortLived.step S a m st).via (R := fun _ => Out) h = Many.stepWith S h a m st := by
  cases m with
  | hash y => simp only [ShortLived.step, Many.stepWith, Common.via_map, Common.via_call]
  | key r o => cases st.t <;> rfl
  | answer k => rfl
  | «open» k msg g o => exact (hm k msg g o rfl).elim
set_option maxRecDepth 20000 in
/-- Where nothing is set, the player's host follows the clearing signer. -/
theorem step_falseE (x : Env.Move S.X S.Off) (u : State S × Tb) (T) :
    lazyT H (Law.nest (stepD S a) (overlay false) x (u, fun _ => none)) T =
      lazyT H ((fun r => (r.1, (r.2.1, r.2.2), fun _ => none)) <$> clearStep S a x u) T := by
  obtain ⟨st, W⟩ := u
  cases x with
  | program x v => rfl
  | core m =>
  cases m with
  | hash y =>
    unfold Law.nest
    show lazyT H (_ <$> ((_ <$> upW W (ShortLived.step S a (.hash y) st)).serve (overlay false) _)) T = _
    rw [Common.serve_map, serve_upW, merge_empty]
    simp only [clearStep, Env.step, Functor.map_map]
    rw [via_step S a (look W) (.hash y) st (by simp)]
  | key r o =>
    obtain ⟨z, st', e, -⟩ := step_key S a r o st
    unfold Law.nest
    show lazyT H (_ <$> ((_ <$> upW W (ShortLived.step S a (.key r o) st)).serve (overlay false) _)) T = _
    have e' : Many.stepWith S (look W) a (.key r o) st = Prog.ret (z, st') :=
      (via_step S a (look W) (.key r o) st (by simp)).symm.trans (by rw [e]; rfl)
    simp only [clearStep, Env.step, e', e, upW_ret]
    rfl
  | answer j =>
    obtain ⟨z, e⟩ := step_answer S a j st
    unfold Law.nest
    show lazyT H (_ <$> ((_ <$> upW W (ShortLived.step S a (.answer j) st)).serve (overlay false) _)) T = _
    have e' : Many.stepWith S (look W) a (.answer j) st = Prog.ret (z, st) :=
      (via_step S a (look W) (.answer j) st (by simp)).symm.trans (by rw [e]; rfl)
    simp only [clearStep, Env.step, e', e, upW_ret]
    rfl
  | «open» j msg g o =>
    unfold Law.nest
    rcases ht : st.t with _ | t <;> rcases hs : st.sessions j with _ | e <;> simp only [stepD, clearStep, ht, hs] <;> try rfl
    by_cases hk : j < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    rw [serve_openingE]
    simp only [merge_empty, Bool.false_eq_true, if_false, lazyT_map, lazyT_bind, lazyT_pbind, lazyT_pdraw, lazyT_pret,
      lazyT_sample, lazyT_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.pure_map, challengeOf,
      PMF.bind_const, Function.comp_def]
    rw [PMF.bind_comm]
    simp only [pointOf, ht]

/-- The table of `setGameE` that a state of the player stands for. -/
def psi (t : (State S × Tb) × Tb) : Setting S := ⟨t.1.1, merge t.1.2 t.2⟩
set_option maxRecDepth 20000 in
/-- Where each drawn point gets a new value, the signer of `setGameE` follows the player's host. -/
theorem step_trueE (x : Env.Move S.X S.Off) (t : (State S × Tb) × Tb) (T) :
    lazyT H (setStepE S a x (psi S t)) T = lazyT H ((fun r => (r.1, psi S r.2)) <$> Law.nest (stepD S a) (overlay true) x t) T := by
  obtain ⟨⟨st, W⟩, F⟩ := t
  cases x with
  | program x v =>
    show lazyT H (pure ((), (⟨st, write x v (merge W F)⟩ : Setting S))) T = lazyT H (pure ((), (⟨st, merge (write x v W) F⟩ : Setting S))) T
    rw [merge_write]
  | core m =>
  cases m with
  | hash y =>
    unfold Law.nest
    show _ = lazyT H (_ <$> (_ <$> ((_ <$> upW W (ShortLived.step S a (.hash y) st)).serve (overlay true) F))) T
    rw [Common.serve_map, serve_upW, via_step S a _ (.hash y) st (by simp)]
    simp only [setStepE, setStep, psi, Many.stepWith, Functor.map_map]
  | key r o =>
    obtain ⟨z, st', e, -⟩ := step_key S a r o st
    unfold Law.nest
    show _ = lazyT H (_ <$> (_ <$> ((_ <$> upW W (ShortLived.step S a (.key r o) st)).serve (overlay true) F))) T
    simp only [setStepE, setStep, psi, e, upW_ret]
    rfl
  | answer j =>
    obtain ⟨z, e⟩ := step_answer S a j st
    unfold Law.nest
    show _ = lazyT H (_ <$> (_ <$> ((_ <$> upW W (ShortLived.step S a (.answer j) st)).serve (overlay true) F))) T
    simp only [setStepE, setStep, psi, e, upW_ret]
    rfl
  | «open» j msg g o =>
    unfold Law.nest
    rcases ht : st.t with _ | t <;> rcases hs : st.sessions j with _ | e <;> simp only [stepD, setStepE, setStep, psi, ht, hs] <;> try rfl
    by_cases hk : j < S.cap <;> simp only [hk, if_true, if_false] <;> try rfl
    rw [serve_openingE]
    simp only [if_true, merge_set, lazyT_map, lazyT_bind, lazyT_pbind, lazyT_pdraw, lazyT_pret, lazyT_sample, lazyT_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.pure_map, Function.comp_def, lazyT_look_point]
    rw [PMF.bind_comm]
    simp only [pointOf, ht]

/-! ## The games of both worlds -/
/-- The last step, served by the host of set points. -/
theorem serve_last (new : Bool) (out : α) (u : State S × Tb) (F : Tb) :
    Prod.fst <$> (last S fin out u).serve (overlay new) F =
      (fun b : Prop => decide b) <$> (fin out u.1.t (Env.digests u.1.sessions)).via (R := fun _ => Out) (look (merge u.2 F)) := by
  unfold last
  rw [Common.serve_map, serve_upW, Functor.map_map, Functor.map_map]
theorem law_restF (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (u : State S × Tb) (T) :
    lazy H (Prod.fst <$> (rest S a fin p u).serve (overlay false) fun _ => none) T =
      lazy H ((fun b : Prop => decide b) <$> (p.serve (clearStep S a) u >>= fun r =>
        (fin r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2))) T := by
  have split : (p.serve (stepD S a) u).serve (overlay false) (fun _ => none) =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (Law.nest (stepD S a) (overlay false)) (u, fun _ => none) := by
    rw [Law.serve_serve, Functor.map_map]
    exact (id_map _).symm
  unfold rest
  rw [Law.serve_bind, split, Law.map_bind, ← bind_eq, _root_.map_bind, _root_.map_bind, lazy_bind, lazy_bind,
    follows _ (clearStep S a) (fun u => (u, fun _ => none)) (step_falseE S a) p u, lazyT_map, PMF.bind_map]
  refine congrArg _ (funext fun r => congrArg (lazy H · r.2) ?_)
  show Prod.fst <$> (last S fin r.1.1 r.1.2).serve (overlay false) (fun _ => none) = _
  rw [serve_last, merge_empty]
theorem law_restT (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (u : State S × Tb) (F : Tb) (T) :
    lazy H (Prod.fst <$> (rest S a fin p u).serve (overlay true) F) T =
      lazy H ((fun b : Prop => decide b) <$> (p.serve (setStepE S a) (psi S (u, F)) >>= fun r =>
        (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table))) T := by
  have split : (p.serve (stepD S a) u).serve (overlay true) F =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (Law.nest (stepD S a) (overlay true)) (u, F) := by
    rw [Law.serve_serve, Functor.map_map]
    exact (id_map _).symm
  unfold rest
  rw [Law.serve_bind, split, Law.map_bind, ← bind_eq, _root_.map_bind, _root_.map_bind, lazy_bind, lazy_bind,
    follows (setStepE S a) _ (psi S) (step_trueE S a) p (u, F), lazyT_map, PMF.bind_map]
  refine congrArg _ (funext fun r => congrArg (lazy H · r.2) ?_)
  show Prod.fst <$> (last S fin r.1.1 r.1.2.1).serve (overlay true) r.1.2.2 = _
  rw [serve_last]
  rfl
theorem chance_falseE (𝒜 : Env.Adversary S α) : Reprogram.chance false (player S fin 𝒜) = Pr (clearGame S fin 𝒜) :=
  chance_eq (two_draws false _ _ _ _ fun a _ => law_restF S a fin (𝒜 a) _ _)
theorem chance_trueE (𝒜 : Env.Adversary S α) : Reprogram.chance true (player S fin 𝒜) = Pr (setGameE S fin 𝒜) :=
  chance_eq (two_draws true _ _ _ _ fun a _ => by
    rw [law_restT S a fin (𝒜 a) _ _]
    rfl)
end ShortLived.Env.SetsE

namespace ShortLived.Env.Steps
open Common ShortLived
theorem setsRule : SetsRule := fun S _ _ _ fit α fin 𝒜 _ _ hw h => by
  have g := h _ _ _ (SetsE.relay S fin) (by convert SetsE.fits S fin 𝒜 hw <;> rename_i x <;> cases x <;> rfl)
    (by rw [SetsE.run_relay]; convert SetsE.calls_set S fin 𝒜; rename_i x; cases x <;> rfl)
    (by rw [SetsE.run_relay]; exact SetsE.masses_le S fin fit 𝒜)
  rw [SetsE.run_relay, Reprogram.gap, SetsE.chance_falseE, SetsE.chance_trueE] at g
  linarith [le_abs_self (Pr (clearGame S fin 𝒜) - Pr (setGameE S fin 𝒜))]
end ShortLived.Env.Steps
