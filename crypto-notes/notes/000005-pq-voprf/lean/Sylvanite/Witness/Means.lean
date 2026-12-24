import Sylvanite.Solution.Live
import Sylvanite.Solution.Keccak
import Sylvanite.Solution.Traces
import Sylvanite.Solution.Clients
import Sylvanite.Solution.Tokens
import Sylvanite.Solution.Hardening
import Sylvanite.Solution.Simulation
/-!
The values of the means in the claims. A claim plays translated code under each hash function or permutation and averages
the result. The average over functions is a lower integral, which says too little of an integrand that is not measurable. The
theorems on the code of a suite state that the average is the probability in one game of the specification, with a lazily
sampled oracle, a quantum oracle or a random permutation; two of them bound the integrand at every point instead.
`Models.crowd_mean` does this for target clients, and the claims on hardening state it themselves (`Setting.Same`) for all
but the games of the last two theorems.
-/
open ENNReal Aeneas.Std sylvanite_core
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Means
open Final Final.Model Final.Scheme Quantum Bridge Impl Impl.Code

/-! ### Over functions, for any scheme -/

theorem mean_const {Q R} [∀ q, Fintype (R q)] [∀ q : Q, Nonempty (R q)] (c) : mean (R := R) (fun _ => c) = c := by
  simp [mean]

section
variable {L : Type} {T : _ → Scheme Final.Bytes (RB Final.Bytes Block) L} {S} (ρ : ∀ O, Nonempty ((T O).Refines S O)) (good)
include ρ

/-- Each of the six games is a mean, and together they are the games with a random oracle, classical or quantum. -/
theorem oracle_play : playMean T good = S.play good Rom := by
  show (⟨fun _ => mean _, fun _ _ => mean _, fun _ _ _ => mean _, fun _ _ => mean _, fun _ _ => mean _, fun _ => mean _⟩ : Play ..) = _
  exact playMean_eq ρ good
theorem quantum_play (W) : qplayMean T good W = S.play good (Qrom W) := by
  show (⟨fun _ => mean _, fun _ _ => mean _, fun _ _ _ => mean _, fun _ _ => mean _, fun _ _ => mean _, fun _ => mean _⟩ : Play ..) = _
  exact qplayMean_eq ρ good W
end

/-! ### Over a permutation, for any sponge and scheme -/
section
variable {M R C L : Type} (Z : Sponge M R C) [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  (S : Scheme M (fun _ => R) L)

/-- The six games are those of the random-permutation model. -/
theorem sponge_play (good) : Z.play (fun _ => S) good = S.play good Z.rpm := by
  show (⟨fun _ => Sponge.mean _, fun _ _ => Sponge.mean _, fun _ _ _ => Sponge.mean _, fun _ _ => Sponge.mean _,
    fun _ _ => Sponge.mean _, fun _ => Sponge.mean _⟩ : Play ..) = _
  exact Z.play_eq fun _ => rfl

/-- A program whose calls of the permutation are answered by `fix π` and whose hash calls by the sponge over `π` runs, on average,
as in that model. -/
theorem fix_mean {α} (c : Z.rpm.Prog α) (a) : Sponge.mean (fun π => (Sponge.fix π c).eval (Z.hash π) a) = Z.rpm.run c a := by
  have e : ∀ π, (Sponge.fix π c).eval (Z.hash π) = c.eval (Z.world π) := fun π =>
    Comp.eval_subst_of _ _ _ (by rintro (_ | _) <;> rfl) c
  rw [show Z.rpm.run c = _ from Z.model_run _ c, PMF.bind_apply]
  simp only [e]; rfl

/-- The failures of honest runs and of Blind are probabilities in that model. -/
theorem sponge_fails (ok A B) : Z.honestFails (fun _ => S) ok A = Z.rpm.run (S.honestIn (M := Z.rpm) ok A) false ∧
    Z.blindFails (fun _ => S) ok B = Z.rpm.run (S.blindsIn (M := Z.rpm) ok B) false := by
  have fh : ∀ π {γ} (c : Comp M (fun _ => R) γ), Sponge.fix π (hon (M := Z.rpm) c) = c := fun π _ c =>
    (Comp.subst_subst ..).trans (Comp.subst_ask_id c)
  refine ⟨.trans (congrArg Sponge.mean (funext fun π => congrArg (Comp.eval _ · false) (Eq.symm ?_))) (fix_mean Z _ _),
    .trans (congrArg Sponge.mean (funext fun π => congrArg (Comp.eval _ · false) (Eq.symm ?_))) (fix_mean Z _ _)⟩
  · refine (Comp.subst_bind ..).trans (congrArg₂ _ rfl (funext fun seed => ?_))
    refine (Comp.subst_bind ..).trans (congrArg₂ _ (fh π _) (funext ?_))
    rintro ⟨_, _ | ⟨sk, pk⟩⟩
    · rfl
    · exact (Comp.subst_bind ..).trans (congrArg _ (funext fun _ => fh π _))
  · exact (Comp.subst_bind ..).trans (congrArg _ (funext fun _ => fh π _))
end

/-! ### The code of a suite, by claim -/

variable (s : SuiteId)

theorem refines : ∀ O h, @ApiRefines O h s.rust.id s.D.spec := fun O h => @SuiteId.code O h s _

/-- `omu`, `prf`, `priv`, `ver`, `time` and their quantum forms. -/
theorem games_mean (twice h) : let S := s.row
    S.game twice h = S.spec.play S.D.good Rom ∧ ∀ W, S.qgame twice h W = S.spec.play S.D.good (Qrom W) :=
  ⟨oracle_play (fun O => refines s O (h O) twice) _, quantum_play (fun O => refines s O (h O) twice) _⟩

/-- `traced` and `ind`. -/
theorem traced_mean [Leak.Dict] {cx} (e : s.row.Loads cx) (m) :
    let S := s.row; let T := S.D.specL.addLeak (completeIn cx S.P S.lo S.hi (2 ^ 20) m)
    tracedPlay S.D cx m = T.play S.D.good Rom ∧ ∀ W, qtracedPlay S.D cx W m = T.play S.D.good (Qrom W) :=
  ⟨oracle_play (s.tracedRefines e m) _, quantum_play (s.tracedRefines e m) _⟩

/-- `perm`, without traces and with them. -/
theorem perm_mean : let S := s.row
    (∀ twice, permPlay S.D S.rust.id twice = S.spec.play S.D.good Rpm) ∧
    (∀ twice ok A B,
      Shake.sponge.honestFails (fun π => S.api twice (.perm π)) ok A = Rpm.run (S.spec.honestIn ok A) false ∧
      Shake.sponge.blindFails (fun π => S.api twice (.perm π)) ok B = Rpm.run (S.spec.blindsIn ok B) false) ∧
    ∀ cx, S.Loads cx → ∀ o, tracedPermPlay S.D cx.s.id o =
      (S.D.specL.addLeak (completeP cx S.P S.lo S.hi (2 ^ 20) o)).play S.D.good Rpm := by
  have r := fun twice (π : Equiv.Perm Shake.State) => (refines s _ (Hashing.perm π) twice).some
  refine ⟨fun twice => Shake.sponge.play_eq fun π => (r twice π).play (Shake.sponge.under_fixed π) _, fun twice ok A B => ?_,
    fun cx e o => Shake.sponge.play_eq fun π =>
      (perm_refines o (@SuiteId.modes .sponge s _ e) π).some.play (Shake.sponge.under_fixed π) _⟩
  have ⟨a, b⟩ := sponge_fails Shake.sponge s.row.spec ok A B
  exact ⟨.trans (congrArg Sponge.mean (funext fun π => congrArg (· false) ((r twice π).honest ok _))) a,
    .trans (congrArg Sponge.mean (funext fun π => congrArg (· false) ((r twice π).blinds ok _))) b⟩

/-- `live`. -/
theorem live_mean (twice) (h : ∀ O, Hashing O) (ok) : let S := s.row
    (∀ A, (mean fun O => ((S.api twice (h O)).honest ok A).eval O false) = Rom.run (hon (S.D.spec.honest ok A)) false) ∧
    (∀ A, (mean fun O => ((S.api twice (h O)).blinds ok A).eval O false) = Rom.run (hon (S.D.spec.blinds ok A)) false) ∧
    ∀ W, (∀ A : _ → _ → (Qrom W).Prog _, mean (fun O => (qfixed O W).run ((S.api twice (h O)).honestIn (M := qfixed O W) ok A) false) =
        (Qrom W).run (S.D.spec.honestIn ok A) false) ∧
      ∀ A : (Qrom W).Prog _, mean (fun O => (qfixed O W).run ((S.api twice (h O)).blindsIn (M := qfixed O W) ok A) false) =
        (Qrom W).run (S.D.spec.blindsIn ok A) false := by
  refine ⟨fun A => ?_, fun A => ?_, fun W => ⟨qhonest_mean (refines s) twice h ok, qblinds_mean (refines s) twice h ok⟩⟩
  · exact .trans (mean_congr fun O => congrArg (· false) ((s.apiSecure.1 twice O (h O)).2.2.1 ok A)) (lintegral_rom (s.D.spec.honest ok A))
  · exact .trans (mean_congr fun O => congrArg (· false) ((s.apiSecure.1 twice O (h O)).2.2.2 ok A)) (lintegral_rom (s.D.spec.blinds ok A))

/-- `uc`. -/
theorem uc_mean (twice h free lim) (E : Uc.Env Rom free (Option Bool) Bool) :
    ucReal s.row.D s.row.rust.id twice h lim E = Uc.real s.row.spec lim E true :=
  Uc.real_family Slices.rom (fun O => (refines s O (h O) twice).some) lim E true

variable {M : Model Final.Bytes (RB Final.Bytes Block)} (X : M.Slices) (h : ∀ O, Hashing O)

open Ind.Shipped in
/-- `client`, in every model that is a mean over functions; `via` turns the adversary into one against the clients. -/
theorem client_mean {g : Config} (hc : g.code = s.row.rust.id) (o : g.Ok) {sh} (e : scheme.shape s.row.rust.id = .ok (some sh)) (shows A) :
    game (sliced X) (fun O => letI := h O; Impl.Scheme.plain) g shows A =
      s.row.spec.withClients ⊤ (via s.row.D.lazySpec.shorten M _ g shows sh A) true := by
  show mean _ = _
  exact (Ind.Shipped.games s.shippedPoints (Z := sliced X) h X.fixed hc o e shows A).trans (sliced_mean X _ _)

section
open Tok Tok.Engine Tok.Whole Tok.Served Tok.Ind Tok.Desk Impl.Tok Impl.Tok.Served
variable (v : s.row.verifiable) (k : Kind)
include v

/-- `tok`: the clients and the servers. -/
theorem tok_mean : let S := s.row; let id := S.rust.id
    (∀ ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits) slack, 3000 + 2 * slack ≤ l.skew → ∀ b A,
      mean (fun O => letI := h O; hosted (M := X.slice O) l slack Impl.Scheme.plain id own k b A true) =
        freePlay S.spec M (realTokens k ⊤ b (armed MacRom.roMac own l (fronted slack id MacRom.roMac S.D.lazySpec.shorten k A)))) ∧
    ∀ twice home (A : M.Adv _ _ Unit) W, mean (fun O => letI := h O
        Pr (Served.ledger (M := X.slice O) (withTables Impl.Scheme.plain) (holdPlain id twice S.D.spec).left k .tables home A) W) =
      S.spec.real (won S.spec k home (naming (relayed k .tables A)) W) true :=
  ⟨fun ι _ _ own l slack hs b A => (s.host v).2 M X h ι own l slack hs k b A, fun twice => s.on v M X twice h k⟩

/-- `tok`: honest visits. Under each hash function their failure is at most that of one program `c` plus a constant, and the sum is
within the bound when `c` runs with a random oracle. -/
theorem visits_bound (twice how scene) (hl : Restart.last how = [])
    (ag : ∀ O ref, Entry.WF ⟨s.kind.value, ref, 0, 1⟩ → letI := Hashing.oracle O; Visit.Agree (scene ref) s.kind ref) :
    ∃ (c : Comp Final.Bytes (RB Final.Bytes Block) Bool) (δ : ℝ≥0∞),
      (∀ O, (letI := Hashing.oracle O; trial s.row.D s.row.rust.id s.kind twice how scene false) ≤ c.eval O false + δ) ∧
      Rom.run (hon c) false + δ ≤ 1 / 2 ^ (s.row.blindBits - 1) := by
  have f := s.visitFit v (s.tokFits v)
  have ⟨_, sum, live⟩ := s.visitTerms v
  have lv := live twice _ (Visit.chooser_cost (D := s.D) (k := s.kind) (s.lazy_costs _).keyGen scene)
  rw [f.rf.honest_rom] at lv
  refine ⟨_, _, fun O => ?_, (add_le_add lv (Visit.clash_le f.mt.kind)).trans sum⟩
  rw [← f.rf.honest twice]
  exact Visit.trial_le f twice hl ag O

/-- `desk`: the game on engine.rs, and through it desk.rs below 2^63 steps. -/
theorem desk_mean (l : Gate.Limits) (hl : l.skew = 3600) : let S := s.row; let id := S.rust.id
    let value (A : Tok.Ind.Adv M Bool) := freePlay S.spec M (realTokens k ⊤ false (armed MacRom.roMac (fun j => own l (j / 3)) l
      (fronted 300 id MacRom.roMac S.D.lazySpec.shorten k (topped l 300 (fun _ => True) id k A))))
    (∀ A, mean (fun O => letI := h O; playedIn (N := X.slice O) id k l 300 (fun _ => True) A true) = value A) ∧
    ∀ Λ (φ : Feed Λ) d per ok (A : Game M Λ Bool) m, Calls A cost m → m < 2 ^ 63 →
      mean (fun O => letI := h O; deskIn (N := X.slice O) id k φ l d per ok A true) = value (coarse φ l d per ok A) := by
  intro S id value
  have a : ∀ A, mean (fun O => letI := h O; playedIn (N := X.slice O) id k l 300 (fun _ => True) A true) = value A := fun A => by
    rw [mean_congr fun O => congrArg (· true) (@playedIn_eq _ _ _ isHosted _ (h O) _ X.init (X.step O) l 300 _ A)]
    exact (tok_mean s X h v k).1 _ (fun j => own l (j / 3)) l 300 hl.ge false _
  refine ⟨a, fun Λ φ d per ok A m c hm => ?_⟩
  rw [mean_congr fun O => congrArg (· true) (@deskIn_eq _ Desk.plays _ _ _ (h O) _ X.init (X.step O) _ φ l d per ok A _ c hm)]
  exact a _
end

section
open Pw Impl.Pw Impl.Pw.YardPlay Pw.Yard
variable [Pw.Raid.Channel] (Y : Setting) {M : Model Final.Bytes H} (N : M.Slices)

/-- `harden` with Argon2id a random function: the mean over both functions. -/
theorem argon_mean (dear rates) (t : Final.Bytes) (ht : t.length < 2 ^ 20) (g p F O) :
    (∀ A, let c := onGuessingArgon Y dear rates t g p
      RaidPlay.winsBoth N c A = Y.played (guessingOff Y.shapes (ratesV rates) t true g p).stretched ((c F O).clip A) true) ∧
    ∀ A, let c := onForgingArgon Y dear rates t g p
      RaidPlay.winsBoth N c A = Y.played (forgingOff Y.shapes (ratesV rates) t true g p).stretched ((c F O).clip A) true := by
  refine ⟨fun A => ?_, fun A => ?_⟩ <;> show mean _ = _
  exacts [winsBoth_yard Y N dear rates ht (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair true g (g + 1) p ∧ f = none)
      (guessingOff_linear _ _ t true g p) A F O,
    winsBoth_yard Y N dear rates ht (fun _ _ f => ∃ b ∈ f, b.Fair true g g p) (forgingOff_linear _ _ t true g p) A F O]

/-- `harden`: the quota bounds the guesses under each hash function, and the mean of the larger side is stated in the claim. -/
theorem drained_bound (rates) (t : Final.Bytes) (ht : t.length < 2 ^ 20) (n j t₀ t₁ p) (A : Adv Rom (Option Bool) Op Op.Ans Final.Bytes)
    (w : Window (ratesV rates) t₀ t₁) (O) :
    (onDraining Y rates t n j t₀ t₁ p O).play (M := Slices.rom.slice O) A (some true) ≤
      (onGuessing Y rates t (n * allowance (ratesV rates) t₀ t₁ + j) p O).play (M := Slices.rom.slice O) A (some true) :=
  drained_at Y .rom (Pointwise.fixed (Q := Final.Bytes) (R := H)) rates n j t₀ t₁ p A ht w O
end

end Sylvanite.Witness.Means
