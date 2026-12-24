import Graupel.Witness.Misname.Claims
import Graupel.Witness.Release.LockCount
import Graupel.Witness.Release.UnlockedSpec
open Graupel.Proof Common.Hop
/-! # Graupel: with the lock cut, a false report gives a forgery at a true release -/
noncomputable section
namespace Graupel.Unlocked
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Some
open Graupel.Reuse (random_mono fixed_mono Few few_call few_pure few_each few_ite few_elim)
open Graupel.Release (Entry)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {I : Finset Attempt} {msg : Bytes} {lie : Fin P4 → Fin P4}

/-! ## One attempt -/
theorem opens_flat {s : Scene E} (h : s.Formed F T N) (small : #s.S ≤ 4) (zero : s.B = 0)
    (silent : ∀ k j u x, F.prf k (.coins j u .lockNoise x) = fun _ => Live.silent) :
    ∀ j ∈ s.S, Live.decodeString s.S j (∑ i ∈ s.S, s.lockShare F i) = s.unlock F j := fun j hj => by
  refine Sums.decode_encode hj (s.unlock F) fun π inside => ?_
  have none (i) : lockValues (s.p i) s.S s.B s.ct π = 0 := by simp [zero, lockValues, lockProduct, lockDot, ringMul]
  have card : (#s.S : ℝ) ≤ 4 := by exact_mod_cast small
  obtain ⟨D, near, sum⟩ := Sums.smudge_sum (E := E) s.S .lock (2 ^ 11) (fun _ => 0) (fun _ => Live.silent) (r := 0) (e := 0) (R := 0)
    (B := 2 ^ (10 - symbolBits #s.S)) (by simp [EqModOne]) (by simp) (by simp)
    ((sum_added_le ..).trans (by rw [show symbolBits #s.S = 4 from if_pos (by omega)]; norm_num; linarith))
  refine ⟨D, near, ?_⟩
  have pads := congrFun (pads_cancel h .lock ⟨s.view', s.a, s.lockHash F⟩) π
  rw [Finset.sum_apply] at pads ⊢
  simp only [Scene.lockShare, if_pos inside, sum_add_distrib, none, Scene.coins, silent]
  rw [pads, sum, zero_add, Nat.cast_sum]
  exact add_zero _
theorem scene_valid {s : Scene E} {ct} {shares : Party → LockShare × ResponseShare} (h : s.Formed F T N) (k : s.Sound T N C) (small : #s.S ≤ 4)
    (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s) (fits : s.Fits F)
    (pick : offsetOf g s.κ.table.A (digestOf g s.κ.table.pk msg) s.w = some (s.k, ct, s.c))
    (opens : ∀ j ∈ s.S, Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1) = s.unlock F j)
    (sent : ∀ j ∈ s.S, (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j))) :
    Misname.Valid g s.κ.table.pk msg (combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares) := by
  obtain ⟨-, hash, ball⟩ := offsetOf_spec pick
  have sum : ∑ j ∈ s.S, ((shares j).2 - if j ∈ s.S then
      g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = ∑ j ∈ s.S, s.responseShare F j :=
    sum_congr rfl fun j m => by rw [if_pos m, opens j m, sent j m, add_sub_cancel_right]
  have e : combined g s.κ.table.pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares =
      let z := ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k
      ⟨List.ofFn ct, z, hint s.κ.table.pk s.c (highPart s.κ.table.pk.A s.w s.k) z⟩ := by
    delta combined
    dsimp only
    rw [sum, response_four h k small]
  have f := fits
  dsimp only [Scene.Fits] at f
  rw [Misname.Valid, e]
  dsimp only
  refine sure_accepts (sure_verify _ (by dsimp only; with_reducible exact f.1) ?_) (by dsimp only; with_reducible exact f.2.2)
  dsimp only
  rw [← ball, hint_recovers h key (pads_cancel h ..) fits]
  exact hash
variable (F) in
/-- Some attempt is live at all signers after step W2, and its response in the clear meets the verifier's bounds. -/
def Fitting (κ : Keys) (t : Task) (r : Record) (st : Party → State E) : Prop := ∃ a, ∃ y ∈ r.picks a, ∃ kept α view,
  let s : Scene E := ⟨κ, t.signers, fun j => (st j).secrets, kept, α, r.rid, view, 0, a, y.1, y.2.1, y.2.2.2, 0, 0⟩
  (∀ j ∈ t.signers, (kept j).block = s.block ∧ ∃ live, (st j).run 1 = .told t r.rid view live ∧ live a = some (kept j, y.2.2)) ∧ s.Fits F

/-! ## The steps before W3 read nothing of the lock -/
def Early : Oracle → Prop | .lockMatrix .. | .zMask .. => False | _ => True
def Free : Call E → Prop | .prf _ (.coins _ _ .lockNoise _) => False | .oracle z => Early z | _ => True
theorem free_pad (p : Secrets) (S m x) : Only Free (pad (E := E) p S m x) :=
  (only_each fun _ => by split_ifs; exacts [only_call trivial, trivial]).map
theorem free_hash (x) : Only Free (hash (E := E) x) := only_call trivial
theorem free_oracle (z) (h : Early z := by exact trivial) : Only Free (oracle (E := E) z) := only_call h
theorem free_digest (k m) : Only Free (digest (shake (E := E)) k m) := (free_oracle (.H _)).bind fun _ => (free_oracle (.H _)).bind fun _ => trivial
theorem free_pick (A μ w) : Only Free (pickChallenge (E := E) A μ w) ∧ Only Free (pickOffset (E := E) A μ w) := by
  unfold pickChallenge pickOffset
  constructor <;> exact Only.bind (only_each fun _ => free_oracle (.H _)) fun _ =>
    Only.bind (only_each fun _ => Only.map (free_oracle (.H _))) fun _ => trivial
theorem free_commit (p S σ rid a b) : Only Free (commitW (E := E) p S σ rid a b) :=
  (only_call trivial).bind fun _ => (only_call trivial).bind fun _ => (free_pad ..).bind fun _ =>
    (only_call trivial).bind fun _ => (free_oracle _).bind fun _ => trivial
theorem free_value (p S view a k) : Only Free (shareValue (E := E) p S view a k) :=
  (free_hash ..).bind fun _ => (only_call trivial).bind fun _ => (free_pad ..).map
theorem free_gated (p S view o) : Only Free (gated (E := E) p S view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · trivial
  exact Only.map (only_forEach fun _ _ => Only.map (free_oracle _))
theorem free_step (s : State E) (r x) (early : ∀ v, x ≠ .values v) : Only Free (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Only Free a) (h' : Only Free b) :
      Only Free (ite c a b) := by split_ifs <;> assumption
  unfold step
  dsimp only
  split
  all_goals first | exact (early _ rfl).elim | skip
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact free_hash ..
    | with_reducible refine free_oracle _ ?_
    | with_reducible exact free_gated ..
    | with_reducible exact free_commit ..
    | with_reducible exact free_value ..
    | with_reducible exact free_digest ..
    | with_reducible exact (free_pick ..).1
    | split
    | exact trivial
    | exact fun _ => trivial
    | exact only_call trivial
theorem luck_le (honest : ∀ j ∈ t.signers, j ∉ C) : luck F T N C t I msg ≤ (Env.random Oracle.dist).Pr
    (Live.opening (calm F) T N C t I msg >>= fun y => pure (Fitting (calm F) y.1 t y.2.1 y.2.2.state)) := by
  have mean {α : Type} (g : (z : Oracle) → z.Ans) (p : Prog Oracle Oracle.Ans α) (k : α → Prog Oracle Oracle.Ans Prop) :
      fixed g (p >>= k) True = avg (fixed g p) fun a => fixed g (k a) True := by rw [Hop.fixed_bind]; exact PMF.bind_apply ..
  show luck (withPrf F F.prf) T N C t I msg ≤ (Env.random Oracle.dist).Pr (Live.opening (withPrf F (calm F).prf) T N C t I msg >>=
    fun y : Keys × Record × Conf (withPrf F (calm F).prf) T N => pure (Fitting (calm F) y.1 t y.2.1 y.2.2.state))
  rw [luck_eq]
  refine random_mono fun g => ?_
  rw [Live.opening, Live.opening, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun κ _ => ?_
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun _ _ => ?_
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun K _ => ?_
  rw [bind_map_left, bind_map_left, mean, mean, ← firstRounds_carry F F.prf T N C honest, ← firstRounds_carry F (calm F).prf T N C honest]
  refine Builds.serve_twin (fun keys s r x early => (free_step s r x early).via_eq fun y h => ?_) g _ (Builds.early_first ..) _ _ _ _
    ⟨rfl, fun i hi m => ?_, by simp [Like, Dealt.start, sameEvent]⟩ fun r s u ⟨states, _⟩ => ?_
  · rcases y with _ | _ | ⟨_, _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;> first | rfl | exact h.elim
  · simp only [Dealt.start, Log.Corrupt, List.mem_map, mem_toList] at m
    obtain ⟨j, m, e⟩ := m
    cases e
    exact hi m
  by_cases luck : ∃ a, Lucky (withPrf F F.prf) g κ t r s a
  swap; · exact (fixed_zero ((sure_some κ r s).mono fun _ v w => luck (v.1 w))).trans_le zero_le
  refine (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure _) ?_).symm
  obtain ⟨a, y, pick, v', value, kept, α, view, live, -, -, fits⟩ := luck
  obtain ⟨_, st, _⟩ := s; obtain ⟨_, st', _⟩ := u
  obtain rfl : st = st' := states
  refine ⟨a, y, pick, kept, α, view, live, ?_⟩
  simpa only [Scene.Fits, Scene.narrow, Scene.coins, Scene.block, sceneOf, calm] using fits

theorem input_values {p : Secrets} {x v} (e : input p x = some (.values v)) : x = .inr (.values v) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | (_ | _ | _ | _ | _ | _ | _) <;> simp [input] at e
  exacts [by rw [e]]
theorem only_opening : Luck.Tie.Only Early (Live.opening F T N C t I msg) := by
  let Served {β : Type} (p : Player F T N β) := ∀ w, Luck.Tie.Only Early (p.serve (model F T N).answer w)
  have bind {β γ : Type} {p : Player F T N β} {k : β → Player F T N γ} (h : Served p) (h' : ∀ b, Served (k b)) : Served (p >>= k) := fun w => by
    rw [Text.serve_then]; exact (h w).bind fun _ => h' _ _
  have round {run x} (h : ∀ v, x ≠ .inr (.values v) := by exact nofun) {l} : Served (Control.round F T N run x l) :=
    only_round (P := Free) (fun _ => id) (fun s y e => free_step s run y fun v u => h v (input_values (u ▸ e))) l
  have asks {β : Type} {p : Code E β} (h : Only Free p) : Served (asks F T N (p.via (primitives F fun _ => 0))) := fun w => by
    induction p with
    | ret => trivial
    | draw q k ih => exact fun b => ih b (h b)
    | ask x k ih =>
      rcases x with z | _ | _
      exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ih _ (h.2 _), ih _ (h.2 _)]
  have keys : Luck.Tie.Only Early keyGen := fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  suffices all : ∀ pk, Served (firstRounds F T N pk t I msg) from keys.bind fun κ _ _ => (all _ _).bind fun _ => trivial
  intro pk
  unfold firstRounds requested prepare
  refine bind (bind (bind round fun _ => bind round fun _ => bind round fun _ => bind round fun _ _ => trivial) fun _ =>
    bind round fun _ _ => trivial) fun ⟨⟨_, _⟩, _⟩ => bind (asks (only_each fun _ => only_each fun _ => ?_)) fun _ => bind (asks (free_digest ..))
      fun _ => bind (asks (only_each fun _ => ?_)) fun _ => bind round fun _ _ => trivial
  · unfold unmask; dsimp only
    cases (openersIn _).2.1 _; exacts [trivial, (free_oracle _).map]
  · split_ifs
    swap; · trivial
    refine (only_openAll (fun _ _ => free_oracle _) ..).bind fun o => ?_
    cases o; exacts [trivial, (free_pick ..).2.map]

/-! ## The variant -/
def flatten (g : (z : Oracle) → z.Ans) : (z : Oracle) → z.Ans | .lockMatrix .. => (0 : LockMatrix) | z => g z
theorem fixed_flat {α : Type} (p : Prog Oracle Oracle.Ans α) : fixed g (p.via flat) = fixed (flatten g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
theorem fixed_early {α : Type} {p : Prog Oracle Oracle.Ans α} (h : Luck.Tie.Only Early p) : fixed (flatten g) p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask z k ih => cases z <;> first | exact h.1.elim | exact ih _ (h.2 _)

/-! ## The last round -/
variable (F T N lie) in
def close (t : Task) (msg : Bytes) (pk : PK) (r : Record) : Player F T N (Forgery types) :=
  Control.round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList >>= fun y =>
    (⟨⟨pk, committee T N⟩, msg, ·⟩) <$> asks F T N (Misname.firstValid pk msg =<< each 56 fun a => (r.picks a).elim (pure none)
      fun c => some <$> combine pk t.signers r.rid a c fun j => (responsesIn (y j) a).getD 0)
theorem liar_eq : liar F T N t I msg lie = fun i => firstRounds F T N i.1.pk t I msg >>= close F T N lie t msg i.1.pk := by
  funext i
  unfold liar close lastRound asks
  simp only [LawfulMonad.bind_assoc, Bind.bindLeft, Hop.via_bind, _root_.map_bind]
theorem sure_candidates (pk) (r : Record) (y : ByParty Output) : Sure g (each 56 fun a => (r.picks a).elim (pure none)
    fun c => some <$> combine pk t.signers r.rid a c fun j => (responsesIn (y j) a).getD 0) (· = fun a =>
      (r.picks a).map fun c => combined g pk t.signers r.rid a c fun j => (responsesIn (y j) a).getD 0) :=
  sure_each_eq fun a => by
    cases r.picks a
    exacts [rfl, Sure.image (sure_combine ..)]
variable {κ : Keys} {r : Record} {w : Conf F T N}
variable (F T N C t lie r w) in
/-- The scene s is attempt s.a of the run after step W2, with the report lie v. -/
structure Staged (s : Scene E) (ct : Seed) : Prop where
  (signers : s.S = t.signers) (rid : s.rid = r.rid) (pick : r.picks s.a = some (s.w, s.k, ct, s.c)) (value : r.values s.a = some s.value)
  (report : s.v' = lie s.value) (view : s.view' = F.hash (.values s.view fun a => (r.values a).map lie))
  (formed : s.Formed F T N) (sound : s.Sound T N C) (shape : ∃ cmd, Shape s.κ.table C 896 cmd w.log)
  told : ∀ j ∈ t.signers, State.secrets (w.state j) = s.p j ∧ (s.kept j).block = s.block ∧ State.Alive (w.state j) r.rid ∧ ∃ live,
    State.run (w.state j) 1 = .told t r.rid s.view live ∧ live s.a = some (s.kept j, ct, s.c) ∧
      On (fun a => (live a).isSome) fun a => (r.values a).map lie
variable (g) in
/-- The scene with the matrices of the oracle. -/
def lit (s : Scene E) (ct : Seed) : Scene E := { s with B := fun j => g (.lockMatrix s.rid s.a ct (lockTag j s.v')) }
theorem lit_unlock {s : Scene E} {ct j} : (lit g s ct).unlock F j = s.unlock F j := by
  unfold Scene.unlock Scene.lockHash Scene.ct Scene.ctv Scene.coins Scene.block; dsimp only [lit]
theorem Staged.shares {s ct} (h : Staged F T N C t lie r w s ct) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) :
    Plays g (Control.round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList) w fun z => ∀ j ∈ s.S,
      ((responsesIn (z.1 j) s.a).getD 0).1 = (lit g s ct).lockShare F j ∧
        ((responsesIn (z.1 j) s.a).getD 0).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j)) := by
  obtain ⟨cmd, sh⟩ := h.shape
  choose! p block alive live run kept listed using h.told
  refine Sure.mono (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, step_responses (run j m) (alive j m) (listed j m)⟩) ?_
  rintro ⟨z, w'⟩ ⟨-, yes, -, -⟩ j m
  rw [h.signers] at m
  obtain ⟨o, e', e, -⟩ := yes j m
  obtain ⟨a, K, dealt⟩ := h.formed.secrets
  have mine := dealt j (h.signers ▸ m)
  have := responseOf_eq (F := F) (g := g) (s := lit g s ct) (j := j) (ct := ct) (by rw [show (lit g s ct).p j = _ from mine]; rfl)
    (by rw [show (lit g s ct).p j = _ from mine]; rfl) (block j m) h.sound.alike rfl
  rw [e', show o = _ from e]
  dsimp only [responsesIn]
  rw [kept j m, h.value, p j m, ← h.view, ← h.signers, ← h.rid, Option.map_some, ← h.report]
  exact this
variable {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {view : Digest} {kept : Party → ByAttempt (Kept E)}
theorem staged (h : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (small : #t.signers ≤ 4) (most : N ≤ 128)
    (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) {a y α} {k : Party → Kept E} (pick : r.picks a = some y)
    (hk : ∀ j ∈ t.signers, kept j a = some (k j) ∧ (k j).block = E.eval κ.table α) (passes : E.passes (E.eval κ.table α)) : ∃ v,
    let s := sceneOf F g κ t { r with values := fun a => (r.values a).map lie } w a y v k α view
    Staged F T N C t lie r w s y.2.2.1 ∧ offsetOf g κ.table.A (digestOf g κ.table.pk msg) s.w = some (s.k, y.2.2.1, s.c) := by
  obtain ⟨x, ex⟩ : ∃ x, x = (rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ).1 := ⟨_, rfl⟩
  have val (r' v') : (sceneOf F g κ t r' w a y v' k α view).value = x := ex.symm
  obtain ⟨formed, -, found, values⟩ := h.scene (v' := lie x) (α := α) many good pick hk
  have sound : (sceneOf F g κ t r w a y (lie x) k α view).Sound T N C := ⟨few, most, exact, passes, (offsetOf_spec found).1, alike⟩
  refine ⟨lie x, ⟨rfl, rfl, pick, (values alike.value).trans (congrArg some ((value_four formed sound small).trans ((val ..).trans (val ..).symm))),
    congrArg lie (val ..).symm, rfl, ⟨formed.secrets, formed.many, formed.inside, formed.wide, formed.w⟩,
    ⟨few, most, exact, passes, sound.good, alike⟩, h.shape, fun j m => ⟨rfl, (hk j m).2, h.alive j m, _, h.run j m, ?_, listed_map h lie m⟩⟩, found⟩
  show ((kept j a).bind fun k => (r.picks a).map (k, ·.2.2)) = _
  rw [(hk j m).1, pick]
  rfl
theorem sure_shares (zero : ∀ rid a ct tag, g (.lockMatrix rid a ct tag) = (0 : LockMatrix))
    (silent : ∀ k j u x, F.prf k (.coins j u .lockNoise x) = fun _ => Live.silent)
    (h : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (small : #t.signers ≤ 4) (most : N ≤ 128)
    (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) (passes : ∀ b, E.passes b)
    (key : κ.table.t = _root_.Common.image κ.table.A κ.s) (fit : Fitting F κ t r w.state) :
    Plays g (Control.round F T N 1 (.inr (.values fun a => (r.values a).map (· + 1))) t.signers.toList) w fun z => ∃ a, ∃ c ∈ r.picks a,
      Misname.Valid g κ.table.pk msg (combined g κ.table.pk t.signers r.rid a c fun j => (responsesIn (z.1 j) a).getD 0) := by
  obtain ⟨a, y, pick, k, α, view', live, fits⟩ := fit
  have told j (m : j ∈ t.signers) : kept j a = some (k j) := by
    obtain ⟨l, run, e⟩ := (live j m).2
    obtain ⟨-, -, -, el⟩ := Run.told.inj (run.symm.trans (h.run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks a = some y from pick] at e
    cases u : kept j a with
    | none => rw [u] at e; cases e
    | some v => rw [u] at e; exact congrArg some (congrArg Prod.fst (Option.some.inj e))
  obtain ⟨v, stage, found⟩ := staged (lie := (· + 1)) h few many good small most exact alike pick (fun j m => ⟨told j m, (live j m).1⟩) (passes _)
  have fit : (sceneOf F g κ t { r with values := fun a => (r.values a).map (· + 1) } w a y v k α view).Fits F := by
    simpa only [Scene.Fits, Scene.narrow, Scene.coins, Scene.block, sceneOf] using fits
  have same : (sceneOf F g κ t { r with values := fun a => (r.values a).map (· + 1) } w a y v k α view).κ = κ := rfl
  generalize sceneOf F g κ t { r with values := fun a => (r.values a).map (· + 1) } w a y v k α view = s at stage found fit same
  subst same
  have formed : (lit g s y.2.2.1).Formed F T N := ⟨stage.formed.secrets, stage.formed.many, stage.formed.inside, stage.formed.wide, stage.formed.w⟩
  have small : #s.S ≤ 4 := stage.signers ▸ small
  refine Sure.mono (stage.shares good) fun z sent => ⟨s.a, _, stage.pick, ?_⟩
  rw [← stage.signers, ← stage.rid]
  refine scene_valid stage.formed stage.sound small key fit found (fun j m => ?_) fun j m => (sent j m).2
  rw [sum_congr rfl fun j m => (sent j m).1, ← lit_unlock (g := g) (ct := y.2.2.1)]
  exact opens_flat formed small (funext fun _ => zero ..) silent j m
theorem play_first (win : Forgery types × Conf F T N × List Entry → Prog Oracle Oracle.Ans Prop) :
    Release.play F T N C (liar F T N t I msg lie) >>= win = Live.opening F T N C t I msg >>= fun y =>
      (close F T N lie t msg y.1.table.pk y.2.1).serve (Release.answer F T N) (y.2.2, []) >>= win := by
  rw [liar_eq, play_dealt fun tb => firstRounds F T N tb.pk t I msg >>= close F T N lie t msg tb.pk]
  simp only [Live.opening, serve_noted, LawfulMonad.bind_assoc]
  simp only [show Release.answer F T N = noting (Release.entries F T N) from rfl, serve_early entries_early (Builds.early_first ..), bind_map_left]
theorem forges : Forges := fun E F T N C t I msg few many good any has ε small most pos right alike passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have room := room_of many good
  refine (sub_le_sub_right (luck_le fun j m => (good j m).2) _).trans ?_
  have silent : ∀ k j u x, (calm F).prf k (.coins j u .lockNoise x) = fun _ => Live.silent := fun _ _ _ _ => rfl
  generalize calm F = F at silent
  rw [sub_le_iff_le_add, forgeFlat, inVariant, play_first]
  refine (random_le _ fun g => ?_).trans (add_le_add_right (opening_bad (F := F) (t := t) (I := I) (msg := msg) room most few pos right) _)
  rw [fixed_flat, ← fixed_early (only_opening.bind fun _ => by exact trivial), ← fixed_early (g := g) (only_opening.bind fun _ => by exact trivial)]
  have zero rid a ct tag : flatten g (.lockMatrix rid a ct tag) = (0 : LockMatrix) := rfl
  generalize flatten g = g at zero
  refine fixed_le (sure_key.bind fun κ key a _ K _ => sure_map.2 (Sure.mono (((plays_lied (· + 1) (dealtBy F T N κ a K) passes few many good any
    has).and (plays_first (msg := msg) _ few many good any has)).and (plays_kept .start _)) ?_))
  rintro ⟨r, w⟩ ⟨⟨logs, told⟩, held⟩
  obtain ⟨view, kept, told⟩ := told.resolve_left fun ⟨⟨_, fails⟩, _⟩ => fails (passes _)
  dsimp only at told held logs ⊢
  by_cases fit : Fitting F κ t r w.state
  swap; · exact (fixed_zero (p := pure _) fit).trans_le zero_le
  refine (PMF.coe_le_one ..).trans ?_
  by_cases exact : Two.Up.Setup.Exact (setup E T N C) κ.below
  swap; · rw [fixed_one (p := pure (¬ _)) exact]; exact le_add_self
  refine le_add_right (fixed_one (sure_bind.2 (Noted.bind (Sure.and (Plays.lift (Sure.and logs
    (sure_shares zero silent told few many good small most exact alike passes key fit)) held) (Inside.round_none (j₀ := j₀) _ t.signers.nodup_toList
      held (fun _ => told.run j₀ m₀) (fun w' held' b k mk v mv o => ?_) fun _ m => by cases m)) ?_))).ge
  · obtain ⟨k', mk', mk⟩ := Option.bind_eq_some_iff.1 mk
    obtain ⟨y, pick, rfl⟩ := Option.map_eq_some_iff.1 mk
    obtain ⟨_, id, rfl, ok, fine, blocks, value⟩ := told_true told few many good small most exact alike pick
    obtain ⟨_, e, block⟩ := blocks j₀ m₀
    cases mk'.symm.trans e
    rw [Option.mem_def, value] at mv
    exact next_ne _ ((Option.some.inj mv).trans
      (((reads_clear held' few many room most exact (k := (k', y.2.2)) block (block ▸ ok) fine j₀).2 _).1 o).1)
  rintro ⟨z, w', l⟩ ⟨⟨⟨⟨rid, -, -, -, sh, -⟩, b, c, pick, valid⟩, kept', -⟩, none⟩
  refine Noted.map (Sure.mono (Plays.noted (c := Causes fun _ => False) (K := fun e => e.1 ≠ j₀) (fun _ x _ u _ e m => ?_) (within_asks _)
    (plays_asks ((sure_candidates ..).next (Misname.sure_first ⟨b, _, by rw [Option.mem_def.1 pick]; rfl, valid⟩)) w') kept' none) ?_)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact (u Output.refused []).elim
  rintro ⟨σ, _, l⟩ ⟨⟨ok, rfl⟩, -, -, all⟩
  refine sure_left sh few ok (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
  rintro _ y z - ⟨_, _, ⟨-, u⟩ | ⟨-, u⟩⟩ each <;> cases u
  exact let ⟨_, run, _, e⟩ := each j₀ m₀ (good j₀ m₀).2; all _ e rfl
theorem often : Often := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  refine ⟨E, right, alike, all, fun hash T N C t I msg few many small most good any has =>
    (Luck.some_luck all right hash T N C t I msg few many most good any has).imp fun prf h => ?_⟩
  have := forges E ⟨hash, prf⟩ T N C t I msg few many good any has _ small most (by positivity) right alike all
  have tiny {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := tiny (e := -990) (by norm_num); have b := tiny (e := -193) (by norm_num)
  refine le_trans ?_ this
  generalize (2 : ℝ) ^ (-990 : ℝ) = x at a
  norm_num at a b h ⊢
  linarith
theorem notLast : NotLast := fun E F T N C t I msg few many good any has passes lie => by
  refine chance_zero _ fun g => sure_of_support fun b m => ?_
  rw [fixed_flat, liar_eq] at m
  refine Luck.Tie.sure_support (P := Not) ?_ b m
  generalize flatten g = g
  refine sure_game fun D _ _ => Plays.bind (plays_lied lie D passes few many good any has) fun y logs => Plays.bind logs ?_
  rintro ⟨z, w⟩ ⟨rid, view, o, vs, sh, done⟩
  by_cases live : ∃ a, (y.1.picks a).isSome
  · refine Plays.map (Sure.mono (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) w) ?_)
    rintro ⟨σ, _⟩ ⟨-, rfl⟩
    exact sure_map.2 (sure_all _ fun _ u => trivial_of sh many good (fun j m => (done live j m).1) σ (u.2 _))
  refine Plays.map (Sure.mono (plays_asks (P := (· = Reuse.void)) ((sure_candidates ..).next (sure_map.2 (sure_all _ fun ok => ?_))) w) ?_)
  · have none a : y.1.picks a = none := Option.not_isSome_iff_eq_none.1 fun u => live ⟨a, u⟩
    simp [none]
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact sure_map.2 (sure_map.2 ((Reuse.void_rejected (pk := D.table.pk) (msg := msg)).mono fun _ v u => v u.1.1))
theorem short : Short := fun E F T N t I msg lie y => by
  have first : Few (firstRounds F T N y.1.pk t I msg) (512 + (16386 + 0)) := by
    rw [← Misname.first_eq]
    exact Reuse.few_prepare.bind fun _ => Reuse.few_open.bind fun _ => few_pure _
  have few : Few (liar F T N t I msg lie y) (2 ^ 15) := by
    rw [liar_eq]
    refine (first.bind fun r => Few.bind (n := 128) (m := 56 * 128 + 56 * 4) ?_ fun z => Few.map (Reuse.few_asks (st := step)
      (Few.bind (few_each fun _ => few_elim (few_pure _) fun _ => Few.map (n := 128 * 1 + 0) ?_) fun _ =>
        (few_each fun _ => few_elim (few_pure _) (Reuse.few_accepts _ _)).map))).mono (by decide)
    · rw [← Misname.round_eq]; exact Reuse.few_round _
    · delta combine
      with_reducible exact Few.bind (few_each fun _ => few_ite (few_call _) (few_pure _)) fun _ => few_pure _
  exact ⟨few.calls, few.calls⟩
end Graupel.Unlocked
