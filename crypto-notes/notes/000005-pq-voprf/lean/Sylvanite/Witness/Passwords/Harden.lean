import Sylvanite.Witness.Passwords.HardenRun
import Sylvanite.Witness.Passwords.Recover
/-!
The thief's games are not empty: an honest run succeeds, blind and online guesses meet the bound, and the games
are lost when the OPRF can be computed without the key.
-/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
variable {Leak : Type} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}
  {W : Works S.CK S.St S.SK} {kref : Bytes} {Made : S.SK → Bytes → Prop}
abbrev Plan (S : Scheme Bytes H Leak) := Script S.CK S.St S.SK Thief Thief.Ans
/-- The plan as an adversary under the fixed function `f`. -/
noncomputable abbrev Plan.adv (hard f) {α} (c : Plan S α) := Script.adv S hard (M := fixed (R := H) f) c

/-- The calls work under `f`, references are short, and the suite is verifiable. -/
structure Fine (S : Scheme Bytes H Leak) (hard f) (W : Works S.CK S.St S.SK) (kref Made) : Prop where
  obeys : Obeys S hard f (Live W kref Made)
  short : kref.length < 256
  ver : W.shape.verifiable = true

theorem from_draw {α b D} {win : ∀ {K SK}, α → Site K SK → Prop} (k : Plan S α) :
    from' S hard f (thief (shOf W) rates₀ b win) (Script.op (.draw D) >>= fun _ => k) {} =
      D.bind fun w => from' S hard f (thief (shOf W) rates₀ b win) k { pw := some (D, w) } := by
  simp only [from', Model.run, fixed, PMF.pure_bind, ← PMF.map_bind]
  rfl

theorem small₀ : Small 0 fun _ => (0, 0) := fun _ => ⟨le_rfl, le_rfl⟩
def zeros : Bytes := List.replicate 32 0
def ones : Bytes := List.replicate 32 1
/-- The record in the answer to an enrolment. -/
def stolen (r : Seen (Option Bytes)) : Bytes := (((Site.result r).bind (·.toOption)).join).getD []

/-- Key and enrolment, then `k` on the public key and the stolen record. `setup` draws the password first. -/
noncomputable def enrolling {α} (k : Bytes → Bytes → Plan S α) : Plan S α :=
  Script.op .key >>= fun a => Script.op (.enrol cfg₀ [] zeros ones true net₀) >>=
    fun r => k ((a.map Prod.fst).getD []) (stolen r)
noncomputable def setup {α} (D : PMF Bytes) (k : Bytes → Bytes → Plan S α) : Plan S α :=
  Script.op (.draw D) >>= fun _ => enrolling k

variable (h : Fine S hard f W kref Made)
include h

theorem enrol_then {α b D w} {win : ∀ {K SK}, α → Site K SK → Prop} {Φ} {k : Bytes → Bytes → Plan S α}
    (hk : ∀ sk pk ck hd nonce req q c, Made sk pk → W.Pair ck sk → hd.length = 32 → nonce.length = 32 → Small 1 q →
      let r := recOf kref hd (encloseF W.H (rwOf W kref ck hd w) (ctx []) (if b then ones else zeros) nonce)
      Runs (thief (shOf W) rates₀ b win) (Live W kref Made) Φ (k pk r) ({
        keys := [(kref, sk, ck)], pw := some (D, w), cache := c, quota := q, asked := [(kref, tagOf hd, req)]
        mine := [(kref, tagOf hd, req)], exposed := [(kref, tagOf hd)]
        made := [([], [], r, if b then ones else zeros)] } : Site S.CK S.SK)) :
    Runs (thief (shOf W) rates₀ b win) (Live W kref Made) Φ (enrolling k) ({ pw := some (D, w) } : Site S.CK S.SK) := by
  refine (Runs.step (key_ok (b := b) rfl)).bind ?_
  rintro _ _ ⟨sk, pk, ck, m, p, e⟩
  cases e
  refine (Runs.step (enrol_ok (b := b) h.short h.ver rfl p small₀ (by decide) rfl rfl rfl)).bind ?_
  rintro _ _ ⟨hd, nonce, req, resp, q, c, l, ln, sm, e⟩
  cases e
  exact hk sk pk ck hd nonce req q c m p l ln sm

omit h in
theorem length_env {key s n : Bytes} {g c} (ls : s.length = 32) (ln : n.length = 32) :
    (encloseF g key c s n).length = num(64 + digestBytes) := by rw [length_encloseF, ls, ln]

/-! ### An honest run -/

noncomputable def honestPlan (D : PMF Bytes) : Plan S Unit :=
  setup D fun (_ r : Bytes) => (fun _ => ()) <$> Script.op (.verify cfg₀ [] (some r) net₀)

/-- Enrolment and a check succeed, the check gives the data key, and no guess is counted. -/
theorem honest_run (D : PMF Bytes) (b : Bool) :
    (thief (shOf W) rates₀ b fun _ s => s.opened.map (·.secret) = [if b then ones else zeros] ∧ ¬ s.failed ∧
      s.guesses false = 0).play S hard ((honestPlan (S := S) D).adv hard f) = PMF.pure true := by
  rw [play_from (s := ({} : Site S.CK S.SK)) rfl, honestPlan, setup, from_draw, ← PMF.bind_const D (PMF.pure true)]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce req q c m p l ln sm r
  have ls : (if b then ones else zeros).length = 32 := by cases b <;> rfl
  refine (Runs.step (Always.bind (exchange_ok h.short (x := hashF W.H num(digestBytes) "input" [w]) (account := [])
    (Φ := fun r' z => r' = ⟨kref, hd, costs, encloseF W.H (rwOf W kref ck hd w) (ctx []) (if b then ones else zeros) nonce⟩ ∧ z = false)
    (Ψ := fun r' z res => res = .ok ⟨if b then ones else zeros, [], hd, none⟩) rfl p sm (by decide) ?_ ?_)
    (Ψ := fun o => o.2.opened.map (·.secret) = [if b then ones else zeros] ∧ ¬ o.2.failed ∧ o.2.guesses false = 0) ?_)).bind
    fun _ _ e => .pure (@decide_eq_true _ (_) e)
  · refine .step (.need rfl) ((verify_ok h.short ck [] w l (length_env ls ln)).mono ?_)
    rintro _ ⟨req, st, a, rfl⟩
    exact ⟨_, req, st, rfl, l, ⟨rfl, rfl⟩, a, rfl⟩
  · rintro _ _ sts resp - - ⟨rfl, rfl⟩ e
    refine (verified_ok e).mono fun _ e => e.trans ?_
    erw [discloseF_encloseF _ _ _ ls ln]; rfl
  · rintro _ ⟨_, _, req', resp, _, q, c, ⟨rfl, rfl⟩, rfl, -, -, rfl⟩
    refine .pure _ ?_
    simp [Site.result, Except.toOption, Site.guesses, Site.online, List.filter_eq_nil_iff]

/-! ### Guesses -/

omit h in
/-- With no guess the thief wins with the probability of any one word. -/
theorem guessing_blind {off g p D} (hD : Dict (g + 1) p D) (w : Bytes) :
    (guessing (shOf W) rates₀ off g p).play S hard (Plan.adv (S := S) hard f (Script.op (.draw D) >>= fun _ => pure w)) =
      D.map fun x => decide (x = w) := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.SK)) rfl, from_draw]
  refine congrArg _ (funext fun x => ?_)
  refine (PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure ((@decide_eq_decide _ _ (_) _).2 ?_)))
  simp [Site.Fair, Site.guesses, Site.online, hD]

/-- A record of `w₁` does not open under `w₀`. -/
def Tells {K St SK} (W : Works K St SK) (kref w₀ w₁ : Bytes) : Prop := ∀ k k' hd s n z,
  discloseF W.H (rwOf W kref k hd w₀) (ctx []) (encloseF W.H (rwOf W kref k' hd w₁) (ctx []) s n) ≠ .ok z

/-- Tests `w₀` with one message to the service, and names `w₁` if it fails. -/
noncomputable def online (W : Works S.CK S.St S.SK) (kref : Bytes) (D : PMF Bytes) (w₀ w₁ : Bytes) : Plan S Bytes :=
  setup D fun pk r => do
      let .ok (m, p, stale) ← (Script.own (do
        let k ← need .oprf (← call (.oprf (.validate pk kref)))
        verify (shOf W) (web₀ kref k) [] w₀ (some r))).run | pure w₁
      let .ok resp ← (Script.op (RG := Thief.Ans) (Thief.send [] m net₀) : Plan S (Except Err Bytes)) | pure w₁
      let .ok _ ← (Script.own (verified p stale resp)).run | pure w₁
      pure w₀

/-- One online guess and the final one win with the probability of two words, within the budget `g = 1`. -/
theorem guessing_online {off p₀ D w₀ w₁} (hD : Dict 2 p₀ D) (t : Tells W kref w₀ w₁)
    (one : ∀ k k' sk, W.Pair k sk → W.Pair k' sk → W.F k = W.F k') :
    (guessing (shOf W) rates₀ off 1 p₀).play S hard ((online W kref D w₀ w₁).adv hard f) =
      D.map fun x => decide (x = w₀ ∨ x = w₁) := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.SK)) rfl, online, setup, from_draw]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce req q c m p l ln sm r
  have le := length_env (g := W.H) (key := rwOf W kref ck hd w) (c := ctx []) (s := zeros) rfl ln
  have first : Ok (Live W kref Made) (do
      let k ← need .oprf (← call (.oprf (.validate pk kref)))
      verify (shOf W) (web₀ kref k) [] w₀ (some r)) fun a => ∃ k req st, W.Pair k sk ∧
      Asked W st k (tagOf hd) (hashF W.H num(digestBytes) "input" [w₀]) req ∧ a = (msgOf kref hd req,
        ⟨[], hashF W.H num(digestBytes) "input" [w₀], tagOf hd, ⟨kref, hd, costs,
          encloseF W.H (rwOf W kref ck hd w) (ctx []) zeros nonce⟩, [(st, W.shape.resp)]⟩, false) := by
    refine (Ok.call _).bind fun o ho => ?_
    obtain ⟨k, rfl, pk⟩ := ho sk m rfl
    exact .step (.need rfl) ((verify_ok h.short k [] w₀ l le).mono fun _ ⟨req, st, a, e⟩ => ⟨k, req, st, pk, a, e⟩)
  refine (Runs.party (fun _ => rfl) first).bind ?_
  rintro _ _ ⟨⟨_, rfl, k, req', st, pk', a, rfl⟩, rfl⟩
  refine (Runs.step (send_ok h.short (k₀ := ck) rfl pk' sm (by decide) l a)).bind ?_
  rintro _ _ ⟨resp, q', c', e, h1, h2, -⟩
  cases e
  have fair : ∀ x, (guessing (shOf W) rates₀ off 1 p₀).judge (St := S.St) x ({
      keys := [(kref, sk, ck)], pw := some (D, w), cache := c', quota := q'
      asked := [(kref, tagOf hd, req'), (kref, tagOf hd, req)]
      mine := [(kref, tagOf hd, req)], exposed := [(kref, tagOf hd)]
      made := [([], [], r, zeros)] } : Site S.CK S.SK) = decide (w = x) := fun x => by
    refine (@decide_eq_decide _ _ (_) _).2 ?_
    by_cases e : req' = req <;> simp [Site.Fair, Site.guesses, Site.online, hD, e]
  refine (Runs.party (fun _ => rfl) (verified_ok (.step (agree_ok pk' a h1 h2) ((live_base W kref Made).rw ..)))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  dsimp only
  rw [← rwOf]
  rcases e : discloseF W.H (rwOf W kref k hd w₀) (ctx []) (encloseF W.H (rwOf W kref ck hd w) (ctx []) zeros nonce) with _ | z
  · refine .pure ((fair _).trans (decide_eq_decide.2 ⟨.inr, fun o => o.resolve_left ?_⟩))
    rintro rfl
    rw [rwOf, one k ck sk pk' p, ← rwOf, discloseF_encloseF _ _ _ rfl ln] at e
    cases e
  · refine .pure ((fair _).trans (decide_eq_decide.2 ⟨.inl, fun o => o.resolve_right ?_⟩))
    rintro rfl
    exact t _ _ _ _ _ _ e

/-- For a password uniform in `s` the bound `p = 2 / |s|` is met. -/
theorem guessing_tight {off w₀ w₁} {s : Finset Bytes} {hs : s.Nonempty} (h₀ : w₀ ∈ s) (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁) (t : Tells W kref w₀ w₁)
    (one : ∀ k k' sk, W.Pair k sk → W.Pair k' sk → W.F k = W.F k') :
    (guessing (shOf W) rates₀ off 1 ((2 : ℕ) / s.card)).play S hard
      ((online W kref (PMF.uniformOfFinset s hs) w₀ w₁).adv hard f) true = (2 : ℕ) / s.card := by
  rw [guessing_online h (dict_uniform _ 2) t one, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFinset_apply, ← Finset.card_pair ne]
  congr 3
  ext x
  simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨And.right, fun e => ⟨by rcases e with rfl | rfl <;> assumption, e⟩⟩

/-! ### An OPRF that needs no key -/

/-- Opens a record with the function `φ` in place of the service. -/
def opener {K St SK} (φ : Bytes → Bytes → Bytes) (w r : Bytes) : Party K St SK Bytes := do
  let r ← lift (Record.read.all r)
  let x ← input w
  disclose (← rw r.stretch r.kref (tagOf r.handle) x (φ (tagOf r.handle) x)) (ctx []) r.envelope

theorem opener_ok {φ} (hφ : ∀ k, W.F k = φ) (k w) {hd e : Bytes} (l : hd.length = 32) (le : e.length = num(64 + digestBytes)) :
    Always (Live W kref Made) (· = discloseF W.H (rwOf W kref k hd w) (ctx []) e) (opener φ w (recOf kref hd e)).run := by
  have B := live_base (z := True) W kref Made
  refine Always.bind (Ok.lift (read_rec h.short l le)) ?_
  rintro _ ⟨_, rfl, rfl⟩
  refine Always.bind (B.hash ..) ?_
  rintro _ ⟨_, rfl, rfl⟩
  refine Always.bind (B.rw ..) ?_
  rintro _ ⟨_, rfl, rfl⟩
  rw [rwOf, hφ]
  exact B.disclose ..

noncomputable def offline {α} (φ : Bytes → Bytes → Bytes) (D : PMF Bytes) (w : Bytes) (out : Except Err Bytes → α) :
    Plan S α :=
  setup D fun (_ r : Bytes) => (Script.own (opener φ w r)).run >>= fun o => pure (out o)

/-- The data key is read with no guess, although the bound of the budget is `p = 0`. -/
theorem sealed_weak {φ off} (hφ : ∀ k, W.F k = φ) (w : Bytes) (b : Bool) :
    (sealed (shOf W) rates₀ off 0 0 b).play S hard
      ((offline (S := S) φ (PMF.pure w) w fun o => decide (o.toOption = some ones)).adv hard f) = PMF.pure b := by
  unfold sealed
  rw [play_from (s := ({} : Site S.CK S.SK)) rfl, offline, setup, from_draw, PMF.pure_bind]
  refine from_eq h.obeys (enrol_then h ?_)
  intro sk pk ck hd nonce req q c m p l ln sm r
  have ls : (if b then ones else zeros).length = 32 := by cases b <;> rfl
  refine (Runs.party (fun _ => rfl) (opener_ok h hφ ck w l (length_env ls ln))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [discloseF_encloseF _ _ _ ls ln]
  have hD : Dict 0 0 (PMF.pure w) := fun s e => by
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 e)]; simp [Pr]
  have ne : zeros ≠ ones := by decide
  refine .pure ?_
  cases b <;> simp [thief, Site.Fair, Site.guesses, Site.online, hD, Except.toOption, ne]

theorem sealed_weak_adv {φ off} (hφ : ∀ k, W.F k = φ) (w : Bytes) :
    let A := (offline (S := S) φ (PMF.pure w) w fun o => decide (o.toOption = some ones)).adv hard f
    adv ((sealed (shOf W) rates₀ off 0 0 false).play S hard A) ((sealed (shOf W) rates₀ off 0 0 true).play S hard A) = 1 := by
  simp [sealed_weak h hφ, adv]

/-- One of two passwords is named with certainty and no guess. -/
theorem guessing_weak {φ off p D w₀ w₁} (hφ : ∀ k, W.F k = φ) (hD : Dict 1 p D) (hs : D.support ⊆ {w₀, w₁})
    (t : Tells W kref w₀ w₁) : (guessing (shOf W) rates₀ off 0 p).play S hard
      ((offline (S := S) φ D w₀ fun o => if o.toOption.isSome then w₀ else w₁).adv hard f) = PMF.pure true := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.SK)) rfl, offline, setup, from_draw, ← PMF.bind_const D (PMF.pure true)]
  refine bind_congr_support _ fun w hw => from_eq h.obeys (enrol_then h ?_)
  intro sk pk ck hd nonce req q c m p l ln sm r
  refine (Runs.party (fun _ => rfl) (opener_ok h hφ ck w₀ l (length_env rfl ln))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .pure ?_
  rcases hs hw with rfl | rfl
  · erw [discloseF_encloseF _ _ _ rfl ln]
    simp [thief, Site.Fair, Site.guesses, Site.online, hD, Except.toOption]
  · rcases e : discloseF W.H (rwOf W kref ck hd w₀) (ctx []) _ with _ | z
    · simp [thief, Site.Fair, Site.guesses, Site.online, hD, Except.toOption]
    · exact (t _ _ _ _ _ _ e).elim

end Sylvanite.Pw.Harden
