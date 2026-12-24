import Sylvanite.Witness.Passwords.RaidRun
import Sylvanite.Witness.Passwords.Harden
/-!
The raid's games are not empty: an honest run succeeds on any scheme whose calls work, guesses online and at the
front door meet the bound, and the games are lost when the OPRF needs no key or the envelope's tag depends on its key alone.
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Recover Harden
variable [Channel]
variable {Leak : Type} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}
  {W : Works S.CK S.St S.SK} {kref : Bytes} {Mk : S.SK → Bytes → Prop}
abbrev Plan (S : Scheme Bytes H Leak) := Script S.CK S.St S.SK Op Op.Ans
noncomputable abbrev Plan.adv (hard f) {α} (c : Plan S α) := Script.adv S hard (M := fixed (R := H) f) c
def op (q : Op) : Plan S q.Ans := Script.op q

/-- Liveness: under `f` keys are made and validate, requests are answered, and answers give the function `W.F`. -/
structure Lives (S : Scheme Bytes H Leak) (hard f) (W : Works S.CK S.St S.SK) (kref Mk) : Prop where
  obeys : Obeys S hard f (Live W kref Mk)
  short : kref.length < 256

theorem from_draw {α b D} {win : ∀ {K St SK}, α → Site K St SK → Prop} (k : Plan S α) :
    from' S hard f (raid (shOf W) rates₀ b win) (op (.draw D) >>= fun _ => k) {} =
      D.bind fun w => from' S hard f (raid (shOf W) rates₀ b win) k { pw := some (D, w) } := by
  simp only [from', Model.run, fixed, PMF.pure_bind, ← PMF.map_bind]
  rfl

theorem stepR {α β b P q s} {win : ∀ {K St SK}, α → Site K St SK → Prop} {Φ} {k : q.Ans → Plan S β} {Ψ}
    (h : Always P Ψ (Site.step (shOf W) rates₀ b q s))
    (hk : ∀ a t, Ψ (a, t) → Runs (raid (shOf W) rates₀ b win) P Φ (k a) t) :
    Runs (raid (shOf W) rates₀ b win) P Φ (op q >>= k) s := (Runs.step (g := raid (shOf W) rates₀ b win) h).bind hk

/-- Key and enrolment, then `k` on the public key. -/
noncomputable def enrolling {α} (k : Bytes → Plan S α) : Plan S α :=
  op .key >>= fun a => op (.enrol cfg₀ [] zeros ones) >>= fun _ => op (.deliver 0 net₀) >>= fun _ =>
    k ((a.map Prod.fst).getD [])
noncomputable def setup {α} (D : PMF Bytes) (k : Bytes → Plan S α) : Plan S α := op (.draw D) >>= fun _ => enrolling k

/-- The state after the password is drawn, the key is made and the enrolment is delivered. -/
def settled (kref : Bytes) (sk : S.SK) (ck : S.CK) (D : PMF Bytes) (w : Bytes) (c : List (Bytes × Bytes)) (q : Quota)
    (cl : List (Ask × ℕ)) (A : List Ask) (hd env secret : Bytes) : Site S.CK S.St S.SK :=
  { secrets := [(kref, sk)], keys := [(kref, ck)], pw := some (D, w), cache := c, quota := q, jobs := [none]
    made := [⟨[], [], kref, tagOf hd, recOf kref hd env, secret, false⟩], asked := A.reverse, mine := A, calls := cl }

variable (h : Lives S hard f W kref Mk)
include h

theorem enrol_then {α b D w} {win : ∀ {K St SK}, α → Site K St SK → Prop} {Φ} {k : Bytes → Plan S α}
    (hk : ∀ sk pk ck hd nonce q c cl A, Mk sk pk → W.Pair ck sk → hd.length = 32 → nonce.length = 32 → Harden.Small 2 q →
      A.length = (if W.shape.verifiable then 1 else 2) →
      Runs (raid (shOf W) rates₀ b win) (Live W kref Mk) Φ (k pk) (settled kref sk ck D w c q cl A hd
        (encloseF W.H (rwOf W kref ck hd w) (ctx []) (if b then ones else zeros) nonce) (if b then ones else zeros))) :
    Runs (raid (shOf W) rates₀ b win) (Live W kref Mk) Φ (enrolling k) ({ pw := some (D, w) } : Site S.CK S.St S.SK) := by
  refine (Runs.step (key_ok (b := b) rfl rfl)).bind ?_
  rintro _ _ ⟨sk, pk, ck, m, p, e⟩
  cases e
  refine (Runs.step (enrol_ok (b := b) h.short rfl rfl rfl rfl)).bind ?_
  rintro _ _ ⟨hd, L, l, a, n, e⟩
  cases e
  refine stepR (deliver_ok (b := b) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id) (m := 0) (by exact ⟨rfl, rfl, p, small₀⟩) (by decide) l a (by rfl)
    (Ψ := fun o => ∃ nonce q c cl, nonce.length = 32 ∧ Harden.Small 2 q ∧ o.2 = settled kref sk ck D w c q cl
      (asksOf kref (tagOf hd) L) hd (encloseF W.H (rwOf W kref ck hd w) (ctx []) (if b then ones else zeros) nonce)
      (if b then ones else zeros)) fun rs q c cl r sm => ?_) ?_
  · refine Always.bind (enrolled_ok h.short p (by cases b <;> rfl) a r) ?_
    rintro _ ⟨_, rfl, nonce, ln, rfl⟩
    exact .pure _ ⟨nonce, q, c, cl, ln, sm, by simp [settled, Except.toOption, Except.isOk, Except.toBool, Web.blank, web₀]⟩
  rintro _ _ ⟨_, _, -, nonce, q, c, cl, ln, sm, rfl⟩
  exact hk sk pk ck hd nonce q c cl _ m p l ln sm (by simpa [asksOf] using n)

/-- A check against the record made, with the password or a guess, and its delivery. -/
theorem again_then {α b D w sk ck c q cl A hd env secret guess} {win : ∀ {K St SK}, α → Site K St SK → Prop} {Φ}
    {k : Except Err (Bytes × Except Err Unit) → Plan S α} (p : W.Pair ck sk) (l : hd.length = 32) (le : env.length = num(64 + digestBytes))
    (sm : Harden.Small 2 q)
    (hk : ∀ resp c q cl a, let r := discloseF W.H (rwOf W kref ck hd (Option.getD guess w)) (ctx []) env
      Runs (raid (shOf W) rates₀ b win) (Live W kref Mk) Φ (k (.ok (resp, r.map fun _ => ())))
      ({ settled kref sk ck D w c q cl A hd env secret with
          jobs := [none, none], asked := a :: A.reverse, mine := a :: A
          opened := (r.map fun y => (⟨y, [], hd, none⟩ : Opened)).toOption.toList
          tried := if guess.isNone then 0 else 1
          failed := guess.isNone && r.toOption ≠ some secret } : Site S.CK S.St S.SK)) :
    Runs (raid (shOf W) rates₀ b win) (Live W kref Mk) Φ
      (op (.again cfg₀ 0 guess) >>= fun _ => op (.deliver 1 net₀) >>= k) (settled kref sk ck D w c q cl A hd env secret) := by
  refine (Runs.step (begin_ok h.short (W := W) (account := []) (x := hashF W.H num(digestBytes) "input" [guess.getD w]) (k := ck) rfl
    (Φ := fun r L kind => r = ⟨kref, hd, costs, env⟩ ∧ L.length = 1 ∧ kind = .own 0 guess.isNone false) ?_)).bind ?_
  · refine .step (.need rfl) (.map ((verify_okL h.short ck [] _ l le).mono ?_))
    rintro _ ⟨L, a, n, rfl⟩
    exact ⟨_, L, rfl, l, a, ⟨rfl, n, rfl⟩, rfl⟩
  rintro _ _ ⟨_, L, _, -, -, a, ⟨rfl, n, rfl⟩, e⟩
  cases e
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n
  refine stepR (deliver_ok (b := b) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id) (m := 2) (by exact ⟨rfl, rfl, p, sm⟩) (by decide) l a (by rfl)
    (Ψ := fun o => ∃ q c cl, let r := discloseF W.H (rwOf W kref ck hd (Option.getD guess w)) (ctx []) env
      o = (r.map fun _ => (), { settled kref sk ck D w c q cl A hd env secret with
          jobs := [none, none], asked := (kref, tagOf hd, y.1) :: A.reverse, mine := (kref, tagOf hd, y.1) :: A
          opened := (r.map fun y => (⟨y, [], hd, none⟩ : Opened)).toOption.toList
          tried := if guess.isNone then 0 else 1
          failed := guess.isNone && r.toOption ≠ some secret })) fun rs q c cl r _ => ?_) ?_
  · refine Always.bind (checked_ok p a r) ?_
    rintro _ rfl
    refine .pure _ ⟨q, c, cl, ?_⟩
    unfold discloseF
    split_ifs <;> simp [settled, asksOf, Except.map, Except.toOption, Site.tries, *]
  rintro _ _ ⟨resp, _, rfl, q, c, cl, e⟩
  cases e
  exact hk resp c q cl _

/-! ### An honest run -/

noncomputable def honestPlan (D : PMF Bytes) : Plan S Bool :=
  setup D fun _ => op (.again cfg₀ 0 none) >>= fun _ => op (.deliver 1 net₀) >>= fun r =>
    pure ((r.toOption.map (·.2.isOk)).getD false)

/-- Enrolment and a check succeed, with two requests in all in a verifiable suite and three otherwise; the check gives the
data key, and no guess is counted. -/
theorem honest_run (D : PMF Bytes) (b : Bool) :
    (raid (shOf W) rates₀ b fun (ok : Bool) s => ok ∧ s.opened.map (·.secret) = [if b then ones else zeros] ∧ ¬ s.failed ∧
      s.guesses false = 0 ∧ s.asked.length = if W.shape.verifiable then 2 else 3).play S hard
      ((honestPlan (S := S) D).adv hard f) = PMF.pure true := by
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, honestPlan, setup, from_draw, ← PMF.bind_const D (PMF.pure true)]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce q c cl A m p l ln sm n
  have ls : (if b then ones else zeros).length = 32 := by cases b <;> rfl
  refine again_then h p l (length_env ls ln) sm fun resp c q cl a => ?_
  simp only [Option.getD_none, discloseF_encloseF _ _ _ ls ln]
  refine .pure (@decide_eq_true _ (_) ?_)
  simp [settled, Except.map, Except.toOption, Except.isOk, Except.toBool, Site.guesses, Site.online, n]
  split <;> rfl

/-! ### Guesses -/

omit h in
theorem guessing_blind {off g p D} (hD : Dict (g + 1) p D) (w : Bytes) :
    (guessing (shOf W) rates₀ off g p).play S hard (Plan.adv (S := S) hard f (op (.draw D) >>= fun _ => pure w)) =
      D.map fun x => decide (x = w) := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, from_draw]
  refine congrArg _ (funext fun x => ?_)
  refine (PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure ((@decide_eq_decide _ _ (_) _).2 ?_)))
  simp [Site.Fair, Site.guesses, Site.online, hD]

/-- Tries `w₀` at the web server, and names `w₁` if it fails. -/
noncomputable def door (D : PMF Bytes) (w₀ w₁ : Bytes) : Plan S Bytes :=
  setup D fun _ => op (.again cfg₀ 0 (some w₀)) >>= fun _ => op (.deliver 1 net₀) >>= fun r =>
    pure (if (r.toOption.map (·.2.isOk)).getD false then w₀ else w₁)

theorem guessing_door {off p₀ D w₀ w₁} (hD : Dict 2 p₀ D) (t : Tells W kref w₀ w₁) :
    (guessing (shOf W) rates₀ off 1 p₀).play S hard ((door (S := S) D w₀ w₁).adv hard f) =
      D.map fun x => decide (x = w₀ ∨ x = w₁) := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, door, setup, from_draw]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce q c cl A m p l ln sm n
  refine again_then h p l (length_env rfl ln) sm fun resp c q cl a => ?_
  simp only [Option.getD_some, Bool.false_eq_true, if_false]
  generalize e : discloseF W.H (rwOf W kref ck hd w₀) (ctx []) _ = r
  refine .pure ((@decide_eq_decide _ _ (_) _).2 ?_)
  rcases r with _ | y
  · have : w ≠ w₀ := by
      rintro rfl
      erw [discloseF_encloseF _ _ _ rfl ln] at e
      cases e
    simp [settled, Except.map, Except.toOption, Except.isOk, Except.toBool, Site.Fair, Site.guesses, Site.online, hD, this]
  · have : w = w₁ → w = w₀ := by rintro rfl; exact (t _ _ _ _ _ _ e).elim
    simpa [settled, Except.map, Except.toOption, Except.isOk, Except.toBool, Site.Fair, Site.guesses, Site.online, hD]
      using this

omit h in
theorem two_of {w₀ w₁ : Bytes} {s : Finset Bytes} {hs : s.Nonempty} (h₀ : w₀ ∈ s) (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁) :
    ((PMF.uniformOfFinset s hs).map fun x => decide (x = w₀ ∨ x = w₁)) true = (2 : ℕ) / s.card := by
  rw [← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFinset_apply, ← Finset.card_pair ne]
  congr 3
  ext x
  simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨And.right, fun e => ⟨by rcases e with rfl | rfl <;> assumption, e⟩⟩

/-- For a password uniform in `s` the bound `p = 2 / |s|` is met at the web server. -/
theorem door_tight {off w₀ w₁} {s : Finset Bytes} {hs : s.Nonempty} (h₀ : w₀ ∈ s) (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁)
    (t : Tells W kref w₀ w₁) : (guessing (shOf W) rates₀ off 1 ((2 : ℕ) / s.card)).play S hard
      ((door (S := S) (PMF.uniformOfFinset s hs) w₀ w₁).adv hard f) true = (2 : ℕ) / s.card := by
  rw [guessing_door h (dict_uniform _ 2) t, two_of h₀ h₁ ne]

/-- The state after the theft of the record. -/
def robbed (kref : Bytes) (sk : S.SK) (ck : S.CK) (D : PMF Bytes) (w : Bytes) (c : List (Bytes × Bytes)) (q : Quota)
    (cl : List (Ask × ℕ)) (A : List Ask) (hd env secret : Bytes) : Site S.CK S.St S.SK :=
  { settled kref sk ck D w c q cl A hd env secret with
    stolen := [([], [], recOf kref hd env)], exposed := [(kref, tagOf hd)] }

def stealing {α} (k : Bytes → Plan S α) : Plan S α := op (.steal 0) >>= fun r => k (r.getD [])

omit h in
theorem steal_then {α b D w sk ck c q cl A hd env secret P} {win : ∀ {K St SK}, α → Site K St SK → Prop} {Φ}
    {k : Bytes → Plan S α} (hk : Runs (raid (shOf W) rates₀ b win) P Φ (k (recOf kref hd env))
      (robbed kref sk ck D w c q cl A hd env secret)) :
    Runs (raid (shOf W) rates₀ b win) P Φ (stealing k)
      (settled kref sk ck D w c q cl A hd env secret) :=
  stepR (Ψ := (· = (some (recOf kref hd env), robbed kref sk ck D w c q cl A hd env secret)))
    (.pure _ (by simp [settled, robbed])) (by rintro _ _ ⟨⟩; exact hk)

/-- Steals the record, tests `w₀` with one message to the service, and names `w₁` if it fails. -/
noncomputable def online (W : Works S.CK S.St S.SK) (kref : Bytes) (D : PMF Bytes) (w₀ w₁ : Bytes) : Plan S Bytes :=
  setup D fun pk => stealing fun r => do
      let .ok (m, p, stale) ← (Script.own (do
        let k ← need .oprf (← call (.oprf (.validate pk kref)))
        verify (shOf W) (web₀ kref k) [] w₀ (some r))).run | pure w₁
      let .ok resp ← (op (.send [] m net₀) : Plan S (Except Err Bytes)) | pure w₁
      let .ok _ ← (Script.own (verified p stale resp)).run | pure w₁
      pure w₀

theorem guessing_online {off p₀ D w₀ w₁} (hD : Dict 2 p₀ D) (t : Tells W kref w₀ w₁)
    (one : ∀ k k' sk, W.Pair k sk → W.Pair k' sk → W.F k = W.F k') :
    (guessing (shOf W) rates₀ off 1 p₀).play S hard ((online W kref D w₀ w₁).adv hard f) =
      D.map fun x => decide (x = w₀ ∨ x = w₁) := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, online, setup, from_draw]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce q c cl A m p l ln sm _
  refine steal_then ?_
  generalize he : encloseF W.H (rwOf W kref ck hd w) (ctx []) _ nonce = env
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  have first : Ok (Live W kref Mk) (do
      let k ← need .oprf (← call (.oprf (.validate pk kref)))
      verify (shOf W) (web₀ kref k) [] w₀ (some (recOf kref hd env))) fun a => ∃ k L, W.Pair k sk ∧
      AskedL W k (tagOf hd) (hashF W.H num(digestBytes) "input" [w₀]) L ∧ L.length = 1 ∧ a = (msgL kref hd L,
        ⟨[], hashF W.H num(digestBytes) "input" [w₀], tagOf hd, ⟨kref, hd, costs, env⟩, waits W L⟩, false) := by
    refine (Ok.call _).bind fun o ho => ?_
    obtain ⟨k, rfl, pk⟩ := ho sk m rfl
    exact .step (.need rfl) ((verify_okL h.short k [] w₀ l le).mono fun _ ⟨L, a, e⟩ => ⟨k, L, pk, a, e⟩)
  refine (Runs.party (fun _ => rfl) first).bind ?_
  rintro _ _ ⟨⟨_, rfl, k, L, pk', a, n1, rfl⟩, rfl⟩
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n1
  refine stepR (send_ok h.short (m := 2) (k₀ := ck) (by exact ⟨rfl, rfl, p, sm⟩) pk' (by decide) l a) ?_
  rintro _ _ ⟨rs, q', c', cl', r, -, e⟩
  cases e
  refine (Runs.party (fun _ => rfl) (checked_ok pk' a r)).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  have fair : ∀ s : Site S.CK S.St S.SK, s.asked = (kref, tagOf hd, y.1) :: A.reverse → s.mine = A → s.online ≤ 1 := by
    intro s e₁ e₂
    rw [Site.online, e₁, e₂]
    refine (List.Nodup.subperm (l₂ := [(kref, tagOf hd, y.1)]) ((List.nodup_dedup _).filter _) fun x hx => ?_).length_le
    simp only [List.mem_filter, List.mem_dedup, List.mem_cons, List.mem_reverse, decide_eq_true_eq] at hx
    simpa using hx.1.resolve_right hx.2.1
  have win : ∀ x, (raid (shOf W) rates₀ false fun (x : Bytes) s => s.pw.map Prod.snd = some x ∧ s.Fair off 1 (1 + 1) p₀).judge x
      ({ robbed kref sk ck D w c' q' cl' A hd env zeros with asked := (kref, tagOf hd, y.1) :: A.reverse } :
        Site S.CK S.St S.SK) = decide (w = x) := fun x => by
    refine (@decide_eq_decide _ _ (_) _).2 ⟨fun e => Option.some.inj e.1, fun e => ⟨congrArg some e, ?_, by rintro _ ⟨⟩; exact hD⟩⟩
    have := fair ({ robbed kref sk ck D w c' q' cl' A hd env zeros with asked := (kref, tagOf hd, y.1) :: A.reverse }) rfl rfl
    simpa [Site.guesses, robbed, settled] using this
  generalize e : discloseF W.H (rwOf W kref k hd w₀) (ctx []) env = r
  subst he
  rcases r with _ | z
  · refine .pure ((win _).trans (decide_eq_decide.2 ⟨.inr, fun o => o.resolve_left ?_⟩))
    rintro rfl
    rw [rwOf, one k ck sk pk' p, ← rwOf] at e
    erw [discloseF_encloseF _ _ _ rfl ln] at e
    cases e
  · refine .pure ((win _).trans (decide_eq_decide.2 ⟨.inl, fun o => o.resolve_right ?_⟩))
    rintro rfl
    exact t _ _ _ _ _ _ e

theorem online_tight {off w₀ w₁} {s : Finset Bytes} {hs : s.Nonempty} (h₀ : w₀ ∈ s) (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁)
    (t : Tells W kref w₀ w₁) (one : ∀ k k' sk, W.Pair k sk → W.Pair k' sk → W.F k = W.F k') :
    (guessing (shOf W) rates₀ off 1 ((2 : ℕ) / s.card)).play S hard
      ((online W kref (PMF.uniformOfFinset s hs) w₀ w₁).adv hard f) true = (2 : ℕ) / s.card := by
  rw [guessing_online h (dict_uniform _ 2) t one, two_of h₀ h₁ ne]

/-! ### An OPRF that needs no key -/

theorem opener_ok {φ} (hφ : ∀ k, W.F k = φ) (k w) {hd e : Bytes} (l : hd.length = 32) (le : e.length = num(64 + digestBytes)) :
    Always (Live W kref Mk) (· = discloseF W.H (rwOf W kref k hd w) (ctx []) e) (opener φ w (recOf kref hd e)).run := by
  have B := live_base (z := True) W kref Mk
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
  setup D fun _ => stealing fun r => (Script.own (opener φ w r)).run >>= fun o => pure (out o)

omit h in
theorem fair_robbed {sk : S.SK} {ck : S.CK} {D w c q cl A hd env secret off g g' p} (hD : Dict g' p D) :
    (robbed kref sk ck D w c q cl A hd env secret).Fair off g g' p := by
  have : (robbed kref sk ck D w c q cl A hd env secret).online = 0 := by
    simp +contextual [robbed, settled, Site.online]
  simp only [Site.Fair, Site.guesses, this]
  simp [robbed, settled, hD]

omit h in
theorem dict_point (w : Bytes) : Dict 0 0 (PMF.pure w) := fun s e => by
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 e)]; simp [Pr]

/-- The data key is read with no guess, although the bound of the budget is `p = 0`. -/
theorem sealed_weak {φ off} (hφ : ∀ k, W.F k = φ) (w : Bytes) (b : Bool) :
    (sealed (shOf W) rates₀ off 0 0 b).play S hard
      ((offline (S := S) φ (PMF.pure w) w fun o => decide (o.toOption = some ones)).adv hard f) = PMF.pure b := by
  unfold sealed
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, offline, setup, from_draw, PMF.pure_bind]
  refine from_eq h.obeys (enrol_then h ?_)
  intro sk pk ck hd nonce q c cl A m p l ln sm n
  have ls : (if b then ones else zeros).length = 32 := by cases b <;> rfl
  refine steal_then ?_
  refine (Runs.party (fun _ => rfl) (opener_ok h hφ ck w l (length_env ls ln))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [discloseF_encloseF _ _ _ ls ln]
  have ne : zeros ≠ ones := by decide
  refine .pure ?_
  cases b <;> simp [raid, fair_robbed (dict_point w), Except.toOption, ne]

theorem sealed_weak_adv {φ off} (hφ : ∀ k, W.F k = φ) (w : Bytes) :
    let A := (offline (S := S) φ (PMF.pure w) w fun o => decide (o.toOption = some ones)).adv hard f
    adv ((sealed (shOf W) rates₀ off 0 0 false).play S hard A) ((sealed (shOf W) rates₀ off 0 0 true).play S hard A) = 1 := by
  simp [sealed_weak h hφ, adv]

/-- One of two passwords is named with certainty and no guess. -/
theorem guessing_weak {φ off p D w₀ w₁} (hφ : ∀ k, W.F k = φ) (hD : Dict 1 p D) (hs : D.support ⊆ {w₀, w₁})
    (t : Tells W kref w₀ w₁) : (guessing (shOf W) rates₀ off 0 p).play S hard
      ((offline (S := S) φ D w₀ fun o => if o.toOption.isSome then w₀ else w₁).adv hard f) = PMF.pure true := by
  unfold guessing
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, offline, setup, from_draw, ← PMF.bind_const D (PMF.pure true)]
  refine bind_congr_support _ fun w hw => from_eq h.obeys (enrol_then h ?_)
  intro sk pk ck hd nonce q c cl A m p l ln sm n
  refine steal_then ?_
  refine (Runs.party (fun _ => rfl) (opener_ok h hφ ck w₀ l (length_env rfl ln))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .pure (@decide_eq_true _ (_) ⟨?_, fair_robbed hD⟩)
  rcases hs hw with rfl | rfl
  · erw [discloseF_encloseF _ _ _ rfl ln]; rfl
  · rcases e : discloseF W.H (rwOf W kref ck hd w₀) (ctx []) _ with _ | z
    · rfl
    · exact (t _ _ _ _ _ _ e).elim

/-! ### A tag that depends on its key alone -/

/-- The record with the nonce and ciphertext of its envelope inverted. -/
def tamper (r : Bytes) : Bytes := r.take (r.length - num(64 + digestBytes)) ++ (((r.drop (r.length - num(64 + digestBytes))).take 64).map (~~~ ·) ++
  (r.drop (r.length - num(64 + digestBytes))).drop 64)

noncomputable def forge (D : PMF Bytes) : Plan S Unit :=
  setup D fun _ => stealing fun r => op (.verify cfg₀ [] (some (tamper r))) >>= fun _ =>
    op (.deliver 1 net₀) >>= fun _ => pure ()

/-- A changed record opens, with no guess. -/
theorem forging_weak {off p₀ D} (hD : Dict 0 p₀ D)
    (loose : ∀ k fs fs', hashF W.H num(digestBytes) "envelope tag" (k :: fs) = hashF W.H num(digestBytes) "envelope tag" (k :: fs')) :
    (forging (shOf W) rates₀ off 0 p₀).play S hard ((forge (S := S) D).adv hard f) = PMF.pure true := by
  unfold forging
  rw [play_from (s := ({} : Site S.CK S.St S.SK)) rfl, forge, setup, from_draw, ← PMF.bind_const D (PMF.pure true)]
  refine congrArg _ (funext fun w => from_eq h.obeys (enrol_then h ?_))
  intro sk pk ck hd nonce q c cl A m p l ln sm n
  refine steal_then ?_
  generalize he : encloseF W.H (rwOf W kref ck hd w) (ctx []) _ nonce = env
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  set env' := (env.take 64).map (~~~ ·) ++ env.drop 64 with hE
  have le' : env'.length = num(64 + digestBytes) := by simp [hE, le]
  have et : tamper (recOf kref hd env) = recOf kref hd env' := by
    have : (recOf kref hd env).length - num(64 + digestBytes) = (1 :: (BitVec.ofNat 8 kref.length :: kref) ++ hd ++ costs.bytes).length := by
      simp only [recOf, List.length_append, le]; omega
    rw [tamper, this, recOf, List.take_left, List.drop_left]; rfl
  have ne : env' ≠ env := by
    obtain _ | ⟨x, t⟩ := env
    · cases le
    · intro e
      have : ~~~x = x := (List.cons.inj e).1
      have := congrArg (·.getLsbD 0) this
      simp at this
  have opens : ∃ y, discloseF W.H (rwOf W kref ck hd w) (ctx []) env' = .ok y := by
    refine ⟨_, if_pos ⟨le', ?_⟩⟩
    rw [hE, List.drop_left' (by simp [le]), ← he, encloseF, List.drop_left' (by simp [ln]; rfl)]
    exact loose ..
  obtain ⟨y, opens⟩ := opens
  rw [et]
  refine (Runs.step (begin_ok h.short (W := W) (account := []) (x := hashF W.H num(digestBytes) "input" [w]) (k := ck) rfl
    (Φ := fun r _ kind => r = ⟨kref, hd, costs, env'⟩ ∧ kind = .named (some (recOf kref hd env')) false) ?_)).bind ?_
  · refine .step (.need rfl) (.map ((verify_okL h.short ck [] _ l le').mono ?_))
    rintro _ ⟨L, a, -, rfl⟩
    exact ⟨_, L, rfl, l, a, ⟨rfl, rfl⟩, rfl⟩
  rintro _ _ ⟨_, L, _, -, -, a, ⟨rfl, rfl⟩, e⟩
  cases e
  refine stepR (deliver_ok (b := false) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id) (m := 2) (by exact ⟨rfl, rfl, p, sm⟩) (by decide) l a (by rfl)
    (Ψ := fun o => o.2.forged ∧ o.2.Fair off 0 0 p₀) fun rs q c cl r _ => ?_)
    fun _ _ ⟨_, _, _, e⟩ => .pure (@decide_eq_true _ (_) e)
  refine Always.bind (checked_ok p a r) ?_
  rintro _ rfl
  rw [opens]
  refine .pure _ ⟨?_, ?_⟩
  · simp [robbed, settled, Except.map, Except.isOk, Except.toBool, recOf, ne]
  · simp +contextual [robbed, settled, Site.Fair, Site.guesses, Site.online, hD, or_imp]

end Sylvanite.Pw.Raid
