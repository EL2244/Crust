import Sylvanite.Witness.Passwords.RaidToy
import Sylvanite.Spec.Passwords.HardenArgon
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-!
The game with Argon2id as a random oracle is not empty. After a corruption, one call of Argon2id tests one password
and counts one, and the hash queries around it count nothing.
-/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Final Final.Model Harden
open Recover
variable [Channel]

/-- The function agrees with the table. -/
def Ext (t : ArgTable) (h : Stretch → Bytes → Bytes → Bytes) : Prop := ∀ a v, t.get a = some v → h a.1 a.2.1 a.2.2 = v
theorem ext_fill (t : ArgTable) : Ext t fun c s y => (t.get (c, s, y)).getD [] := fun _ _ e => by simp [e]

theorem ext_ro {a t o} (ho : o ∈ (ro (fun _ => bytes num(digestBytes)) a t).support) {h} (e : Ext o.2 h) :
    Ext t h ∧ h a.1 a.2.1 a.2.2 = o.1 := ⟨fun _ _ g => e _ _ (ro_le _ ho _ _ g), e _ _ (ro_get _ ho)⟩

theorem argon_always {K St SK α} {P₀ : ∀ q : Call K St SK, q.Ans → Prop} {P : _ → ∀ q : Call K St SK, q.Ans → Prop}
    (h₀ : ∀ h q r, (∀ c a y, q ≠ .hard c a y) → P₀ q r → P h q r) (h₁ : ∀ h c a y, P h (.hard c a y) (h c a y))
    {Φ : _ → α → Prop} (c : Hon K St SK α) (t) (hc : ∀ h, Ext t h → Always (P h) (Φ h) c) :
    Always P₀ (fun o => ∀ h, Ext o.2 h → Φ h o.1) (c.sim withArgon t) := by
  induction c generalizing t with
  | pure a => exact .pure _ fun h e => by cases hc h e; assumption
  | sample p k ih => exact .sample _ _ fun b hb => ih b t fun h e => by cases hc h e with | sample _ _ g => exact g b hb
  | query q k ih =>
    have inv : ∀ h, Ext t h → ∀ r, P h q r → Always (P h) (Φ h) (k r) := fun h e => by
      cases hc h e with | query _ _ g => exact g
    cases q with
    | hard c a y => exact .sample _ _ fun o ho => ih o.1 o.2 fun h e => inv h (ext_ro ho e).1 _ ((ext_ro ho e).2 ▸ h₁ h c a y)
    | _ => exact .query _ _ fun r hr => ih r t fun h e => inv h e r (h₀ _ _ _ nofun hr)

variable {Leak : Type} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}
  {W : Works S.CK S.St S.SK} {kref : Bytes} {Mk : S.SK → Bytes → Prop}

abbrev PlanA (S : Scheme Bytes H Leak) := Script S.CK S.St S.SK (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes)
def raid' (q : Op) : PlanA S q.Ans := Script.op (RG := SumR Op.Ans fun _ => Bytes) (.inl q)
def stretch' (a : Arg) : PlanA S Bytes := Script.op (RG := SumR Op.Ans fun _ => Bytes) (.inr a)

/-- Tests `w₀` on the stolen record with the secret key `e`, if `test`; else only hashes. -/
noncomputable def trial (φ : Bytes → Bytes → Bytes → Bytes) (test : Bool) (w₀ w₁ e : Bytes) (r : Record) : PlanA S Bytes := do
  let .ok (x, salt) ← (Script.own (do pure (← input w₀, ← hash 32 "salt" [r.kref, tagOf r.handle]))).run | pure w₁
  if !test then pure w₁ else
  let y := φ e (tagOf r.handle) x
  let a ← stretch' (r.stretch, salt, y)
  let .ok _ ← (Script.own (do
    disclose (← hash num(digestBytes) "rw" [r.kref, tagOf r.handle, r.stretch.bytes, salt, x, y, a]) (ctx []) r.envelope)).run | pure w₁
  pure w₀

noncomputable def rest (φ : Bytes → Bytes → Bytes → Bytes) (test : Bool) (w₀ w₁ : Bytes) : PlanA S Bytes := do
  let _ ← raid' .key
  let _ ← raid' (.enrol cfg₀ [] zeros ones)
  let _ ← raid' (.deliver 0 net₀)
  let r ← raid' (.steal 0)
  let e ← raid' (.corrupt 0)
  match Record.read.all (r.getD []) with
  | .ok r => trial φ test w₀ w₁ (e.getD []) r
  | .error _ => pure w₁
noncomputable def search (φ : Bytes → Bytes → Bytes → Bytes) (test : Bool) (D : PMF Bytes) (w₀ w₁ : Bytes) : PlanA S Bytes :=
  raid' (.draw D) >>= fun _ => rest φ test w₀ w₁

/-- The calls work, and a corruption gives the secret key. -/
def Leaks (S : Scheme Bytes H Leak) (W : Works S.CK S.St S.SK) (kref : Bytes) (Mk : S.SK → Bytes → Prop)
    (q : Call S.CK S.St S.SK) (r : q.Ans) : Prop :=
  Live W kref Mk q r ∧ match q, r with | .oprf (.corrupt sk), r => r = S.secret sk | _, _ => True

theorem leaks (h : Lives S hard f W kref Mk) : Obeys S hard f (Leaks S W kref Mk) := fun q l o ho =>
  ⟨h.obeys q l o ho, by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try trivial
    cases (PMF.mem_support_pure_iff ..).1 ho; rfl⟩

theorem lift_step {α} {Φ : _ → α → Prop} {c : Hon S.CK S.St S.SK α} (t)
    (hc : ∀ h, Always (Live { W with hard := h } kref Mk) (Φ h) c) :
    Always (Leaks S W kref Mk) (fun o => ∀ h, Ext o.2 h → Φ h o.1) (c.sim withArgon t) :=
  argon_always (P := fun h => Live { W with hard := h } kref Mk) (fun h q r n e => by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact e.1 | exact (n _ _ _ rfl).elim)
    (fun _ _ _ _ => rfl) c t fun h _ => hc h

theorem op_step {α} {g : Game Op Op.Ans α} {q s t} {Φ : _ → _ → Prop}
    (hc : ∀ h, Always (Live { W with hard := h } kref Mk) (Φ h) (g.step q s)) :
    Runs g.stretched (Leaks S W kref Mk) (fun a u => ∀ h, Ext u.2 h → Φ h (a, u.1)) (raid' q) (s, t) :=
  Runs.step (g := g.stretched) (q := .inl q) (Ψ := fun o => ∀ h, Ext o.2.2 h → Φ h (o.1, o.2.1)) (Always.bind (lift_step t hc) fun _ e => .pure _ e)

theorem trial_runs {φ p D w w₀ w₁ ck hd env e} (test : Bool) {s : Site S.CK S.St S.SK} {t₂}
    (hφ : φ e = W.F ck) (hD : Dict ((if test then 1 else 0) + 1) p D) (t : ∀ a, Tells { W with hard := a } kref w₀ w₁)
    (s₁ : s.pw = some (D, w)) (s₂ : s.online = 0) (s₃ : s.corrupt = [(kref, 0)]) (s₄ : s.exposed = [(kref, tagOf hd)])
    (s₅ : s.lost = false) (s₆ : s.tried = 0) (s₇ : s.secrets.map Prod.fst = [kref])
    (E : ∀ a, Ext t₂ a → ∃ nonce : Bytes, nonce.length = 32 ∧
      env = encloseF W.H (rwOf { W with hard := a } kref ck hd w) (ctx []) zeros nonce) :
    Runs (guessing (shOf W) rates₀ true (if test then 1 else 0) p).stretched (Leaks S W kref Mk)
      (fun a u => (guessing (shOf W) rates₀ true (if test then 1 else 0) p).stretched.judge a u =
        decide ((test ∧ w = w₀) ∨ w = w₁)) (trial φ test w₀ w₁ e ⟨kref, hd, costs, env⟩) (s, t₂) := by
  have B : Base (Leaks S W kref Mk) W.H W.hard := ⟨fun _ _ e => e.1, fun _ _ e => e.1, fun _ _ _ _ e => e.1⟩
  refine (Runs.party (fun _ => rfl) (Ok.step (B.hash ..) (.step (B.hash ..) (.pure (Φ := (· = (hashF W.H num(digestBytes) "input" [w₀],
    hashF W.H 32 "salt" [kref, tagOf hd]))) rfl)))).bind ?_
  rintro _ _ ⟨⟨_, rfl, rfl⟩, rfl⟩
  cases test
  · refine .pure ((@decide_eq_decide _ _ (_) _).2 ?_)
    simp [Site.Fair, Site.guesses, s₁, s₂, s₃, s₄, s₅, s₆, s₇] at hD ⊢
    exact fun _ => hD
  refine (Runs.step (Ψ := fun o => ∃ u ∈ (ro (fun _ => bytes num(digestBytes)) _ t₂).support,
    o = (u.1, { s with corrupt := s.corrupt.map (Prod.map id (· + 1)) }, u.2))
    (.sample _ _ fun u hu => .pure _ ⟨u, hu, rfl⟩)).bind ?_
  rintro _ _ ⟨⟨a, t₃⟩, hu, ⟨⟩⟩
  obtain ⟨A, hA⟩ : ∃ A, Ext t₃ A := ⟨_, ext_fill _⟩
  obtain ⟨x₂, xa⟩ := ext_ro hu hA
  obtain ⟨nonce, ln, rfl⟩ := E _ x₂
  dsimp only at xa
  have hr : rwOf { W with hard := A } kref ck hd w₀ = hashF W.H num(digestBytes) "rw" [kref, tagOf hd, costs.bytes,
      hashF W.H 32 "salt" [kref, tagOf hd], hashF W.H num(digestBytes) "input" [w₀], φ e (tagOf hd) (hashF W.H num(digestBytes) "input" [w₀]), a] := by
    rw [← xa]; simp only [rwOf, rwF, hφ]
  refine (Runs.party (Φ := (· = discloseF W.H (rwOf { W with hard := A } kref ck hd w₀) (ctx [])
    (encloseF W.H (rwOf { W with hard := A } kref ck hd w) (ctx []) zeros nonce))) (fun _ => rfl)
    (Always.bind (B.hash ..) (by rintro _ ⟨_, rfl, rfl⟩; rw [hr]; exact B.disclose ..))).bind ?_
  rintro d _ ⟨hd', rfl⟩
  have fair : ∀ x, (guessing (shOf W) rates₀ true 1 p).judge x
      ({ s with corrupt := s.corrupt.map (Prod.map id (· + 1)) } : Site S.CK S.St S.SK) = decide (w = x) := fun x => by
    refine (@decide_eq_decide _ _ (_) _).2 ?_
    have o : Site.online { s with corrupt := s.corrupt.map (Prod.map id (· + 1)) } = 0 := s₂
    simp only [Site.Fair, Site.guesses, o]
    simp [s₁, s₃, s₄, s₅, s₆, s₇] at hD ⊢
    exact fun _ => hD
  rcases d with _ | z
  · refine .pure ((fair _).trans (decide_eq_decide.2 ⟨.inr, fun o => o.resolve_left ?_⟩))
    rintro ⟨-, rfl⟩
    erw [discloseF_encloseF _ _ _ rfl ln] at hd'
    cases hd'
  · refine .pure ((fair _).trans (decide_eq_decide.2 ⟨fun e => .inl ⟨rfl, e⟩, fun o => o.elim And.right ?_⟩))
    rintro rfl
    exact (t A _ _ _ _ _ _ hd'.symm).elim

/-- With the test the adversary names either of two words within one guess; without it one word within none. -/
theorem stretched_search (h : Lives S hard f W kref Mk) {φ p D w₀ w₁} (test : Bool)
    (hφ : ∀ k sk, W.Pair k sk → φ (S.secret sk) = W.F k) (hD : Dict ((if test then 1 else 0) + 1) p D)
    (t : ∀ a, Tells { W with hard := a } kref w₀ w₁) :
    (guessing (shOf W) rates₀ true (if test then 1 else 0) p).stretched.play S hard
      (Script.adv S hard (M := fixed (R := H) f) (search φ test D w₀ w₁)) =
      D.map fun x => decide ((test ∧ x = w₀) ∨ x = w₁) := by
  rw [play_from (s := (({} : Site S.CK S.St S.SK), [])) rfl]
  have : from' S hard f (guessing (shOf W) rates₀ true (if test then 1 else 0) p).stretched (search φ test D w₀ w₁) ({}, []) =
      D.bind fun w => from' S hard f (guessing (shOf W) rates₀ true (if test then 1 else 0) p).stretched
        (rest φ test w₀ w₁) ({ pw := some (D, w) }, []) := by
    simp only [from', Model.run, fixed, PMF.pure_bind, ← PMF.map_bind]
    rfl
  refine this.trans (congrArg _ (funext fun w => from_eq (leaks h) ?_))
  refine (op_step fun a => key_ok (W := { W with hard := a }) (b := false) rfl rfl).bind ?_
  rintro _ ⟨s, t₁⟩ e
  obtain ⟨sk, pk, ck, m, pr, e⟩ := e _ (ext_fill _)
  cases e
  refine (op_step fun a => enrol_ok (W := { W with hard := a }) (b := false) h.short rfl rfl rfl rfl).bind ?_
  rintro r ⟨s, t₂⟩ E
  obtain ⟨hd, L, l, ak, -, e⟩ := E _ (ext_fill t₂)
  cases e
  have ak : ∀ a, AskedL { W with hard := a } ck (tagOf hd) (hashF W.H num(digestBytes) "input" [w]) L := fun a =>
    ⟨fun b m => by obtain ⟨⟩ := ak.all b m; constructor <;> assumption, ak.len⟩
  let Ψ a (o : Site S.CK S.St S.SK) := ∃ nonce q c cl, nonce.length = 32 ∧ o = settled kref sk ck D w c q cl
    (asksOf kref (tagOf hd) L) hd (encloseF W.H (rwOf { W with hard := a } kref ck hd w) (ctx []) zeros nonce) zeros
  refine Runs.bind (op_step (q := .deliver 0 net₀) (Φ := fun a o => ∃ resp y, o.1 = Except.ok (resp, y) ∧ Ψ a o.2) fun a => ?_) ?_
  · dsimp only [guessing, raid]
    refine deliver_ok (W := { W with hard := a }) (b := false) (Mk := Mk) (z := True) (sk := sk) h.short (fun _ _ => id)
      (m := 0) (by exact ⟨rfl, rfl, pr, small₀⟩) (by decide) l (ak a) (by rfl) (Ψ := fun o => Ψ a o.2) fun rs q c cl r _ => ?_
    refine Always.bind (enrolled_ok h.short pr rfl (ak _) r) ?_
    rintro _ ⟨_, rfl, nonce, ln, rfl⟩
    exact .pure _ ⟨nonce, q, c, cl, ln, by simp [settled, Except.toOption, Except.isOk, Except.toBool, Web.blank, web₀]⟩
  rintro r ⟨s, t₃⟩ E
  obtain ⟨_, _, -, nonce, q, c, cl, ln, e⟩ := E _ (ext_fill t₃)
  dsimp only at e
  subst e
  generalize he : encloseF W.H _ (ctx []) zeros nonce = env at E
  have le : env.length = num(64 + digestBytes) := he ▸ length_env rfl ln
  refine (Runs.step (Ψ := fun o : Option Bytes × Site S.CK S.St S.SK × ArgTable => o = (some (recOf kref hd env),
      robbed kref sk ck D w c q cl (asksOf kref (tagOf hd) L) hd env zeros, t₃)) (.pure _ (by rfl))).bind ?_
  rintro _ _ ⟨⟩
  refine (Runs.step (Ψ := fun o : Option Bytes × Site S.CK S.St S.SK × ArgTable => o = (some (S.secret sk),
      { robbed kref sk ck D w c q cl (asksOf kref (tagOf hd) L) hd env zeros with corrupt := [(kref, 0)] }, t₃))
    (.query _ _ fun r hr => .pure _ (by rw [show r = _ from hr.2]; rfl))).bind ?_
  rintro _ _ ⟨⟩
  erw [read_rec h.short l le]
  refine trial_runs test (hφ ck sk pr) hD t rfl (by simp [Site.online, robbed, settled]; tauto) rfl rfl rfl rfl rfl fun a x => ?_
  obtain ⟨_, _, -, nonce', _, _, _, ln', e⟩ := E _ x
  have e := congrArg (fun o : Site S.CK S.St S.SK => Record.read.all ((o.made.map (·.record)).headD [])) e
  erw [read_rec h.short l le, read_rec h.short l (length_env rfl ln')] at e
  exact ⟨nonce', ln', (Record.mk.inj (Except.ok.inj e)).2.2.2⟩

/-- On the toy scheme, for a password uniform in `s`: under some hash function, one call of Argon2id and a last guess win
with probability `2 / |s|`. -/
theorem stretched_tight (ver : Bool) {w₀ w₁} {s : Finset Bytes} {hs : s.Nonempty} (h₀ : w₀ ∈ s) (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁)
    (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) : ∃ f,
    (guessing (shOf (toyV ver f hard)) rates₀ true 1 ((2 : ℕ) / s.card)).stretched.play (toy false some) hard
      (Script.adv (toy false some) hard (M := fixed (R := H) f) (search (S := toy false some) (fun _ _ _ => [0]) true (PMF.uniformOfFinset s hs) w₀ w₁)) true =
      (2 : ℕ) / s.card := by
  obtain ⟨f, e⟩ := exists_echo 4
  refine ⟨f, ?_⟩
  erw [stretched_search (toy_lives ver f hard) true (fun _ _ _ => rfl) (dict_uniform _ 2) fun a _ _ _ _ _ _ d => by
    erw [e.closed] at d
    · cases d
    · simpa [rwOf, rwF, toyV, toyW, e.rw, e.input, norm_eq l₀, norm_eq l₁] using ne]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFinset_apply,
    ← Finset.card_pair ne]
  congr 3
  ext x
  simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Finset.mem_insert,
    Finset.mem_singleton, true_and]
  exact ⟨And.right, fun e => ⟨by rcases e with rfl | rfl <;> assumption, e⟩⟩

end Sylvanite.Pw.Raid.Argon
