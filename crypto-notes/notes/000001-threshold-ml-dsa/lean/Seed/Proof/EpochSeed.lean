import Seed.Proof.EpochSeedAsk
/-! # From the true tail and seeds to fresh ones -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}
open Session.Frame (Safe Coined Ruled)
variable {z : w.seed.Draws Y} {g : Option (w.Fresh Y)} {e : w.Rest Lb} {real : Bool} {σ s : w.State Lb} {t :
    w.seed.State}

theorem relay_eq (x : w.seed.Call) (hx : ∀ r v, x ≠ .testTail r v) (t t' : w.seed.State) :
    relay g x (Session.Frame.reply z t real t' x) = Session.Frame.reply (put z g) t (real && g.isNone) t' x := by
  cases x
  case testTail => exact absurd rfl (hx _ _)
  case testSeed r u =>
    simp only [relay, Session.Frame.reply]
    cases t.record r with
    | none => rfl
    | some D =>
      simp only [Option.bind_some]
      cases g <;> cases real <;> split_ifs <;> first | rfl | contradiction
  all_goals rfl
theorem Rel.taken (h : Rel z σ s t) {r} {θ θ' : Left R} (e : θ'.1 = θ.1) (x : w.keys.Call) :
    Taken r s θ' x ↔ Taken r σ θ x := by
  cases x <;> simp only [Taken, h.keys, h.book.1, h.seed, e]
theorem law_tailAt0 {τ r u} (h : Named (w := w) t τ r u) (θ : Left R) (v : R) :
    lawWith (fun y t => .pure (onS z real y t)) (tailAt0 r u v) t =
      .pure (fun i => (now (!real) (put z g) t r u θ).2.1 0 (v, i), t) := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 h.record
  unfold tailAt0
  split_ifs with c
  · subst c
    have := step_idle (z := z) (t := t) (x := .testTail r (w.row v)) (by
      simp only [Session.Frame.Book.move, insert_eq_of_mem h.test, ite_self]) nofun nofun
    rw [lawWith_map, law_ask, PMF.pure_map, onS, this]
    simp only [Session.Frame.reply, hD, Option.bind_some, if_pos h.test, now, trueTails, Option.map_some,
        Option.getD_some]
    cases real <;> simp [put, tails, Session.Frame.value]
  · have := step_idle (z := z) (t := t) (x := .tail r (w.row v)) (by
      simp only [Session.Frame.Book.move, insert_eq_of_mem (h.tails v c), ite_self]) nofun nofun
    rw [lawWith_map, law_ask, PMF.pure_map, onS, this]
    simp only [Session.Frame.reply, hD, Option.bind_some, if_pos (h.tails v c), now, trueTails, Option.map_some,
      Option.getD_some, c, and_false, if_false]
    rfl
theorem law_pointAt (r) (j : Zp) : lawWith (fun y t => .pure (onS z real y t)) (pointAt r j) t =
    .pure (if j ∈ w.seed.exposedIn t.book.exposedTail r then trueTails t r j else 0, t) := by
  rw [pointAt, lawWith_map, law_ask, PMF.pure_map, onS, step_idle (x := .tailPoint r j) rfl nofun nofun]
  simp only [Session.Frame.reply, trueTails]
  cases t.record r <;> split_ifs <;> rfl
theorem exposed_step {θ : Left R} {d : w.keys.Draws} {τ : w.keys.State} (x : w.keys.Call) {j}
    (hj : j ∈ (Game.step (w := w.game θ) d τ false x).exposed) : j ∈ τ.exposed ∨ (x = .corrupt j ∧ j ∉ τ.wiped ∪
        θ.1) := by
  cases x <;> simp only [Game.step] at hj <;> (try split_ifs at hj) <;> (try exact .inl hj)
  · rename_i a _
    simp only [mem_insert, mem_union, not_or] at a hj ⊢
    rcases hj with rfl | hj
    · exact .inr ⟨rfl, a.1.1, a.2⟩
    · exact .inl hj
  · rw [(Game.record_same _ _).2.1, (Game.le_before false _ _).2.1] at hj
    exact .inl hj

theorem host_seal (e : w.Rest Lb) (x : Timelock.Call Lb C) : ∃ (φ : Option Setup.Vals → Timelock.Held Lb → x.Reply)
    (ψ : Option Setup.Vals → Timelock.Held Lb → Timelock.Held Lb), ∀ seeds (z : w.seed.Draws Y) (σ : w.State Lb),
      host false seeds (z, e) (.seal x) σ = (φ (values σ) σ.held, { σ with held := ψ (values σ) σ.held }) := by
  by_cases c : x = .start
  · subst c
    exact ⟨fun _ _ => (0, none), fun _ h => h, fun _ _ _ => rfl⟩
  · refine ⟨fun v h => let a := v.getD 0; let ek := (((secret a.1).map (w.kem.keyOf (rho a.2))).map (·.1)).getD 0
      Timelock.answer w.kem a.1 a.2 ek.2 (w.kem.encaps ek e.2.1) e.2.2.1 e.2.2.2 h x,
      fun v h => if (secret (v.getD 0).1).isSome then x.step h else h, fun _ _ _ => ?_⟩
    cases x <;> first | exact absurd rfl c | rfl
theorem values_eq (σ : w.State Lb) :
    values σ = (σ.named.map (·.2.1)).bind fun u => σ.keys.secret.join.map (valsOf · u) := by
  unfold values
  cases σ.named <;> rfl

theorem Rel.step (hw : w.Ok N B B' ε η η') (h : Rel z σ s t) (x : w.Call Lb) : ∃ s' t',
    lawWith (fun y t => .pure (onS z real y t)) (answer g e x s) t =
      .pure (((hostNow (real && g.isNone) (!real) (put z g, e) x σ).1, s'), t') ∧
      Rel z (hostNow (real && g.isNone) (!real) (put z g, e) x σ).2 s' t' := by
  obtain rfl := h.seed
  obtain ⟨xs, hxs⟩ := h.path
  cases x with
  | seed x =>
    have bs : Barred s x ↔ Barred σ x := by
      unfold Barred
      rw [h.keys]
      refine or_congr Iff.rfl (exists_congr fun π => and_congr Iff.rfl ?_)
      have hn := h.named
      cases hs : s.named <;> cases hσ : σ.named <;> rw [hs, hσ] at hn <;> (try simp_all)
    simp only [answer, hostNow, onSeed, bs]
    by_cases hb : Barred σ x
    · rw [if_pos hb, if_pos hb]
      exact ⟨s, _, rfl, h⟩
    have hx : ∀ r v, x ≠ .testTail r v := fun r v e => hb (.inl (by rw [e]))
    rw [if_neg hb, if_neg hb]
    refine ⟨_, _, by rw [lawWith_map, law_ask, PMF.pure_map, relay_eq x hx]; rfl, rfl, ⟨x :: xs, by rw [hxs]; rfl⟩, ?_,
      Session.Frame.track_step h.book real x, ?_, ?_, ?_, fun a => ?_, fun n hn => (h.set n hn).step x⟩
    · rw [Session.Frame.book_step]; exact h.ruled.step x
    · exact h.keys
    · exact h.held
    · exact h.named
    · rw [Session.Frame.book_step, (σ.seed.book.step_mono x).2.2.2 hx, h.unset a]
  | start r u =>
    have c : (s.named = none ∧ p.committee r.1 = w.keys.base.committee ∧ p.f r.1 = f ∧ (∃ j, Coined s.seed r j false) ∧
        (r, w.row u) ∈ (s.seed.book.step Safe (.testTail r (w.row u))).tailTests ∧ Owned s.seed.book r) ↔ (σ.named =
            none ∧
        p.committee r.1 = w.keys.base.committee ∧ p.f r.1 = f ∧ σ.seed.record r ≠ none ∧
        (r, w.row u) ∈ (Session.Frame.step z σ.seed Safe (.testTail r (w.row u))).book.tailTests ∧
        Owned σ.seed.book r) := by
      have : s.named = none ↔ σ.named = none := by
        rw [← Option.map_eq_none_iff, h.named, Option.map_eq_none_iff]
      rw [this, h.book.1, hxs, Session.Frame.record_iff hw.seed, ← hxs]
      simp only [Coined, h.book.2]
      rfl
    simp only [answer]
    change ∃ s' t', _ = PMF.pure (((start z r σ u).1, s'), t') ∧ Rel z (start z r σ u).2 s' t'
    unfold start
    dsimp only
    split_ifs with c1 c2 c2
    · have t0 : (Session.Frame.step z σ.seed Safe (.testTail r (w.row u))).book.tailTests = {(r, w.row u)} := by
        have := c2.2.2.2.2.1
        change _ ∈ (σ.seed.book.step Safe _).tailTests at this
        change (σ.seed.book.step Safe _).tailTests = _
        revert this
        unfold Session.Frame.Book.step
        split_ifs
        · simp only [Session.Frame.Book.move]
          split_ifs <;> simp [h.unset c2.1]
        · simp [h.unset c2.1]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := marked (z := z) (r := r) (univ.erase u).toList
        (t := Session.Frame.step z σ.seed Safe (.testTail r (w.row u))) (b := s.seed.book.step Safe (.testTail r
            (w.row u)))
        (by rw [h.book.1]; rfl) (h.book.1 ▸ h.ruled.step _) ⟨.testTail r (w.row u) :: xs, by rw [hxs]; rfl⟩
        fun v hv a => by
          rw [h.book.1] at a
          exact (mem_erase.1 (mem_toList.1 hv)).1 (hw.row.1 (congrArg Prod.snd (mem_singleton.1 (t0 ▸ a))))
      apply Exists.intro
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [lawWith_seq, law_ask, PMF.pure_bind, lawWith_seq, law_marks, PMF.pure_bind]
        exact rfl
      refine ⟨rfl, a4, a5, ⟨a1, h.book.2.trans a2.symm⟩, rfl, h.held, ?_, nofun, ?_⟩
      · refine congrArg (fun H => some (r, u, _, H)) (filter_congr fun j _ => ?_)
        have := kept_iff hw (hxs ▸ c2.2.2.2.1) j
        rw [← hxs] at this
        rw [this]
        simp only [Coined, h.book.2]
      · intro n hn
        obtain rfl : _ = n := Option.some.inj hn
        exact ⟨a6 ▸ c1.2.2.2.2.1, fun v hv => a7 v (mem_toList.2 (mem_erase.2 ⟨hv, mem_univ _⟩)), a3 ▸ c2.2.2.2.1,
          empty_subset _, calm_init _⟩
    · exact absurd (c.1 c1) c2
    · exact absurd (c.2 c2) c1
    · exact ⟨s, _, rfl, h⟩
  | keys x =>
    have hn := h.named
    simp only [answer, hostNow]
    cases e1 : σ.named with
    | none =>
      rw [e1] at hn
      rw [Option.map_eq_none_iff.1 hn]
      exact ⟨s, _, rfl, h⟩
    | some n =>
      rw [e1] at hn
      obtain ⟨⟨r', u', θ'⟩, e2, e3⟩ := Option.map_eq_some_iff.1 hn
      obtain ⟨r, u, θ⟩ := n
      simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl, e3, e4⟩ := e3
      have nm := h.set _ e1
      rw [e2]
      dsimp only
      by_cases c : Taken r' σ θ x
      swap
      · rw [if_neg c, if_neg (mt (h.taken e3 x).1 c)]
        exact ⟨s, _, rfl, h⟩
      rw [if_pos c, if_pos ((h.taken e3 x).2 c), lawWith_seq, law_gather_univ (law_tailAt0 (g := g) nm θ),
        PMF.pure_bind, lawWith_seq, law_gather_univ (law_pointAt r'), PMF.pure_bind, h.keys]
      have ex : ∀ j, j ∈ σ.keys.exposed ∨ (x = .corrupt j ∧ j ∉ σ.keys.wiped ∪ θ.1) →
          j ∈ w.seed.exposedIn σ.seed.book.exposedTail r' := by
        rintro j (a | ⟨rfl, a⟩)
        · exact nm.exposed a
        · exact c.2.1.resolve_left a
      have tr := tail_read (θ := now (!real) (put z g) σ.seed r' u' θ) (e := e.1) (θ' := (θ'.1, fun j q => if j = 0 then
          (now (!real) (put z g) σ.seed r' u' θ).2.1 0 q else (if j ∈ w.seed.exposedIn σ.seed.book.exposedTail r' then
            trueTails σ.seed r' j else 0) q, θ'.2.2)) nm.calm x (by
          cases x <;> first | exact fun _ => c | exact fun _ => c.2.2 | exact fun e => absurd rfl (e _) | exact c.elim)
        e3 e4 fun j hj => by
          by_cases a : j = 0
          · subst a; funext q; simp only [if_true]
          · funext q
            simp only [if_neg a, if_pos (ex j (hj.resolve_left a)), now, a, false_and, and_false, if_false]
      apply Exists.intro
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [← tr.1]
        exact rfl
      refine ⟨rfl, ⟨xs, hxs⟩, h.ruled, h.book, tr.2, h.held, by simp only [Option.map_some, e3, e4], nofun,
        fun n hn => ?_⟩
      obtain rfl : _ = n := Option.some.inj hn
      exact ⟨nm.test, nm.tails, nm.record, fun j hj => ex j
        (exposed_step (θ := now (!real) (put z g) σ.seed r' u' θ) (d := e.1) (τ := σ.keys) x hj),
        nm.calm.step (θ := now (!real) (put z g) σ.seed r' u' θ) (e := e.1) x⟩
  | «seal» x =>
    have hv : values s = values σ := by
      have := congrArg (Option.map (·.2.1)) h.named
      simp only [Option.map_map, Function.comp_def] at this
      rw [values_eq, values_eq, this, h.keys]
    obtain ⟨φ, ψ, k⟩ := host_seal (Y := Y) e x
    have k' : hostNow (real && g.isNone) (!real) (put z g, e) (.seal x) σ = _ := k (real && g.isNone) (put z g) σ
    refine ⟨{ s with held := ψ (values s) s.held }, σ.seed, ?_, ?_⟩
    · rw [k', answer, k, hv, h.held]
      rfl
    · rw [k']
      exact ⟨rfl, ⟨xs, hxs⟩, h.ruled, h.book, h.keys, by rw [hv, h.held], h.named, h.unset, h.set⟩

theorem bind_pair {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (I : Fintype (α × β))
    (ψ : α × β → PMF γ) : (@unif _ I _).bind ψ = (unif α).bind fun a => (unif β).bind fun b => ψ (a, b) := by
  obtain rfl : I = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
theorem law_put {γ : Type} (own : Bool) (φ : w.seed.Draws Y → PMF γ) :
    ((unif (w.seed.Draws Y)).bind fun z => (unif (w.Fresh Y)).bind fun g => φ (put z (if own then some g else none))) =
      (unif (w.seed.Draws Y)).bind φ := by
  cases own
  · exact congrArg _ (funext fun z => PMF.bind_const (unif (w.Fresh Y)) (φ z))
  · let sw : w.seed.Draws Y × w.Fresh Y ≃ w.seed.Draws Y × w.Fresh Y := Function.Involutive.toPerm
      (fun a => (put a.1 (some a.2), a.1.freshSeed)) fun _ => rfl
    calc _ = (unif (w.seed.Draws Y × w.Fresh Y)).bind fun a => φ (sw a).1 := (bind_pair _ fun a => φ (sw a).1).symm
      _ = ((unif (w.seed.Draws Y × w.Fresh Y)).map sw).bind fun a => φ a.1 := by rw [PMF.bind_map]; rfl
      _ = _ := by
        rw [unif_map_equiv, bind_pair]
        exact congrArg _ (funext fun z => PMF.bind_const (unif (w.Fresh Y)) (φ z))

theorem play_toSeed (hw : w.Ok N B B' ε η η') (own real : Bool) (𝒜 : w.Adversary Y Lb) (E : Bool → Bool → Prop)
    (D : Bool → w.seed.State → Prop) : Session.Frame.play Safe real (toSeed own 𝒜 E) (fun b _ t => D b t) =
      chance (hostNow (real && !own) (!real)) {} 𝒜 fun b d σ => D (decide (E b d.2.2.2.1)) σ.seed := by
  unfold Session.Frame.play chance
  congr 2
  rw [bind_pair (α := w.seed.Draws Y) (β := w.Rest Lb)]
  refine Eq.trans ?_ (law_put own _)
  refine congrArg _ (funext fun z => ?_)
  unfold toSeed
  rw [lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun g => ?_)
  rw [lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  have := law_rel (onS z real) (answer (if own then some g else none) e)
    (hostNow (real && (if own then some g else none).isNone) (!real) (put z (if own then some g else none), e)) (Rel z)
    (fun _ _ _ x h => h.step hw x) (·.seed) (fun _ _ _ h => h.seed) 𝒜 (u := {}) (s := {}) (t := {})
    ⟨rfl, ⟨[], rfl⟩, ⟨nofun, nofun⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl, nofun⟩
  have k := congrArg (PMF.map fun r : Bool × w.seed.State => D (decide (E r.1 e.2.2.1)) r.2) this
  rw [PMF.map_comp, PMF.map_comp, show (if own then some g else none).isNone = !own by cases own <;> rfl] at k
  rw [lawWith_seq, PMF.map_bind]
  simp only [lawWith_pure, PMF.pure_map]
  exact k

theorem seed_close (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (E) (n l m : ℕ)
    (hn : 𝒜.Calls (w.on (· matches .hashPad ..) (fun _ => false) fun _ => false) n)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l)
    (hm : 𝒜.Calls (w.on (· matches .hashSeed ..) (fun _ => false) fun _ => false) m) :
    |playNow s false 𝒜 E - playNow false true 𝒜 E| ≤
      n / Fintype.card K + m / Fintype.card Zp ^ p.a + Session.Frame.split (Pr := Pr) N B η l := by
  have := (Session.Frame.claim w.seed N B ε η hw.seed).2 (toSeed (!s) 𝒜 E) n l m
    (toSeed_calls _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ E
      (by convert hn using 3 with x; cases x <;> rfl))
    (toSeed_calls _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ E
      (by convert hl using 3 with x; cases x <;> rfl))
    (toSeed_calls _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ E
      (by convert hm using 3 with x; cases x <;> rfl))
  rw [play_toSeed hw _ true 𝒜 E fun b _ => b = true, play_toSeed hw _ false 𝒜 E fun b _ => b = true] at this
  simpa only [playNow, Bool.true_and, Bool.false_and, Bool.not_not, Bool.not_true, Bool.not_false, decide_eq_true_eq]
    using this
theorem unfit_le (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (l : ℕ)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l) :
    chance (hostNow s false) {} 𝒜 (fun _ _ σ => ¬ Session.Frame.Fit σ.seed) ≤ Session.Frame.split (Pr := Pr) N B η
        l := by
  have := play_toSeed hw (!s) true 𝒜 (fun _ _ => True) fun _ t => ¬ Session.Frame.Fit t
  rw [Bool.true_and, Bool.not_not, Bool.not_true] at this
  rw [← this, Session.Frame.play_eq]
  exact Session.Frame.split_le hw.seed true _ l
    (toSeed_calls _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _
      (by convert hl using 3 with x; cases x <;> rfl))
end Seed.Epoch.Frame
