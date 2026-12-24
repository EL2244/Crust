import Graupel.Keygen.Whole.Witness.Runs
/-! # Key generation: honest runs, wins and controls -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Control
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {tests : Tests}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z} {ρ : Path} {d : Drawn} {f : Party → Draw} {x : Party → Party → Point}
  {K : Party × Party → Key} {P : Public}

/-! ## Paths -/
/-- A path on which the coordinator adds δ to t and returns the digit sums `sums`. -/
abbrev plain (d : Drawn) (f : Party → Draw) (x : Party → Party → Point) (K : Party × Party → Key) (P : Public) (δ : Vec 6 Fq)
    (sums : View → (Digit → Moulin.Fp) → Digit → Moulin.Fp) : Path :=
  ⟨d, f, x, K, P, δ, 0, sums, fun _ y => y⟩
theorem lists_plain (fit : Fit T N C) (h : ρ.Sizes T N C) (keeps : ρ.Keeps) (e : ρ.e = 0) (l : ρ.lists = fun _ y => y) {j}
    (hj : j ∈ honest N C) : (ρ.v30 T N C).lists j = (ρ.v29 T N C).list (ρ.point T N C j + ρ.e j) ∧ (ρ.v30 T N C).K5 T N := by
  have a (j) : (ρ.v30 T N C).lists j = ρ.listed T N C j := congrFun (congrFun₂ l _ _) j
  refine ⟨(a j).trans ((if_neg (mem_honest.1 hj).2).trans (if_pos (mem_honest.1 hj).1)),
    Path.k5 fit (Path.joined_shares fit h keeps) fun j lt => (a j).trans ?_⟩
  unfold Path.listed
  dsimp only
  rw [if_pos lt, e, Pi.zero_apply, add_zero, ite_self]
theorem keeps_same (h : ∀ v J, ρ.sums v J = J) : ρ.Keeps := fun v J d _ => congrFun (h v J) d
theorem edits_honestly (e : P.coin = d.coin) : Edits (plain d f x K P 0 fun _ J => J) honestly := by
  constructor <;> intros <;> simp only [honestly, e, add_zero, Pi.zero_apply]
/-- An honest run, where tests are the parties' own, or are left out in round 23. -/
theorem sure_honest (fit : Fit T N C) (e : P.coin = d.coin) (h : Sizes T N C d.made f P) (gives : Gives g P)
    (own : ∀ ι s j v v', (ι = 23 → d.made.bit ≠ 1) ∨ s.Passes T N C (fun _ => True) j v v' ι → (ι ≠ 23 → s.Passes T N C (fun _ => True) j v v' ι) →
      tests s j v v' ι) :
    let ρ := plain d f x K P 0 fun _ J => J
    Sure g ((Control.relay T N C F honestly).serve (answers T N C F tests d.whole) (false, Early.opening f x K, firstConfig T N C F, []))
      fun y => y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ y.2.2.2.1.log = { (firstConfig T N C F).log with pub := (ρ.v31 T N C).table } ∧
        y.2.2.2.2 = [] ∧ ∀ j ∈ honest N C, y.2.2.1.round j = 32 ∧ (State.secrets (y.2.2.2.1.state j)).share = ρ.share T N C j := by
  intro ρ
  refine sure_relay (ρ := ρ) fit gives (edits_honestly e) _ fun ι low high s mid j hj => ?_
  have all (b : ι = 23 → d.made.bit = 1) := passes (ρ := ρ) h (Path.k4_true (ρ := ρ) fit h (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _)
    mid hj low high b (fun _ => lists_plain (ρ := ρ) fit h (keeps_same (ρ := ρ) fun _ _ => rfl) rfl rfl hj) fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e
  refine own ι s j _ _ ?_ fun n => all fun c => absurd c n
  by_cases b : d.made.bit = 1
  exacts [.inr (all fun _ => b), .inl fun _ => b]
theorem sure_own (fit : Fit T N C) (e : P.coin = d.coin) (h : Sizes T N C d.made f P) (gives : Gives g P) (bit : d.made.bit = 1) :
    let ρ := plain d f x K P 0 fun _ J => J
    Sure g ((Control.relay T N C F honestly).serve (answers T N C F (own T N C) d.whole) (false, Early.opening f x K, firstConfig T N C F, []))
      fun y => y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ y.2.2.2.1.log = { (firstConfig T N C F).log with pub := (ρ.v31 T N C).table } ∧
        y.2.2.2.2 = [] ∧ ∀ j ∈ honest N C, y.2.2.1.round j = 32 ∧ (State.secrets (y.2.2.2.1.state j)).share = ρ.share T N C j :=
  sure_honest fit e h gives fun ι _ _ _ _ a b => by
    by_cases c : ι = 23
    exacts [a.elim (fun n => absurd bit (n c)) id, b c]
theorem t_true (h : ρ.Sizes T N C) : (ρ.v31 T N C).table.t = image (ρ.v31 T N C).table.A ρ.d.made.s + ρ.δ := Path.t_eq h
theorem t_false (h : ρ.Sizes T N C) (ne : ρ.δ ≠ 0) : (ρ.v31 T N C).table.t ≠ image (ρ.v31 T N C).table.A ρ.d.made.s :=
  fun e => ne (add_eq_left.1 ((t_true h).symm.trans e))

/-! ## The witnesses -/
theorem ends : Ends := fun T N C E F h1 h2 h3 h4 => by
  have fit : Fit T N C := ⟨h1, h2, h3, h4⟩
  refine ⟨rate_bits T N C, counted_ending T N C F, le_of_le_of_eq (trial_ge (tests := own T N C) Drawn.coin (fun _ => rfl) _
    fun d _ f x K P g e b h gives => (sure_own fit e h gives b).mono fun y ⟨_, _, log, _, all⟩ => ⟨fun j m => (all j m).1, ?_, ?_⟩)
    (congrArg (fun a => Host.trial { host T N C (fun _ => True) F with answer := a } N C _ _) (answer_eq T N C F))⟩
  · rw [log]; exact (t_true (ρ := plain d f x K P 0 fun _ J => J) h).trans (add_zero _)
  · exact Path.true_shares (ρ := plain d f x K P 0 fun _ J => J) fit (Path.opened_ok (ρ := plain d f x K P 0 fun _ J => J) h) rfl fun j m => (all j m).2
theorem sure_signing (pk s msg) : Sure g (signing T N pk s msg) (· = signed T N (fun z => g (.inl z)) pk s msg) := rfl
theorem sure_last {u : State T N F} {v : View} {s msg} (few : #C < T) (st : u.2.1.stored.isSome)
    (log : u.2.2.1.log = { (firstConfig T N C F).log with pub := v.table }) (o : Graupel.Control.Opens v.table.pk s) :
    Sure g ((asks T N F (signing T N v.table.pk s msg)).serve (answers T N C F tests d.whole) u)
      fun r => Sure g ((host T N C (fun _ => True) F).last r.1 r.2.2) id := by
  refine (sure_asks (sure_signing v.table.pk s msg) u).mono ?_
  rintro ⟨_, u⟩ ⟨rfl, rfl⟩
  have e : v.table = u.2.2.1.log.pub := by rw [log]
  refine sure_map.2 (Sure.via (g := fun z => g (.inl z)) (fun _ => rfl) ?_)
  rw [e] at o ⊢
  exact (sure_goal few (by rw [log]) o _).mono fun _ v => ⟨st, v⟩
theorem opens_at (hd : d ∈ Drawn.law.support) (h : Sizes T N C d.made f P) :
    Graupel.Control.Opens ((plain d f x K P 0 fun _ J => J).v31 T N C).table.pk (modq d.made.s.1) := by
  have := opens (Trials.made_mem hd) ((plain d f x K P 0 fun _ J => J).v31 T N C).table.ρ ((plain d f x K P 0 fun _ J => J).v31 T N C).table.A
  rwa [← add_zero (image _ _), ← t_true (ρ := plain d f x K P 0 fun _ J => J) h] at this
theorem sure_then (fit : Fit T N C) (e : P.coin = d.coin) (h : Sizes T N C d.made f P) (gives : Gives g P) (bit : d.made.bit = 1)
    (s : View → Vec 5 Fq) (msg) (o : let v := (plain d f x K P 0 fun _ J => J).v31 T N C; Graupel.Control.Opens v.table.pk (s v)) :
    Sure g ((Control.relay T N C F honestly >>= fun v => asks T N F (signing T N v.table.pk (s v) msg)).serve
      (answers T N C F (own T N C) d.whole) (false, Early.opening f x K, firstConfig T N C F, []))
      fun r => Sure g ((host T N C (fun _ => True) F).last r.1 r.2.2) id :=
  sure_serve_bind.2 ((sure_own fit e h gives bit).mono fun y u =>
    sure_last (u := y.2) (v := y.1) fit.few u.2.1 (u.2.2.1.trans (by rw [u.1])) (by rw [u.1]; exact o))
theorem nu_host : (host T N C (fun _ => True) F).ν = dist := funext fun z => by cases z <;> rfl
theorem won : Won := fun T N C E F h1 h2 h3 h4 msg => by
  refine ⟨counted_forging T N C F msg, (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (host T N C (fun _ => True) F) N C _).symm)⟩
  refine (chance_ge id (forging T N C F msg) fun d hd f x K P g e b h gives => ?_).trans_eq (congrArg _ (funext fun d => ?_))
  · exact sure_then (f := f) ⟨h1, h2, h3, h4⟩ e h gives b (fun v => epsilon (Graupel.Control.Opens v.table.pk)) msg
      (epsilon_spec (p := Graupel.Control.Opens _) ⟨_, opens_at (f := f) (x := x) (K := K) hd h⟩)
  · rw [nu_host]; symm
    iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
    rfl
theorem noMasks : NoMasks := fun T N C E F h1 h2 h3 h4 msg => by
  refine ⟨counted_reading T N C F msg, (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (bare T N C F) N C _).symm)⟩
  refine (chance_ge unmasked (Control.reading T N C F msg) fun d hd f x K P g e b h gives => ?_).trans_eq (congrArg _ (funext fun d => ?_))
  · rw [reading_eq]
    have seen : (pairOf ((plain d (unmasked ∘ f) x K P 0 fun _ J => J).v31 T N C).opened).1 = d.made.s.1 := funext fun i =>
      (congrFun (Path.opened_eq (ρ := plain d (unmasked ∘ f) x K P 0 fun _ J => J) h) _).trans ((Path.seen_opened _).trans
        ((congrArg (_ - ·) (sum_eq_zero fun _ _ => rfl)).trans (sub_zero _)))
    refine sure_then ⟨h1, h2, h3, h4⟩ e h gives b (fun v => modq (pairOf v.opened).1) msg ?_
    dsimp only
    rw [seen]
    exact opens_at (f := unmasked ∘ f) (x := x) (K := K) hd h
  · rw [show (bare T N C F).ν = dist from nu_host (T := T) (N := N) (C := C) (F := F), show Early.known N C (bare T N C F) d.whole =
      Early.known N C (host T N C (fun _ => True) F) d.whole from funext fun x => funext fun _ => by cases x <;> rfl]
    symm
    iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
    rfl

/-! ## The controls on tests -/
theorem noBits : NoBits := fun T N C E F h1 h2 h3 h4 =>
  ⟨rate_keys T N C, trial_ge Drawn.coin (fun _ => rfl) _ fun d _ f x K P g e b h gives =>
    (sure_honest ⟨h1, h2, h3, h4⟩ e h gives fun ι _ _ _ _ _ c => by
      unfold cut; split_ifs with n
      exacts [trivial, c n]).mono fun y ⟨_, _, _, _, all⟩ => ⟨fun j m => (all j m).1, b⟩⟩
theorem noCheck : NoCheck := fun T N C E F h1 h2 h3 h4 δ ne => by
  have fit : Fit T N C := ⟨h1, h2, h3, h4⟩
  refine trial_ge Drawn.coin (fun _ => rfl) _ fun d _ f x K P g e b h gives => ?_
  let ρ := plain d f x K P δ falseDigits
  refine (sure_relay (ρ := ρ) fit gives ?_ _ fun ι low high s mid j hj => ?_).mono fun y ⟨_, _, log, _, all⟩ =>
    ⟨fun j m => (all j m).1, by dsimp only; rw [log]; exact t_false (ρ := ρ) h ne⟩
  · constructor <;> intros <;> first | rfl | (simp only [falseSums, ρ, e])
  · unfold cut; split_ifs with n
    · subst n; exact mid.echo (by decide)
    · exact passes (ρ := ρ) h (Path.k4_false (ρ := ρ) fit h rfl) mid hj low high (fun _ => b)
        (fun _ => lists_plain (ρ := ρ) fit h (Path.keeps_false (ρ := ρ) rfl) rfl rfl hj) fun c => absurd c n
theorem noCoins : NoCoins := fun T N C E F h1 h2 h3 h4 ω => by
  have fit : Fit T N C := ⟨h1, h2, h3, h4⟩
  refine trial_ge (fun d => update d.coin 2 ω) (fun _ => rfl) _ fun d _ f x K P g e b h gives => ?_
  have two : P.coin 2 = ω := by rw [e]; rfl
  refine sure_serve_bind.2 ((sure_asks (P := (· = P.weights)) (two ▸ gives.weights) _).mono ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  have δ := epsilon_spec (unseen P.weights)
  let ρ := plain d f x K P (epsilon fun δ => δ ≠ 0 ∧ ∀ c, ∑ r, P.weights.2.1 c r * δ r = 0) fun _ J => J
  refine (sure_relay (ρ := ρ) fit gives ?_ _ fun ι low high s mid j hj => ?_).mono fun y ⟨_, _, log, _, all⟩ =>
    ⟨fun j m => (all j m).1, by dsimp only; rw [log]; exact t_false (ρ := ρ) h δ.1⟩
  · constructor <;> intros <;> first | rfl | (simp only [ρ, e]; rfl)
  · unfold cut; split_ifs with n
    · subst n
      refine ⟨mid.echo (by decide), ?_⟩
      rw [mid.held]
      exact (congrArg₂ (· + ·) (Path.check_long (ρ := ρ) fit fun _ _ => rfl) (sum_eq_zero fun _ _ => rfl)).trans (add_zero _)
    · exact passes (ρ := ρ) h (Path.k4_true (ρ := ρ) fit h (fun _ _ => rfl) δ.2) mid hj low high (fun _ => b)
        (fun _ => lists_plain (ρ := ρ) fit h (keeps_same (ρ := ρ) fun _ _ => rfl) rfl rfl hj) fun c => absurd c n
/-- The path on which y is added to the points of party j. -/
abbrev shifted (d : Drawn) (f : Party → Draw) (x : Party → Party → Point) (K : Party × Party → Key) (P : Public) (j : Party) (y : Point) : Path :=
  ⟨d, f, x, K, P, 0, fun i => if i = j then y else 0, fun _ J => J, fun v l => update l j (l j - v.list y)⟩
theorem sure_shifted (fit : Fit T N C) (e : P.coin = d.coin) (b : d.made.bit = 1) (h : Sizes T N C d.made f P) (gives : Gives g P) {j}
    (hj : j ∈ honest N C) (y : Point) :
    Sure g ((Control.relay T N C F (falseList j y)).serve (answers T N C F (cut T N C 29 fun _ _ _ v' => v'.K5 T N) d.whole)
      (false, Early.opening f x K, firstConfig T N C F, [])) fun z => z.2.2.1.stored.isSome ∧ ∀ i ∈ honest N C, z.2.2.1.round i = 32 ∧
        (State.secrets (z.2.2.2.1.state i)).share = (shifted d f x K P j y).share T N C i := by
  let ρ := shifted d f x K P j y
  refine (sure_relay (ρ := ρ) fit gives ?_ _ fun ι low high s mid i hi => ?_).mono fun _ ⟨_, st, _, _, all⟩ => ⟨st, all⟩
  · constructor <;> intros <;> first | rfl | (simp only [falseList, ρ, e, add_zero])
  · unfold cut; split_ifs with n
    · subst n
      refine Path.k5 (ρ := ρ) fit (Path.joined_shares (ρ := ρ) fit h (keeps_same (ρ := ρ) fun _ _ => rfl)) fun k lt => ?_
      show update (ρ.listed T N C) j (ρ.listed T N C j - (ρ.v29 T N C).list y) k = _
      unfold Path.listed
      by_cases c : k = j
      · subst c
        dsimp only [ρ]
        rw [update_self, if_neg (mem_honest.1 hj).2, if_pos lt, if_pos rfl, list_add, add_sub_cancel_right]
      · dsimp only [ρ]
        rw [update_of_ne c, if_pos lt, if_neg c, add_zero, ite_self]
    · exact passes (ρ := ρ) h (Path.k4_true (ρ := ρ) fit h (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _) mid hi low high (fun _ => b)
        (fun c => absurd c n) fun _ => Path.check_all (ρ := ρ) fit (fun _ _ => rfl) e
theorem noOwnList : NoOwnList := fun T N C E F h1 h2 h3 h4 many j hj y ne =>
  trial_ge Drawn.coin (fun _ => rfl) _ fun d _ f x K P g e b h gives => (sure_shifted ⟨h1, h2, h3, h4⟩ e b h gives hj y).mono
    fun _ ⟨_, all⟩ => ⟨fun j m => (all j m).1, Path.false_shares (ρ := shifted d f x K P j y) ⟨h1, h2, h3, h4⟩
      (Path.opened_ok (ρ := shifted d f x K P j y) h) many hj ne rfl fun j m => (all j m).2⟩
end Graupel.Keygen.Whole.Relay
