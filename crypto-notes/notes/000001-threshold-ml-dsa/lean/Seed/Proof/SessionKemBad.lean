import Seed.Proof.SessionKemHit
/-! # The game follows the refusing game on mended coins, up to the added terms -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable (kem : Kem Sd Cn EK DK Ct K) {z : Draws w Dg Y} {σ : State w Dg} {xs ys : List (KCall w Dg)} (real : Bool)
  {N : ℕ} {γ : ℝ} {y : Secrets w × Draws w Dg Y}

/-- The refusing game on the mended coins. It shows the coins as they were drawn. -/
def refusing (y : Secrets w × Draws w Dg Y) (xs : List (KCall w Dg)) : (x : KCall w Dg) → x.Reply Y
  | .game u => u.back (GW kem y.1).fr (reply (y.2.to _) (stateOf (GW kem y.1).fr y.2 xs) real
      (stateOf (GW kem y.1).fr y.2 (.game u :: xs)) (u.to _))
  | .kemCoins r i j b => if i ∈ (GW kem y.1).fr.exposedIn (kst (GW kem y.1) y.2 xs).book.exposed r then
      some (y.1.2.2 r i j b) else none
  | x => answerOf (GW kem y.1).fr real y.2 xs x
def Refused (y : Secrets w × Draws w Dg Y) (σ : State w Dg) : KCall w Dg → Prop
  | .game (.hashKey δ _ j h κ) => HidesKey (σ.to (GW kem y.1).fr) δ j h κ
  | .game (.hashStream δ i j κ) => HidesStream (σ.to (GW kem y.1).fr) δ i j κ
  | _ => False
/-- The call reads no mended coins and is not refused. -/
def Plain (y : Secrets w × Draws w Dg Y) (xs : List (KCall w Dg)) (x : KCall w Dg) : Prop :=
  (∀ ek r i j b, Op.slot ek r i j b ∈ ops (RW kem y.1) y.2 (kst (RW kem y.1) y.2 xs) x →
    (GW kem y.1).1.2.2 r i j b = y.1.2.2 r i j b) ∧ ¬ Refused kem y (kst (RW kem y.1) y.2 xs) x
def Unmended (y : Secrets w × Draws w Dg Y) (xs : List (KCall w Dg)) : Prop :=
  (∀ a, Lively kem (y.1.1 a)) ∧ ∀ x ys, x :: ys <:+ xs → Plain kem y ys x

variable {kem real}
theorem alike_plain {u : Call w Dg} (h : Plain kem y xs (.game u)) :
    Alike (RW kem y.1) (GW kem y.1) y.2 y.2.key y.2.stream xs (.game u) := by
  refine ⟨fun o ho => ?_, ?_⟩
  · suffices o.ct (GW kem y.1) = o.ct (RW kem y.1) ∧ o.key (GW kem y.1) = o.key (RW kem y.1) from
      ⟨this.1, fun _ _ _ => by rw [this.2], fun _ _ _ _ => by rw [this.2]⟩
    cases o with
    | slot ek r i j b => simp only [Op.ct, Op.key, h.1 ek r i j b ho]; exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  · cases u with
    | round π x =>
      intro m d t a e j hj
      have h2 := answer_rank e
      obtain ⟨hA, e'⟩ := kout_round e
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (answer_joins e' hj)
      have hl : ((kst (RW kem y.1) y.2 xs).mem π).last ≠ some .join := fun a => by simp [Member.rank, a,
          Step.rank] at h2
      have eJ : listOf y.2 (kst (RW kem y.1) y.2 xs) π x = ((kst (RW kem y.1) y.2 xs).mem π).joins := if_neg hl
      refine h.1 v.1 _ _ _ _ ?_
      simp only [ops]
      rw [if_pos ⟨hA, by rw [Uses, if_neg hl]; exact ⟨fun a => by simp [Member.rank, a] at h2, eJ⟩⟩, eJ]
      exact mem_insert_of_mem (mem_biUnion.2 ⟨j, tidy_kst.joins π j (by rw [hv]; rfl), by simp [hv]⟩)
    | _ => trivial
theorem kst_plain (h : ∀ x ys, x :: ys <:+ xs → Plain kem y ys x) :
    kst (GW kem y.1) y.2 xs = kst (RW kem y.1) y.2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [kst_cons, kst_cons, ih fun u ys hy => h u ys (hy.trans (List.suffix_cons _ _))]
    cases x with
    | game u =>
      have := alike_plain (h _ xs List.suffix_rfl)
      exact kstep_congr (W := RW kem y.1) (W' := GW kem y.1) tidy_kst (fun _ => rfl) this.1 this.2
    | _ => rfl
theorem refusing_eq {x : KCall w Dg} (h : ∀ u ys, u :: ys <:+ x :: xs → Plain kem y ys u) :
    refusing kem real y xs x = answerOf (RW kem y.1).fr real y.2 xs x := by
  have e1 := kst_plain h
  have e0 := kst_plain fun u ys hy => h u ys (hy.trans (List.suffix_cons _ _))
  have h0 := h x xs List.suffix_rfl
  rcases x with u | a | a | a | ⟨r, i, j, b⟩
  · have := answer_states (real := real) (W := RW kem y.1) (W' := GW kem y.1) (fun _ => rfl) e0 e1 (alike_plain h0)
    cases u with
    | hashKey δ v j i κ => exact if_neg (by rw [stateOf_eq, e0]; exact h0.2)
    | hashStream δ i j κ => exact if_neg (by rw [stateOf_eq, e0]; exact h0.2)
    | _ => exact this
  · rfl
  · simp only [refusing, answerOf, stateOf_eq, e0]
    cases a <;> rfl
  · simp only [refusing, answerOf, stateOf_eq, e0]
    rfl
  · simp only [refusing, answerOf, stateOf_eq, e0]
    rfl

theorem not_exposed {W : World w} (ht : Tidy W z σ) {π : Pr} (h2 : 2 ≤ (σ.mem π).rank)
    (h : w.point π ∉ W.fr.exposedIn σ.book.exposed (w.attempt π, (σ.mem π).joins)) : π ∉ σ.book.exposed := fun e =>
  h (mem_filter.2 ⟨ht.joins π _ (by rw [ht.own π h2]; rfl), _, ht.own π h2, fun ⟨ρ, a, _, _, b⟩ =>
    a (Sum.inl.inj (congrArg Prod.snd b) ▸ e)⟩)
/-- What a run that is not fine holds. -/
theorem not_fine (h : ¬ Unmended kem y xs) : (∃ a, ¬ Lively kem (y.1.1 a)) ∨
    (∃ c ∈ links w, ∃ ys, ys <:+ xs ∧ c.1 ∉ (kst (RW kem y.1) y.2 ys).book.exposed ∧ Made c (RW kem y.1)
      (kst (RW kem y.1) y.2 ys) ∧ Struck kem c (RW kem y.1) y.2 (linkCoins c y.1 (kst (RW kem y.1) y.2 ys)) ys) ∨
    (∃ a ∈ (univ : Finset P), ∃ x ys, x :: ys <:+ xs ∧ a ∉ (kst (RW kem y.1) y.2 ys).book.corrupt ∧
      x.key = some (y.1.2.1 a)) ∨ ∃ x ys, x :: ys <:+ xs ∧ Stray kem y ys x := by
  by_cases h0 : ∀ a, Lively kem (y.1.1 a)
  swap
  · exact .inl (not_forall.1 h0)
  obtain ⟨x, ys, hx, hp⟩ : ∃ x ys, x :: ys <:+ xs ∧ ¬ Plain kem y ys x := by
    by_contra hn
    exact h ⟨h0, fun x ys hx => by_contra fun e => hn ⟨x, ys, hx, e⟩⟩
  have ht : Tidy (RW kem y.1) y.2 (kst (RW kem y.1) y.2 ys) := tidy_kst
  right
  rcases not_and_or.1 hp with hp | hp
  · simp only [not_forall] at hp
    obtain ⟨ek, r, i, j, b, ho, hm⟩ := hp
    obtain ⟨π, u, rfl, hA, rfl, rfl, hj, hb⟩ := slot_mem ho
    have a := acts_run hA
    have own := acts_own ht hA
    rw [← kst_cons] at a
    have own' := (congrFun a.2 _).trans own
    have ex : π ∉ (kst (RW kem y.1) y.2 (.game (.round π u) :: ys)).book.exposed := by
      rw [round_book rfl]
      exact fun e => hA.1.1 (ht.owner π e)
    obtain ⟨s, hs, hf⟩ : ∃ s, target kem y.1 _ j b = some s ∧ Fails kem s (y.1.2.2 _ (w.point π) j b) := by
      by_contra hn
      exact hm (mend_eq fun s e f => hn ⟨s, e, f⟩)
    left
    cases b
    · obtain ⟨ρ, b1, b2, b3⟩ : ∃ ρ, w.attempt ρ = w.attempt π ∧ w.point ρ = j ∧
          listOf y.2 (kst (RW kem y.1) y.2 ys) π u j = some ((RW kem y.1).fr.keys ρ) := by
        by_contra hn
        rw [target, if_neg (by simp), dif_neg hn] at hs
        cases hs
      rw [target_eq b1 b2 b3] at hs
      cases hs
      subst b2
      refine ⟨(π, .inl ρ), mem_filter.2 ⟨mem_univ _, b1⟩, _, hx, ex, ⟨a.1, rfl, rfl, own', rfl, rfl, ?_⟩,
        .inl (by rw [linkCoins, runOfLink, a.2]; exact hf)⟩
      rintro _ ⟨⟩
      exact (congrFun a.2 _).trans b3
    · cases hs
      exact ⟨(π, .inr j), mem_filter.2 ⟨mem_univ _, hj⟩, _, hx, ex, ⟨a.1, rfl, rfl, own', rfl, rfl, nofun⟩,
        .inl (by rw [linkCoins, runOfLink, a.2]; exact hf)⟩
  replace hp := not_not.1 hp
  rcases x with u | _ | _ | _ | _
  rotate_left
  iterate 4 exact False.elim hp
  cases u with
  | hashKey δ v j h κ =>
    obtain ⟨r, hr, e, h1, h2⟩ := hp
    by_cases hh : h = 0
    · exact .inr (.inl ⟨_, mem_univ _, _, ys, hx, h1, congrArg some (e.trans (if_pos hh))⟩)
    replace e := e.trans (if_neg hh)
    by_cases hu : Unread (RW kem y.1) (kst (RW kem y.1) y.2 ys) (r, h, j, true)
    · exact .inr (.inr ⟨_, ys, hx, (_, r, h, j, true), congrArg (Option.map _) hr, hu, congrArg some e⟩)
    obtain ⟨π, b1, b2, b3, b4⟩ := not_not.1 fun a => hu ⟨h2, a⟩
    dsimp only at b2 b3 b4
    subst b2 b3
    have ex := not_exposed ht b1 h2
    refine .inl ⟨(π, .inr j), mem_filter.2 ⟨mem_univ _, b4⟩, _, hx, ex, ⟨b1, rfl, rfl, ht.own π b1, rfl,
        rfl, nofun⟩, ?_⟩
    refine or_iff_not_imp_left.2 fun hf => ⟨_, ys, rfl, fun a => a.elim ex (·.elim h1 fun a => by cases a.1), ?_⟩
    exact congrArg some (e.trans (congrArg (fun m => (kem.encaps _ m).2)
      (mend_eq (kem := kem) (sd := some (y.1.1 (.inr (p.party (w.attempt π) j)))) fun s e => by cases e; exact hf)))
  | hashStream δ i j κ =>
    obtain ⟨r, hr, -, ⟨d, e⟩, h1, h2, h3⟩ := hp
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 e
    replace e : κ = (kem.encaps v.1 ((GW kem y.1).1.2.2 r i j false)).2 := (congrArg Prod.snd e).symm
    by_cases hu : Unread (RW kem y.1) (kst (RW kem y.1) y.2 ys) (r, i, j, false)
    · refine .inr (.inr ⟨_, ys, hx, (v.1, r, i, j, false), ?_, hu, congrArg some e⟩)
      exact (congrArg (Option.bind · _) hr).trans (congrArg (Option.map _) hv)
    obtain ⟨π, b1, b2, b3, b4⟩ := not_not.1 fun a => hu ⟨h1, a⟩
    dsimp only at b2 b3 b4
    subst b2 b3
    have ex := not_exposed ht b1 h1
    obtain ⟨ρ, c1, c2, rfl, rfl⟩ := not_not.1 fun a => h2 (mem_filter.2 ⟨b4, v, hv, a⟩)
    refine .inl ⟨(π, .inl ρ), mem_filter.2 ⟨mem_univ _, c2⟩, _, hx, ex, ⟨b1, rfl, rfl, ht.own π b1, rfl, rfl, ?_⟩, ?_⟩
    · rintro _ ⟨⟩
      exact hv
    refine or_iff_not_imp_left.2 fun hf => ⟨_, ys, rfl, fun a => a.elim ex (·.elim c1 fun ⟨_, d, t, a1, a2⟩ =>
      h3 ⟨π, t, rfl, ?_, a2⟩), ?_⟩
    · rw [← ht.named δ _ hr, ← (ht.log π d t a1).2]
      exact a1
    · refine congrArg some (e.trans (congrArg (fun m => (kem.encaps _ m).2) (mend_eq fun s e => ?_)))
      cases (target_eq (kem := kem) (x := y.1) c2 rfl hv).symm.trans e
      exact hf
  | _ => exact False.elim hp

theorem bad_le (hN : ∀ s, #(p.committee s) ≤ N) (hγ : Spread kem γ) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α)
    (q c : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c) :
    (Tree.prob (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) 𝒜 fun _ y xs =>
      ¬ Unmended kem y xs).toReal ≤ added real kem N q c γ 𝒜 := by
  set rep := repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)
  have sum : ∀ {I : Type} (s : Finset I) (E : I → α → _ → _ → Prop) (f : I → ℝ),
      (∀ i, (Tree.prob rep 𝒜 (E i)).toReal ≤ f i) →
      (Tree.prob rep 𝒜 fun a y xs => ∃ i ∈ s, E i a y xs).toReal ≤ ∑ i ∈ s, f i := fun s E f h => by
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => Tree.prob_ne_top _ _ _)
      (Tree.prob_exists_le rep 𝒜 s E)).trans ?_
    rw [ENNReal.toReal_sum fun _ _ => Tree.prob_ne_top _ _ _]
    exact sum_le_sum fun i _ => h i
  have h1 := sum univ (fun (a : Pr ⊕ P) _ y _ => ¬ Lively kem (y.1.1 a)) (fun _ => 2 * kem.fails) fun a => by
    rw [prob_share]
    exact share_le (((Equiv.prodAssoc ..).trans ((Equiv.funSplitAt a Sd).prodCongr (.refl _))).trans
      ((Equiv.prodAssoc ..).trans (.prodComm ..))) (fun _ s => ¬ Lively kem s) fun _ => dead_le
  have h2 := sum (links w) _ _ fun l => link_le (kem := kem) (c := l) (real := real) hN 𝒜 q c hq hc
  have h3 := sum univ _ _ fun a => lasting_le kem (real := real) hN a 𝒜 q c hq hc
  have h4 := stray_le (real := real) hγ 𝒜 q hq
  refine le_trans (le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs h =>
    (not_fine h).imp_left fun ⟨a, e⟩ => ⟨a, mem_univ _, e⟩)) ((toReal_or ..).trans (add_le_add h1 ((toReal_or ..).trans
      (add_le_add h2 ((toReal_or ..).trans (add_le_add h3 h4))))))) (le_of_eq ?_)
  simp only [added, sum_const, card_univ, nsmul_eq_mul]
  ring
end Seed.Session.Real
