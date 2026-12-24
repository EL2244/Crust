import Seed.Proof.SessionKemCoins
/-! # The bound for one link, the patch of failing coins, and ciphertexts that were not made -/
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

variable {kem : Kem Sd Cn EK DK Ct K} {c : Link Pr F} {W W' : World w} {z : Draws w Dg Y} {σ σ' : State w Dg}
  {xs ys : List (KCall w Dg)} {real : Bool} {N : ℕ} {γ : ℝ}

theorem share_le {Ω A B : Type} [Fintype Ω] [Fintype A] [Nonempty A] [Fintype B] (e : Ω ≃ A × B) (E : A → B → Prop)
    {d : ℝ} (h : ∀ a, Seed.share (E a) ≤ d) : Seed.share (fun ω => E (e ω).1 (e ω).2) ≤ d := by
  rw [← Tree.mean_ind, Tree.mean, Fintype.card_congr e,
    Fintype.sum_equiv e _ (fun y : A × B => if E y.1 y.2 then (1 : ℝ) else 0) fun _ => rfl]
  refine le_trans (le_of_eq (Tree.mean_prod _)) ((Tree.mean_mono fun a => ?_).trans_eq (Tree.mean_const d))
  exact (Tree.mean_ind (E a)).trans_le (h a)
theorem prob_share {Ω Q : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (rep : Tree.Rep Ω Q R) (𝒜 : Prog Q R α)
    (E : Ω → Prop) : (Tree.prob rep 𝒜 fun _ ω _ => E ω).toReal = Seed.share E := by
  rw [Tree.prob_draws, ENNReal.toReal_div, Seed.share]
  simp only [ENNReal.toReal_natCast]
theorem toReal_or {Ω Q : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (rep : Tree.Rep Ω Q R) (𝒜 : Prog Q R α)
    (E E' : α → Ω → List Q → Prop) : (Tree.prob rep 𝒜 fun a ω xs => E a ω xs ∨ E' a ω xs).toReal ≤
      (Tree.prob rep 𝒜 E).toReal + (Tree.prob rep 𝒜 E').toReal := by
  rw [← ENNReal.toReal_add (Tree.prob_ne_top _ _ _) (Tree.prob_ne_top _ _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩) (Tree.prob_or_le ..)

theorem link_le (hN : ∀ s, #(p.committee s) ≤ N) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (q r : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls isRound r) :
    (Tree.prob (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) 𝒜 fun _ y xs =>
      ∃ ys, ys <:+ xs ∧ c.1 ∉ (kst (RW kem y.1) y.2 ys).book.exposed ∧ Made c (RW kem y.1) (kst (RW kem y.1) y.2 ys) ∧
        Struck kem c (RW kem y.1) y.2 (linkCoins c y.1 (kst (RW kem y.1) y.2 ys)) ys).toReal ≤
    |kem.cca (toCca real kem c 𝒜) true - kem.cca (toCca real kem c 𝒜) false| + kem.fails +
      Fintype.card (Pr ⊕ P) / Fintype.card Sd + 2 * (q + (N + 2) ^ 2 * r) / Fintype.card Cn +
      2 * (q + (N + 2) ^ 2 * r) / Fintype.card K := by
  rw [← Tree.prob_comp (Equiv.refl ((Secrets w × Draws w Dg Y) × Cn))]
  refine (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (struck_le 𝒜)).trans ?_
  rw [← Tree.prob_comp (Equiv.refl (Spared w Dg Y))]
  set rep := repOf real (fun ω : Spared w Dg Y => MW kem c ω.1.1.1 ω.1.2) (·.1.1.2)
  have h1 : (Tree.prob rep 𝒜 fun _ ω _ => Fails kem (ω.1.1.1.1 (c.holder w)) ω.1.2).toReal ≤ kem.fails := by
    rw [prob_share]
    exact share_le (((toBoth c).trans ((Equiv.prodAssoc ..).symm.prodCongr (.refl _))).trans
      ((Equiv.prodAssoc ..).trans (.prodComm ..))) (fun _ (d : Sd × Cn) => Fails kem d.1 d.2) fun _ => le_rfl
  have h2 : (Tree.prob rep 𝒜 fun _ ω _ => ∃ a, ω.1.1.1.1 a = ω.2.1).toReal ≤
      Fintype.card (Pr ⊕ P) / Fintype.card Sd := by
    rw [prob_share]
    refine share_le (((Equiv.refl _).prodCongr (.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
      (fun (y : ((Secrets w × Draws w Dg Y) × Cn) × Cn × K) (s : Sd) => ∃ a, y.1.1.1.1 a = s) fun y => ?_
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun s hs => ?_).trans
      (card_image_le (s := univ) (f := y.1.1.1.1)))) (Nat.cast_nonneg _)
    obtain ⟨a, ha⟩ := ((@mem_filter _ _ (_) _ _).1 hs).2
    exact mem_image.2 ⟨a, mem_univ _, ha⟩
  have h3 := Tree.guess_le rep (·.2.2.1) (fun ω g => (ω.1, ω.2.1, g, ω.2.2.2))
    (fun ω => coinsAt (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2) (fun _ _ => True) isRound ((N + 2) ^ 2) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun ω xs x => ((card_biUnion_le_card_mul _ _ 1 fun o _ => by
      cases o.coins _ <;> simp).trans_eq (mul_one _)).trans (card_ops hN x)) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩) 𝒜 q r hq hr
  have h4 := ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (flag_couple (kem := kem) (c := c) (real := real) 𝒜)
  have h5 := flag_false kem c (real := real) hN 𝒜 q r hq hr
  rw [← cca_eq] at h4 h5
  refine le_trans (le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ ?_))
    ((toReal_or ..).trans (add_le_add h1 ((toReal_or ..).trans (add_le_add h2 ((toReal_or ..).trans
      (add_le_add h3 h4))))))) ?_
  · rintro _ ω xs ⟨ys, a1, _, a2⟩
    by_cases b1 : Fails kem (ω.1.1.1.1 (c.holder w)) ω.1.2
    · exact .inl b1
    by_cases b2 : ∃ a, ω.1.1.1.1 a = ω.2.1
    · exact .inr (.inl b2)
    by_cases b3 : ω.2.2.1 ∈ Tree.seen (coinsAt (MW kem c ω.1.1.1 ω.1.2) ω.1.1.2) xs
    · obtain ⟨x, zs, e1, e2⟩ := Tree.mem_seen.1 b3
      exact .inr (.inr (.inl ⟨x, zs, e1, trivial, e2⟩))
    obtain ⟨x, zs, rfl, e⟩ := a2.resolve_left b1
    exact .inr (.inr (.inr ⟨⟨fun a _ e => b2 ⟨a, e⟩, b1⟩, b3, x, zs, a1, e⟩))
  · have := le_abs_self (kem.cca (toCca real kem c 𝒜) true - kem.cca (toCca real kem c 𝒜) false)
    push_cast
    linarith

/-! ## The patch of failing coins -/
variable (kem)
/-- At most half of all coins fail under the seed. -/
def Lively (sd : Sd) : Prop := #{m | Fails kem sd m} ≤ #{m | ¬ Fails kem sd m}
theorem exists_mend {sd : Sd} (h : Lively kem sd) : ∃ f : Cn → Cn, Set.InjOn f {m | Fails kem sd m} ∧
    ∀ m, Fails kem sd m → ¬ Fails kem sd (f m) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := {m // Fails kem sd m}) (β := {m // ¬ Fails kem sd m})
    (by rwa [Fintype.card_subtype, Fintype.card_subtype])
  refine ⟨fun m => if e : Fails kem sd m then f ⟨m, e⟩ else m, fun m e m' e' a => ?_, fun m e => ?_⟩
  · simp only [dif_pos (show Fails kem sd m from e), dif_pos (show Fails kem sd m' from e')] at a
    exact congrArg Subtype.val (f.injective (Subtype.ext a))
  · simp only [dif_pos e]
    exact (f ⟨m, e⟩).2
/-- Failing coins are sent one to one to coins that do not fail. -/
def mend (sd : Option Sd) (m : Cn) : Cn := match sd with
  | some sd => if h : Lively kem sd ∧ Fails kem sd m then (exists_mend kem h.1).choose m else m
  | none => m
variable {kem}
theorem mend_exact {sd : Sd} (h : Lively kem sd) (m : Cn) : ¬ Fails kem sd (mend kem (some sd) m) := by
  unfold mend
  dsimp only
  split_ifs with e
  · exact (exists_mend kem e.1).choose_spec.2 m e.2
  · exact fun a => e ⟨h, a⟩
theorem mend_eq {sd : Option Sd} {m : Cn} (h : ∀ s, sd = some s → ¬ Fails kem s m) : mend kem sd m = m := by
  rcases sd with _ | s
  · rfl
  · exact dif_neg fun e => h s rfl e.2
theorem card_mend (sd : Option Sd) (E : Cn → Prop) : #{m | E (mend kem sd m)} ≤ 2 * #{m | E m} := by
  rcases sd with _ | s
  · exact (by omega : ∀ n, n ≤ 2 * n) _
  rw [two_mul]
  refine (card_le_card (t := univ.filter E ∪ univ.filter fun m => (Lively kem s ∧ Fails kem s m) ∧ E
      (mend kem (some s) m))
    fun m hm => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  · have hm := (mem_filter.1 hm).2
    by_cases e : Lively kem s ∧ Fails kem s m
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e, hm⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (show mend kem (some s) m = m from dif_neg e) ▸ hm⟩)
  · refine card_le_card_of_injOn (mend kem (some s)) (fun m hm => ?_) fun m hm m' hm' e => ?_
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hm)).2.2⟩)
    · have a := (mem_filter.1 (mem_coe.1 hm)).2.1
      have b := (mem_filter.1 (mem_coe.1 hm')).2.1
      simp only [mend, dif_pos a, dif_pos b] at e
      exact (exists_mend kem a.1).choose_spec.1 a.2 b.2 e
theorem dead_le : Seed.share (fun sd => ¬ Lively kem sd) ≤ 2 * kem.fails := by
  have e : kem.fails = Tree.mean Sd fun sd => Seed.share (Fails kem sd) := by
    rw [Kem.fails, ← Tree.mean_ind, Tree.mean_prod]
    exact Tree.mean_congr fun sd => Tree.mean_ind _
  rw [e, ← Tree.mean_ind, two_mul, ← Tree.mean_add]
  refine Tree.mean_mono fun sd => ?_
  have c0 : (0 : ℝ) < Fintype.card Cn := by exact_mod_cast Fintype.card_pos
  split_ifs with h
  · unfold Seed.share; positivity
  · have e1 : #{m | Fails kem sd m} + #{m | ¬ Fails kem sd m} = Fintype.card Cn := by
      convert card_filter_add_card_filter_not (s := univ) (Fails kem sd)
      rfl
    have e2 : Fintype.card Cn ≤ #{m | Fails kem sd m} + #{m | Fails kem sd m} := by
      unfold Lively at h
      omega
    rw [Seed.share, ← add_div, le_div_iff₀ c0, one_mul]
    convert Nat.cast_le (α := ℝ).2 e2
    push_cast
    congr!

variable (kem)
/-- The seed of the honest key to which the ciphertext (r, i, j, b) goes, if it goes to one. -/
def target (x : Secrets w) (r : w.τ.Run) (j : F) (b : Bool) : Option Sd :=
  if b then some (x.1 (.inr (p.party r.1 j))) else
    if h : ∃ ρ, w.attempt ρ = r.1 ∧ w.point ρ = j ∧ r.2 j = some ((RW kem x).fr.keys ρ) then some (x.1 (.inl h.choose))
    else none
/-- The world with the failing coins mended. -/
def GW (x : Secrets w) : World w :=
  ((x.1, x.2.1, fun r i j b => mend kem (target kem x r j b) (x.2.2 r i j b)), onSeeds kem)
variable {kem}
theorem target_eq {x : Secrets w} {r : w.τ.Run} {j : F} {ρ : Pr} (h1 : w.attempt ρ = r.1) (h2 : w.point ρ = j)
    (h3 : r.2 j = some ((RW kem x).fr.keys ρ)) : target kem x r j false = some (x.1 (.inl ρ)) := by
  have h : ∃ ρ, w.attempt ρ = r.1 ∧ w.point ρ = j ∧ r.2 j = some ((RW kem x).fr.keys ρ) := ⟨ρ, h1, h2, h3⟩
  rw [target, if_neg (by simp), dif_pos h,
    Sum.inl.inj (congrArg Prod.snd (Option.some.inj (h.choose_spec.2.2.symm.trans h3)))]
theorem ok_mended {B : ℕ} {ε η : ℝ} (hw : w.Ok N B ε η) {x : Secrets w} (h : ∀ a, Lively kem (x.1 a)) :
    (GW kem x).fr.Ok N B ε η := by
  refine { hw with exact := fun r i j => ⟨fun ρ h1 h2 h3 d hd => ?_, ?_⟩ }
  · rw [Option.mem_def, dealt, h3] at hd
    cases hd
    have := mend_exact (h (.inl ρ)) (x.2.2 r i j false)
    rw [← target_eq h1 h2 h3] at this
    exact not_not.1 this
  · exact not_not.1 (mend_exact (h (.inr (p.party r.1 j))) (x.2.2 r i j true))

/-! ## A ciphertext that no process made -/
theorem answer_joins {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x d t a j}
    (h : round q e m x = some (m', d, .answer t, a)) (hj : (t j).isSome) : (m.joins j).isSome := by
  unfold round at h
  split at h
  case h_4 =>
    unfold answer at h
    dsimp only at h
    split_ifs at h
    · unfold settle at h
      dsimp only at h
      split_ifs at h <;> cases h
    · cases h
      by_contra hn
      simp only [parts, capsule, Option.not_isSome_iff_eq_none.1 hn, Option.map_none, ite_self] at hj
      cases hj
  case h_5 => unfold file settle at h; dsimp only at h; split_ifs at h <;> cases h
  case h_2 => obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
  case h_6 => unfold echo at h; dsimp only at h; split_ifs at h; cases h
  case h_7 => unfold coin at h; split_ifs at h <;> cases h
  case h_8 => obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
  case h_9 => obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h
  case h_10 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
  all_goals cases h
/-- The ciphertext whose key would be the secret of the call's address, with the key that it goes to. -/
def slotOf (W : World w) (σ : State w Dg) : KCall w Dg → Option (EK × w.τ.Run × F × F × Bool)
  | .game (.hashStream δ i j _) => (σ.named δ).bind fun r => (r.2 j).map fun y => (y.1, r, i, j, false)
  | .game (.hashKey δ _ j h _) => (σ.named δ).map fun r => (W.fr.ek (.inr (p.party r.1 j)), r, h, j, true)
  | _ => none
/-- No process has read the coins at this place, and none has been shown. -/
def Unread (W : World w) (σ : State w Dg) (s : w.τ.Run × F × F × Bool) : Prop :=
  s.2.1 ∉ W.fr.exposedIn σ.book.exposed s.1 ∧ ¬ ∃ π, 2 ≤ (σ.mem π).rank ∧ s.1 = (w.attempt π, (σ.mem π).joins) ∧
    s.2.1 = w.point π ∧ s.2.2.1 ∈ p.committee s.1.1
variable (kem) in
def Stray (y : Secrets w × Draws w Dg Y) (xs : List (KCall w Dg)) (x : KCall w Dg) : Prop :=
  ∃ s ∈ slotOf (RW kem y.1) (kst (RW kem y.1) y.2 xs) x, Unread (RW kem y.1) (kst (RW kem y.1) y.2 xs) s.2 ∧
    x.key = some (kem.encaps s.1 ((GW kem y.1).1.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)).2
def setCoins (s : w.τ.Run × F × F × Bool) (y : Secrets w × Draws w Dg Y) (m : Cn) : Secrets w × Draws w Dg Y :=
  ((y.1.1, y.1.2.1, fun r i j b => if (r, i, j, b) = s then m else y.1.2.2 r i j b), y.2)
theorem alike_setCoins {y : Secrets w × Draws w Dg Y} {s} (h : Unread (RW kem y.1) (kst (RW kem y.1) y.2 xs) s) (m : Cn)
    {x} (hx : x :: ys <:+ xs) : Alike (RW kem y.1) (RW kem (setCoins s y m).1) y.2 y.2.key y.2.stream ys x := by
  have l := later_kst (W := RW kem y.1) (z := y.2) hx
  have l' := later_kst (W := RW kem y.1) (z := y.2) ((List.suffix_cons _ _).trans hx)
  refine ⟨fun o ho => ?_, ?_⟩
  · suffices o.ct (RW kem (setCoins s y m).1) = o.ct (RW kem y.1) ∧ o.key (RW kem (setCoins s y m).1) =
        o.key (RW kem y.1)
      from ⟨this.1, fun _ _ _ => by rw [this.2], fun _ _ _ _ => by rw [this.2]⟩
    cases o with
    | slot ek r i j b =>
      suffices (setCoins s y m).1.2.2 r i j b = y.1.2.2 r i j b by simp only [Op.ct, Op.key, this, and_self]
      refine if_neg fun e => h.2 ?_
      subst e
      obtain ⟨π, u, rfl, hA, rfl, rfl, hj, -⟩ := slot_mem ho
      have a := acts_run hA
      rw [← kst_cons] at a
      exact ⟨π, a.1.trans (l.mem π).rank, by rw [(l.mem π).joins a.1, a.2], rfl, hj⟩
    | _ => exact ⟨rfl, rfl⟩
  · rcases x with x | a | a | a | ⟨r, i, j, b⟩
    · cases x with
      | round π u =>
        refine fun m' d t a e j hj => if_neg fun e' => h.2 ?_
        subst e'
        have h2 := answer_rank e
        refine ⟨π, h2.trans (l'.mem π).rank, by rw [(l'.mem π).joins h2], rfl, ?_⟩
        exact tidy_kst.joins π j (answer_joins (kout_round e).2 hj)
      | _ => trivial
    · trivial
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun e => if_neg fun e' => h.1 (by subst e'; exact exposedIn_mono l'.exposed e)

theorem stray_le (hγ : Spread kem γ) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (q : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) :
    (Tree.prob (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) 𝒜 fun _ y xs =>
      ∃ x ys, x :: ys <:+ xs ∧ Stray kem y ys x).toReal ≤ 2 * q * γ := by
  have g0 : 0 ≤ γ := le_trans (by unfold Seed.share; positivity)
    (hγ (kem.keygen (Classical.choice ‹_›)).1 (Classical.choice ‹_›))
  have main := Tree.hits_pot (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) (Stray kem)
    (fun _ _ => 0) (fun _ => true) (2 * ENNReal.ofReal γ) 0 (fun _ => le_rfl) (fun xs x A hA => ?_) 𝒜 q hq
  · refine (ENNReal.toReal_mono (by finiteness) main).trans (le_of_eq ?_)
    simp [ENNReal.toReal_ofReal g0]
    ring
  rcases hk : x.key with _ | κ
  · simp [Stray, hk]
  set A' := A.filter fun y => ∃ s ∈ slotOf (RW kem y.1) (kst (RW kem y.1) y.2 xs) x,
    Unread (RW kem y.1) (kst (RW kem y.1) y.2 xs) s.2
  rcases A'.eq_empty_or_nonempty with e | ⟨y₀, h₀⟩
  · rw [filter_false_of_mem fun y hy ⟨s, h1, h2, _⟩ => notMem_empty y (e ▸ mem_filter'.2 ⟨hy, s, h1, h2⟩)]
    simp
  obtain ⟨d, -⟩ := (mem_filter'.1 h₀).2
  let sl (y : Secrets w × Draws w Dg Y) := (slotOf (RW kem y.1) (kst (RW kem y.1) y.2 xs) x).getD d
  have un : ∀ y ∈ A', slotOf (RW kem y.1) (kst (RW kem y.1) y.2 xs) x = some (sl y) ∧
      Unread (RW kem y.1) (kst (RW kem y.1) y.2 xs) (sl y).2 := fun y hy => by
    obtain ⟨s, h1, h2⟩ := (mem_filter'.1 hy).2
    simp only [sl, Option.mem_def.1 h1, Option.getD_some]
    exact ⟨trivial, h2⟩
  have st : ∀ y ∈ A', ∀ m, kst (RW kem (setCoins (sl y).2 y m).1) (setCoins (sl y).2 y m).2 xs =
      kst (RW kem y.1) y.2 xs := fun y hy m =>
    kst_congr (W := RW kem y.1) (fun _ => rfl) fun x ys hx => alike_setCoins (un y hy).2 m hx
  have so : ∀ (y : Secrets w × Draws w Dg Y) s m σ,
      slotOf (RW kem (setCoins s y m).1) σ x = slotOf (RW kem y.1) (σ : State w Dg) x :=
    fun y s m σ => by
      rcases x with x | _ | _ | _ | _
      · cases x <;> rfl
      all_goals rfl
  have sl' : ∀ y ∈ A', ∀ m, sl (setCoins (sl y).2 y m) = sl y := fun y hy m => by
    show Option.getD _ _ = _
    rw [st y hy, so]
  have := Tree.card_meets_on (fun y : Secrets w × Draws w Dg Y => y.1.2.2 (sl y).2.1 (sl y).2.2.1 (sl y).2.2.2.1
    (sl y).2.2.2.2) (fun y m => setCoins (sl y).2 y m) A' (fun y hy m => by rw [sl' y hy]; exact if_pos rfl)
    (fun y hy m => by
      rw [sl' y hy]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun r => funext fun i => funext fun j =>
          funext fun b => ?_))) rfl
      simp only [setCoins]
      split_ifs with e
      · rw [← e]
      · rfl)
    (fun y hy m => mem_filter'.2 ⟨hA y (mem_filter'.1 hy).1 _ fun x ys hx => answer_congr (W := RW kem y.1)
      (W' := RW kem (setCoins (sl y).2 y m).1) (fun _ => rfl) fun u zs hu => alike_setCoins (un y hy).2 m (hu.trans hx),
      sl y, by rw [st y hy, so]; exact (un y hy).1, by rw [st y hy]; exact (un y hy).2⟩)
    (fun y => {m | (kem.encaps (sl y).1 (mend kem (target kem y.1 (sl y).2.1 (sl y).2.2.2.1 (sl y).2.2.2.2) m)).2 = κ})
    (fun y hy m => by rw [sl' y hy]; rfl) (fun _ => 2 * ⌊γ * Fintype.card Cn⌋₊) fun y _ =>
      (card_mend _ fun m => (kem.encaps (sl y).1 m).2 = κ).trans (Nat.mul_le_mul_left _ (Nat.le_floor (by
        have := hγ (sl y).1 κ
        rw [Seed.share, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at this
        convert this)))
  rw [sum_const, smul_eq_mul, mul_comm #A'] at this
  simp only [sum_const_zero, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
  refine le_of_mul_card (c := Fintype.card Cn) (m := 2 * ⌊γ * Fintype.card Cn⌋₊) Fintype.card_pos ?_ 2 ?_
  · refine le_trans ?_ (le_trans (Nat.cast_le.2 (this.trans (Nat.mul_le_mul_left _
      (card_le_card fun y (hy : y ∈ A') => (mem_filter'.1 hy).1)))) (le_of_eq (Nat.cast_mul ..)))
    rw [Nat.cast_mul]
    gcongr ?_ * _
    refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
    obtain ⟨h1, s, h2, h3, h4⟩ := mem_filter'.1 hy
    have hy' : y ∈ A' := mem_filter'.2 ⟨h1, s, h2, h3⟩
    obtain rfl : s = sl y := Option.some.inj ((Option.mem_def.1 h2).symm.trans (un y hy').1)
    exact mem_filter'.2 ⟨hy', mem_filter'.2 ⟨mem_univ _, (Option.some.inj (hk.symm.trans h4)).symm⟩⟩
  · rw [Nat.cast_mul, mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card Cn), ← ENNReal.ofReal_mul g0]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg g0 (Nat.cast_nonneg _)))
end Seed.Session.Real
