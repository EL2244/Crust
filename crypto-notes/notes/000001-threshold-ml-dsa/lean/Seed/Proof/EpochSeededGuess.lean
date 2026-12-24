import Seed.Proof.EpochSeededTrade
/-! # Guesses of process seeds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (XCall SDraws xAnswer sState expand readRep Finds Apart barter exAfter coAfter)
open scoped ENNReal
variable {w : World} {Φ : Type}

/-- All inner calls but those that expand seeds. -/
def Plain (u : w.Inner) : Prop := ∀ y, u = .seed y → ∃ z, y = .signed z
theorem front_agree {h h' : (x : w.Inner) → w.State → x.Reply × w.State} (hs : ∀ u, Plain u → ∀ σ, h u σ = h' u σ)
    (x : w.Call) (s σ) (hy : ∀ y, x = .seed y → h (.seed y) σ = h' (.seed y) σ) :
    exec h (front x s) σ = exec h' (front x s) σ := by
  have plain : ∀ {α} {q : w.Back α}, Only Plain q → ∀ τ, exec h q τ = exec h' q τ := fun hq τ => by
    obtain ⟨a, b⟩ := exec_rel (h := h) (h' := h') (Rel := Eq) (fun u hu τ _ c => by
      subst c
      rw [hs u hu]
      exact ⟨rfl, rfl⟩) hq (rfl : τ = τ)
    exact Prod.ext a b
  by_cases c : ∀ y, x ≠ .seed y
  · exact plain (only_front' x (fun y e => absurd e (c y)) (fun y _ e => ⟨y, by cases e; rfl⟩) (fun _ _ _ => nofun)
      (fun _ => ⟨nofun, nofun⟩) (fun _ _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)
      (fun _ _ _ _ _ => ⟨fun _ => nofun, fun _ _ => nofun⟩) (fun _ _ => nofun) s) σ
  obtain ⟨y, rfl⟩ : ∃ y, x = .seed y := by simpa using c
  simp only [front]
  split_ifs
  · rfl
  simp only [exec_bind, ask, exec_call, hy y rfl]
  obtain ⟨_ | r, n⟩ := s
  · rfl
  · rw [Option.map_some, Option.getD_some,
      plain (only_follow (fun y _ e => ⟨_, by cases e; rfl⟩) (fun _ => ⟨nofun, nofun⟩) r)]
    rfl
theorem path_agree {h h' : Hosts w} {xs : List (w.Seeded Φ)}
    (hx : ∀ x ys, x :: ys <:+ xs → next h' x (stAt h ys) = next h x (stAt h ys)) {ys} (e : ys <:+ xs) :
    stAt h' ys = stAt h ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact (congrArg (next h' y) (ih ((List.suffix_cons _ _).trans e))).trans (hx y ys e)

def leftOn (r : w.Run) (pk : w.Pr → w.VK) (y : SDraws w.seed w.Dg w.Y w.Ss) (xs : List w.SeedCall) : Left w.R :=
  let σ := sState (signing pk) w.kem y (xs.filterMap XCall.signed?)
  let kept := Session.Real.kept (y.1.2.to _) σ r
  (parties r \ Session.dom (p := w.p) r.1 r.2, fun j => ((kept j).map tails).getD
    (((σ.record r).map fun D => tails fun v => (Session.Real.column σ r D 0 j v).1.2).getD 0),
    {j ∈ parties r | (kept j).isSome})
variable (seeds : Bool)
/-- The hosts with the session on drawn secrets, which reads a seed only once its holder has been read. -/
def readHosts (ω : All w Φ) : Hosts w := fun r =>
  let e := reseed ω.1.2 (batchSeeds ω.1.2 ω.2.2.1 r); let pk := phaseKeys ω.1.1.1
  fun | .seed y, σ => (readRep (signing pk) seeds w.kem ω.1.1.2 σ.1 y, y :: σ.1, σ.2)
      | .begin r v _, σ => ((), σ.1, (KeysOpen.serve w.kem e (.begin (leftOn r pk ω.1.1.2.1 σ.1) v) σ.2).2)
      | u, σ => host seeds pk ω.1.1.1 (choice inferInstance) e u σ
abbrev readSt (ω : All w Φ) (xs : List (w.Seeded Φ)) : St w := stAt (readHosts seeds ω) xs
abbrev sg (ω : All w Φ) := signing (phaseKeys ω.1.1.1)
def tailAfter (ω : All w Φ) (xs : List w.SeedCall) : Finset w.Pr :=
  (sState (sg ω) w.kem ω.1.1.2.1 (xs.filterMap XCall.signed?)).book.exposedTail
def readAns (ω : All w Φ) (xs : List (w.Seeded Φ)) : (x : w.Seeded Φ) → x.Reply :=
  let u := readSt seeds ω xs
  midAt (readHosts seeds ω) (exAfter (sg ω) w.kem ω.1.1.2.1 u.2.1) (tailAfter ω u.2.1) ω u
def Hit (ω : All w Φ) (xs : List (w.Seeded Φ)) : w.Seeded Φ → Prop
  | .play (.seed y) => Finds (sg ω) w.kem ω.1.1.2 (readSt seeds ω xs).2.1 y
  | .phase s i u => Finds (sg ω) w.kem ω.1.1.2 (readSt seeds ω xs).2.1 (.pre s i u)
  | _ => False
def onSeeds (ω : All w Φ) (d : w.SeedDraws) : All w Φ := (((ω.1.1.1, d), ω.1.2), ω.2)
theorem read_suffix (ω : All w Φ) (r u σ) : σ.1 <:+ (readHosts seeds ω r u σ).2.1 := by
  cases u with
  | seed y => exact List.suffix_cons _ _
  | keys y => exact host_suffix (.keys y) σ
  | _ => exact List.suffix_rfl

/-- On a path with no find, the game on traded draws is the game that reads no hidden seed. -/
theorem traded {ω : All w Φ} {xs} (hA : Apart ω.1.1.2) (hf : ∀ x ys, x :: ys <:+ xs → ¬ Hit seeds ω ys x) :
    let ω' := onSeeds ω (barter ω.1.1.2)
    ω'.1.1.2.2.1 = ω.1.1.2.2.1 ∧ (∀ ys, ys <:+ xs → midSt seeds ω' ys = readSt seeds ω ys ∧
      (midBook seeds ω' ys).exposed = exAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω ys).2.1) ∧
      ∀ x ys, x :: ys <:+ xs → midRep seeds ω' ys x = readAns seeds ω ys x := by
  intro ω'
  have a' : Apart (barter ω.1.1.2) := Session.Real.barter_apart.2 hA
  have hz : expand (barter ω.1.1.2) = ω.1.1.2.1 := congrArg Prod.fst
    ((if_pos a').symm.trans (Session.Real.barter_barter ω.1.1.2))
  have hg : ω'.1.1.2.2.1 = ω.1.1.2.2.1 := congrArg (·.2.1) (if_pos hA : barter ω.1.1.2 = _)
  have ans : ∀ t y, ¬ Finds (sg ω) w.kem ω.1.1.2 t y →
      xAnswer (sg ω) seeds w.kem (barter ω.1.1.2) t y = readRep (sg ω) seeds w.kem ω.1.1.2 t y := fun t y c => by
    rw [Session.Real.answer_barter _ _ _ a' (by rwa [Session.Real.barter_barter]), Session.Real.barter_barter,
      Session.Real.readRep_eq _ _ _ hA]
  have fr : ∀ x ys, .play x :: ys <:+ xs → let u := readSt seeds ω ys
      outer (midHosts seeds ω' u.1.1) x u = outer (readHosts seeds ω u.1.1) x u := fun x ys e => by
    intro u
    unfold outer
    rw [front_agree (h' := readHosts seeds ω u.1.1) (fun v hv σ => ?_) x _ _ fun y c => ?_]
    · cases v with
      | seed y => obtain ⟨y, rfl⟩ := hv y rfl; exact Prod.ext (ans σ.1 (.signed y) id) rfl
      | begin r v a =>
        exact congrArg (fun y => ((), σ.1, (KeysOpen.serve w.kem _ (.begin (leftOn r _ y σ.1) v) σ.2).2)) hz
      | keys y => cases y <;> rfl
      | _ => rfl
    · subst c
      exact Prod.ext (ans _ _ (hf _ _ e)) rfl
  have st : ∀ ys, ys <:+ xs → midSt seeds ω' ys = readSt seeds ω ys := fun ys => path_agree fun x ys e => by
    cases x with
    | play x => exact congrArg Prod.snd (fr x ys e)
    | _ => rfl
  have ex : ∀ ys, ys <:+ xs → (midBook seeds ω' ys).exposed = exAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω ys).2.1 ∧
      (midBook seeds ω' ys).exposedTail = tailAfter ω (readSt seeds ω ys).2.1 := fun ys e => by
    rw [← st ys e, tailAfter, ← hz]
    exact ⟨rfl, rfl⟩
  refine ⟨hg, fun ys e => ⟨st ys e, (ex ys e).1⟩, fun x ys e => ?_⟩
  have e' := (List.suffix_cons x ys).trans e
  rw [midRep, readAns, (ex ys e').1, (ex ys e').2, st ys e']
  cases x with
  | play x => exact congrArg Prod.fst (fr x ys e)
  | phase s i u => simp only [midAt, shell, hg]; rfl
  | _ => rfl

/-- The answers read the seeds and secrets of holders that have been read alone. -/
theorem read_congr {ω : All w Φ} {xs} {g l}
    (hg : ∀ π ∈ exAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω xs).2.1, g π = ω.1.1.2.2.1 π)
    (hl : ∀ a ∈ coAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω xs).2.1, l a = ω.1.1.2.2.2.1 a) :
    let ω' := onSeeds ω (ω.1.1.2.1, g, l, ω.1.1.2.2.2.2)
    readSt seeds ω' xs = readSt seeds ω xs ∧ ∀ x ys, x :: ys <:+ xs → readAns seeds ω' ys x = readAns seeds ω ys x := by
  intro ω'
  have gr := fun ys (e : ys <:+ xs) => Session.Real.after_grows (sg ω) w.kem ω.1.1.2.1
    (stAt_suffix (read_suffix seeds ω) e)
  have fr : ∀ x ys, ys <:+ xs → let u := readSt seeds ω ys
      outer (readHosts seeds ω' u.1.1) x u = outer (readHosts seeds ω u.1.1) x u := fun x ys e => by
    intro u
    unfold outer
    rw [front_agree (h := readHosts seeds ω' u.1.1) (h' := readHosts seeds ω u.1.1) (fun v hv σ => ?_) x _ _
      fun y _ => Prod.ext (Session.Real.readRep_congr (x := y) _ seeds _ (fun π a => hg π ((gr ys e).2 a))
        fun a b => hl a ((gr ys e).1 b)) rfl]
    cases v with
    | seed y => obtain ⟨y, rfl⟩ := hv y rfl; rfl
    | _ => rfl
  have st : ∀ ys, ys <:+ xs → readSt seeds ω' ys = readSt seeds ω ys := fun ys => path_agree fun x ys e => by
    cases x with
    | play x => exact congrArg Prod.snd (fr x ys ((List.suffix_cons _ _).trans e))
    | _ => rfl
  refine ⟨st xs List.suffix_rfl, fun x ys e => ?_⟩
  have e' := (List.suffix_cons x ys).trans e
  rw [readAns, readAns, st ys e']
  cases x with
  | play x => exact congrArg Prod.fst (fr x ys e')
  | phase s i u => exact congrArg (fun o => (Option.map _ o).getD _) (seek_congr (fun π a => hg π ((gr ys e').2 a)) _)
  | _ => rfl

def putG (ω : All w Φ) (π : w.Pr) (g : w.Gs) : All w Φ :=
  onSeeds ω (ω.1.1.2.1, Function.update ω.1.1.2.2.1 π g, ω.1.1.2.2.2)
def putL (ω : All w Φ) (a : w.P) (l : w.Lg) : All w Φ :=
  onSeeds ω (ω.1.1.2.1, ω.1.1.2.2.1, Function.update ω.1.1.2.2.2.1 a l, ω.1.1.2.2.2.2)
theorem putG_get (ω : All w Φ) (π) : putG ω π (ω.1.1.2.2.1 π) = ω :=
  congrArg (fun g => onSeeds ω (ω.1.1.2.1, g, ω.1.1.2.2.2)) (Function.update_eq_self ..)
theorem putG_put (ω : All w Φ) (π g g') : putG (putG ω π g) π g' = putG ω π g' :=
  congrArg (fun g => onSeeds ω (ω.1.1.2.1, g, ω.1.1.2.2.2)) (Function.update_idem ..)
theorem putL_get (ω : All w Φ) (a) : putL ω a (ω.1.1.2.2.2.1 a) = ω :=
  congrArg (fun l => onSeeds ω (ω.1.1.2.1, ω.1.1.2.2.1, l, ω.1.1.2.2.2.2)) (Function.update_eq_self ..)
theorem putL_put (ω : All w Φ) (a l l') : putL (putL ω a l) a l' = putL ω a l' :=
  congrArg (fun l => onSeeds ω (ω.1.1.2.1, ω.1.1.2.2.1, l, ω.1.1.2.2.2.2)) (Function.update_idem ..)
def exOf (ω : All w Φ) (xs) := exAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω xs).2.1
def coOf (ω : All w Φ) (xs) := coAfter (sg ω) w.kem ω.1.1.2.1 (readSt seeds ω xs).2.1

variable [Fintype Φ] [Nonempty Φ] {L : ℕ} (hL : Session.Real.Restarts w.seed L)
section
variable {xs} {A : Finset (All w Φ)} (hA : Tree.Whole (readAns seeds) xs A)
include hA
theorem seed_le (π u) : Tree.size A (fun ω => π ∉ exOf seeds ω xs ∧ ω.1.1.2.2.1 π = u) ≤
    (Fintype.card w.Gs : ℝ≥0∞)⁻¹ * #A :=
  Tree.size_meets (fun ω : All w Φ => ω.1.1.2.2.1 π) (putG · π)
    (fun _ _ => by simp only [putG, onSeeds, Function.update_self])
    (putG_get · π) (putG_put · π) A (fun ω => π ∉ exOf seeds ω xs) (fun ω hω hs g => by
      obtain ⟨a, b⟩ := read_congr seeds (ω := ω) (xs := xs) (g := Function.update ω.1.1.2.2.1 π g)
        (fun ρ c => Function.update_of_ne (fun e : ρ = π => hs (e ▸ c)) _ _) fun _ _ => rfl
      exact ⟨hA ω hω _ b, fun c => hs ((congrArg (fun u : St w => exAfter (sg ω) w.kem ω.1.1.2.1 u.2.1) a).le c)⟩) u
theorem secret_le (π u) : Tree.size A (fun ω => π ∉ coOf seeds ω xs ∧ ω.1.1.2.2.2.1 π = u) ≤
    (Fintype.card w.Lg : ℝ≥0∞)⁻¹ * #A :=
  Tree.size_meets (fun ω : All w Φ => ω.1.1.2.2.2.1 π) (putL · π)
    (fun _ _ => by simp only [putL, onSeeds, Function.update_self])
    (putL_get · π) (putL_put · π) A (fun ω => π ∉ coOf seeds ω xs) (fun ω hω hs g => by
      obtain ⟨a, b⟩ := read_congr seeds (ω := ω) (xs := xs) (l := Function.update ω.1.1.2.2.2.1 π g)
        (fun _ _ => rfl) fun ρ c => Function.update_of_ne (fun e : ρ = π => hs (e ▸ c)) _ _
      exact ⟨hA ω hω _ b, fun c => hs ((congrArg (fun u : St w => coAfter (sg ω) w.kem ω.1.1.2.1 u.2.1) a).le c)⟩) u
include hL
theorem find_le (y) : Tree.size A (fun ω => Finds (sg ω) w.kem ω.1.1.2 (readSt seeds ω xs).2.1 y) ≤
    (L * (Fintype.card w.Gs : ℝ≥0∞)⁻¹ + Fintype.card w.P * (Fintype.card w.Lg : ℝ≥0∞)⁻¹) * #A := by
  have up : ∀ {a b c d : ℝ≥0∞}, a ≤ b * d → a ≤ (b + c) * d := fun h => h.trans (by gcongr; exact le_self_add)
  have owned : ∀ (r : w.Run) i u, Tree.size A (fun ω => ∃ π, Session.Real.ownerAt r i = some π ∧
      π ∉ exOf seeds ω xs ∧ ω.1.1.2.2.1 π = u) ≤ L * (Fintype.card w.Gs : ℝ≥0∞)⁻¹ * #A := fun r i u =>
    Tree.size_cover (Session.Real.ownerAt r i).toFinset (le_trans (by cases Session.Real.ownerAt r i <;> simp) hL.1)
      (seed_le seeds hA · u) fun z ⟨π, a, b⟩ => ⟨π, by simp [a], b⟩
  cases y with
  | pre s i u =>
    exact up (Tree.size_cover _ (few_at hL s i) (seed_le seeds hA · u)
      fun z ⟨π, a, b⟩ => ⟨π, mem_filter.2 ⟨mem_univ _, a⟩, b⟩)
  | coins r i u j t => exact up (owned r i u)
  | part r i u => exact up (owned r i u)
  | lasting u =>
    rw [add_comm]
    exact up (Tree.size_cover univ card_univ.le (secret_le seeds hA · u) fun z ⟨a, b⟩ => ⟨a, mem_univ _, b⟩)
  | _ => exact le_of_eq_of_le (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz =>
      (mem_filter.1 hz).2))) zero_le
theorem hit_le (x) : Tree.size A (Hit seeds · xs x) ≤
    (L * (Fintype.card w.Gs : ℝ≥0∞)⁻¹ + Fintype.card w.P * (Fintype.card w.Lg : ℝ≥0∞)⁻¹) * #A := by
  have no : Tree.size A (fun _ => False) ≤
      (L * (Fintype.card w.Gs : ℝ≥0∞)⁻¹ + Fintype.card w.P * (Fintype.card w.Lg : ℝ≥0∞)⁻¹) * #A := by simp [Tree.size]
  cases x with
  | play x =>
    cases x with
    | seed y => exact find_le seeds hL hA y
    | _ => exact no
  | phase s i u => exact find_le seeds hL hA (.pre s i u)
  | _ => exact no
end
include hL
theorem badG_le {q : ℕ} (𝒜 : w.SAdversary Φ) (hq : 𝒜.Calls (fun _ => true) q) :
    (Tree.prob (midRep seeds) 𝒜 fun _ ω xs => BadG seeds ω xs).toReal ≤ Session.Real.guess w.P w.Pr w.Gs w.Lg L q := by
  let good (ω : All w Φ) (xs : List (w.Seeded Φ)) := Apart ω.1.1.2 ∧ ∀ x ys, x :: ys <:+ xs → ¬ Hit seeds ω ys x
  have inv : (fun ω : All w Φ => onSeeds ω (barter ω.1.1.2)).Involutive := fun ω => by
    simp only [onSeeds, Session.Real.barter_barter]
  have h1 := Tree.good_le (rep := midRep seeds) (ideal := readAns seeds) (good := good) (fun _ ω => onSeeds ω
    (barter ω.1.1.2)) (fun _ => inv.injective.injOn) (fun xs ω g => (traded seeds g.1 g.2).2.2)
    (E₂ := fun _ _ _ => True) (E₁ := fun _ ω xs => ¬ BadG seeds ω xs) (fun _ xs ω g _ => ?_) 𝒜
  swap
  · obtain ⟨a, b, -⟩ := traded seeds g.1 g.2
    rintro (c | ⟨x, ys, e, c⟩)
    · refine c fun π ρ e => ?_
      simp only [addr, a, Prod.mk.injEq] at e
      exact g.1.1 ρ π e.1 e.2.1 e.2.2
    · cases x with
      | phase s i u =>
        obtain ⟨π, p1, p2⟩ := c
        rw [(b ys ((List.suffix_cons _ _).trans e)).2] at p2
        simp only [addr, a, Prod.mk.injEq] at p1
        exact g.2 _ ys e ⟨π, ⟨p1.1, p1.2.1⟩, p2, p1.2.2⟩
      | _ => exact c
  have h2 := ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) h1
  simp only [true_and] at h2
  rw [Tree.toReal_not] at h2
  have h3 := Tree.toReal_not (readAns seeds) 𝒜 fun _ ω xs => good ω xs
  have h4 := Tree.hits_le (readAns seeds) (fun ω xs x => Hit seeds ω xs x) (fun _ _ => False) (fun _ => 0)
    (fun _ => true) _ (fun xs x A hA => by
      rw [zero_mul, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
      exact hit_le seeds hL hA x) (fun _ _ _ => by simp) 𝒜 q hq
  have h5 := twins_le hL (readAns seeds) 𝒜 (·.1.1.2.2.1) putG (fun _ _ _ => rfl) putG_get putG_put
  have h6 : Tree.prob (readAns seeds) 𝒜 (fun _ ω _ => ¬ ω.1.1.2.2.2.1.Injective) ≤
      Fintype.card w.P * (Fintype.card w.P * (Fintype.card w.Lg : ℝ≥0∞)⁻¹) := by
    have sum : ∀ (E : w.P → Bool → All w Φ → _ → Prop) (c : ℝ≥0∞), (∀ i, Tree.prob (readAns seeds) 𝒜 (E i) ≤ c) →
        Tree.prob (readAns seeds) 𝒜 (fun a z xs => ∃ i ∈ univ, E i a z xs) ≤ Fintype.card w.P * c := fun E c h =>
      (Tree.prob_exists_le _ 𝒜 univ E).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans
        (by rw [nsmul_eq_mul, card_univ]))
    refine (Tree.prob_mono _ 𝒜 fun _ z _ h => ?_).trans (sum _ _ fun a => sum _ _ fun b => Tree.pair_le _ 𝒜
      (fun ω : All w Φ => ω.1.1.2.2.2.1) putL (fun _ _ _ => rfl) putL_get putL_put a b)
    obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
    exact ⟨a, mem_univ _, b, mem_univ _, n, e⟩
  have g0 : (Fintype.card w.Gs : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have l0 : (Fintype.card w.Lg : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h7 := ENNReal.toReal_mono (by finiteness) ((Tree.prob_mono _ 𝒜 (E := fun _ ω xs => ¬ good ω xs)
    fun _ ω xs h => ?_).trans ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add
      ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add h5 h6)) h4)))
  · rw [zero_add, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h7
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv] at h7
    simp only [Session.Real.guess, div_eq_mul_inv]
    linarith
  · refine or_iff_not_imp_left.2 fun c => .inr (by_contra fun d => h ⟨⟨fun π ρ e1 e2 e3 => ?_,
      not_not.1 fun e => c (.inr e)⟩, fun x ys e f => d ⟨x, ys, e, f⟩⟩)
    exact not_not.1 (fun e => c (.inl e)) (Prod.ext e1 (Prod.ext e2 e3))
end Seed.EpochReal.World.Grow
