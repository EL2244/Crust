import Refine.Glaze.Proof.Game.Beyond
import Refine.Glaze.Proof.Game.Laws
import Refine.Glaze.Proof.Game.Typed
/-! # The reader of Commit's tape is fair -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory
open Common (Bytes unif each Pair Mat)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
set_option maxRecDepth 100000
variable {α β : Type}
instance (ρ σ) : Countable (routine ρ σ).draws.Latent := inferInstanceAs (Countable (ℤ × (Fin 257 → ℤ)))
theorem at_ofFn [Inhabited α] {n} (v : Fin n → α) (k : Fin n) : (List.ofFn v)[k.val]! = v k := by simp

theorem HasLaw.law {S : Sampler α} {g : α → β} {p} (h : HasLaw S g p) : Law (fun f i => (S f i).map fun y => (g y.1, y.2)) p :=
  ⟨h.1.map g, fun i b => by
    rw [← h.2 i b]; congr 1; ext f
    rcases c : S f i with _ | ⟨a, j⟩ <;> simp [gives, c]⟩
theorem holding (ρ : Row) (x : Pair) (a b) : Holding ρ ⟨.ofFn fun k : Fin 11 => .ofFn (Spec.poly (Spec.flat x) k), ρ.D, a, b,
    Spec.variance ρ false, Spec.variance ρ true, Spec.variance ρ true⟩ x := by
  have e : x = JointTest.parts (Spec.flat x) := Prod.ext (funext fun i => by
    simp only [JointTest.parts, Spec.flat]; rw [dif_pos i.isLt]) (funext fun i => by
    simp [JointTest.parts, Spec.flat])
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  conv_rhs => rw [e]
  exact flat_lift _
theorem turns (ω) : Turns ⟨.ofFn fun k => (List.ofFn (Spec.mirror ω k)).drop k, [], .ofFn (Spec.sign ω), []⟩ ω := fun t => by
  have e : (List.ofFn fun k : Fin 257 => (List.ofFn (Spec.mirror ω k)).drop k)[t.val]! = (List.ofFn (Spec.mirror ω t)).drop t :=
    at_ofFn _ t
  dsimp only
  rw [e]
  refine ⟨(at_ofFn (Spec.sign ω) t).symm, by rw [List.length_drop, List.length_ofFn], fun n => ?_⟩
  split
  · rename_i c
    have := n.isLt
    rw [getElem!_pos _ _ (by rw [List.length_drop, List.length_ofFn]; omega), List.getElem_drop, List.getElem_ofFn]
    exact congrArg _ (Fin.ext (by dsimp only; omega))
  · rename_i c
    rw [Spec.mirror, Spec.vector, if_neg (show ¬ t ≤ n from c), if_neg (fun z : n = t => c (z ▸ le_rfl)), add_zero]
theorem same_ntt (A : Mat) : SameMatrix (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (A a b))) ((0, A), 0) := fun r s y => by
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
theorem law_sampler {ρ} (hρ : Listed ρ) (σ A x p w) : Law (sampler ρ σ A x p w) ((routine ρ σ).draws.committed A x p w) := by
  have := ((laws ρ hρ σ).2.1 _ _ _ x p.1 p.2 w _ ⟨.ofFn p.2, .ofFn p.1.a, p.1.j.val, p.1.j'.val⟩
    (holding ρ x (σ x p.1.κ).1 (σ x p.1.κ).2) rfl (same_ntt A) (turns _) rfl rfl rfl).law
  refine this.congr (fun _ _ => ?_) ?_
  · unfold sampler; dsimp only; generalize committing _ _ _ _ _ _ _ = o; cases o <;> rfl
  · cases p; rfl
theorem law_committed {ρ} (hρ : Listed ρ) (σ A x) {n} (q) : Law (committed (n := n) ρ σ A x q) (do
    pure (← unif B32, ← each n fun k => (q k).elim (pure none) fun y => some <$> (routine ρ σ).draws.committed A x y.1 y.2)) := by
  have one (y : Option ((Entry × (Fin 257 → ℤ)) × Twist .spec)) : Law (fun f i => Option.elim y (some (none, i)) fun y =>
      (sampler ρ σ A x y.1 y.2 f i).map fun z => (some z.1, z.2))
      (y.elim (pure none) fun y => some <$> (routine ρ σ).draws.committed A x y.1 y.2) := by
    cases y with
    | none => exact .ret none
    | some y => exact (law_sampler hρ σ A x y.1 y.2).map some
  have all (s : B32) := (Law.fold one n q []).map fun d => (s, fun k : Fin n => d.getD k none)
  refine ((law_string 32).bind (fun s => (all s).near) fun s _ => all s).congr (fun _ _ => rfl) ?_
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.bind _) (funext fun d => congrArg PMF.pure (Prod.ext rfl (funext fun k => by simp; rfl)))

theorem fair : Fair := fun _ _ _ _ σ _ hρ => ⟨fun A x q => beyond_fair (law_committed hρ σ A x q),
  fun A x q _ _ _ hj e => beyond_pure (law_committed hρ σ A x q) hj e⟩

theorem kept_map {w} {k : Bytes → Option α} {k' : Bytes → Option β} {g : α → β} {f : Flow} (h : ∀ j, k' (read f j w) = (k (read f j w)).map g)
    (i) : firstKept w k' f i = (firstKept w k f i).map fun y => (g y.1, y.2) := by
  have s (t) : (k' (read f (i + w * t) w)).isSome = (k (read f (i + w * t) w)).isSome := by rw [h, Option.isSome_map]
  unfold firstKept
  by_cases c : ∃ t, (k (read f (i + w * t) w)).isSome
  · have c' : ∃ t, (k' (read f (i + w * t) w)).isSome := by simpa only [s] using c
    have z : Nat.find c' = Nat.find c := by congr 1; funext t; rw [s]
    rw [dif_pos c, dif_pos c', Option.map_some]
    refine congrArg some (Prod.ext (Option.some.inj ?_) (congrArg (fun n => i + w * (n + 1)) z))
    dsimp only
    rw [Option.some_get, h, z]
    exact (congrArg (Option.map g) (Option.some_get _)).symm
  · rw [dif_neg c, dif_neg (by simpa only [s] using c)]; rfl
theorem standard_eq (σ f i) : Normal.standard f i = (word f i).map fun y => ((series σ).normal y.1, y.2) := by
  have lt (j) : number (read f j 24) < 2 ^ 192 := by have := Nm.number_lt (read f j 24); rwa [Nm.read_length] at this
  have key (j) : (let b := read f j 24; let x := number b % 2 ^ 191
      let z := roundedUp (Normal.invert glaze.tables.NORMAL (x + 1)) 32
      if x < 2 ^ 96 then none else some (if number b < 2 ^ 191 then z else -z)) =
      (if number (read f j 24) % 2 ^ 191 < 2 ^ 96 then none else some (Fin.ofNat (2 ^ 192) (number (read f j 24)))).map (series σ).normal := by
    dsimp only
    split
    · rfl
    · rename_i c
      have n : number (le 24 (number (read f j 24))) = number (read f j 24) := number_word (by have := lt j; omega)
      have := firstKept_first (f := opening (le 24 (number (read f j 24)))) (i := 0) (w := 24) (keep := fun b =>
        let x := number b % 2 ^ 191
        let z := roundedUp (Normal.invert glaze.tables.NORMAL (x + 1)) 32
        if x < 2 ^ 96 then none else some (if number b < 2 ^ 191 then z else -z)) (by
          rw [read_opening _ (by simp)]; simp only [n]; exact if_neg c)
      simp only [series, Normal.standard, Option.map_some, Fin.val_ofNat, Nat.mod_eq_of_lt (lt j), this, Option.getD_some]
  unfold Normal.standard word
  refine kept_map (g := (series σ).normal) (fun j => ?_) i
  exact key j
theorem draws_map {d : ℕ → Option (α × ℕ)} (g : α → β) (i : ℕ) : ∀ n,
    draws (fun j => (d j).map fun y => (g y.1, y.2)) n i = (draws d n i).map fun y => (y.1.map g, y.2)
  | 0 => rfl
  | n + 1 => by
    rw [draws, draws, draws_map g i n]
    rcases draws d n i with _ | ⟨x, j⟩
    · rfl
    · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      cases d j <;> simp
theorem fixed_eq (σ f i) : Sample.fix f i = (fixing f i).map fun y =>
    let a := Sample.direction (List.ofFn fun t => (series σ).normal (y.1.1 t))
    (⟨a, a.map (roundedUp · 68), y.1.2.1.val, y.1.2.2.val⟩, y.2) := by
  rw [Sample.fix, fixing, show Normal.standard f = _ from funext (standard_eq σ f), draws_map]
  rcases e : draws (word f) 257 i with _ | ⟨z, j⟩
  · rfl
  · have l : z.length = 257 := draws_length e
    have : (List.ofFn fun t : Fin 257 => (series σ).normal z[t.val]!) = z.map (series σ).normal :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, l]) fun n a b => by
        rw [List.getElem_ofFn, List.getElem_map, getElem!_pos]
    simp only [Option.map_some, this, ZMod.val_natCast]
theorem build_eq {ρ t t' x A A'} {k : Common.KeyOnly.Public} (h : Holding ρ t x) (h' : Holding ρ t' x) (hA : SameMatrix A k)
    (hA' : SameMatrix A' k) (a : t.inverse = t'.inverse) (b : t.phi = t'.phi) (g : Fin 257 → ℤ) :
    Nonce.build t A 8184 ((List.ofFn g).take 256) = Nonce.build t' A' 8184 ((List.ofFn g).take 256) := by
  obtain rfl : A = A' := Vector.ext fun r hr => Vector.ext fun s hs => by
    have : Fips204.intt A[r][s] = Fips204.intt A'[r][s] :=
      Vector.ext fun y hy => (hA ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).trans (hA' ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).symm
    exact Function.LeftInverse.injective Fips204.ntt_intt this
  have ce {t} (h : Holding ρ t x) (n : V) : Nonce.centres 5 6 t ((List.ofFn g).take 256) (lift n) =
      lift (Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g n) :=
    lift_get (by rw [Nonce.centres, List.length_map, List.length_range]) fun i => by rw [same_centre g h (flat_lift n), flat_parts]
  suffices ∀ f, Nonce.attempt t A 8184 ((List.ofFn g).take 256) f = Nonce.attempt t' A 8184 ((List.ofFn g).take 256) f by
    funext f; rw [Nonce.build, Nonce.build, this]
  intro f
  funext i
  have at' {t} (h : Holding ρ t x) : Nonce.attempt t A 8184 ((List.ofFn g).take 256) f i = (drawn t f i).bind fun y =>
      (Nonce.roundAll f (lift (Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g y.1)) y.2).map fun z => (⟨z.1, (Nonce.image A z.1).map (· / 8184)⟩, z.2) := by
    rw [Nonce.attempt, draw_eq h.2.2.2.2]
    cases drawn t f i with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ce h]
      cases Nonce.roundAll f _ y.2 <;> rfl
  have d : drawn t = drawn t' := by unfold drawn; rw [h.2.2.1, h.2.2.2.1, h'.2.2.1, h'.2.2.2.1]
  rw [at' h, at' h', d, a, b]
theorem sampler_eq {ρ σ t A x e a w r} {fixed : Fixed} {k : Common.KeyOnly.Public} (h : Holding ρ t x) (hσ : σ x e.κ = (t.inverse, t.phi))
    (hA : SameMatrix A k) (hr : Turns r w.word) (ha : fixed.direction = List.ofFn a) (hj : fixed.j = e.j.val) (hj' : fixed.j' = e.j'.val)
    (f i) : sampler ρ σ k.1.2 x (e, a) w f i = (committing t A fixed (w.shift.val, w.shift'.val) r f i).map fun y =>
      ((((y.1.1.rho + 2 ^ 53) / 2 ^ 54, y.1.1.rho, fn y.1.1.g), pairOf y.1.2.y), y.2) := by
  have e1 := (same_turn (turns w.word) a).trans (same_turn hr a).symm
  have e3 (ρ') : ∃ g : Fin 257 → ℤ, (Rotation.apply r (List.ofFn a)).map (fun v => rounded (ρ' * v) 64) = List.ofFn g :=
    ⟨_, by rw [same_turn hr, List.map_ofFn]⟩
  have e2 := fun g => build_eq (k := ((0, k.1.2), 0)) (holding ρ x (σ x e.κ).1 (σ x e.κ).2) h (same_ntt _) hA (by rw [hσ]) (by rw [hσ]) g
  obtain ⟨g, e3⟩ := e3 (Normal.radius (Sample.shell e.j.val e.j'.val (w.shift.val, w.shift'.val)) f i)
  simp only [sampler, committing, Sample.latent, ha, hj, hj', e1, e3, e2]
theorem reading : Reading := fun σ => ⟨standard_eq σ, fixed_eq σ, fun _ _ _ _ _ _ _ _ _ _ => sampler_eq⟩

end Refine.Glaze.Play
