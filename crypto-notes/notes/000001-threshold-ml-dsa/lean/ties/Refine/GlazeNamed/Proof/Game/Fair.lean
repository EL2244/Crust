import Refine.GlazeNamed.Proof.Game.Beyond
import Refine.GlazeNamed.Proof.Game.Laws
/-! # The reader of Commit's tape is fair -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory
open Common (Bytes unif each Pair Mat)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
set_option maxRecDepth 100000
variable {α β : Type}
instance (ρ σ) : Countable (rowRoutine ρ σ).draws.Latent := inferInstanceAs (Countable (ℤ × (Fin 257 → ℤ)))
instance {ρ} (Δ : Dealer ρ) (σ) : Countable (routine Δ σ).draws.Latent := inferInstanceAs (Countable (ℤ × (Fin 257 → ℤ)))
theorem at_ofFn [Inhabited α] {n} (v : Fin n → α) (k : Fin n) : (List.ofFn v)[k.val]! = v k := by simp

theorem law_string (w : ℕ) : Law (fun f i => some (string w f i, i + w)) (unif (Fin w → Fin 256)) :=
  ((Law.bytes w).map fun b (m : Fin w) => b[m.val]!).congr
    (fun f i => congrArg some (Prod.ext (funext fun m => by simp [string, Mldsa.read]) rfl)) (by
      rw [bytesLaw, PMF.map_comp, show ((fun b (m : Fin w) => b[m.val]!) ∘ List.ofFn) = id from funext fun x => funext fun m => by simp,
        PMF.map_id])
theorem HasLaw.law {S : Sampler α} {g : α → β} {p} (h : HasLaw S g p) : Law (fun f i => (S f i).map fun y => (g y.1, y.2)) p :=
  ⟨h.1.map g, fun i b => by
    rw [← h.2 i b]; congr 1; ext f
    rcases c : S f i with _ | ⟨a, j⟩ <;> simp [gives, c]⟩
theorem holding (ρ : Row) (x : Pair) (t) : Holding ρ (restAt ρ x t) x := by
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
theorem same_ntt (A : Mat) : SameMatrix (matrixOf A) ((0, A), 0) := fun r s y => by
  simp only [matrixOf, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
theorem law_sampler {ρ} (hρ : ρ ∈ rows) (σ A x p w) : Law (sampler ρ σ A x p w) ((rowRoutine ρ σ).draws.committed A x p w) := by
  have := (law_committing (split_rows ρ hρ) σ _ _ 8184 _ x p.1 p.2 w _ ⟨.ofFn p.2, .ofFn p.1.a, p.1.j.val, p.1.j'.val⟩
    (holding ρ x (σ x p.1.κ)) rfl (same_ntt A) (turns _) rfl rfl rfl).law
  refine this.congr (fun _ _ => ?_) ?_
  · unfold sampler; dsimp only
  · cases p; rfl
theorem law_committed {ρ} (hρ : ρ ∈ rows) (σ A x) {n} (q) : Law (committed (n := n) ρ σ A x q) (do
    pure (← unif B32, ← each n fun k => (q k).elim (pure none) fun y => some <$> (rowRoutine ρ σ).draws.committed A x y.1 y.2)) := by
  have one (y : Option ((Entry × (Fin 257 → ℤ)) × Twist .spec)) : Law (fun f i => Option.elim y (some (none, i)) fun y =>
      (sampler ρ σ A x y.1 y.2 f i).map fun z => (some z.1, z.2))
      (y.elim (pure none) fun y => some <$> (rowRoutine ρ σ).draws.committed A x y.1 y.2) := by
    cases y with
    | none => exact .ret none
    | some y => exact (law_sampler hρ σ A x y.1 y.2).map some
  have all (s : B32) := (Law.fold one n q []).map fun d => (s, fun k : Fin n => d.getD k none)
  refine ((law_string 32).bind (fun s => (all s).near) fun s _ => all s).congr (fun _ _ => rfl) ?_
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.bind _) (funext fun d => congrArg PMF.pure (Prod.ext rfl (funext fun k => by simp; rfl)))

theorem fair : Fair := fun _ _ _ _ σ _ h r A x _ q => beyond_fair (law_committed (h r) (σ r) A x q)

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
theorem retry_map {t : ℕ → Option (α × ℕ)} (g : α → β) {keep : α → Prop} {keep' : β → Prop} (h : ∀ a, keep' (g a) ↔ keep a) (i) :
    retry (fun j => (t j).map fun y => (g y.1, y.2)) keep' i = (retry t keep i).map fun y => (g y.1, y.2) := by
  have tr (n) : tried (fun j => (t j).map fun y => (g y.1, y.2)) n i = tried t n i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tried, tried, ih]; cases tried t n i <;> simp [Function.comp_def]
  have s (n) : (tried t n i >>= fun j => (t j).map fun y => (g y.1, y.2)) = (tried t n i >>= t).map fun y => (g y.1, y.2) := by
    cases tried t n i <;> rfl
  have p : (fun n => ∃ x ∈ (tried t n i >>= t).map fun y => (g y.1, y.2), keep' x.1) = fun n => ∃ x ∈ tried t n i >>= t, keep x.1 :=
    funext fun n => by cases tried t n i >>= t <;> simp [h]
  unfold retry
  simp only [tr, s, p]
  split <;> rfl
/-- The nonce reads the rest, the values of the key and the matrix, and the width of cells does not move it. -/
theorem build_eq {ρ t t' x A A'} {k : Common.KeyOnly.Public} (sp : Split ρ) (h : Holding ρ t x) (h' : Holding ρ t' x) (hA : SameMatrix A k)
    (hA' : SameMatrix A' k) (a : t.inverse = t'.inverse) (b : t.phi = t'.phi) (c c' : ℕ) (g : Fin 257 → ℤ) (f i) :
    Nonce.build t A c ((List.ofFn g).take 256) f i = (Nonce.build t' A' c' ((List.ofFn g).take 256) f i).map fun y =>
      (⟨y.1.y, (Nonce.image A y.1.y).map (· / c)⟩, y.2) := by
  obtain rfl : A = A' := Vector.ext fun r hr => Vector.ext fun s hs => by
    have : Fips204.intt A[r][s] = Fips204.intt A'[r][s] :=
      Vector.ext fun y hy => (hA ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).trans (hA' ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).symm
    exact Function.LeftInverse.injective Fips204.ntt_intt this
  have d : drawn t = drawn t' := by unfold drawn drawn₂; rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]
  rw [Nonce.build, Nonce.build, ← retry_map (fun y : Glaze.Nonce => (⟨y.y, (Nonce.image A y.y).map (· / c)⟩ : Glaze.Nonce))
    (keep := fun x => Common.q - 1 ∉ Nonce.image A x.y) (keep' := fun x => Common.q - 1 ∉ Nonce.image A x.y) fun _ => .rfl]
  refine congrArg (retry · _ i) (funext fun j => ?_)
  rw [attempt_eq t A c _ (centres_eq sp h g), attempt_eq t' A c' _ (centres_eq sp h' g), d, a, b]
  cases drawn t' f j with
  | none => rfl
  | some y => simp only [Option.bind_some, Option.map_map, Function.comp_def]
theorem sampler_eq {ρ σ t A x e a w r} {fixed : Fixed} {k : Common.KeyOnly.Public} (sp : Split ρ) (cell : ℕ) (h : Holding ρ t x)
    (hσ : σ x e.κ = (t.inverse, t.phi)) (hA : SameMatrix A k) (hr : Turns r w.word) (ha : fixed.direction = List.ofFn a) (hj : fixed.j = e.j.val)
    (hj' : fixed.j' = e.j'.val) (f i) : sampler ρ σ k.1.2 x (e, a) w f i = (committing t A cell fixed (w.shift.val, w.shift'.val) r f i).map fun y =>
      ((((y.1.1.rho + 2 ^ 53) / 2 ^ 54, y.1.1.rho, fn y.1.1.g), pairOf y.1.2.y), y.2) := by
  have e1 := (same_turn (turns w.word) a).trans (same_turn hr a).symm
  have e3 (ρ') : ∃ g : Fin 257 → ℤ, (Rotation.apply r (List.ofFn a)).map (fun v => rounded (ρ' * v) 64) = List.ofFn g :=
    ⟨_, by rw [same_turn hr, List.map_ofFn]⟩
  have e2 := build_eq (k := ((0, k.1.2), 0)) sp (holding ρ x (σ x e.κ)) h (same_ntt _) hA (by rw [hσ]; rfl) (by rw [hσ]; rfl) 8184 cell
  obtain ⟨g, e3⟩ := e3 (Normal.radius (Sample.shell e.j.val e.j'.val (w.shift.val, w.shift'.val)) f i)
  simp only [sampler, committing, Sample.latent, ha, hj, hj', e1, e3, e2, Option.map_map, Function.comp_def]

end Refine.Glaze.Play
