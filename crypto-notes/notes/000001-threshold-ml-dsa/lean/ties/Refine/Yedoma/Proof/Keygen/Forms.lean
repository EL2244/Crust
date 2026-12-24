import Refine.Yedoma.Statement.KeygenSafe
import Refine.Yedoma.Proof.Key.Salt
import Refine.SeedEngine.Proof.Roots
import Refine.SeedEngine.Proof.Digits
import ExactSeeds.Proof.LinesDigit
import Fips204.Proof.Model
/-! # The forms of a holder give the key -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma _root_.ExactSeeds _root_.ExactSeeds.Lines
open Common (Fq)

theorem num_top (x : ℕ) : (num 4 fun j => bit x (6 + j)) = x % 2 ^ 10 / 64 := by
  have : (fun j => bit x (6 + j)) = bit (x / 64) := funext fun j => by simp [bit, pow_add, Nat.div_div_eq_div_mul]
  rw [this, Proof.num_bit]; omega

theorem mapM_get {α β : Type} [Inhabited β] {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → ∀ i (h : i < l.length),
    i < m.length ∧ f l[i] = some m[i]!
  | a :: l, m, e, i, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, eb, m', em, rfl⟩ := e
    cases i with
    | zero => simpa using eb
    | succ i => simpa using mapM_get em i (by simpa using h)

/-- On true squares and cubes each point of trits is a trit. -/
theorem trit_of {a b o : List ℕ} {n y} (hn : n ≤ o.length)
    (h : ∀ j < o.length, (b[j]! : Fq) = (a[j]! : Fq) ^ 2 ∧ (o[j]! : Fq) = (a[j]! : Fq) ^ 3) (e : SeedEngine.trits a b o n = .ok y) {i} (hi : i < n) :
    ∃ t : Fin 3, y[i]! = (t.val : Fq) - 1 := by
  unfold SeedEngine.trits SeedEngine.digitPoints at e
  split at e
  · cases e
  rename_i red
  split at e
  · cases e
  cases em : (List.range n).mapM (SeedEngine.pick o n) with
  | none => rw [em] at e; cases e
  | some m =>
    rw [em] at e
    obtain rfl : m.map _ = y := Except.ok.inj e
    obtain ⟨lt, ep⟩ := mapM_get em i (by simpa using hi)
    rw [List.getElem_range] at ep
    obtain ⟨h1, h2, -⟩ := SeedEngine.Proof.bitsAndTrits_holds.1 o n i _ hi hn ep
    obtain ⟨e1, e2⟩ := h _ h1
    have ne : (a[m[i]!]! : Fq) ≠ 0 := fun z => h2 (by
      rw [z, zero_pow (by decide), ZMod.natCast_eq_zero_iff] at e2
      refine Nat.eq_zero_of_dvd_of_lt e2 (not_le.1 fun q => red ⟨_, ?_, q⟩)
      rw [getElem!_pos o _ h1]; exact List.getElem_mem h1)
    have := (SeedEngine.Proof.bitsAndTrits_holds.2 _ ne).2.1
    rw [← e1, ← e2] at this
    rw [getElem!_pos (m.map _) i (by simpa using lt), List.getElem_map, ← getElem!_pos m i lt]
    rcases this with t | t | t
    exacts [⟨0, by rw [t]; simp⟩, ⟨1, by rw [t]; simp⟩, ⟨2, by rw [show _ = (1 : Fq) from t]; norm_num⟩]

theorem paired_form (a b o : List ℕ) (n y) (hn : 2 * n ≤ o.length)
    (h : ∀ j < o.length, (b[j]! : Fq) = (a[j]! : Fq) ^ 2 ∧ (o[j]! : Fq) = (a[j]! : Fq) ^ 3) (e : SeedEngine.trits a b o (2 * n) = .ok y) (i)
    (hi : i < n) : ∃ τ, ((paired y n)[i]! : Fq) = coefficient τ := by
  obtain ⟨t, et⟩ := trit_of hn h e (i := i) (by omega)
  obtain ⟨u, eu⟩ := trit_of hn h e (i := n + i) (by omega)
  refine ⟨(u, t), ?_⟩
  have : (paired y n)[i]! = (y[i]! + 3 * y[n + i]!).val := by simp [paired, hi]
  rw [this, ZMod.natCast_zmod_val, et, eu, coefficient]
  push_cast
  ring

theorem fold_form (k : Code) (sums all : List ℕ) (l) (τ : Fin 5 → Fin 3 × Fin 3) (i : Fin 5) (T T₀ b : ℕ) (hl : l < sums.length)
    (h1 : T / 2 ^ 23 ≤ 126) (h : ∀ e : Fin 5, (all[e * sums.length + l]! : Fq) = coefficient (τ e))
    (h2 : (T : Fq) = sums[l]! + (spread k sums all)[l]! + k.offset 23) (h3 : (T₀ : Fp) = b + k.offset 10) :
    let four := num 4 fun j => foldQ (bit T) (4 * i + j)
    let top := num 4 fun j => bit (fold 10 3 (T₀ + four)) (6 + j)
    four = coefficient (τ i) + 4 ∧ ((T₀ + four) / 2 ^ 10 ≤ 19 → top ≠ 0 →
      (shortPoint k (num 6 (bit (fold 10 3 (T₀ + four))) + 64 * top) b : Fp) = coefficient (τ i)) := by
  intro four top
  have q0 : (8380417 : Common.Fq) = 0 := by exact_mod_cast ZMod.natCast_self 8380417
  have es : (spread k sums all)[l]! = (0x44444 - k.keyConstant - sums[l]! +
      ∑ i ∈ Finset.range 5, (all[i * sums.length + l]! : Fq) * 16 ^ i : Fq).val := by
    rw [spread, getElem!_pos _ l (by simpa only [List.length_map, List.length_range] using hl), List.getElem_map, List.getElem_range]
    rfl
  obtain ⟨e1, e2⟩ := Proof.keyDigits.2 τ T i h1 (by
    rw [h2, es, ZMod.natCast_zmod_val, ← Fin.sum_univ_eq_sum_range (fun i => (all[i * sums.length + l]! : Fq) * 16 ^ i) 5]
    simp only [h]
    rw [Code.keyConstant, ZMod.natCast_mod]
    simp only [Fin.sum_univ_five]
    push_cast
    linear_combination -q0)
  refine ⟨e1, fun h4 h5 => ?_⟩
  have e3 := (e2 T₀ (-T₀) (by simp) h4).2 (fold 10 3 (T₀ + four) % 2 ^ 10) (by
    rw [shown, if_neg (by rw [← num_top]; exact h5)]; simp; rfl)
  rw [shortPoint, ZMod.natCast_zmod_val, show top = _ from num_top _, Proof.num_bit,
    show ∀ x : ℕ, x % 2 ^ 6 + 64 * (x % 2 ^ 10 / 64) = x % 2 ^ 10 by omega, ← e3, h3, Code.shortConstant, ZMod.natCast_mod]
  push_cast
  ring

theorem kept_form [X : Engine] (x : Slot) (r l r') (top : ℕ → ℕ) (run : Holder.keptLanes x r = some (l, r'))
    (h : ∀ i < x.short.count, Pieces.number (replies r) (x.digits.drop 6) i = some (top i)) :
    l = (keptList (fun i : Fin x.short.count => top i ≠ 0) (·.val) id).take x.count := by
  classical
  simp only [Holder.keptLanes, run_bind, run_need] at run
  obtain ⟨_, _, ⟨-, e⟩, run⟩ := run
  cases e
  have := foldlM_keeps (fun i out s => s = r ∧ out = ((List.range i).filter (top · ≠ 0)).take x.count) run ⟨rfl, by simp⟩ (by
    rintro i hi out s out' s' ⟨rfl, rfl⟩ e
    simp only [List.getElem_range, List.length_range] at e hi
    rw [List.range_succ, List.filter_append]
    split at e
    · rename_i lt
      have full : ((List.range i).filter (top · ≠ 0)).length < x.count := by
        rw [List.length_take] at lt; omega
      simp only [Play.shown, run_bind', Option.bind_some, h i hi, liftM, monadLift, MonadLift.monadLift, StateT.lift, Option.bind_eq_bind,
        Option.pure_def, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨rfl, ?_⟩
      rw [List.take_of_length_le full.le, List.take_of_length_le (by by_cases t : top i = 0 <;> simp [t] <;> simp at full <;> omega)]
      by_cases t : top i = 0 <;> simp [t]
    · rename_i ge
      cases e
      exact ⟨rfl, (List.take_append_of_le_length (by rw [List.length_take] at ge; omega)).symm⟩)
  rw [this.2, List.length_range, keptList]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.ofFn_id]
  congr 1
  exact List.filter_congr fun i _ => by simp

theorem image_form (rho) (s : List ℕ) (l : List ℤ) (K) (hK : K ∈ keyOf l) (h : ∀ i < 2816, ((s[i]! : ℕ) : Fq) = l.getD i 0) (i : Fin (6 * 256)) :
    (((image rho s)[i.val]! : ℕ) : Fq) = Common.image (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used rho)) K i := by
  unfold keyOf at hK
  split at hK
  swap
  · cases hK
  cases hK
  generalize hA : Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used rho = A
  have hi : i.val < 1536 := i.isLt
  let z : Vector Fips204.R 5 := .ofFn fun a => .ofFn fun b => l.getD (256 * a.val + b.val) 0
  have ez : Fips204.modq z = polys 5 s := by
    ext a ha b hb
    simp only [z, polys, Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn]
    exact (h _ (by omega)).symm
  have ev : Fips204.toVec z = fun j : Fin (5 * 256) => l.getD j 0 := funext fun j => by
    simp only [z, Fips204.toVec, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod]
  have := congrFun (Fips204.app_toMat A z) i
  rw [ev, ez, ← Fips204.matrixVectorNTT_intt] at this
  simp only [image, hA, Common.image, Pi.add_apply, this, Common.modq]
  rw [← h _ (by omega)]
  simp only [hi, List.length_map, List.length_range, getElem!_pos, List.getElem_map, List.getElem_range, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_zmod_val, Fips204.toVec, Fin.getElem_fin, Fin.coe_divNat, Fin.coe_modNat]
  generalize (Fips204.matrixVectorNTT A _).map Fips204.intt = w
  rw [getElem!_pos w (i.val / 256) (show i.val / 256 < 6 by omega)]
  exact congrArg (· + _) (getElem!_pos _ (i.val % 256) (show i.val % 256 < 256 by omega))

theorem seed_form (words : List U64) (h : 4 ≤ words.length) :
    (seed words).length = 32 ∧ number (seed words) = SeedEngine.wide (words.take 4) := by
  have (l : List U64) : (l.flatMap (le 8 ·.val)).length = 8 * l.length ∧ number (l.flatMap (le 8 ·.val)) = SeedEngine.wide l := by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons x l ih =>
      refine ⟨by simp [ih.1]; omega, ?_⟩
      have : number (le 8 x.val) = x.val := by rw [number_le]; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [List.flatMap_cons, SeedEngine.Proof.wide_cons, ← ih.2]
      simp only [Rust.number, List.map_append, Nat.ofDigits_append, List.length_map, le_length] at this ⊢
      rw [this]; norm_num
  exact ⟨by rw [seed, (this _).1, List.length_take]; omega, (this _).2⟩

theorem key_forms : KeyForms := ⟨paired_form, fold_form, fun x => kept_form x, image_form, seed_form⟩

theorem joins_own (P : ProgramReturns) : JoinsOwn := by
  intro X E L p k dealer kems fresh h m
  obtain ⟨o, e, ho⟩ := P E ⟨0, 0, 0, 0, 0, 0, 0⟩ L p k.terms
  have sealed {k'} (new : Holder.sealed p k dealer kems fresh = some (.ok (h, m), k')) : (Recorded k dealer kems ∧ p.Kind k) ∧ ∃ a s, o = .ok a ∧
      sealedSalt k (standIn p k.terms) (standIn p k.terms) fresh = .ok (s, k') ∧ (h, m) = Holder.begin p k s a := by
    unfold Holder.sealed at new
    split at new
    · cases new
    next yes =>
    simp only [not_or, not_not] at yes
    rw [Option.mem_def.1 e] at new
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at new
    split at new <;> cases new
    exact ⟨⟨yes.2.2, iff_of_true yes.1 (by simpa [Option.isSome_iff_ne_none] using yes.2.1)⟩, _, _, rfl, ‹_›, rfl⟩
  refine ⟨fun ⟨k', new⟩ => let ⟨_, _, s, _, es, _⟩ := sealed new; ⟨s, .inr ⟨k', new, es⟩⟩, fun s new => ?_⟩
  obtain ⟨kind, kid, a, rfl, eh⟩ : (Recorded k dealer kems ∧ p.Kind k) ∧ s.kid = standIn p k.terms ∧ ∃ a, o = .ok a ∧ (h, m) = Holder.begin p k s a := by
    rcases new with ⟨new, rfl⟩ | ⟨k', new, es⟩
    · unfold Holder.new at new
      split at new
      · cases new
      next yes =>
      simp only [not_or, not_not] at yes
      rw [Option.mem_def.1 e] at new
      cases o <;> cases new
      exact ⟨⟨yes.2.2, iff_of_false (not_not.2 yes.1) yes.2.1⟩, rfl, _, rfl, rfl⟩
    · obtain ⟨kind, a, s', eo, es', eh⟩ := sealed new
      cases es.symm.trans es'
      obtain ⟨_, -, _, -, -, kid, -⟩ := sealedSalt_ok es
      exact ⟨kind, kid, a, eo, eh⟩
  cases eh
  refine ⟨kind.1, kind.2, rfl, fun k' b out h' F step => ?_⟩
  · obtain ⟨n, R, plan, -, laid, -, all, -, gd⟩ := ho a rfl
    simp only [Holder.step, Option.elim, Option.map_eq_map, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨y, ey, e1, -⟩ := step
    split at ey
    · cases ey; cases e1
    rename_i same
    refine ⟨not_not.1 same, ?_⟩
    unfold Holder.join at ey
    split at ey
    · cases ey; cases e1
    rename_i r er
    split at ey
    swap
    · cases ey; cases e1
    rename_i body
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 ey
    cases z with
    | error _ => cases e1
    | ok z =>
      obtain ⟨h1, h2, h3⟩ := L.serves.admits _ _ _ _ _ _ _ _ F plan ez
      exact ⟨fun z => L.serves.guarded _ _ _ _ _ _ _ _ plan ez (by rw [gd, Profile.guarding, if_pos z]; rfl), r, er, body, h1, h1.1.1.trans kid, h2.trans all, h3.trans laid.profile.2.2⟩

end Refine.Yedoma.Keygen
