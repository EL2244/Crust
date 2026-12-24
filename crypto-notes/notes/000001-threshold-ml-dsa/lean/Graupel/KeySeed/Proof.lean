import Common.Tools.Calls
import Common.Tools.Given
import Common.Tools.OracleTable
import Common.Tools.RoundingCount
import Graupel.Proof.StockRate
import Graupel.Release.Main
import Graupel.KeySeed.Statement
/-! # Graupel with a dealer that expands the signing key from a seed: the proof -/
noncomputable section
namespace Graupel.KeySeed
open Classical Function Common Common.Threshold
open scoped ENNReal
set_option exponentiation.threshold 500
section
variable {Z α β u : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {ε : ℝ≥0∞} {n m : ℕ}
/-- `F` is a chance that reads the table at `n` points: changing the table on a random set that holds each point with a chance of at most
`ε` adds at most `n ε`. -/
structure Blind (ε : ℝ≥0∞) (n : ℕ) (F : Tab V → ℝ≥0∞) : Prop where
  one : ∀ T, F T ≤ 1
  near : ∀ {Ω : Type} (μ : PMF Ω) (B : Ω → Z → Prop) (T : Ω → Tab V) (T' : Tab V), (∀ ω z, ¬ B ω z → T ω z = T' z) →
    (∀ z, mean μ (fun ω => ind (B ω z)) ≤ ε) → mean μ (fun ω => F (T ω)) ≤ F T' + n * ε
namespace Blind
theorem mono {F : Tab V → ℝ≥0∞} (h : Blind ε n F) (l : n ≤ m) : Blind ε m F :=
  ⟨h.one, fun μ B T T' a s => (h.near μ B T T' a s).trans (by gcongr)⟩
theorem const {c : ℝ≥0∞} (h : c ≤ 1) : Blind ε n fun _ : Tab V => c := ⟨fun _ => h, fun _ _ _ _ _ _ => by simp⟩
theorem draw (l : PMF α) {F : α → Tab V → ℝ≥0∞} (h : ∀ a ∈ l.support, Blind ε n (F a)) : Blind ε n fun T => mean l fun a => F a T :=
  ⟨fun T => mean_le _ fun a ha => (h a ha).one T, fun μ B T T' a s => by
    rw [mean_comm, ← mean_add_const]; exact mean_mono _ fun b hb => (h b hb).near μ B T T' a s⟩
theorem read (z : Z) {F : V z → Tab V → ℝ≥0∞} (h : ∀ v, Blind ε n (F v)) : Blind ε (n + 1) fun T => mean (ro ν z T) fun r => F r.1 r.2 := by
  refine ⟨fun T => mean_le_one _ fun r => (h r.1).one _, fun μ B T T' a s => ?_⟩
  have step (ω) : mean (ro ν z (T ω)) (fun r => F r.1 r.2) ≤
      mean (ro ν z T') (fun r => F r.1 (update (T ω) z (some r.1))) + ind (B ω z) := by
    by_cases b : B ω z
    · rw [ind_pos b]; exact (mean_le_one _ fun r : V z × Tab V => (h r.1).one _).trans le_add_self
    · refine le_trans (le_of_eq ?_) le_self_add
      rcases e : T' z with _ | v
      · rw [ro_none ν e, ro_none ν ((a ω z b).trans e), mean_map, mean_map]
      · rw [ro_some ν e, ro_some ν ((a ω z b).trans e), mean_pure, mean_pure, ← (a ω z b).trans e, update_eq_self]
  refine (mean_mono _ fun ω _ => step ω).trans ?_
  rw [mean_add, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  refine add_le_add ?_ (s z)
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  rw [(mem_ro ν hr).1]
  refine (h r.1).near μ B _ _ (fun ω y b => ?_) s
  by_cases e : y = z
  · subst e; simp
  · simp [update_of_ne e, a ω y b]
/-- A run with at most `m` calls before a value that reads `n` points. -/
theorem run {p : Prog Z V α} (hp : Law.Calls (fun _ => true) p m) {F : α → Tab V → ℝ≥0∞} (h : ∀ a, Blind ε n (F a)) :
    Blind ε (m + n) fun T => mean (lawWith (ro ν) p T) fun r => F r.1 r.2 := by
  induction p generalizing m with
  | ret a => simpa only [lawWith, mean_pure] using (h a).mono (Nat.le_add_left ..)
  | draw l k ih => simpa only [lawWith, mean_bind] using draw l fun b hb => ih b (hp b hb)
  | ask x k ih =>
    have l : 1 ≤ m := hp.1
    simpa only [lawWith, mean_bind] using (read (ν := ν) x fun v => ih v (hp.2 v)).mono (by simp only [Bool.toNat_true]; omega)
end Blind

variable {Q : Type} {R : Q → Type} (H : (x : Q) → u → PMF (R x × u))
theorem mean_cell (z : Z) (T : Tab V) (s : u) (φ) :
    mean (lawWith H (keeps (V := R) ν (.inr z) T) s) φ = mean (ro ν z T) fun r => φ (r, s) := by
  rcases e : T z with _ | v <;> simp only [keeps, e]
  · rw [ro_none ν e, mean_map, mean_lawWith_map, mean_lawWith_sample]
  · rw [ro_some ν e, mean_pure, mean_lawWith_pure]
theorem blind_keeps {p : Prog (Q ⊕ Z) (Two R V) α} (hp : Law.Calls Sum.isRight p m) {φ : α → u → ℝ≥0∞} (h : ∀ a s, φ a s ≤ 1) (s : u) :
    Blind ε m fun T => mean (lawWith H (p.serve (keeps ν) T) s) fun r => φ r.1.1 r.2 := by
  induction p generalizing m s with
  | ret a => simpa only [Prog.serve, lawWith, mean_pure] using Blind.const (h a s)
  | draw l k ih => simpa only [Prog.serve, lawWith, mean_bind] using Blind.draw l fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have e (T) : (Prog.ask x k).serve (keeps ν) T = keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2 := rfl
    simp only [e, mean_lawWith_seq]
    rcases x with y | z
    · simpa only [keeps, mean_lawWith_map, lawWith_call] using
        Blind.draw (H y s) fun r _ => (ih r.1 (hp.2 r.1) r.2).mono (Nat.sub_le ..)
    · have l : 1 ≤ m := hp.1
      exact (funext fun T => mean_cell H z T s _) ▸ (Blind.read (ν := ν) z fun v => ih v (hp.2 v) s).mono (m := m) (by
        simp only [Sum.isRight_inr, Bool.toNat_true]; omega)
theorem mean_high (p : Prog Z V α) (T) (s : u) (φ) :
    mean (lawWith H ((p.via (R' := Two R V) fun z => call (Sum.inr z)).serve (keeps ν) T) s) φ =
      mean (lawWith (ro ν) p T) fun r => φ (r, s) := by
  induction p generalizing T with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, T) fun r => φ (r, s)).symm
  | draw l k ih => simp only [Prog.via, Prog.serve, lawWith, mean_bind, ih]
  | ask z k ih =>
    show mean (lawWith H (keeps ν (.inr z) T >>= fun r => ((k r.1).via fun z => call (Sum.inr z)).serve (keeps ν) r.2) s) φ = _
    rw [mean_lawWith_seq, mean_cell]
    simp only [ih, lawWith, mean_bind]
theorem low_keeps (p : Prog Q R α) (T : Tab V) :
    (p.via (R' := Two R V) fun z => call (Sum.inl z)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
end

variable {O Q I α : Type} {RO : O → Type} {R : Q → Type} (G : Keyed RO R I α) (A : Searcher R I α)
def host : (x : Q ⊕ Expand) → G.σ → Prog (O ⊕ Expand) (Two RO Expand.Ans) (Two R Expand.Ans x × G.σ)
  | .inl x, s => (G.answer x s).via fun z => call (Sum.inl z)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem commute {β : Type} (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) β) (s T) : (p.serve (host G) s).serve (keeps Expand.dist) T =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (keeps Expand.dist) T).serve G.answer s := by
  induction p generalizing s T with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    show (host G x s >>= fun r => (k r.1).serve (host G) r.2).serve _ T =
      _ <$> (keeps Expand.dist x T >>= fun r => (k r.1).serve (keeps Expand.dist) r.2).serve G.answer s
    rcases x with x | z
    · simp only [host, keeps, serve_seq, low_keeps, serve_call, bind_map_left, _root_.map_bind, ih]
    · rcases e : T z with _ | v <;>
        simp only [host, keeps, e, serve_seq, serve_map, serve_call, serve_sample, bind_map_left, _root_.map_bind, ih, Functor.map_map,
          serve_pure, pure_bind, map_pure]
/-- The chance after the dealer has its key, with the table T. -/
def after (k : Key × Pair) (T : Tab Expand.Ans) : ℝ≥0∞ :=
  mean (lawWith (ro G.ν) ((keyFrom k.1 k.2).via G.up >>= G.start) fun _ => none) fun y =>
    mean (lawWith (ro G.ν) (((A y.1.1).serve (keeps Expand.dist) T).serve G.answer y.1.2) y.2) fun r =>
      mean (lawWith (ro G.ν) (G.win r.1.1.1 r.1.2) r.2) fun b => ind b.1
variable {A} {q : ℕ} (hq : ∀ i, Law.Calls Sum.isRight (A i) q)
include hq in
theorem blind_after (k) : Blind (2 ^ 256)⁻¹ q (after G A k) := by
  refine Blind.draw _ fun y _ => ?_
  exact (funext fun T => mean_lawWith_serve (ro G.ν) G.answer ((A y.1.1).serve (keeps Expand.dist) T) ..) ▸
    blind_keeps _ (hq _) (φ := fun a (s : G.σ × Tab RO) => mean (lawWith (ro G.ν) (G.win a s.1) s.2) fun b => ind b.1)
      (fun _ _ => mean_ind_le_one ..) _
variable (A) in
def looping (D : ℕ) (T : Tab Expand.Ans) : ℝ≥0∞ :=
  mean (lawWith (ro Expand.dist) (firstSome expand D) T) fun r => r.1.elim 1 fun k => after G A k r.2
theorem seeded_eq (D) : G.seeded D A = (looping G A D fun _ => none).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_true, Env.law, Env.random, PMF.pure_bind, mean_map, aside, mean_lawWith_map, serve_seq, mean_lawWith_seq, mean_high]
  refine congrArg _ (funext fun ⟨k, T⟩ => ?_)
  rcases k with _ | k
  · exact (mean_pure ..).trans ind_true
  · simp only [Option.elim_some, serve_seq, low_keeps, mean_lawWith_seq, mean_lawWith_map, after]
    refine congrArg _ (funext fun y => congrArg _ (funext fun y => ?_))
    erw [commute, mean_lawWith_map]
    rfl
theorem chance_eq : G.chance (unseeded A) = (mean (unif Key) fun ρ => mean testedKey fun s => after G A (ρ, s) fun _ => none).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_true, Env.law, Env.random, PMF.pure_bind, mean_map]
  simp only [after, keyGen, keyFrom, unseeded, aside, via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, mean_lawWith_seq,
    mean_lawWith_sample, serve_map, mean_lawWith_map]
  refine congrArg _ (funext fun ρ => ?_)
  rw [mean_comm testedKey]
  refine congrArg _ (funext fun _ => ?_)
  iterate 3 (rw [mean_comm testedKey]; refine congrArg _ (funext fun _ => ?_))
  rfl
/-- The table after one seed. -/
def table (ξ : Key) (y : Key × Digest) (s : Pair) : Tab Expand.Ans :=
  update (update (fun _ => none) (.seed ξ) (some y)) (.key y.2) (some s)
theorem mean_expand (φ) : mean (lawWith (ro Expand.dist) expand fun _ => none) φ = mean Stock.key fun s => mean (unif Key) fun ρ =>
    mean (unif (Key × Digest)) fun a => φ (if KeyTest s then some (ρ, s) else none, table a.1 (ρ, a.2) s) := by
  have e : mean (lawWith (ro Expand.dist) expand fun _ => none) φ = mean (unif Key) fun ξ => mean (unif (Key × Digest)) fun y =>
      mean Stock.key fun s => φ (if KeyTest s then some (y.1, s) else none, table ξ y s) := by
    simp only [expand, mean_lawWith_seq, mean_lawWith_sample, lawWith_call, mean_lawWith_pure]
    refine congrArg _ (funext fun ξ => ?_)
    rw [ro_none _ rfl, mean_map]
    refine congrArg _ (funext fun y => ?_)
    dsimp only
    rw [ro_none _ (by rw [update_of_ne (show Expand.key y.2 ≠ .seed ξ from nofun)]), mean_map]
    rfl
  simp only [e, mean_unif_prod]
  rw [mean_comm (unif Key), mean_comm Stock.key]
  refine congrArg _ (funext fun ρ => ?_)
  rw [mean_comm Stock.key]
  exact congrArg _ (funext fun ξ => mean_comm ..)
theorem hidden {F : Tab Expand.Ans → ℝ≥0∞} {n} (h : Blind (2 ^ 256)⁻¹ n F) (ρ s) :
    mean (unif (Key × Digest)) (fun a => F (table a.1 (ρ, a.2) s)) ≤ F (fun _ => none) + n * (2 ^ 256)⁻¹ := by
  refine h.near _ (fun a z => z = .seed a.1 ∨ z = .key a.2) _ _ (fun a z u => ?_) fun z => ?_
  · rw [table, update_of_ne fun e => u (.inr e), update_of_ne fun e => u (.inl e)]
  have guess {n : ℕ} (le : 32 ≤ n) (v : Fin n → Fin 256) : mean (unif (Fin n → Fin 256)) (fun b => ind (v = b)) ≤ (2 ^ 256)⁻¹ := by
    simp only [eq_comm (a := v)]
    rw [mean_ind_eq, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast (show 2 ^ 256 = 256 ^ 32 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) le))
  rcases z with x | x <;> simp only [mean_unif_prod, Expand.seed.injEq, Expand.key.injEq, reduceCtorEq, or_false, false_or, mean_const]
  exacts [guess le_rfl x, guess (by decide) x]
include hq in
theorem loop_le {r : ℝ≥0∞} (rate : chance Stock.key KeyTest * r = 1) (D₀ D : ℕ) (le : D ≤ D₀) :
    looping G A D (fun _ => none) ≤ mean (unif Key) (fun ρ => mean testedKey fun s => after G A (ρ, s) fun _ => none) +
      (r * ((q + 2 * D₀ : ℕ) * (2 ^ 256)⁻¹) + Stock.key.toOuterMeasure {s | ¬ KeyTest s} ^ D) := by
  have blind (D) : Blind (2 ^ 256)⁻¹ (D * 2 + q) (looping G A D) :=
    .run (F := fun (o : Option (Key × Pair)) T => o.elim 1 fun k => after G A k T) (Prog.Calls.firstSome (show Prog.Calls (fun _ => true) expand 2 from fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) D).law
      fun | none => .const le_rfl | some k => blind_after G hq k
  induction D with
  | zero => exact ((blind 0).one _).trans (by rw [pow_zero, ← add_assoc]; exact le_add_self)
  | succ D ih =>
    rw [mean_comm] at ih ⊢
    set made := fun s => mean (unif Key) fun ρ => after G A (ρ, s) fun _ => none
    set g := mean testedKey made with hg
    set p := Stock.key.toOuterMeasure {s | KeyTest s} with hp
    set p' := Stock.key.toOuterMeasure {s | ¬ KeyTest s} with hp'
    set e : ℝ≥0∞ := (q + 2 * D₀ : ℕ) * (2 ^ 256)⁻¹ with he
    have sum : p + p' = 1 := by rw [hp, hp', ← mean_ind, ← mean_ind, mean_ind_add_not]
    have step : looping G A (D + 1) (fun _ => none) ≤ mean Stock.key fun s =>
        (if KeyTest s then made s else 0) + e + ind (¬ KeyTest s) * (g + (r * e + p' ^ D)) := by
      rw [looping, firstSome_succ, mean_lawWith_seq, mean_expand]
      refine mean_mono _ fun s _ => ?_
      by_cases c : KeyTest s
      · simp only [if_pos c, Option.elim_some, mean_lawWith_pure]
        refine le_trans ?_ le_self_add
        rw [← mean_add_const]
        exact mean_mono _ fun ρ _ => (hidden (blind_after G hq (ρ, s)) ρ s).trans (by rw [he]; gcongr; omega)
      · simp only [if_neg c, Option.elim_none, ind_pos c, one_mul, zero_add]
        refine mean_le _ fun ρ _ => (hidden (blind D) ρ s).trans ?_
        rw [add_comm e]
        exact add_le_add (ih (Nat.le_of_succ_le le)) (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
    refine step.trans (le_of_eq ?_)
    have rate : p * r = 1 := rate
    rw [mean_add, mean_add_const, ← mul_mean_given, mean_mul_const, mean_ind, ← testedKey, ← hg, ← hp, ← hp']
    calc p * g + e + p' * (g + (r * e + p' ^ D)) = (p + p') * g + ((p * r) * e + p' * (r * e) + p' ^ (D + 1)) := by rw [rate]; ring
      _ = (p + p') * g + ((p + p') * (r * e) + p' ^ (D + 1)) := by ring
      _ = _ := by rw [sum, one_mul, one_mul]
theorem aside_calls {β : Type} (c : Q → Bool) (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) β) : ∀ n T,
    Law.Calls (Sum.elim c fun _ => false) p n → Law.Calls c (p.serve (keeps Expand.dist) T) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n T h b m => ih b n T (h b m)
  | ask x k ih =>
    intro n T h
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r _ T (h.2 r)⟩
    · show Law.Calls c (keeps Expand.dist (.inr z) T >>= fun r => (k r.1).serve (keeps Expand.dist) r.2) n
      rcases e : T z with _ | v <;> simp only [keeps, e]
      exacts [fun b _ => ih b n _ (h.2 b), ih v n T (h.2 v)]
theorem transfer : Transfer := fun _ _ _ _ _ _ G A => ⟨fun q D hq => by
  have rate := Proof.Sign.Stock.rate
  have top : chance Stock.key KeyTest ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [chance, ← mean_ind]; exact mean_ind_le_one ..)
  have pos : chance Stock.key KeyTest ≠ 0 := fun e => by rw [keyTestRate, e] at rate; norm_num at rate
  have one : mean (unif Key) (fun ρ => mean testedKey fun s => after G A (ρ, s) fun _ => none) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun ρ => mean_le_one _ fun s => (blind_after G hq _).one _)
  have miss : (Stock.key.toOuterMeasure {s | ¬ KeyTest s}).toReal = 1 - keyTestRate := toReal_event_compl Stock.key {s | KeyTest s}
  have fin : Stock.key.toOuterMeasure {s | ¬ KeyTest s} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← mean_ind]; exact mean_ind_le_one ..)
  have a : (chance Stock.key KeyTest)⁻¹ * ((q + 2 * D : ℕ) * (2 ^ 256)⁻¹ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 pos) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
  rw [seeded_eq, chance_eq]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, ENNReal.add_ne_top.2 ⟨a, ENNReal.pow_ne_top fin⟩⟩)
    (loop_le G hq (ENNReal.mul_inv_cancel pos top) D D le_rfl)).trans_eq ?_
  rw [ENNReal.toReal_add one (ENNReal.add_ne_top.2 ⟨a, ENNReal.pow_ne_top fin⟩), ENNReal.toReal_add a (ENNReal.pow_ne_top fin),
    ENNReal.toReal_pow, miss, loss, keyTestRate]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  push_cast
  ring, fun c n i h => Law.calls_map.2 (aside_calls c _ n _ h)⟩
theorem after_sum (G : Keyed RO R I α) (A : Searcher R I α) (k T) : after G A k T + after G.neg A k T = 1 := by
  unfold after
  simp only [Keyed.neg, mean_lawWith_map, ← mean_add, ind_add_ind_not, mean_const]
theorem converse : Converse := fun _ _ I α RO R G A q D hq => by
  have t := (transfer _ _ _ _ _ _ G.neg A).1 q D hq
  have le (G : Keyed RO R I α) (k T) : after G A k T ≤ 1 := le_self_add.trans (after_sum G A k T).le
  have c : G.chance (unseeded A) + G.neg.chance (unseeded A) = 1 := by
    rw [chance_eq, chance_eq, ← ENNReal.toReal_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => le ..)
      (mean_ne_top _ fun _ => mean_le_one _ fun _ => le ..)]
    simp only [← mean_add, after_sum, mean_const, ENNReal.toReal_one]
  have b (G : Keyed RO R I α) : looping G A D (fun _ => none) ≠ ⊤ :=
    mean_ne_top _ fun r => by rcases r with ⟨_ | k, T⟩; exacts [le_rfl, le ..]
  have s : 1 ≤ G.seeded D A + G.neg.seeded D A := by
    rw [seeded_eq, seeded_eq, ← ENNReal.toReal_add (b _) (b _), ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨b _, b _⟩) ?_
    unfold looping
    rw [← mean_add]
    refine (mean_const _ 1).ge.trans (mean_mono _ fun r _ => ?_)
    rcases r with ⟨_ | k, T⟩
    exacts [le_self_add, (after_sum G A k T).ge]
  exact ⟨by linarith, by linarith⟩
theorem leaves_then {β γ : Type} {P : γ → Prop} (p : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
/-- A cap on the outputs passes to the adversary for direct draws. -/
theorem leaves_unseeded {P : α → Prop} {A : Searcher R I α} {i} (h : Leaves P (A i)) : Leaves P (unseeded A i) := by
  have kept (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α) : ∀ T, Leaves P p → Leaves P (Prod.fst <$> p.serve (keeps Expand.dist) T) := by
    induction p with
    | ret a => exact fun _ h => h
    | draw l k ih => exact fun T h b => ih b T (h b)
    | ask x k ih =>
      intro T h
      show Leaves P (Prod.fst <$> (keeps Expand.dist x T >>= fun r => (k r.1).serve (keeps Expand.dist) r.2))
      rw [_root_.map_bind]
      exact leaves_then _ fun r => ih r.1 r.2 (h r.1)
  exact kept _ _ h
theorem starts {τ : Types} {S : Scheme τ O RO} (M : Model S) (ν up rest) (e : S.setup = keyGen.via up >>= rest) : Starts M ν up :=
  ⟨rest, e, fun _ C win A => by
    simp only [Keyed.chance, ofModel, Model.adv, Model.game, Model.play, e, LawfulMonad.bind_assoc, bind_map_left]⟩
theorem models : Models := ⟨fun _ F T N => ⟨starts _ _ _ _ (by rw [via_self]; exact _root_.map_bind ..),
    starts _ _ _ _ (by rw [via_self]; exact (congrArg _ (_root_.map_bind ..)).trans (_root_.map_bind ..)),
    starts _ _ _ _ ((congrArg _ (via_bind ..)).trans (_root_.map_bind ..))⟩,
  fun _ F Z => ⟨starts _ _ _ _ ((congrArg _ (via_bind ..)).trans (_root_.map_bind ..)),
    starts _ _ _ _ ((congrArg _ ((congrArg _ (via_bind ..)).trans (_root_.map_bind ..))).trans (_root_.map_bind ..))⟩,
  fun _ F Z => starts _ _ _ _ ((congrArg _ (via_bind ..)).trans (_root_.map_bind ..))⟩
theorem serve_const {Q Q' α σ K : Type} {R : Q → Type} {R' : Q' → Type} (h : K → (x : Q) → σ → Prog Q' R' (R x × σ)) (κ : K)
    (p : Prog Q R α) (s : σ) : p.serve (σ := K × σ) (fun x s => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (κ, s) =
      (fun r => (r.1, κ, r.2)) <$> p.serve (h κ) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show ((fun r => (r.1, κ, r.2)) <$> h κ x s) >>= (fun r => (k r.1).serve _ r.2) = _ <$> (h κ x s >>= fun r => (k r.1).serve (h κ) r.2)
    simp only [bind_map_left, _root_.map_bind, ih]
theorem mean_closed {u β : Type} (H : (x : Q) → u → PMF (R x × u)) (p : Closed β) (s φ) :
    mean (lawWith H (p.via (·.elim)) s) φ = mean (fixed (fun _ => ()) p) fun b => φ (b, s) := by
  induction p with
  | ret a => exact (mean_pure ..).trans (mean_pure a fun b => φ (b, s)).symm
  | draw l k ih => simp only [Prog.via, lawWith, fixed, mean_bind, ih]
  | ask x => exact x.elim
theorem swap_closed {β γ : Type} (ν : (z : O) → PMF (RO z)) (p : Closed β) (q : Prog O RO γ) (f : β → γ → Prog O RO Prop) :
    (Env.random ν).Pr (q >>= fun c => p.via (·.elim) >>= fun b => f b c) = (Env.random ν).Pr (p.via (·.elim) >>= fun b => q >>= f b) := by
  have e (r : Prog O RO Prop) : (Env.random ν).law r True = mean (lawWith (ro ν) r fun _ => none) fun y => ind y.1 := by
    rw [← mean_ind_true, Env.law, Env.random, PMF.pure_bind, mean_map]; rfl
  simp only [Env.Pr, e, mean_lawWith_seq, mean_closed]
  exact congrArg _ (mean_comm ..)
def goes {τ : Types} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id) (win : Goal S α) (A : Threshold.Adversary S α)
    (y : τ.Pub × (τ.Id → S.State) × S.Shared) : Prog O RO Prop :=
  (A (y.1, fun i => if i ∈ C then some (y.2.1 i) else none)).serve M.answer ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩ >>= fun r => win r.1 r.2
theorem reshares : Reshares := fun E L kem F α C win A => by
  have e : (Reshare.scheme F).setup = (Reshare.rings L kem).via (·.elim) >>= fun k => keyGen.via (fun z => call (Sum.inl z)) >>= fun κ =>
      sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a => pure ((κ.table, k.1), fun s => (Reshare.cores F k.1 κ.table
        (fun i => ringElement κ.ok + ∑ j, Reshare.point i ^ (j.val + 1) • a j) s, k.2 s, k.1), ()) :=
    bind_congr fun k => (congrArg (· >>= _) (via_bind ..)).trans ((LawfulMonad.bind_assoc ..).trans rfl)
  let go := goes (Reshare.model F) C win A
  let f (k : (Reshare.Seat L → kem.EK) × (Reshare.Seat L → Reshare.Ring kem)) (κ : Keys) := sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a =>
    go ((κ.table, k.1), fun s => (Reshare.cores F k.1 κ.table
      (fun i => ringElement κ.ok + ∑ j, Reshare.point i ^ (j.val + 1) • a j) s, k.2 s, k.1), ())
  refine (congrArg (Env.random _).Pr ?_).trans ((swap_closed Reshare.Oracles.dist (Reshare.rings L kem)
    (keyGen.via fun z => call (Sum.inl z)) f).trans (congrArg (Env.random _).Pr ?_))
  · exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (bind_map_left ..).trans ((LawfulMonad.bind_assoc ..).trans
      (bind_congr fun k => (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => (pure_bind ..).trans rfl))))
  · refine Eq.symm ((LawfulMonad.bind_assoc ..).trans ((congrArg (· >>= _) e).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun k =>
      (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => (pure_bind ..).trans rfl))))))
theorem tied : Tied := fun E F T N C B => by
  constructor
  · rw [(release_in_clear E F T N C B).1]
    simp only [Keyed.chance, atRelease, via_self, Release.fromKeys, LawfulMonad.bind_assoc, pure_bind]
    rfl
  · simp only [Keyed.chance, inClear, atRelease, via_self, Release.forgeClear, Release.fromKeys, LawfulMonad.bind_assoc, pure_bind,
      _root_.map_bind, map_pure, serve_const (Release.clearAnswer F T N), bind_map_left]
    rfl
theorem unforgeable : Unforgeable := fun E F T N C ε A qH qS M D tn most few pos right caps hq => by
  intro B limit
  obtain ⟨e, e'⟩ := tied E F T N C B
  exact ⟨e, e', ((transfer _ _ _ _ _ _ _ A).1 qS D hq).trans (add_le_add (e.trans_le
    (unforgeable_at_release E F T N C ε B qH M tn most few pos right caps)) le_rfl), ((transfer _ _ _ _ _ _ _ A).1 qS D hq).trans
    (add_le_add (e'.trans_le ((unforgeable_in_clear E F T N C ε M tn most few pos right).1 B qH caps)) le_rfl)⟩
theorem figure : Figure := by
  have low := Proof.Sign.Stock.rate
  have high : keyTestRate ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [chance, ← mean_ind, ENNReal.ofReal_one]; exact mean_ind_le_one ..)
  have a : (2 : ℝ) ^ (-128 : ℝ) = 1 / 2 ^ 128 := by rw [Real.rpow_neg zero_le_two, one_div]; norm_num
  have b : 1.414 / 2 ^ 128 ≤ (2 : ℝ) ^ (-127.5 : ℝ) := by
    rw [show (-127.5 : ℝ) = -128 + 1 / 2 by norm_num, Real.rpow_add two_pos, a, ← Real.sqrt_eq_rpow]
    have := Real.le_sqrt_of_sq_le (show (1.414 : ℝ) ^ 2 ≤ 2 by norm_num)
    nlinarith [show (0 : ℝ) < 1 / 2 ^ 128 by positivity]
  have c : (1 - keyTestRate) ^ 128 ≤ (1 / 4) ^ 128 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have d : 0 ≤ (1 - keyTestRate) ^ 128 := pow_nonneg (by linarith) _
  unfold Figure loss
  generalize keyTestRate = p at *
  generalize (1 - p) ^ 128 = x at *
  have up : ((2 ^ 128 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / p ≤ ((2 ^ 128 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / (3 / 4) := by gcongr
  have down : ((2 ^ 128 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / 1 ≤ ((2 ^ 128 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / p := by gcongr
  exact ⟨by rw [a]; norm_num at down ⊢; linarith, le_trans (by norm_num at up c ⊢; linarith) b⟩
theorem key_le (s : Pair) : Stock.key s ≤ (2 ^ 400)⁻¹ := by
  have one : Stock.key s ≤ boxInt 5 (-4) 8 s.1 := by
    have : Stock.key.map Prod.fst = boxInt 5 (-4) 8 := by
      show PMF.map _ (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)) = _
      simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const, PMF.bind_pure]
    rw [← this, PMF.map_apply]
    exact le_of_eq_of_le (by simp) (ENNReal.le_tsum s)
  refine one.trans ?_
  rw [boxInt_apply]
  split_ifs
  swap; · exact zero_le
  rw [← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast (by decide +kernel : 2 ^ 400 ≤ (8 + 1) ^ (5 * 256)))
def tries : List Key → Prog Expand Expand.Ans (List Pair)
  | [] => .ret []
  | ξ :: l => .ask (.seed ξ) fun y => .ask (.key y.2) fun s => (s :: ·) <$> tries l
def trier (l : List Key) : Searcher Nothing Unit (List Pair) :=
  fun _ => (tries l).via (R' := Two Nothing Expand.Ans) fun z => call (Sum.inr z)
theorem trier_calls (l : List Key) : Law.Calls Sum.isRight (trier l ()) (2 * l.length) := by
  induction l with
  | nil => trivial
  | cons ξ l ih =>
    refine ⟨by simp; omega, fun y => ⟨by simp; omega, fun s => ?_⟩⟩
    have e : 2 * (ξ :: l).length - (Sum.isRight (Sum.inr (Expand.seed ξ) : Empty ⊕ Expand)).toNat -
      (Sum.isRight (Sum.inr (Expand.key y.2) : Empty ⊕ Expand)).toNat = 2 * l.length := by simp; omega
    rw [e]
    show Law.Calls _ (Prog.via _ ((s :: ·) <$> tries l)) _
    rw [via_map]
    exact Law.calls_map.2 ih
theorem val (l k T) : after listing (trier l) k T = mean (lawWith (ro Expand.dist) (tries l) T) fun r => ind (k.2 ∈ r.1) := by
  have inner (s₀ : Pair) (u) : (mean (lawWith (ro Oracle.dist) (((trier l ()).serve (keeps Expand.dist) T).serve (fun x => x.elim) s₀) u) fun r =>
      ind (r.1.2 ∈ r.1.1.1)) = mean (lawWith (ro Expand.dist) (tries l) T) fun r => ind (s₀ ∈ r.1) := by
    rw [mean_lawWith_serve]
    exact mean_high ..
  simp only [after, keyFrom, via_self, listing, LawfulMonad.bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
  simp only [inner, mean_const]
theorem kept {z z' : Expand} {T : Tab Expand.Ans} {r} (hr : r ∈ (ro Expand.dist z T).support) {v} (h : T z' = some v) : r.2 z' = some v := by
  obtain ⟨a, b⟩ := mem_ro _ hr
  rw [a]
  by_cases e : z' = z
  · subst e; rw [update_self, b v h]
  · rw [update_of_ne e, h]
theorem hit (l : List Key) (T) (ξ y s) (m : ξ ∈ l) (a : T (.seed ξ) = some y) (b : T (.key y.2) = some s) :
    1 ≤ mean (lawWith (ro Expand.dist) (tries l) T) fun r => ind (s ∈ r.1) := by
  induction l generalizing T with
  | nil => cases m
  | cons ξ' l ih =>
    simp only [tries, lawWith, mean_bind, mean_lawWith_map]
    refine le_mean _ fun u hu => le_mean _ fun v hv => ?_
    rcases List.mem_cons.1 m with e | m
    · subst e
      have e1 : u.1 = y := (mem_ro _ hu).2 y a
      have e2 : v.1 = s := (mem_ro _ hv).2 s (by rw [e1]; exact kept hu b)
      exact le_mean _ fun r _ => (ind_pos (List.mem_cons.2 (.inl e2.symm))).ge
    · exact (ih v.2 m (kept hv (kept hu a)) (kept hv (kept hu b))).trans (mean_ind_mono _ fun r _ h => List.mem_cons_of_mem _ h)
theorem miss (l : List Key) (T : Tab Expand.Ans) (s : Pair) (h : ∀ d, T (.key d) ≠ some s) :
    mean (lawWith (ro Expand.dist) (tries l) T) (fun r => ind (s ∈ r.1)) ≤ l.length * (2 ^ 400)⁻¹ := by
  induction l generalizing T with
  | nil => simp [tries, lawWith, ind]
  | cons ξ l ih =>
    simp only [tries, lawWith, mean_bind, mean_lawWith_map]
    refine mean_le _ fun u hu => ?_
    have hu' (d) : u.2 (.key d) ≠ some s := by rw [(mem_ro _ hu).1, update_of_ne (show Expand.key d ≠ .seed ξ from nofun)]; exact h d
    refine (mean_mono _ (g' := fun v => ind (v.1 = s) + l.length * (2 ^ 400)⁻¹) fun v hv => ?_).trans ?_
    · by_cases e : v.1 = s
      · rw [ind_pos e]; exact (mean_ind_le_one ..).trans le_self_add
      · refine le_trans (le_trans (mean_ind_mono _ fun r _ m => (List.mem_cons.1 m).resolve_left (Ne.symm e)) (ih v.2 fun d => ?_)) le_add_self
        rw [(mem_ro _ hv).1]
        by_cases c : Expand.key d = .key u.1.2
        · obtain rfl : d = u.1.2 := Expand.key.inj c
          rw [update_self]; exact fun x => e (Option.some.inj x)
        · rw [update_of_ne c]; exact hu' d
    · rw [mean_add_const, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      refine add_le_add le_rfl ?_
      rcases c : u.2 (.key u.1.2) with _ | w
      · rw [ro_none _ c, mean_map]; exact (mean_ind_eq ..).trans_le (key_le s)
      · rw [ro_some _ c, mean_pure, ind_neg fun x : w = s => hu' _ (x ▸ c)]; exact zero_le
theorem needed : Needed := by
  obtain ⟨S, -, card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Key)) (n := 2 ^ 127) (by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel)
  have len : S.toList.length = 2 ^ 127 := by rw [Finset.length_toList, card]
  have hq i : Law.Calls Sum.isRight (trier S.toList i) (2 ^ 128) := by
    have := trier_calls S.toList
    rw [len] at this
    exact this
  have low := Proof.Sign.Stock.rate
  have high : keyTestRate ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [chance, ← mean_ind, ENNReal.ofReal_one]; exact mean_ind_le_one ..)
  refine ⟨trier S.toList, hq, ?_, ?_⟩
  · rw [seeded_eq, looping]
    have top : mean (lawWith (ro Expand.dist) (firstSome expand 128) fun _ => none)
        (fun r => r.1.elim 1 fun k => after listing (trier S.toList) k r.2) ≠ ⊤ := mean_ne_top _ fun r => by
      rcases r with ⟨_ | k, T⟩
      exacts [le_rfl, (blind_after listing hq k).one T]
    refine le_trans ?_ (ENNReal.toReal_mono top (a := chance Stock.key KeyTest * (2 ^ 129)⁻¹) ?_)
    · rw [ENNReal.toReal_mul, ← keyTestRate]; norm_num at low ⊢; linarith
    rw [firstSome_succ, mean_lawWith_seq, mean_expand, chance, ← mean_ind, ← mean_mul_const]
    refine mean_mono _ fun s _ => ?_
    by_cases c : KeyTest s
    swap; · simp [ind_neg c]
    simp only [if_pos c, ind_pos c, one_mul, Option.elim_some, mean_lawWith_pure, val, mean_unif_prod]
    refine le_mean _ fun ρ _ => le_trans ?_ (mean_mono (g := fun ξ => ind (ξ ∈ S)) _ fun ξ _ => ?_)
    · have sum : ∑ a : Key, ind (a ∈ S) = (S.card : ℝ≥0∞) := by
        rw [← Finset.sum_subset (f := fun a => ind (a ∈ S)) (Finset.subset_univ S) fun a _ h => ind_neg h,
          Finset.sum_congr rfl (g := fun _ => 1) fun a h => ind_pos h, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [mean_unif, sum, card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp)]
      exact_mod_cast (by decide +kernel : 256 ^ 32 ≤ 2 ^ 127 * 2 ^ 129)
    by_cases z : ξ ∈ S
    swap; · rw [ind_neg z]; exact zero_le
    rw [ind_pos z]
    exact le_mean _ fun ρ' _ => hit _ _ ξ (ρ, ρ') s (Finset.mem_toList.2 z)
      (by rw [table, update_of_ne (show Expand.seed ξ ≠ .key _ from nofun), update_self]) (update_self ..)
  · have a : listing.chance (unseeded (trier S.toList)) ≤ 1 / 2 ^ 273 := by
      rw [chance_eq]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_le _ fun ρ _ => mean_le _ fun s _ => ?_).trans
        (show ((2 ^ 127 : ℕ) : ℝ≥0∞) * (2 ^ 400)⁻¹ ≤ _ from ?_))
      · rw [val, ← len]; exact miss _ _ _ fun _ => nofun
      · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
          ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
        exact_mod_cast (by decide +kernel : 2 ^ 127 * 2 ^ 273 ≤ 2 ^ 400)
    have c : (1 - keyTestRate) ^ 128 ≤ (1 / 4) ^ 128 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have up : ((0 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / keyTestRate ≤ ((0 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / (3 / 4) := by gcongr
    unfold loss
    generalize (1 - keyTestRate) ^ 128 = x at *
    generalize ((0 : ℕ) + 2 * (128 : ℕ) : ℝ) / 2 ^ 256 / keyTestRate = y at *
    norm_num at a c up ⊢
    linarith
end Graupel.KeySeed

