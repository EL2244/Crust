import Sylvanite.Witness.ClientWins
import Sylvanite.Witness.ClientAlgebra
import Sylvanite.Witness.Live
/-! Attackers on the key game that only load keys, for any scheme, and a key without a witness. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {M : Model Q R}

namespace Scheme
variable (S : Scheme Q R Leak)

def loadAll : List Load → Env M Leak Unit
  | [] => pure ()
  | l :: ls => call (RG := Cli.Ans Leak) (.load l) >>= fun _ => loadAll ls

/-- Makes `k` and has the clients load the keys `f k`. -/
def keyLoader (gen : Comp Q R (Option K)) (f : K → List Load) : Env M Leak Unit :=
  alone (hon gen) >>= fun k => loadAll (k.elim [] f)

def afterLoads : List Load → S.Clients → Comp Q R S.Clients
  | [], s => pure s
  | l :: ls, s => S.clients ⊤ (.load l) s >>= fun o => afterLoads ls o.2

/-- The checks of the key game, one for each clause and key. -/
def keyClauseChecks (good : Bytes → Bytes → Comp Q R Bool) (s : S.Clients) : List (Comp Q R Bool) :=
  s.pinned.map (fun v => pure (v.1 == v.2)) ++
    s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
    s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
      (· == some v.2) <$> S.shorten pk

theorem serve_loadAll (ls s) :
    serve (M := M) (S.clients ⊤) (loadAll ls) s = ((), ·) <$> hon (S.afterLoads ls s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih => simp only [loadAll, afterLoads, serve_bind, serve_call, ih, hon_bind, _root_.map_bind]

theorem hashes_loader {gen : Comp Q R (Option K)} {n} (h : gen.QBound n) (f) :
    Model.Hashes (keyLoader (M := M) (Leak := Leak) gen f) n := by
  have : ∀ ls, Model.Hashes (loadAll (M := M) (Leak := Leak) ls) 0 := fun ls => by
    induction ls with
    | nil => exact .pure _ _
    | cons l ls ih => exact (hashes_call _).bind fun _ => ih
  exact (hashes_alone h).bind fun _ => this _

theorem every_not_true {H : ∀ q, R q} {l : List (Comp Q R Bool)} {c} (hc : c ∈ l)
    (h : ¬ May H c true) : ¬ May H (every l) true := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    intro e
    obtain ⟨b, hb, e⟩ := may_bind e
    obtain ⟨r, hr, e⟩ := may_bind e
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 (may_pure e).symm
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [h hb, ih hc hr]

/-- The loader wins unless `gen` fails. -/
theorem le_keyAdv {ok} (hM : M.Pointwise ok) {good} {gen : Comp Q R (Option K)} {f ε}
    (hg : Pr (M.run (hon gen)) (· = none) ≤ ε)
    (h : ∀ H k, May H gen (some k) → ∀ s, May H (S.afterLoads (f k) {}) s →
      ∃ c ∈ S.keyClauseChecks good s, ¬ May H c true) :
    1 - ε ≤ S.keyAdv good (keyLoader (M := M) gen f) := by
  have e : S.keyAdv good (keyLoader (M := M) gen f) = M.run (hon (gen >>= fun k =>
      S.afterLoads (k.elim [] f) {} >>= fun s => every (S.keyClauseChecks good s))) false := by
    rw [keyAdv]; congr 2
    simp only [keyLoader, serve_bind, serve_alone, serve_loadAll, hon_bind, bind_map_left, bind_assoc]
    rfl
  rw [e, ← pr_false_eq, tsub_le_iff_right, ← Pr_add_not _ (· = false)]
  refine add_le_add le_rfl ((hM.pr_le (c' := hon gen) (E' := (· = none)) (ε := 0)
    fun H _ τ e t => ?_).trans (by simpa using hg))
  rw [at_run_hon, at_run_hon, add_zero, eval_bind, pr_bind_ex, ← PMF.bind_pure (gen.eval H), pr_bind_ex,
    PMF.bind_pure]
  refine ex_mono _ ?_
  rintro (_ | k) hk
  · exact (Pr_le_one ..).trans_eq (by simp)
  · refine (pr_eq_zero fun b hb e => ?_).le.trans zero_le
    obtain rfl : b = true := by simpa using e
    obtain ⟨s, hs, hb⟩ := may_bind hb
    obtain ⟨c, hc, e⟩ := h H k hk s hs
    exact every_not_true hc e hb

section
variable {S} {H : ∀ q, R q} {good : Bytes → Bytes → Comp Q R Bool} {pk r l ck}
  (hv : Gives H (S.validate pk r) (l, some ck))
include hv

theorem lost_good (h : ¬ May H (good pk (S.cref ck)) true) (s) (hs : May H (S.afterLoads [.full pk r] {}) s) :
    ∃ c ∈ S.keyClauseChecks good s, ¬ May H c true := by
  simp [afterLoads, clients, May, hv] at hs
  subst hs
  refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), fun e => ?_⟩
  obtain ⟨b, hb, e⟩ := may_map e
  obtain rfl := (Bool.and_eq_true_iff.1 e).1
  exact h hb

theorem lost_pin {r'} (hr : r = some r') (h : r' ≠ S.cref ck) (s)
    (hs : May H (S.afterLoads [.full pk r] {}) s) : ∃ c ∈ S.keyClauseChecks good s, ¬ May H c true := by
  subst hr
  simp [afterLoads, clients, May, hv] at hs
  subst hs
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)),
    fun e => h (by simpa using may_pure e)⟩

theorem lost_id {pk' r' l' ck'} (hv' : Gives H (S.validate pk' r') (l', some ck'))
    (e : S.cref ck' = S.cref ck) (h : pk ≠ pk') (s)
    (hs : May H (S.afterLoads [.full pk r, .full pk' r'] {}) s) :
    ∃ c ∈ S.keyClauseChecks good s, ¬ May H c true := by
  simp [afterLoads, clients, May, hv, hv', e] at hs
  subst hs
  refine ⟨_, List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))), fun e => ?_⟩
  obtain ⟨b, -, e⟩ := may_map e
  simp [h] at e

theorem lost_short {sh l' ck'} (hv' : Gives H (S.stored sh (S.cref ck)) (l', some ck'))
    (e : S.cref ck' = S.cref ck) (h : ¬ May H (S.shorten pk) (some sh)) (s)
    (hs : May H (S.afterLoads [.full pk r, .short sh (S.cref ck)] {}) s) :
    ∃ c ∈ S.keyClauseChecks good s, ¬ May H c true := by
  simp [afterLoads, clients, May, hv, hv', e] at hs
  subst hs
  refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), fun e => ?_⟩
  simp only [List.lookup_cons_self, Option.elim_some] at e
  obtain ⟨b, hb, e⟩ := may_map e
  obtain rfl : b = some sh := by simpa using e
  exact h hb
end

/-- A key from a fresh seed. -/
noncomputable def freshKey : Comp Q R (Option (S.SK × Bytes)) :=
  Prod.snd <$> (coin S.seed >>= S.keyGen)

/-- Two keys, if their references differ. -/
noncomputable def twoKeys : Comp Q R (Option ((S.SK × Bytes) × S.SK × Bytes)) := do
  let k ← S.freshKey
  let k' ← S.freshKey
  pure (k.bind fun a => k'.bind fun b => if S.ref a.1 = S.ref b.1 then none else some (a, b))

theorem freshKey_le (H : ∀ q, R q) (t xs) : Pr (S.freshKey.eval H) (· = none) ≤
    Pr ((Witness.Live.once S t xs).eval H) (· = false) := by
  simp only [Witness.Live.once_keyed, Witness.Live.keyed, freshKey, eval_map, eval_bind, Pr_map,
    pr_bind_ex]
  refine ex_mono _ fun s _ => ?_
  rw [← PMF.bind_pure ((S.keyGen s).eval H), pr_bind_ex, PMF.bind_pure]
  refine ex_mono _ ?_
  rintro ⟨l, _ | k⟩ -
  · simp
  · simp

theorem twoKeys_le {ok} (hM : M.Pointwise ok) {ε ε'}
    (h : Pr (M.run (hon S.freshKey)) (· = none) ≤ ε) (hf : S.FreshCore M ε') :
    Pr (M.run (hon S.twoKeys)) (· = none) ≤ 2 * ε + ε' := by
  refine (hM.pr_le_sum (ι := Bool) Finset.univ
    (B := fun b => cond b (Option (S.SK × Bytes)) (Option (S.SK × Bytes) × Option (S.SK × Bytes)))
    (d := fun
      | true => hon S.freshKey
      | false => hon (do
        let k ← Comp.coin S.seed >>= S.keyGen
        let k' ← Comp.coin S.seed >>= S.keyGen
        pure (k.2, k'.2)))
    (F := fun
      | true => (· = none)
      | false => fun o => ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1)
    (a := fun b => cond b 2 1) (ε := 0) fun H _ τ e t => ?_).trans ?_
  swap
  · simp only [Fintype.sum_bool, cond, add_zero, one_mul]
    exact add_le_add (by gcongr) hf
  simp only [Fintype.sum_bool, cond, add_zero, one_mul, at_run_hon]
  let p := (coin S.seed >>= S.keyGen).eval H
  let j := p.bind fun k => p.map fun k' => (k.2, k'.2)
  have e0 : S.freshKey.eval H = p.map Prod.snd := eval_map ..
  have e1 : S.twoKeys.eval H = j.map fun o =>
      o.1.bind fun a => o.2.bind fun b => if S.ref a.1 = S.ref b.1 then none else some (a, b) := by
    simp only [twoKeys, eval_bind, e0, j, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
  have e2 : (do
      let k ← Comp.coin S.seed >>= S.keyGen
      let k' ← Comp.coin S.seed >>= S.keyGen
      pure (k.2, k'.2) : Comp Q R _).eval H = j := by
    rw [eval_bind]; congr 1; funext k; rw [eval_bind]; rfl
  have a1 : Pr j (·.1 = none) = Pr (p.map Prod.snd) (· = none) := by
    rw [← Pr_map j Prod.fst (· = none)]
    simp only [j, PMF.map_bind, PMF.map_comp]
    exact congrArg (Pr · _) (congrArg p.bind (funext fun a => PMF.map_const p a.2))
  have a2 : Pr j (·.2 = none) = Pr (p.map Prod.snd) (· = none) := by
    rw [← Pr_map j Prod.snd (· = none)]
    simp only [j, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [e0, e1, e2, Pr_map, two_mul]
  conv_rhs => lhs; lhs; rw [← a1]
  rw [← a2]
  refine le_trans (Pr_mono _ ?_) ((Pr_or ..).trans (add_le_add (Pr_or ..) le_rfl))
  rintro ⟨_ | a, _ | b⟩ - e
  · exact .inl (.inl rfl)
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr ⟨a, b, rfl, by simpa using e⟩

theorem may_twoKeys {H : ∀ q, R q} {a b} (h : May H S.twoKeys (some (a, b))) :
    May H S.freshKey (some a) ∧ May H S.freshKey (some b) ∧ S.ref a.1 ≠ S.ref b.1 := by
  obtain ⟨k, hk, h⟩ := may_bind h
  obtain ⟨k', hk', h⟩ := may_bind h
  have := may_pure h
  rcases k with _ | k; · cases this
  rcases k' with _ | k'; · cases this
  simp only [Option.bind_some] at this
  split_ifs at this with e
  cases this
  exact ⟨hk, hk', e⟩

end Scheme
end Sylvanite.Final

namespace Sylvanite.Witness
open Params _root_.Sylvanite.Neg

/-- With `B = U = 0` and `t V` a constant far from zero there is no short witness, whatever `A`. -/
theorem badKey_noWitness {P : Params} (col : Fin P.m) {F0 F1 F2 : ℕ} {σ₁ σv : ℝ} {a b c : ℤ}
    (ha : nsq P.t * F1 ≤ a ^ 2) (hb : F2 ≤ b ^ 2) (h0 : 0 ≤ a ∧ 0 ≤ b)
    (hc : a + b < c ∧ c + a + b < P.q) (A : P.MatA) :
    ¬ ∃ w : P.PkWit, w.Encrypts ⟨badKey P col fun _ => c, A⟩ ∧ Privacy.K1s F0 F1 F2 σ₁ σv w := by
  rintro ⟨w, ⟨-, hV⟩, -, h1, h2, -⟩
  have e := congrFun (congrFun hV col) (0, col)
  simp only [badKey, Matrix.of_apply, if_true, Matrix.transpose_zero, Matrix.zero_mul, zero_add,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, PkWit.diag, smul_eq_mul] at e
  have e' : P.red (c - (P.tz * w.Pv col (0, col) + P.incl (w.kt 0))) = 0 := by
    rw [map_sub, map_add, map_mul, map_intCast, show P.red P.tz = P.tq from rfl]
    linear_combination P.tq * e - ((c : P.Rq) - P.red (P.incl (w.kt 0))) * tq_mul_tinv P
  have n1 : nsq (w.Pv col (0, col)) ≤ F1 := by
    have := (Finset.single_le_sum (f := fun c => (nsq (w.Pv col c) : ℝ))
      (fun _ _ => by exact_mod_cast nsq_nonneg _) (Finset.mem_univ (0, col))).trans
      ((Finset.single_le_sum (f := fun i => ∑ c, (nsq (w.Pv i c) : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by exact_mod_cast nsq_nonneg _)
      (Finset.mem_univ col)).trans h1)
    exact_mod_cast this
  have n2 : nsq (w.kt 0) ≤ F2 := by
    have := (Finset.single_le_sum (f := fun b => (nsq (w.kt b) : ℝ))
      (fun _ _ => by exact_mod_cast nsq_nonneg _) (Finset.mem_univ 0)).trans h2
    exact_mod_cast this
  have x1 : |coeff (P.tz * w.Pv col (0, col)) 0| ≤ a := abs_le_of_sq_le_sq' ((coeff_mul_sq_le ..).trans
    (le_trans (by rw [nsq_tz]; gcongr; exact nsq_nonneg _) ha)) h0.1 |> abs_le.2
  have x2 : |coeff (P.incl (w.kt 0)) 0| ≤ b := abs_le_of_sq_le_sq' ((sq_coeff_le_nsq ..).trans
    (by rw [nsq_incl]; omega)) h0.2 |> abs_le.2
  have z := congrArg (coeff · 0) e'
  have one : coeff (c : P.Rz) 0 = c := by
    rw [← mul_one (c : P.Rz), coeff_intCast_mul, ← map_one (AdjoinRoot.of _), coeff_of]; simp
  simp only [coeff_map, map_sub, map_add, Pi.sub_apply, Pi.add_apply, map_zero, Pi.zero_apply, one,
    eq_intCast] at z
  rw [← Int.cast_add, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  rw [abs_le] at x1 x2
  have := Int.le_of_dvd (by omega) z
  omega

end Sylvanite.Witness
