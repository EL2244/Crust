import Sylvanite.Spec.Final.Crowd
import Sylvanite.Spec.Final.Loads
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-!
Clients with one flaw each, which make no hash calls, lose the client games in every model (random oracle, quantum,
permutation, among other clients). Each attack uses one clause that the attacks on weakened Sylvanite do not use: the second
key of a challenge, short keys, verdicts, leakage, later outputs, and that accepted responses are not errors.
-/
open ENNReal
namespace Sylvanite.Witness.Flaw
open Final Scheme Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G α : Type} {RG : G → Type}

/-- What a client shows. `short` says how it loaded the key, `xs` are the inputs and `r` is the response. -/
structure Client where
  req : (short : Bool) → (xs : List Bytes) → Bytes := fun _ _ => []
  blindLeak : (xs : List Bytes) → Bytes := fun _ => []
  finLeak : (xs : List Bytes) → Bytes := fun _ => []
  fin : (short : Bool) → (xs : List Bytes) → (r : Bytes) → Option (List Bytes) := fun _ xs _ => some xs
  /-- The server's secret, and its answer. -/
  secret : Bytes := []
  resp : (req : Bytes) → Bytes := fun _ => []

/-- One key, the empty string, with the empty short form and reference; the identity as function, and `n` inputs per request. -/
noncomputable def Client.scheme (c : Client) (Q R) (n : ℕ := 1) : Scheme Q R Bytes where
  SK := Unit
  CK := Bool
  St := Bool × List Bytes
  nOut := n
  out := .pure []
  seed := .pure []
  master := .pure []
  derive _ _ := pure []
  keyGen _ := pure ([], some ((), []))
  secret _ := c.secret
  ref _ := []
  blindEval _ _ q := pure ([], some (c.resp q))
  evaluate _ _ x := pure ([], some x)
  verify _ _ x y := pure ([], x = y)
  upkeep _ := pure ([], some [])
  reqId := id
  validate pk r := pure ([], if pk = [] ∧ r.all (· = []) then some false else none)
  shorten _ := pure (some [])
  stored sh r := pure ([], if sh = [] ∧ r = [] then some true else none)
  cref _ := []
  blind k _ xs := pure (c.blindLeak xs, some (c.req k xs, k, xs))
  finalize st r := pure ((c.finLeak st.2, c.fin st.1 st.2 r), st)
  fn _ _ _ x := pure (some x)

/-- Asks `q` and goes on with `k`. -/
abbrev ask (q : G) (k : RG q → M.Adv G RG α) : M.Adv G RG α := .query (.inr q) k

theorem run_pure (a : α) : M.run (.pure a) = .pure a :=
  (congrArg _ (funext fun _ => PMF.pure_map ..)).trans (PMF.bind_const _ (.pure a))

theorem adv_one {p q : M.Prog Bool} {b} (h : p = .pure b) (h' : q = .pure !b) : adv (M.run p) (M.run q) = 1 := by
  cases b <;> simp [h, h', run_pure, adv]

/-! ### The flaws -/

/-- The request shows how the key was loaded. -/
def byForm : Client := { req := fun k _ => if k then [1] else [] }
/-- Selective failure: the client accepts only a response that equals its input. -/
def picky : Client := { fin := fun _ xs r => if xs = [r] then some xs else none }
/-- Blind leaks the input; in `loudFin` Finalize does. -/
def loudBlind : Client := { blindLeak := List.flatten }
def loudFin : Client := { finLeak := List.flatten }

/-! ### Request privacy -/

theorem priv_byForm : (byForm.scheme Q R).privAdv (M := M)
    (ask (.load (.full [] none)) fun _ => ask (.load (.short [] [])) fun _ =>
      ask (.start 0 [] ([[0]], 1, [[0]])) fun r => .pure (r.2 = some [1])) = 1 := adv_one (b := false) rfl rfl

theorem priv_picky : (picky.scheme Q R).privAdv (M := M)
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] ([[0]], 0, [[1]])) fun _ =>
      ask (.finish 0 [1]) fun r => .pure r.2.isSome) = 1 := adv_one (b := false) rfl rfl

theorem priv_loudBlind : (loudBlind.scheme Q R).privAdv (M := M)
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] ([[0]], 0, [[1]])) fun r => .pure (r.1 = [[1]])) = 1 :=
  adv_one (b := false) rfl rfl

theorem priv_loudFin : (loudFin.scheme Q R).privAdv (M := M)
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] ([[0]], 0, [[1]])) fun _ =>
      ask (.finish 0 []) fun r => .pure (r.1 = [[1]])) = 1 := adv_one (b := false) rfl rfl

/-! ### POPRIV2 and batches, at a limit of one error -/

theorem pairs_byForm : (byForm.scheme Q R).popriv2Adv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.load (.short [] [])) fun _ =>
      ask (.req 0 1 [] [[0]] [[0]]) fun r => .pure (r.1.2 = some [1] ∧ r.2.2 = some [])) = 1 := adv_one (b := false) rfl rfl

theorem pairs_picky : (picky.scheme Q R).popriv2Adv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.req 0 0 [] [[0]] [[1]]) fun _ =>
      ask (.fin 0 false [1]) fun r => .pure r.2.1) = 1 := adv_one (b := false) rfl rfl

theorem pairs_loud : (loudBlind.scheme Q R).popriv2Adv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.req 0 0 [] [[0]] [[1]]) fun r =>
      .pure (r.1.1 = [[1]] ∧ r.2.1 = [[0]])) = 1 ∧
    (loudFin.scheme Q R).popriv2Adv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.req 0 0 [] [[0]] [[1]]) fun _ =>
      ask (.fin 0 false []) fun r => .pure (r.1 = [[1]])) = 1 :=
  ⟨adv_one (b := false) rfl rfl, adv_one (b := false) rfl rfl⟩

theorem batch_byForm : (byForm.scheme Q R).batchAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.load (.short [] [])) fun _ =>
      ask (.start [] [] fun i => (i, [[0]])) fun r => .pure (r.2 = some [1])) = 1 := adv_one (b := false) rfl rfl

theorem batch_picky : (picky.scheme Q R).batchAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.start [] [] fun i => (0, [[.ofNat 8 i]])) fun _ =>
      ask (.finish 0 [1]) fun r => .pure r.2) = 1 := adv_one (b := false) rfl rfl

theorem batch_loud : (loudBlind.scheme Q R).batchAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.start [] [] fun i => (0, [[.ofNat 8 i]])) fun r =>
      .pure (r.1 = [[1]])) = 1 ∧
    (loudFin.scheme Q R).batchAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.start [] [] fun i => (0, [[.ofNat 8 i]])) fun _ =>
      ask (.finish 0 []) fun r => .pure (r.1 = [[1]])) = 1 :=
  ⟨adv_one (b := false) rfl rfl, adv_one (b := false) rfl rfl⟩

/-! ### Verifiability and uniqueness, at a limit of one error -/

/-- The empty response gives the right outputs, and any other response takes the place of the last output. -/
def gullible : Client := { fin := fun _ xs r => some (if r = [] then xs else xs.dropLast ++ [r]) }
/-- Clients with a short key compute another function. -/
def twoFaced : Client := { fin := fun k xs _ => some (if k then xs.map (1 :: ·) else xs) }

theorem lost {p : M.Prog Bool} (h : p = .pure false) : M.run p false = 1 := by simp [h, run_pure]

/-- An accepted response is not an error, and the second session and its second output are judged. -/
theorem verif_later : (gullible.scheme Q R 2).verifAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] [[0], [1]]) fun _ => ask (.finish 0 []) fun _ =>
      ask (.start 0 [] [[0], [1]]) fun _ => ask (.finish 1 [2]) fun _ => .pure ()) = 1 := lost rfl

theorem verif_short : (twoFaced.scheme Q R).verifAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.load (.short [] [])) fun _ => ask (.start 1 [] [[0]]) fun _ =>
      ask (.finish 0 []) fun _ => .pure ()) = 1 := lost rfl

theorem won {β} {p : M.Prog β} {b} {E : β → Prop} (h : p = .pure b) (e : E b) : Pr (M.run p) E = 1 := by
  simp [h, run_pure, Pr, e]

/-- Two outputs for one input, from a full and a short key. -/
theorem uniq_forms : (twoFaced.scheme Q R).uniqAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.load (.short [] [])) fun _ =>
      ask (.start 0 [] [[0]]) fun _ => ask (.start 1 [] [[0]]) fun _ =>
      ask (.finish 0 []) fun _ => ask (.finish 1 []) fun _ => .pure ()) = 1 :=
  won rfl ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, [0], [0], [1, 0], .head _, .head _, by decide⟩

/-- Two outputs for one input, at different places of different requests. -/
theorem uniq_places : (gullible.scheme Q R 2).uniqAdv (M := M) 1
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] [[1], [0]]) fun _ => ask (.start 0 [] [[2], [1]]) fun _ =>
      ask (.finish 0 []) fun _ => ask (.finish 1 [3]) fun _ => .pure ()) = 1 :=
  won rfl ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, [1], [1], [3], .head _, .tail _ (.head _), by decide⟩

/-! ### POPRIV1 -/

theorem run_sample {β} {c : M.Prog α} {p : PMF β} {k} (h : c = .sample p k) : M.run c = p.bind fun b => M.run (k b) := by
  subst h
  simp only [Model.run, Comp.run, PMF.map_bind]
  exact PMF.bind_comm ..

theorem run_seed {β} {c : M.Prog α} {b : β} {k} (h : c = .sample (.pure b) k) : M.run c = M.run (k b) :=
  (run_sample h).trans (PMF.pure_bind ..)

theorem pop1_loud : (loudBlind.scheme Q R).popriv1Adv (M := M)
    (ask (.srv (.key none)) fun _ => ask (.trans 0 [] [[0]] [[1]]) fun r => .pure (r.any (·.1.1 = [[], [1], [], []]))) = 1 ∧
    (loudFin.scheme Q R).popriv1Adv (M := M)
    (ask (.srv (.key none)) fun _ => ask (.trans 0 [] [[0]] [[1]]) fun r => .pure (r.any (·.1.1 = [[], [], [], [1]]))) = 1 := by
  constructor <;> exact (congrArg₂ adv (run_seed rfl) (run_seed rfl)).trans (adv_one (b := false) rfl rfl)

/-- The request is the input in clear; the adversary corrupts the key and compares the request with it. -/
theorem pop1_corrupt : (Client.scheme { secret := [1], req := fun _ => List.flatten } Q R).popriv1Adv (M := M)
    (ask (.srv (.key none)) fun _ => ask (.srv (.corrupt 0)) fun sk =>
      ask (.trans 0 [] [[0]] [[1]]) fun r => .pure (r.any (·.1.2.1 = sk))) = 1 :=
  (congrArg₂ adv (run_seed rfl) (run_seed rfl)).trans (adv_one (b := false) rfl rfl)

noncomputable abbrev coinFlip := PMF.uniformOfFintype Bool

section
variable {c : M.Prog Bool} {y : Bool} {a b : ℝ≥0∞}

theorem at_pure (x : Bool) (h : c = .pure x) : M.run c true = x.toNat := by cases x <;> simp [h, run_pure]

theorem at_flip {β} {p : PMF β} {f : Bool → β} {k} (e : p = coinFlip.map f) (h : c = .sample p k)
    (ha : M.run (k (f true)) y = a) (hb : M.run (k (f false)) y = b) : M.run c y = (a + b) / 2 := by
  simp [run_sample h, e, ← ha, ← hb, PMF.bind_map, PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_add, mul_comm]
end

/-- A coin of Blind shows in the request and in the output. -/
noncomputable def marked (Q R) : Scheme Q R Bytes :=
  { twoFaced.scheme Q R with blind := fun _ _ xs => .sample coinFlip fun c => .pure ([], some (byForm.req c xs, c, xs)) }

theorem half : ((((false.toNat : ℝ≥0∞) + true.toNat) / 2 + (true.toNat + false.toNat) / 2) / 2) = 1 / 2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_div]

theorem pop1_outputs : (marked Q R).popriv1Adv (M := M)
    (ask (.srv (.key none)) fun _ => ask (.trans 0 [] [[0]] [[0]]) fun r =>
      .pure (r.any fun r => r.2.2.any fun y => y.1.map List.dropLast ≠ r.1.2.1.toList)) = 1 / 2 := by
  have i := (PMF.map_id coinFlip).symm
  have e : ∀ {p q : PMF Bool}, p true = 0 → q true = 1 / 2 → adv p q = 1 / 2 := fun h h' => by simp [adv, h, h']
  refine (congrArg₂ adv (run_seed rfl) (run_seed rfl)).trans (e
    ((at_flip i rfl (at_flip i rfl (at_pure false (by rfl)) (at_pure false (by rfl)))
      (at_flip i rfl (at_pure false (by rfl)) (at_pure false (by rfl)))).trans (by simp))
    ((at_flip i rfl (at_flip i rfl (at_pure false (by rfl)) (at_pure true (by rfl)))
      (at_flip i rfl (at_pure true (by rfl)) (at_pure false (by rfl)))).trans half))

/-! ### UNLINK, with two places and inputs of one uniform bit. A guess wins with 1/2. -/

def bit (b : Bool) : Bytes := [if b then 1 else 0]
noncomputable abbrev bits : Head → PMF Bytes := fun _ => coinFlip.map bit

theorem draws_one (h) : draws (bits h) 1 = coinFlip.map fun a => [bit a] := by
  simp [draws, ← PMF.bind_pure_comp, Function.comp_def]

theorem pick_two (j j') : pick j [j'] = coinFlip.map fun b => if b then (j, [j']) else (j', [j]) := by
  have s : ∀ i, shuffled [i] = .pure [i] := fun i => by
    rw [shuffled, show (fun φ : Equiv.Perm (Fin [i].length) => List.ofFn fun k => [i][φ k]) = fun _ => [i] from
      funext fun φ => by simp [Subsingleton.elim (α := Fin 1) (φ _) 0]]
    exact PMF.map_const ..
  ext y
  rw [pick, PMF.bind_apply, ← PMF.bind_pure_comp, PMF.bind_apply]
  simp only [tsum_fintype, Fin.sum_univ_succ]
  simp [s, PMF.pure_map, -PMF.map_apply]

/-- `n + 1` draws of a bit, as one uniform bit followed by `n` draws. -/
theorem at_draws {c : M.Prog Bool} {y a b} {h n k} (e : c = .sample (draws (bits h) (n + 1)) k)
    (ha : M.run (.sample (draws (bits h) n) fun l => k (bit true :: l)) y = a)
    (hb : M.run (.sample (draws (bits h) n) fun l => k (bit false :: l)) y = b) : M.run c y = (a + b) / 2 := by
  rw [run_sample rfl] at ha hb
  simp [run_sample e, draws, ← ha, ← hb, PMF.bind_map, PMF.bind_apply (p := coinFlip), tsum_fintype, div_eq_mul_inv, mul_add,
    mul_comm, Function.comp_def]

/-- Challenges `p` and `p'`, and names `p` if both tokens are shown and the hidden one has the input `x`. -/
abbrev name (p p' : ℕ) (x : Bytes) : M.Adv Unlink (Unlink.Ans Bytes) ℕ :=
  ask (.challenge p [p']) fun r => .pure (if r.head?.map Prod.fst = some x ∧ r.length = 2 then p else p')

/-- The challenge is won if the first place is hidden, and otherwise if `w`. -/
theorem at_pick {c : M.Prog Bool} {k} (j j' : ℕ) (w : Bool) (h : c = .sample (pick j [j']) k) (h₀ : k (j, [j']) = .pure true)
    (h₁ : k (j', [j]) = .pure w) : M.run c true = (1 + w.toNat) / 2 :=
  at_flip (pick_two ..) h ((at_pure true h₀).trans (by simp)) (at_pure w h₁)

theorem three_quarters : ((((1 + false.toNat) / 2 + (1 + true.toNat) / 2) / 2 +
    ((1 + true.toNat) / 2 + (1 + false.toNat) / 2) / 2) / 2 : ℝ≥0∞) = 3 / 4 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_div]; norm_num

theorem prob_eq (c : Client) (n lim D m A) : (c.scheme Q R n).unlinkProb (M := M) lim D m A = (c.scheme Q R n).withClients lim
    ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D n m) A {}) true := rfl

/-- Two places of one request whose inputs leak. -/
theorem unlink_loudBlind : (loudBlind.scheme Q R 2).unlinkProb (M := M) 1 bits 2
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] []) fun r => ask (.finish 0 []) fun _ =>
      name 0 1 (r.1.flatten.take 1)) = 3 / 4 :=
  (prob_eq ..).trans <| Eq.trans (at_draws rfl (at_flip (draws_one _) rfl (at_pick 0 1 false rfl (by rfl) (by rfl)) (at_pick 0 1 true rfl (by rfl) (by rfl)))
    (at_flip (draws_one _) rfl (at_pick 0 1 true rfl (by rfl) (by rfl)) (at_pick 0 1 false rfl (by rfl) (by rfl)))) three_quarters

/-- Two sessions, where Finalize leaks the input. -/
theorem unlink_loudFin : (loudFin.scheme Q R).unlinkProb (M := M) 1 bits 2
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] []) fun _ => ask (.start 0 [] []) fun _ =>
      ask (.finish 0 []) fun r => ask (.finish 1 []) fun _ => name 0 1 r.1.flatten) = 3 / 4 :=
  (prob_eq ..).trans <| Eq.trans (at_flip (draws_one _) rfl (at_flip (draws_one _) rfl (at_pick 0 1 false rfl (by rfl) (by rfl)) (at_pick 0 1 true rfl (by rfl) (by rfl)))
    (at_flip (draws_one _) rfl (at_pick 0 1 true rfl (by rfl) (by rfl)) (at_pick 0 1 false rfl (by rfl) (by rfl)))) three_quarters

/-- Selective failure with a second try: the empty response passes, and another passes if it equals the input. -/
def probed : Client := { fin := fun _ xs r => if r = [] ∨ xs = [r] then some xs else none }

theorem unlink_probed : (probed.scheme Q R).unlinkProb (M := M) 2 bits 2
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] []) fun _ => ask (.start 0 [] []) fun _ =>
      ask (.finish 0 [1]) fun r => ask (.finish 0 []) fun _ => ask (.finish 1 []) fun _ => name 0 1 (bit r.2)) = 3 / 4 :=
  (prob_eq ..).trans <| Eq.trans (at_flip (draws_one _) rfl (at_flip (draws_one _) rfl (at_pick 0 1 false rfl (by rfl) (by rfl)) (at_pick 0 1 true rfl (by rfl) (by rfl)))
    (at_flip (draws_one _) rfl (at_pick 0 1 true rfl (by rfl) (by rfl)) (at_pick 0 1 false rfl (by rfl) (by rfl)))) three_quarters

/-- The request shows whether its last two inputs are equal, so a token shown before the challenge tells the input of another. -/
def related : Client := { req := fun _ xs => bit (xs[1]? = xs[2]?) }

theorem unlink_show : (related.scheme Q R 3).unlinkProb (M := M) 1 bits 2
    (ask (.load (.full [] none)) fun _ => ask (.start 0 [] []) fun r => ask (.finish 0 []) fun _ =>
      ask (.show 2) fun t => name 1 0 (bit ((r.2 = some [1]) = (t.map Prod.fst = some [1])))) = 3 / 4 :=
  (prob_eq ..).trans <| Eq.trans (at_draws rfl
    (at_draws rfl (at_flip (draws_one _) rfl (at_pick 1 0 false rfl (by rfl) (by rfl)) (at_pick 1 0 false rfl (by rfl) (by rfl)))
      (at_flip (draws_one _) rfl (at_pick 1 0 true rfl (by rfl) (by rfl)) (at_pick 1 0 true rfl (by rfl) (by rfl))))
    (at_draws rfl (at_flip (draws_one _) rfl (at_pick 1 0 true rfl (by rfl) (by rfl)) (at_pick 1 0 true rfl (by rfl) (by rfl)))
      (at_flip (draws_one _) rfl (at_pick 1 0 false rfl (by rfl) (by rfl)) (at_pick 1 0 false rfl (by rfl) (by rfl))))) <| by
    simpa [ENNReal.add_div, add_assoc, add_comm, add_left_comm] using three_quarters

/-! ### Simulation -/

theorem adv_add (p q r : PMF Bool) : adv p q ≤ 2 * (adv p r ⊔ adv q r) := by
  rw [two_mul]
  refine sup_le ((tsub_le_tsub_add_tsub (b := r true)).trans (add_le_add ?_ ?_))
    ((tsub_le_tsub_add_tsub (b := r true)).trans (add_le_add ?_ ?_))
  exacts [le_sup_of_le_left le_sup_left, le_sup_of_le_right le_sup_right, le_sup_of_le_right le_sup_left,
    le_sup_of_le_left le_sup_right]

/-- One session on the input `x`, answered with 1; the verdict. -/
abbrev probe (x : Byte) : Env M Bytes Bool :=
  ask (.load (.full [] none)) fun _ => ask (.start 0 [] [[x]]) fun _ => ask (.finish 0 [1]) fun r => .pure r.2.isSome

/-- Equal outcomes from every state. -/
def Same (c c' : M.Prog α) : Prop := ∀ s, (c.run M.step s).map Prod.fst = (c'.run M.step s).map Prod.fst

theorem Same.query {q k k'} (h : ∀ r, Same (k r) (k' r)) : Same (M := M) (α := α) (.query q k) (.query q k') := fun s => by
  simp only [Comp.run, PMF.map_bind, h _ _]
theorem Same.sample {β} {p : PMF β} {k k'} (h : ∀ r, Same (k r) (k' r)) :
    Same (M := M) (α := α) (.sample p k) (.sample p k') := fun s => by simp only [Comp.run, PMF.map_bind, h _ _]
theorem Same.const {β} (c : M.Prog β) (a : α) : Same (c >>= fun _ => .pure a) (.pure a) := fun s => by
  simp [PMF.map_bind, PMF.pure_map]

/-- The verdict of a simulated client does not depend on the input. -/
theorem probe_simulated (X : (picky.scheme Q R).ClientSim) (e) (x y : Byte) :
    Same (Prod.fst <$> serve ((Scheme.simulated _ X e).clients 1) (probe (M := M) x) {})
      (Prod.fst <$> serve ((Scheme.simulated _ X e).clients 1) (probe y) {}) := by
  change Same (Prod.fst <$> (hon ((_ <$> X.start false [] [1]) >>= _) >>= _))
    (Prod.fst <$> (hon ((_ <$> X.start false [] [1]) >>= _) >>= _))
  induction X.start false [] [1] with
  | query q k ih => exact .query ih
  | sample p k ih => exact .sample ih
  | pure a =>
  obtain ⟨l, _ | o⟩ := a
  · exact fun _ => rfl
  change Same (Prod.fst <$> (hon ((X.finish o.2 [1] >>= _) >>= _) >>= _)) (Prod.fst <$> (hon ((X.finish o.2 [1] >>= _) >>= _) >>= _))
  induction X.finish o.2 [1] with
  | query q k ih => exact .query ih
  | sample p k ih => exact .sample ih
  | pure a =>
  obtain ⟨⟨l, _ | d⟩, st⟩ := a
  · exact fun _ => rfl
  change Same (Prod.fst <$> (hon ((List.mapM _ _ >>= _) >>= _) >>= _)) (Prod.fst <$> (hon ((List.mapM _ _ >>= _) >>= _) >>= _))
  simp only [hon, Comp.subst_bind, _root_.map_bind, bind_assoc]
  erw [Comp.subst_bind, Comp.subst_bind, bind_assoc, bind_assoc]
  exact fun s => (Same.const _ true s).trans (Same.const _ true s).symm

/-- **Selective failure breaks simulation**, whatever the simulator. -/
theorem sim_picky (X : (picky.scheme Q R).ClientSim) (e) :
    1 ≤ 2 * ((picky.scheme Q R).simAdv X e 1 (probe (M := M) 0) ⊔ (picky.scheme Q R).simAdv X e 1 (probe (M := M) 1)) := by
  rw [simAdv, simAdv, show (Scheme.simulated _ X e).withClients 1 (probe (M := M) 0) = Scheme.withClients _ 1 (probe 1) from
    congrArg M.init.bind (funext (probe_simulated X e 0 1))]
  exact (adv_one (b := false) rfl rfl).ge.trans (adv_add ..)

/-- A simulator is given the key as loaded. -/
def formSim : (byForm.scheme Q R).ClientSim where
  St := List ℕ
  Dev := Unit
  start k _ l := pure ([], some (byForm.req k [], l))
  finish l _ := pure (([], some (l.map fun _ => ())), l)
  one := ()
  fn _ _ _ x := pure (some x)

theorem formSim_names (H) : (formSim (Q := Q) (R := R)).Names H ∧ formSim.NamesShort H :=
  ⟨⟨fun _ _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem mapM_self {β} (f : Bytes × Unit → β) (xs : List Bytes) (l : List Unit) :
    ((xs.zip l).mapM fun xd => (.pure (f xd) : Comp Q R β)) = .pure ((xs.zip l).map f) := by
  induction xs.zip l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl

/-- **Exact simulation does not hide how a key was loaded**: `byForm`, which loses request privacy, POPRIV2 and the batch
game, is simulated without error. -/
theorem byForm_simulated (e lim) (A : Env M Bytes Bool) : (byForm.scheme Q R).simAdv formSim e lim A = 0 := by
  let φ (s : (byForm.scheme Q R).Clients) : (Scheme.simulated _ (formSim (Q := Q) (R := R)) e).Clients :=
    { s with sessions := s.sessions.map (Option.map fun o => (o.1, (o.2.1, o.1.2.1, o.2.2), o.2.2.map List.length)) }
  have step : ∀ q s, (Scheme.simulated _ formSim e).clients lim q (φ s) =
      (fun o => (o.1, φ o.2)) <$> (byForm.scheme Q R).clients lim q s := by
    rintro ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩) s
    · rfl
    · simp only [clients, φ]; split <;> rfl
    · rcases h : s.keys[k]? with _ | _ | ck <;> simp only [clients, show (φ s).keys[k]? = _ from h, h] <;>
        exact congrArg Comp.pure (Prod.ext rfl (congrArg (Clients.mk _ · _ _ _ _ _) (by exact Eq.symm List.map_append)))
    · simp only [clients, φ, List.getElem?_map]
      rcases s.sessions[j]? with _ | _ | ⟨a, k, xs⟩
      · rfl
      · rfl
      simp only [Option.map_some]
      split
      · rfl
      have z : (xs.zip ((xs.map List.length).map fun _ => ())).map Prod.fst = xs := List.map_fst_zip (by simp)
      have m := (mapM_self (Q := Q) (R := R) Prod.fst xs _).trans (congrArg _ z)
      refine (congrArg (fun c => Comp.bind (Comp.bind c _) _) m).trans ?_
      exact congrArg Comp.pure (Prod.ext rfl (congrArg (Clients.mk _ · _ _ _ _ _) (by exact Eq.symm List.map_set)))
  have : ∀ (A : Env M Bytes Bool) s, Prod.fst <$> serve ((Scheme.simulated _ formSim e).clients lim) A (φ s) =
      Prod.fst <$> serve ((byForm.scheme Q R).clients lim) A s := fun A => by
    induction A with
    | pure a => intro; rfl
    | sample p k ih => exact fun s => congrArg (Comp.sample p) (funext fun b => ih b s)
    | query q k ih =>
      intro s
      rcases q with q | q
      · exact congrArg (Comp.query q) (funext fun b => ih b s)
      · simp only [serve, Comp.sim_query, step, hon, Comp.subst_map, _root_.map_bind, bind_map_left] at ih ⊢
        exact congrArg _ (funext fun o => ih _ _)
  exact (congrArg (adv · _) (congrArg M.run (this A {}).symm)).trans (by exact sup_eq_bot_iff.2 ⟨tsub_self _, tsub_self _⟩)

/-- The key game does not see the flaw of `byForm`, if every key counts as good. -/
theorem byForm_key (A : Env M Bytes Unit) : (byForm.scheme Q R).keyAdv (fun _ _ => pure true) A = 0 := by
  let I (s : Final.Clients Bool (Bool × List Bytes)) :=
    (∀ v ∈ s.pinned, v = ([], [])) ∧ (∀ v ∈ s.valid, v = ([], [])) ∧ ∀ v ∈ s.short, v = ([], []) ∧ s.valid ≠ []
  have ev : ∀ l : List (Comp Q R Bool), (∀ c ∈ l, c = .pure true) → every l = .pure true := fun l h => by
    induction l with
    | nil => rfl
    | cons c l ih => rw [every, h c (.head _), ih fun c m => h c (.tail _ m)]; rfl
  have look : ∀ l : List (Bytes × Bytes), (∀ v ∈ l, v = ([], [])) → l ≠ [] → l.lookup [] = some [] := by
    rintro (_ | ⟨v, l⟩) h n
    exacts [absurd rfl n, h v (.head _) ▸ rfl]
  have app : ∀ {β} {p : β → Prop} {l l'}, (∀ v ∈ l, p v) → (∀ v ∈ l', p v) → ∀ v ∈ l ++ l', p v := fun h h' =>
    List.forall_mem_append.2 ⟨h, h'⟩
  have step : ∀ q s, I s → ∃ o, (byForm.scheme Q R).clients ⊤ q s = .pure o ∧ I o.2 := by
    rintro ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩) s ⟨h₁, h₂, h₃⟩ <;> simp only [clients]
    · by_cases e : pk = [] ∧ r.all (· = [])
      · rw [show (byForm.scheme Q R).validate pk r = .pure ([], some false) from congrArg (fun k => Comp.pure (([] : Bytes), k)) (if_pos e)]
        obtain ⟨rfl, e⟩ := e
        refine ⟨_, rfl, app h₁ ?_, app h₂ (List.forall_mem_singleton.2 rfl), fun v m => ⟨(h₃ v m).1, by simp⟩⟩
        rcases r with _ | r
        · exact fun _ m => nomatch m
        · exact List.forall_mem_singleton.2 (Prod.ext (of_decide_eq_true e) rfl)
      · rw [show (byForm.scheme Q R).validate pk r = .pure ([], none) from congrArg (fun k => Comp.pure (([] : Bytes), k)) (if_neg e)]
        exact ⟨_, rfl, app h₁ (by cases r <;> exact fun _ m => nomatch m), app h₂ fun _ m => (nomatch m),
          fun v m => ⟨(h₃ v m).1, by simpa using (h₃ v m).2⟩⟩
    · split
      · exact ⟨_, rfl, h₁, h₂, h₃⟩
      rename_i n
      by_cases e : sh = [] ∧ r = []
      · rw [show (byForm.scheme Q R).stored sh r = .pure ([], some true) from congrArg (fun k => Comp.pure (([] : Bytes), k)) (if_pos e)]
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨_, rfl, app h₁ (List.forall_mem_singleton.2 rfl), h₂,
          app h₃ (List.forall_mem_singleton.2 ⟨rfl, fun e : s.valid = [] => n (by simp [e])⟩)⟩
      · rw [show (byForm.scheme Q R).stored sh r = .pure ([], none) from congrArg (fun k => Comp.pure (([] : Bytes), k)) (if_neg e)]
        exact ⟨_, rfl, app h₁ fun _ m => (nomatch m), h₂, app h₃ fun _ m => nomatch m⟩
    · split <;> exact ⟨_, rfl, h₁, h₂, h₃⟩
    · split
      · split <;> exact ⟨_, rfl, h₁, h₂, h₃⟩
      · exact ⟨_, rfl, h₁, h₂, h₃⟩
  have all : ∀ (f : Unit × _ → M.Prog Bool), (∀ s, I s → f ((), s) = .pure true) → ∀ (A : Env M Bytes Unit) s, I s →
      Same (serve ((byForm.scheme Q R).clients ⊤) A s >>= f) (.pure true) := fun f hf A => by
    induction A with
    | pure a => exact fun s i t => congrArg (fun c => (Comp.run M.step c t).map Prod.fst) (hf s i)
    | sample p k ih => exact fun s i t => (Same.sample (fun b => ih b s i) t).trans (Same.const (.coin p) true t)
    | query q k ih =>
      intro s i t
      rcases q with q | q
      · exact (Same.query (fun b => ih b s i) t).trans (Same.const (.ask q) true t)
      · obtain ⟨o, e, i⟩ := step q s i
        change (Comp.run M.step ((hon ((byForm.scheme Q R).clients ⊤ q s) >>= _) >>= _) t).map _ = _
        rw [e]
        exact ih _ _ i t
  have fin : ∀ {c : M.Prog Bool}, Same c (.pure true) → M.run c false = 0 := fun h => by
    rw [show M.run _ = M.run (.pure true) from congrArg M.init.bind (funext h), run_pure]; simp
  refine fin (all _ (fun s ⟨h₁, h₂, h₃⟩ => congrArg hon (ev _ ?_)) A {} ⟨nofun, nofun, nofun⟩)
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, ?_⟩ <;> refine List.forall_mem_map.2 fun v m => ?_
  · rw [h₁ v m]; rfl
  · rw [h₂ v m, look _ h₂ (List.ne_nil_of_mem m)]; rfl
  · rw [(h₃ v m).1, look _ h₂ (h₃ v m).2]; rfl

/-! ### The laws -/

/-- The laws hold of a client without flaws. The theorems below show that they fail if the function of the key, the test or the
function of a short key is another. -/
theorem laws_hold (H) : (({} : Client).scheme Q R).Consistent H ∧ (({} : Client).scheme Q R).Verifies H :=
  ⟨fun _ _ _ _ _ _ _ _ => by simp [Client.scheme, PMF.pure_map], fun _ _ _ _ => by simp [Client.scheme, PMF.pure_map]⟩

theorem pure_ne {β} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b := by
  simpa using congrArg (a ∈ ·.support) h

theorem mem_pure {β} (a : β) : a ∈ (PMF.pure a).support := by simp

theorem not_consistent (H) : ¬ Scheme.Consistent { ({} : Client).scheme Q R with fn := fun _ _ _ _ => pure none } H := fun h =>
  nomatch pure_ne ((h [] (mem_pure _) [] () [] (mem_pure _) [] []).trans (PMF.pure_map ..))

theorem not_verifies (H) : ¬ Scheme.Verifies { ({} : Client).scheme Q R with verify := fun _ _ _ _ => pure ([], true) } H := fun h =>
  nomatch pure_ne ((PMF.pure_map ..).symm.trans ((h () [] [] [0]).trans (PMF.pure_map ..)))

theorem not_namesShort (H) : ¬ Scheme.ClientSim.NamesShort (S := byForm.scheme Q R)
    { formSim with fn := fun (k : Bool) _ _ x => pure (if k then none else some x) } H := fun h =>
  nomatch pure_ne (h [] none [] false [] [] true (mem_pure _) (mem_pure _) (mem_pure _) [] [])

/-- The client key of `byForm` depends on the form of the key. -/
theorem not_loadsAlike (H) : ¬ (byForm.scheme Q R).LoadsAlike H := fun h =>
  nomatch (h [] none [] false (mem_pure _)).2 [] [] true (mem_pure _) (mem_pure _)
/-- This client key depends on whether a reference was pinned. -/
theorem not_loadsAlike_pinned (H) : ¬ Scheme.LoadsAlike
    { ({} : Client).scheme Q R with validate := fun _ r => pure ([], some r.isSome) } H := fun h =>
  nomatch (h [] none [] false (mem_pure _)).1 (some []) [] true (mem_pure _) rfl

/-- The mean over one point changes no game. -/
theorem avg_one {L} (Γ : Play M L) : Play.avg (fun f => f ()) (fun _ : Unit => Γ) = Γ := rfl
/-- The identity on adversaries changes no game. -/
theorem on_id {L} (Γ : Play M L) : Γ.on (M := M) (·) = Γ := rfl

end Sylvanite.Witness.Flaw
