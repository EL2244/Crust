import Model.PF2.Defs
import Model.Lighter.GaColl
/-! The relation between the game over the ideal pool and the adversary against the functionality with phases. Both sides keep the same table of H. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

abbrev PSt := Pool.St Ix2 (List FP) Bytes Y
abbrev Tb := Table Bytes Y
noncomputable def stI (n : Nat) : Step (PSt × Tb) (Bytes ⊕ PQ Ix2 (List FP)) (Y ⊕ PA (List FP) Y) :=
  wrap ((pool n).ideal (univ Y)) (lazy (univ Y))
noncomputable def stF (E : Env) (k : FKey) (w : Nat → Int) : Step Lighter.StS Lighter.CallS Lighter.AnsS :=
  KL.stepS E.sib (cutA (E.xa k.rho)) (keyC k w)
/-- The game with the wide integers w, and the adversary of the key k. -/
noncomputable def fun3W (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (s : S3) (q : Q2) : PP (A2 × S3) :=
  if q = .kg .first ∧ s.2.1.w = none then
    .ret (.kg (.masked (fun n => if n < 2816 then k.s n - w n else 0) k.sd), (s.1, { s.2.1 with w := some w }, s.2.2))
  else fun3 E k n s q
noncomputable abbrev funK (E : Env) (k : FKey) (n : Nat) := funW (E.xa k.rho) k.rho (tOf (E.xa k.rho) k.s) n
def bits (r : List Row) : List FP := r.map (·.2.1)
def Used (phs : List P3) (b c : Nat) : Prop := ∃ φ ∈ phs, φ.b = b ∧ c ∈ φ.I
/-- The item c follows a place behind that of the challenge that opens. -/
def Behind (phs : List P3) (b c : Nat) : Prop := ∃ φ ∈ phs, φ.b = b ∧ ∃ r j, φ.rows = some r ∧ firstChalIx (bits r) = some j ∧ c ∈ back φ.I j
/-- The nonce of c may yet be named under the item c. -/
def Holds (phs : List P3) (b c : Nat) : Prop := c < 1024 ∧ ¬ Used phs b c ∧ (c < 32 ∨ Behind phs b c)
structure Codes (phs : List P3) (ret : List (Nat × Nat)) : Prop where
  shape : ∀ φ ∈ phs, Shape φ.I
  apart : ∀ (u u' : Nat) φ φ', phs[u]? = some φ → phs[u']? = some φ' → φ.b = φ'.b → ∀ c ∈ φ.I, c ∈ φ'.I → u = u'
  went : ∀ b c, (b, c) ∈ ret → Behind phs b c
  came : ∀ φ ∈ phs, ∀ c ∈ φ.I.dropLast, 32 ≤ c → (φ.b, c) ∈ ret
def RowsRel (I : List Nat) : Option (List Row) → Option (List Row) → Prop
  | none, none => True
  | some r, some r' => r.length = 2 * (nonces I).length ∧ r.map (·.1) = r'.map (·.1) ∧ firstChalIx (bits r) = firstChalIx (bits r') ∧
      ∀ j x x', firstChalIx (bits r) = some j → r[j]? = some x → r'[j]? = some x' → ∀ m, m < 1280 → x.2.2 m = x'.2.2 m
  | _, _ => False
structure PhRel (φ φ' : P3) : Prop where
  b : φ'.b = φ.b
  I : φ'.I = φ.I
  ts : φ'.ts = φ.ts
  g : φ'.g = φ.g
  rows : RowsRel φ.I φ.rows φ'.rows
  js : ∀ x, φ.g = some x → ∃ r, φ.rows = some r ∧ x.js = firstChalIx (bits r)
structure BatRel (E : Env) (k : FKey) (B : HBat) (W : WB) : Prop where
  K : W.K = B.K
  H : W.H = B.H
  ws : W.ws = wsOf E k B
  k32 : B.K = 32
  nodup : B.H.Nodup
def SameQ (y y' : Nat → Int) : Prop := ∀ m, m < 2816 → y m % 8380417 = y' m % 8380417
/-- The functionality holds nonce a of batch b, and it is free if fr holds. -/
def NonAt (σ : Lighter.StS) (b : Nat) (B : HBat) (a : Nat) (fr : Prop) : Prop :=
  ∃ N, σ.nonce (b, a) = some N ∧ N.R = rowL ∧ N.x = B.d.nonce a ∧ SameQ N.y (B.yb a) ∧ (fr → N.free = true)
/-- Each used μ is that of a listed message. -/
def Listed (E : Env) (k : FKey) (kr : KSt) (msgs : List Bytes) (τ : Tb) (used : List Y) : Prop :=
  ∀ μ ∈ used, ∃ e, kr.e = some e ∧ ∃ M ∈ msgs, ∃ tr, look τ (k.key E e).pk = some tr ∧ look τ (bytesOf tr ++ M) = some μ
structure KeyRel (w : Nat → Int) (a b : KSt) (stage : Nat) : Prop where
  e : b.e = a.e
  tied : b.tied = a.tied
  none : a.w = none → b.w = none ∧ a.tied = false ∧ stage = 0
  some : ∀ x, a.w = some x → x = w ∧ b.w.isSome ∧ (a.tied = false → stage = 1)
structure Rel (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (s : S3 × (PSt × Tb)) (s' : SW × Lighter.StS) : Prop where
  ov : s'.1.2.1 = s.2.1.ov
  len52 : ∀ e ∈ s.2.1.ov, e.1.length = 52
  tbl : s'.2.low.tbl = s.2.2
  kr : KeyRel w s.1.2.1 s'.1.2.2.2 s'.2.low.stage
  listed : Listed E k s.1.2.1 s.1.2.2 s.2.2 s'.2.low.used
  ret : s'.1.1.ret = s.1.1.ret
  nb : s'.1.1.bats.length = s.1.1.bats.length
  bats : ∀ (b : Nat) B W, s.1.1.bats[b]? = some B → s'.1.1.bats[b]? = some W → BatRel E k B W
  cap : 8 * s.1.1.bats.length ≤ n
  np : s'.1.1.phs.length = s.1.1.phs.length
  phs : ∀ (u : Nat) φ φ', s.1.1.phs[u]? = some φ → s'.1.1.phs[u]? = some φ' → PhRel φ φ'
  inb : ∀ φ ∈ s.1.1.phs, φ.b < s.1.1.bats.length
  codes : Codes s.1.1.phs s.1.1.ret
  low : s'.2.low.blocks = []
  blocks : s'.2.blocks = s.1.1.bats.length
  phases : s'.2.phases.length = s.1.1.phs.length
  non : ∀ (b : Nat) B, s.1.1.bats[b]? = some B → ∀ a, a < 32 → NonAt s'.2 b B a (∃ c, c % 32 = a ∧ Holds s.1.1.phs b c)
  v1 : ∀ b p, (¬ ∃ φ ∈ s.1.1.phs, φ.b = b ∧ phNo φ.I = p) → look s.2.1.vals (b, p, none) = none ∧ look s.2.1.opened (b, p, none) = none
  v2 : ∀ b p x, (¬ ∃ φ ∈ s.1.1.phs, φ.b = b ∧ phNo φ.I = p ∧ φ.g ≠ none) →
    look s.2.1.vals (b, p, some x) = none ∧ look s.2.1.opened (b, p, some x) = none ∧ look s'.1.2.2.1 (b, p, some x) = none
  v3 : ∀ φ ∈ s.1.1.phs, ∀ x i j r, φ.g = some x → x.js ≠ some j → (φ.rows.getD [])[j]? = some r →
    look s.2.1.opened (φ.b, phNo φ.I, some (i, j)) = none ∧
    look s'.1.2.2.1 (φ.b, phNo φ.I, some (i, j)) = (look s.2.1.vals (φ.b, phNo φ.I, some (i, j))).map (xorY (plain x.g i j r.2.2))
def StepAt (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (q : Q2) : Prop :=
  ∀ s s', Rel E k w n s s' → ∀ (f : A2 × (S3 × (PSt × Tb)) → Rat) (f' : A2 × (SW × Lighter.StS) → Rat),
    (∀ a t t', Rel E k w n t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) →
    (wrap (fun3W E k w n) (stI n) s q).E f ≤ (wrap (funK E k n) (stF E k w) s' q).E f'
section
variable (E : Env) (k : FKey) (w : Nat → Int) (n : Nat)
theorem stI_hash (t : PSt × Tb) (x : Bytes) (g) : (stI n t (.inl x)).E g =
    match look t.1.ov x with | some y => g (.inl y, t) | none => (lazy (univ Y) t.2 x).E fun r => g (.inl r.1, (t.1, r.2)) := by
  unfold stI wrap Pool.ideal; cases h : look t.1.ov x <;> simp only [h, run, E_map, E_bind, E_pure]
theorem stI_encResp (t : PSt × Tb) (i : Ix2) (h : i ∈ (pool n).ix) (g) :
    (stI n t (.inr (.encResp i))).E g = ((pool n).valsAt (univ Y) t.1 i).E fun r => g (.inr (.vals r.1), (r.2, t.2)) := by
  unfold stI wrap Pool.ideal; simp only [PQ.at, h, not_true_eq_false, if_false, run, E_map, E_bind, E_pure]
theorem stI_test (t : PSt × Tb) (i : Ix2) (x : List FP) (h : i ∈ (pool n).ix) (g) :
    (stI n t (.inr (.test i x))).E g = g (.inr (.bit (decide (look t.1.opened i = some x))), t) := by
  unfold stI wrap Pool.ideal; simp only [PQ.at, h, not_true_eq_false, if_false, run, E_map, E_pure]
/-- An index that was not touched opens on fresh values and a fresh key. -/
theorem stI_opn (t : PSt × Tb) (i : Ix2) (h : i ∈ (pool n).ix) (h1 : look t.1.vals i = none) (h2 : look t.1.opened i = none) (g) :
    (stI n t (.inr (.opn i))).E g = (iid (unifT Y) ((pool n).len i)).E fun l => key10.E fun x => g (.inr (.key x l),
      ({ ov := ((pool n).pts i x).zip l ++ t.1.ov, vals := (i, l) :: t.1.vals, opened := (i, x) :: t.1.opened }, t.2)) := by
  unfold stI wrap Pool.ideal
  simp only [PQ.at, h, not_true_eq_false, if_false, run, E_bind, E_pure, Pool.valsAt, h1, h2, E_map]; rfl
theorem stF_hash (σ : Lighter.StS) (x : Bytes) (g) : (stF E k w σ (.base (.hash x))).E g =
    (lazy (univ Y) σ.low.tbl x).E fun r => g (.base (.y r.1), { σ with low := { σ.low with tbl := r.2 } }) := by
  simp only [stF, Lighter.Layer.stepS, Lighter.Layer.step, E_map]
/-- A program over H runs on the table of the functionality. -/
theorem run_upH {α : Type} (T : Prog Bytes Y α) (σ : Lighter.StS) (g : α × Lighter.StS → Rat) : ((upH T).run (stF E k w) σ).E g =
    (T.run (lazy (univ Y)) σ.low.tbl).E fun r => g (r.1, { σ with low := { σ.low with tbl := r.2 } }) := by
  induction T generalizing σ with
  | ret a => simp only [upH, run, E_pure]
  | ask x c ih => simp only [upH, run, E_bind, stF_hash]; exact E_congr _ fun r => ih _ _
  | coin d c ih => simp only [upH, run, E_bind]; exact E_congr _ fun b => ih b σ
end
theorem Listed.ext {E k kr msgs msgs' τ τ' used} (h : Listed E k kr msgs τ used) (hm : ∀ M ∈ msgs, M ∈ msgs') (e : Lighter.Ext τ τ') :
    Listed E k kr msgs' τ' used := fun μ hμ =>
  let ⟨x, a, M, b, tr, c, d⟩ := h μ hμ; ⟨x, a, M, hm M b, tr, e _ _ c, e _ _ d⟩
theorem run_ext {α : Type} (T : Prog Bytes Y α) (τ : Tb) {r} (h : (T.run (lazy (univ Y)) τ).Supp r) : Lighter.Ext τ r.2 :=
  fun _ _ hz => PF.run_look _ _ _ hz h

end E2E.PF2.Bk
