import Freshet.Witness.HonestRun
import Freshet.Witness.Rows
import Common.Tools.Prog
/-! # An honest run of the views at four parties, one corrupt

The setting: `N = 4`, `f = 1` with party 0 corrupt, one key, `ν = 1`, the locks over the field of seven elements at the
points 1 to 4, and the signer of the design's first row (`valid`). The known part of the view's polynomials is zero, so
`Φ(a, b) = (a - 1)(b - 1)(G₀ + G₁ a)` for the drawn free part, and the coordinator learns the key `Φ(0, Y)` of the first
lock from two honest rows (`keyOf_eq`).

* `honest_run`: under any fixed hash functions and whatever the game draws, the honest coordinator's run (`honest`: the
  key, its table, each honest party's table, the view, three notarize votes, the notarization, three finalize votes)
  ends with at least `D = 2` honest finalize votes on the block, the number that the game counts as consent, so
  `fewFinal` fails; the run asks all three honest parties, and the type states the game's count.
* `honest_never_counts`: under random oracles the honest run is never counted as a forgery. It is a weak witness: the
  honest program hands in an empty signature, so it cannot win whatever the votes.

The shares that the finalize votes carry, less their pads, are shares of the response `X^g y + c X^r s`, and any `f + ν`
of them give it back at the slots (`HonestRun.assemble_response`). That the assembled signature passes the stock verifier
is not shown here: it needs the norms of `z` and the hints, which the game does not track. -/
noncomputable section
namespace Freshet.Witness.HonestPlay
open Common Freshet Freshet.Views Finset Function

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The setting of the run. -/
abbrev St4 : Setting where
  N := 4
  f := 1
  U := 1
  ν := 1
  C := {0}
  S := (Rows.rows.head (by decide)).signer
  F := ZMod 7
  x := fun i => ((i : ℕ) : ZMod 7) + 1
  Tag := Unit
  view := fun _ => 0
  body := fun M => M
  block := fun _ M => M
  block_body := fun _ => rfl

/-- The key of the first lock from the rows of parties 1 and 2 at 0: `G₀ = -3 R₁(0) + R₂(0)`, and `Φ(0, Y) = G₀ - G₀ Y`. -/
def keyOf (R1 R2 : ZMod 7 → ZMod 7) : Fin 2 → ZMod 7 := ![-3 * R1 0 + R2 0, -(-3 * R1 0 + R2 0)]

/-- **The coordinator's key is the true one.** For any free part and multipliers, with the known part zero, `keyOf` of the
rows of parties 1 and 2 gives `Φ(0, Y)`. -/
theorem keyOf_eq (φ : Fin 4 → Fin 2 → Fin 1 → ZMod 7) (α : Fin 2 → ZMod 7) (y : ZMod 7) :
    let P : Fin 4 → ZMod 7 → ZMod 7 → ZMod 7 := fun k a b =>
      poly2 (St := St4) (fun _ _ => 0) a b + Locks.shift (fun i : Fin 4 => ((i : ℕ) : ZMod 7) + 1) ({0} : Finset (Fin 4)) (φ k) a b
    Locks.evalRow (keyOf (fun b => firstLock (St := St4) P α 2 b) (fun b => firstLock (St := St4) P α 3 b)) y =
      firstLock (St := St4) P α 0 y := by
  intro P
  simp only [P, keyOf, firstLock, poly2, Locks.shift, Locks.Z, Locks.evalRow, prod_singleton, Fin.sum_univ_succ,
    Fin.sum_univ_zero, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_succ, Fin.val_zero, Fin.val_one, Fin.val_succ, pow_zero, pow_one, mul_one,
    Nat.cast_zero, Fin.succ_zero_eq_one]
  ring

/-! ## Runs under fixed functions -/
section Runs
variable {Z α β : Type} {V : Z → Type}

theorem fixed_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _

/-- Every result of `p` under the fixed functions `g` meets `P`. -/
def Holds (g : (z : Z) → V z) (p : Prog Z V α) (P : α → Prop) : Prop := ∀ x ∈ (fixed g p).support, P x

theorem Holds.bind {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {P : α → Prop} {Q : β → Prop}
    (hp : Holds g p P) (hf : ∀ a, P a → Holds g (f a) Q) : Holds g (p >>= f) Q := by
  intro x hx
  rw [fixed_bind', PMF.mem_support_bind_iff] at hx
  obtain ⟨a, ha, hx⟩ := hx
  exact hf a (hp a ha) x hx

theorem Holds.pure {g : (z : Z) → V z} {a : α} {P : α → Prop} (h : P a) : Holds g (pure a : Prog Z V α) P := by
  intro x hx
  change x ∈ (PMF.pure a).support at hx
  rw [PMF.support_pure, Set.mem_singleton_iff] at hx
  exact hx ▸ h

theorem Holds.sample {g : (z : Z) → V z} {l : PMF α} {P : α → Prop} (h : ∀ a, P a) :
    Holds g (sample l : Prog Z V α) P := fun x _ => h x

theorem Holds.call {g : (z : Z) → V z} {z : Z} {P : V z → Prop} (h : P (g z)) : Holds g (call z : Prog Z V (V z)) P := by
  intro x hx
  change x ∈ (PMF.pure (g z)).support at hx
  rw [PMF.support_pure, Set.mem_singleton_iff] at hx
  exact hx ▸ h

theorem fixed_each' (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind', h, PMF.pure_bind, fixed_bind', ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)

theorem Holds.of_fixed {g : (z : Z) → V z} {p : Prog Z V α} {a : α} {P : α → Prop} (e : fixed g p = .pure a) (h : P a) :
    Holds g p P := by
  intro x hx
  rw [e, PMF.support_pure, Set.mem_singleton_iff] at hx
  exact hx ▸ h

theorem Holds.mono {g : (z : Z) → V z} {p : Prog Z V α} {P Q : α → Prop} (hp : Holds g p P) (h : ∀ a, P a → Q a) :
    Holds g p Q := fun x hx => h x (hp x hx)
end Runs

/-! ## The setting is valid, and the honest coordinator -/

theorem L_eq : St4.L = 1024 := rfl

/-- **The setting meets the premises.** -/
theorem valid : St4.Valid := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by rw [L_eq]; norm_num⟩
  intro i j h; revert i j; decide

/-- The block of the run; every block is of view 0 here. -/
def M0 : Bytes := []
/-- The table that the coordinator gives each honest party: view 0 takes nonce 0, whose `w₁` is named 0. -/
def ent0 : Fin St4.L → Option (Fin St4.L × Vec 6 (ZMod 16)) := fun v => if (v : ℕ) = 0 then some (v, 0) else none

theorem rising0 : Rising (St := St4) ent0 := by
  intro a b hab x y _ hy
  have hb : (b : ℕ) ≠ 0 := by have : (a : ℕ) < b := hab; omega
  simp [ent0, hb] at hy

theorem entAt0 : entAt (St := St4) ent0 0 = some (⟨0, by rw [L_eq]; norm_num⟩, 0) := by
  have h : 0 % St4.L < St4.L := by rw [L_eq]; norm_num
  simp only [entAt, dif_pos h, ent0]
  rfl

/-- The honest parties. -/
def H3 : Finset (Fin 4) := {1, 2, 3}

/-- The row and the check of a notarize vote, or zeros. -/
def rowOf (r : Option (Vote1 St4)) : ZMod 7 → ZMod 7 := (r.map Vote1.row).getD fun _ => 0
def chkOf (r : Option (Vote1 St4)) : Fin 32 → Fin 256 := (r.map Vote1.chk).getD fun _ => 0

/-- **The honest coordinator.** It fixes key 0 and shows its table, gives each honest party the table `ent0`, gives the
view a known part of zero, asks the three honest parties for notarize votes, forms the notarization from their rows and
checks, and asks them for finalize votes. -/
def prep : Prog (Move St4) Move.Reply Unit := do
  let _ ← call (Move.key 0 0 0)
  let _ ← call (Move.table 0 fun _ => 0)
  let _ ← call (Move.entry 1 0 [] (fun _ => ent0))
  let _ ← call (Move.entry 2 0 [] (fun _ => ent0))
  let _ ← call (Move.entry 3 0 [] (fun _ => ent0))
  let _ ← call (Move.deal 0 fun _ _ _ => 0)
  pure ()
/-- The three honest notarize votes. -/
def notes : Prog (Move St4) Move.Reply (Option (Vote1 St4) × Option (Vote1 St4) × Option (Vote1 St4)) := do
  let r1 ← call (Move.notarize 1 0 M0)
  let r2 ← call (Move.notarize 2 0 M0)
  let r3 ← call (Move.notarize 3 0 M0)
  pure (r1, r2, r3)
/-- The notarization formed from the three votes. -/
def certOf (r : Option (Vote1 St4) × Option (Vote1 St4) × Option (Vote1 St4)) : (Fin 2 → ZMod 7) × (Fin 4 → Fin 32 → Fin 256) :=
  (keyOf (rowOf r.1) (rowOf r.2.1), ![fun _ => 0, chkOf r.1, chkOf r.2.1, chkOf r.2.2])
/-- The three honest finalize votes on a notarization. -/
def fins (c : (Fin 2 → ZMod 7) × (Fin 4 → Fin 32 → Fin 256)) : Prog (Move St4) Move.Reply Unit := do
  let _ ← call (Move.finalize 1 0 M0 c.1 H3 c.2)
  let _ ← call (Move.finalize 2 0 M0 c.1 H3 c.2)
  let _ ← call (Move.finalize 3 0 M0 c.1 H3 c.2)
  pure ()
def honest : Adversary St4 := fun _ => do
  prep
  let r ← notes
  fins (certOf r)
  pure ⟨0, M0, fun _ => 0, ⟨[], 0, 0⟩⟩

/-! ## The steps of the run -/
section Steps
variable (g : (z : Point St4) → z.Ans) (a : Rho × Mat)

theorem serve_call_bind {β : Type} (m : Move St4) (k : m.Reply → Prog (Move St4) Move.Reply β) (s : State St4) :
    (call m >>= k).serve (step St4 a) s = step St4 a m s >>= fun r => (k r.1).serve (step St4 a) r.2 := by
  change Prog.serve (step St4 a) (Prog.bind (call m) k) s = _
  rw [Prog.serve_bind, serve_call]; rfl

theorem key_step (s : State St4) (hs : s.keys 0 = none) :
    Holds g (step St4 a (.key 0 0 0) s) (fun r => ∃ k, r.2 = { s with keys := update s.keys 0 (some k) }) := by
  simp only [step]
  rw [if_pos ⟨by decide, hs⟩]
  exact Holds.bind (Holds.sample fun _ => trivial) fun _ _ => Holds.bind (Holds.sample fun _ => trivial) fun _ _ =>
    Holds.pure ⟨_, rfl⟩

theorem table_step (s : State St4) (hk : (s.keys 0).isSome) (hn : ∀ n, s.nonces 0 n = none) :
    Holds g (step St4 a (.table 0 fun _ => 0) s)
      (fun r => ∃ ns : ℕ → Option (Nonce St4), (ns 0).isSome ∧ r.2 = { s with nonces := update s.nonces 0 ns }) := by
  simp only [step]
  rw [if_pos ⟨hk, hn⟩]
  refine Holds.bind (Holds.sample fun _ => trivial) fun _ _ => Holds.bind (Holds.sample fun _ => trivial) fun _ _ =>
    Holds.pure ⟨_, ?_, rfl⟩
  have h : 0 < St4.L := by rw [L_eq]; norm_num
  simp [h]

/-- The digest of the table `ent0` that each honest party computes. -/
def tab0 : Dig := g (.g (.table [] (fun _ => ent0)))

theorem entry_step (s : State St4) (i : Fin 4) (hi : i ∈ H3) (hn : (s.nonces 0 0).isSome) (ht : s.tabs i 0 = none) :
    Holds g (step St4 a (.entry i 0 [] (fun _ => ent0)) s)
      (fun r => r.2 = { s with tabs := update s.tabs i (update (s.tabs i) 0 (some (tab0 g, ent0))) }) := by
  simp only [step]
  have hC : i ∉ St4.C := by
    simp only [H3, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  rw [if_pos ⟨hC, hn, ht, rising0⟩]
  exact Holds.bind (Holds.call (P := fun t => t = tab0 g) rfl) fun t ht => Holds.pure (by rw [ht])

/-- The view's polynomials for the free part `φ`, with the known part zero. -/
def Pd (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) : Fin 4 → St4.F → St4.F → St4.F :=
  fun k a b => poly2 (St := St4) ((fun _ _ _ => (0 : ZMod 7)) k) a b + Locks.shift St4.x St4.C (φ k) a b

theorem deal_step (s : State St4) (hs : s.locks 0 = none) :
    Holds g (step St4 a (.deal 0 fun _ _ _ => 0) s)
      (fun r => ∃ φ, r.2 = { s with locks := update s.locks 0 (some (Pd φ)) }) := by
  simp only [step]
  rw [if_pos hs]
  exact Holds.bind (Holds.sample fun _ => trivial) fun _ _ => Holds.pure ⟨_, rfl⟩

/-- The digest of the block over the table `ent0`, the multipliers, and the first lock. -/
def dig0 : Dig := g (.g (.digest (List.ofFn (tab0 g) ++ M0)))
def α0 : Fin 2 → St4.F := g (.g (.mult (dig0 g)))
def Φ0 (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) : St4.F → St4.F → St4.F := firstLock (Pd φ) (α0 g)
/-- The check of party `i`'s notarize vote. -/
def chk0 (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) (i : Fin 4) : Fin 32 → Fin 256 :=
  g (.g (.check (dig0 g) i (Φ0 g φ 0 (St4.x i))))

theorem notC {i : Fin 4} (hi : i ∈ H3) : i ∉ St4.C := by
  simp only [H3, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> decide

theorem holds_true {α : Type} (p : O St4 α) : Holds g p fun _ => True := fun _ _ => trivial

theorem notarize_step (s : State St4) (i : Fin 4) (hi : i ∈ H3) (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F)
    (hl : s.locks 0 = some (Pd φ)) (ht : s.tabs i 0 = some (tab0 g, ent0)) (hv : s.v1 i 0 = none) :
    Holds g (step St4 a (.notarize i 0 M0) s)
      (fun r => rowOf r.1 = (fun b => Φ0 g φ (St4.x i) b) ∧ chkOf r.1 = chk0 g φ i ∧
        r.2 = { s with v1 := update s.v1 i (update (s.v1 i) 0 (some (M0, dig0 g, chk0 g φ i))) }) := by
  have h0 : (0 : ℕ) / St4.L = 0 := Nat.zero_div _
  simp only [step, h0, hl, ht]
  rw [if_pos ⟨notC hi, trivial, hv, by rw [entAt0]; rfl⟩]
  refine Holds.bind (Holds.call (P := fun d => d = dig0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (Holds.call (P := fun x => x = α0 g) rfl) fun al hal => ?_
  subst hal
  refine Holds.bind (holds_true g _) fun _ _ => ?_
  refine Holds.bind (Holds.call (P := fun c => c = chk0 g φ i) rfl) fun c hc => ?_
  subst hc
  exact Holds.pure ⟨rfl, rfl, rfl⟩

/-- The notarization that passes: the checks of the listed parties bind `φ`. -/
theorem passes_holds (s : State St4) (φ : Fin 2 → St4.F) (chks : Fin 4 → Fin 32 → Fin 256)
    (hc : ∀ j ∈ H3, chks j = g (.g (.check (dig0 g) j (Locks.evalRow φ (St4.x j)))))
    (hv : ∀ j ∈ H3, j ∉ St4.C → s.v1 j 0 = some (M0, dig0 g, chks j)) :
    Holds g (passes s 0 M0 (dig0 g) φ H3 chks) fun ok => ok := by
  unfold passes
  refine Holds.bind (p := each St4.N _) (P := fun ok => ∀ j ∈ H3, ok j) ?_ fun ok hok => Holds.pure ⟨by decide, hok, hv⟩
  refine Holds.of_fixed (fixed_each' g (v := fun j => chks j = g (.g (.check (dig0 g) j (Locks.evalRow φ (St4.x j)))))
    fun j => rfl) ?_
  exact hc

theorem finalize_step (s : State St4) (i : Fin 4) (hi : i ∈ H3) (φd : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F)
    (k : Key St4) (nn : Nonce St4) (φ : Fin 2 → St4.F) (chks : Fin 4 → Fin 32 → Fin 256)
    (hl : s.locks 0 = some (Pd φd)) (hk : s.keys 0 = some k) (ht : s.tabs i 0 = some (tab0 g, ent0))
    (hn : s.nonces 0 0 = some nn) (hv3 : s.v3 i 0 = none)
    (hc : ∀ j ∈ H3, chks j = g (.g (.check (dig0 g) j (Locks.evalRow φ (St4.x j)))))
    (hv : ∀ j ∈ H3, j ∉ St4.C → s.v1 j 0 = some (M0, dig0 g, chks j)) :
    Holds g (step St4 a (.finalize i 0 M0 φ H3 chks) s)
      (fun r => r.2 = { s with v3 := update s.v3 i (update (s.v3 i) 0 (some M0)) }) := by
  have h0 : (0 : ℕ) / St4.L = 0 := Nat.zero_div _
  obtain ⟨ny, ng, nc⟩ := nn
  simp only [step, h0, hl, hk, ht, entAt0]
  simp only [Fin.val_mk, hn]
  rw [if_pos ⟨notC hi, trivial, hv3⟩]
  refine Holds.bind (Holds.call (P := fun d => d = dig0 g) rfl) fun d hd => ?_
  subst hd
  refine Holds.bind (passes_holds g s φ chks hc hv) fun ok hok => ?_
  rw [if_pos hok]
  refine Holds.bind (holds_true g _) fun _ _ => Holds.bind (holds_true g _) fun _ _ => ?_
  refine Holds.bind (holds_true g _) fun _ _ => Holds.bind (holds_true g _) fun _ _ => ?_
  refine Holds.bind (holds_true g _) fun _ _ => Holds.bind (holds_true g _) fun _ _ => ?_
  exact Holds.pure rfl

end Steps

/-! ## The run -/

theorem x_one : St4.x 1 = 2 := rfl
theorem x_two : St4.x 2 = 3 := rfl

/-- The coordinator's key is the true one, in the run's terms. -/
theorem keyOf_run (g : (z : Point St4) → z.Ans) (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) (y : ZMod 7) :
    Locks.evalRow (keyOf (fun b => Φ0 g φ (St4.x 1) b) (fun b => Φ0 g φ (St4.x 2) b)) y = Φ0 g φ 0 y :=
  keyOf_eq φ (α0 g) y

/-- What the preparation leaves: the key, nonce 0, each honest party's table, the view's polynomials, and no votes. -/
structure Prepared (g : (z : Point St4) → z.Ans) (s : State St4) (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) :
    Prop where
  key : (s.keys 0).isSome
  nonce : (s.nonces 0 0).isSome
  tabs : ∀ i ∈ H3, s.tabs i 0 = some (tab0 g, ent0)
  locks : s.locks 0 = some (Pd φ)
  v1 : ∀ i, s.v1 i 0 = none
  v3 : ∀ i, s.v3 i 0 = none

theorem prep_run (g : (z : Point St4) → z.Ans) (a : Rho × Mat) :
    Holds g (prep.serve (step St4 a) .empty) fun r => ∃ φ, Prepared g r.2 φ := by
  simp only [prep]
  rw [serve_call_bind]
  refine Holds.bind (key_step g a _ rfl) fun r1 ⟨k, hr1⟩ => ?_
  rw [hr1, serve_call_bind]
  refine Holds.bind (table_step g a _ (by simp) (fun n => by simp [State.empty])) fun r2 ⟨ns, hns, hr2⟩ => ?_
  rw [hr2, serve_call_bind]
  refine Holds.bind (entry_step g a _ 1 (by decide) (by simpa using hns) (by simp [State.empty])) fun r3 hr3 => ?_
  rw [hr3, serve_call_bind]
  refine Holds.bind (entry_step g a _ 2 (by decide) (by simpa using hns) (by simp [State.empty])) fun r4 hr4 => ?_
  rw [hr4, serve_call_bind]
  refine Holds.bind (entry_step g a _ 3 (by decide) (by simpa using hns) (by simp [State.empty])) fun r5 hr5 => ?_
  rw [hr5, serve_call_bind]
  refine Holds.bind (deal_step g a _ (by simp [State.empty])) fun r6 ⟨φ, hr6⟩ => ?_
  rw [hr6]
  refine Holds.pure ⟨φ, ⟨by simp, by simpa using hns, fun i hi => ?_, by simp, fun i => by simp [State.empty],
    fun i => by simp [State.empty]⟩⟩
  simp only [H3, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [update_apply, State.empty]

/-- What the notarize votes leave: the preparation, and each honest party's notarize vote recorded with its check. -/
structure Noted (g : (z : Point St4) → z.Ans) (s : State St4) (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) :
    Prop where
  key : (s.keys 0).isSome
  nonce : (s.nonces 0 0).isSome
  tabs : ∀ i ∈ H3, s.tabs i 0 = some (tab0 g, ent0)
  locks : s.locks 0 = some (Pd φ)
  v1 : ∀ i ∈ H3, s.v1 i 0 = some (M0, dig0 g, chk0 g φ i)
  v3 : ∀ i, s.v3 i 0 = none

theorem notes_run (g : (z : Point St4) → z.Ans) (a : Rho × Mat) (s : State St4)
    (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) (hp : Prepared g s φ) :
    Holds g (notes.serve (step St4 a) s) fun r =>
      rowOf r.1.1 = (fun b => Φ0 g φ (St4.x 1) b) ∧ rowOf r.1.2.1 = (fun b => Φ0 g φ (St4.x 2) b) ∧
      chkOf r.1.1 = chk0 g φ 1 ∧ chkOf r.1.2.1 = chk0 g φ 2 ∧ chkOf r.1.2.2 = chk0 g φ 3 ∧ Noted g r.2 φ := by
  simp only [notes]
  rw [serve_call_bind]
  refine Holds.bind (notarize_step g a _ 1 (by decide) φ hp.locks (hp.tabs 1 (by decide)) (hp.v1 1))
    fun q1 ⟨hrow1, hchk1, hq1⟩ => ?_
  rw [hq1, serve_call_bind]
  refine Holds.bind (notarize_step g a _ 2 (by decide) φ hp.locks (hp.tabs 2 (by decide)) (by simp [hp.v1]))
    fun q2 ⟨hrow2, hchk2, hq2⟩ => ?_
  rw [hq2, serve_call_bind]
  refine Holds.bind (notarize_step g a _ 3 (by decide) φ hp.locks (hp.tabs 3 (by decide)) (by simp [hp.v1]))
    fun q3 ⟨_, hchk3, hq3⟩ => ?_
  rw [hq3]
  refine Holds.pure ⟨hrow1, hrow2, hchk1, hchk2, hchk3, hp.key, hp.nonce, hp.tabs, hp.locks, fun i hi => ?_, hp.v3⟩
  simp only [H3, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [update_apply]

theorem fins_run (g : (z : Point St4) → z.Ans) (a : Rho × Mat) (s : State St4)
    (φ : Fin 4 → Fin (St4.N - 2 * St4.f) → Fin 1 → St4.F) (hn : Noted g s φ)
    (c : (Fin 2 → ZMod 7) × (Fin 4 → Fin 32 → Fin 256))
    (hc1 : ∀ j ∈ H3, Locks.evalRow c.1 (St4.x j) = Φ0 g φ 0 (St4.x j)) (hc2 : ∀ j ∈ H3, c.2 j = chk0 g φ j) :
    Holds g ((fins c).serve (step St4 a) s) fun r => ∀ i ∈ H3, r.2.v3 i 0 = some M0 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn.key
  obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.mp hn.nonce
  have hc : ∀ j ∈ H3, c.2 j = g (.g (.check (dig0 g) j (Locks.evalRow c.1 (St4.x j)))) := fun j hj => by
    rw [hc2 j hj, hc1 j hj]; rfl
  have hv : ∀ j ∈ H3, j ∉ St4.C → s.v1 j 0 = some (M0, dig0 g, c.2 j) := fun j hj _ => by
    rw [hn.v1 j hj, hc2 j hj]
  simp only [fins]
  rw [serve_call_bind]
  refine Holds.bind (finalize_step g a _ 1 (by decide) φ k nn c.1 c.2 hn.locks hk (hn.tabs 1 (by decide)) hnn (hn.v3 1)
    hc hv) fun r1 hr1 => ?_
  rw [hr1, serve_call_bind]
  refine Holds.bind (finalize_step g a _ 2 (by decide) φ k nn c.1 c.2 hn.locks hk (hn.tabs 2 (by decide)) hnn
    (by simp [hn.v3]) hc hv) fun r2 hr2 => ?_
  rw [hr2, serve_call_bind]
  refine Holds.bind (finalize_step g a _ 3 (by decide) φ k nn c.1 c.2 hn.locks hk (hn.tabs 3 (by decide)) hnn
    (by simp [hn.v3]) hc hv) fun r3 hr3 => ?_
  rw [hr3]
  refine Holds.pure fun i hi => ?_
  simp only [H3, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [update_apply]

theorem serve_bind' {β γ : Type} (p : Prog (Move St4) Move.Reply β) (k : β → Prog (Move St4) Move.Reply γ)
    (a : Rho × Mat) (s : State St4) :
    (p >>= k).serve (step St4 a) s = p.serve (step St4 a) s >>= fun r => (k r.1).serve (step St4 a) r.2 := by
  change Prog.serve (step St4 a) (Prog.bind p k) s = _
  rw [Prog.serve_bind]; rfl

theorem not_few (s : State St4) (h : ∀ i ∈ H3, s.v3 i 0 = some M0) : ¬ fewFinal s M0 := by
  unfold fewFinal
  refine Nat.not_lt.mpr (le_trans (by decide : St4.D ≤ H3.card) (card_le_card fun i hi => ?_))
  exact mem_filter.mpr ⟨mem_univ _, notC hi, h i hi⟩

/-- **An honest run.** Under any fixed hash functions, and whatever the game draws, the honest coordinator's run ends with
the three honest parties' finalize votes on the block, so `fewFinal` fails: the views game can be run to a
finalization. -/
theorem honest_run (g : (z : Point St4) → z.Ans) (a : Rho × Mat) :
    Holds g ((honest a).serve (step St4 a) .empty) fun r => r.1.M = M0 ∧ ¬ fewFinal r.2 M0 := by
  simp only [honest]
  rw [serve_bind']
  refine Holds.bind (prep_run g a) fun p ⟨φ, hp⟩ => ?_
  rw [serve_bind']
  refine Holds.bind (notes_run g a _ φ hp) fun q ⟨hr1, hr2, hc1, hc2, hc3, hq⟩ => ?_
  rw [serve_bind']
  refine Holds.bind (fins_run g a _ φ hq (certOf q.1) ?_ ?_) fun r hr => ?_
  · intro j _
    simp only [certOf, hr1, hr2]
    exact keyOf_run g φ _
  · intro j hj
    simp only [H3, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [certOf, hc1, hc2, hc3]
  · rw [serve_pure]
    exact Holds.pure ⟨rfl, not_few _ hr⟩

/-! ## Under random oracles -/

/-- Each result under random oracles is a result under some fixed functions (as in range keys' witnesses). -/
theorem exists_fixed' {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
    (T : (z : Z) → Option (V z)) {x : α} (hx : x ∈ (lazy ν p T).support) :
    ∃ g : (z : Z) → V z, (∀ z v, T z = some v → g z = v) ∧ x ∈ (fixed g p).support := by
  classical
  induction p generalizing T with
  | ret a => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v h => by simp [h], hx⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨g, h1, h2⟩ := ih b T h
    exact ⟨g, h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h2⟩⟩
  | ask z k ih =>
    simp only [lazy] at hx
    split at hx
    · rename_i v hv
      obtain ⟨g, h1, h2⟩ := ih v T hx
      exact ⟨g, h1, by rw [fixed, h1 z v hv]; exact h2⟩
    · rename_i hv
      obtain ⟨v, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      obtain ⟨g, h1, h2⟩ := ih v _ h
      refine ⟨g, fun z' v' h' => h1 z' v' ?_, ?_⟩
      · by_cases e : z' = z
        · subst e; rw [hv] at h'; exact absurd h' (by simp)
        · rw [update_of_ne e]; exact h'
      · rw [fixed, h1 z v (by simp)]; exact h2

/-- **The honest run is never counted as a forgery.** Under random oracles, the chance that the honest coordinator wins
with fewer than `D` honest finalize votes is zero. -/
theorem honest_never_counts : chance St4 fewFinal honest = 0 := by
  unfold chance
  rw [ENNReal.toReal_eq_zero_iff]
  left
  rw [PMF.apply_eq_zero_iff]
  intro hx
  obtain ⟨g, _, hg⟩ := exists_fixed' Point.law (game St4 fewFinal honest) (fun _ => none) hx
  unfold game at hg
  rw [fixed_bind', PMF.mem_support_bind_iff] at hg
  obtain ⟨a, _, hg⟩ := hg
  rw [fixed_bind', PMF.mem_support_bind_iff] at hg
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨hM, hfew⟩ := honest_run g a r hr
  rw [fixed_bind', PMF.mem_support_bind_iff] at hg
  obtain ⟨ok, _, hg⟩ := hg
  change True ∈ (PMF.pure (ok ∧ fewFinal r.2 r.1.M)).support at hg
  rw [PMF.support_pure, Set.mem_singleton_iff] at hg
  rw [hM] at hg
  exact hfew (hg ▸ trivial : ok ∧ fewFinal r.2 M0).2

end Freshet.Witness.HonestPlay
