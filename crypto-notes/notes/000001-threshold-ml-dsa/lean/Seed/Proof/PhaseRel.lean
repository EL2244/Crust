import Seed.Proof.PhaseTrue
import Seed.Proof.PhaseTables
import Seed.Proof.PhaseAlg
/-! # A run on shifted draws follows a run of the simulator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
variable {z' : w.Draws} {δ δs : w.Shift} {b : F → V → F}

def amtA (δ : w.Shift) (j : F) (m : Member F w.τ) : F → Shares F w.τ :=
  if runOf w.plan m = runOf w.plan δ.m then fun i κ => δ.poly κ i j else 0
def amtB (δ : w.Shift) (b : F → V → F) (j : F) (m : Member F w.τ) : V → F :=
  if runOf w.plan m = runOf w.plan δ.m then b j else 0
def up (δ : w.Shift) (b : F → V → F) (j : F) (m : Member F w.τ) : Member F w.τ := lift (amtA δ j m) (amtB δ b j m) m
/-- σ' is σ with the members of δ's run shifted. -/
structure Rel (δ : w.Shift) (b : F → V → F) (σ σ' : w.State) : Prop where
  corrupt : σ'.corrupt = σ.corrupt
  wiped : σ'.wiped = σ.wiped
  exposed : σ'.exposed = σ.exposed
  log : σ'.log = σ.log
  mem : ∀ j, σ'.mem j = up δ b j (σ.mem j)

theorem Rel.filtered (h : Rel δ b σ σ') : filtered σ' = filtered σ := by
  have : Counts σ' = Counts σ := by
    funext c s i y
    rw [Counts, Counts, h.exposed, h.log]
  funext x
  rw [Game.filtered, Game.filtered, this]
theorem Rel.heard (h : Rel δ b σ σ') (j : F) (x : Inbox F w.τ) : heard σ' j x = heard σ j x := by
  rw [Game.heard, Game.heard, h.filtered, h.mem]
  rfl
theorem Rel.fail (h : Rel δ b σ σ') (j : F) (x : Inbox F w.τ) : Fail σ' j x ↔ Fail σ j x := by
  unfold Fail
  dsimp only
  rw [h.heard, h.mem, h.exposed]
  rfl
theorem Rel.out_fst (h : Rel δ b σ σ') {j : F} {x : Inbox F w.τ}
    (hq : j ∉ σ.corrupt → Quiet w.plan (tables z σ.shift) (tables z' σ'.shift) (env σ.shift j) (env σ'.shift j)
      (amtA δ j (σ.mem j)) (amtB δ b j (σ.mem j)) (σ.mem j) (Game.heard σ j x)) :
    (out z' σ' j x).map (·.1) = (out z σ j x).map fun o => lift (amtA δ j (σ.mem j)) (amtB δ b j (σ.mem j)) o.1 := by
  unfold Game.out
  simp only [h.fail j x]
  rw [h.filtered, h.corrupt, h.wiped, h.mem, show (up δ b j (σ.mem j)).last = (σ.mem j).last from rfl]
  split_ifs with c
  · exact round_lift_fst (hq c.2.1)
  · rfl
theorem Rel.out (h : Rel δ b σ σ') {j : F} {x : Inbox F w.τ}
    (hq : j ∉ σ.corrupt → Quiet w.plan (tables z σ.shift) (tables z' σ'.shift) (env σ.shift j) (env σ'.shift j)
      (amtA δ j (σ.mem j)) (amtB δ b j (σ.mem j)) (σ.mem j) (Game.heard σ j x))
    (hd : ∀ n c y, Game.out z σ j x = some (n, some (c, .digits y, fun _ => none, fun _ => none)) → n.went →
      ∀ l, amtB δ b j (σ.mem j) (w.base.digit l) = 0) :
    out z' σ' j x = (out z σ j x).map (liftOut (amtA δ j (σ.mem j)) (amtB δ b j (σ.mem j))) := by
  unfold Game.out at hd ⊢
  simp only [h.fail j x]
  rw [h.filtered, h.corrupt, h.wiped, h.mem, show (up δ b j (σ.mem j)).last = (σ.mem j).last from rfl]
  split_ifs at hd ⊢ with c
  · exact round_lift (hq c.2.1) hd
  · rfl
/-- A round keeps the run, or leaves no points. -/
theorem round_run {τ : Types} {q : Plan F τ} {H e} {m n : Member F τ} {x o} (h : round q H e m x = some (n, o))
    (hb : m.joins = none ∨ m.last = some .join → (m.shares = fun _ => none) ∧ m.values = none) :
    runOf q n = runOf q m ∨ (n.shares = fun _ => none) ∧ n.values = none := by
  obtain ⟨s', t', en⟩ := noted_is (q := q) (m := m) x
  rcases round_cases h with ⟨-, rfl, -⟩ | ⟨-, ⟨-, -, rfl⟩ | ⟨_, -, -, rfl | ⟨_, -, -, rfl⟩⟩⟩ | ⟨n, s, y, ps, sl, hm, rfl, -⟩
  · exact .inr ⟨rfl, rfl⟩
  · obtain ⟨a1, a2, a3⟩ := catchUp_points (q := q) (m := m) x
    exact a3.symm.imp_right fun e => by rw [a1, a2]; exact hb (.inl e)
  · rw [en]; exact .inl rfl
  · rw [en]; exact .inl rfl
  · rw [en] at hm
    cases hm
    case deal hl _ _ e => subst e; exact .inr (hb (.inr hl))
    all_goals exact .inl rfl
theorem Rel.record (h : Rel δ b σ σ') {j : F} {x : Inbox F w.τ}
    (ho : Game.out z' σ' j x = (Game.out z σ j x).map (liftOut (amtA δ j (σ.mem j)) (amtB δ b j (σ.mem j))))
    (hb : (σ.mem j).joins = none ∨ (σ.mem j).last = some .join → ((σ.mem j).shares = fun _ => none) ∧ (σ.mem j).values = none) :
    Rel δ b (record z σ j x) (record z' σ' j x) := by
  unfold Game.record
  rw [ho]
  cases e : Game.out z σ j x with
  | none => exact h
  | some o =>
    obtain ⟨n, o⟩ := o
    refine ⟨h.corrupt, h.wiped, h.exposed, congrArg (_ ++ ·) h.log, fun i => ?_⟩
    change Function.update σ'.mem j (lift _ _ n) i = up δ b i (Function.update σ.mem j n i)
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self, Function.update_self]
      unfold Game.out at e
      rcases round_run (Option.ite_none_right_eq_some.1 e).2 hb with a | a
      · simp only [up, amtA, amtB, a]
      · rw [up, lift_bare a.1 a.2, lift_bare a.1 a.2]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, h.mem]
theorem Good.bare {j m} (h : Good z σ j m) (hl : m.joins = none ∨ m.last = some .join) :
    (m.shares = fun _ => none) ∧ m.values = none := by
  have r : m.joins = none := hl.elim id fun hl => h.fresh (by simp [Member.rank, hl, Step.rank])
  exact ⟨(h.fresh' (.inl r)).2, Option.not_isSome_iff_eq_none.1 fun a => by have := (h.spread a).2; simp [r] at this⟩

/-- Calls other than rounds get the same answers, if the shifts agree on all that is open. -/
theorem reply_agree {C : Finset F} (real : Bool) (h : Rel δs b σ σ') (hs : σ'.secret = σ.secret) (hC : σ.exposed ⊆ C)
    (ha : Data.Agree C δ δs) (h1 : tables z σ.shift = tables z δ) (h1' : tables z' σ'.shift = tables z δs)
    (hw : z'.weigh = z.weigh)
    (hr : ∀ i s, (i, Ctx.name (nameOf w.plan δ.m), Body.reveal s) ∉ σ.log)
    (hk : ∀ j ∈ active w.plan δ.m, j ∈ C ∨ (runOf w.plan δ.m).2 j = some (w.keyOf (nameOf w.plan δ.m) j))
    {x : w.Call} (hx : ∀ j y, x ≠ .round j y) : reply z' σ' true x = reply z σ real x := by
  have hR : Read σ' = Read σ := by funext n i; rw [Read, Read, h.exposed, h.log]
  have hO : Open σ' = Open σ := by funext r i j c; simp only [Open, hR]
  have rd : ∀ i, Read σ (runOf w.plan δ.m).1 i → i ∈ C := fun i a => hC (a.resolve_right (hr i _))
  cases x
  case hashStream r κ i j c =>
    simp only [reply, hO, h1, h1']
    split_ifs with o
    · simp only [tables, ha.1]
      split_ifs with e
      · obtain ⟨rfl, hj, e⟩ := e
        rw [ha.2 κ i j ((o.resolve_left fun a => a e).elim (fun a => .inl (rd i a)) fun a => .inr
          (a.elim (fun a => (hk j hj).resolve_right a) (rd j)))]
      · rfl
    · rfl
  case hashWeigh => exact congrFun (congrFun (congrFun (congrFun hw _) _) _) _
  case coins r i s =>
    simp only [reply, hR, h1, h1']
    split_ifs with o
    · simp only [tables, ha.1]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        rw [ha.2 false i 0 (.inl (rd i (o.resolve_left fun a => a rfl)))]
      · rfl
    · rfl
  case round j y => exact absurd rfl (hx j y)
  case secret => exact congrArg Option.join hs
  all_goals rfl
theorem Rel.step (real : Bool) (b : w.Shift → F → V → F) (h : Rel δ (b σ.shift) σ σ') (hn : σ'.shift.tail = none)
    (hc : ∀ j, Rel δ (b (clean σ j).shift) (clean σ j) σ') {x : w.Call} (hx : ∀ j y, x ≠ .round j y) :
    Rel δ (b (step z σ real x).shift) (step z σ real x) (step z' σ' true x) := by
  cases x
  case round j y => exact absurd rfl (hx j y)
  case corrupt j =>
    simp only [Game.step, h.wiped, h.exposed, h.corrupt, clean_none hn]
    split_ifs
    · exact ⟨rfl, rfl, rfl, h.log, h.mem⟩
    · exact ⟨rfl, rfl, rfl, h.log, (hc j).mem⟩
    · exact h
  case erase j => exact ⟨h.corrupt, congrArg (insert j) h.wiped, h.exposed, h.log, h.mem⟩
  case fix t =>
    simp only [Game.step]
    split_ifs <;> exact ⟨h.corrupt, h.wiped, h.exposed, h.log, h.mem⟩
  all_goals exact h
theorem Rel.push (h : Rel δs b σ σ') (e : runOf w.plan δ.m = runOf w.plan δs.m) (hc : ∀ i, runOf w.plan (σ.mem i) =
    runOf w.plan δs.m → (σ.mem i).values.isSome → countedOf w.plan (σ.mem i) = countedOf w.plan δ.m) (U d) :
    Rel δs (b - d) (push σ δ U d) σ' := by
  refine ⟨h.corrupt, h.wiped, h.exposed, h.log, fun i => (h.mem i).trans ?_⟩
  have e0 : (Game.push σ δ U d).mem i = if countedOf w.plan (σ.mem i) = countedOf w.plan δ.m
      then lift 0 (d i) (σ.mem i) else σ.mem i := by
    simp only [Game.push, lift, Pi.zero_apply, add_zero, Option.map_id']
  have hc := hc i
  rw [e0]
  generalize σ.mem i = n at hc
  split_ifs with c
  · have e1 : runOf w.plan n = runOf w.plan δs.m := (congrArg Prod.fst c).trans e
    have e' : runOf w.plan (lift 0 (d i) n) = runOf w.plan δs.m := e1
    simp only [up, amtA, amtB, if_pos e1, if_pos e', lift_lift, zero_add, Pi.sub_apply, add_sub_cancel]
  · unfold up amtB
    split_ifs with e1
    · cases hv : n.values with
      | none => simp only [lift, hv, Option.map_none]
      | some a => exact absurd (hc e1 (by simp [hv])) c
    · rfl
end Seed.Phase.Game
