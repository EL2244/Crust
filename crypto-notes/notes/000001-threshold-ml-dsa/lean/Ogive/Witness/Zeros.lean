import Ogive.Witness.Won
import Ogive.Proof.Tables
import AllLive.Witness.Played
/-! # A toy setting, oracles that give zeros, and the shared steps on them -/
noncomputable section
namespace Ogive.Witness
open Classical Common Function
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_call ev_sample ev_mem mem_unif ev_ite)
open Finset hiding image
open AllLive.Witness (fine_filter)
attribute [local irreducible] Rime.cells Row.choose w1Encode Common.sampleInBall fine
set_option maxRecDepth 100000
variable {f : Form} {α β X Y : Type}

/-- Pieces and nonces are zero, each count is 1, and E is 0 or 3. -/
def draws : Draws :=
  ⟨pure (some 0), Unit, Unit, pure (), fun _ _ => some 0, pure (some ()), fun _ _ _ _ => 1, (fun b => if b then 3 else 0) <$> unif Bool,
    pure false, pure false, inferInstance, inferInstance⟩
def row : Row := ⟨.uniform, 129600000, 20000, 0, 0, 3, 6, 2, 781, 1303, 6652000000, 18950000, 32, -32711544669, 5⟩
/-- Five parties, of which the last is corrupt. -/
abbrev toy (T : ℕ) : Setting := ⟨row, draws, 5, T, {0, 1}, 4, 16⟩
variable {T : ℕ}
/-- The coins on which Accept refuses at the first attempt. -/
def coins (j : ℕ) : Fin 64 → Rime.B 8 := fun _ _ => if j = 0 then 255 else 0
def low (κ : (x : Keyed (toy T)) → x.Ans) : (z : Ora f (toy T)) → z.Ans
  | .inl _ => fine
  | .inr (.inl x) => match x with
    | .commit .. => (0, fun _ => some 0) | .shift .. => some 0
    | .stream _ _ _ u => match u with
      | .nonce .. => () | .noise .. => some () | .accept j => coins j
      | .half .. | .link _ | .cover _ | .mate .. | .stage _ | .veil .. | .fill .. => 0
    | .pool .. | .token .. | .content .. | .list .. | .opened .. | .asked .. | .stage .. | .claim .. | .call .. | .begin .. | .chain ..
    | .blind .. | .mask .. | .across .. | .key .. | .start .. | .shows .. | .body .. | .slot .. => 0
  | .inr (.inr x) => κ x
def keyed : (x : Keyed (toy T)) → x.Ans
  | .number _ n => if n = 0 then 0 else 3
  | .tag .. | .gate .. | .pool .. | .seal .. | .link .. | .common .. | .mask .. | .piece .. => 0
abbrev zeros : (z : Ora f (toy T)) → z.Ans := low keyed
theorem mem_unless {p : PMF β} {b : β} (h : b ∈ p.support) : some b ∈ (unless' (pure false) p).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨false, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩⟩
theorem mem_each {n : ℕ} {p : Fin n → PMF β} {v : Fin n → β} (h : ∀ i, v i ∈ (p i).support) : v ∈ (each n p).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | succ n ih => exact (PMF.mem_support_bind_iff ..).2 ⟨v 0, h 0, (PMF.mem_support_bind_iff ..).2
      ⟨_, ih fun i => h i.succ, (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩⟩
theorem zeros_mem (z : Ora f (toy T)) : zeros z ∈ z.law.support := by
  have m : (0 : Resp) ∈ maskLaw.support := (PMF.mem_support_map_iff ..).2 ⟨0, mem_unif _, by funext i; simp [Rime.le]⟩
  rcases z with y | x | x
  · exact mem_unif _
  · cases x with
    | commit => exact (PMF.mem_support_bind_iff ..).2 ⟨0, mem_unif _, (PMF.mem_support_bind_iff ..).2
        ⟨_, mem_each fun _ => mem_unless (mem_unif _), (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    | shift => exact mem_unless ((PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, mem_unif _, by funext i; rfl⟩)
    | stream _ _ _ u => cases u <;> first | exact mem_unif _ | exact (PMF.mem_support_pure_iff ..).2 rfl
    | blind | mask => exact m
    | _ => exact mem_unif _
  · cases x with
    | number _ n => exact (PMF.mem_support_map_iff ..).2 ⟨decide (n ≠ 0), mem_unif _, by by_cases h : n = 0 <;> simp [low, keyed, h]⟩
    | _ => exact mem_unif _
variable (g : (z : Ora f (toy T)) → z.Ans)
@[simp] theorem ev_H (x : Point f (toy T)) : ev (α := no_index x.Ans) g (H x) = g (.inr (.inl x)) := rfl
@[simp] theorem ev_F (x : Keyed (toy T)) : ev (α := no_index x.Ans) g (F x : Code f _ _) = g (.inr (.inr x)) := rfl
@[simp] theorem ev_fips (y : Bytes) : ev g (fips y : Code f (toy T) _) = g (.inl y) := rfl
@[simp] theorem ev_oBind (p : Step f (toy T) α) (k : α → Step f (toy T) β) : ev g (p >>= k).run = (ev g p.run).bind fun a => ev g (k a).run := by
  show ev g (p.run >>= _) = _; rw [ev_bind]; cases ev g p.run <;> rfl
@[simp] theorem ev_elimM (p : Code f (toy T) (Option α)) (q : Code f (toy T) β) (k : α → Code f (toy T) β) :
    ev g (Option.elimM p q k) = (ev g p).elim (ev g q) fun a => ev g (k a) := by
  unfold Option.elimM; rw [ev_bind]; cases ev g p <;> rfl
@[simp] theorem ev_oPure (a : α) : ev g (pure a : Step f (toy T) α).run = some a := rfl
@[simp] theorem ev_oMap (k : α → β) (p : Step f (toy T) α) : ev g (k <$> p).run = (ev g p.run).map k := by
  rw [← bind_pure_comp, ev_oBind]; cases ev g p.run <;> rfl
@[simp] theorem ev_up (p : Code f (toy T) α) : ev g (up p).run = some (ev g p) := ev_bind g p _
@[simp] theorem ev_mk (p : Code f (toy T) (Option α)) : ev g (OptionT.mk p : Step f (toy T) α).run = ev g p := rfl
@[simp] theorem ev_need (o : Option α) : ev g (need o : Step f (toy T) α).run = o := rfl
@[simp] theorem ev_test (p : Prop) : ev g (test p : Step f (toy T) Unit).run = if p then some () else none := rfl
@[simp] theorem ev_orElse {σ : Type} (s : σ) (p : Step f (toy T) (α × σ)) :
    ev g (orElse s p) = (ev g p.run).elim (none, s) fun r => (some r.1, r.2) := ev_map ..
theorem ev_oEach {n : ℕ} {k : Fin n → Step f (toy T) α} {v : Fin n → α} (h : ∀ i, ev g (k i).run = some (v i)) : ev g (each n k).run = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim ..)
  | succ n ih => simp only [each, ev_oBind, h 0, ih fun i => h i.succ, Option.bind_some, ev_oPure]; exact congrArg some (Fin.cons_self_tail v)
theorem ev_mapM (l : List α) (k : α → Code f (toy T) β) : ev g (l.mapM k) = l.map fun a => ev g (k a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ev_bind, ev_pure, ih, List.map_cons]
theorem below_zero [Zero α] {m : ℕ} (n : ℕ) : below n (0 : Fin m → α) = 0 := by funext i; simp [below]
theorem pads_zero (K : ℕ) : padsOf (Γ := toy T) K (fun _ => some 0) = some 0 := by simp [padsOf]; exact below_zero K
theorem value_zero : row.value 0 = 0 := by funext p; simp [Row.value]
theorem part_zero (p) : row.part f 0 p = 0 := by
  have b : row.bracket 0 = 0 := by funext p; simp [Row.bracket]
  have h (u) : half 768 u (0 : row.Value) = 0 := rfl
  cases f <;> fin_cases p <;> simp [Row.part, Form.part, h, b]
theorem add_zero' : f.add (fun _ => (0 : row.Half)) = 0 := by cases f <;> simp [Form.add]
theorem ev_drawn (pid S toss j h) : ev zeros (drawn (f := f) (Γ := toy T) 0 pid S toss j h).run = some 0 := by
  have : row.value (image 0 0) = 0 := by rw [image_zero', value_zero]
  have n : ev (α := Option Unit) zeros (stream (f := f) (Γ := toy T) pid S h (.noise toss j)) = some () := rfl
  have y : ev zeros (nonce (f := f) (Γ := toy T) 0 pid S toss j h) = some 0 := rfl
  by_cases e : f = .three <;> simp only [drawn, ev_oBind, ev_mk, y, Option.bind_some, e, if_true, if_false, ev_oPure, this, discard,
    Functor.mapConst, Function.comp, const]
  subst e; erw [ev_oMap, ev_mk, n]; rfl
variable (i : Fin 5) (k : Keeper f (toy T) X Y) (pid : Hash) {P : Pool f (toy T) X} (K : ℕ)
theorem ev_commit (h : k.pools pid = some P) (hK : 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ 0 ∧ 0 + K ≤ P.J) : ev zeros (commit 0 i k pid 0 K) =
    (some 0, (k.setPool pid { P with next := 0 + K }).setBlock (pid, 0) (some (.committed K))) := by
  have v : ev zeros (each 64 fun t => each f.groups fun g => if t.val < K ∧ f.Holds P.p g then
      drawn (Γ := toy T) 0 pid P.S P.toss (0 + t) g else pure 0).run = some 0 :=
    ev_oEach _ fun t => ev_oEach _ fun g => by split_ifs; exacts [ev_drawn .., rfl]
  simp only [commit, h, Option.filter, decide_eq_true hK, if_true, Option.elim_some, ev_bind, ev_H, low, pads_zero, v, ev_pure, Pi.zero_apply]
  erw [show (fun _ : Fin 64 => row.part f 0 P.p + 0) = 0 from funext fun _ => by rw [part_zero, add_zero]; rfl, below_zero]; rfl
theorem ev_open (h : k.pools pid = some P) (b : k.blocks (pid, 0) = some (.committed K)) : ev zeros («open» i k pid 0 K 0 0) =
    (some 0, k.setBlock (pid, 0) (some (.opened K 0 0 0))) := by
  simp [«open», h, b, sdOf, low, keyed, below_zero, ev_ite]; rfl
/-- The opened sum of zeros, and the attempts of the block. -/
def w₀ : Vec 6 Fq := row.opened 0
def tries (pid toss : Hash) (K : ℕ) : List Attempt := ((List.finRange 64).filter (·.val < K)).map fun t : Fin 64 => ⟨pid, 0 + t, toss, w₀, 0⟩
theorem ev_take (h : k.pools pid = some P) (b : k.blocks (pid, 0) = some (.opened K 0 0 0)) : ev zeros (takeBlock k pid 0 K 0) =
    (some (), (k.setBlock (pid, 0) none).release (tries pid P.toss K)) := by
  simp only [takeBlock, ev_orElse, ev_oBind, ev_need, h, b, Option.bind_some, ev_test, if_true]
  rw [ev_oEach zeros (v := fun _ => 0) fun l => by simp [low, pads_zero]]
  simp only [Option.bind_some, ev_oPure, Option.elim_some, Pi.zero_apply]
  erw [add_zero', sub_zero]; rfl
def pick₀ : Pick := ⟨take 48 fine, sampleInBall fine⟩
theorem cells₀ : (Rime.cells 0 row.hid w₀).w1 0 = 0 ∧ (Rime.cells 0 row.hid w₀).o 0 = fun _ => 256 * ((2 : ℕ) : ℤ) := by
  have : w₀ = Rime.openSum 2 0 := by
    funext p
    have z : join (0 : row.Wrap) (m := 6 * 256) (by decide) p = 0 := by unfold join; split <;> rfl
    simp only [w₀, Row.opened, z, Rime.openSum, Pi.zero_apply, ZMod.val_zero]; rfl
  rw [this]; exact Rime.Witness.cells_zero (t := 2) (by decide) _
theorem choose_two {ρ : AllLive.Row} (hh : ρ.hid ≤ 30000) {C : Rime.Cells} (e : C.o 0 = fun _ => 256 * ((2 : ℕ) : ℤ)) {c}
    (a : AllLive.Filter c) : ρ.choose 0 C (fun _ => c) = some 0 := by
  have t : (fun p : Fin (6 * 256) => (Common.low (0 : Vec 6 Fq) p * 2 ^ 19 + q / 2) / q) = 0 := by
    funext p; simp [Common.low_form, modpm, q]
  have r : (ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) ≤ 5000 := by unfold q; omega
  unfold AllLive.Row.choose
  rw [List.filter_eq_self.2 fun _ _ => decide_eq_true a, t, List.finRange_succ]
  simp only [Rime.Live.Sign.scale_zero]
  generalize (ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) = r2 at r
  refine Rime.Witness.least_first _ _ _ fun m _ => ?_
  simp only [Fin.zero_eta, e]
  refine le_trans (le_of_eq (sum_eq_zero fun p _ => ?_)) (sum_nonneg fun p _ => ?_)
  · have (d : ℤ) (hd : 15104 ≤ d) : max ((r2 : ℤ) - d) 0 = 0 := max_eq_right (by omega)
    norm_num [this]
  · split
    · positivity
    · exact Rime.Witness.score_pos (Int.natCast_nonneg _) (abs_nonneg _)
theorem choose₀ : row.choose f 0 (Rime.cells 0 row.hid w₀) (fun _ => sampleInBall fine) = some 0 := by
  unfold Row.choose
  cases f with
  | pairs _ => exact Rime.Witness.choose_zero (n := 2) (by decide) (by decide) cells₀.2 Rime.Live.fine_admissible
  | three => exact choose_two (by decide) cells₀.2 fine_filter
theorem shift_zero : w₀ + Mat.app 0 (modq 0) = w₀ := by funext p; simp [Mat.app, ringMul]
theorem ev_steer (κ mu) : ev (low κ) (row.steer f (fips (f := f) (Γ := toy T)) 0 0 mu w₀ 0) = some pick₀ := by
  simp only [Row.steer, Row.pickOn, ev_bind, ev_each, ev_map, ev_pure, ev_fips, low, shift_zero, choose₀, Option.map_some, pick₀]
/-- Attempt j of the pool. -/
def att (pid toss : Hash) (j : ℕ) : Attempt := ⟨pid, j, toss, w₀, 0⟩
theorem ev_pick (κ d₁ coin) (l : Listed Y) {n x} (h : l.places[n]? = some x) (hw : x.w = w₀) :
    ev (low κ) (pick (f := f) (Γ := toy T) 0 0 d₁ l coin n).run = some (x, pick₀) := by
  simp only [pick, ev_oBind, ev_need, h, Option.bind_some, ev_mk, ev_H, low, hw, ev_oPure]
  erw [ev_steer]; rfl
end Ogive.Witness
