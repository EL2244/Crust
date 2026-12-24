import Refine.GlazeNamed.Witness.Carried.Flows
import Refine.GlazeNamed.Proof.Lists
/-! # The byte forms of typed points are one to one -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules trim summed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {G : Game} {α : Type}

@[simp] theorem str_len {n} (x : Fin n → Fin 256) : (str x).length = n := List.length_ofFn
theorem str_same {n} {x y : Fin n → Fin 256} (e : str x = str y) : x = y := List.ofFn_inj.1 e
@[simp] theorem two_len (n) : (two n).length = 2 := le_length ..
@[simp] theorem eight_len (n) : (eight n).length = 8 := le_length ..
theorem two_same {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (e : two a = two b) : a = b := le_inj (n := 2) ha hb e
theorem eight_same {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : eight a = eight b) : a = b := le_inj (n := 8) ha hb e
theorem party_same (hN : G.ρ.N < 2 ^ 16) {a b : Party G.ρ} (e : two a = two b) : a = b :=
  Fin.ext (two_same (a.isLt.trans hN) (b.isLt.trans hN) e)
theorem mem_given' {l : Party G.ρ → Option α} {j x} : (j, x) ∈ given l ↔ ∃ i : Party G.ρ, i.val = j ∧ l i = some x := by
  simp only [given, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨i, y, e, a, b⟩ => ⟨i, a, b ▸ e⟩, fun ⟨i, a, e⟩ => ⟨i, x, e, a, rfl⟩⟩
theorem given_same {l l' : Party G.ρ → Option α} (e : given l = given l') : l = l' := by
  have one {l l' : Party G.ρ → Option α} (e : given l = given l') (i x) (h : l i = some x) : l' i = some x := by
    obtain ⟨j, a, b⟩ := mem_given'.1 (e ▸ mem_given'.2 ⟨i, rfl, h⟩)
    exact Fin.ext a ▸ b
  exact funext fun i => Option.ext fun x => ⟨one e i x, one e.symm i x⟩
theorem given_lt (hN : G.ρ.N < 2 ^ 16) (l : Party G.ρ → Option α) : ∀ x ∈ given l, x.1 < 2 ^ 16 := fun x hx => by
  obtain ⟨i, a, -⟩ := mem_given'.1 (show (x.1, x.2) ∈ given l from hx)
  exact a ▸ i.isLt.trans hN
theorem putF_same {x y : List F} (e : putF x = putF y) : x = y :=
  flatMap_inj (w := 6) (by norm_num) _ (fun _ => le_length ..) (fun _ => True) (fun a b _ _ e =>
    ZMod.val_injective _ (le_inj ((ZMod.val_lt a).trans (by norm_num [Moulin.P])) ((ZMod.val_lt b).trans (by norm_num [Moulin.P])) e))
    (fun _ _ => trivial) (fun _ _ => trivial) e
theorem putF_len (x : List F) : (putF x).length = 6 * x.length := by simp [putF, List.length_flatMap, Nat.mul_comm]
theorem four_same {x y : Glaze.Game.Four} (e : four x = four y) : x = y := funext fun j => field.injective (congrFun e j)
theorem ext_same {x y : Ext} (e : putF3 (ext x) = putF3 (ext y)) : x = y := by
  have := List.ofFn_inj.1 (putF_same e)
  simp only [ext, LinearEquiv.apply_symm_apply] at this
  exact funext fun j => field.injective (congrFun this j)
theorem fours_len (x : List Four) : (putFours x).length = 24 * x.length := by
  simp [putFours, List.length_flatMap, putF_len, Nat.mul_comm]
theorem fours_same {x y : List Glaze.Game.Four} (e : putFours (x.map four) = putFours (y.map four)) : x = y :=
  List.map_injective_iff.2 (fun _ _ => four_same) (flatMap_inj (w := 24) (by norm_num) _ (fun _ => by rw [putF_len, List.length_ofFn])
    (fun _ => True) (fun _ _ _ _ e => List.ofFn_inj.1 (putF_same e)) (fun _ _ => trivial) (fun _ _ => trivial) e)
theorem cell_same {ten : Bool} {x y : Pad 11} (e : padList ten x = padList ten y) (i) :
    (if ten then (x i).val / 2 else (x i).val) = if ten then (y i).val / 2 else (y i).val := congrFun (List.ofFn_inj.1 e) i
theorem trim_same {ten : Bool} {x y : Pad 11} (e : padList ten x = padList ten y) : trim ten x = trim ten y := by
  funext i
  have := cell_same e i
  cases ten
  · exact ZMod.val_injective _ this
  · exact congrArg (fun n : ℕ => ((2 * n : ℕ) : ZMod (2 ^ 11))) this
theorem chal_same {x y : Chal} (e : chal x = chal y) : x = y := funext fun i => by simpa [chal] using congrArg (·[i.val]) e
theorem flat_same {m n : ℕ} {x y : Fin m → Fin n → α} (e : Argument.flat x = Argument.flat y) : x = y := by
  rw [Argument.flat_eq, Argument.flat_eq] at e
  funext i j
  have := congrFun (List.ofFn_inj.1 e) (finProdFinEquiv (i, j))
  have a := finProdFinEquiv.symm_apply_apply (i, j)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at a
  rwa [a.1, a.2] at this
theorem cells_len (B : Order G) (x : ℕ → Pad 11) : (List.ofFn fun k : Fin B.K => padList B.rules.ten (x k)).flatten.length = B.K * (6 * 256) :=
  Argument.flat_length fun (k : Fin B.K) i => if B.rules.ten then (x k i).val / 2 else (x k i).val
theorem padded_same {B : Order G} {x y : ℕ → Pad 11} (e : padded B x = padded B y) : B.read x = B.read y := by
  have lt (x : ℕ → Pad 11) : ∀ v ∈ (List.ofFn fun k : Fin B.K => padList B.rules.ten (x k)).flatten, v < 2 ^ width B.rules.ten := fun v hv => by
    obtain ⟨l, hl, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hl
    exact padList_lt _ _ _ hv
  have a := unpack_pack _ _ (lt x)
  have b := unpack_pack _ _ (lt y)
  rw [cells_len] at a b
  have c := Option.some.inj (a.symm.trans ((congrArg _ e).trans b))
  have := flat_same (x := fun (k : Fin B.K) i => if B.rules.ten then (x k i).val / 2 else (x k i).val)
    (y := fun (k : Fin B.K) i => if B.rules.ten then (y k i).val / 2 else (y k i).val) c
  exact congrArg (padWith 0) (funext fun k => trim_same (congrArg List.ofFn (congrFun this k)))
theorem leafList_same {x y : Glaze.Game.Opened} (e : leafList x = leafList y) : x = y := by
  funext c
  unfold leafList Argument.listed at e
  have := List.map_inj_left.1 e _ ((Argument.mem_leaf c.1).2 c.2)
  simp only [Argument.spot_of, c.2, dif_pos] at this
  exact this
theorem context_same (hN : G.ρ.N < 2 ^ 16) {a b : Name G} (ha : a.2.2 < 2 ^ 16) (hb : b.2.2 < 2 ^ 16)
    (e : context (str a.1) a.2.1 a.2.2 = context (str b.1) b.2.1 b.2.2) : a = b := by
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  exact Prod.ext (str_same e1) (Prod.ext (party_same hN e2) (two_same ha hb e3))
theorem before_same {x y : Leaf} (e : before x = before y) : x = y := by
  obtain ⟨⟨κ, a, j, j'⟩, E, μ⟩ := x
  obtain ⟨⟨κ', a', i, i'⟩, E', μ'⟩ := y
  simp only [before, Before.mk.injEq, List.ofFn_inj] at e
  obtain ⟨rfl, rfl, e3, e4, e5, e6⟩ := e
  rw [ZMod.val_injective _ e3, ZMod.val_injective _ e4, field.injective e5, four_same e6]
theorem statement_same (hN : G.ρ.N < 2 ^ 16) {Γ Γ' : Setting} (hK : Γ'.perBlock = Γ.perBlock) {r r' : Root G} {s s' : FullClaim G} {d d' x x'}
    (h : s.n / Γ.perBlock < 2 ^ 16) (hs : s.size = s'.size) (e : statement Γ r s d x = statement Γ' r' s' d' x') :
    r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ s.shown = s'.shown ∧ d = d' ∧ x = x' := by
  simp only [statement, Input.mk.injEq, List.ofFn_inj, List.cons.injEq, and_true] at e
  obtain ⟨-, e2, e3, e4, e5, ⟨e6, e7⟩, -, -, e8, e9, e10, -, -, -, e11, e12, e13⟩ := e
  rw [hK, ← e3] at e11
  have := context_same hN (a := (r.1, r.2.1, _)) (b := (r'.1, r'.2.1, _)) h h e11
  refine ⟨congrArg (·.1) this, congrArg (·.2.1) this, ?_, e12, e13⟩
  simp only [FullClaim.shown, e3, str_same e2, e4, flat_same e5, ZMod.val_injective _ e6, ZMod.val_injective _ e7, four_same e8,
    field.injective e9, four_same e10, hs]

end Refine.Glaze.Play.Reader
