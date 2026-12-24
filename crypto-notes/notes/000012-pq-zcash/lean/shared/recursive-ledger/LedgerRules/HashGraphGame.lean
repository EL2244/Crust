import LedgerRules.RandomFunctionCoupling
import Mathlib.Data.Fin.Tuple.Sort
/-! From real_ideal to fixed graphs of hashes: register all nodes, release a closed list, let the adversary call the function. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Priv.GapFileSlot
open Classical Finset
variable {W G : Type} {a N : Nat} [Inhabited W]
def play (A : List W → Pt W G a) (F : Pt W G a → W) (l : List W) : Nat → List W | 0 => l | k + 1 => F (A (play A F l k)) :: play A F l k
def In (R : List (Fin N)) (d : Df W G a N) : Prop := ∀ j s, d.2 j = .inr s → s ∈ R
structure Dag (df : Fin N → Option (Df W G a N)) (rk : Fin N → Nat) (R : List (Fin N)) (val : Om W G a N → Fin N → W) : Prop where
  top : ∀ n d j s, df n = some d → d.2 j = .inr s → rk s < rk n
  hid : ∀ n d, df n = some d → ∃ j s, d.2 j = .inr s
  inj : ∀ n m d, df n = some d → df m = some d → n = m
  cl : ∀ n d, df n = some d → In R d → n ∈ R
  val : ∀ ω n, val ω n = ((df n).map fun d => ω.1 (pt (val ω) d)).getD (ω.2 n)
def vis : Hs W G a N → List W | [] => [] | p :: h => if h.length < N then [] else p.2 :: vis h
variable (df : Fin N → Option (Df W G a N)) (rk : Fin N → Nat) (R : List (Fin N)) (A : List W → Pt W G a)
def reg (n : Fin N) : Act W G a N := ((df n).map (.node n)).getD (.atom n)
def act (t : Nat) (v : List W) : Act W G a N := if l : t < N then reg df (Tuple.sort rk ⟨t, l⟩) else ((R[t - N]?).map .rel).getD (.ask (A v))
def cli (h : Hs W G a N) : Act W G a N := act df rk R A h.length (vis h)
def pos (n : Fin N) : Nat := ((Tuple.sort rk).symm n).val
variable {df rk R A} {val : Om W G a N → Fin N → W}
theorem lenI {σ} (ω : Om W G a N) : ∀ t, (runI σ ω t).length = t | 0 => rfl | t + 1 => by simp [runI, lenI ω t]
theorem pos_lt {s n} (h : rk s < rk n) : pos rk s < pos rk n := Nat.lt_of_not_le fun l => by
  have := Tuple.monotone_sort rk (show (Tuple.sort rk).symm n ≤ (Tuple.sort rk).symm s from l); simp at this; omega
theorem reg_node {n d} (e : .node n d = reg df n) : df n = some d := by
  unfold reg at e; cases k : df n <;> rw [k] at e <;> cases e; rfl
theorem reg_atom {n} (e : .atom n = reg df n) : df n = none := by
  unfold reg at e; cases k : df n <;> rw [k] at e <;> first | rfl | cases e
theorem reg_ask {n x} : reg df n ≠ .ask x := by unfold reg; cases df n <;> nofun
theorem act_ask {t v x} (e : act df rk R A t v = .ask x) : N + R.length ≤ t ∧ A v = x := by
  unfold act at e; split at e
  · exact absurd e reg_ask
  · cases q : R[t - N]? <;> rw [q] at e <;> cases e
    exact ⟨by have := List.getElem?_eq_none_iff.1 q; omega, rfl⟩
theorem act_pos (n v) : act df rk R A (pos rk n) v = reg df n := by simp [act, pos]
theorem act_reg {t v x n} (e : act df rk R A t v = x) (k : x = .atom n ∨ ∃ d, x = .node n d) : t = pos rk n ∧ x = reg df n := by
  unfold act at e; split at e
  · obtain rfl : Tuple.sort rk ⟨t, ‹_›⟩ = n := by unfold reg at e; cases q : df (Tuple.sort rk ⟨t, ‹_›⟩) <;> rcases k with rfl | ⟨_, rfl⟩ <;> simp_all
    exact ⟨by simp [pos], e.symm⟩
  · cases q : R[t - N]? <;> rcases k with rfl | ⟨_, rfl⟩ <;> simp_all
theorem act_rel {t v n} : act df rk R A t v = .rel n ↔ N ≤ t ∧ R[t - N]? = some n := by
  unfold act reg; split
  · cases df _ <;> simp <;> omega
  · cases R[t - N]? <;> simp; omega
variable {ω : Om W G a N} {t : Nat}
theorem nd_iff {n d} : Nd (runI (cli df rk R A) ω t) n d ↔ pos rk n < t ∧ df n = some d := by
  simp only [Nd, act_run, cli, lenI]
  exact ⟨fun ⟨i, l, e⟩ => by have := act_reg e (.inr ⟨_, rfl⟩); exact ⟨this.1 ▸ l, reg_node this.2⟩,
    fun ⟨l, e⟩ => ⟨_, l, by simp [act_pos, reg, e]⟩⟩
theorem rg_iff {n} : Rg (runI (cli df rk R A) ω t) n ↔ pos rk n < t := by
  simp only [Rg, nd_iff, act_run, cli, lenI]
  refine ⟨fun h => h.elim (fun ⟨i, l, e⟩ => (act_reg e (.inl rfl)).1 ▸ l) fun ⟨_, l, _⟩ => l, fun l => ?_⟩
  cases q : df n; exact .inl ⟨_, l, by simp [act_pos, reg, q]⟩; exact .inr ⟨_, l, rfl⟩
theorem rl_iff {n} : Rl (runI (cli df rk R A) ω t) n ↔ ∃ i, N + i < t ∧ R[i]? = some n := by
  simp only [Rl, act_run, cli, lenI, act_rel]
  exact ⟨fun ⟨i, l, p, q⟩ => ⟨i - N, by omega, q⟩, fun ⟨i, l, q⟩ => ⟨N + i, l, by omega, by simpa using q⟩⟩
theorem rl_end {n} (l : N + R.length ≤ t) : Rl (runI (cli df rk R A) ω t) n ↔ n ∈ R := by
  rw [rl_iff, List.mem_iff_getElem?]; exact exists_congr fun i => and_iff_right_of_imp fun e => by have := (List.getElem?_eq_some_iff.1 e).1; omega
theorem Dag.ok (D : Dag df rk R val) (ω : Om W G a N) (t) : Ok (runI (cli df rk R A) ω t) (cli df rk R A (runI (cli df rk R A) ω t)) := by
  have pn : ∀ n, pos rk n < N := fun n => Fin.is_lt _
  generalize e : cli df rk R A (runI (cli df rk R A) ω t) = x; rw [cli, lenI] at e
  cases x with
  | atom n => exact fun h => by have := rg_iff.1 h; have := (act_reg e (.inl rfl)).1; omega
  | rel n => exact rg_iff.2 (by have := (act_rel.1 e).1; have := pn n; omega)
  | ask x =>
    have l := (act_ask e).1
    exact fun n d p o => (rl_end l).2 (D.cl n d (nd_iff.1 p).2 fun j s q => (rl_end l).1 (o j s q))
  | node n d =>
    obtain ⟨rfl, q⟩ := act_reg e (.inr ⟨_, rfl⟩); replace q := reg_node q
    have no : ∀ s, ¬Rl (runI (cli df rk R A) ω (pos rk n)) s := fun s h => by obtain ⟨i, l, _⟩ := rl_iff.1 h; have := pn n; omega
    refine ⟨fun h => Nat.lt_irrefl _ (rg_iff.1 h), fun j s k => rg_iff.2 (pos_lt (D.top n d j s q k)), fun o => let ⟨j, s, k⟩ := D.hid n d q; no s (o j s k),
      fun m c p k => ?_⟩
    obtain rfl : c = d := Prod.ext k.1 (funext fun j => by
      have := k.2 j; revert this; cases c.2 j <;> cases d.2 j <;> intro this
      · exact congrArg _ this
      · exact absurd ⟨_, this⟩ (no _)
      · exact absurd ⟨_, this⟩ (no _)
      · exact congrArg _ this)
    have := nd_iff.1 p; cases D.inj _ _ _ q this.2; exact Nat.lt_irrefl _ this.1
theorem vis_eq {df' rk'} (h : ∀ n d, In R d → (df n = some d ↔ df' n = some d)) (ω : Om W G a N) :
    ∀ t, vis (runI (cli df' rk' R A) ω t) = vis (runI (cli df rk R A) ω t)
  | 0 => rfl
  | t + 1 => by
    have ih := vis_eq (rk' := rk') h ω t
    simp only [runI, vis, lenI, ih]; split; rfl
    rename_i l; congr 1; simp only [cli, lenI, ih, act, dif_neg l]
    cases q : R[t - N]? with
    | some => rfl
    | none =>
      have e : N + R.length ≤ t := by simp at q; omega
      have : ∀ x, Plant ω.2 (runI (cli df' rk' R A) ω t) x = Plant ω.2 (runI (cli df rk R A) ω t) x := fun x => funext fun n => by
        have p : ∀ r, pos r n < t := fun r => Nat.lt_of_lt_of_le (Fin.is_lt _) (by omega)
        simp only [Plant, Opn, nd_iff, rl_end e, p, true_and]
        exact propext (exists_congr fun d => and_congr_left fun k => (h n d k.2.1).symm)
      simp only [Option.map_none, Option.getD_none, ansI, this]
theorem Dag.real (D : Dag df rk R val) (ω : Om W G a N) : ∀ t, let s := runR (cli df rk R A) ω t
    s.1.length = t ∧ (∀ n, s.2 n = if pos rk n < t then val ω n else ω.2 n) ∧
    vis s.1 = play A ω.1 ((R.take (t - N)).map (val ω)).reverse (t - (N + R.length))
  | 0 => ⟨rfl, by simp [runR], by simp [runR, vis, play]⟩
  | t + 1 => by
    obtain ⟨l, v, w⟩ := D.real ω t; have pn : ∀ n, pos rk n < N := fun n => Fin.is_lt _
    have pi : ∀ {m n}, pos rk m = pos rk n → m = n := fun e => (Tuple.sort rk).symm.injective (Fin.ext e)
    have hi : N ≤ t → ∀ n, (runR (cli df rk R A) ω t).2 n = if pos rk n < t + 1 then val ω n else ω.2 n := fun k n => by
      have := pn n; rw [v, if_pos (by omega), if_pos (by omega)]
    have lo : ∀ {n p}, t = pos rk n → vis (p :: (runR (cli df rk R A) ω t).1) = play A ω.1 ((R.take (t + 1 - N)).map (val ω)).reverse (t + 1 - (N + R.length)) :=
      fun {n p} e => by have := pn n; rw [vis, l, if_pos (by omega), show t + 1 - N = 0 by omega, show t + 1 - (N + R.length) = 0 by omega]; rfl
    simp only [runR]; generalize e : cli df rk R A _ = x; rw [cli, l] at e
    cases x with
    | atom n =>
      obtain ⟨p, q⟩ := act_reg e (.inl rfl); replace q := reg_atom q
      refine ⟨by simp [l], fun m => ?_, lo p⟩
      by_cases c : m = n
      · rw [c, v, D.val, q]; simp
      · have : pos rk m ≠ t := fun z => c (pi (z.trans p)); rw [v]; congr 1; simp; omega
    | node n d =>
      obtain ⟨p, q⟩ := act_reg e (.inr ⟨_, rfl⟩); replace q := reg_node q
      refine ⟨by simp [l], fun m => ?_, lo p⟩
      by_cases c : m = n
      · rw [c, if_pos (by omega), D.val, q]; simp only [Function.update_self, Option.map_some, Option.getD_some, pt]
        refine congrArg (fun f => ω.1 (d.1, f)) (funext fun j => ?_)
        cases k : d.2 j; rfl; exact (v _).trans (if_pos (p ▸ pos_lt (D.top n d j _ q k)))
      · have : pos rk m ≠ t := fun z => c (pi (z.trans p)); dsimp only; rw [Function.update_of_ne c, v]; congr 1; simp; omega
    | rel n =>
      obtain ⟨p, q⟩ := act_rel.1 e; have b := (List.getElem?_eq_some_iff.1 q).1; have := pn n
      refine ⟨by simp [l], hi p, ?_⟩
      rw [vis, l, if_neg (by omega), w, v, if_pos (by omega), show t + 1 - N = t - N + 1 by omega, List.take_add_one, q,
        show t + 1 - (N + R.length) = 0 by omega, show t - (N + R.length) = 0 by omega]; simp [play]
    | ask x =>
      obtain ⟨q, rfl⟩ := act_ask e
      refine ⟨by simp [l], hi (by omega), ?_⟩
      rw [vis, l, if_neg (by omega), w, show t + 1 - (N + R.length) = t - (N + R.length) + 1 by omega, List.take_of_length_le (show R.length ≤ t - N by omega),
        List.take_of_length_le (show R.length ≤ t + 1 - N by omega)]; rfl
variable [Fintype W] [Fintype G]
theorem dag_lr {df' rk' val'} (D : Dag df rk R val) (D' : Dag df' rk' R val') (h : ∀ n d, In R d → (df n = some d ↔ df' n = some d)) (A : List W → Pt W G a) (k : Nat)
    (U : List W → Prop) : #{ω : Om W G a N | U (play A ω.1 (R.map (val ω)).reverse k)} * Fintype.card W ≤ #{ω : Om W G a N | U (play A ω.1 (R.map (val' ω)).reverse k)} * Fintype.card W +
      2 * (((N + R.length + k) * a * N + N * N) * Fintype.card (Om W G a N)) := by
  have := left_right (D.ok (A := A)) (D'.ok (A := A)) (N + R.length + k) vis vis (fun _ => 1) (fun ω => vis_eq h ω _) U
  simp only [(D.real _ _).2.2, (D'.real _ _).2.2, Nat.add_sub_cancel_left, List.take_of_length_le (show R.length ≤ N + R.length + k - N by omega)] at this
  convert this
#print axioms dag_lr
end LedgerRules.Priv.GapFileSlot
