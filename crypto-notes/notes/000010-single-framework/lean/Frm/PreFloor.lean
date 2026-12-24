import Frm.StdGuardPreTop
import Frm.PreAvg
import Frm.StdKeyAny
import Frm.MacFree
/-! What the condition for presignatures and the budget on the adversary's calls do not admit. -/
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY}

/-- **With a public part, the output fixes the opened values.** Two states with one public key, one public part and one law of
fin, on which the program opens different lists on some table, force ε ≥ 1/2 for every simulator. -/
theorem FinSimOn.floor {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {V : X → In → Prop} {mk : List Pt → Pp → Pb}
    {d : Nat} {sim : Nat → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat} (h : FinSimOn Γ F V mk d uY sim ε)
    {k k' x x' : X} {p : Pp} {g : Nat} {W : List Pt} {m : In} {τ : Table HX HY} {l l' : List O}
    (hk : F.gen.Supp k) (hk' : F.gen.Supp k') (hx : (F.pre (F.leaf g k)).Supp (p, x)) (hx' : (F.pre (F.leaf g k')).Supp (p, x'))
    (v : V k m) (v' : V k' m) (pk : F.pub k = F.pub k')
    (fin : Eqv ((F.fin k p x m).run (lazy uY) τ) ((F.fin k' p x' m).run (lazy uY) τ))
    (t : ev τ (trace Γ g [F.pub k, mk W p] m (two k x) d []) = some l)
    (t' : ev τ (trace Γ g [F.pub k', mk W p] m (two k' x') d []) = some l') (ne : l ≠ l') : 1 / 2 ≤ ε := by
  have a := h k (p, x) g W m τ hk hx v _ (test_ind fun r => decide (r.1 = l))
  have b := h k' (p, x') g W m τ hk' hx' v' _ (test_ind fun r => decide (r.1 = l'))
  rw [run_ev t] at a
  rw [run_ev t', E_run_bind, ← fin, ← E_run_bind, ← pk] at b
  have c := E_test_le_one (((F.fin k p x m).bind (sim g [F.pub k, mk W p] m)).run (lazy uY) τ)
    (g := fun r => ind (decide (r.1 = l)) + ind (decide (r.1 = l'))) fun r => by
      by_cases e : r.1 = l
      · have e' : ¬ r.1 = l' := fun e' => ne (e.symm.trans e')
        simp [e, e', ne]
      · by_cases e' : r.1 = l' <;> simp [e, e', ne, ne.symm]
  rw [E_add] at c
  simp only [decide_true, ind_true] at a b
  grind

/-- Every scheme has such a split: the law of the public part, and the law of the state given the public part. -/
theorem split_given (F : Two X Pb Pp In Out HX HY) :
    Split F (fun k => (F.pre k).map (·.1)) fun k p => (given (F.pre k) (·.1) p).map (·.2) where
  law k G := by
    rw [given_law _ (·.1), E_map]
    exact E_congr _ fun z => (E_congr_supp fun y h => by rw [← given_supp h]).trans (E_map _ _ _).symm
  mass k p h := by
    obtain ⟨z, hz, rfl⟩ := supp_map h
    have w : weight (F.pre k) (·.1) z.1 ≠ 0 := fun e => by
      have := eq_zero_of_E_le_zero (F.pre k) (f := fun y => if y.1 = z.1 then 1 else 0) (fun y => by split <;> decide) (le_of_eq' e) z hz
      simp at this
    refine (E_map _ _ _).trans ((given_E _ _ _ _).trans ((E_mul_right _ _ _).trans ?_))
    rw [Rat.mul_one]; exact Rat.mul_inv_cancel _ w

/-- The program opens the mask in its record, or 0 if the input equals the key. -/
def maskPrg : Prg Nat Nat Nat Nat Nat Nat Nat Nat :=
  ⟨true, fun a => [0, a + 1], fun _ _ => none,
    fun a _ m vs => .ret (if vs = [] then some fun v => if m = v 0 then 0 else v (a + 1) else none), 0⟩
/-- The key is 5, the public part is constant, the state is a uniform bit, and the output is 0. -/
def maskTwo : Two Nat Nat Nat Nat Nat Nat Nat :=
  { gen := .pure 5, pub := fun _ => 0, pre := fun _ => unif [(0, 0), (0, 1)], fin := fun _ _ _ _ => .ret 0 }

/-- **A hidden mask**: error 0 over the draw of the state, error 0 state by state on the input 5, and error at least 1/2
state by state on all inputs. -/
theorem mask_floor : Shape maskPrg 1 ∧
    (Split maskTwo (fun _ => .pure 0) (fun _ _ => unif [0, 1]) ∧ FinAvg maskPrg maskTwo (fun _ => .pure 0) (fun _ _ => unif [0, 1])
      (fun _ p => p) 1 [7] (fun _ _ m _ => .coin (unif [0, 1]) fun w => .ret [if m = 5 then 0 else w]) 0) ∧
    FinSimOn maskPrg maskTwo (fun k m => m = k) (fun _ p => p) 1 [7] (fun _ _ _ _ => .ret [0]) 0 ∧
    ∀ sim ε, FinSim maskPrg maskTwo (fun _ p => p) 1 [7] sim ε → 1 / 2 ≤ ε := by
  have s : (Dist.pure 5).Supp 5 := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have s' : ∀ z ∈ [(0, 0), (0, 1)], (unif [(0, 0), (0, 1)]).Supp z := fun z h =>
    ⟨_, List.mem_map.2 ⟨z, h, rfl⟩, Rat.inv_pos.2 (by decide)⟩
  refine ⟨⟨rfl, fun _ => rfl, fun a p m vs l => ?_, fun a p m vs φ e v v' h => ?_⟩, ⟨⟨fun k G => ?_, fun _ _ _ => mass_unif nofun⟩, fun k p j W m τ h _ G _ => ?_⟩,
    fun k z j W m τ h _ v G _ => ?_, fun sim ε h => ?_⟩
  · cases vs with
    | nil => cases l
    | cons => rfl
  · cases vs with
    | nil => cases e; simp only [h 0 (by simp [maskPrg]), h (a + 1) (by simp [maskPrg])]
    | cons => cases e
  · simp [maskTwo, E_unif]
  · cases supp_pure h
    simp only [trace, maskPrg, maskTwo, hbind, two, HP.prog, Prog.bind, E_bind, E_ret, E_coin, if_true, List.nil_append, Rat.add_zero]
    rw [E_const, mass_unif (by simp), Rat.one_mul]; exact Rat.le_refl
  · cases supp_pure h; cases v
    simp [trace, maskPrg, maskTwo, hbind, two, HP.prog, Prog.bind, Prog.run]
  · have t : ∀ x, ev [] (trace maskPrg 0 [maskTwo.pub 5, 0] 6 (two 5 x) 1 []) = some [x] := fun x => by
      simp [trace, maskPrg, hbind, two, ev]
    have f : FinSimOn maskPrg maskTwo (fun _ _ => True) (fun _ p => p) 1 [7] sim ε := fun k z g W m τ a b _ => h k z g W m τ a b
    have a : (maskTwo.pre (maskTwo.leaf 0 5)).Supp (0, 0) := s' _ (by simp)
    have b : (maskTwo.pre (maskTwo.leaf 0 5)).Supp (0, 1) := s' _ (by simp)
    have e : Eqv ((maskTwo.fin 5 0 0 6).run (lazy [7]) []) ((maskTwo.fin 5 0 1 6).run (lazy [7]) []) := by
      simp only [maskTwo]; exact Eqv.refl _
    exact f.floor (W := []) s s a b trivial trivial rfl e (t 0) (t 1) (by decide)
/-- **The average does not hide the key**: with the keys 5 and 6, one public key and a fixed state, the error is at least 1/2. -/
theorem avg_floor (sim ε) (h : FinAvg maskPrg { maskTwo with gen := unif [5, 6], pre := fun _ => .pure (0, 1) } (fun _ => .pure 0)
    (fun _ _ => .pure 1) (fun _ p => p) 1 [7] sim ε) : 1 / 2 ≤ ε := by
  have s : ∀ z ∈ [5, 6], (unif [5, 6]).Supp z := fun z h => ⟨_, List.mem_map.2 ⟨z, h, rfl⟩, Rat.inv_pos.2 (by decide)⟩
  have p : ∀ {β : Type} (b : β), (Dist.pure b).Supp b := fun _ => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have f : FinSimOn maskPrg { maskTwo with gen := unif [5, 6], pre := fun _ => .pure (0, 1) } (fun _ _ => True) (fun _ p => p) 1 [7]
      sim ε := fun k z g W m τ a b _ G hG => by
    cases supp_pure b
    have := h k 0 g W m τ a (p _) G hG
    rwa [E_bind, E_bind, E_pure, E_pure] at this
  exact f.floor (W := []) (g := 0) (m := 5) (τ := []) (l := [0]) (l' := [1]) (s 5 (by simp)) (s 6 (by simp)) (p _) (p _) trivial trivial
    rfl (Eqv.refl _) (by simp [trace, maskPrg, hbind, two, ev]) (by simp [trace, maskPrg, hbind, two, ev]) (by decide)
end Frm.Pre

namespace Comp
open Skel Skel.Prog Skel.Dist
/-- It counts honest calls, and tells the adversary whether there were more than n. -/
@[reducible] def worn (n : Option Nat) : Res Unit Unit Unit Bool :=
  ⟨Nat, .pure 0, fun s _ => .pure ((), s + 1), fun s _ => .pure (n.any (· < s), s)⟩
def wear : Nat → Prog (Unit ⊕ Unit) (Unit ⊕ Bool) Bool
  | 0 => .ask (.inr ()) fun a => .ret (a.elim (fun _ => false) id)
  | n + 1 => .ask (.inl ()) fun _ => wear n
/-- **LeB puts no bound on honest calls**: two resources that agree for n honest calls are told apart with one call of the adversary. -/
theorem leB_honest (n : Nat) {δ : Rat} (hδ : δ < 1) :
    (∀ (α : Type) (T : Prog (Unit ⊕ Unit) (Unit ⊕ Bool) α), Budget (Sum.elim (fun _ => 1) fun _ => 0) T n →
      Close 0 (T.out (worn (some n)).sys) (T.out (worn none).sys)) ∧ ¬ LeB (fun _ => 1) 1 δ (worn (some n)) (worn none) := by
  have hon : ∀ o (s : Nat) G, ((worn o).sys.step s (.inl ())).E G = G (.inl (), s + 1) := fun _ _ _ => (E_map _ _ _).trans (E_pure _ _)
  have adv : ∀ o (s : Nat) G, ((worn o).sys.step s (.inr ())).E G = G (.inr (o.any (· < s)), s) :=
    fun _ _ _ => (E_map _ _ _).trans (E_pure _ _)
  have out : ∀ {α : Type} o (T : Prog (Unit ⊕ Unit) (Unit ⊕ Bool) α) g, (T.out (worn o).sys).E g =
    (T.run (worn o).sys.step (0 : Nat)).E fun r => g r.1 := fun _ _ _ => (E_out _ _ _).trans (E_pure _ _)
  refine ⟨fun α T b g _ => ?_, fun h => ?_⟩
  · have : ∀ (m s : Nat), s + m ≤ n → Budget (Sum.elim (fun _ => 1) fun _ => 0) T m →
        (T.run (worn (some n)).sys.step s).E (fun r => g r.1) = (T.run (worn none).sys.step s).E fun r => g r.1 := by
      clear b
      induction T with
      | ret x => intros; rw [E_ret, E_ret]
      | coin d k ih => intro m s h b; rw [E_coin, E_coin]; exact E_congr_supp fun x hx => ih x m s h (b x hx)
      | ask q k ih =>
        intro m s h b
        rw [E_ask, E_ask]
        rcases q with _ | _
        · have : 1 ≤ m := b.1
          rw [hon, hon]; exact ih _ (m - 1) (s + 1) (by omega) (b.2 _)
        · rw [adv, adv, show (some n).any (· < s) = false by simp; omega]; exact ih _ m s h (b.2 _)
    rw [out, out, this n 0 (by omega) b, Rat.add_zero]; exact Rat.le_refl
  · have b : ∀ j, Budget (advCost Unit fun _ => 1) (wear j) 1 := fun j => by
      induction j with
      | zero => exact ⟨Nat.le_refl _, fun _ => trivial⟩
      | succ j ih => exact ⟨Nat.zero_le _, fun _ => ih⟩
    have r : ∀ o j (s : Nat), ((wear j).run (worn o).sys.step s).E (fun r => ind r.1) = ind (o.any (· < s + j)) := fun o j => by
      induction j with
      | zero => intro s; rw [wear, E_ask, adv, E_ret]; rfl
      | succ j ih => intro s; rw [wear, E_ask, hon]; exact (ih _).trans (by rw [Nat.add_assoc, Nat.add_comm 1])
    have := h _ _ (b (n + 1)) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
    rw [out, out, r, r] at this
    simp [ind] at this; grind
end Comp
