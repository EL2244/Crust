import Aggregate.Flat.Proof.Bottom
import Aggregate.Registered.Statement.Trees
open Aggregate.Iop

/-! # Registered flat form: the rounds of the product trees -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
export Aggregate.Bottom (bind_iff bottom_iff any_draw ext_cat prod_mdeg wSum_prod leafQ leafQ_mdeg eqv_merge split_sum chance_table follows_over els_onto two_onto follows_end follows_layers follows_bottom)
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open Aggregate.Flat (cat)
variable {E : Type} [Field E] [Fintype E] [CharP E 2] {κ : ℚ} {ε : ENNReal}

theorem headed_iff {A S : Type} {k : ℕ} {ks : List ℕ} {ok : A → Prop} {c : A → E} {p : ℕ → E}
    {next : A → E × (ℕ → E) → Prot S} {R : S → Prop} : Doomed ε R (headed k ks ok c p next) ↔
      ∀ a, ok a → Doomed ε R ((overCoords (eqRound 4) (k :: ks) (c a, p)).bind (next a)) :=
  ⟨fun h a ha m => doomed_check.1 (h (a, m)) ha, fun h m => doomed_check.2 fun ha => h m.1 ha m.2⟩

/-! ## The rounds on the leaves -/

theorem wSum_leaf {w : ℕ} (H : ℕ → E) {o : BotOut E} (h : Apart w o) :
    (merged w o).1 = wSum wtEq (leafQ w H o.rb) (List.range (w + 4)) (merged w o).2 ↔ o.TableHolds w H := by
  rw [show wSum wtEq _ _ (merged w o).2 = _ from Bottom.wSum_leaf H o.rb h]
  exact (div_left_inj' (prod_ne_zero_iff.2 fun k hk => h k (mem_range.1 hk))).trans eq_comm
theorem leafQ_four (w : ℕ) (H rb p : ℕ → E) : leafQ w H rb p =
    ∏ b : Fin 4, (1 + rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) p x * H (4 * x + b)) :=
  (Fin.prod_univ_eq_prod_range (fun b => 1 + rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) p x * H (4 * x + b)) 4).symm

theorem leaves_sound {w : ℕ} {H : ℕ → E} {o : BotOut E} (hκ : 4 / (Fintype.card E : ℚ) ≤ κ) (hp : Apart w o)
    (h : ¬ o.TableHolds w H) {S : Type} {R : S → Prop} {k : E × (ℕ → E) → Prot S}
    (hk : ∀ v, v.1 ≠ ext (w + 6) H v.2 → Doomed (ENNReal.ofReal κ) R (k v)) :
    Doomed (ENNReal.ofReal κ) R ((overCoords (eqRound 4) (List.range (w + 4)) (merged w o)).bind fun s => (four o s).bind k) := by
  refine Doomed.bind (fun s hs => Doomed.bind (p := four o s) hk ?_)
    (over_sound (eq_sound 4) (leafQ_mdeg w H o.rb) (by exact_mod_cast hκ) List.nodup_range _ fun e => h ((wSum_leaf H hp).1 e))
  intro v
  refine doomed_check.2 fun hc => ?_
  have hv : v ≠ fun b : Fin 4 => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * H (4 * x + b) :=
    fun e => hs (by rw [← hc, e, leafQ_four])
  exact doomed_draw_of _ ((chance_join_four hv).trans (div_card_le (by norm_num) hκ)) fun y hy e => hy (e.trans (ext_cat ..))

theorem slim0 : (0 : ℚ) ≤ 1 / 2 ^ 27 := by norm_num
theorem slim1 : (1 / 2 ^ 27 : ℚ) < 1 := by norm_num
theorem slim_lt {k Q : ℕ} (h : k < Q) (hk : k ≤ 3) : (1 / 2 ^ 27 : ℚ) < 1 - k / Q := by
  have : (k : ℚ) + 1 ≤ Q := by exact_mod_cast h
  have k3 : (k : ℚ) ≤ 3 := by exact_mod_cast hk
  have k0 : (0 : ℚ) ≤ k := by positivity
  rw [lt_sub_comm, div_lt_iff₀ (by linarith)]
  nlinarith
theorem slim_pass {g : ℕ} (h : g ≤ 26) : (1 / 2 ^ 27 : ℚ) < Iop.pass g := by
  rw [Iop.pass, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  interval_cases g <;> norm_num [eighths]

theorem leaves_live {w : ℕ} {H : ℕ → E} {o : BotOut E} (hp : Apart w o) (h : o.TableHolds w H) {S : Type} {R : S → Prop}
    {k : E × (ℕ → E) → Prot S} (hk : ∀ v, v.1 = ext (w + 6) H v.2 → ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R (k v)) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R
      ((overCoords (eqRound 4) (List.range (w + 4)) (merged w o)).bind fun s => (four o s).bind k) :=
  nd_bind (fun s hs => nd_bind (p := four o s) hk (nd_send (fun b : Fin 4 => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * H (4 * x + b))
    (nd_check (by rw [hs, leafQ_four]) (nd_draw Set.univ (by norm_num) (by rw [chance_univ]; norm_num) fun _ _ hn =>
      doomed_ret.1 hn (ext_cat ..).symm))))
    (over_live' (eq_live 4) (leafQ_mdeg w H o.rb) slim0 slim1 List.nodup_range _ ((wSum_leaf H hp).2 h))

/-! ## Two tables that differ still differ at the point that a tree leaves -/

theorem over_apart {d : ℕ} {f : (ℕ → E) → E} (hf : MDeg 1 f) (hκ : 1 / (Fintype.card E : ℚ) ≤ κ) :
    ∀ {ks : List ℕ}, ks.Nodup → ∀ (st : E × (ℕ → E)) (q : ℕ → E), (∀ k ∉ ks, q k = st.2 k) → f q ≠ 0 →
      Doomed (ENNReal.ofReal κ) (fun o => f o.2 = 0) (overCoords (eqRound d) ks st)
  | [], _, st, q, h, hq => by obtain rfl : q = st.2 := funext fun k => h k (by simp); exact hq
  | k :: ks, hn, st, q, h, hq => fun m =>
    doomed_draw_of {y | f (Function.update q k y) = 0} (((hf q k).chance_eq (Deg.const 1 0) fun e =>
      hq (by simpa using e (q k))).trans (by exact_mod_cast hκ)) fun y hy =>
      over_apart hf hκ (List.nodup_cons.1 hn).2 _ (Function.update q k y) (fun j hj => by
        by_cases e : j = k
        · simp [e]
        · simp [Function.update_of_ne e, h j (by simp [e, hj])]) hy

theorem layersFrom_append (nr : ℕ) : ∀ (a b : List ℕ) (np : ℕ) (st : E × (ℕ → E)) {R : E × (ℕ → E) → Prop},
    (∀ s, Doomed ε R (layersFrom nr b (np + a.sum) s)) → Doomed ε R (layersFrom nr (a ++ b) np st)
  | [], _, _, st, _, h => h st
  | a :: as, b, np, _, _, h => all_bind _ fun s => layersFrom_append nr as b (np + a) s (by
      simpa only [List.sum_cons, add_assoc] using h)

theorem dense_apart {nr h : ℕ} (h3 : 3 ≤ nr) (hκ : 2 / (Fintype.card E : ℚ) ≤ κ) {T T' : ℕ → ℕ → E} {i p : ℕ}
    (hi : i < 2 ^ nr) (hp : p < 2 ^ (h + 2)) (hne : T i p ≠ T' i p) (st : E × (ℕ → E)) :
    Doomed (ENNReal.ofReal κ) (fun o => ext2 nr (h + 2) T o.2 = ext2 nr (h + 2) T' o.2) (dense nr 0 (h + 2) st) := by
  have e : layers (h + 2) = layers h ++ [2] := by
    unfold layers
    rw [Nat.add_mod_right, show (h + 2) / 2 = h / 2 + 1 by omega, List.replicate_succ', List.append_assoc]
  rw [dense, e]
  refine layersFrom_append nr _ _ _ _ fun s => ?_
  rw [layers_sum, zero_add]
  let f (q : ℕ → E) := ext2 nr h (child 2 T (p % 4)) q + ext2 nr h (child 2 T' (p % 4)) q
  have lt : 2 ^ nr * (p / 4) + i < 2 ^ (nr + h) := by
    have : p / 4 + 1 ≤ 2 ^ h := by rw [pow_add] at hp; omega
    calc _ < 2 ^ nr * (p / 4 + 1) := by rw [mul_add]; omega
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ this
  have val : ∀ T : ℕ → ℕ → E, ext2 nr h (child 2 T (p % 4))
      (fun k => if k < nr + h then bitsOf (2 ^ nr * (p / 4) + i) k else s.2 k) = T i p := fun T => by
    rw [ext2_eq, sum_eqv_of_bits lt fun k hk => if_pos hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero, child, show 2 ^ 2 * (p / 4) + p % 4 = p by omega]
  have apart := over_apart (d := 2 ^ 2) (f := f) ((mdeg_of_aff (aff_ext2 nr h _)).add (mdeg_of_aff (aff_ext2 nr h _)))
    (div_card_le (by norm_num) hκ) (layerCoords_nodup h3 h) s
    (fun k => if k < nr + h then bitsOf (2 ^ nr * (p / 4) + i) k else s.2 k)
    (fun k hk => if_neg fun c => hk ((layerCoords_perm h3 h).mem_iff.2 (List.mem_range.2 c)))
    (fun z => hne (by simp only [f, val] at z; exact CharTwo.add_eq_zero.1 z))
  rw [layersFrom]
  refine Doomed.bind (R := fun o => ext2 nr (h + 2) T o.2 = ext2 nr (h + 2) T' o.2) (fun _ h => doomed_ret.2 h) ?_
  rw [layer]
  refine Doomed.bind (fun o ho => ?_) apart
  rw [if_neg (by norm_num)]
  have ne : (fun j : Fin 4 => ext2 nr h (child 2 T j) o.2) ≠ fun j : Fin 4 => ext2 nr h (child 2 T' j) o.2 :=
    fun e => ho (CharTwo.add_eq_zero.2 (congrFun e ⟨p % 4, by omega⟩))
  refine Doomed.map (R := fun e => ∑ j : Fin 4, eqv 2 (point e.2) j * ext2 nr h (child 2 T j) o.2 =
    ∑ j : Fin 4, eqv 2 (point e.2) j * ext2 nr h (child 2 T' j) o.2) (fun v => ?_)
    fun e he => by rw [← join_four, ← join_four]; exact he
  exact doomed_draw_of _ ((chance_join_four ne).trans hκ) fun y hy => doomed_check.2 fun _ => doomed_ret.2 hy

end Aggregate.Registered
