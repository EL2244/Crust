import Refine.Flat.Proof.Model.Rounds
import Refine.Flat.Proof.Held
/-! # The product trees -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Tape
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Flat (cat join layersDown layerSteps bottomWith bottomStepsWith OnBits)

section Order
variable {σ L A B : Type} [Field L] (T : Tape σ L)
/-- A test may wait for the step after it. -/
theorem need_comm (p : Prop) (a : Soft σ A) (k : A → Soft σ B) :
    (Soft.need p >>= fun _ => a >>= k) = a >>= fun x => Soft.need p >>= fun _ => k x := by
  by_cases h : p
  · simp only [Soft.need_pos h, pure_bind]
  · funext s
    rw [Soft.need_bind, if_neg h]
    exact (Refuses.right (fun _ s => by rw [Soft.need_bind, if_neg h]) s).symm
theorem many_one [Zero A] (a : Soft σ A) : many a 1 = a >>= fun x => pure (Function.update (0 : ℕ → A) 0 x) := by
  simp only [many, pure_bind]
/-- The layers, each under the map that was drawn before it. -/
def denseOn (nr : ℕ) (k : L × (ℕ → L) → (L → L) → Soft σ A) : List ℕ → ℕ → L × (ℕ → L) → (L → L) → Soft σ A
  | [], _, st, f => k st f
  | a :: ls, np, st, f => do
    let o ← along (T.eqRound (2 ^ a)) (layerCoords nr np) (f st.1, st.2)
    let v ← T.readWholes (2 ^ a)
    let y ← many T.drawE a
    let f' ← T.drawMap
    Soft.need (f (∏ j ∈ range (2 ^ a), v j) = o.1)
    denseOn nr k ls (np + a) (ext a v y, shiftIn nr a o.2 y) f'
theorem dense_on (nr : ℕ) (k : L × (ℕ → L) → (L → L) → Soft σ A) : ∀ (ls : List ℕ) (np : ℕ) (st : L × (ℕ → L)),
    (T.dense nr ls np st >>= fun o => T.drawMap >>= k o) = T.drawMap >>= denseOn T nr k ls np st
  | [], _, _ => by simp only [Tape.dense, pure_bind, denseOn]
  | a :: ls, np, st => by
    simp only [Tape.dense, Tape.layer, bind_assoc, pure_bind, dense_on nr k ls, need_comm, denseOn]
end Order

theorem up_eqv (n : ℕ) (p : ℕ → E2) (j : ℕ) : up (eqv n p j) = eqv n (ups p) j := map_eqv up n p j
theorem up_eqPt (n : ℕ) (p q : ℕ → E2) : up (eqPt n p q) = eqPt n (ups p) (ups q) := map_eqPt up n p q
theorem join_eq (a : ℕ) (v : ℕ → E4) (y : ℕ → E2) : join a v y = ext a v (ups y) := by
  simp only [join, ext, up_eq, up_eqv]
theorem ups_cat (a : ℕ) (p q : ℕ → E2) : ups (cat a p q) = cat a (ups p) (ups q) :=
  funext fun k => by simp only [ups, cat, apply_ite up]
theorem ups_drop (a : ℕ) (p : ℕ → E2) : ups (drop a p) = drop a (ups p) := rfl
theorem ups_shiftIn (nr a : ℕ) (p y : ℕ → E2) : ups (shiftIn nr a p y) = shiftIn nr a (ups p) (ups y) :=
  funext fun k => by simp only [ups, shiftIn, apply_ite up]
theorem length_layerCoords {nr : ℕ} (h : 3 ≤ nr) (np : ℕ) : (layerCoords nr np).length = nr + np := by
  simp [layerCoords]; omega

variable {g : Cell Srt → Val} {A A' B : Type} {c : Rest A B} {P Q : Tx → Prop} {R : A' → B → Prop} {ss : List Step}

theorem tr_dense {nr : ℕ} (h3 : 3 ≤ nr) {k : E4 × (ℕ → E4) → (E4 → E4) → Soft Tx A'} {q : E4 × E2 × (ℕ → E2) → Prot A}
    (h : ∀ o, Tr g Any Q R (k (o.1, ups o.2.2) (upLam o.2.1)) (c.after (q o) ss)) :
    ∀ (ls : List ℕ) (np : ℕ) (st : E4 × E2 × (ℕ → E2)), (∀ a ∈ ls, 1 ≤ a ∧ a ≤ 2) →
    Tr g Any Q R (denseOn (tapeOne g) nr k ls np (st.1, ups st.2.2) (upLam st.2.1))
      (c.after ((layersDown nr ls np st).bind q) (layerSteps nr ls np ++ ss))
  | [], _, st, _ => h st
  | a :: ls, np, st, ha => by
    have h1 := ha a List.mem_cons_self
    simp only [denseOn, layersDown, layerSteps, prot_assoc, send_bind, draw_bind, check_bind, List.append_assoc,
      List.cons_append, List.nil_append]
    refine tr_along (forms_eq Nat.one_le_two_pow) (fun o => ?_) _ (length_layerCoords h3 np) (lam st.2.1 st.1, st.2.2)
    refine tr_send (tr_wholes Nat.one_le_two_pow) fun x v e => tr_drawMapped h1.1 (by omega) fun y => ?_
    subst e
    refine tr_check (by rw [prod_point v fun _ z => z]; exact up_inj) fun _ => ?_
    exact (tr_dense h3 h ls _ _ fun b hb => ha b (List.mem_cons_of_mem _ hb)).any.left (by rw [join_eq, ups_shiftIn])

/-- The claim on bits of the listing is that of the model. -/
def SameBits (o : BotOut E4) (b : OnBits) : Prop :=
  o.row = ups b.1 ∧ o.word = ups b.2.1 ∧ o.bit = ups b.2.2.1 ∧ o.value = up b.2.2.2

theorem range_one (n : ℕ) : List.range (n + 1) = 0 :: List.range' 1 n := by rw [List.range_eq_range', List.range'_succ]

theorem tr_bottom {nr w : ℕ} {tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits} {q : OnBits → Prot A}
    {k : BotOut E4 → E4 × (ℕ → E4) → Soft Tx A'} {ts : List Step}
    (h : ∀ o b v p, SameBits o b → Tr g Fr Q R (many (tapeOne g).drawE 2 >>= fun y => k o (ext 2 (point v) y, cat 2 y (ups p)))
      (c.after ((tail v p (ret b)).bind q) (ts ++ ss))) :
    ∃ on : E4 × (ℕ → E4) → (E4 → E4) → Soft Tx A',
      (∀ st, ((tapeOne g).bot nr w st >>= fun o => (tapeOne g).leafRounds (w + 4) o >>= k o) = (tapeOne g).drawMap >>= on st) ∧
      ∀ st : E4 × E2 × (ℕ → E2), Tr g Any Q R (on (st.1, ups st.2.2) (upLam st.2.1))
        (c.after ((bottomWith nr w tail st).bind q) (bottomStepsWith nr w ts ++ ss)) := by
  refine ⟨_, fun st => by rw [Tape.bot, bind_assoc], fun st => ?_⟩
  simp only [bottomWith, bottomStepsWith, plains, plainRounds, leafRounds, layerEnd2, prot_assoc, send_bind, draw_bind,
    check_bind, ret_bind, bind_assoc, pure_bind, List.append_assoc, List.cons_append, List.nil_append]
  refine (tr_along forms_plain (fun o => ?_) _ List.length_range (lam st.2.1 (st.1 + 1), fun _ => 0)).left
    (by rw [show ups (fun _ => 0) = 0 from ups_zero]; rfl)
  rw [Rest.after_send, recv_pair, recv_pair]
  nth_rewrite 1 [range_one (nr + w + 3)]
  simp only [along, eqDiff, bind_assoc, pure_bind]
  refine tr_whole.bind fun tb d₁ e₁ => tr_readE.bind fun _ d₂ e₂ => ?_
  rw [need_comm]
  refine tr_two.bind fun m d₃ e₃ => ?_
  subst e₁ e₂
  refine tr_check up_inj fun _ => tr_drawOne fun y₀ => ?_
  refine (tr_along forms_diff (fun a => ?_) _ List.length_range' _).any.left (by
    congr 2
    refine Prod.ext ?_ ?_
    · simp only [e₃.1, e₃.2, ups, map_add, map_mul, map_prod, map_one, apply_ite up]
    · simp only [ups_update]
      congr 1
      funext i
      simp only [ups, apply_ite up])
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    many_one, bind_assoc, pure_bind, Function.update_self]
  refine tr_send tr_two fun v m' e => tr_drawOne fun y => ?_
  refine tr_check (by rw [e.1, e.2, ← map_mul]; exact up_inj) fun _ => ?_
  refine (tr_along forms_diff (fun b => ?_) _ List.length_range _).any.left (by
    simp only [e.1, e.2, map_add, map_mul]; rfl)
  refine tr_send (tr_reads (by norm_num)) fun _ x e => ?_
  subst e
  refine tr_check (by
    rw [← up_inj]
    simp only [ups, point, map_add, map_mul, map_one]
    rfl) fun _ => ?_
  simp only [need_comm _ (tapeOne g).drawMap]
  refine tr_drawMapped (by norm_num) (by norm_num) fun ν => ?_
  have pole (k : ℕ) : 1 + drop nr (ups st.2.2) k + cat 4 (fun k => if k < 3 then ups o.2 (w + 5 + k) else ups o.2 4)
      (fun k => ups o.2 (5 + k)) k = up (1 + drop nr st.2.2 k + cat 4 (fun k => if k < 3 then o.2 (w + 5 + k) else o.2 4)
      (fun k => o.2 (5 + k)) k) := by simp only [ups, drop, cat, map_add, map_one, apply_ite up]
  refine tr_check (by simp only [pole, ne_eq, map_eq_zero]) fun _ => ?_
  refine (tr_along (forms_eq (by norm_num)) (fun s => ?_) _ List.length_range _).any.left (by
    congr 2
    refine Prod.ext ?_ ?_
    · simp only [pole, upLam, up_eq, map_prod]
    · funext k
      simp only [pole]
      simp only [ups, drop, cat, map_div₀, map_mul, apply_ite up])
  refine tr_send (tr_wholes (by norm_num)) fun _ hv e => ?_
  subst e
  refine tr_check (by rw [prod_point hv fun b z => 1 + ups o.2 b * z]; exact up_inj) fun _ => h _ _ _ _ ⟨?_, ?_, ?_, ?_⟩
  · funext t; simp only [ups, apply_ite up]
  · funext t; simp only [ups, apply_ite up]
  · rw [ups_cat]; rfl
  · have := sum_point x fun b z => eqv 2 (ups (point ν.1)) b * up z
    simp only [map_sum, map_mul, up_eqv, ← this]
    rfl

end Refine.Flat
