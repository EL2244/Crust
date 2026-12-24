import Refine.Flat.Proof.Model.Link
/-! # The zerocheck -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Tape
open Aggregate.Iop.Fields (K E2 E4 lam U)
open Aggregate.Flat (cat Digested Pub tested tested_msg tested_draw)

/-- A claim of a link, embedded. -/
def upLink (l : Link E2) : Link E4 := ⟨ups l.pl, fun b i => up (l.wt b i), up l.val⟩
theorem up_linkWeight (l : Link E2) (p : ℕ → E2) : up (Bool8.linkWeight 10 l p) = Bool8.linkWeight 10 (upLink l) (ups p) := by
  simp only [Bool8.linkWeight, map_mul, map_sum, map_prod, up_eqv, apply_ite up, map_add, map_one]
  rfl
theorem up_slotTable (c) (i j : ℕ) : up (slotTable E2 c i j) = slotTable E4 c i j := by
  simp only [slotTable, apply_ite up, map_list_sum, List.map_map, Function.comp_def, map_one, map_zero]
theorem up_onMu (S : Digested) (cs cw : ℕ → E2) : upLink (S.toPub.onMu cs cw) = onMu S (ups cs) (ups cw) := by
  simp only [upLink, Pub.onMu, onMu, map_sum, map_mul, up_eqv, apply_ite up, map_zero, AlgHom.commutes]

section Constants
variable (S : Digested) (D : Drawn E2) (p : ℕ → E2)
theorem up_rr : up (S.toPub.bool8.rr D p) = (constants S (up U)).rr (D.map up) (ups p) :=
  Bool8.map_rr (B := constants S (up U)) rfl D p
theorem up_kr : up (S.toPub.bool8.kr D) = (constants S (up U)).kr (D.map up) := Bool8.map_kr (B := constants S (up U)) rfl D
theorem up_wrow : up (S.toPub.bool8.wrow D p) = (constants S (up U)).wrow (D.map up) (ups p) :=
  Bool8.map_wrow (B := constants S (up U)) rfl D p
theorem up_zk (v : ℕ) : up (S.toPub.bool8.zk v) = (constants S (up U)).zk v := Bool8.map_zk (B := constants S (up U)) rfl v
theorem up_r0 : up S.toPub.bool8.r0 = (constants S (up U)).r0 := Bool8.map_r0 up (constants S (up U)) U
theorem up_skip (gs : Fin 63 → E2) (z : E2) :
    up (S.toPub.bool8.skip gs z) = (constants S (up U)).skip (fun i => ups (point gs) i) (up z) := by
  refine (Bool8.map_skip up (constants S (up U)) U gs z).trans (congrArg (Bool8.skip _ · _) (funext fun i => ?_))
  rw [ups, point, dif_pos i.2]
theorem up_drawn (z : E2) (a rt zt zy : ℕ → E2) : Drawn.map up ⟨S.toPub.bool8.lag z, a, rt, zt, zy⟩ =
    ⟨(constants S (up U)).lag (up z), ups a, ups rt, ups zt, ups zy⟩ :=
  congrArg (Drawn.mk · _ _ _ _) (funext (Bool8.map_lag up (constants S (up U)) U z))
end Constants

theorem sum_two (f : ℕ → E4) : ∑ i ∈ range 2, f i = f 0 + f 1 := by simp [sum_range_succ]
theorem rounds_tested : ∀ ss : List Step, rounds (tested ss) = rounds ss
  | [] => rfl
  | .msg _ :: ss => rounds_tested ss
  | .draw _ :: ss => congrArg (· + 1) (rounds_tested ss)

variable {g : Cell Srt → Val} {A A' B : Type} {c : Rest A B} {P Q : Tx → Prop} {R : A' → B → Prop} {ss : List Step}

theorem tr_slots (ro : ℕ → E2) {k : (E4 × E4) × (ℕ → E4) → Soft Tx A'} {q : (E2 × E2) × (ℕ → E2) → Prot A}
    (h : ∀ o, Tr g Any Q R (k ((up o.1.1, up o.1.2), ups o.2)) (c.after (q o) ss)) : ∀ (ks : List ℕ) {n : ℕ}, ks.length = n →
    ∀ st, Tr g Any Q R ((tapeOne g).slotRounds (ups ro) ks ((up st.1.1, up st.1.2), ups st.2) >>= k)
      (c.after ((boolRounds (fun k (c : E2 × E2) (m : (E2 × E2) × E2 × E2) x => (eqStep ro k c.1 m.1 x, plainStep k c.2 m.2 x))
        ks st).bind q) (pairs n ((two e2).pair (two e2)) ++ ss))
  | [], _, rfl, st => by rw [slotRounds, pure_bind]; exact h st
  | a :: ks, _, rfl, st => by
    rw [slotRounds, boolRounds, List.length_cons, pairs, flatMap_const_succ]
    simp only [bind_assoc, send_bind, draw_bind, List.cons_append, List.nil_append]
    refine tr_send (S := fun x y => x 0 = up y.1.1 ∧ x 1 = up y.1.2 ∧ x 2 = up y.2.1 ∧ x 3 = up y.2.2)
      (tr_readEs _ rfl (by decide) fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun x m e => tr_drawOne fun y => ?_
    exact (tr_slots ro h ks rfl _).any.left (by
      simp only [e.1, e.2.1, e.2.2.1, e.2.2.2, eqStep, plainStep, map_add, map_mul, ups_update]; rfl)

theorem tr_readTwice : Tr g P Fr (fun x y => x = ups (point y)) (many (tapeOne g).readE 2) (recv (reads e2 2)) := by
  simp only [many, recv_reads, times, bind_assoc, pure_bind]
  refine tr_readE.bind fun _ a e => tr_readE.bind fun _ b e' => Tr.pure (funext fun i => ?_) fun _ h => h
  rcases i with _ | _ | i <;> simp [e, e', ups, point, pt]

/-- The steps after the first three runs of draws. -/
def laterSteps (n : ℕ) : List Step :=
  pairs n ((two e2).pair (two e2)) ++ (.msg (((Decode.elem e2).pair (reads e2 2)).pair (two e2)) :: .draw (Decode.elem e2) ::
    (pairs 7 (two e2) ++ (pairs 5 (three e2) ++ (.msg (reads e2 4) :: .draw (reads e2 8) :: (pairs 19 (two e2) ++
    (.msg (three e2) :: .draw (Decode.elem e2) :: (pairs 19 (two e2) ++ [.msg (two e2), .draw (Decode.elem e2)])))))))
theorem booleanSteps_eq (P : Pub) : P.booleanSteps = .draw (Decode.word.pair ((reads e2 P.n).pair (reads e2 4))) ::
    .draw (Decode.word.pair (reads e2 (P.n + 7))) :: .msg (list e2 63) ::
    .draw (Decode.word.pair ((Decode.elem e2).pair (reads e2 2))) :: tested (laterSteps P.n) := by
  simp only [Pub.booleanSteps, laterSteps, List.append_assoc, List.cons_append, List.nil_append, tested_draw, tested_msg,
    List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem tr_boolean (S : Digested) (hn : S.n ≤ 10) (l₀ : Link E2) {c : Rest ((ℕ → E2) × (ℕ → E2) × E2) B}
    {k : (ℕ → E4) × (ℕ → E4) × E4 → Soft Tx A'} (h : ∀ o, Tr g Any Q R (k (ups o.1, ups o.2.1, up o.2.2)) (c.go o)) :
    Tr g P Q R (wholeBoolean (tapeOne g) S (up U) (upLink l₀) none (fun _ => []) 18 19 21 >>= k)
      (walk ((S.toPub.boolean l₀).bind c.q) (S.toPub.booleanSteps ++ c.ss)
        (18 :: 19 :: 21 :: (List.replicate (rounds S.toPub.booleanSteps - 3) 16 ++ c.gs)) >>= c.last) := by
  have hr : rounds S.toPub.booleanSteps - 3 = rounds (laterSteps S.n) := by
    rw [booleanSteps_eq]; simp only [rounds, rounds_tested]; omega
  rw [hr, booleanSteps_eq]
  simp only [Pub.boolean, Aggregate.Flat.middle, ground_bind, send_bind, List.cons_append]
  rw [walk_nonced (gv := 18) (by norm_num) _ _ (by rw [w_pair, w_reads, w_reads]; omega), pull_pair]
  simp only [wholeBoolean, half, middle, ending, wholeCarry, Carry.count, Option.isSome_none, Bool.false_eq_true, if_false,
    List.forM, bind_assoc, pure_bind, Option.elim_none, add_zero, Nat.reduceAdd, sum_two, if_true, one_ne_zero]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (tr_drawEs _).bind fun _ cs e₁ => (tr_drawEs _).bind fun _ cw e₂ => ?_
  rw [walk_nonced (gv := 19) (by norm_num) _ _ (by rw [w_reads]; omega)]
  simp only [bind_assoc]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (tr_drawEs _).bind fun _ r e₃ => ?_
  rw [walk_send, bind_assoc]
  refine (tr_list (by norm_num)).bind fun _ gs e₄ => ?_
  rw [walk_nonced (gv := 21) (by norm_num) _ _ (by decide), pull_pair]
  simp only [bind_assoc, pure_bind]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => tr_drawE.bind fun _ z e₅ => (tr_drawEs _).bind fun _ u e₆ => ?_
  subst e₁ e₂ e₃ e₄ e₅ e₆
  rw [← up_onMu]
  generalize S.toPub.onMu (point cs) (point cw) = l₁
  show Tr g Op Q R _ (c.after _ (laterSteps S.n))
  unfold laterSteps
  refine (tr_slots (point r) (fun s₁ => ?_) _ (by simp) _).any.left (by
    simp only [up_skip, map_add, map_mul]
    rfl)
  rw [Rest.after_send, recv_pair, recv_pair, show (List.range 8).reverse = 7 :: (List.range 7).reverse from rfl]
  simp only [along, eqDiff, bind_assoc, pure_bind]
  refine tr_readE.bind fun _ cb e₁ => tr_readTwice.bind fun _ mv e₂ => ?_
  rw [need_comm]
  refine tr_two.bind fun m d e₃ => ?_
  subst e₁ e₂
  refine tr_check (by
    rw [← up_inj]
    simp only [map_add, map_mul, up_eqPt]
    rfl) fun _ => tr_drawOne fun x => ?_
  rw [bool_diff _ _ _ (by decide) fun k hk => by
    dsimp only; exact Function.update_of_ne (show k ≠ 7 by revert k; decide) _ _]
  have rows : (fun k => if k = 0 then (constants S (up U)).r0 else ups (point r) (S.n + k - 1)) =
      ups fun k => if k = 0 then S.toPub.bool8.r0 else point r (S.n + k - 1) :=
    funext fun k => by simp only [ups, apply_ite up, up_r0]
  refine (tr_along forms_diff (fun s₂ => ?_) _ (by simp) _).any.left (by
    simp only [rows, ups_update, eqStep, e₃.1, e₃.2, map_add, map_mul]
    rfl)
  rw [bool_lane]
  refine (tr_along forms_cubic (fun s₃ => ?_) _ (by simp) _).left (by rw [ups_zero])
  refine tr_send (tr_reads (by norm_num)) fun _ f e => ?_
  subst e
  refine tr_check (by
    rw [← up_inj]
    simp only [map_mul, map_add, map_sum, up_eqv, up_zk]
    rfl) fun _ => ?_
  simp only [Pub.closing, Aggregate.Flat.ending, bool_plain, plains]
  refine tr_draw (by decide) (tr_drawEs_fresh (by norm_num)) fun _ a e => ?_
  subst e
  refine (tr_along forms_plain (fun s => ?_) _ List.length_range _).any.left (by
    simp only [ups_zero, map_add, map_mul,
      show ups (point mv) 2 = 0 from map_zero up, mul_zero, add_zero]
    rfl)
  rw [Rest.after_send, three, recv_pair, range_one 19]
  simp only [along, plain, bind_assoc, pure_bind]
  refine tr_readE.bind fun _ v e₁ => tr_two.bind fun m d e₂ => tr_drawOne fun y => ?_
  subst e₁
  refine (tr_along forms_plain (fun t => ?_) _ List.length_range' _).any.left (by
    simp only [ups_update, ups_zero, plainStep, e₂.1, e₂.2, map_add, map_mul, map_sum, up_eqv, up_rr, up_kr, up_drawn,
      up_linkWeight]
    rfl)
  refine tr_send tr_two fun m' d' e => ?_
  refine tr_check (by
    rw [← up_inj]
    simp only [e.1, e.2, map_add, map_mul, map_sum, up_eqv, up_wrow, up_drawn]
    rfl) fun _ => tr_drawOne fun x' => ?_
  refine tr_check (by
    rw [← up_inj]
    simp only [e.1, e.2, map_add, map_mul, map_one, map_sum, up_eqv, up_slotTable, ups_cat]
    rfl) fun _ => (h (s₁.2, s.2, v)).any.congr' (c.after_ret _)

end Refine.Flat
