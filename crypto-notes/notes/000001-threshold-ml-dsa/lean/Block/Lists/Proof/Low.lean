import Block.Lists.Proof.Signer
import Block.Lists.Proof.Facts
import Common.Hops.Main
/-! # Calls in superposition: the write at a closing as a call of the box Redraw -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (val play fixed_bind fixed_map fixed_pure chance_on comp_on under second Redraw.write spends_of leaves_true)
open Moulin.Proof.OneKey (fixed_play fixed_second')
open scoped ENNReal
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps)

abbrev Box := Hop.Redraw.Call Cell Piece
abbrev Low := Prog (Box ⊕ Oracle) (Two (Hop.Redraw.Call.Reply Signs) Oracle.Answer)
def side {β : Type} (p : Prog Oracle Oracle.Answer β) : Low β := p.via fun z => call (Sum.inr z)
def asking (x : Box) : Low (Hop.Redraw.Call.Reply Signs x) := call (Sum.inl x)
def lowBack : (y : Ask) → Whole × Set Cell → Low (y.Reply × Whole × Set Cell)
  | .sign x, (u, M) => (fun r => (r.1, r.2, M)) <$> side (booked D R C x u)
  | .G x, z => (·, z) <$> asking (.ask x)
  | .close .., z => pure ((), z)
  | .make k x file a, (u, M) => asking (.ask x) >>= fun p =>
    (fun r => (r.1, r.2, M)) <$> side (booked D R C (.block (nameOf k x) file a) (wc u [(nameOf k x, p)]))
/-- The inputs of the list that are not marked, each once. -/
def fresh (M : Set Cell) : List Cell → List Cell
  | [] => []
  | x :: l => if x ∈ M then fresh M l else x :: fresh (insert x M) l
theorem mem_fresh {y} (l : List Cell) : ∀ M, y ∈ fresh M l ↔ y ∈ l ∧ y ∉ M := by
  induction l with
  | nil => simp [fresh]
  | cons x l ih =>
    intro M; rw [fresh]; split_ifs with c <;> by_cases d : y = x <;> simp only [ih, List.mem_cons, Set.mem_insert_iff] <;> simp [d, c]
abbrev Lowered := (Toss × Whole × Set Cell) × Prop
def listed (τ : Toss) (M : Set Cell) (sid : ℕ) (j : Party) : PMF (List Cell × Piece) :=
  (unif Piece).map fun x => (fresh M ((τ.reveal sid j x).closing sid j), x)
def lowShow (τ : Toss) (u : Whole) (M : Set Cell) (m : Prop) (sid : ℕ) (j : Party) : Low (Option Piece × Lowered) :=
  (fun r : Option (List Cell × Piece) => match r with
    | some y => (some y.2, (τ.reveal sid j y.2, u, M ∪ {x | x ∈ y.1}), m)
    | none => (none, (τ, u, M), True)) <$>
    asking (.set (listed τ M sid j))
def lowHost : (x : Call) → Lowered → Low (x.Reply × Lowered)
  | .hold sid j L, z => if z.1.1.Holds sid j L C then lowShow (z.1.1.hold sid j L) z.1.2.1 z.1.2.2 z.2 sid j else pure (none, z)
  | .fall sid j, z => if z.1.1.Hides sid j then lowShow z.1.1 z.1.2.1 z.1.2.2 z.2 sid j else pure (none, z)
  | x, z => marked D C (lowBack D R C) x z
@[reducible] def low (new : Fresh) : Layer Unit Call.Reply Output Unit (Hop.Redraw.Call.Reply (X := Cell) (S := Piece) Signs) Bool where
  σ := Lowered
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first _ := (fun s => ((), (Toss.empty, (s, State.empty, Book.empty), ∅), False)) <$> sample Stock.key
  host := lowHost D R C
  last o z := (· && decide (¬ z.2)) <$> side (judged F new o z.1.2.1)
variable (w : Bool) (M : ℕ)
def redraw : (x : Box) → ℕ × Written → Prog Cell (fun _ => Signs) (Hop.Redraw.Call.Reply Signs x × ℕ × Written)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < M ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 505) then
      .draw p fun z => .draw (unif (Fin z.1.length → Signs)) fun y => .ret (some z, s.1 + 1, if w then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem redraw_eq : Hop.Redraw.game (X := Cell) (S := Piece) Signs w M (1 / 2 ^ 505) =
    Game.on (fun _ : Cell => unif Signs) (pure ((), 0, fun _ => none)) (redraw w M) fun b _ => pure b := by
  unfold Hop.Redraw.game Hop.box; congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
theorem ε_eq : ε = .ofReal (1 / 2 ^ 505) := by
  rw [ε, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    show (2 : ℝ≥0∞) ^ 512 = 128 * 2 ^ 505 by rw [pow_add 2 7 505]; norm_num, ← mul_one 128, mul_assoc, one_mul,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
theorem room (τ : Toss) (N sid j) (y : Cell) : ((listed τ N sid j).map fun z => y ∈ z.1) True ≤ .ofReal (1 / 2 ^ 505) := by
  rw [listed, PMF.map_comp, ← mean_ind_true, mean_map, ← ε_eq]
  refine (mean_ind_mono _ (E' := fun x => ∃ z ∈ ({y} : Finset Cell), z ∈ (τ.reveal sid j x).closing sid j) fun x _ h =>
    ⟨y, Finset.mem_singleton_self _, ((mem_fresh _ _).1 h).1⟩).trans ((Toss.closing_rare _).trans ?_)
  rw [Finset.sum_singleton]; split_ifs
  · exact ENNReal.div_le_div_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 128)) _
  · exact zero_le
def dom (W : Written) : Set Cell := {x | W x ≠ none}
theorem dom_write (l : List Cell) : ∀ W y, dom (Redraw.write W l y) = dom W ∪ {x | x ∈ l} := by
  induction l with
  | nil => intro W y; simp [Redraw.write]
  | cons x l ih =>
    intro W y; rw [Redraw.write, ih]; ext z
    by_cases d : z = x
    · subst d; simp [dom]
    · simp [dom, update_of_ne d, d]
variable (g : Table)
theorem fill_new (l : List Cell) (Φ : Written → ℝ≥0∞) : ∀ W, mean (fixed g (fill true l W)) Φ =
    mean (unif (Fin (fresh (dom W) l).length → Signs)) fun y => Φ (Redraw.write W (fresh (dom W) l) y) := by
  induction l with
  | nil => intro W; exact (mean_pure ..).trans (mean_const ..).symm
  | cons x l ih =>
    intro W
    have e (c : W x = none) (p) : dom (update W x (some p)) = insert x (dom W) := by
      ext z; by_cases d : z = x
      · subst d; simp [dom]
      · simp [dom, update_of_ne d, d]
    rw [fill]
    by_cases c : W x = none
    · have : fresh (dom W) (x :: l) = x :: fresh (insert x (dom W)) l := if_neg fun n => n c
      rw [if_pos c, if_pos rfl, this, fixed_bind, mean_bind, show fixed g (sample (unif Signs)) = unif Signs from PMF.bind_pure _]
      refine Eq.trans ?_ ((mean_unif_prod _).symm.trans (mean_unif_congr (Fin.consEquiv fun _ => Signs) _))
      exact mean_congr _ fun p _ => by rw [ih, e c]; simp only [Redraw.write, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; convert rfl
    · have : fresh (dom W) (x :: l) = fresh (dom W) l := if_pos c
      rw [if_neg c, this, ih]
def boxed (y : Box ⊕ Oracle) (t : ℕ × Written) := fixed g (under Oracle.Answer (redraw w M) y t)
theorem law_side {β : Type} (p : Prog Oracle Oracle.Answer β) (t) :
    lawWith (boxed w M g) (side p) t = (fixed (fun z => g (.inl z)) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem boxed_ask (x t) : boxed w M g (.inl (.ask x)) t = .pure ((t.2 x).getD (g (.inr x)), t) := by
  rw [boxed, Hop.under, fixed_second', redraw, fixed_map]; cases t.2 x <;> exact PMF.pure_map ..
abbrev middle : Back (Whole × Written) := fun y z => fixed g (mid D C R w y z)
def conv (z : (Toss × Whole × Written) × Prop) (n : ℕ) : Lowered × ℕ × Written :=
  (((z.1.1, z.1.2.1, dom z.1.2.2), z.2), n, if w then z.1.2.2 else fun _ => none)
def Sound (W : Written) : Prop := w = false → Agrees g W
theorem peek_conv {W} (h : Sound w g W) (x) : fixed g (peek W x) = .pure (((if w then W else fun _ => none) x).getD (g (.inr x))) := by
  cases w
  · exact peek_agrees g (h rfl) x
  · unfold peek; simp only [if_true]; cases W x <;> rfl
theorem show_eq {τ u W m n sid j} (h : Sound w g W) (hn : n < M) (Ψ : Option Piece × Lowered × ℕ × Written → ℝ≥0∞) :
    mean (lawWith (boxed w M g) (lowShow τ u (dom W) m sid j) (n, if w then W else fun _ => none)) (fun r => Ψ (r.1.1, r.1.2, r.2)) =
      shows (middle D R C w g) (u, W) m τ sid j fun r => Ψ (r.1, conv w r.2 (n + 1)) := by
  rw [lowShow, mean_lawWith_map, asking, lawWith_call, boxed, Hop.under, fixed_second', redraw, if_pos ⟨hn, room τ _ sid j⟩]
  simp only [fixed, mean_bind, mean_pure, listed, mean_map, shows, middle, mid, fixed_map]
  refine mean_congr _ fun x _ => ?_
  cases w
  · obtain ⟨W', -, b, e⟩ := fill_agrees g ((τ.reveal sid j x).closing sid j) (h rfl)
    have : dom W' = dom W ∪ {y | y ∈ fresh (dom W) ((τ.reveal sid j x).closing sid j)} := by
      ext y; simp only [dom, ne_eq, b, Set.mem_setOf_eq, Set.mem_union, mem_fresh]; tauto
    simp only [e, mean_pure, conv, this, Bool.false_eq_true, if_false, mean_const]
  · simp only [fill_new, conv, dom_write, if_true]
theorem step_eq (x : Call) (z) (n : ℕ) (h : Sound w g z.1.2.2) (hn : n + (!x.isOracle).toNat ≤ M) : ∃ n' ≤ n + (!x.isOracle).toNat, ∀ Ψ,
    mean (fixed g (Law.nest (lowHost D R C) (under Oracle.Answer (redraw w M)) x (conv w z n))) Ψ =
      mean (top D C (middle D R C w g) x z) fun r => Ψ (r.1, conv w r.2 n') := by
  obtain ⟨⟨τ, u, W⟩, m⟩ := z
  have back (y) (t : ℕ × Written) (Φ) : mean (fixed g (Law.nest (lowBack D R C) (under Oracle.Answer (redraw w M)) y ((u, dom W), t))) Φ =
      mean (lawWith (boxed w M g) (lowBack D R C y (u, dom W)) t) fun r => Φ (r.1.1, r.1.2, r.2) := by
    simp only [Law.nest, fixed_map, fixed_serve, mean_map]; rfl
  have front (Ψ) : mean (fixed g (Law.nest (lowHost D R C) (under Oracle.Answer (redraw w M)) x (conv w ((τ, u, W), m) n))) Ψ =
      mean (lawWith (boxed w M g) (lowHost D R C x ((τ, u, dom W), m)) (n, if w then W else fun _ => none)) fun r => Ψ (r.1.1, r.1.2, r.2) := by
    simp only [Law.nest, fixed_map, fixed_serve, mean_map]; rfl
  cases x with
  | hold sid j L =>
    by_cases c : τ.Holds sid j L C
    · exact ⟨n + 1, le_rfl, fun Ψ => by rw [front, top_hold, lowHost, if_pos c, if_pos c]; exact show_eq D R C w M g h hn Ψ⟩
    · exact ⟨n, le_self_add, fun Ψ => by rw [front, top_hold, lowHost, if_neg c, if_neg c]; exact mean_pure ..⟩
  | fall sid j =>
    by_cases c : τ.Hides sid j
    · exact ⟨n + 1, le_rfl, fun Ψ => by rw [front, top_fall, lowHost, if_pos c, if_pos c]; exact show_eq D R C w M g h hn Ψ⟩
    · exact ⟨n, le_self_add, fun Ψ => by rw [front, top_fall, lowHost, if_neg c, if_neg c]; exact mean_pure ..⟩
  | sign x =>
    refine ⟨n, le_self_add, fun Ψ => (nest_marked ..).trans ?_⟩
    by_cases hx : Passed x
    swap; · obtain ⟨r, e⟩ := top_refused (D := D) (C := C) hx; rw [e, e]; rfl
    rw [top_sign _ _ _ _ hx, top_sign _ _ _ _ hx, back]
    simp only [lowBack, mean_lawWith_map, law_side, mean_map, middle, mid, fixed_map, fixed_signer, booked, sig]; rfl
  | G x =>
    refine ⟨n, le_self_add, fun Ψ => (nest_marked ..).trans ?_⟩
    rw [top_G, top_G, back]
    simp only [lowBack, asking, mean_lawWith_map, lawWith_call, boxed_ask, mean_pure, middle, mid, fixed_map, peek_conv w g h, mean_map]; rfl
  | vow sid k j =>
    refine ⟨n, le_self_add, fun Ψ => (nest_marked ..).trans ?_⟩
    rw [top_vow, top_vow]; rfl
  | block sid j file a =>
    refine ⟨n, le_self_add, fun Ψ => (nest_marked ..).trans ?_⟩
    rw [top_block, top_block]
    cases τ.ready sid j
    · rfl
    simp only [Option.elim]
    rw [back, make_mid]
    simp only [lowBack, asking, mean_lawWith_call_seq, mean_lawWith_map, law_side, boxed_ask, mean_pure, mean_map, fixed_map,
      peek_conv w g h, booked, sig]; rfl
theorem sound_step (x z) (h : Sound w g z.1.2.2) : ∀ r ∈ (top D C (middle D R C w g) x z).support, Sound w g r.2.1.2.2 := fun r hr e => by
  subst e
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_inv (Inv := fun s : Whole × Written => Agrees g s.2) (fun y ⟨u, W⟩ a r hr => ?_) _ (h rfl) y hy
  cases y <;> simp only [middle, mid, fixed_map, fixed_bind, peek_agrees g a, PMF.pure_bind, PMF.mem_support_map_iff] at hr <;>
    obtain ⟨v, hv, rfl⟩ := hr <;> try exact a
  obtain ⟨W', b, -, e⟩ := fill_agrees g ‹_› a
  rw [e, PMF.mem_support_pure_iff] at hv; exact hv ▸ b
def redrawn (new : Fresh) (A : Adversary) : ℝ := (Hop.Redraw.game Signs w M (1 / 2 ^ 505)).chance ((low F D R C new).run A)
theorem redrawn_eq (new) (A : Adversary) (hM : Sends Call.isOracle A M) : redrawn F D R C w M new A = (midGame D C F R w new).chance A := by
  rw [redrawn, redraw_eq, comp_on, midGame, chance_on, chance_on]
  let init (s : Pair) : Lowered × ℕ × Written := (((.empty, (s, .empty, .empty), ∅), False), 0, fun _ => none)
  have start (s : Pair) : init s = conv w ((.empty, (s, .empty, .empty), fun _ => none), False) 0 := by
    simp only [init, conv, dom, ite_self, ne_eq, not_true, Set.setOf_false]
  have last (g : Table) (o z n) : fixed g (((low F D R C new).last o (conv w z n).1).serve (under Oracle.Answer (redraw w M)) (conv w z n).2 >>=
      fun r => second (pure r.1)) true = fixed g (midLast F new o z) true := by
    rw [fixed_bind, fixed_serve, midLast, fixed_map, fixed_lift]
    change (lawWith (boxed w M g) (_ <$> side _) _).bind (fun r => .pure r.1) true = _
    rw [lawWith_map, law_side, PMF.map_comp, PMF.bind_map]; rfl
  refine congrArg ENNReal.toReal (le_antisymm ((lazy_add _ (d := 0) fun g => ?_).trans_eq (add_zero _))
    ((lazy_add _ (d := 0) fun g => ?_).trans_eq (add_zero _))) <;> rw [mid_val]
  · refine ((fixed_play ..).trans (fixed_key g (fun s => ((), init s)) _)).trans_le ?_
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => val_count (c := (!·.isOracle)) (fun k t z _ => ∃ n, t = conv w z n ∧ Sound w g z.1.2.2 ∧ n + k ≤ M) (fun _ => False)
      (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => False.elim) (fun _ _ => False.elim) ?_ ?_ _ M _ _ 0 (hM ()) ⟨0, start s, fun _ => nofun, (zero_add _).le⟩
    · rintro o k _ z e ⟨n, rfl, -⟩; exact le_add_right (last g o z n).le
    · rintro x k _ z e Φ Φ' - - ⟨n, rfl, a, b⟩ H
      obtain ⟨n', c, d⟩ := step_eq D R C w M g x z n a (by omega)
      rw [d]; exact le_add_right (mean_mono _ fun r hr => (H _ _ _ 0 ⟨n', rfl, sound_step D R C w g x z a r hr, by omega⟩).trans_eq (add_zero _))
  · refine le_of_le_of_eq ?_ (congrArg (· + 0) ((fixed_play ..).trans (fixed_key g (fun s => ((), init s)) _))).symm
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => val_count (c := (!·.isOracle)) (fun k z t _ => ∃ n, t = conv w z n ∧ Sound w g z.1.2.2 ∧ n + k ≤ M) (fun _ => False)
      (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => False.elim) (fun _ _ => False.elim) ?_ ?_ _ M _ _ 0 (hM ()) ⟨0, start s, fun _ => nofun, (zero_add _).le⟩
    · rintro o k z _ e ⟨n, rfl, -⟩; exact le_add_right (last g o z n).ge
    · rintro x k z _ e Φ Φ' - - ⟨n, rfl, a, b⟩ H
      obtain ⟨n', c, d⟩ := step_eq D R C w M g x z n a (by omega)
      rw [d]; exact le_add_right (mean_mono _ fun r hr => (H _ _ _ 0 ⟨n', rfl, sound_step D R C w g x z a r hr, by omega⟩).trans_eq (add_zero _))
end BlockLists
