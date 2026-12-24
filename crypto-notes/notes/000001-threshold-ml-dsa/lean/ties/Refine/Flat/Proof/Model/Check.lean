import Refine.Flat.Proof.One
import Refine.Flat.Proof.Model.Boolean
import Refine.Flat.Proof.Model.Primes
/-! # The check in the order of the code passes exactly if the model's check accepts -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Tape
open Aggregate.Iop.Fields (K E2 E4 lam U)
open Aggregate.Flat (cat join layersDown layerSteps bottomWith bottomStepsWith OnBits Digested Pub tested tested_msg
  tested_draw grind six four afterKnown kind F G drawnStep bottom bottomSteps)

variable {g : Cell Srt → Val} {A A' B : Type} {P Q : Tx → Prop} {R : A' → B → Prop}

theorem tr_link {d r w : ℕ} (h3 : 3 ≤ r) (hw : 4 * d + 2 * r ≤ 99) (V : ℕ → ℕ → ℕ) {c : Rest A B} {f : OnBits → A}
    {tail : (Fin d → E4) → (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits} {ts : List Step}
    {k : (ℕ → E4) → BotOut E4 → E4 × (ℕ → E4) → Soft Tx A'}
    (h : ∀ η o b v p, SameBits o b → Tr g Fr Q R
      (many (tapeOne g).drawE 2 >>= fun y => k (point η) o (ext 2 (point v) y, cat 2 y (ups p)))
      (c.after ((tail η v p (ret b)).bind fun b => ret (f b)) ts)) :
    let steps := tested (.draw ((Decode.pi d (map quad e4)).pair ((reads e2 r).pair (Decode.elem e2))) ::
      layerSteps r (layers (w + 4)) 0 ++ bottomStepsWith r w ts)
    Tr g P Q R ((tapeOne g).grind 18 >>= fun _ => many (tapeOne g).drawWhole d >>= fun η => many (tapeOne g).drawE r >>= fun τ =>
        (tapeOne g).dense r (layers (w + 4)) 0 (ext r (fun y => ∏ t ∈ range d, η t ^ V y t) τ, τ) >>= fun c =>
        (tapeOne g).bot r w c >>= fun o => (tapeOne g).leafRounds (w + 4) o >>= k η o)
      (walk ((ground 18 ((Fin d → E4) × (Fin r → E2) × E2) fun D => grind 16 ((layersDown r (layers (w + 4)) 0
          (join r (fun y => ∏ t : Fin d, D.1 t ^ V y t) (point D.2.1), D.2.2, point D.2.1)).bind fun c =>
          (bottomWith r w (tail D.1) c).map f)).bind c.q)
        (steps ++ c.ss) (18 :: (List.replicate (rounds steps - 1) 16 ++ c.gs)) >>= c.last) := by
  intro steps
  have hr : rounds steps - 1 = rounds (layerSteps r (layers (w + 4)) 0 ++ bottomStepsWith r w ts) := by
    rw [rounds_tested]; rfl
  rw [hr, ground_bind]
  simp only [steps, List.cons_append, tested_draw]
  rw [walk_nonced (gv := 18) (by norm_num) _ _ (by
    rw [w_pair, w_pair, w_pi, w_reads, w_elem]; show 1 + (d * 4 + _) ≤ _; omega)]
  simp only [pull_pair, bind_assoc, pure_bind]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (tr_many (f := id) rfl tr_drawWhole d).bind fun _ η e₁ =>
    (tr_drawEs r).bind fun _ τ e₂ => ?_
  obtain ⟨on, h₁, h₂⟩ := tr_bottom (c := c) (nr := r) (w := w) (ss := []) (tail := tail η) (q := fun b => ret (f b))
    (k := k (point η)) fun o b v p e => by rw [List.append_nil]; exact h η o b v p e
  obtain rfl : _ = point η := e₁
  subst e₂
  simp only [h₁, dense_on]
  refine tr_drawMap.bind fun _ ρ e => ?_
  subst e
  refine (tr_dense (c := c) h3 (fun o => List.append_nil (bottomStepsWith r w ts) ▸ h₂ o) _ 0 (_, ρ, point τ) fun a ha => ?_).any.left ?_
  · simp only [layers, List.mem_append, List.mem_replicate] at ha
    omega
  · rw [join_eq, funext fun y => prod_point η fun t z => z ^ V y t]

theorem lam_up (z : E2) : lam 0 (up z) = z := by
  rw [lam, zero_mul, add_zero]
  exact (Fields.split_unique (z₁ := 0) (by rw [map_zero, zero_mul, add_zero]; rfl)).1.symm

/-- The test that nothing is left. -/
def spent (bits : ℕ) : Act Unit := fun t => need (t.taken = bits ∧ t.rest = []) t
/-- The opening and the last test. -/
def closeOne (lvs : List Lv) (mu cols bits : ℕ) (f : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) (o : E2 × (ℕ → E2)) :
    Act Unit := do
  levels cols (fun p => ∑ y ∈ range (2 ^ mu), eqv mu p y * o.2 y) 0 mu lvs f.1 ⟨o.1, [], [], [], [], f.2.1, f.2.2, f.2.1, 0⟩
  spent bits
theorem afterKnown_eq (front steps grinds y cols bits) : afterKnown front steps grinds (kind y) cols bits =
    recv Decode.word >>= fun _ => firstOne >>= fun f => walk front steps grinds >>= closeOne y.2.2 (y.1 + 13) cols bits f := by
  simp only [afterKnown, firstOne, bind_assoc, pure_bind]
  rfl
/-- The zerocheck and the ring switch, after the link. -/
def afterLink (S : Digested) (last : E2 × (ℕ → E2) → Act Unit) : Rest (Inner.Link E2) Unit :=
  ⟨_, fun l => (S.toPub.boolean l).bind S.toPub.switch, 
    S.toPub.booleanSteps ++ [.msg (list e2 64), .draw (Decode.word.pair (reads e2 6))],
    18 :: 19 :: 21 :: (List.replicate (rounds S.toPub.booleanSteps - 3) 16 ++ [powG 6]), last⟩

theorem tr_rest (S : Digested) (hn : S.n ≤ 10) (lvs cols bits f) (l : Inner.Link E2) {p : Prop} (hp : p) :
    Tr g P Any (fun _ _ => True) (restOne g S lvs cols bits f (upLink l) >>= fun _ => Soft.need p)
      ((afterLink S (closeOne lvs (S.n + 13) cols bits f)).go l) := by
  rw [Soft.need_pos hp, restOne, bind_assoc]
  refine tr_boolean S hn l (c := ⟨_, S.toPub.switch, [.msg (list e2 64), .draw (Decode.word.pair (reads e2 6))], [powG 6],
    closeOne lvs (S.n + 13) cols bits f⟩) fun o => ?_
  have e : (Rest.mk _ S.toPub.switch [.msg (list e2 64), .draw (Decode.word.pair (reads e2 6))] [powG 6]
      (closeOne lvs (S.n + 13) cols bits f)).go o = openOne (S.n + 13) cols lvs f
        (cat (S.n - 6) o.1 (cat 13 o.2.1 (drop (S.n - 6) o.1))) (drop 13 o.2.1) o.2.2 >>= fun _ =>
        spent bits >>= pure := by
    simp only [Rest.go, Pub.switch, walk_send, walk_check, walk_ground, walk_ret, openOne, closeOne,
      bind_assoc, pure_bind, bind_pure]
  rw [e]
  simp only [← ups_drop, ← ups_cat, ups, lam_up, bind_assoc]
  exact Tr.lift_any.bind fun _ _ _ => (Tr.lift_any (m := spent bits)).bind fun _ _ _ => Tr.pure trivial fun _ h => h

theorem planes_eq {V η o v p m} {b : OnBits} (e : SameBits o b) (r high : ℕ) : Linked.planes ⟨V, η, o, v, p, m⟩ r high =
    upLink ⟨cat (r - 4) (drop 4 b.1) b.2.1, fun bit i => eqv 10 (cat 4 b.1 (drop high b.2.1)) i * eqv 6 b.2.2.1 bit,
      b.2.2.2⟩ := by
  simp only [Linked.planes, upLink, e.1, e.2.1, e.2.2.1, e.2.2.2, ups_cat, ups_drop, map_mul, up_eqv]

theorem tested_turns {M C : Type} (n : ℕ) (d : Decode M) (e : Decode C) :
    tested (turns n d e) = turns n d (Decode.word.pair e) := List.map_flatMap
theorem tested_append (a b : List Step) : tested (a ++ b) = tested a ++ tested b := List.map_append
/-- The link after its rows. -/
def linkOn {σ L : Type} [Field L] (T : Tape σ L) (V : ℕ → ℕ → ℕ) (d r w gv : ℕ) (two : Bool) : Soft σ (Linked L) := do
  T.grind gv
  let η ← many T.drawWhole d
  let τ ← many T.drawE r
  let c ← T.dense r (layers (w + 4)) 0 (ext r (fun y => ∏ t ∈ range d, η t ^ V y t) τ, τ)
  let o ← T.bot r w c
  let t ← T.table (w + 4) two o
  pure ⟨V, η, o, t.1, t.2.1, t.2.2⟩
theorem link_eq {σ L : Type} [Field L] (T : Tape σ L) (d r w gv : ℕ) (two : Bool) :
    T.link d r w gv two = T.words (d * 2 ^ r) >>= fun v => linkOn T (rowsOf d r v) d r w gv two := rfl
theorem refuses_link {σ L : Type} [Field L] (T : Tape σ L) {d r w gv : ℕ} {V : ℕ → ℕ → ℕ} {two : Bool}
    {k : Linked L → Soft σ A} (h : ∀ l, l.V = V → Refuses (k l)) : Refuses (linkOn T V d r w gv two >>= k) := by
  simp only [linkOn, bind_assoc, pure_bind]
  exact .right fun _ => .right fun _ => .right fun _ => .right fun _ => .right fun _ => .right fun _ => h _ rfl

theorem weight_eq (S : Digested) (ρ xs xu : ℕ → F) : S.weight six ρ xs xu = S.toPub.weight ρ xs xu := rfl
theorem raised_plain (S : Digested) (hr : S.rounded = false) (x : Points F G) (l : Linked E4) (η : Fin 6 → E4)
    (e : l.eta = point η) (w : ℕ → F) (i : ℕ) : raised l 0 six.d (S.power six four (sums x l w) i) =
      ∏ t : Fin 6, η t ^ S.toPub.power ⟨l.V, w, x.xs, x.xu⟩ i t := by
  simp only [raised, Nat.zero_add, e]
  refine (prod_point η fun t z => z ^ S.power six four (sums x l w) i t).trans (prod_congr rfl fun t _ => congrArg _ ?_)
  simp only [Digested.power, Pub.power, Digested.slots, hr, Bool.false_eq_true, if_false, Nat.add_zero,
    if_pos (show t.val < six.d from t.2)]
  rfl

variable (S : Digested) (hn : S.n ≤ 10 ∧ 3 ≤ S.r ∧ S.r ≤ 7) (lvs : List Lv) (cols bits : ℕ)
  (f : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) (x : Points F G) (V : ℕ → ℕ → ℕ)
include hn

theorem tr_plainLink (hr : S.rounded = false)
    (hq : ∀ l : Linked E4, l.V = V → rowsF six S x l = wholeRing S x (S.weight six x.rho x.xs x.xu)) :
    let c := afterLink S (closeOne lvs (S.n + 13) cols bits f)
    Tr g P Any (fun _ _ => True) (linkOn (tapeOne g) V 6 S.r S.wide 18 false >>= fun l =>
        restOne g S lvs cols bits f (l.planes S.r S.high) >>= fun _ => Soft.need (WholeTests six four false S x l))
      (walk ((S.toPub.link ⟨V, S.toPub.weight x.rho x.xs x.xu, x.xs, x.xu⟩).bind c.q) (S.toPub.linkSteps ++ c.ss)
        (18 :: (List.replicate (rounds S.toPub.linkSteps - 1) 16 ++ c.gs)) >>= c.last) := by
  intro c
  simp only [linkOn, table, Bool.false_eq_true, if_false, bind_assoc, pure_bind, Pub.link, Pub.linkSteps, bottom, bottomSteps]
  refine tr_link (c := c) (d := 6) (tail := fun η h p k => draw (Fin 2 → E2) fun y => check (join 2 (point h) (point y) =
    join (S.wide + 6) (fun l => ∏ t : Fin 6, η t ^ S.toPub.power ⟨V, S.toPub.weight x.rho x.xs x.xu, x.xs, x.xu⟩ l t)
      (cat 2 (point y) p)) k) hn.2.1 (by omega) V fun η o u w p e => ?_
  simp only [draw_bind, check_bind, ret_bind]
  refine tr_draw (by decide) (tr_drawEs_fresh (by norm_num)) fun _ y e₃ => ?_
  subst e₃
  rw [Rest.after_check, planes_eq e, join_eq, join_eq, ups_cat]
  have leaves := funext (raised_plain S hr x
    ⟨V, point η, o, ext 2 (point w) (ups (point y)), cat 2 (ups (point y)) (ups p), id⟩ η rfl (S.weight six x.rho x.xs x.xu))
  refine Tr.defer (fun hl => ?_) fun hl => .right fun _ => .need fun hh => hl ?_
  · refine Tr.congr' (tr_rest S hn.1 _ _ _ _ _ ⟨hq _ rfl, nofun, ?_⟩) (c.after_ret _)
    rw [Linked.Leaves, leaves]
    exact (mul_one _).trans hl.symm
  · have := hh.2.2
    rw [Linked.Leaves, leaves] at this
    exact ((mul_one _).symm.trans this).symm

theorem tr_digestLink
    (hq : ∀ l : Linked E4, l.V = V → rowsF six S x l = wholeRing S x (S.weight six x.rho x.xs x.xu))
    (hq' : ∀ l : Linked E4, l.V = V → sideG four S x * rowsG six four S x l = x.claim') :
    let c := afterLink S (closeOne lvs (S.n + 13) cols bits f)
    Tr g P Any (fun _ _ => True) (linkOn (tapeOne g) V 10 S.r S.wide 18 true >>= fun l =>
        restOne g S lvs cols bits f (l.planes S.r S.high) >>= fun _ => Soft.need (WholeTests six four true S x l))
      (walk ((S.link ⟨V, S.weight six x.rho x.xs x.xu, x.xs, x.xu, x.ys, x.yu, x.yg⟩).bind c.q) (S.linkSteps ++ c.ss)
        (18 :: (List.replicate (rounds S.linkSteps - 1) 16 ++ c.gs)) >>= c.last) := by
  intro c
  simp only [linkOn, table, if_true, bind_assoc, pure_bind, Digested.link, Digested.linkSteps]
  generalize hz : S.power six four ⟨V, S.weight six x.rho x.xs x.xu, x.xs, x.xu, x.ys, x.yu, x.yg⟩ = z
  refine tr_link (c := c) (d := 10) (tail := fun η h q k => draw ((Fin 2 → E2) × E2) fun y =>
    (overCoords (Trees.eqRound 2) (List.range (S.wide + 6)) (lam y.2 (join 2 (point h) (point y.1)), cat 2 (point y.1) q)).bind
      fun s => check (lam y.2 (join (S.wide + 6) (fun l => ∏ t ∈ range 6, point η t ^ z l t) s.2 *
        join (S.wide + 6) (fun l => ∏ t ∈ range 4, point η (6 + t) ^ z l (6 + t)) s.2) = s.1) k)
    hn.2.1 (by omega) V fun η o u w p e => ?_
  subst hz
  simp only [draw_bind, prot_assoc, check_bind, ret_bind]
  refine tr_drawMapped (by norm_num) (by norm_num) fun y => ?_
  rw [← List.append_nil (List.flatMap _ _)]
  refine (tr_along (forms_eq (by norm_num)) (fun s => ?_) _ List.length_range _).any.left (by rw [ups_cat, join_eq]; rfl)
  rw [Rest.after_check, planes_eq e, join_eq, join_eq]
  refine Tr.defer (fun hl => ?_) fun hl => .right fun _ => .need fun hh => hl ?_
  · refine Tr.congr' (tr_rest S hn.1 _ _ _ _ _ ⟨hq _ rfl, fun _ => hq' _ rfl, ?_⟩) (c.after_ret _)
    simp only [Linked.Leaves, raised, Nat.zero_add, if_true]
    exact up_inj.2 hl
  · have := hh.2.2
    simp only [Linked.Leaves, raised, Nat.zero_add, if_true] at this
    exact up_inj.1 this

omit hn
variable (g) (y : ℕ × ℕ × List Lv) (t : Tx)

theorem checkOne_plain (h : S.toPub.Ok) (hr : S.rounded = false) (hy : y.1 = S.n) :
    (checkOne g false S y.2.2 cols bits).Passes t ↔
      ((afterKnown S.toPub.front S.toPub.steps S.toPub.grinds (kind y) cols bits).on g t).isSome := by
  have hn : S.n ≤ 10 ∧ 3 ≤ S.r ∧ S.r ≤ 7 := by
    have := h.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have key (n : ℕ) : Tr g Op Op (fun x (y : Fin n → Fin 6 → Word) => x = point (six.draw ∘ y)) _ (pull (Decode.pi n (raw 6))) :=
    tr_drawsOf six (by decide) six_zero n
  refine Tr.passes (Q := Any) (R := fun _ _ => True) ?_ t
  rw [afterKnown_eq, hy, checkOne]
  refine (tr_words Decode.word rfl le_rfl).bind fun _ _ _ => Tr.lift_any.bind fun _ f e => ?_
  subst e
  simp only [Pub.front, Pub.steps, Pub.grinds, Pub.ring, Pub.ringSteps, tested_append, tested_draw, tested_msg, tested_turns,
    turns_add, List.replicate_add, List.append_assoc, List.cons_append, List.nil_append, ground_bind, prot_assoc, send_bind,
    check_bind, ret_bind, show tested [] = [] from rfl]
  simp only [heldFront, primes, link_eq, ifDigest, Bool.false_eq_true, if_false, Tape.digitRounds, bind_assoc, pure_bind,
    show six.d + 0 = 6 from rfl]
  rw [walk_nonced (gv := 8) (by norm_num) _ _ (by rw [w_pi, w_pi, w_word]; omega)]
  simp only [bind_assoc]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (key _).bind fun _ tf e₁ => ?_
  rw [walk_nonced (gv := 8) (by norm_num) _ _ (by decide)]
  simp only [bind_assoc]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (key _).bind fun _ ρ e₂ => ?_
  subst e₁ e₂
  refine (tr_ring _ (fun a z => tr_ring _ (fun b z' => ?_) _ (by simp) _ _) _ (by simp) _ _).any
  rw [walk_send, bind_assoc]
  refine (tr_rows 6 S.r (by norm_num)).bind fun v m e => ?_
  rw [walk_check, bind_assoc, e]
  refine Tr.defer (fun hq => tr_plainLink S hn _ _ _ _ _ _ hr fun l hl => ?_)
    fun hq => refuses_link _ fun l hl => .right fun _ => .need fun hh => hq ?_
  · simp only [rowsF, wholeRing, signed, hl, weight_eq]
    exact hq
  · have := hh.1
    simp only [rowsF, wholeRing, signed, hl, weight_eq] at this
    exact this

theorem steps_eq : S.steps = .draw (Decode.word.pair (Decode.pi S.n (raw six.draws))) ::
    .draw (Decode.word.pair ((Decode.pi 8 (raw six.draws)).pair (raw four.draws))) ::
    (turns S.n (((raw six.reads).pair (raw six.reads)).pair ((raw four.reads).pair (raw four.reads)))
      (Decode.word.pair ((raw six.draws).pair (raw four.draws))) ++
    (turns 8 (((raw six.reads).pair (raw six.reads)).pair ((raw four.reads).pair (raw four.reads)))
      (Decode.word.pair ((raw six.draws).pair (raw four.draws))) ++
    (turns 4 ((raw four.reads).pair (raw four.reads)) (raw four.draws) ++
    .msg (Decode.pi (2 ^ S.r) (raw (six.d + four.d))) :: (S.linkSteps ++
      (S.toPub.booleanSteps ++ [.msg (list e2 64), .draw (Decode.word.pair (reads e2 6))]))))) := by
  simp only [Digested.steps, Digested.roundSteps, drawnStep, Option.elim_some, tested_draw, tested_msg, turns_add,
    List.append_assoc, List.cons_append, List.nil_append, show tested [] = [] from rfl]
  rfl
theorem grinds_eq : S.grinds = 8 :: 8 :: (List.replicate S.n 6 ++ (List.replicate 8 6 ++ (List.replicate 4 0 ++
    18 :: (List.replicate (rounds S.linkSteps - 1) 16 ++
      18 :: 19 :: 21 :: (List.replicate (rounds S.toPub.booleanSteps - 3) 16 ++ [powG 6]))))) := by
  simp only [Digested.grinds, List.replicate_add, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem checkOne_digest (h : S.Ok) (hy : y.1 = S.n) : (checkOne g true S y.2.2 cols bits).Passes t ↔
    ((afterKnown S.front S.steps S.grinds (kind y) cols bits).on g t).isSome := by
  have hn : S.n ≤ 10 ∧ 3 ≤ S.r ∧ S.r ≤ 7 := by
    have := h.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have key := tr_drawsOf (g := g) six (by decide) six_zero
  refine Tr.passes (Q := Any) (R := fun _ _ => True) ?_ t
  rw [afterKnown_eq, hy, checkOne]
  refine (tr_words Decode.word rfl le_rfl).bind fun _ _ _ => Tr.lift_any.bind fun _ f e => ?_
  subst e
  rw [steps_eq, grinds_eq]
  simp only [Digested.front, Digested.ringTwo, Digested.rounds, ground_bind, prot_assoc, send_bind, check_bind, ret_bind]
  simp only [heldFront, primes, link_eq, ifDigest, if_true, bind_assoc, pure_bind]
  rw [walk_nonced (gv := 8) (by norm_num) _ _ (by rw [w_pi, w_pi, w_word]; show 1 + _ * (6 * 1) ≤ _; omega)]
  simp only [bind_assoc]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (key _).bind fun _ tf e₁ => ?_
  rw [walk_nonced (gv := 8) (by norm_num) _ _ (by decide), pull_pair]
  simp only [bind_assoc, pure_bind]
  refine (tr_grind (by norm_num)).bind fun _ _ _ => (key _).bind fun _ ρ e₂ =>
    (tr_drawOf four (by decide)).bind fun _ ρ' e₃ => ?_
  subst e₁ e₂ e₃
  refine (tr_both _ (fun a => tr_both _ (fun b => tr_digits (fun c => ?_) _ (by simp) _) _ (by simp) _) _
    (by simp) _).any
  rw [walk_send, bind_assoc]
  refine (tr_rows (six.d + four.d) S.r (by decide)).bind fun v m e => ?_
  rw [walk_check, bind_assoc, e]
  refine Tr.defer (fun hq => ?_) fun hq => refuses_link _ fun l hl => .right fun _ => .need fun hh => hq ?_
  · rw [walk_check, bind_assoc]
    refine Tr.defer (fun hq' => tr_digestLink S hn _ _ _ _ _ _ (fun l hl => ?_) fun l hl => ?_)
      fun hq' => refuses_link _ fun l hl => .right fun _ => .need fun hh => hq' ?_
    · simpa only [rowsF, wholeRing, signed, hl] using hq
    · simpa only [rowsG, sideG, hl] using hq'
    · simpa only [rowsG, sideG, hl] using hh.2.1 rfl
  · simpa only [rowsF, wholeRing, signed, hl] using hh.1

end Refine.Flat
