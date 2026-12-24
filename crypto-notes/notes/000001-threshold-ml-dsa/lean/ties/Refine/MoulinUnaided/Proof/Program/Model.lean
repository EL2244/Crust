import Refine.MoulinUnaided.Statement.Outputs
import Refine.MoulinUnaided.Proof.Program.Runs
import Refine.MoulinUnaided.Proof.DealPoints
import MoulinUnaided.Proof.Names.RunSpec
/-! # Outputs and dealing are the model's -/
noncomputable section
namespace Refine.MoulinUnaided.Runs
open Classical Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Wire Finset Prog
open _root_.MoulinUnaided.Layout
open _root_.Moulin.Engine (Rounds Results Setup Scene said OnePolynomial)
open _root_.MoulinUnaided.Joined (Job keyingOf pubOf dealtOf Live)
variable {k : Kind} {h : Holder} {o : Results}

theorem Fine.reaches {G : Setup} {Q} : ∀ {F : Rounds G (Option Results)}, Fine Q F → Reaches F o → Q o
  | .done _, f, e => f o e
  | .step .., f, ⟨y, e⟩ => (f.2 y).reaches e
theorem auth_at (x : Box.Auth Fp) : authOf (fun i => x (spotAt i)) = Joined.auth x := by
  have at' (p) (i : ℕ) (hi : i < 5895) (e : i = (spotNo p).val) : x (spotAt ⟨i, hi⟩) = x p := by
    subst e; exact congrArg x (Proof.Names.spotAt_no p)
  refine Prod.ext (funext fun b => ?_) (Prod.ext ?_ (funext fun b => ?_)) <;> refine congrArg coords.symm (funext fun a => ?_)
  · have := b.isLt; have := a.isLt
    rw [dif_pos (by omega)]; exact at' (.inl (b, a)) _ _ rfl
  · have := a.isLt
    rw [dif_pos (by omega)]; exact at' (.inr (.inl a)) _ _ rfl
  · have := b.isLt; have := a.isLt
    rw [dif_pos (by omega)]; exact at' (.inr (.inr (b, a))) _ _ (by simp only [spotNo]; omega)
theorem masks_eq : masksOf h o = Joined.auth (entryFrom (told o) (kept h o)).k := by
  rw [← auth_at, masksOf]
  refine congrArg authOf (funext fun i => ?_)
  rcases spotAt i with ⟨b, a⟩ | l | ⟨b, a⟩ <;> rfl
/-- A row of the code, numbered by ix, is the model's row if their ties agree. -/
theorem held_eq {n w ι} (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size) (r) (ix : ι → Fin w) {tie : ι → Fp}
    (e : ∀ i, told o (.tie (.mask (ρ r) ((ix i).cast (hw r)))) = tie i) :
    let x := (rowsOf h o w ρ hw).held h.least r
    (x.1, x.2.1 ∘ ix, x.2.2 ∘ ix) = Joined.held h.least (rowFrom (kept h o) (ρ r) (fun i => (ix i).cast (hw r)) tie) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [RowsOf.held, rowsOf, Function.comp, e, Joined.held, Joined.values, rowFrom]
  · simp only [RowsOf.held, rowsOf, Function.comp, e, Joined.held, Joined.tags, rowFrom, Algebra.smul_def]
variable (z : ∀ x : Lab, x.round k = 0 → told o x = 0)
include z
theorem key_rows (b) : keyRows h o b = Joined.keyRow h.least ((entryFrom (told o) (kept h o)).key b) := by
  have e := held_eq (h := h) (o := o) (w := 9) .key (fun _ => rfl) b keyIx
    (tie := Sum.elim (tiesOf (told o) (.key b) (keyIx ∘ .inl)) 0) fun
      | .inl _ => rfl
      | .inr a => z _ (by have := a.isLt; simp [Lab.round, Mask.round, RowId.at, keyIx])
  have three (v : Fin 9 → F) : (fun i : Fin 3 => ∑ a : Fin 3, basis a * v (![6, 0, 3] i + a.castLE (by norm_num))) =
      ![∑ a, basis a * (v ∘ keyIx) (.inl (.inr a)), ∑ a, basis a * (v ∘ keyIx) (.inr a), ∑ a, basis a * (v ∘ keyIx) (.inl (.inl a))] := by
    funext i; fin_cases i <;> simp only [Fin.sum_univ_three] <;> rfl
  show _ = Joined.keyRow _ (rowFrom (kept h o) (.key b) keyIx _)
  rw [Joined.keyRow, ← show _ = Joined.held _ (rowFrom (kept h o) (.key b) keyIx _) from e]
  exact Prod.ext rfl (Prod.ext (three _) (three _))
theorem conversion_eq (g) : conversionOf h o g = Joined.held h.least ((moveFrom (told o) (kept h o)).tie g) := by
  have ix : ⇑(finSumFinEquiv (m := 5 * 256) (n := 3)) = tieIx := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [conversionOf, numbered, ix]
  exact held_eq (w := 1283) .tie (fun _ => rfl) g tieIx fun
    | .inl _ => rfl
    | .inr a => z _ (by simp [Lab.round, Mask.round, RowId.at, tieIx])
theorem omega_eq (g) : (rowsOf h o 3 .omega).held h.least g = Joined.held h.least ((moveFrom (told o) (kept h o)).ω g) :=
  held_eq (w := 3) .omega (fun _ => rfl) g id fun _ => z _ rfl
omit z in
theorem out_slots {S : Type} [AddCommGroup S] [Module Fp S] (w : Fin 3201 → S) : outSlots w = Joined.coefficients (w ∘ gateIx) := by
  have at' (i : ℕ) (x) (e : i = (gateIx x).val) : w (.ofNat _ i) = w (gateIx x) :=
    congrArg w (Fin.ext (by subst e; exact Nat.mod_eq_of_lt (gateIx x).isLt))
  funext x
  rcases x with (c | c) | c | i | _
  · exact congrArg (Proof.intt · _) (funext fun i => at' _ (.inl (.inl _)) (by simp [gateIx, finProdFinEquiv]; omega))
  · exact congrArg (Proof.intt · _) (funext fun i => at' _ (.inl (.inr _)) (by simp [gateIx, finProdFinEquiv]; omega))
  · have := c.isLt
    exact congrArg₂ Proof.intt (funext fun i => at' _ (.inr (.inl i)) (by simp [gateIx, Fin.divNat])) (Fin.ext (Nat.mod_eq_of_lt this))
  · exact at' _ (.inr (.inr (.inl i))) rfl
  · exact at' _ (.inr (.inr (.inr ()))) rfl
theorem attempt_eq (a) : attemptOf h o a = Joined.attempt h.least (liveFrom (told o) (kept h o) a) := by
  have tags {n w ι} (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size) (r) (ix : ι → Fin w) {tie : ι → Fp}
      (e : ∀ i, told o (.tie (.mask (ρ r) ((ix i).cast (hw r)))) = tie i) :
      ((rowsOf h o w ρ hw).share r).2 ∘ ix = (Joined.tags (rowFrom (kept h o) (ρ r) (fun i => (ix i).cast (hw r)) tie)).2 :=
    congrArg (·.2.2) (held_eq (h := h) ρ hw r ix e)
  have digit (g i) : told o (.tie (.mask (.digit a g) i)) = 0 := z _ rfl
  have cover (g) : told o (.tie (.mask (.cover a g) 0)) = if g.val < 3 then 0 else told o (.tie (.mask (.cover a g) 0)) := by
    split_ifs with c
    exacts [z _ (by simp [Lab.round, Mask.round, RowId.at, c]), rfl]
  unfold attemptOf Joined.attempt
  refine Prod.ext (Prod.ext (funext fun x => ?_) (Prod.ext ?_ (funext fun j => Prod.ext rfl ?_))) 
    (Prod.ext ?_ (funext fun i => ?_))
  · rcases x with g | _ | _
    · exact Prod.ext rfl (tags (.digit a) (fun _ => rfl) g id (digit g))
    · exact Prod.ext rfl ((out_slots _).trans (congrArg _ (tags (fun _ : Fin 1 => .gate a) (fun _ => rfl) 0 gateIx fun _ => rfl)))
    · exact Prod.ext rfl (tags (fun _ : Fin 1 => .cell a) (fun _ => rfl) 0 id fun _ => rfl)
  · refine congrArg coords.symm (funext fun l => ?_)
    simp [Joined.values, liveFrom, rowFrom, rowsOf]
  · exact congrFun (tags (.cover a) (fun _ => rfl) j (fun _ : Unit => 0) fun _ => cover j) ()
  · dsimp only
    rw [out_slots]
    refine congrArg Joined.coefficients (funext fun i => ?_)
    simp only [Function.comp, Joined.values, liveFrom, rowFrom, rowsOf, tiesOf, Fin.cast_eq_self]
  · simp [Joined.values, liveFrom, rowFrom, rowsOf]
omit z
theorem auth_add (x y : Box.Auth Fp) : Joined.auth (fun p => x p + y p) = Joined.auth x + Joined.auth y := by
  refine Prod.ext (funext fun b => ?_) (Prod.ext ?_ (funext fun b => ?_)) <;> exact map_add coords.symm _ _
theorem points_eq (x : Points) : Wire.authOf (List.ofFn x.1) = Joined.auth fun p => Join.upPlaces (dealt x).1 (.inl p) := by
  have gen (v : List Fp) : Wire.authOf v = authOf (chunk 5895 v 0) := rfl
  rw [← auth_at, gen]
  refine congrArg authOf (funext fun i => ?_)
  have := i.isLt
  simp only [chunk, Join.upPlaces, Sum.map_inl, Proof.Names.spotNo_at, dealt]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  exact congrArg x.1 (Fin.ext (by simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]; omega))
variable {Z C R} {t : Job Z C R}
theorem wide_eq (x : Points) : wideOf x.2 = Join.upMv (dealt x).2 := rfl
theorem made_points {ρ} (e : t.kind = .make ρ) (x : Points) :
    (Wire.authOf (List.ofFn x.1) + (madeOf h o).2, wideOf x.2) = dealtOf t (told o) (dealt x) := by
  simp only [dealtOf, e, madeOf]
  rw [points_eq, auth_at fun p => told o (.Δ p), auth_add, wide_eq]
theorem moved_points {S a b ρ} (e : t.kind = .hand S a b ρ) (x : Points) :
    (Wire.authOf (List.ofFn x.1) + (movedOf h o).2, wideOf x.2) = dealtOf t (told o) (dealt x) := by
  simp only [dealtOf, e, movedOf, add_zero]
  rw [points_eq, wide_eq]
theorem tilde_eq (x) : numbered (finSumFinEquiv (m := 5) (n := 3))
    ((rowsOf h o 8 fun i : Fin (256 * 2) => .tz (i.divNat, i.modNat)).held h.least (finProdFinEquiv x)) =
      Joined.held h.least ((teeFrom (told o) (kept h o)).tz x) := by
  have ix : ⇑(finSumFinEquiv (m := 5) (n := 3)) = tzIx := funext fun | .inl _ => rfl | .inr _ => rfl
  have back : ((finProdFinEquiv x).divNat, (finProdFinEquiv x).modNat) = x := finProdFinEquiv.symm_apply_apply x
  generalize finProdFinEquiv x = i at back ⊢
  subst back
  rw [numbered, ix]
  exact held_eq (w := 8) (fun i : Fin (256 * 2) => .tz (i.divNat, i.modNat)) (fun _ => rfl) i tzIx fun _ => rfl
theorem bits_eq : (rowsOf h o 2 fun _ : Fin 1 => .bits).held h.least 0 = Joined.held h.least (teeFrom (told o) (kept h o)).bits :=
  held_eq (w := 2) (fun _ : Fin 1 => .bits) (fun _ => rfl) 0 id fun _ => rfl
theorem live_iff {nb a} : a ∈ (batchOf h o nb).2 ↔ a.1.val < nb ∧ (takenBy (told o) a).isSome := by
  simp only [batchOf, List.mem_filter, decide_eq_true_eq]
  exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
theorem pub_eq (nb a) : (batchOf h o nb).1.pub a = let y := liveFrom (told o) (0 : Layout.Out → Fp) a
    (fun k => Joined.coefficients y.test.tie (.inl (.inl k)), fun k => Joined.coefficients y.test.tie (.inl (.inr k))) := by
  have e : (liveFrom (told o) (0 : Layout.Out → Fp) a).test.tie = (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 ∘ gateIx := rfl
  dsimp only
  rw [e, ← out_slots]
  simp only [batchOf, outSlots, Sum.elim_inl, Sum.elim_inr]
theorem outputs : Outputs := fun Z C R t G r c g h o reach => by
  have z := (fine_rounds r c g).reaches reach
  clear reach
  generalize kindOf t = k at z
  dsimp only
  split
  · rename_i e
    refine ⟨?_, made_points e⟩
    simp only [keyingOf, e, madeOf, ← conversion_eq z, ← omega_eq z, ← tilde_eq, ← bits_eq]
  · rename_i e
    refine ⟨?_, moved_points e⟩
    simp only [keyingOf, e, movedOf, ← conversion_eq z, ← omega_eq z, ← key_rows z, ← masks_eq]
  · rename_i K e
    have live (a : Slot) (f) : Joined.attemptsOf t (told o) f a =
        if a.1.val < K / 4 ∧ (takenBy (told o) a).isSome then some (liveFrom (told o) f a) else none := by
      simp only [Joined.attemptsOf, e, batchFrom]
      by_cases b : a.1.val < K / 4 <;> cases takenBy (told o) a <;> simp [b]
    simp only [Joined.batchOf, e, live_iff, pub_eq]
    refine ⟨masks_eq, funext (key_rows z), fun a => by rw [Live, live]; split_ifs <;> simp [*], fun a ha => ?_⟩
    simp only [pubOf, live, if_pos ha, Option.elim, and_true]
    exact attempt_eq z a
section Row
variable (V : View) (r : Moulin.Proof.Row) (caps : r.cap0 = V.r.cap0 ∧ r.cap1 = V.r.cap1)
theorem round_row (c a) : ∀ j l, View.round { V with r } c a j l = V.round c a j l
  | j, x :: y :: l => by rw [View.round, View.round, round_row c a (j + 1) l]; rfl
  | _, [] | _, [_] => by simp only [View.round]
theorem sets_row (i c) : ∀ n T, View.sets { V with r } i c n T = V.sets i c n T
  | 0, _ => by rw [View.sets, View.sets]; rfl
  | n + 1, T => by simp only [View.sets, sets_row i c n]; rfl
include caps
theorem segs_row (c n) : View.segs { V with r } c n = V.segs c n := by
  induction n with
  | zero => cases c <;> first | rfl | simp only [View.segs, View.start, View.cap, caps.1, caps.2]; rfl
  | succ n ih => rw [View.segs, View.segs, ih, round_row]
theorem told_row (deals : V.k.Deals) {x} (hx : V.Shows x) : View.told { V with r } x = V.told x := by
  have less (c) : View.less { V with r } c = V.less c := by rw [View.less, View.less, segs_row V r caps]
  have cap : View.cap { V with r } = V.cap := funext fun x => by simp only [View.cap, caps.1, caps.2]
  have no (b) : ¬ V.k.Block b := fun ⟨_, e, _⟩ => by rcases deals with d | d <;> rw [d] at e <;> cases e
  have s : View.s { V with r } = V.s := rfl
  rcases x with m | c | _ | _ | _ | _
  · refine congrArg (· - cell m) ?_
    rcases m with _ | ⟨ρ, i⟩ | β | τ | τ | _ | _ | _
    · rfl
    · cases ρ with
      | gate | cell | digit | cover => exact absurd hx.1 (no _)
      | bits =>
        refine congrArg (Moulin.Engine.nth · _) (funext fun x => ?_)
        rw [View.passes, View.passes, less, less, cap]
      | _ => rfl
    · cases β with
      | round c a j s => simp only [View.tiedTo, View.blinded, segs_row V r caps]
      | join => simp only [View.tiedTo, View.blinded, sets_row]
      | _ => rfl
    · cases τ with
      | gm => simp only [View.tiedTo, s]
      | lc => exact absurd hx.1 (no _)
    · cases τ with
      | gm => simp only [View.tiedTo, s]
      | lc => exact absurd hx.1 (no _)
    · exact absurd hx.1 (no _)
    · simp only [View.tiedTo]
    · simp only [View.tiedTo]
  · exact less _
  all_goals rfl
omit caps in
theorem steps_row {G : Setup} (P : Placing) (dst) : ∀ f n (V : View), r.cap0 = V.r.cap0 ∧ r.cap1 = V.r.cap1 → V.k.Deals →
    steps (G := G) P dst f n { V with r } = steps P dst f n V
  | 0, _, _, _, _ => rfl
  | f + 1, n, V, caps, deals => by
    rw [steps, steps]
    refine congrArg₂ _ (List.map_congr_left fun x hx => congrArg (P.form V.k) (told_row V r caps deals ?_)) (funext fun h => ?_)
    · exact (Proof.Names.mem_order (V := { V with r }).1 hx).1
    · exact if_congr Iff.rfl (steps_row P dst f (n + 1) (V.hear _ _) caps deals) rfl
end Row
theorem caps_row (s) : (row s).cap0 = (row .large).cap0 ∧ (row s).cap1 = (row .large).cap1 := by
  cases s <;> simp only [row, Moulin.Proof.Class.row, and_self]
theorem sizes_eq : Sizes := ⟨rfl, funext fun | .small => rfl | .large => rfl, fun G k s deals => funext₂ fun c g =>
  if_congr Iff.rfl (steps_row (row s) _ _ _ _ (view₀ k (row .large) c g) (caps_row s) deals) rfl⟩
theorem dealing [Ext] : Dealing := fun G D j ρ k r dst ω read why keep a b least wide n f f' p p' hk deals hL dst' few len e e' i lo hi => by
  have points {m w} {x : Fin w → ZMod m} {f p} (e : shareOut x (G.t ρ) n f = .ok p) :
      p (G.point i - 1) = x + ∑ e ∈ range (G.t ρ - 1), (G.point i : ZMod m) ^ (e + 1) • Moulin.Engine.nth (higher m w (G.t ρ) f) e := by
    rw [shareOut_eq] at e
    split_ifs at e
    cases e
    dsimp only
    rw [if_pos (by omega), Nat.sub_add_cancel lo, ← sum_range_reflect]
    refine congrArg _ (sum_congr rfl fun e he => ?_)
    have := mem_range.1 he
    rw [Moulin.Engine.nth, dif_pos (by omega), higher, show G.t ρ - 1 - (G.t ρ - 1 - 1 - e) = e + 1 by omega,
      show G.t ρ - 1 - 1 - e = G.t ρ - 2 - e by omega]
  have along {α β} [Zero α] [Zero β] (v : Fin 127 → α) (φ : α → β) (zero : φ 0 = 0) (e) :
      Moulin.Engine.nth (fun e => φ (v e)) e = φ (Moulin.Engine.nth v e) := by
    unfold Moulin.Engine.nth; split_ifs
    exacts [rfl, zero.symm]
  rw [dealt, points e, points e', Scene.dealing, dst']
  refine Prod.ext (funext fun x => ?_) (funext fun l => ?_)
  · have use : (k.base (x.map spotAt id)).Uses k := by
      generalize x.map spotAt id = y
      cases k with
      | keygen => exact .inl rfl
      | batch => exact absurd deals (by simp [Kind.Deals])
      | reshare =>
        rcases y with (y | y | y) | y
        exacts [nofun, ⟨trivial, by simp [RowId.first, RowId.size]⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨rfl, _, rfl⟩)]
    have mask : D.share j (fun v => (a ++ b).getD (place k v) 0) (Moulin.Engine.base D.L D.t x) = a.getD (k.address (k.base (x.map spotAt id))) 0 := by
      simp only [Scene.share, Moulin.Engine.base, Moulin.Engine.one, Moulin.Engine.Form.on, hL, Placing.layout, ite_self, add_zero, Pi.single_apply, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, (place_spot hk use).1]
      rw [List.getD_append _ _ _ _ (len ▸ address_below hk use)]
    simp only [Option.elim, mask, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, keyRun, Equiv.symm_apply_apply, Moulin.Engine.node]
    refine congrArg _ (sum_congr rfl fun e _ => congrArg _ ?_)
    exact (congrFun (along (higher P 5901 (G.t ρ) f) (fun v x => v (finSumFinEquiv (m := 5895) (n := 6) x)) rfl e) x).symm
  · simp only [Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Moulin.Engine.nodeq]
theorem testing : Testing := by
  refine ⟨fun O t g => ?_, fun O t x g e => ?_, fun G ρ l n sums lists points => ?_⟩
  · simp only [dealWeights, uniform, List.range', List.mapM_cons, List.mapM_nil, List.ofFn_succ, List.ofFn_zero, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
    cases draw P 5895 (t.stream O 1 0) <;> cases draw P 5895 (t.stream O 2 0) <;> cases draw P 5895 (t.stream O 3 0) <;>
      cases draw P 5895 (t.stream O 4 0) <;> cases draw P 5895 (t.stream O 5 0) <;> cases draw P 5895 (t.stream O 6 0) <;>
      simp [Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  · rw [testValues, e]
    refine congrArg (fun y => Except.ok (packMod y)) (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    have : i < 6 := by simpa using h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, said, dealt]
    refine congrArg₂ (· + ·) (congrArg x.1 (Fin.ext ?_)) (sum_congr rfl fun p _ => congrArg _ (congrArg x.1 (Fin.ext rfl)))
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_ofNat]; omega
  have mem (c) : c ∈ Icc 1 n ↔ ∃ i ∈ G.on ρ, G.point i = c := by rw [← points, mem_image]
  have len : (l.values P 0 ++ l.listed P 1).length / 6 = n + 1 := by rw [List.length_append, sums, lists]; omega
  have at0 (k : Fin 6) : (l.values P 0 ++ l.listed P 1).getD (6 * 0 + k) 0 = (l.values P 0).getD k 0 := by
    rw [mul_zero, zero_add, List.getD_append _ _ _ _ (by rw [sums]; exact k.isLt)]
  have at' (c) (hc : 1 ≤ c) (k : Fin 6) : (l.values P 0 ++ l.listed P 1).getD (6 * c + k) 0 = (l.listed P 1).getD (6 * (c - 1) + k) 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega), sums]; congr 1; omega
  rw [testDegree, check, len]
  refine (show _ ↔ _ from ⟨fun h => by_contra fun c => (by rw [if_neg c] at h; cases h), fun h => if_pos h⟩).trans ⟨fun h k => ?_, fun h k hk => ?_⟩
  · obtain ⟨F, deg, ev⟩ := h k k.isLt
    refine ⟨F, deg, (Nat.cast_zero (R := Fp) ▸ ev 0 (by omega)).trans (at0 k), fun i hi => ?_⟩
    have := mem_Icc.1 ((mem _).2 ⟨i, hi, rfl⟩)
    exact (ev _ (by omega)).trans (at' _ this.1 k)
  · obtain ⟨F, deg, zero, ev⟩ := h ⟨k, hk⟩
    refine ⟨F, deg, fun c hc => ?_⟩
    rcases Nat.eq_zero_or_pos c with rfl | pos
    · exact (Nat.cast_zero (R := Fp) ▸ zero).trans (at0 ⟨k, hk⟩).symm
    · obtain ⟨i, hi, rfl⟩ := (mem c).1 (mem_Icc.2 ⟨pos, by omega⟩)
      exact (ev i hi).trans (at' _ pos ⟨k, hk⟩).symm
end Refine.MoulinUnaided.Runs
