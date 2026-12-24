import LedgerRules.RelayLaws
/-! nw = words a stamp was proved on. -/
namespace LedgerRules.Relay
variable {α : Type} (nw : α → Nat) (live : Nat → Bool) (ok : Item α → Bool) (la : Item α → Nat)
def sz (x : Item α) : Nat := (x.keys.filter live).length
def whole (x : Item α) : Bool := ok x && x.keys.all live
def keeps (x : Item α) : Bool := ok x && !x.keys.all live && decide (2 ≤ sz live x ∧ nw x.val ≤ 2 * sz live x ∧ x.bytes ≤ 64000 * sz live x)
def thin (x : Item α) : Item α := { x with keys := x.keys.filter live, u := sz live x, w := sz live x, t := sz live x, fee := 2 * sz live x - 3, aged := true, last := la x }
def stay (p : Pool α) : Pool α := ⟨p.l.filter (whole live ok) ++ (p.l.filter (keeps nw live ok)).map (thin live la), 1⟩
def dropAll (p : Pool α) : Pool α := tip p (whole live ok)
def Shape (l : List (Item α)) : Prop := ∀ x ∈ l, x.keys.length ≤ x.u ∧ nw x.val ≤ 2 * x.u
def Fresh (x : Item α) : Prop := x.aged = false ∧ x.u = x.w ∧ x.fee + 1 ≤ 2 * x.w
variable {nw live ok la}
theorem clash_iff (x y : Item α) : clash x y = false ↔ ∀ k ∈ y.keys, k ∉ x.keys := by simp [clash]
theorem clash_mono {x y x' y' : Item α} (h : clash x y = false) (a : x'.keys ⊆ x.keys) (b : y'.keys ⊆ y.keys) : clash x' y' = false :=
  (clash_iff _ _).2 fun k m n => (clash_iff _ _).1 h k (b m) (a n)
theorem thin_sub (x : Item α) : (thin live la x).keys ⊆ x.keys := List.filter_sublist.subset
theorem apart {l : List (Item α)} (d : l.Pairwise fun a b => clash a b = false) {x y} (hx : x ∈ l) (hy : y ∈ l) (n : x ≠ y) : clash x y = false := by
  induction l with
  | nil => cases hx
  | cons z t ih =>
    have c := List.pairwise_cons.1 d
    rcases List.mem_cons.1 hx with rfl | mx <;> rcases List.mem_cons.1 hy with rfl | my
    · exact absurd rfl n
    · exact c.1 _ my
    · rw [clash_symm]; exact c.1 _ mx
    · exact ih c.2 mx my
theorem size_stay (l : List (Item α)) (s : Shape nw l) : size (l.filter (whole live ok)) + size ((l.filter (keeps nw live ok)).map (thin live la)) ≤ size l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have := ih fun y m => s y (List.mem_cons_of_mem _ m); have := (s x (by simp)).1
    have b : (thin live la x).u ≤ x.keys.length := List.length_filter_le _ _
    have e : whole live ok x = true → keeps nw live ok x = false := by unfold whole keeps; cases ok x <;> cases x.keys.all live <;> simp
    cases hw : whole live ok x <;> cases hk : keeps nw live ok x <;> simp only [List.filter_cons, hw, hk, List.map_cons, size_cons, ite_true, Bool.false_eq_true, ite_false] <;> first | omega | (rw [e hw] at hk; cases hk)
theorem keeps_spec {x : Item α} (h : keeps nw live ok x = true) : x.keys.all live = false ∧ 2 ≤ sz live x ∧ nw x.val ≤ 2 * sz live x ∧ x.bytes ≤ 64000 * sz live x := by
  unfold keeps at h; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h; exact ⟨h.1.2, h.2⟩
theorem stay_inv {p : Pool α} (I : Inv top p) (s : Shape nw p.l) : Inv top (stay nw live ok la p) ∧ Shape nw (stay nw live ok la p).l := by
  have th : ∀ y ∈ (p.l.filter (keeps nw live ok)).map (thin live la), ∃ x ∈ p.l, keeps nw live ok x = true ∧ y = thin live la x := fun y m => by
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m; exact ⟨x, (List.mem_filter.1 mx).1, (List.mem_filter.1 mx).2, rfl⟩
  refine ⟨⟨?_, fun y m => ?_, ?_, ?_, by simp [stay]⟩, fun y m => ?_⟩
  · have := size_stay (live := live) (ok := ok) (la := la) p.l s; have := I.cap; simp only [stay, size_app]; omega
  · rcases List.mem_append.1 m with m | m
    · exact I.wf y (List.mem_filter.1 m).1
    · obtain ⟨x, mx, k, rfl⟩ := th y m; have k := keeps_spec k; have w := I.wf x mx; have := (s x mx).1
      have b : sz live x ≤ x.keys.length := List.length_filter_le _ _
      simp only [thin, top, Item.c, ite_true] at w ⊢; omega
  · refine List.pairwise_append.2 ⟨I.ord.filter _, List.pairwise_map.2 ((I.ord.filter _).imp fun _ => Nat.le_refl _), fun a ma b mb => ?_⟩
    obtain ⟨x, _, _, rfl⟩ := th b mb; exact (I.wf a (List.mem_filter.1 ma).1).2.2.2.2
  · refine List.pairwise_append.2 ⟨I.dis.filter _, List.pairwise_map.2 ((I.dis.filter _).imp fun h => clash_mono h (thin_sub _) (thin_sub _)), fun a ma b mb => ?_⟩
    obtain ⟨x, mx, k, rfl⟩ := th b mb; have ma := List.mem_filter.1 ma
    refine clash_mono (apart I.dis ma.1 mx fun e => ?_) (List.Subset.refl _) (thin_sub _)
    have := (keeps_spec k).1; have w := ma.2; rw [e] at w; simp only [whole, this, Bool.and_false] at w; cases w
  · rcases List.mem_append.1 m with m | m
    · exact s y (List.mem_filter.1 m).1
    · obtain ⟨x, mx, k, rfl⟩ := th y m; exact ⟨Nat.le_refl _, (keeps_spec k).2.2.1⟩
theorem stay_mem {p : Pool α} (I : Inv top p) (s : Shape nw p.l) : (p.l.map (·.bytes)).sum ≤ 64000000 ∧ (p.l.map fun x => nw x.val).sum ≤ 2000 := by
  have : ∀ l : List (Item α), Shape nw l → (l.map fun x => nw x.val).sum ≤ 2 * size l := fun l h => by
    induction l with
    | nil => simp
    | cons x t ih => have := (h x (by simp)).2; have := ih fun y m => h y (List.mem_cons_of_mem _ m); simp only [List.map_cons, List.sum_cons, size_cons]; omega
  have a := this p.l s; have b := I.cap; have c := (memory I).2
  simp only [top] at b c; omega
theorem cls_pos {f s} (h : 1 ≤ topCls f s) : 2 ≤ s ∧ 2 * s ≤ f + 2 ∧ 2 ≤ topCls f s := by
  unfold topCls at h ⊢; split at h; · omega
  rename_i c; rw [ite_eq_right c]; have := (Nat.le_log2 (n := s) (k := 1) (by omega)).2 (by omega); omega
theorem wt_app (a b : List (Item α)) : wt (a ++ b) = wt a + wt b := by simp [wt]
theorem fees_app (a b : List (Item α)) : fees (a ++ b) = fees a + fees b := by simp [fees]
/-- an admitted fresh stamp is at least as large as its rivals together -/
theorem large {h} {p : Pool α} {x p' out} (I : Inv top p) (f : Fresh x) (o : offer top h p x = .ok (p', out)) : wt (p.l.filter (clash x)) ≤ x.w ∧ pad p x = x ∧ 2 ≤ x.c top := by
  obtain ⟨a, k, e, A⟩ := offer_ok o
  have c : 1 ≤ topCls x.fee (max x.w (wt (p.l.filter (clash x)))) := by have := A.wf.2.2.2.1; have := I.fl.1; simp only [Item.c, pad, f.1, top] at *; simp at *; omega
  have d := cls_pos c; have := f.2.2
  have w : wt (p.l.filter (clash x)) ≤ x.w := by omega
  have s := size_wt (l := p.l.filter (clash x)) fun y m => (I.wf y (List.mem_filter.1 m).1).2.2.2.1.2.1
  have := f.2.1
  refine ⟨w, by unfold pad; rw [Nat.max_eq_left w, Nat.max_eq_left (by omega)], ?_⟩
  rw [Nat.max_eq_left w] at d; simp only [Item.c, f.1, top]; simpa using d.2.2
theorem fit_pre (a b : List (Item α)) (r) : ∃ c, (fit r (a ++ b)).1 = (fit r a).1 ++ c ∧ c ⊆ b := by
  induction a generalizing r with
  | nil => exact ⟨(fit r b).1, by simp [fit], fun y m => by rw [← (fit_spec b r).1]; exact List.mem_append_left _ m⟩
  | cons y t ih =>
    simp only [List.cons_append, fit]; split
    · obtain ⟨c, e, s⟩ := ih (r - y.u); exact ⟨c, by simp [e], s⟩
    · exact ⟨[], rfl, by simp⟩
/-- on one state: W the current pool, T the thinned stamps behind it -/
theorem offer_thinned {h fl} {W T : List (Item α)} {x p' out} (I : Inv top ⟨W ++ T, fl⟩) (t : ∀ y ∈ T, y.aged = true) (f : Fresh x) (o : offer top h ⟨W ++ T, fl⟩ x = .ok (p', out)) :
    ∃ r T', offer top h ⟨W, fl⟩ x = .ok r ∧ p'.l = r.1.l ++ T' ∧ T' ⊆ T := by
  obtain ⟨w, e, c⟩ := large I f o
  simp only [List.filter_append, wt_app] at w
  have s := size_wt (l := W.filter (clash x)) fun y m => (I.wf y (List.mem_append_left _ (List.mem_filter.1 m).1)).2.2.2.1.2.1
  have e' : pad ⟨W, fl⟩ x = x := by have := f.2.1; unfold pad; rw [Nat.max_eq_left (by simp only; omega), Nat.max_eq_left (by simp only; omega)]
  have z : (T.filter (!clash x ·)).filter (x.c top ≤ ·.c top) = [] := List.filter_eq_nil_iff.2 fun y m => by
    have : y.c top = 1 := by simp [Item.c, t y (List.mem_filter.1 m).1]
    simp only [this, decide_eq_true_eq]; omega
  rw [offer_def] at o ⊢; dsimp only at o ⊢; rw [e] at o; rw [e']
  simp only [List.filter_append, z, List.append_nil, fees_app, List.any_append] at o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  split at o; · cases o
  rename_i h1 h2 h3 h4 h5
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (fun g => h4 (by
    rcases g with g | g | g | g
    · exact .inl g
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by simp only [g, Bool.true_or])))
    · exact .inr (.inr (.inr g)))), ite_eq_right h5]
  obtain ⟨k, ek, sk⟩ := fit_pre ((W.filter (!clash x ·)).filter (·.c top < x.c top)) ((T.filter (!clash x ·)).filter (·.c top < x.c top)) (top.cap - size ((W.filter (!clash x ·)).filter (x.c top ≤ ·.c top)) - x.u)
  refine ⟨_, k, rfl, ?_, fun y m => (List.mem_filter.1 (List.mem_filter.1 (sk m)).1).1⟩
  cases o; simp only [ek]; simp
theorem aged_replaced {h} {p : Pool α} {x y : Item α} {s} (I : Inv top p) (m : y ∈ p.l) (ty : y.aged = true ∧ y.u = s ∧ y.w = s ∧ y.fee = 2 * s - 3 ∧ 2 ≤ s ∧ y.keys ≠ [])
    (fx : x.aged = false ∧ x.u = s ∧ x.w = s ∧ 2 * s ≤ x.fee + 2 ∧ x.bytes ≤ 64000 * s ∧ h + 3 ≤ x.last) (k : ∀ a, a ∈ x.keys ↔ a ∈ y.keys) :
    offer top h p x = .error .full ∨ ∃ r, offer top h p x = .ok r ∧ x ∈ r.1.l := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ty.2.2.2.2.2
  have cy : clash x y = true := by simp only [clash, List.any_eq_true]; exact ⟨q, hq, by simpa using (k q).2 hq⟩
  have n : p.l.filter (clash x) = [y] := by
    obtain ⟨a, b, e⟩ := List.append_of_mem m; have d := I.dis; rw [e] at d ⊢
    have d := List.pairwise_append.1 d; have d2 := List.pairwise_cons.1 d.2.1
    have sub : x.keys ⊆ y.keys := fun a h => (k a).1 h
    rw [List.filter_append, List.filter_cons, ite_eq_left cy, List.filter_eq_nil_iff.2 fun z mz => by simp [clash_mono (clash_symm z y ▸ d.2.2 z mz y (by simp)) sub (List.Subset.refl _)],
      List.filter_eq_nil_iff.2 fun z mz => by simp [clash_mono (d2.1 z mz) sub (List.Subset.refl _)]]; rfl
  have e : pad p x = x := by unfold pad; rw [n, Nat.max_eq_left (by simp; omega), Nat.max_eq_left (by simp; omega)]
  have w := I.wf y m
  have c : 2 ≤ x.c top := by
    simp only [Item.c, fx.1, top, fx.2.2.1]; refine (cls_pos ?_).2.2; unfold topCls; rw [ite_eq_right (by omega)]; omega
  have cy1 : y.c top = 1 := by simp [Item.c, ty.1]
  have kx : x.keys ≠ [] := List.ne_nil_of_mem ((k q).2 hq)
  have U : top.U = 500 ∧ top.W = 500 ∧ top.β = 64000 ∧ top.m = 0 ∧ top.k = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [offer_def]; dsimp only; rw [e, n]
  rw [ite_eq_right (by simp only [kx, U.2.2.1, fx.2.1]; simp; omega), ite_eq_right (by rw [U.2.2.2.1]; omega), ite_eq_right (by omega), ite_eq_right (by simp [fees, cy1, U.2.2.2.1]; omega)]
  split; · exact .inl rfl
  exact .inr ⟨_, rfl, by simp⟩
/-- for offers: a held stamp stays, or a fresh rival at least as large took its place, or the pool is full -/
theorem held_offer {h} {p : Pool α} {x p' out y} (I : Inv top p) (f : Fresh x ∨ x.aged = true) (o : offer top h p x = .ok (p', out)) (m : y ∈ p.l) :
    (clash x y → x.aged = false ∧ y.w ≤ x.w) ∧ (y ∈ p'.l ∨ clash x y ∨ 1000 < hi top (y.c top) p'.l + 500) := by
  refine ⟨fun c => ?_, stays I o m⟩
  rcases f with f | f
  · have := (large I f o).1; obtain ⟨a, b, e⟩ := List.append_of_mem (List.mem_filter.2 ⟨m, c⟩); rw [e, wt_app, wt_cons] at this; exact ⟨f.1, by omega⟩
  · have := (paid o).2 y m c; have := (I.wf y m).2.2.2.2; have : (pad p x).c top = 1 := by simp [Item.c, pad, f]
    omega
def sm (f : Item α → Nat) (l : List (Item α)) : Nat := (l.map f).sum
theorem sm_cons (f : Item α → Nat) (x l) : sm f (x :: l) = f x + sm f l := by simp [sm]
theorem same {h} {p : Pool α} {x p' out} (I : Inv top p) (f : Fresh x ∨ x.aged = true) (o : offer top h p x = .ok (p', out)) : pad p x = x ∧ (x.aged = true → p.l.filter (clash x) = []) := by
  have n : x.aged = true → p.l.filter (clash x) = [] := fun a => List.filter_eq_nil_iff.2 fun y m c => by have := ((held_offer I f o m).1 c).1; rw [a] at this; cases this
  rcases f with f | f
  · exact ⟨(large I f o).2.1, n⟩
  · exact ⟨by simp [pad, n f], n⟩
/-- hosts at 64 and wide items: at most seven in a template -/
theorem seven {σ} {step : σ → Item α → Option σ} (l : List (Item α)) (s) : (tmpl step 500 s l).countP (64 ≤ ·.t) ≤ 7 := by
  have : ∀ k : List (Item α), 64 * k.countP (64 ≤ ·.t) ≤ tw k := fun k => by
    induction k with
    | nil => simp
    | cons y r ih => rw [List.countP_cons, tw_cons]; split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega
  have := this (tmpl step 500 s l); have := (tmpl_ok (step := step) l 500 s).1; omega

/-! a guard is a test before offer -/
def offerG (γ : Pool α → Item α → Bool) (h : Nat) (p : Pool α) (x : Item α) : Except No (Pool α × List (Item α)) := if γ p x then offer top h p x else .error .rival
/-- every law on an admission or a refusal for room carries over, for any guard -/
theorem g_ok {γ h} {p : Pool α} {x} : (∀ r, offerG γ h p x = .ok r → offer top h p x = .ok r ∧ γ p x = true) ∧ (offerG γ h p x = .error .full → offer top h p x = .error .full) := by
  unfold offerG; split
  · rename_i g; exact ⟨fun _ o => ⟨o, g⟩, id⟩
  · exact ⟨fun _ o => (nomatch o), fun o => nomatch o⟩
def pay' (m : Nat) (leaf := 162300) : Par := { pay m leaf with W := 1024 }
def tW (cells body sec outs : Nat) : Nat := max (max 65 (up cells 4)) (max (up body 3800) (max (up sec 3900) outs))
def tOf (x : Bool × Nat × Nat × Nat × Nat) : Nat := if x.1 then tW x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 else units x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
theorem share_fit (l : List (Bool × Nat × Nat × Nat × Nat)) : let r := (l.map tOf).sum
    65 * l.countP (·.1) ≤ r ∧ (l.map (·.2.1)).sum ≤ 4 * r ∧ (l.map (·.2.2.1)).sum ≤ 3800 * r ∧ (l.map (·.2.2.2.1)).sum ≤ 3900 * r ∧ (l.map (·.2.2.2.2)).sum ≤ r := by
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨b, x⟩ := x
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at *; generalize (t.map tOf).sum = r at *
    cases b <;> simp only [tOf, tW, units, up, ite_true, Bool.false_eq_true, ite_false] <;> omega
/-- at 1,024: the third case is open to items above 64 units only -/
theorem share_honest {m lf h c} {p : Pool α} {x} (I : Inv (pay' m lf) p) (na : ∀ y ∈ x :: p.l, y.aged = false) (z : 0 < m) (c1 : 1 ≤ c) (c8 : c ≤ 8) (f : x.fee = feeAt m x.w c)
    (w : 1 ≤ x.w ∧ x.w ≤ 1024 ∧ x.u = min x.w 64 ∧ x.bytes ≤ (lf + 7700) * x.u ∧ x.keys ≠ [] ∧ h + 3 ≤ x.last) (nr : ∀ y ∈ p.l, clash x y = false) :
    (∃ r, offer (pay' m lf) h p x = .ok r ∧ x ∈ r.1.l) ∨ ∃ l, l.Sublist p.l ∧ (∀ y ∈ l, feeAt m y.w c ≤ y.fee) ∧ (min 2000 (500 * (x.last - h - 2)) < wt l + 64 ∨ 64 < x.w ∧ 2 ≤ l.countP (64 < ·.w)) := by
  have cc : ∀ y ∈ x :: p.l, y.c (pay' m lf) = payCls m 8 y.fee y.w := fun y hy => by simp [Item.c, na y hy, pay, pay']
  have q := Nat.mul_pos z w.1; have e : x.c (pay' m lf) = c := by rw [cc x (by simp), f]; exact (cls_feeAt c1 c8 q).1
  have g := (cls_pays (Nat.le_refl 1) q (show 1 ≤ payCls m 8 x.fee x.w by rw [← cc x (by simp)]; omega)).1
  obtain ⟨a, b | b⟩ := admitted (P := pay' m lf) (h := h) ⟨by omega, by show _ ≤ 64; omega, w.2.2.2.1, w.2.2.2.2.1, by omega, by simpa [feeAt, pay, pay'] using g, w.2.2.2.2.2, by omega, w.2.1⟩ nr
  · have t := full I b; rw [a, e] at t
    have s := size_wt (l := p.l.filter (c ≤ ·.c (pay' m lf))) fun y hy => (I.wf y (List.mem_filter.1 hy).1).2.2.2.1.2.1
    refine .inr ⟨p.l.filter (c ≤ ·.c (pay' m lf)), List.filter_sublist, fun y hy => ?_, ?_⟩
    · have := List.mem_filter.1 hy; have u := I.wf y this.1
      exact (cls_pays c1 (Nat.mul_pos z (by omega)) (cc y (by simp [this.1]) ▸ of_decide_eq_true this.2)).1
    · have U : (pay' m lf).U = 64 ∧ (pay' m lf).cap = 2000 ∧ (pay' m lf).blk = 500 := ⟨rfl, rfl, rfl⟩
      unfold hi at t; rw [U.1, U.2.1, U.2.2] at t; omega
  · exact .inl b

/-! items and a runner for the traces of StampFormKeys -/
def st (k : List Nat) (b := 95000) : Item Nat := { val := k.length, keys := k, fee := score k.length false, u := k.length, w := k.length, bytes := b, last := 50 }
def run (P : Par) (p : Pool Nat) (xs : List (Item Nat)) : List Bool × List (List Nat) :=
  let z := xs.foldl (fun (z : List Bool × Pool Nat) x => match offer P 0 z.2 x with | .ok r => (z.1 ++ [true], r.1) | .error _ => (z.1 ++ [false], z.2)) ([], p); (z.1, z.2.l.map (·.keys))
def it (k w t : Nat) : Item Nat := { val := 0, keys := [k], fee := w, u := min w 64, w := w, t := t, bytes := 3000000, last := 50 }
end LedgerRules.Relay
#print axioms LedgerRules.Relay.stay_inv
#print axioms LedgerRules.Relay.stay_mem
#print axioms LedgerRules.Relay.large
#print axioms LedgerRules.Relay.offer_thinned
#print axioms LedgerRules.Relay.aged_replaced
#print axioms LedgerRules.Relay.held_offer
#print axioms LedgerRules.Relay.share_fit
#print axioms LedgerRules.Relay.share_honest
#print axioms LedgerRules.Relay.seven
#print axioms LedgerRules.Relay.g_ok