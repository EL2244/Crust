import Seed.Proof.SessionHiddenMove
import Seed.Proof.SessionSplit
/-! # Secrecy by the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

/-- P_v(0) of a run's record. -/
def val (σ : w.State) (r : w.τ.Run) (v : V) : p.Pad v := ((σ.record r).map fun D => value σ r D v 0).getD 0
/-- No call of H(seed; ·) holds the head of P_v(0) for a tested view of a run with a record. -/
def NoHead (z : w.Draws Y) (xs : List w.Call) : Prop := ∀ r u y, .hashSeed r u y ∈ xs →
  (r, u) ∈ (bookAfter Safe xs).seedTests → (after Safe z xs).record r ≠ none → y ≠ (val (after Safe z xs) r (p.row u)).1
def Fine (z : w.Draws Y) (xs : List w.Call) : Prop := NoEarly Safe z xs ∧ Fit (after Safe z xs) ∧ NoHead z xs

theorem Ok.point_ne (hw : w.Ok N B ε η) (π : Pr) : w.point π ≠ 0 := fun e => hw.zero _ (e ▸ hw.point π)
theorem val_move {X ζ g} (hw : w.Ok N B ε η) (h : Fits (bookAfter rule xs) X ζ) (hf : Fit (after rule z xs))
    (hr : (after rule z xs).record r ≠ none) (v : V) :
    val (shiftS (after rule z xs) (move (bookAfter rule xs) g X ζ)) r v = val (after rule z xs) r v + ζ r v := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hr
  have e : (shiftS (after rule z xs) (move (bookAfter rule xs) g X ζ)).record r = some D := hD
  simp only [val, e, hD, Option.map_some, Option.getD_some, value_move hw h hf List.suffix_rfl hD]
/-- In a run with at most f exposed parties, P_v(0) stays once the record is set. -/
theorem value_eq_val (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) (hy : ys <:+ xs)
    (hc : #(w.exposedIn (bookAfter rule xs).exposed r) ≤ p.f r.1) (hD : (after rule z ys).record r = some D) (v : V) :
    value (after rule z ys) r D v 0 = val (after rule z xs) r v := by
  have hi := inv_after (rule := rule) (z := z) (xs := ys) hw
  have l := le_after (rule := rule) (z := z) hy
  have hc' : #((after rule z ys).C r) ≤ p.f r.1 :=
    (card_le_card (exposedIn_mono (by simpa only [book_after] using l.exposed))).trans hc
  rw [val, l.record _ _ hD, Option.map_some, Option.getD_some, value_stable hi l hf (settled hw hi hc' hD)]
theorem Safe.closed {b : w.Book} {v : V} {t : Bool} (h : Safe b r v t) : #(closed b r v) < p.T r.1 := by
  convert h.2 using 2
  unfold Frame.closed
  congr
theorem few_seed {u : U} (h : (r, u) ∈ (bookAfter (w := w) Safe xs).seedTests) :
    #(w.exposedIn (bookAfter Safe xs).exposed r) ≤ p.f r.1 := (safe_after.1 _ h).1
theorem few_tail {v : V} (h : (r, v) ∈ (bookAfter (w := w) Safe xs).tailTests) :
    #(w.exposedIn (bookAfter Safe xs).exposed r) ≤ p.f r.1 :=
  (card_le_card (exposedIn_mono bookOk_after.tail)).trans (safe_after.2 _ h).1

/-! ## The map that trades true and fresh values at the tests -/
def redo (z : w.Draws Y) (a : w.τ.Run → U → p.Head → Y) (b : w.τ.Run → U → Y) (c : w.τ.Run → (v : V) → p.Tail v) :
    w.Draws Y := { z with seed := a, freshSeed := b, freshTail := c }
theorem same_redo (z : w.Draws Y) (a b c) : Same z (redo z a b c) := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
theorem shiftZ_redo (z : w.Draws Y) (a b c) (δ : w.Shift) : shiftZ (redo z a b c) δ = redo (shiftZ z δ) a b c := rfl
variable (xs z) in
def toFresh : w.Amounts := fun r v => if (r, v) ∈ (bookAfter Safe xs).tailTests ∧ (after Safe z xs).record r ≠ none then
  (0, z.freshTail r v - (val (after Safe z xs) r v).2) else 0
variable (xs z) in
abbrev freshMove : w.Shift := move (bookAfter Safe xs) (coinOfH (after Safe z xs))
  (w.exposedIn (bookAfter Safe xs).exposedTail) (toFresh z xs)
variable (xs z) in
def trade : w.Draws Y := redo (shiftZ z (freshMove z xs))
  (fun r u y => if ((r, u) ∈ (bookAfter Safe xs).seedTests ∧ (after Safe z xs).record r ≠ none) ∧
    y = (val (after Safe z xs) r (p.row u)).1 then z.freshSeed r u else z.seed r u y)
  (fun r u => if (r, u) ∈ (bookAfter Safe xs).seedTests ∧ (after Safe z xs).record r ≠ none then
    z.seed r u (val (after Safe z xs) r (p.row u)).1 else z.freshSeed r u)
  (fun r v => if (r, v) ∈ (bookAfter Safe xs).tailTests ∧ (after Safe z xs).record r ≠ none then
    (val (after Safe z xs) r v).2 else z.freshTail r v)

theorem fits_fresh : Fits (bookAfter Safe xs) (w.exposedIn (bookAfter Safe xs).exposedTail) (toFresh z xs) :=
  ⟨fun r v hv =>
      have h := safe_after.2 (r, v) (by_contra fun a => hv (if_neg fun b => a (And.left b))); ⟨h.1, h.closed⟩,
    fun _ => exposedIn_mono bookOk_after.tail, fun _ _ hh => .inl hh⟩
theorem head_fresh (v : V) : (toFresh z xs r v).1 = 0 := by unfold toFresh; split_ifs <;> rfl
theorem after_trade (hw : w.Ok N B ε η) (hf : Fit (after Safe z xs)) (hy : ys <:+ xs) :
    after Safe (trade z xs) ys = shiftS (after Safe z ys) (freshMove z xs) :=
  ((same_redo _ _ _ _).after hw.point_ne ys).trans (after_move hw fits_fresh hf hy)
theorem val_trade (hw : w.Ok N B ε η) (hf : Fit (after Safe z xs)) (v : V) :
    val (after Safe (trade z xs) xs) r v = val (after Safe z xs) r v + toFresh z xs r v := by
  rw [after_trade hw hf List.suffix_rfl]
  by_cases hr : (after Safe z xs).record r = none
  · have e : (shiftS (after Safe z xs) (freshMove z xs)).record r = none := hr
    simp [val, e, hr, toFresh]
  · exact val_move hw fits_fresh hf hr v
theorem trade_trade (hw : w.Ok N B ε η) (hf : Fit (after Safe z xs)) : trade (trade z xs) xs = z := by
  have hrec : (after Safe (trade z xs) xs).record = (after Safe z xs).record := by
    rw [after_trade hw hf List.suffix_rfl]; rfl
  have co : coinOfH (after Safe (trade z xs) xs) = coinOfH (after Safe z xs) := by
    rw [after_trade hw hf List.suffix_rfl]; exact coinOf_move hw fits_fresh hf
  have e : toFresh z xs + toFresh (trade z xs) xs = 0 := by
    funext r v
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [toFresh.eq_def (trade z xs)]
    simp only [val_trade hw hf, hrec]
    by_cases ht : (r, v) ∈ (bookAfter Safe xs).tailTests ∧ (after Safe z xs).record r ≠ none
    · simp only [toFresh, trade, redo, if_pos ht]
      simp
    · simp only [toFresh, if_neg ht, add_zero]
  have sh : shiftZ (trade z xs) (freshMove (trade z xs) xs) = redo z (trade z xs).seed (trade z xs).freshSeed
      (trade z xs).freshTail := by
    rw [freshMove, co, trade, shiftZ_redo, shiftZ_shiftZ hw fits_fresh.shape, move_add, ← trade, e, move_zero,
      shiftZ_zero]
    rfl
  rw [trade, sh]
  simp only [val_trade hw hf, hrec, Prod.fst_add, head_fresh, add_zero]
  obtain ⟨a, b, c, d, e, f, g, i, l⟩ := z
  simp only [redo, Draws.mk.injEq, true_and]
  refine ⟨funext fun r => funext fun u => funext fun y => ?_, funext fun r => funext fun u => ?_,
    funext fun r => funext fun v => ?_⟩
  · split_ifs with h
    · simp only [trade, redo, if_pos h.1, h.2]
    · simp only [trade, redo, if_neg h]
  · split_ifs with h
    · simp only [trade, redo, h, not_false_eq_true, ne_eq, and_self, if_true]
    · simp only [trade, redo, if_neg h]
  · split_ifs with h
    · simp only [toFresh, if_pos h]
      simp
    · simp only [trade, redo, if_neg h]

theorem rep_trade (hw : w.Ok N B ε η) (hz : Fine z xs) {x : w.Call} (hx : x :: ys <:+ xs) :
    rep Safe true (trade z xs) ys x = rep Safe false z ys x := by
  have hy : ys <:+ xs := (List.suffix_cons x ys).trans hx
  have hf := hz.2.1
  have l := le_after (rule := Safe) (z := z) hy
  have l' := le_after (rule := Safe) (z := z) hx
  have a1 := after_trade hw hf hy
  have rc : ∀ r, (shiftS (after Safe z ys) (freshMove z xs)).record r = (after Safe z ys).record r := fun _ => rfl
  have ne : ∀ r D, (after Safe z ys).record r = some D → (after Safe z xs).record r ≠ none := fun r D hD => by
    simp [l.record _ _ hD]
  cases x with
  | hashSeed r u y => exact if_neg fun a => hz.2.2 r u y (hx.subset List.mem_cons_self) a.1.1 a.1.2 a.2
  | tail r v =>
    simp only [rep, reply, a1, rc, book_after]
    refine Option.bind_congr fun D hD => ite_congr rfl (fun ht => ?_) fun _ => rfl
    have : (r, v) ∉ (bookAfter Safe xs).tailTests :=
      bookOk_after.apart _ (by simpa only [book_after] using l'.tails (by simpa only [book_after] using ht))
    rw [value_move hw fits_fresh hf hy hD, toFresh, if_neg fun a => this a.1, add_zero]
  | testSeed r u =>
    simp only [rep, reply, a1, rc, book_after, if_true, Bool.false_eq_true, if_false]
    refine Option.bind_congr fun D hD => ite_congr rfl (fun ht => congrArg some ?_) fun _ => rfl
    have ht : (r, u) ∈ (bookAfter Safe xs).seedTests := by
      simpa only [book_after] using l'.seedTests (by simpa only [book_after] using ht)
    rw [value_move hw fits_fresh hf hy hD, Prod.fst_add, head_fresh, add_zero, value_eq_val hw hf hy (few_seed ht) hD]
    exact if_pos ⟨⟨ht, ne r D hD⟩, rfl⟩
  | testTail r v =>
    simp only [rep, reply, a1, rc, book_after, if_true, Bool.false_eq_true, if_false]
    refine Option.bind_congr fun D hD => ite_congr rfl (fun ht => congrArg some ?_) fun _ => rfl
    have ht : (r, v) ∈ (bookAfter Safe xs).tailTests := by
      simpa only [book_after] using l'.tailTests (by simpa only [book_after] using ht)
    rw [value_move hw fits_fresh hf hy hD, value_eq_val hw hf hy (few_tail ht) hD, toFresh, if_pos ⟨ht, ne r D hD⟩]
    simp
  | corrupt => exact Subsingleton.elim (α := Unit) _ _
  | erase => exact Subsingleton.elim (α := Unit) _ _
  | fix => exact Subsingleton.elim (α := Unit) _ _
  | _ =>
    refine Eq.trans ?_ ((rep_move hw (fits_fresh (z := z)) hf hz.1 true hx trivial).trans (by simp only [rep, reply]))
    have s := same_redo (shiftZ z (freshMove z xs)) (trade z xs).seed (trade z xs).freshSeed (trade z xs).freshTail
    have s : Same (shiftZ z (freshMove z xs)) (trade z xs) := s
    rw [rep, rep, s.after hw.point_ne, s.after hw.point_ne]
    simp only [reply, kept, s.out hw.point_ne, s.carry] <;> rfl

/-! ## The head of a tested row is uniform -/
def headAt (r : w.τ.Run) (v : V) (d : p.Head) : w.Amounts := fun r' v' => if r' = r ∧ v' = v then (d, 0) else 0
theorem fits_head {u : U} (ht : (r, u) ∈ (bookAfter (w := w) Safe xs).seedTests) (d : p.Head) :
    Fits (bookAfter Safe xs) (w.exposedIn (bookAfter Safe xs).exposed) (headAt r (p.row u) d) :=
  ⟨fun r' v' hv => by
      obtain ⟨rfl, rfl⟩ : r' = r ∧ v' = p.row u := by_contra fun a => hv (if_neg a)
      exact ⟨(safe_after.1 _ ht).1, (safe_after.1 _ ht).closed⟩,
    fun _ => subset_rfl, fun _ _ _ => .inr fun v => by unfold headAt; split_ifs <;> rfl⟩
variable (xs z r) in
def setHead (u : U) (d : p.Head) : w.Draws Y := shiftZ z (move (bookAfter Safe xs) (coinOfH (after Safe z xs))
  (w.exposedIn (bookAfter Safe xs).exposed) (headAt r (p.row u) d))
theorem rep_head (hw : w.Ok N B ε η) (hn : NoEarly Safe z xs) (hf : Fit (after Safe z xs)) {u : U}
    (ht : (r, u) ∈ (bookAfter (w := w) Safe xs).seedTests) (d : p.Head) {x : w.Call} (hx : x :: ys <:+ xs) :
    rep Safe false (setHead z r xs u d) ys x = rep Safe false z ys x := by
  have hy : ys <:+ xs := (List.suffix_cons x ys).trans hx
  have a1 : after Safe (setHead z r xs u d) ys = _ := after_move hw (fits_head ht d) hf hy
  have rc : ∀ δ r, (shiftS (after Safe z ys) δ).record r = (after Safe z ys).record r := fun _ _ => rfl
  cases x with
  | tail r' v =>
    simp only [rep, reply, a1, rc, book_after]
    refine Option.bind_congr fun D hD => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [value_move hw (fits_head ht d) hf hy hD, headAt]
    split_ifs <;> simp
  | testSeed => simp only [rep, reply, a1, rc, book_after, Bool.false_eq_true, if_false]; rfl
  | testTail => simp only [rep, reply, a1, rc, book_after, Bool.false_eq_true, if_false]; rfl
  | _ => exact rep_move hw (fits_head ht d) hf hn false hx trivial

/-- A place of the draws in A, moved by an action of the group H under which A is closed, is uniform. -/
theorem card_eq_on {Ω H : Type} [Fintype H] [AddCommGroup H] (get : Ω → H) (act : Ω → H → Ω) (B : Finset Ω)
    (hB : ∀ ω ∈ B, ∀ d, act ω d ∈ B) (hget : ∀ ω ∈ B, ∀ d, get (act ω d) = get ω + d)
    (hact : ∀ ω ∈ B, ∀ d, act (act ω d) (-d) = ω) (y : H) :
    (#{ω ∈ B | y = get ω} : ℝ≥0∞) ≤ (Fintype.card H : ℝ≥0∞)⁻¹ * #B := by
  have h1 : #({ω ∈ B | y = get ω} ×ˢ (univ : Finset H)) ≤ #B := by
    refine card_le_card_of_injOn (fun a => act a.1 a.2) (fun a ha => ?_) fun a ha a' ha' he => ?_
    · exact hB _ (mem_filter.1 (mem_product.1 (mem_coe.1 ha)).1).1 _
    · have h := mem_filter.1 (mem_product.1 (mem_coe.1 ha)).1
      have h' := mem_filter.1 (mem_product.1 (mem_coe.1 ha')).1
      have he : act a.1 a.2 = act a'.1 a'.2 := he
      have e : a.2 = a'.2 := by
        have := congrArg get he
        rw [hget _ h.1, hget _ h'.1, ← h.2, ← h'.2] at this
        exact add_left_cancel this
      exact Prod.ext (by rw [← hact _ h.1 a.2, he, e, hact _ h'.1]) e
  rw [card_product, card_univ] at h1
  have h0 : (Fintype.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h1

theorem head_guess_le (hw : w.Ok N B ε η) {E : Finset (w.Draws Y)} (hE : Tree.Whole (rep Safe false) xs E) {u : U}
    (ht : (r, u) ∈ (bookAfter (w := w) Safe xs).seedTests) (y : p.Head) :
    (#{z ∈ E | (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ (after Safe z xs).record r ≠ none ∧
      y = (val (after Safe z xs) r (p.row u)).1} : ℝ≥0∞) ≤ (Fintype.card p.Head : ℝ≥0∞)⁻¹ * #E := by
  have st : ∀ z : w.Draws Y, Fit (after Safe z xs) → ∀ d, after Safe (setHead z r xs u d) xs = _ :=
    fun z hf d => after_move hw (fits_head ht d) hf List.suffix_rfl
  have := card_eq_on (fun z : w.Draws Y => (val (after Safe z xs) r (p.row u)).1) (fun z => setHead z r xs u)
    {z ∈ E | (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ (after Safe z xs).record r ≠ none}
    (fun z hz d => ?_) (fun z hz d => ?_) (fun z hz d => ?_) y
  · rw [filter_filter] at this
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · congr 2
      ext z
      simp only [and_assoc]
    · gcongr
      exact filter_subset _ _
  · obtain ⟨hz, ⟨hn, hf⟩, hr⟩ := mem_filter.1 hz
    refine mem_filter.2 ⟨hE z hz _ fun x ys hx => rep_head hw hn hf ht d hx,
      ⟨fun x ys hx he => hn x ys hx (by cases x <;> exact he), ?_⟩, ?_⟩
    · rw [st z hf]; exact fit_shift (fits_head ht d).shape hf
    · rw [st z hf]; exact hr
  · obtain ⟨-, ⟨-, hf⟩, hr⟩ := mem_filter.1 hz
    simp only [st z hf, val_move hw (fits_head ht d) hf hr, headAt, and_self, if_true, Prod.fst_add]
  · obtain ⟨-, ⟨-, hf⟩, -⟩ := mem_filter.1 hz
    have e : headAt (w := w) r (p.row u) d + headAt r (p.row u) (-d) = 0 := by
      funext r' v'
      simp only [headAt, Pi.add_apply]
      split_ifs <;> simp
    show shiftZ (setHead z r xs u d) _ = z
    rw [st z hf, coinOf_move hw (fits_head ht d) hf, setHead, shiftZ_shiftZ hw (fits_head ht d).shape, move_add, e,
      move_zero, shiftZ_zero]

theorem head_le (hw : w.Ok N B ε η) (𝒜 : w.Adversary Y α) (m : ℕ) (hm : 𝒜.Calls (· matches .hashSeed ..) m) :
    Tree.prob (rep Safe false) 𝒜 (fun _ z xs => (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ ¬ NoHead z xs) ≤
      m * (Fintype.card p.Head : ℝ≥0∞)⁻¹ := by
  set e := (Fintype.card p.Head : ℝ≥0∞)⁻¹
  have main := Tree.hits_le (rep (w := w) (Y := Y) Safe false) (fun _ _ _ => False)
    (fun z xs => (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ ¬ NoHead z xs)
    (fun xs => xs.countP (· matches .hashSeed ..) * e) (· matches .hashSeed ..) e (fun xs x E _ => ?_)
    (fun xs E hE => ?_) 𝒜 m hm
  · exact le_trans (Tree.prob_mono _ _ fun _ z xs hz => .inl hz) (main.trans (by simp))
  · have : ∀ i : DecidablePred fun _ : w.Draws Y => False, @filter _ _ i E = ∅ := fun _ => by ext; simp
    rw [this]
    cases x <;> simp only [List.countP_cons, add_mul, Nat.cast_add] <;> simp [add_mul]
  · let H (z : w.Draws Y) (r : w.τ.Run) (u : U) (y : p.Head) : Prop := (r, u) ∈ (bookAfter Safe xs).seedTests ∧
      (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ (after Safe z xs).record r ≠ none ∧
        y = (val (after Safe z xs) r (p.row u)).1
    have all : ∀ ws : List w.Call, (#{z ∈ E | ∃ r u y, .hashSeed r u y ∈ ws ∧ H z r u y} : ℝ≥0∞) ≤
        ws.countP (· matches .hashSeed ..) * e * #E := fun ws => by
      induction ws with
      | nil => rw [filter_false_of_mem (by simp)]; simp
      | cons x ws ih =>
        by_cases hx : ∃ r u y, x = .hashSeed r u y
        · obtain ⟨r, u, y, rfl⟩ := hx
          have one : (#{z ∈ E | H z r u y} : ℝ≥0∞) ≤ e * #E := by
            by_cases ht : (r, u) ∈ (bookAfter (w := w) Safe xs).seedTests
            · refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (head_guess_le hw hE ht y)
              exact mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.2⟩
            · rw [filter_false_of_mem (by exact fun _ _ h => ht h.1)]; simp
          refine le_trans ?_ ((add_le_add one ih).trans_eq (by simp [add_mul, add_comm]))
          rw [← Nat.cast_add, Nat.cast_le]
          refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
          obtain ⟨hz, r', u', y', hm, hn⟩ := mem_filter.1 hz
          rcases List.mem_cons.1 hm with e | hm
          · cases e; exact mem_union_left _ (mem_filter.2 ⟨hz, hn⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hz, r', u', y', hm, hn⟩)
        · have e : (x :: ws).countP (· matches .hashSeed ..) = ws.countP (· matches .hashSeed ..) := by
            cases x <;> first | exact absurd ⟨_, _, _, rfl⟩ hx | exact List.countP_cons_of_neg Bool.false_ne_true
          rw [e]
          refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) ih
          obtain ⟨hz, r, u, y, hm, hn⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨hz, r, u, y, (List.mem_cons.1 hm).resolve_left fun e => hx ⟨r, u, y, e.symm⟩, hn⟩
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (all xs)
    obtain ⟨hz, hg, hn⟩ := (@mem_filter _ _ (_) _ _).1 hz
    simp only [NoHead, not_forall, not_not] at hn
    obtain ⟨r, u, y, h1, h2, h3, h4⟩ := hn
    exact mem_filter.2 ⟨hz, r, u, y, h1, h2, hg, h3, h4⟩

theorem hidden (hw : w.Ok N B ε η) : w.Hidden Y N B η Safe := by
  intro 𝒜 n l m hn hl hm
  rw [play_eq, play_eq]
  refine (Tree.close_good (ideal := rep Safe false) (good := Fine) (fun xs z => trade z xs) (fun _ z => z)
    (fun xs => Set.LeftInvOn.injOn (f₁' := fun z => trade z xs) fun z hz => trade_trade hw hz.2.1)
    (fun _ => Set.injOn_id _) (fun xs z hz x ys hx => rep_trade hw hz hx) (fun _ _ _ _ _ _ => rfl) 𝒜
    fun b => b = true).trans ?_
  have h1 := guess_le (rule := Safe) hw.point_ne false 𝒜 n (calls_congr hn fun x => by cases x <;> rfl)
  have h2 := split_le (rule := Safe) hw false 𝒜 l (calls_congr hl fun x => by cases x <;> rfl)
  have k1 : (Fintype.card p.Head : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 := ENNReal.toReal_mono (by finiteness) (head_le hw 𝒜 m (calls_congr hm fun x => by cases x <;> rfl))
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _,
    ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩⟩)
    ((Tree.prob_mono (rep Safe false) 𝒜 (E := fun _ z xs => ¬ Fine z xs) (E' := fun _ z xs => ¬ NoEarly Safe z xs ∨
      ¬ Fit (after Safe z xs) ∨ (NoEarly Safe z xs ∧ Fit (after Safe z xs)) ∧ ¬ NoHead z xs) fun _ z xs hz => by
        unfold Fine at hz; tauto).trans ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add le_rfl (Tree.prob_or_le _ 𝒜 _ _))))
  rw [ENNReal.toReal_add (Tree.prob_ne_top _ _ _)
      (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩),
    ENNReal.toReal_add (Tree.prob_ne_top _ _ _) (Tree.prob_ne_top _ _ _)] at h4
  have e : ((m : ℝ≥0∞) * (Fintype.card p.Head : ℝ≥0∞)⁻¹).toReal = m / Fintype.card F ^ p.a := by simp [div_eq_mul_inv]
  linarith
end Seed.Session.Frame
