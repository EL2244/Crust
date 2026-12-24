import Refine.Frazil.Statement.Gates
import Refine.Frazil.Proof.Gates.Costs
import Refine.Frazil.Proof.Gates.Sub
import Refine.Frazil.Proof.Tables
/-! # The outputs of the circuits, on gates with room -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.tables (Gates Value Terms Table)
open _root_.MoulinCores.Circuits (Bit bitAt)
open Refine.Frazil.Joined (Upto FormRel FormUpto Lively)
variable {α C B : Type} {G : Gates C B} {N : ℕ} {used : C → ℕ → Prop} {holds : C → B → Bit → Prop} {c : C} {m : ℕ}

variable (G N used) in
/-- The gates, which run on where no room is left. -/
def capped : Ops (StateT C Result) B :=
  ⟨fun l one c => if l.length ≤ 400 ∧ ∃ m, used c m ∧ m + 1 ≤ N then (calls G).sum l one c else .div,
    fun p x c => if ∃ m, used c m ∧ m + (p.length + 4) ≤ N then (calls G).keep p x c else .div⟩
theorem capped_below : Below (capped G N used) (calls G) :=
  ⟨fun l one c r e => by simp only [capped] at e; split at e; exacts [e, by simp at e],
    fun p x c r e => by simp only [capped] at e; split at e; exacts [e, by simp at e]⟩
theorem slice_eq {l : List α} (h : l.length ≤ 2 ^ 31) : (slice l).val = l := by
  have : 2 ^ 31 ≤ Usize.max := by scalar_tac
  simp [slice, List.take_of_length_le (h.trans this)]
theorem vector_eq {l : List α} (h : l.length ≤ 2 ^ 31) : (vector l).val = l := by
  have : 2 ^ 31 ≤ Usize.max := by scalar_tac
  simp [vector, List.take_of_length_le (h.trans this)]
theorem of_spec {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) {r} (e : x = ok r) : P r := by rwa [e, spec_ok] at h

variable (holds) in
/-- The wire holds some bit. -/
def Some (c : C) (b : B) (_ : ℕ) : Prop := ∃ x, holds c b x
theorem some_of {l v} (h : All holds c l v) : List.Forall₂ (Some holds c) l (l.map fun _ => 0) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 (Joined.Depth.left_of h fun _ x p => ⟨x, p⟩))
theorem zero_upto (l : List B) : Upto 0 (l.map fun _ => 0) := by simp [Upto]
theorem all_of {l s} (h : List.Forall₂ (Some holds c) l s) : ∃ v, All holds c l v := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons a _ ih => exact ⟨_, .cons a.choose_spec ih.choose_spec⟩
theorem pairs_of {l s} (h : Joined.Depth.Pairs (Some holds c) l s) : ∃ v, Pairs holds c l v := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons a _ ih => exact ⟨_, .cons (b := (_, _)) ⟨a.1.choose_spec, a.2.choose_spec⟩ ih.choose_spec⟩
theorem form_of {t : Form B} {v} (h : FH holds c t v) : ∃ s, FormRel (Some holds c) t s ∧ FormUpto 0 s :=
  let ⟨_, _, _, a, b⟩ := h
  ⟨⟨t.products.map fun _ => (0, 0), t.linear.map fun _ => 0, t.one⟩, ⟨List.forall₂_map_right_iff.2 (List.forall₂_same.2
    (Joined.Depth.left_of a fun _ _ p => ⟨⟨_, p.1⟩, _, p.2⟩)), some_of b, rfl⟩, by simp, zero_upto _⟩

variable (h : Computes G N used holds)
include h
theorem capped_law : Law False holds (fun _ => True) (capped G N used) := by
  refine ⟨fun c l v one ne hl hv _ => ⟨nofun, fun r e => ?_⟩, fun c p v x y ne hl hv hx _ => ⟨nofun, fun r e => ?_⟩⟩
  all_goals
    simp only [capped] at e
    split at e
    swap; · simp at e
  · obtain ⟨a, m, u, b⟩ := ‹_ ∧ _›
    have s := slice_eq hl
    have := of_spec (h.sum c m (slice l) v one u b (by rwa [s]) (by rwa [s]) (by rwa [s])) e
    exact ⟨trivial, this.2.2, this.2.1⟩
  · obtain ⟨m, u, b⟩ := ‹∃ _, _›
    have s := vector_eq hl
    have := of_spec (h.keep c m (vector p) x _ u (by rwa [s]) (by rwa [s]) ⟨v, y, by rwa [s], hx, rfl⟩) e
    exact ⟨trivial, this.2.2, this.2.1⟩
theorem capped_cost : Joined.Depth.Law (capped G N used) used (Le holds) (Some holds) (fun _ _ => True) N 100 := by
  have cap := h.room.1
  refine ⟨Le.refl, Le.trans, h.room.2 _ _ _, fun e p => p.imp fun _ => e _ _, fun _ p => p, fun {c n l s} one u hn ne hl hv => ?_,
    fun {c n p q x y} u hn ne hp hx _ => ?_⟩
  · obtain ⟨v, hv⟩ := all_of hv
    have s := slice_eq (l := l) (by omega)
    simp only [capped]
    rw [if_pos ⟨hl, n, u, hn⟩]
    exact spec_mono (h.sum c n (slice l) v one u hn (by rwa [s]) (by rwa [s]) (by rwa [s])) fun ⟨_, _⟩ t => ⟨t.1, t.2.2, _, t.2.1⟩
  · obtain ⟨v, hv⟩ := pairs_of hp
    obtain ⟨z, hz⟩ : ∃ z, Option.Rel (holds c) x z := by cases hx; exacts [⟨_, .some ‹Some ..›.choose_spec⟩, ⟨_, .none⟩]
    have s := vector_eq (l := p) (by omega)
    simp only [capped]
    rw [if_pos ⟨n, u, hn⟩]
    exact spec_mono (h.keep c n (vector p) x _ u (by rwa [s]) (by rwa [s]) ⟨v, z, by rwa [s], hz, rfl⟩)
      fun ⟨_, _⟩ t => ⟨s ▸ t.1, t.2.2, ⟨_, t.2.1⟩, trivial⟩
omit h in
/-- The cost and the values of the capped script are those of the script. -/
theorem joint {x y : StateT C Result α} {P Q : C → α → Prop} (s : Sub x y) (a : Joined.Depth.Tr used (Le holds) x c m P)
    (b : Tr False holds (fun _ => True) x c Q) : y c ⦃ r => used r.2 m ∧ Le holds c r.2 ∧ P r.2 r.1 ∧ Q r.2 r.1 ⦄ := by
  obtain ⟨r, e, p⟩ := spec_imp_exists a
  rw [s c r e, spec_ok]
  exact ⟨p.1, p.2.1, p.2.2, ((b trivial).2 r e).2.2⟩
omit h in
theorem by_runs {β : Type} {code : Result (α × C)} {f : α → β} {script : Result (β × C)} {P : β × C → Prop} (e : Runs code f script)
    (h : script ⦃ P ⦄) : code ⦃ r => P (f r.1, r.2) ⦄ := (Ends.of_runs (total := True) e ⟨fun _ => h, fun _ => of_spec h⟩).1 trivial

variable [Inhabited B]
theorem close_room {t : Form B} {v x y} (u : used c m) (hm : m + 1 ≤ N) (hl : t.linear.length ≤ 300)
    (hn : t.one = true → t.products ≠ [] ∨ t.linear ≠ [] ∨ x ≠ none) (ht : FH holds c t v) (hx : Option.Rel (holds c) x y) :
    close (calls G) t x c ⦃ r => used r.2 (m + 1) ∧ Le holds c r.2 ∧ r.1.1 = t.products ∧ Tables.Summed holds r.2 r.1.1 r.1.2 (v + y.getD 0) ⦄ := by
  obtain ⟨s, s1, s2⟩ := form_of ht
  have a : Joined.Depth.Tr used (Le holds) (close (capped G N used) t x) c (m + 1) fun _ _ => True := by
    by_cases n : Joined.Form.Named t ∨ x.isSome
    · exact (capped_cost h).weak (Joined.Depth.close_tr (capped_cost h) u (b := x.map fun _ => 0) hm s1
        (by cases hx; exacts [.some ⟨_, ‹_›⟩, .none]) hl n s2 (by cases x <;> simp)) le_rfl fun _ _ _ _ => trivial
    · obtain ⟨e1, e2, e3⟩ : t.linear = [] ∧ x = none ∧ t.one = false := by cases x <;> simp_all [Joined.Form.Named]
      simp only [close, e1, e2, e3, Option.toList, List.append_nil, List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact (capped_cost h).ret u (by omega) trivial
  exact spec_mono (joint (capped_below.close t x) a (close_tr (capped_law h) (by omega) hn ht hx))
    fun r ⟨a, b, _, d, ⟨p, z, e1, e2, e3⟩, _⟩ => ⟨a, b, d, p, z, e1, e2, e3.symm⟩
theorem halves_room {cell index fair x j d} (T : Table) (k : ℕ) (u : used c m) (hm : m + 3500 ≤ N) (hT : Fit T j.length) (hl : d.length = T.bits.val)
    (hx : x.length = j.length) (hc : All holds c cell x) (hj : All holds c index j) (hd : All holds c fair d) :
    halves (calls G) T k cell index fair c ⦃ r => used r.2 (m + 3500) ∧ Le holds c r.2 ∧ ((∀ v ∈ r.1.1, Joined.Depth.IsBits v) ∧
      (k + 1 < 2 ^ j.length → Lively T j.length [fun x => 1 ≤ x ∧ x < 2 ^ j.length] → Joined.Depth.IsBits (r.1.2.getD 0 (.Fixed false)))) ∧
      List.Forall₂ (VH holds r.2) r.1.1 ((List.range (2 ^ j.length)).map fun i => bit (number x = i)) ∧
      List.Forall₂ (VH holds r.2) r.1.2 ((List.range' 1 (2 ^ j.length - k - 1)).map fun i => bit (i ≤ drawn T j d)) ⦄ := by
  have a := Joined.Depth.halves_cost (capped_cost h) u T k hm (some_of hc) (some_of hj) (some_of hd) (hj.length_eq ▸ hT) (hd.length_eq.trans hl)
    (by rw [hc.length_eq, hj.length_eq, hx]) (zero_upto _) (zero_upto _) (zero_upto _) (by norm_num)
  rw [hj.length_eq] at a
  exact joint (capped_below.halves _ _ _ _ _) a (halves_tr (capped_law h) T k hT hl hx hc hj hd)

omit h [Inhabited B] in
theorem some_coeff {f : ℕ → Bool} {n x : ℕ} (hn : n ≤ 128) (hx : x < n) (e : f x = true) : ∃ a < n, coeff f a = true := by
  by_contra c
  have := normal_form f hn hx
  rw [bit_pos e, List.sum_eq_zero fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    rw [bit_neg fun q => c ⟨a, List.mem_range.1 ha, q⟩, zero_mul]] at this
  exact absurd this (by decide)
omit h [Inhabited B] in
theorem lively_of {T : Table} {w k} (hT : Fit T w) (v : Varied T w k) : Lively T w [fun x => 1 ≤ x ∧ x < 2 ^ w] := by
  have big : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hT.cells.2.2
  obtain ⟨-, ⟨j, hj, b, hb, e⟩, i, hi, e'⟩ := v
  refine ⟨⟨b, hb, some_coeff big hj e⟩, fun φ hφ => ?_⟩
  obtain rfl := List.mem_singleton.1 hφ
  have := hT.others i hi
  refine some_coeff big hi ?_
  by_cases z : i = 0 <;> by_cases z' : other T i = 0 <;> simp_all <;> omega
omit h [Inhabited B] in
theorem products_stay : ∀ (l : List (Value B × Value B)) (t : Form B), t.products ≠ [] → (l.foldl Form.add t).products ≠ []
  | [], _, e => e
  | ⟨a, b⟩ :: l, t, e => products_stay l _ (by cases a <;> cases b <;> simp only [Form.add] <;> (try split) <;> simp [e])

omit h [Inhabited B] in
/-- The form of verdict bit i. -/
theorem verdict_form {hot above : List (Value B)} {w k x E i : ℕ} (w1 : 1 ≤ w) (w7 : w ≤ 7) (hk : k + 1 < 2 ^ w) (xl : x < 2 ^ w) (El : E < 2 ^ w)
    (hi : i < 2 ^ w) (b1 : ∀ v ∈ hot, Joined.Depth.IsBits v) (b2 : Joined.Depth.IsBits (above.getD 0 (.Fixed false)))
    (p1 : List.Forall₂ (VH holds c) hot ((List.range (2 ^ w)).map fun i => bit (x = i)))
    (p2 : List.Forall₂ (VH holds c) above ((List.range' 1 (2 ^ w - k - 1)).map fun i => bit (i ≤ E))) :
    Small (verdict hot above k i) 128 ∧ (verdict hot above k i).products ≠ [] ∧ FH holds c (verdict hot above k i) (bit (Passes (2 ^ w) k x E i)) := by
  have big : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  have val := verdict_value w1 w7 (show k < 2 ^ w by omega) xl hi El
  generalize 2 ^ w = G at *
  have lh : hot.length = G := by simpa using p1.length_eq
  rw [List.range_eq_range'] at p1
  have hh (y : ℕ) : (∃ b, hot.getD (y % G) (.Fixed false) = .Bits b) ∧ VH holds c (hot.getD (y % G) (.Fixed false)) (bit (x = y % G)) := by
    have m := Nat.mod_lt y (show 0 < G by omega)
    exact ⟨b1 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _), by simpa using getD_rel p1 (.Fixed false) m⟩
  have s1 := fold_add (holds := holds) (c := c) (fun a => hot.getD ((i + G - a) % G) (.Fixed false)) (fun a => above.getD (a - 1) (.Fixed false))
    (fun a => bit (x = (i + G - a) % G)) (fun a => bit (a ≤ E ∧ E < G)) (List.range' 1 (G - k - 1)) .zero 0 0
    (fun a ha => ⟨(hh _).1, (hh _).2, by
      have m := List.mem_range'_1.1 ha
      have := getD_rel p2 (.Fixed false) (show a - 1 < G - k - 1 by omega)
      rwa [show 1 + (a - 1) = a by omega, bit_congr (and_iff_left El).symm] at this⟩) ⟨rfl, Small.zero, FH.zero _⟩
  have s2 := fold_add (holds := holds) (c := c) (fun a => hot.getD ((i + a) % G) (.Fixed false)) (fun _ => .Fixed true)
    (fun a => bit (x = (i + a) % G)) (fun _ => 1) (List.range (k + 1)) _ _ _ (fun a _ => ⟨(hh _).1, (hh _).2, by simp [VH]⟩) s1
  simp only [zero_add, List.range_eq_range'] at s2
  rw [val] at s2
  unfold verdict
  dsimp only
  rw [lh, List.foldl_append, List.range_eq_range']
  refine ⟨s2.2.1.mono (by simp; omega), products_stay _ _ ?_, s2.2.2⟩
  obtain ⟨n, hn⟩ : ∃ n, G - k - 1 = n + 1 := ⟨G - k - 2, by omega⟩
  obtain ⟨a, ha⟩ := (hh (i + G - 1)).1
  obtain ⟨b, hb⟩ := b2
  rw [hn, List.range'_succ, List.map_cons, List.foldl_cons]
  refine products_stay _ _ ?_
  rw [ha, show 1 - 1 = 0 from rfl, hb]
  simp [Form.add]

omit h in
/-- The calls of last, one form after another. -/
theorem lasts_room {gives} (g : Lasts G N used holds gives) (f : ℕ → Form B) (z : ℕ → Bit) : ∀ (l : List ℕ) (c : C) (m : ℕ) a v, used c m → gives c a v →
    m + l.length * 135 ≤ N → (∀ i ∈ l, Small (f i) 128 ∧ (f i).products ≠ [] ∧ FH holds c (f i) (z i)) →
    l.mapM (fun i => kept ⟨(calls G).sum, fun p x c => G.last c (vector p) x⟩ (f i)) c ⦃ r =>
      used r.2 (m + l.length * 135) ∧ Le holds c r.2 ∧ gives r.2 (a ++ r.1) (v ++ l.map z) ⦄
  | [], c, m, a, v, u, e, _, _ => .ret ⟨by simpa using u, Le.refl _, by simpa using e⟩
  | i :: l, c, m, a, v, u, e, hm, hf => by
    obtain ⟨f1, f2, f3⟩ := hf i (by simp)
    rw [List.length_cons] at *
    rw [List.mapM_cons, run_bind, kept, run_bind, bind_assoc]
    refine spec_bind (close_room (g.stays a v) ⟨u, e⟩ (by omega) (f1.2.trans (by norm_num)) (fun _ => .inl f2) f3 .none) fun r ⟨⟨u1, e1⟩, l1, q1, q2⟩ => ?_
    have sz : r.1.1.length ≤ 128 := q1 ▸ f1.1
    have s := vector_eq (l := r.1.1) (by omega)
    refine spec_bind (g.last r.2 _ (vector r.1.1) r.1.2 _ a v u1 e1 (by rw [s]; omega) (by rwa [s, q1]) (s.symm ▸ q2)) fun r' ⟨u2, e2, l2⟩ => ?_
    have u3 : used r'.2 (m + 135) := ((g.stays _ _).room.2 _ _ _ ⟨u2, e2⟩ (by rw [s]; omega)).1
    rw [run_bind]
    refine spec_bind (lasts_room g f z l r'.2 _ _ _ u3 e2 (by omega) fun j hj =>
      let ⟨a, b, d⟩ := hf j (by simp [hj]); ⟨a, b, d.up (l1.trans l2)⟩) fun r'' ⟨u4, l3, e3⟩ => .ret ⟨?_, (l1.trans l2).trans l3, by simpa using e3⟩
    rwa [show m + (l.length + 1) * 135 = m + 135 + l.length * 135 by ring]
omit h in
theorem verdictsBy_eq (o : Ops (StateT C Result) B) (last T k cell index fair) : verdictsBy o last T k cell index fair =
    halves o T k cell index fair >>= fun r => (List.range (2 ^ cell.length)).mapM fun j => kept ⟨o.sum, last⟩ (verdict r.1 r.2 k j) := by
  simp [verdictsBy, halves]

omit h [Inhabited B] in
theorem values_holds : Values := by
  intro C B _ G N used holds h c m index fair j d u hj hd w Keeps
  have L := capped_law h
  have K := capped_cost h
  obtain ⟨s1, s2, s3⟩ := scripts_holds C B G c index fair
  have ej : index.val.length = w := hj.length_eq
  have ed := hd.length_eq
  refine ⟨fun t x y v hl hn hv hx hm => ?_, fun w1 w7 hm => ?_, fun table ht hm => ?_,
    fun T hT hl => ⟨fun fs hm => ?_, fun k cell x hx lx hk => ⟨fun hm => ?_, fun gives g e v hm => ?_⟩⟩⟩
  · exact spec_mono (by_runs (s1 t x (by omega) hn) (close_room h (t := form t) u hm hl hn hv hx)) fun r p => ⟨⟨p.1, p.2.1⟩, p.2.2.2⟩
  · refine spec_mono (by_runs (factors_holds C B G c index (by omega) (by omega)).1 (joint (capped_below.products _)
      (Joined.Depth.products_tr K u (by rw [ej]; omega) (by omega) (by omega) (some_of hj) (zero_upto _) (by norm_num)) (products_tr L w7 hj)))
      fun r p => ⟨⟨by simpa only [ej, mul_comm] using p.1, p.2.1⟩, p.2.2.2.1, fun a a1 a2 => ?_⟩
    rw [← sub_eq j w7 a2]; exact p.2.2.2.2 a a1 a2
  · obtain ⟨w1, w7, t1, t64, -⟩ := id ht
    refine spec_mono (by_runs (s2 table (by rwa [ej, ed])) (joint (capped_below.rows _ _ _)
      (Joined.Depth.rows_cost K u (nats table.val) (by rwa [ej, ed]) (some_of hj) (some_of hd) (by omega) (by omega) (zero_upto _) (zero_upto _) (by norm_num))
      (rows_tr L (nats table.val) w7 t1 t64 hj hd))) fun r p => ⟨⟨by simpa only [ej, ed] using p.1, p.2.1⟩, fun t m => p.2.2.1 _ (List.mem_map_of_mem m), ?_⟩
    exact (List.forall₂_map_left_iff (R := FH holds r.2) (f := form)).1 p.2.2.2
  · refine spec_mono (by_runs ((s3 T (by rwa [ej]) (by rwa [ed])).1 fs).1 (joint (capped_below.alias _ _ _ _)
      (Joined.Depth.alias_named K u T _ (by rwa [ej, List.length_map]) (some_of hj) (some_of hd) (by rwa [ej]) (ed.trans hl) (zero_upto _) (zero_upto _)
        (by norm_num)) (alias_tr L T _ hT.cells.2.2 (hl ▸ hT.bits) hl hj hd))) fun r p => ⟨⟨by simpa only [ej, List.length_map] using p.1, p.2.1⟩,
        fun t m => Joined.Depth.left_of (P := fun t => t.linear.length ≤ 300) p.2.2.1 (fun _ _ q => q.2.1.2) _ (List.mem_map_of_mem m), ?_⟩
    have q := p.2.2.2
    dsimp only at q
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at q
    rw [List.forall₂_map_right_iff]
    exact q.imp fun t φ a => by rw [bitAt_eq]; exact a.2
  · have ec : cell.val.length = w := hx.length_eq.trans lx
    have s := (factors_holds C B G c cell (by have := hT.cells; omega) (by have := hT.cells; omega)).2 T k index fair (ec ▸ hT) (ej.trans ec.symm)
      (ed.trans hl) (ec ▸ hk)
    refine spec_mono (by_runs (P := fun r => used r.2 (m + 3500) ∧ Le holds c r.2 ∧ ∃ hot above, r.1 = [hot, above] ∧
        List.Forall₂ (VH holds r.2) hot ((List.range (2 ^ w)).map fun i => bit (number x = i)) ∧
        List.Forall₂ (VH holds r.2) above ((List.range' 1 (2 ^ w - k.val - 1)).map fun i => bit (i ≤ drawn T j d))) s ?_)
      fun r ⟨a, b, hot, above, q, q1, q2⟩ => ⟨⟨a, b⟩, hot, above, q, q1.imp fun v _ y => by cases v <;> exact y, q2.imp fun v _ y => by cases v <;> exact y⟩
    rw [run_map]
    exact spec_bind (halves_room h T k.val u hm hT hl lx hx hj hd) fun r p => .ret ⟨p.1, p.2.1, _, _, rfl, p.2.2.2⟩
  · have ec : cell.val.length = w := hx.length_eq.trans lx
    obtain ⟨-, w1, w7⟩ := hT.cells
    have big : 2 ^ w ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
    have El : drawn T j d < 2 ^ w := by
      unfold drawn; dsimp only; split
      exacts [number_lt j, hT.others _ (number_lt j)]
    refine spec_mono (by_runs (P := fun r => used r.2 (m + 21000) ∧ Le holds c r.2 ∧ gives r.2 r.1
      ((List.range (2 ^ w)).map fun i : ℕ => bit (Passes (2 ^ w) k.val (number x) (drawn T j d) i)))
      ((s3 T (by rwa [ej]) (by rwa [ed])).2 k cell (ec.trans ej.symm) (by rwa [ej])) ?_) fun r p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
    rw [verdictsBy_eq, run_bind, ec]
    refine spec_bind (halves_room (g.stays [] []) T k.val ⟨u, e⟩ (by omega) hT hl lx hx hj hd) fun r ⟨⟨u1, e1⟩, l1, ⟨b1, b2⟩, p1, p2⟩ => ?_
    refine spec_mono (lasts_room g _ _ (List.range (2 ^ w)) r.2 _ [] [] u1 e1 (by simp; omega) fun i hi =>
      verdict_form w1 w7 v.1 (lx ▸ number_lt x) El (List.mem_range.1 hi) b1 (b2 v.1 (lively_of hT v)) p1 p2)
      fun r' ⟨u2, l2, e2⟩ => ⟨h.room.2 _ _ _ u2 (by simp; omega), l1.trans l2, e2⟩

end Refine.Frazil.Tables.Proof
