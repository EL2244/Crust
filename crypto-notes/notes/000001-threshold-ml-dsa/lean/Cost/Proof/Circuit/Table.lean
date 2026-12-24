import Cost.Proof.Circuit.Run
/-! # What is read of a result follows from what the circuit reads and pays for

The circuit answers a call from the place where it stands, so its answers take the shape of that place. True answers
extend to such answers, and the circuit's value is then the value of the run. -/
noncomputable section
namespace Cost.Circuit
open Classical Common Val Cost.Circuit.Shape
open Data (code)
variable {L : Lent} {a g n : ℕ} {f f' : Option ℕ → Shape → Val → Val} {r r' : Val → Shape → Val → Val}

variable (L a g) in
/-- The value of laid code, where f answers each call at a place and r each read of a table at a key in superposition. -/
def seen (f : Option ℕ → Shape → Val → Val) (r : Val → Shape → Val → Val) : Code → Shape → Val → Val
  | .id, _, v => v | .fst, _, v => v.fst | .snd, _, v => v.snd | .num m, _, _ => num m
  | .op o, t, v => match o, t.left, t.right.value with | .get, Shape.table T u, none => r T u v.snd | _, _, _ => (o.run v.fst v.snd).1
  | .pair c c', t, v => pair (seen f r c t v) (seen f r c' t v)
  | .comp c c', t, v => seen f r c (((lay L a g c' t).map (·.out)).getD t) (seen f r c' t v)
  | .ite b c c', t, v => if seen f r b t v = num 0 then seen f r c' t v else seen f r c t v
  | .ask, t, v => f none t v | .keep j, t, v => f (some j) t v | _, _, _ => num 0
/-- The lent shapes hold the answers, and the shape of a table's cells holds each read. -/
def Lent.Hold (L : Lent) (f : Option ℕ → Shape → Val → Val) : Prop := ∀ j t u, L.out j t = some u → ∀ v, u.Holds (f j t v)
def Reads (r : Val → Shape → Val → Val) : Prop := ∀ T u k, (Shape.table T u).Holds T → u.Holds (r T u k)
variable (L g n f f') in
/-- The answers agree on each need whose permutations cost at most n. -/
def Near : Prop := ∀ j t u e k, L.out j t = some u → t.Holds k → g * max 1 (L.squeeze j t u e) ≤ n → e.Same (f j t k) (f' j t k)
variable (a n r r') in
/-- The reads agree on each need whose wires cost at most n. -/
def Close : Prop := ∀ T u k e, (Shape.table T u).Holds T → u.reads e * a ≤ n → e.Same (r T u k) (r' T u k)
theorem seen_op {o : Op} {t : Shape} : (∃ T u, o = .get ∧ t.left = Shape.table T u ∧ t.right.value = none ∧
    ∀ f r v, seen L a g f r (.op o) t v = r T u v.snd) ∨ ∀ f r v, seen L a g f r (.op o) t v = (o.run v.fst v.snd).1 := by
  unfold seen; split
  exacts [.inl ⟨_, _, rfl, ‹_›, ‹_›, fun _ _ _ => rfl⟩, .inr fun _ _ _ => rfl]
theorem lay_read {t u : Shape} {T : Val} {z : Laid} (h : lay L a g (.op .get) t = some z) (e : t.left = Shape.table T u) (e' : t.right.value = none) :
    (∀ w x y, t ≠ cell w x y) ∧ laid u t.right.text (fun d => ((t.right.whole + u.reads d + 2 * a) * a, .part 0 .none .all)) = some z := by
  obtain ⟨c, ⟨_, _, -, q, -⟩ | h⟩ := lay_op h
  · rw [e'] at q; cases q
  · rw [e] at h; simp only [wired] at h; split_ifs at h; exact ⟨c, h⟩
theorem table_self {T v : Val} {u : Shape} (h : (Shape.table T u).Holds v) : (Shape.table T u).Holds T := ⟨rfl, h.2⟩
theorem seen_holds (F : L.Hold f) (C : Reads r) : ∀ {c : Code} {t : Shape} {z : Laid} {v : Val}, lay L a g c t = some z → t.Holds v →
    z.out.Holds (seen L a g f r c t v) := by
  intro c
  induction c with intro t z v h s
  | id => exact (laid_eq h).1 ▸ s
  | fst => exact (laid_eq h).1 ▸ (part_holds s).1
  | snd => exact (laid_eq h).1 ▸ (part_holds s).2
  | num => exact (laid_eq h).1 ▸ rfl
  | op o =>
    obtain ⟨T, u, rfl, e, e', q⟩ | q := seen_op (L := L) (a := a) (g := g) (o := o) (t := t) <;> rw [q]
    · obtain ⟨c, h⟩ := lay_read h e e'
      rw [(laid_eq h).1]; exact C _ _ _ (table_self (e ▸ (sides' c s).1))
    · obtain ⟨c, ⟨x, y, e, e', h⟩ | h⟩ := lay_op h
      · rw [(laid_eq h).1, value_eq e (sides' c s).1, value_eq e' (sides' c s).2]; rfl
      · exact (wired_good h (sides' c s).1 (sides' c s).2 (sides' c s).1 (sides' c s).2).1
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    rw [(laid_eq h).1]; exact both_holds (ih hx s) (ih' hy s)
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    rw [(laid_eq h).1, seen, hx]; exact ih hy (ih' hx s)
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, ⟨_, _, _, x, y, -, hx, hy, h⟩ | ⟨y, e, hy, h⟩ | ⟨x, e, hx, h⟩⟩ := lay_ite h <;> rw [(laid_eq h).1, seen]
    · split
      exacts [(join_holds ..).2 _ (ih' hy s), (join_holds ..).1 _ (ih hx s)]
    · rw [if_pos (e _ (ib hk s))]; exact ih' hy s
    · rw [if_neg (e _ (ib hk s))]; exact ih hx s
  | ask | keep => obtain ⟨_, e, h⟩ := lay_call h; exact (laid_eq h).1 ▸ F _ _ _ e _
  | _ => cases h
/-- What is read of the result follows from what the circuit reads of its input, of answers and of cells. -/
theorem seen_back (F : L.Hold f) (F' : L.Hold f') (C : Reads r) (C' : Reads r') (N : Near L g n f f') (K : Close a n r r') :
    ∀ {c : Code} {t : Shape} {z : Laid} {v v' : Val} {d : Need}, lay L a g c t = some z → t.Holds v → t.Holds v' →
    (z.back d).1 ≤ n → (z.back d).2.Same v v' → d.Same (seen L a g f r c t v) (seen L a g f' r' c t v') := by
  intro c
  induction c with (intro t z v v' d h s s' hn e; have o := seen_holds F C h s; have o' := seen_holds F' C' h s')
  | id => exact laid_back (P := fun r => r.2.Same v v') h s s' e id
  | fst => exact laid_back (P := fun r => r.2.Same v v') h (part_holds s).1 (part_holds s').1 e fun p => p.2.1
  | snd => exact laid_back (P := fun r => r.2.Same v v') h (part_holds s).2 (part_holds s').2 e fun p => p.2.2
  | num => exact .refl ..
  | op p =>
    obtain ⟨T, u, rfl, e₁, e₂, q⟩ | q := seen_op (L := L) (a := a) (g := g) (o := p) (t := t)
    · obtain ⟨c, h⟩ := lay_read h e₁ e₂
      rw [(laid_eq h).1] at o o'
      refine laid_back (P := fun r => r.1 ≤ n ∧ r.2.Same v v') h o o' ⟨hn, e⟩ fun p => ?_
      rw [q, q, show v.snd = v'.snd from p.2.2.2]
      exact K _ _ _ _ (table_self (e₁ ▸ (sides' c s).1)) ((Nat.mul_le_mul_right a (by omega)).trans p.1)
    · obtain ⟨c, ⟨x, y, -, -, h⟩ | h⟩ := lay_op h
      · rw [(laid_eq h).1] at o o'; exact .of_eq (o.trans o'.symm)
      · rw [q, q]
        exact (wired_good h (sides' c s).1 (sides' c s).2 (sides' c s').1 (sides' c s').2).2.2 d v v' rfl rfl rfl rfl e
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    rw [(laid_eq h).1] at o o'
    exact laid_back (P := fun r => r.1 ≤ n ∧ r.2.Same v v') h o o' ⟨hn, e⟩ fun p =>
      .pair (ih hx s s' (le_of_add_le_left p.1) p.2.union.1) (ih' hy s s' (le_of_add_le_right p.1) p.2.union.2)
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    rw [(laid_eq h).1] at o o'
    refine laid_back (P := fun r => r.1 ≤ n ∧ r.2.Same v v') h o o' ⟨hn, e⟩ fun p => ?_
    rw [seen, seen, hx]
    exact ih hy (seen_holds F C hx s) (seen_holds F' C' hx s') (le_of_add_le_left p.1) (ih' hx s s' (le_of_add_le_right p.1) p.2)
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, ⟨w, _, _, x, y, ek, hx, hy, h⟩ | ⟨y, ek, hy, h⟩ | ⟨x, ek, hx, h⟩⟩ := lay_ite h <;> rw [(laid_eq h).1] at o o' <;>
      refine laid_back (P := fun r => r.1 ≤ n ∧ r.2.Same v v') h o o' ⟨hn, e⟩ fun p => ?_
    · have p1 := p.1
      dsimp only at p1
      have same := (ib hk s s' (by omega) p.2.union.1).zero (ek ▸ seen_holds F C hk s) (ek ▸ seen_holds F' C' hk s')
      refine .of_trim o o' ?_
      rw [seen, seen]
      by_cases q : seen L a g f r b t v = num 0
      · rw [if_pos q, if_pos (same.1 q)]; exact ih' hy s s' (by omega) p.2.union.2.union.2
      · rw [if_neg q, if_neg (mt same.2 q)]; exact ih hx s s' (by omega) p.2.union.2.union.1
    · rw [seen, seen, if_pos (ek _ (seen_holds F C hk s)), if_pos (ek _ (seen_holds F' C' hk s'))]; exact ih' hy s s' p.1 p.2
    · rw [seen, seen, if_neg (ek _ (seen_holds F C hk s)), if_neg (ek _ (seen_holds F' C' hk s'))]; exact ih hx s s' p.1 p.2
  | ask | keep =>
    obtain ⟨u, eu, h⟩ := lay_call h
    rw [(laid_eq h).1] at o o'
    refine laid_back (P := fun r => r.1 ≤ n ∧ r.2.Same v v') h o o' ⟨hn, e⟩ fun p => ?_
    obtain rfl : v = v' := p.2
    exact N _ _ _ _ _ eu s ((Nat.mul_le_mul_left g (Nat.le_add_left ..)).trans (le_of_add_le_right p.1))
  | _ => cases h

/-! ## True answers -/
variable {Q' β γ : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ} {w w' : Val ⊕ ℕ × Val → Val}
/-- Each table of such replies and values gives true answers. -/
theorem truly_of (y : ∀ x, R' x) (hy : ∀ x, (code (y x)).size ≤ ρ) (o : ℕ × Val → Val) (ho : ∀ j v, o (j, v) ∈ (E.law j v).support) :
    Truly R' E ρ (Sum.elim (fun v => if h : Codes Q' v then code (y h.choose) else num 0) o) :=
  ⟨fun _ h => ⟨_, y h.choose, h.choose_spec, dif_pos h, hy _⟩, ho⟩
/-- w at each call that a run may make, and elsewhere some value of the lent shape. -/
def placed (L : Lent) (Q' : Type) [Data Q'] (w : Val ⊕ ℕ × Val → Val) (j : Option ℕ) (t : Shape) (v : Val) : Val :=
  if t.Holds v ∧ (j = none → Codes Q' v) then w (point j v)
  else if h : ∃ p, ∀ u, L.out j t = some u → u.Holds p then h.choose else num 0
def cells : Val → Shape → Val → Val := fun T _ k => T.get k.path
theorem cells_reads : Reads cells := fun _ _ k h => h.2 k
theorem placed_hold (F : L.Fits R' E ρ) (U : L.Full) (T : Truly R' E ρ w) : L.Hold (placed L Q' w) := fun j t u e v => by
  unfold placed
  split_ifs with h k
  · cases j with
    | none => obtain ⟨x, y, rfl, q, hy⟩ := T.1 v (h.2 rfl); exact (show w (.inl _) = _ from q) ▸ F.1 t u e x h.1 y hy
    | some j => exact F.2 j t u e v h.1 _ (T.2 j v)
  · exact k.choose_spec u e
  · obtain ⟨p, hp⟩ := U j t u e
    exact (k ⟨p, fun _ e' => Option.some.inj (e.symm.trans e') ▸ hp⟩).elim
theorem fixedBy_bind (p : Run β) (k : β → Run γ) : fixedBy w (p.bind k) = (fixedBy w p).bind fun b => fixedBy w (k b) := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask x _ ih => exact ih _
theorem ends_fixed (T : Truly R' E ρ w) {P : β → ℕ → Prop} {b : β} : ∀ {p : Run β} {m}, Ends R' E ρ P p m → fixedBy w p = some b → ∃ k, P b k
  | .ret _, _, h, e => ⟨_, Option.some.inj e ▸ h⟩
  | .draw .., _, _, e => nomatch e
  | .ask (.inl v) _, _, h, e => let ⟨x, y, c, q, hy⟩ := T.1 v h.1; ends_fixed T (h.2 x c y hy) (q ▸ e)
  | .ask (.inr z) _, _, h, e => ends_fixed T (h _ (T.2 z.1 z.2)) e
theorem gives_fixed (T : Truly R' E ρ w) {c : Code} {v b : Val} {m : ℕ} {P : Val → Prop} (h : Gives R' E ρ c v P)
    (e : fixedBy w (run E c v) = some (b, m)) : P b := (ends_fixed T h e).choose_spec
variable (L R' E ρ) in
/-- True answers extend to answers that the lent shapes hold. Under them, and with true reads, the circuit's value is the
value of each run whose calls are codes. -/
def Matches : Prop := ∀ w, Truly R' E ρ w → L.Hold (placed L Q' w) ∧ ∀ a g c t z v, lay L a g c t = some z → t.Holds v →
  Gives R' E ρ c v (fun _ => True) → ∃ m, fixedBy w (run E c v) = some (seen L a g (placed L Q' w) cells c t v, m)
theorem run_seen (F : L.Fits R' E ρ) (U : L.Full) : Matches L R' E ρ := fun w T => by
  have H := placed_hold F U T
  refine ⟨H, fun a g c => ?_⟩
  induction c with intro t z v h s r
  | id | fst | snd | num => exact ⟨_, rfl⟩
  | op o =>
    obtain ⟨T, u, rfl, e, e', q⟩ | q := seen_op (L := L) (a := a) (g := g) (o := o) (t := t) <;> rw [q]
    · have p : (Shape.table T u).Holds v.fst := e ▸ (sides' (lay_read h e e').1 s).1
      rw [← p.1]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | ask => rw [seen, placed, if_pos ⟨s, fun _ => r.1⟩]; exact ⟨_, rfl⟩
  | keep => rw [seen, placed, if_pos ⟨s, nofun⟩]; exact ⟨_, rfl⟩
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, -⟩ := lay_pair h
    obtain ⟨m, e⟩ := ih _ _ _ hx s ((gives_pair.1 r).mono fun _ _ => trivial)
    obtain ⟨m', e'⟩ := ih' _ _ _ hy s (gives_fixed T (gives_pair.1 r) e)
    exact ⟨_, (fixedBy_bind ..).trans (by rw [e]; exact (fixedBy_bind ..).trans (by rw [e']; rfl))⟩
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, -⟩ := lay_comp h
    obtain ⟨m, e⟩ := ih' _ _ _ hx s ((gives_comp.1 r).mono fun _ _ => trivial)
    obtain ⟨m', e'⟩ := ih _ _ _ hy (seen_holds H cells_reads hx s) (gives_fixed T (gives_comp.1 r) e)
    rw [seen, hx]
    exact ⟨_, (fixedBy_bind ..).trans (by rw [e]; exact (fixedBy_bind ..).trans (by rw [e']; rfl))⟩
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, K⟩ := lay_ite h
    obtain ⟨m, e⟩ := ib _ _ _ hk s ((gives_ite.1 r).mono fun _ _ => trivial)
    have p := seen_holds H cells_reads hk s
    have G := gives_fixed T (gives_ite.1 r) e
    obtain ⟨m', e'⟩ : ∃ m', fixedBy w (if seen L a g (placed L Q' w) cells b t v = num 0 then run E c' v else run E c v) =
        some (seen L a g (placed L Q' w) cells (.ite b c c') t v, m') := by
      rw [seen]
      obtain ⟨_, _, _, x, y, -, hx, hy, -⟩ | ⟨y, q, hy, -⟩ | ⟨x, q, hx, -⟩ := K
      · split_ifs at G ⊢; exacts [ih' _ _ _ hy s G, ih _ _ _ hx s G]
      · rw [if_pos (q _ p)] at G; rw [if_pos (q _ p), if_pos (q _ p)]; exact ih' _ _ _ hy s G
      · rw [if_neg (q _ p)] at G; rw [if_neg (q _ p), if_neg (q _ p)]; exact ih _ _ _ hx s G
    exact ⟨_, (fixedBy_bind ..).trans (by rw [e]; exact (fixedBy_bind ..).trans (by rw [e']; rfl))⟩
  | _ => cases h
theorem run_back (F : L.Fits R' E ρ) (U : L.Full) : Follows L R' E ρ := fun w w' T T' a g c t z v v' d h s s' G G' e N => by
  obtain ⟨H, M⟩ := run_seen F U w T; obtain ⟨H', M'⟩ := run_seen F U w' T'
  obtain ⟨m, q⟩ := M a g c t z v h s G; obtain ⟨m', q'⟩ := M' a g c t z v' h s' G'
  refine ⟨_, m, _, m', q, q', seen_back H H' cells_reads cells_reads (fun j t u e k o p l => ?_) (fun _ _ _ _ _ _ => .refl ..) h s s' le_rfl e⟩
  unfold placed
  by_cases c : t.Holds k ∧ (j = none → Codes Q' k)
  · rw [if_pos c, if_pos c]; exact N j t u e k o p c.2 l
  · rw [if_neg c, if_neg c]; exact .refl ..
end Cost.Circuit
