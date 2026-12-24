import RangeKeys.Proof.Reads
/-! # Late names: a body is uniform, and the pad of a lot is set when the lot is shown -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q α β σ τ : Type} {R : Q → Type}

/-! ## A change of variables on two tables -/
section Shift
variable {O X : Type} {VO : O → Type} {Y Y' : X → Type} (s : (x : X) → Y x → Y' x → Y' x)
def shifted (g : (z : O ⊕ X ⊕ X) → Two VO (Two Y Y') z) : (z : O ⊕ X ⊕ X) → Two VO (Two Y Y') z
  | .inr (.inr x) => s x (g (.inr (.inl x))) (g (.inr (.inr x)))
  | z => g z
def joined : (z : O ⊕ X ⊕ X) → Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) (Two VO (Two Y Y') z)
  | .inl z => call (Sum.inl z)
  | .inr (.inl x) => Prod.fst <$> call (Sum.inr x)
  | .inr (.inr x) => Prod.snd <$> call (Sum.inr x)
def moved : (z : O ⊕ X) → Two VO (fun x => Y x × Y' x) (id z) → Two VO (fun x => Y x × Y' x) z
  | .inl _, v => v
  | .inr x, v => (v.1, s x v.1 v.2)
def paired (g : (z : O ⊕ X ⊕ X) → Two VO (Two Y Y') z) : (z : O ⊕ X) → Two VO (fun x => Y x × Y' x) z
  | .inl z => g (.inl z)
  | .inr x => (g (.inr (.inl x)), g (.inr (.inr x)))
/-- The second table may be read through maps that keep its distribution and that the first table names. -/
theorem le_of_shift [∀ z, Countable (VO z)] [∀ x, Countable (Y x)] [∀ x, Countable (Y' x)] (νO : (z : O) → PMF (VO z))
    (μ : (x : X) → PMF (Y x)) (μ' : (x : X) → PMF (Y' x)) (hs : ∀ x y, (μ' x).map (s x y) = μ' x)
    {p p' : Prog (O ⊕ X ⊕ X) (Two VO (Two Y Y')) Bool} (h : ∀ g, fixed (shifted s g) p true ≤ fixed g p' true) :
    lazy (laws νO (laws μ μ')) p (fun _ => none) true ≤ lazy (laws νO (laws μ μ')) p' (fun _ => none) true := by
  have half (g) (q : Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) Bool) : fixed g (q.via halved) = fixed (paired g) q :=
    fixed_via' g _ _ (fun z => by rcases z with z | x <;> rfl) q
  have t1 := Moment.tables.2.2.1 O X Bool VO νO Y Y' μ μ'
  have t2 := Moment.tables.1 _ _ Bool _ _ (laws νO fun x => (μ x).bind fun y => (μ' x).map (y, ·))
    (laws νO fun x => (μ x).bind fun y => (μ' x).map (y, ·)) id (moved s) (p.via joined) injective_id fun z => by
      rcases z with z | x
      · exact PMF.map_id _
      · show ((μ x).bind _).map _ = (μ x).bind _
        rw [PMF.map_bind]; refine congrArg _ (funext fun y => ?_)
        rw [PMF.map_comp]; conv_rhs => rw [← hs x y, PMF.map_comp]
        rfl
  refine (lazy_le_of_fixed _ (p' := (p.via joined).via halved) fun g => le_of_eq ?_).trans ?_
  · rw [half, fixed_via' (paired g) _ g fun z => by rcases z with z | x | x <;> rfl]
  rw [t1, ← t2, ← t1]
  refine lazy_le_of_fixed _ fun g => le_of_eq_of_le ?_ (h g)
  rw [half, fixed_via' (paired g) _ (fun z => moved s z (paired g z)) fun _ => rfl,
    fixed_via' _ _ (shifted s g) fun z => by rcases z with z | x | x <;> rfl]
end Shift

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {I : σ → Prop}
    (e : ∀ x s, I s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (hh : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2) (p : Prog Q R α) {s : σ} (hs : I s) :
    (lawWith h p s).map Prod.fst = (lawWith h' p (abs s)).map Prod.fst := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)

/-! ## The list of names shown -/
abbrev Listed (G : Setting) := List (Label G × Op)
def shownOf (pad : Label G → Cover G) (s : Listed G) : Shown G := fun e =>
  if h : ∃ n, (e, n) ∈ s then some (h.choose, pad e) else none
variable {pad : Label G → Cover G} {s : Listed G}
theorem shownOf_mem (hs : (s.map Prod.fst).Nodup) {e n} (h : (e, n) ∈ s) : shownOf pad s e = some (n, pad e) := by
  have x : ∃ n, (e, n) ∈ s := ⟨n, h⟩
  rw [shownOf, dif_pos x, show x.choose = n from congrArg Prod.snd (List.inj_on_of_nodup_map hs x.choose_spec h rfl)]
theorem shownOf_none {e} (h : ∀ n, (e, n) ∉ s) : shownOf pad s e = none := dif_neg fun ⟨n, x⟩ => h n x
theorem nodup_add (hs : (s.map Prod.fst).Nodup) {e} (h : ∀ n, (e, n) ∉ s) (n) : ((s ++ [(e, n)]).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hs, by simp, fun a ha b hb c => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  have : b = e := by simpa using hb
  exact h p.2 (by rw [← this, ← c]; exact hp)
theorem shownOf_add (hs : (s.map Prod.fst).Nodup) {e} (h : ∀ n, (e, n) ∉ s) (n) :
    shownOf pad (s ++ [(e, n)]) = update (shownOf pad s) e (some (n, pad e)) := by
  funext x
  by_cases c : x = e
  · subst c; rw [update_self, shownOf_mem (n := n) (nodup_add hs h n) (by simp)]
  · rw [update_of_ne c]
    by_cases y : ∃ m, (x, m) ∈ s
    · obtain ⟨m, hm⟩ := y; rw [shownOf_mem hs hm, shownOf_mem (nodup_add hs h n) (List.mem_append_left _ hm)]
    · rw [shownOf_none (not_exists.1 y), shownOf_none fun m hm => by simp [c, not_exists.1 y m] at hm]

/-! ## The box at a fixed table -/
abbrev KeyCell (G : Setting) := Keyed.Cell Op (Label G) (Label G)
abbrev KeyCell.Ans (G : Setting) : KeyCell G → Type := Keyed.Cell.Ans fun _ => Dig × Cover G
/-- The host of `Keyed.late`. -/
def lateHost : (x : Names G) → Listed G → Prog (KeyCell G) (KeyCell.Ans G) (Names.Reply G x × Listed G) :=
  fun x s => raise ((Keyed.late (N := Op) Eq (sealLaw G)).host x s)
theorem late_eq : Keyed.late (N := Op) Eq (sealLaw G) =
    Hop.box (Keyed.Cell.law (sealLaw G)) [] lateHost fun _ => True := by
  unfold lateHost Keyed.late Hop.box Game.on; simp only [raise_lower]
variable (g : Values G) (fresh : Label G → Op → Dig × Cover G) (A : Mat) (c : (z : Cell G) → Cell.Ans G z)
/-- The same host, on the lots shown. -/
def nameHost : (y : Names G ⊕ Cell G) → Shown G → PMF (Two (Names.Reply G) (Cell.Ans G) y × Shown G)
  | .inl (.ask n x), u => .pure (answerOf g fresh u x n, u)
  | .inl (.eval _ x _), u => .pure (((sealOf g x).1, padOf g A x), u)
  | .inl (.show e), u => (showP (padOf g A) e u).map fun v => (nameIn v e, v)
  | .inr z, u => .pure (c z, u)
variable {g fresh A} (T : (z : Cell G ⊕ KeyCell G) → Two (Cell.Ans G) (KeyCell.Ans G) z)
theorem late_step (h1 : ∀ e op, T (.inr (.base op e)) = fresh e op)
    (h2 : ∀ e, T (.inr (.own e e)) = ((sealOf g e).1, padOf g A e)) (y) (s : Listed G) (hs : (s.map Prod.fst).Nodup) :
    (fixed T (Hop.under (Cell.Ans G) lateHost y s)).map (fun r => (r.1, shownOf (padOf g A) r.2)) =
      nameHost g fresh A (fun z => T (.inl z)) y (shownOf (padOf g A) s) ∧
    ∀ r ∈ (fixed T (Hop.under (Cell.Ans G) lateHost y s)).support, (r.2.map Prod.fst).Nodup := by
  have still {γ : Type} {p : PMF (γ × Listed G)} {p' : PMF (γ × Shown G)} (v : γ) (e : p = .pure (v, s))
      (e' : p' = .pure (v, shownOf (padOf g A) s)) :
      p.map (fun r => (r.1, shownOf (padOf g A) r.2)) = p' ∧ ∀ r ∈ p.support, (r.2.map Prod.fst).Nodup := by
    subst e e'; exact ⟨PMF.pure_map _ _, fun r hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]⟩
  rcases y with x | z
  swap
  · exact still _ rfl rfl
  rw [show fixed T (Hop.under (Cell.Ans G) lateHost (.inl x) s) = fixed (fun z => T (.inr z)) (lateHost x s) from
    fixed_via' T _ _ (fun _ => rfl) _]
  cases x with
  | eval h x ok => subst ok; exact still _ (by rw [← h2]; rfl) rfl
  | ask n x =>
    simp only [lateHost, Keyed.late, Hop.box, Game.on, raise_lower]
    split
    · rename_i p hp
      have m := List.mem_of_find?_eq_some hp
      have q := List.find?_some hp
      simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at q
      obtain ⟨e, m'⟩ := p
      obtain ⟨rfl, rfl⟩ : m' = n ∧ e = x := q
      exact still ((sealOf g e).1, padOf g A e) (by rw [← h2]; rfl) (by
        rw [nameHost, answerOf, shownOf_mem hs m, Option.filter_some, if_pos (decide_eq_true rfl)]; rfl)
    · rename_i hp
      have q : (x, n) ∉ s := fun m => by simpa using List.find?_eq_none.1 hp _ m
      refine still (fresh x n) (by rw [← h1]; rfl) ?_
      have : (shownOf (padOf g A) s x).filter (·.1 = n) = none := by
        by_cases y : ∃ m, (x, m) ∈ s
        · obtain ⟨m, hm⟩ := y
          have : m ≠ n := fun e => q (e ▸ hm)
          simp [shownOf_mem hs hm, this]
        · rw [shownOf_none (not_exists.1 y)]; rfl
      rw [nameHost, answerOf, this]; rfl
  | «show» e =>
    simp only [lateHost, Keyed.late, Hop.box, Game.on, raise_lower]
    split
    · rename_i p hp
      have m := List.mem_of_find?_eq_some hp
      have q := List.find?_some hp
      obtain ⟨e', n⟩ := p
      obtain rfl : e' = e := by simpa using q
      exact still n rfl (by simp [nameHost, showP, shownOf_mem hs m, nameIn, PMF.pure_map])
    · rename_i hp
      have q : ∀ n, (e, n) ∉ s := fun n m => by simpa using List.find?_eq_none.1 hp _ m
      refine ⟨?_, fun r hr => ?_⟩
      · rw [nameHost, showP, if_pos (shownOf_none q), PMF.map_comp]
        show ((unif Op).bind _).map _ = (unif Op).bind _
        rw [PMF.map_bind]; refine congrArg _ (funext fun n => ?_)
        show (PMF.pure _).map _ = PMF.pure _
        rw [PMF.pure_map, shownOf_add hs q]; simp [nameIn]
      · obtain ⟨n, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nodup_add hs q n

/-! ## The needs, met through names -/
variable (E : Fin G.f ↪ Party G)
theorem law_each_pure {n : ℕ} {h : (x : Q) → σ → PMF (R x × σ)} {f : Fin n → Prog Q R α} {v : Fin n → α} {u}
    (e : ∀ i, lawWith h (f i) u = .pure (v i, u)) : lawWith h (each n f) u = .pure (v, u) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih (v := fun i => v i.succ) fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (x, u)) (Fin.cons_self_tail v)
theorem law_cell (z : Own G) (u) : lawWith (nameHost (valuesOf c) fresh A c) (cell z) u = .pure (c (.inr z), u) := lawWith_call ..
theorem law_points (e) (f : (Fin G.f → Dealt) → OnNames G α) (u) :
    lawWith (nameHost (valuesOf c) fresh A c) (cell (.points e) >>= f) u = lawWith (nameHost (valuesOf c) fresh A c) (f (pointsOf (valuesOf c) e)) u :=
  PMF.pure_bind _ _
theorem law_vec (e) (f : Pair → OnNames G α) (u) :
    lawWith (nameHost (valuesOf c) fresh A c) (cell (.vec e) >>= f) u = lawWith (nameHost (valuesOf c) fresh A c) (f (vecOf (valuesOf c) e)) u :=
  PMF.pure_bind _ _
theorem law_vecAt (e l u) : lawWith (nameHost (valuesOf c) fresh A c) (vecAt E e l) u = .pure (vecPart (valuesOf c) E e l, u) := by
  rw [vecAt, law_points, law_vec]; rfl
theorem law_vecsAt (κ π w l u) : lawWith (nameHost (valuesOf c) fresh A c) (vecsAt E κ π w l) u = .pure (vecsPart (valuesOf c) E κ π w l, u) := by
  rw [vecsAt, lawWith_seq, law_each_pure (v := fun i => if (π.place w i).1 ∈ G.C then 0 else
    vecPart (valuesOf c) E (κ, π.place w i) l) fun i => by split; exacts [rfl, law_vecAt ..], PMF.pure_bind]; rfl
theorem law_opAt (e l u) : lawWith (nameHost (valuesOf c) fresh A c) (opAt E e l) u =
    (showP (padOf (valuesOf c) A) e u).map fun v => (opPart (valuesOf c) E v e l, v) := by
  rw [opAt, lawWith_seq, nameOf, lawWith_call, nameHost, PMF.bind_map]
  refine congrArg _ (funext fun v => ?_)
  exact law_points ..
theorem law_ops {n : ℕ} (b : Fin n → Prop) [∀ i, Decidable (b i)] (e : Fin n → Label G) (l u) :
    lawWith (nameHost (valuesOf c) fresh A c) (each n fun i => if b i then pure 0 else opAt E (e i) l) u =
      (showAll (padOf (valuesOf c) A) (listed b e) u).map fun v =>
        (fun i => if b i then 0 else opPart (valuesOf c) E v (e i) l, v) := by
  induction n generalizing u with
  | zero => rw [listed, showAll, PMF.pure_map]; exact congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, listed, showAll_append, PMF.map_bind]
    simp only [lawWith_seq, ih, PMF.bind_map]
    by_cases h : b 0
    · rw [if_pos h, if_pos h, showAll, PMF.pure_bind]
      refine (PMF.pure_bind _ _).trans (congrArg _ (funext fun v => congrArg (fun x => PMF.pure (x, v)) (funext fun i => ?_)))
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (if_pos h).symm
    · rw [if_neg h, if_neg h, law_opAt, PMF.bind_map, showAll_one]
      refine bind_congr_support _ fun v hv => bind_congr_support _ fun v' hv' =>
        congrArg (fun x => PMF.pure (x, v')) (funext fun i => ?_)
      refine Fin.cases ?_ (fun _ => rfl) i
      obtain ⟨y, hy⟩ := showP_shown hv
      refine Eq.trans ?_ (if_neg h).symm
      show opPart _ E v (e 0) l = _
      rw [opPart, opPart, nameIn, nameIn, hy, showAll_stays hv' hy]
def namedAll (A : Mat) : (y : Need G ⊕ Bytes) → OnNames G (Wants G y) | .inl x => named E A x | .inr x => cellH x
theorem law_named (y u) : lawWith (nameHost (valuesOf c) fresh A c) (namedAll E A y) u = idealHost (valuesOf c) fresh E A y u := by
  rcases y with x | x
  swap
  · exact lawWith_call ..
  cases x with
  | hash x => exact lawWith_call ..
  | commit e op => exact lawWith_call ..
  | test e op => exact (lawWith_map ..).trans (by rw [askAt, lawWith_call, nameHost, PMF.pure_map]; rfl)
  | sealed e =>
    refine (law_vec ..).trans ((PMF.pure_bind _ _).trans ?_)
    exact congrArg (fun x => PMF.pure (((sealOf (valuesOf c) e).1, x), u))
      (add_sub_cancel (content A e.2.2 (vecOf (valuesOf c) e)) (sealOf (valuesOf c) e).2)
  | points e => exact (lawWith_map ..).trans (by rw [law_cell, PMF.pure_map]; rfl)
  | spare e l =>
    rw [namedAll, named, lawWith_seq, nameOf, lawWith_call, nameHost, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    rw [Function.comp_apply, law_points, lawWith_seq, law_vecAt, PMF.pure_bind]; exact law_vec ..
  | openings κ π w l => exact law_ops ..
  | response κ π v l b => simp only [namedAll, named, lawWith_seq, law_vecsAt, PMF.pure_bind]; rfl
/-- This code never reads the cell of a digest and body. -/
theorem named_only (A : Mat) (y) : Only (fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (namedAll E A y) := by
  have a {y : Names G ⊕ Cell G} (h : ∀ e, y ≠ .inr (.inr (.sealed e)) := by simp) :
      Only (fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (call y : OnNames G _) := only_call h
  have v (e l) : Only (fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (vecAt E e l) :=
    only_seq a fun _ => only_seq a fun _ => trivial
  have o (e l) : Only (fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (opAt E e l) :=
    only_seq a fun _ => only_seq a fun _ => trivial
  have vs (κ π w l) : Only (fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (vecsAt E κ π w l) :=
    only_seq (only_each fun _ => by split; exacts [trivial, v ..]) fun _ => trivial
  rcases y with x | x
  swap
  · exact a
  cases x with
  | hash x => exact a
  | commit e op => exact a
  | test e op => exact only_map _ a
  | sealed e => exact only_seq a fun _ => only_seq a fun _ => trivial
  | points e => exact only_map _ a
  | spare e l => exact only_seq a fun _ => only_seq a fun _ => only_seq (v ..) fun _ => only_seq a fun _ => trivial
  | openings κ π w l => exact only_each fun _ => by split; exacts [trivial, o ..]
  | response κ π u l b => exact only_seq (vs ..) fun _ => only_seq (vs ..) fun _ => trivial
/-- The code of `naming` at the matrix `a`. -/
def namingAt (𝒜 : Adversary G) (a : Rho × Mat) : OnNames G Bool := (core a false 𝒜).via (namedAll E a.2)
theorem naming_run (𝒜 : Adversary G) : (naming E).run 𝒜 () = aside (Cell.law G) (sample (unif _) >>= namingAt E 𝒜) := by
  refine (judged_run ..).trans (congrArg _ (congrArg _ (funext fun a => ?_)))
  have : serving cellH (fun A x u => (·, u) <$> named E A x) a.2 = fun y (u : Unit) => (·, u) <$> namedAll E a.2 y := by
    funext y u; rcases y with x | x <;> rfl
  rw [this, serve_still, Functor.map_map]; exact id_map _
variable {E} {w : ℕ}
theorem fixed_naming (𝒜 : Adversary G) (a : Rho × Mat) (h1 : ∀ e op, T (.inr (.base op e)) = fresh e op)
    (h2 : ∀ e, T (.inr (.own e e)) = ((sealOf g e).1, padOf g a.2 e)) (h3 : ∀ x, T (.inl (.inl x)) = g (.inl (.hash x)))
    (h4 : ∀ e, T (.inl (.inr (.points e))) = pointsOf g e) (h5 : ∀ e, T (.inl (.inr (.vec e))) = vecOf g e) :
    fixed T (Prod.fst <$> (namingAt E 𝒜 a).serve (Hop.under _ lateHost) []) = idealLaw g fresh E a 𝒜 := by
  let c : (z : Cell G) → Cell.Ans G z := fun | .inr (.sealed e) => sealOf g e | z => T (.inl z)
  have e1 : idealLaw (valuesOf c) fresh E a 𝒜 = idealLaw g fresh E a 𝒜 :=
    idealLaw_congr (g := valuesOf c) (g' := g) _ (fun x => h3 x) (funext fun _ => rfl) (funext fun e => h4 e)
      (funext fun e => h5 e) a 𝒜
  have e2 : padOf (valuesOf c) a.2 = padOf g a.2 := funext fun e => by
    rw [padOf, padOf, show sealOf (valuesOf c) e = sealOf g e from rfl, show vecOf (valuesOf c) e = vecOf g e from h5 e]
  have step := late_step (g := valuesOf c) (A := a.2) T h1 fun e => by rw [e2]; exact h2 e
  rw [Hop.fixed_map, fixed_serve', lawWith_abs_inv _ (fun y s hs => (step y s hs).1) (fun y s hs => (step y s hs).2) _
    (s := []) List.nodup_nil, ← e1, idealLaw, namingAt, lawWith_via]
  have e3 : shownOf (padOf (valuesOf c) a.2) [] = fun _ => none := funext fun _ => shownOf_none (by simp)
  rw [e3]; congr 2; funext y u
  rw [← law_named c E y u]
  refine lawWith_only (ok := fun y => ∀ e, y ≠ .inr (.inr (.sealed e))) (fun y u hy => ?_) (named_only E a.2 y) u
  rcases y with (_ | _ | _) | x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e <;> first | rfl | exact absurd rfl (hy e)

/-! ## Both games on one family of tables -/
abbrev Lefts (G : Setting) := Cell G ⊕ KeyCell G
abbrev Twice (G : Setting) := Label G × Label G
abbrev Joint (G : Setting) : Lefts G ⊕ Twice G ⊕ Twice G → Type :=
  Two (Two (Cell.Ans G) (KeyCell.Ans G)) (Two (fun _ => Pair) fun _ => Dig × Cover G)
instance countableKeyCell : ∀ z, Countable (KeyCell.Ans G z)
  | .base .. | .own .. => inferInstanceAs (Countable (Dig × Cover G))
  | .name _ => inferInstanceAs (Countable Op)
def fromLeft : Lefts G → Lefts G ⊕ Twice G ⊕ Twice G
  | .inl (.inr (.vec e)) => .inr (.inl (e, e))
  | .inr (.own h x) => .inr (.inr (h, x))
  | z => .inl z
def backLeft : (z : Lefts G) → Joint G (fromLeft z) → Two (Cell.Ans G) (KeyCell.Ans G) z
  | .inl (.inl _), v | .inl (.inr (.cm ..)), v | .inl (.inr (.pad ..)), v | .inl (.inr (.sealed _)), v
  | .inl (.inr (.points _)), v | .inl (.inr (.vec _)), v | .inr (.base ..), v | .inr (.own ..), v | .inr (.name _), v => v
def fromRight : Cell G ⊕ Label G × Op → Lefts G ⊕ Twice G ⊕ Twice G
  | .inl (.inr (.vec e)) => .inr (.inl (e, e))
  | .inl (.inr (.sealed e)) => .inr (.inr (e, e))
  | .inl z => .inl (.inl z)
  | .inr x => .inl (.inr (.base x.2 x.1))
def backRight : (z : Cell G ⊕ Label G × Op) → Joint G (fromRight z) → Two (Cell.Ans G) (Fresh G) z
  | .inl (.inl _), v | .inl (.inr (.cm ..)), v | .inl (.inr (.pad ..)), v | .inl (.inr (.sealed _)), v
  | .inl (.inr (.points _)), v | .inl (.inr (.vec _)), v | .inr _, v => v
theorem fromLeft_injective : Injective (fromLeft (G := G)) := by
  rintro ((x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e) | _ | _ | _) ((x' | ⟨e', op'⟩ | ⟨e', d'⟩ | e' | e' | e') | _ | _ | _) h <;>
    simp_all [fromLeft]
theorem fromRight_injective : Injective (fromRight (G := G)) := by
  rintro ((x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e) | ⟨e, op⟩) ((x' | ⟨e', op'⟩ | ⟨e', d'⟩ | e' | e' | e') | ⟨e', op'⟩) h <;>
    simp_all [fromRight]
def jointLaw (G : Setting) : (z : Lefts G ⊕ Twice G ⊕ Twice G) → PMF (Joint G z) :=
  laws (laws (Cell.law G) (Keyed.Cell.law (sealLaw G))) (laws (fun x => lotLaw x.2.2.2) fun _ => unif _)
/-- The pad is the body less the content. -/
def unmask (A : Mat) (x : Twice G) (v : Pair) (o : Dig × Cover G) : Dig × Cover G := (o.1, o.2 - content A x.2.2.2 v)
theorem seals : Seals := by
  intro G E w hG 𝒜
  rw [factorBox, factoring, chance_reading, late_eq, box_aside _ _ _ _ (naming_run E 𝒜), serve_draw]
  refine bind_le fun a => ?_
  have tl := Moment.tables.1 _ _ Bool _ _ (laws (Cell.law G) (Keyed.Cell.law (sealLaw G))) (jointLaw G) fromLeft backLeft
    (Prod.fst <$> (namingAt E 𝒜 a).serve (Hop.under _ lateHost) []) fromLeft_injective fun z => by
      rcases z with (x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e) | _ | _ | _ <;> exact PMF.map_id _
  have tr := Moment.tables.1 _ _ Bool _ _ (laws (Cell.law G) fun _ : Label G × Op => unif (Dig × Cover G)) (jointLaw G)
    fromRight backRight (Prod.fst <$> (readingAt E 𝒜 a).serve (Hop.under _ fun x u => (·, u) <$> call x) ())
    fromRight_injective fun z => by rcases z with (x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e) | _ <;> exact PMF.map_id _
  refine le_of_eq_of_le (congrArg (· true) tl.symm) (le_of_le_of_eq (le_of_shift (unmask a.2) _ _ _
    (fun x v => unif_map_equiv ((Equiv.refl Dig).prodCongr (Equiv.subRight (content a.2 x.2.2.2 v)))) fun T => le_of_eq ?_)
    (congrArg (· true) tr))
  rw [fixed_via' _ _ (fun z => backLeft z (shifted (unmask a.2) T (fromLeft z))) fun _ => rfl,
    fixed_via' T _ (fun z => backRight z (T (fromRight z))) fun _ => rfl,
    fixed_under _ _ (fun x => T (.inl (.inr (.base x.2 x.1)))) fun _ => rfl, fixed_reading hG]
  refine congrArg (· true) (fixed_naming (g := valuesOf fun z => backRight (.inl z) (T (fromRight (.inl z))))
    (fresh := fun e op => T (.inl (.inr (.base op e)))) _ 𝒜 a ?_ ?_ ?_ ?_ ?_) <;> intros <;> rfl
end RangeKeys
