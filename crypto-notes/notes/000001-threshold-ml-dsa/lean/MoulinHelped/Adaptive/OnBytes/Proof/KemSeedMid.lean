import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedCount
/-! # From names that are drawn late to private streams -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.ToMid
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing)
open scoped ENNReal
variable {b : ℕ}

abbrev KCell (b : ℕ) := Keyed.Cell Dig (Fin b) Bytes
abbrev KAns (b : ℕ) : KCell b → Type := Keyed.Cell.Ans (fun _ : Bytes => Stream)
abbrev Both (b : ℕ) : SrcCell ⊕ KCell b → Type := Two (fun _ : SrcCell => Stream) (KAns b)
abbrev bothLaw (b : ℕ) : (z : SrcCell ⊕ KCell b) → PMF (Both b z) :=
  laws (fun _ : SrcCell => unif Stream) (Keyed.Cell.law fun _ : Bytes => unif Stream)

def hostLate : (x : KCall b) → List (Fin b × Dig) → Prog (KCell b) (KAns b) (KReply b x × List (Fin b × Dig))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may b p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif Dig) fun n => .ret (n, s ++ [(h, n)])
theorem late_on : Keyed.late (may b) (fun _ : Bytes => unif Stream) =
    Game.on (Keyed.Cell.law fun _ : Bytes => unif Stream) (pure ((), [])) hostLate fun a _ => pure (a && decide True) := by
  unfold Keyed.late Hop.box
  congr 1
  · funext x s
    cases x with
    | ask n x =>
      dsimp only [hostLate]
      generalize hq : List.find? _ s = o
      have e : (s.find? fun p => p.2 = n ∧ may b p.1 x) = o := by rw [← hq]; congr!
      try rw [e]
      cases o <;> rfl
    | eval h x ok => rfl
    | «show» h =>
      dsimp only [hostLate]
      generalize hq : List.find? _ s = o
      have e : s.find? (·.1 = h) = o := by rw [← hq]; congr!
      try rw [e]
      cases o <;> rfl
  · funext a s; congr
theorem pure_le {A B : Type} {p : PMF A} {p' : PMF B} {a : A} {a' : B} {F : A → ℝ≥0∞} {F' : B → ℝ≥0∞} (e : p = .pure a) (e' : p' = .pure a')
    (h : F a ≤ F' a') : avg p F ≤ avg p' F' := by rw [e, e', avg_pure, avg_pure]; exact h
theorem bind_le {A B C : Type} {p : PMF A} {p' : PMF B} {q : PMF C} {a : C → A} {a' : C → B} {F : A → ℝ≥0∞} {F' : B → ℝ≥0∞}
    (e : p = q.bind fun c => .pure (a c)) (e' : p' = q.bind fun c => .pure (a' c)) (h : ∀ c, F (a c) ≤ F' (a' c)) : avg p F ≤ avg p' F' := by
  rw [e, e', Key.avg_bind', Key.avg_bind']
  exact Key.avg_mono _ fun c => pure_le rfl rfl (h c)

theorem enc_inj {n n' : Dig} {t t' : Bytes} (h : encode [List.ofFn n] ++ t = encode [List.ofFn n'] ++ t') : n = n' ∧ t = t' := by
  have hl : (encode [List.ofFn n]).length = (encode [List.ofFn n']).length := by simp [encode_form]
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨List.ofFn_injective ?_, h2⟩
  simpa [encode_form] using h1

def place (b : ℕ) : SrcCell → SrcCell ⊕ KCell b
  | .inl y => if h : Named y then .inr (.base h.choose h.choose_spec.choose) else .inl (.inl y)
  | .inr x => if h : x.1 < b then .inr (.own ⟨x.1, h⟩ x.2) else .inl (.inr x)
def asStream : (z : SrcCell ⊕ KCell b) → Both b z → Stream
  | .inl _, u => u | .inr (.base ..), u => u | .inr (.own ..), u => u | .inr (.name _), _ => 0
theorem place_inj : Injective (place b) := by
  rintro (y | x) (y' | x') e <;> simp only [place] at e <;> split_ifs at e with h h' <;> try (cases e; done)
  · simp only [Sum.inr.injEq, Keyed.Cell.base.injEq] at e
    exact congrArg _ (h.choose_spec.choose_spec.trans ((congrArg₂ (fun (a : Dig) (t : Bytes) => encode [List.ofFn a] ++ t) e.1 e.2).trans
      h'.choose_spec.choose_spec.symm))
  · exact Sum.inl_injective e
  · simp only [Sum.inr.injEq, Keyed.Cell.own.injEq, Fin.mk.injEq] at e
    exact congrArg _ (Prod.ext e.1 e.2)
  · exact Sum.inl_injective e
theorem law_as (z : SrcCell ⊕ KCell b) (h : ∀ i, z ≠ .inr (.name i)) : (bothLaw b z).map (asStream z) = unif Stream := by
  rcases z with z | _ | _ | i
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact absurd rfl (h i)
theorem place_law (z : SrcCell) : (bothLaw b (place b z)).map (asStream (place b z)) = unif Stream := law_as _ fun i => by
  rcases z with y | x <;> simp only [place] <;> split_ifs <;> nofun
def route (b : ℕ) (z : SrcCell) : Prog (SrcCell ⊕ KCell b) (Both b) Stream := asStream (place b z) <$> call (place b z)
def seen (g : (z : SrcCell ⊕ KCell b) → Both b z) (z : SrcCell) : Stream := asStream (place b z) (g (place b z))
theorem fixed_route {β : Type} (g : (z : SrcCell ⊕ KCell b) → Both b z) (p : Sc β) : fixed g (p.via (route b)) = fixed (seen g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem seen_at (g : (z : SrcCell ⊕ KCell b) → Both b z) {z z'} (e : place b z = z') : seen g z = asStream z' (g z') := by subst e; rfl

def shownAs (l : List (Fin b × Dig)) : List (Bytes × ℕ) := l.map fun p => (List.ofFn p.2, p.1.val)
structure Rel (m : ℕ) (s : (ℕ × Tape) × List (Fin b × Dig)) (t : Mid) : Prop where
  len : t.calls.length = s.1.1
  tape : t.tape = s.1.2
  room : s.1.1 + m ≤ b
  opened : t.opened = shownAs s.2
  below : ∀ p ∈ s.2, p.1.val < s.1.1
  calls : ∀ i : Fin b, i.val < s.1.1 → t.calls[i.val]? = some ((s.2.find? (·.1 = i)).map fun p => List.ofFn p.2)

theorem find_named {y t : Bytes} {n : Dig} (e : y = encode [List.ofFn n] ++ t) (l : List (Fin b × Dig)) : pointOf (shownAs l) y =
    (l.find? fun p => p.2 = n ∧ may b p.1 t).elim (.inl y) fun p => .inr (p.1.val, t) := by
  have iff (p : Fin b × Dig) : encode [List.ofFn p.2] <+: y ↔ p.2 = n :=
    ⟨fun ⟨_, u⟩ => (enc_inj (u.trans e)).1, fun u => ⟨t, by rw [u]; exact e.symm⟩⟩
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold pointOf shownAs at *
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases u : p.2 = n
    · have d : y.drop (encode [List.ofFn p.2]).length = t := by rw [u, e]; exact List.drop_left
      rw [decide_eq_true ((iff p).2 u), decide_eq_true (show p.2 = n ∧ may b p.1 t from ⟨u, trivial⟩)]
      exact congrArg (fun x => Sum.inr (p.1.val, x)) d
    · rw [decide_eq_false (mt (iff p).1 u), decide_eq_false (show ¬ (p.2 = n ∧ may b p.1 t) from fun v => u v.1)]
      exact ih
theorem point_named {y : Bytes} (h : Named y) (l : List (Fin b × Dig)) : place b (pointOf (shownAs l) y) =
    .inr ((l.find? fun p => p.2 = h.choose ∧ may b p.1 h.choose_spec.choose).elim (.base h.choose h.choose_spec.choose)
      fun p => .own p.1 h.choose_spec.choose) := by
  rw [find_named h.choose_spec.choose_spec]
  cases l.find? fun p => decide (p.2 = h.choose ∧ may b p.1 h.choose_spec.choose) with
  | none => exact dif_pos h
  | some p => exact dif_pos p.1.2
theorem point_other {y : Bytes} (h : ¬ Named y) (l : List (Fin b × Dig)) : place b (pointOf (shownAs l) y) = .inl (.inl y) := by
  have : (shownAs l).find? (fun x => encode [x.1] <+: y) = none := List.find?_eq_none.2 fun x m u => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨t, u⟩ := of_decide_eq_true u
    exact h ⟨p.2, t, u.symm⟩
  simp only [pointOf, this, Option.elim_none, place, dif_neg h]

theorem step (g : (z : SrcCell ⊕ KCell b) → Both b z) (m : ℕ) (x : Src) (s : (ℕ × Tape) × List (Fin b × Dig)) (t : Mid)
    (F : x.Reply × (ℕ × Tape) × List (Fin b × Dig) → ℝ≥0∞) (F' : x.Reply × Mid → ℝ≥0∞) (r : Rel m s t) (c : x.isStart.toNat ≤ m)
    (h : ∀ y s' t', Rel (m - x.isStart.toNat) s' t' → F (y, s') ≤ F' (y, t')) :
    avg (fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) x s)) F ≤ avg (fixed (seen g) (midHost x t)) F' := by
  obtain ⟨⟨w, tp⟩, l⟩ := s
  obtain ⟨calls, opened, tape⟩ := t
  obtain ⟨len, e1, room, e2, below, cl⟩ := r
  dsimp only at len e1 room e2 below cl
  subst e1 e2
  cases x with
  | ask y =>
    have keep : Rel (m - 0) ((w, tape), l) ⟨calls, shownAs l, tape⟩ := ⟨len, rfl, room, rfl, below, cl⟩
    have right : fixed (seen g) (midHost (.ask y) ⟨calls, shownAs l, tape⟩) = .pure (seen g (pointOf (shownAs l) y), ⟨calls, shownAs l, tape⟩) := rfl
    have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.ask y) ((w, tape), l)) =
        .pure (seen g (pointOf (shownAs l) y), (w, tape), l) := by
      by_cases n : Named y
      · rw [seen_at g (point_named n l)]
        simp only [Law.nest, toKeys, dif_pos n, Prog.serve, Hop.under, hostLate]
        cases l.find? fun p => decide (p.2 = n.choose ∧ may b p.1 n.choose_spec.choose) <;> rfl
      · rw [seen_at g (point_other n l)]
        simp only [Law.nest, toKeys, dif_neg n]
        rfl
    refine pure_le left right ?_
    exact h _ _ _ keep
  | start u =>
    have hw : w < b := by simp only [Src.isStart, Bool.toNat_true] at c; omega
    have right : fixed (seen g) (midHost (.start u) ⟨calls, shownAs l, tape⟩) =
      .pure ((), ⟨calls ++ [none], shownAs l, ⟨seen g (.inr (calls.length, u)), 0, true⟩⟩) := rfl
    have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.start u) ((w, tape), l)) =
        .pure ((), (w + 1, ⟨seen g (.inr (calls.length, u)), 0, true⟩), l) := by
      rw [len, seen_at g (show place b (.inr (w, u)) = .inr (.own ⟨w, hw⟩ u) from dif_pos hw)]
      simp only [Law.nest, toKeys, dif_pos hw]
      rfl
    refine pure_le left right ?_
    refine h _ _ _ ⟨by simp [len], rfl, by simp only [Src.isStart, Bool.toNat_true] at c ⊢; omega, rfl,
      fun p hp => (below p hp).trans (Nat.lt_succ_self _), fun i hi => ?_⟩
    by_cases q : i.val < w
    · rw [List.getElem?_append_left (len ▸ q)]; exact cl i q
    · have e : i.val = calls.length := by dsimp only at hi; omega
      have : l.find? (·.1 = i) = none := List.find?_eq_none.2 fun p hp u => q (of_decide_eq_true u ▸ below p hp)
      rw [this, e, List.getElem?_concat_length]; rfl
  | read n =>
    have right : fixed (seen g) (midHost (.read n) ⟨calls, shownAs l, tape⟩) = .pure ((tape.read n).1, ⟨calls, shownAs l, (tape.read n).2⟩) := rfl
    have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.read n) ((w, tape), l)) =
        .pure ((tape.read n).1, (w, (tape.read n).2), l) := rfl
    refine pure_le left right ?_
    exact h _ _ _ ⟨len, rfl, room, rfl, below, cl⟩
  | tell i =>
    have keep : Rel (m - 0) ((w, { tape with live := false }), l) ⟨calls, shownAs l, { tape with live := false }⟩ := ⟨len, rfl, room, rfl, below, cl⟩
    by_cases q : i < w
    · have ib : i < b := by omega
      have at' := cl ⟨i, ib⟩ q
      cases f : l.find? (·.1 = ⟨i, ib⟩) with
      | some p =>
        rw [f] at at'
        have right : fixed (seen g) (midHost (.tell i) ⟨calls, shownAs l, tape⟩) =
            .pure (List.ofFn p.2, ⟨calls, shownAs l, { tape with live := false }⟩) := by
          simp only [midHost, show calls[i]? = _ from at', Option.map_some]; rfl
        have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.tell i) ((w, tape), l)) =
            .pure (List.ofFn p.2, (w, { tape with live := false }), l) := by
          simp only [Law.nest, toKeys, dif_pos (show i < w ∧ i < b from ⟨q, ib⟩), Prog.serve, Hop.under, hostLate, f]
          rfl
        refine pure_le left right ?_
        exact h _ _ _ keep
      | none =>
        rw [f] at at'
        have right : fixed (seen g) (midHost (.tell i) ⟨calls, shownAs l, tape⟩) = (unif Dig).bind fun n =>
            .pure (List.ofFn n, ⟨calls.set i (some (List.ofFn n)), shownAs l ++ [(List.ofFn n, i)], { tape with live := false }⟩) := by
          simp only [midHost, show calls[i]? = _ from at', Option.map_none]; rfl
        have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.tell i) ((w, tape), l)) = (unif Dig).bind fun n =>
            .pure (List.ofFn n, (w, { tape with live := false }), l ++ [(⟨i, ib⟩, n)]) := by
          simp only [Law.nest, toKeys, dif_pos (show i < w ∧ i < b from ⟨q, ib⟩), Prog.serve, Hop.under, hostLate, f]
          rfl
        refine bind_le left right fun n => ?_
        refine h _ _ _ ⟨by simp [len], rfl, room, by simp [shownAs], fun p hp => ?_, fun j hj => ?_⟩
        · rcases List.mem_append.1 hp with hp | hp
          · exact below p hp
          · rw [List.mem_singleton.1 hp]; exact q
        · dsimp only
          rw [List.find?_append]
          by_cases e : j = ⟨i, ib⟩
          · subst e
            rw [f, List.getElem?_set_self (len ▸ q)]
            simp
          · rw [List.getElem?_set_ne fun u => e (Fin.ext u.symm), cl j hj]
            have : [((⟨i, ib⟩ : Fin b), n)].find? (·.1 = j) = none := by simp [Ne.symm e]
            rw [this, Option.or_none]
    · have right : fixed (seen g) (midHost (.tell i) ⟨calls, shownAs l, tape⟩) = .pure ([], ⟨calls, shownAs l, { tape with live := false }⟩) := by
        simp only [midHost, List.getElem?_eq_none (show calls.length ≤ i by omega)]; rfl
      have left : fixed g (Law.nest (toKeys b).host (Hop.under (toKeys b).V hostLate) (.tell i) ((w, tape), l)) =
          .pure ([], (w, { tape with live := false }), l) := by
        simp only [Law.nest, toKeys, dif_neg (show ¬ (i < w ∧ i < b) from fun u => q u.1)]
        rfl
      refine pure_le left right ?_
      exact h _ _ _ keep
end MoulinHelped.Adaptive.OnBytes.KemSeed.ToMid

namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Function Shared.Games Common Common.Hop ToMid
theorem keysMid : KeysMid := fun b B hB => by
  have : ∀ z, Countable (Both b z) := fun z => by rcases z with z | _ | _ | _ <;> infer_instance
  rw [late_on, comp_on, mid, Hop.box, ← on_via (ν' := bothLaw b) (route b) fun p =>
    Moment.tables.1 _ _ _ _ _ _ _ (place b) (fun z => asStream (place b z)) p place_inj place_law]
  refine on_le_count (bothLaw b) Src.isStart (fun _ => Rel) b (fun g F F' h => ?_) (fun g m x s t F F' r c h => ?_) (fun g m a s t _ => ?_) B fun _ => hB
  · exact (avg_pure ..).trans_le ((h () ((0, {}), []) {} ⟨rfl, rfl, (zero_add b).le, rfl, nofun, fun _ u => absurd u (Nat.not_lt_zero _)⟩).trans_eq (avg_pure ..).symm)
  · rw [fixed_route]; exact ToMid.step g m x s t F F' r c h
  · have e : fixed g (Prog.serve (Hop.under (toKeys b).V hostLate) ((toKeys b).last a s.1) s.2 >>= fun r => second (pure (r.1 && decide True))) =
        PMF.pure (a && decide True) := rfl
    have e' : fixed g (Prog.via (route b) (pure (a && decide True))) = PMF.pure (a && true) := by rw [fixed_route]; simp only [decide_true]; rfl
    refine (congrFun (congrArg DFunLike.coe e) true).trans_le (le_of_eq ?_)
    rw [fixed_route]; simp only [decide_true]; rfl
end MoulinHelped.Adaptive.OnBytes.KemSeed
