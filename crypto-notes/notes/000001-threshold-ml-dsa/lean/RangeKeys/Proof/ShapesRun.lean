import RangeKeys.Proof.ShapesStep
import RangeKeys.Proof.ListsSim
import Common.OracleGames.Proof.Relabel
/-! # The whole run with shapes is a run at the largest shape -/
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {Z : Kinds} {α : Type} (g : Lists.Values G (Z.dealing G)) (a : Rho × Mat)

/-! ## One request -/
/-- What the steps of session `κ` read, at its own shape and at the largest. -/
def gS (κ : Fin G.U) : Lists.Values (small Y sh κ) (Z.dealing _) :=
  let up (e : Label (small Y sh κ)) : Label G := (e.1, e.2.1, (sh κ).lift e.2.2)
  fun | .h x => g (.h x) | .g e op => g (.g (up e) op) | .draw e σ => g (.draw (up e) σ) | .seed e => g (.seed (up e))
      | .coef e => g (.coef (up e)) | .mask κ' i => g (.mask κ' i)
def gW (κ : Fin G.U) : Lists.Values (list Y κ).on (dealing (Z.dealing G) _) := fun z => eval g (Lists.common _ z)
def xOf (κ : Fin G.U) (i : Party G) : Lot G → Dig :=
  if i ∈ (list Y κ).bad then 0 else fun u => ((bookOf (gW (Y := Y) g κ)).seal a.2 (κ, i, u)).1
theorem agree (κ : Fin G.U) : Match a κ (bookOf (gS (Y := Y) (sh := sh) g κ)) (bookOf (gW g κ)) (xOf (Y := Y) g a κ) :=
  ⟨rfl, fun _ _ _ => rfl, fun i u => by
    simp only [bookOf, (sh κ).lift_kind]; rfl, fun _ => rfl⟩
variable {g a} {κ : Fin G.U} {n : Notes G}
theorem passes_iff {x} {s : RangeKeys.State (small Y sh κ)} {c} (A : Beside x s c n) (t : Turn (small Y sh κ) (Z.dealing _)) (v) :
    (wideTurn n t).Passes c κ v ↔ t.Passes s κ v := by
  have e (l u) := holdsRequest_ex A.proc l u (P := fun _ => True)
  simp only [and_true] at e
  rcases t with ⟨l, y⟩ | _ | _ | _
  · cases y <;> first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (e ..))
  all_goals rfl
theorem back_off (t : Turn (small Y sh κ) (Z.dealing _)) (r) {k} (hk : k ≠ κ) :
    (back n t r).2.1 k = n.1 k ∧ (back n t r).2.2 k = n.2 k := by
  rcases t with ⟨l, y⟩ | _ | _ | _
  · cases r with
    | none => exact ⟨rfl, rfl⟩
    | some v => cases y <;> first | exact ⟨rfl, rfl⟩ | exact ⟨update_of_ne hk .., rfl⟩ | exact ⟨rfl, update_of_ne hk ..⟩
  all_goals exact ⟨rfl, rfl⟩
theorem turn {s : Full.State (small Y sh κ)} {c : Full.State (list Y κ).on} (A : Beside (xOf (Y := Y) g a κ) s.1 c.1 n)
    (sc : ∀ i, (κ, i) ∈ c.2 ↔ (κ, i) ∈ s.2) (t : Turn (small Y sh κ) (Z.dealing _)) :
    let r := eval (gS g κ) (Full.host a (fun _ => ()) (t.move κ) s)
    let r' := eval (gW g κ) (Full.host a (fun _ => ()) ((wideTurn n t).move κ) c)
    r.1 = (back n t r'.1).1 ∧ Beside (xOf (Y := Y) g a κ) r.2.1 r'.2.1 (back n t r'.1).2 ∧ (∀ i, (κ, i) ∈ r'.2.2 ↔ (κ, i) ∈ r.2.2) ∧
      ∃ new, r.2.1.vouched = new ++ s.1.vouched ∧ r'.2.1.vouched = new ++ c.1.vouched := by
  have M := agree (Y := Y) (sh := sh) g a κ
  cases t with
  | ask l y =>
    intro r r'
    have e : r = _ := eval_ask' (gS g κ) a (fun _ => ()) κ l y s
    have e' : r' = _ := eval_ask' (gW g κ) a (fun _ => ()) κ l (wideAsk n l y) c
    rw [e, e']
    by_cases hl : l ∈ (list Y κ).bad
    · rw [if_pos hl, if_pos hl]; exact ⟨rfl, A, sc, [], rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := step M A hl y
      rw [if_neg hl, if_neg hl]; exact ⟨h1, h2, sc, h3⟩
  | points i =>
    simp only [wideTurn, Turn.move, Full.host, A.dealt]; split
    · simp only [eval_bind, eval_each, eval_pure, Full.read, eval_call]
      refine ⟨congrArg some (funext fun j => ?_), A, sc, [], rfl, rfl⟩
      split <;> simp only [*, if_true, if_false] <;> rfl
    · exact ⟨rfl, A, sc, [], rfl, rfl⟩
  | seeds l =>
    simp only [wideTurn, Turn.move, Full.host, A.proc l, wideProc]
    cases (s.1.proc κ l).deal with
    | none => exact ⟨rfl, A, sc, [], rfl, rfl⟩
    | some d =>
      simp only [Option.map_some, holdsDeal_iff A.proc]; split
      · simp only [eval_map, eval_each, eval_ite, eval_pure, Full.read, eval_call]
        refine ⟨congrArg some (funext fun i => funext fun u => ?_), A, sc, [], rfl, rfl⟩
        simp only [comp, wide_spare]; rfl
      · exact ⟨rfl, A, sc, [], rfl, rfl⟩
  | scores i φ =>
    simp only [wideTurn, Turn.move, Full.host, A.dealt, sc]; split
    · simp only [eval_bind, eval_each, eval_pure]
      refine ⟨congrArg some (funext fun j => congrArg (_ + φ ·) (funext fun u => Prod.ext rfl (M.share i u j))), A,
        fun j => or_congr Iff.rfl (sc j), [], rfl, rfl⟩
    · exact ⟨rfl, A, sc, [], rfl, rfl⟩

/-! ## All sessions -/
structure Rel (g : Lists.Values G (Z.dealing G)) (a : Rho × Mat) (s : State Y sh) (c : Lists.State Y) (n : Notes G) : Prop where
  opened : ∀ κ, c.opened κ = if κ ∈ s.opened then some (list Y κ) else none
  passed : c.passed = s.passed
  beside : ∀ κ, Beside (xOf (Y := Y) g a κ) (s.steps κ).1 (c.steps (list Y κ)).1 n
  scored : ∀ κ i, (κ, i) ∈ (c.steps (list Y κ)).2 ↔ (κ, i) ∈ (s.steps κ).2
  other : ∀ κ (L : Listing Y), L ≠ list Y κ → Blank (G := L.on) κ (c.steps L)
  vouched : ∀ (L : Listing Y) p, p ∈ (c.steps L).1.vouched ↔ ∃ κ, list Y κ = L ∧ p ∈ (s.steps κ).1.vouched
theorem rel_start : Rel g a (State.empty : State Y sh) .empty (0, 0) :=
  ⟨fun _ => rfl, rfl, fun κ => ⟨rfl, fun _ => rfl, fun _ => ⟨fun _ _ h => (h rfl).elim, fun _ h => (by cases h), fun _ h => (h rfl).elim,
    fun _ h => (h rfl).elim⟩, fun i h => (if_pos (h.resolve_right id)).symm, fun _ => rfl⟩, fun _ _ => .rfl,
    fun _ _ _ => ⟨rfl, rfl, fun _ => .rfl⟩, fun _ _ => ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => by cases h⟩⟩
variable {s : State Y sh} {c : Lists.State Y}
theorem rel_open (h : Rel g a s c n) (κ) : Rel g a (s.begin κ) (c.begin κ (list Y κ)) n := by
  have e : #{k | c.opened k ≠ none} = #s.opened := by
    congr 1; ext k; simp only [mem_filter, mem_univ, true_and, h.opened]; split <;> simp [*]
  have q : c.opened κ = none ↔ κ ∉ s.opened := by rw [h.opened]; split <;> simp [*]
  simp only [State.begin, Lists.State.begin, q, e, true_and]; split
  · refine ⟨fun k => ?_, h.passed, h.beside, h.scored, h.other, h.vouched⟩
    by_cases z : k = κ
    · subst z; simp
    · simp [z, h.opened]
  · exact h
theorem rel_turn (h : Rel g a s c n) (κ) (t : Turn (small Y sh κ) (Z.dealing _)) :
    let r := eval (gS g κ) (Full.host a (fun _ => ()) (t.move κ) (s.steps κ))
    let r' := eval (gW g κ) (Full.host a (fun _ => ()) ((wideTurn n t).move κ) (c.steps (list Y κ)))
    r.1 = (back n t r'.1).1 ∧ Rel g a (s.after κ t r.2) (c.after (list Y κ) κ (wideTurn n t) r'.2) (back n t r'.1).2 := by
  intro r r'
  obtain ⟨f1, f2, f3, new, f4, f5⟩ := turn (h.beside κ) (h.scored κ) t
  have o1 : Off (G := (list Y κ).on) κ (c.steps _) r'.2 := eval_leaves (turn_off a _ _ _)
  have st (k) (hk : k ≠ κ) (L : Listing Y) : SameAt (G := L.on) k (c.steps L) (update c.steps (list Y κ) r'.2 L) := by
    by_cases e : L = list Y κ
    · subst e; rw [update_self]; exact o1 k hk
    · rw [update_of_ne e]; exact ⟨rfl, rfl, fun _ => .rfl⟩
  refine ⟨f1, h.opened, ?_, fun k => ?_, fun k i => ?_, fun k L e => ?_, fun L p => ?_⟩ <;> simp only [State.after, Lists.State.after]
  · rw [h.passed]; simp only [passes_iff (h.beside κ)]
  · by_cases q : k = κ
    · subst q; simp only [update_self]; exact f2
    · obtain ⟨u1, u2, -⟩ := st k q (list Y k); have B := h.beside k; have b := back_off (n := n) t r'.1 q
      rw [update_of_ne q]
      exact ⟨u2.trans B.dealt, fun l => (congrFun u1 l).trans (B.proc l), B.tidy, fun i hi => b.1 ▸ B.dig i hi, fun l => b.2 ▸ B.size l⟩
  · by_cases q : k = κ
    · subst q; simp only [update_self]; exact f3 i
    · rw [update_of_ne q]; exact ((st k q _).2.2 i).trans (h.scored k i)
  · by_cases q : k = κ
    · subst q; rw [update_of_ne e]; exact h.other k L e
    · exact (h.other k L e).trans (st k q L)
  · have mem (k) : p ∈ (update s.steps κ r.2 k).1.vouched ↔ (k = κ ∧ p ∈ new) ∨ p ∈ (s.steps k).1.vouched := by
      by_cases q : k = κ
      · subst q; rw [update_self, f4]; simp
      · rw [update_of_ne q]; simp [q]
    simp only [mem]
    by_cases e : L = list Y κ
    · subst e; rw [update_self, f5, List.mem_append, h.vouched]
      exact ⟨fun z => z.elim (fun z => ⟨κ, rfl, .inl ⟨rfl, z⟩⟩) fun ⟨k, z, z'⟩ => ⟨k, z, .inr z'⟩,
        fun ⟨k, z, z'⟩ => z'.imp And.right fun y => ⟨k, z, y⟩⟩
    · rw [update_of_ne e, h.vouched]
      exact exists_congr fun k => and_congr_right fun z => (or_iff_right fun y : k = κ ∧ p ∈ new => e (y.1 ▸ z.symm)).symm
theorem maySign_iff (h : Rel g a s c n) (j m) : c.MaySign j m ↔ s.MaySign j m :=
  or_congr ⟨fun ⟨L, i, e, z⟩ => let ⟨k, q, y⟩ := (h.vouched L _).1 z; ⟨k, i, q ▸ e, y⟩,
    fun ⟨k, i, e, z⟩ => ⟨_, i, e, (h.vouched _ _).2 ⟨k, rfl, z⟩⟩⟩ Iff.rfl
theorem held_le (h : Rel g a s c n) (f : Lists.Forgery Y) : c.held a f ⊆ s.held a f := fun z hz => by
  obtain ⟨h0, hp⟩ := mem_filter.1 hz
  obtain ⟨h1, l, π, r, t, h2, h3, h4, h5⟩ := mem_filter.1 h0
  have e : f.L = list Y z.1 := by
    by_contra q; have := h2.1; rw [(h.other z.1 f.L q).1] at this; cases this
  obtain ⟨L, pk, who, vs, msg, sigs⟩ := f
  obtain rfl : L = _ := e
  have B := h.beside z.1
  obtain ⟨π', r', k, q⟩ := (holdsRequest_ex B.proc l z.2 (P := (· = msg))).1 ⟨π, r, h2, h3⟩
  refine mem_filter.2 ⟨h1, rfl, mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 ((B.size_of k).trans_le (min_le_left ..))⟩,
    l, π', r', t, k, q, by rw [B.proc] at h4; exact h4, h5⟩, h.passed ▸ hp⟩

/-! ## The run -/
/-- The new numbers on the points of all oracles. -/
def moved (sh : Fin G.U → Shape G) : Full.Point G (Z.dealing G) → Full.Point G (Z.dealing G)
  | .h x => .h x | .g e op => .g (label (sh := sh) e) op | .draw e σ => .draw (label (sh := sh) e) σ
  | .seed e => .seed (label (sh := sh) e) | .coef e => .coef (label (sh := sh) e) | .mask κ i => .mask κ i
def same (sh : Fin G.U → Shape G) : (z : Full.Point G (Z.dealing G)) → (moved sh z).Ans → z.Ans
  | .h _, v | .g .., v | .draw .., v | .seed _, v | .coef _, v | .mask .., v => v
theorem label_inj : Injective (label (sh := sh)) := fun ⟨k, i, u⟩ ⟨k', i', u'⟩ e => by
  simp only [label, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, q⟩ := e
  rw [(sh k).anew_inj q]
theorem moved_inj : Injective (moved (Z := Z) sh) := fun z z' e => by
  cases z <;> cases z' <;> simp only [moved, reduceCtorEq, Full.Point.h.injEq, Full.Point.g.injEq, Full.Point.draw.injEq,
    Full.Point.seed.injEq, Full.Point.coef.injEq, Full.Point.mask.injEq, label_inj.eq_iff] at e ⊢ <;> exact e
def gM (sh : Fin G.U → Shape G) (g : Lists.Values G (Z.dealing G)) : Lists.Values G (Z.dealing G) := fun z => same sh z (g (moved sh z))
theorem move_both (sk) (h : Rel g a s c n) (x : Move Y sh Z) :
    Coupled (fun r r' => r.1 = (replyOf n x r'.1).1 ∧ Rel g a r.2 r'.2 (replyOf n x r'.1).2) 1 0
      (fixed (gM sh g) ((host a x s).via (Lists.below sk))) (fixed g ((Lists.host a (moveOf n x) c).via (Lists.below sk))) := by
  cases x with
  | hash | commit | draw => exact Coupled.pure ⟨rfl, h⟩
  | «open» κ => exact Coupled.pure ⟨rfl, rel_open h κ⟩
  | turn κ t =>
    have o : c.opened κ = some (list Y κ) ↔ κ ∈ s.opened := by rw [h.opened]; split <;> simp [*]
    simp only [host, moveOf, Lists.host, o, via_ite, Common.via_map, up_below, Common.via_pure]; split
    · have th := turn_here (G := small Y sh κ) a (fun _ => ()) κ t (s.steps κ)
      have th' := turn_here (G := (list Y κ).on) a (fun _ => ()) κ (wideTurn n t) (c.steps _)
      rw [Hop.fixed_map, Hop.fixed_map, fixed_eval _ (noDraw_via th.2 fun z => by cases z <;> exact noDraw_call _),
        fixed_eval _ (noDraw_via th'.2 fun z => by cases z <;> exact noDraw_call _), eval_via, eval_via,
        eval_only (v' := gS g κ) (only_mono th.1 fun z hz => ?_), PMF.pure_map, PMF.pure_map]
      · obtain ⟨f1, f2⟩ := rel_turn h κ t
        exact Coupled.pure ⟨congrArg some f1, f2⟩
      · cases z with
        | h | mask => rfl
        | g e | draw e | seed e | coef e => obtain ⟨k, i, u⟩ := e; have q : k = κ := hz _ rfl; rw [q]; rfl
    · exact Coupled.pure ⟨rfl, h⟩
  | sign j m =>
    simp only [host, moveOf, Lists.host, maySign_iff h, via_ite, Common.via_map, Common.via_pure, via_call, Lists.below]; split
    · rw [Hop.fixed_map, Hop.fixed_map, fixed_onH, fixed_onH]
      exact coupled_same _ fun _ => Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h⟩
abbrev plays (x : Move Y sh Z) (n : Notes G) := replyOf n x <$> (call (moveOf n x) : Prog _ Lists.Move.Reply _)
theorem serve_both (sk) (p : Prog (Move Y sh Z) Move.Reply α) (h : Rel g a s c n) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Rel g a r.2 r'.2 r'.1.2) 1 0 (fixed (gM sh g) ((p.serve (host a) s).via (Lists.below sk)))
      (fixed g (((p.serve plays n).serve (Lists.host a) c).via (Lists.below sk))) := by
  induction p generalizing s c n with
  | ret x => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact coupled_same l fun b => ih b h
  | ask x k ih =>
    show Coupled _ _ _ (fixed _ ((host a x s >>= _).via _)) (fixed g ((Lists.host a (moveOf n x) c >>= _).via _))
    rw [Common.via_bind, Common.via_bind, Hop.fixed_bind, Hop.fixed_bind]
    refine coupled_seq (move_both sk h x) fun r r' d => ?_
    have := ih r.1 d.2
    rw [d.1] at this ⊢; exact this
theorem simulates (𝒜 : Adversary Y sh Z) : chance 𝒜 ≤ Lists.chance (toLists 𝒜) := by
  rw [chance, Lists.chance, ← relabelled _ _ _ _ _ _ Full.Point.law (moved sh) (same sh) (game 𝒜) moved_inj
    (fun z => by cases z <;> exact PMF.map_id _), ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ _ _ fun g => ?_)
  show mean _ _ ≤ mean _ _
  have e {β : Type} (p : Full.Code G (Z.dealing G) β) : fixed g (Prod.fst <$> p.serve
      (fun z _ => (fun v => (same sh z v, ())) <$> call (moved sh z)) ()) = fixed (gM sh g) p := by
    induction p with
    | ret => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask z k ih => exact ih _
  rw [e]
  simp only [game, Lists.game, mean_fixed_bind, mean_fixed_sample, fixed_each', fixed_onH, Hop.fixed_pure, mean_pure]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  rw [toLists, serve_map, Common.via_map, mean_fixed_map]
  refine (serve_both _ _ rel_start _ _ (fun _ => mean_ind_le_one _ _) fun r r' d => ?_).trans ((add_zero _).trans (one_mul _)).le
  simp only [← d.1]
  exact mean_mono _ fun ok _ => ind_mono fun z => ⟨z.1, (card_le_card (held_le d.2 _)).trans_lt z.2⟩
end RangeKeys.Shapes
