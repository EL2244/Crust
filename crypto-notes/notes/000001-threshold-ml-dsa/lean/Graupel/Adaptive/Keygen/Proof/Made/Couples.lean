import Graupel.Adaptive.Keygen.Proof.Made.CouplesPeer
/-! # Keys from the KEM: the real game is the layer's game until a call is marked -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Coupling
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Move)
open RoundsKeyed (joint Naming Book under inner moving proper)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [local irreducible] RoundsKeyed.inner
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} {d : Drawn n κ N} {K K' : RoundsKeyed.Keys (2 * n)} {s : Crs (Base N)}
  {v : (Party × Party) × Fin (2 * n + 1) → Key} {α : Type}

/-! ## Moves -/
variable (loads K' s) in
def high : (x : Move T (joint J (2 * n)) F ⊕ RoundsKeyed.Spot N) → RoundsKeyed.Stage T J (2 * n) F →
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (Two (Move.Ans T _ F) RoundsKeyed.Spot.Ans x × RoundsKeyed.Stage T J (2 * n) F)
  | .inl x, u => (inner T J _ loads F n s x u).via fun z => under J _ K' (.inl z)
  | .inr z, u => (·, u) <$> under J _ K' (.inr z)
theorem step_move (x u) : step T J loads F n K' s (.move x) u = (fun r => (r.1.1, r.1.2, r.2)) <$>
    (moving (fun x => call (Sum.inl x)) (fun j => proper K' u.1.fallen j.party) x u.1).serve (high loads K' s) u.2 :=
  congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ fun x _ => by cases x <;> rfl)
section
variable {b b' : Book (N := N) (2 * n)} {u u' : RoundsKeyed.Stage T J (2 * n) F} {t : Tab (RoundsKeyed.Cell.Ans (N := N))} {τ : Halves (n := n) N κ}
variable (K K' b b' τ) in
def Moves (r : ((α × Book (N := N) (2 * n)) × RoundsKeyed.Stage T J (2 * n) F) × Tab (RoundsKeyed.Cell.Ans (N := N)) × Halves (n := n) N κ)
    (r' : ((α × Book (N := N) (2 * n)) × RoundsKeyed.Stage T J (2 * n) F) × Tab (RoundsKeyed.Cell.Ans (N := N))) : Prop :=
  r.1.1.1 = r'.1.1.1 ∧ r.1.1.2.fallen = b.fallen ∧ r'.1.1.2.fallen = b'.fallen ∧ r.2 = (r'.2, τ) ∧ Twins K K' r.1.2 r'.1.2
theorem lifted {β γ : Type} {p p' : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans α} {f : α → β} {f' : α → γ} {Rel Rel'}
    (e : Coupled Rel 1 0 (lawWith (cells N) p t) (lawWith (cells N) p' t))
    (ok : ∀ r r', Rel r r' → Rel' (f r.1, r.2, τ) (f' r'.1, r'.2)) :
    Coupled Rel' 1 0 (lawWith (basis v) (f <$> lift p) (t, τ)) (lawWith (cells N) (f' <$> p') t) := by
  rw [lawWith_map, lawWith_map, lift, both_left, PMF.map_comp]
  exact .map (e.mono ok le_rfl le_rfl)
variable (ren : Renames) (same : K.2 = K'.2) (tw : Twins K K' u u')
include ren same tw
theorem moving_plain {form form'} (x : Move T (joint J (2 * n)) F) (plain : ∀ j i r y g a, x ≠ .reply j i r y g a) :
    Coupled (Moves K K' b b' τ) 1 0 (lawWith (basis v) ((moving (fun x => call (Sum.inl x)) form x b).serve (low loads K s) u) (t, τ))
      (lawWith (cells N) ((moving (fun x => call (Sum.inl x)) form' x b').serve (high loads K' s) u') t) := by
  obtain ⟨one, -, three⟩ := ren T N J _ loads E F n K K' s u u' t same tw
  rcases x with (x | x | x | ⟨i, o⟩ | x | x | ⟨j, x⟩) | j | ⟨j, i, ns⟩ | _ | ⟨j, i, g⟩ | x | x | j | ⟨x, j⟩
  case reply => exact absurd rfl (plain _ _ _ _ _ _)
  case look | late.look | late.fall => exact .pure ⟨rfl, rfl, rfl, rfl, tw⟩
  case late.order =>
    cases o <;> simp only [moving, serve_map, serve_call, high, low]
    · rename_i x y z _
      exact lifted (α := Option Keygen.Links.Message × _) (three i x y z _ _) fun r r' e => ⟨e.1, rfl, rfl, by rw [e.2.1], e.2.2⟩
    · exact lifted (one _ nofun nofun nofun) fun r r' e => ⟨e.1, rfl, rfl, by rw [e.2.1], e.2.2⟩
  case pass =>
    simp only [moving, serve_map, serve_call, high, low]
    exact lifted (one _ nofun nofun nofun) fun r r' e =>
      ⟨e.1, by dsimp only; split_ifs <;> rfl, by dsimp only; split_ifs <;> rfl, by rw [e.2.1], e.2.2⟩
  all_goals
    simp only [moving, serve_map, serve_call, high, low]
    exact lifted (one _ nofun nofun nofun) fun r r' e => ⟨e.1, rfl, rfl, by rw [e.2.1], e.2.2⟩
theorem moving_reply {form form'} (j : Seat N) (i r y g a a') (alike : Alike K K' j.party (form j a) (form' j a')) :
    Coupled (Moves K K' b b' τ) 1 0
      (lawWith (basis v) ((moving (J := J) (F := F) (fun x => call (Sum.inl x)) form (.reply j i r y g a) b).serve (low loads K s) u) (t, τ))
      (lawWith (cells N) ((moving (J := J) (F := F) (fun x => call (Sum.inl x)) form' (.reply j i r y g a') b').serve (high loads K' s) u') t) := by
  simp only [moving, serve_map, serve_call, high, low]
  exact lifted ((ren T N J _ loads E F n K K' s u u' t same tw).2.1 j i r y g _ _ alike) fun r r' e =>
    ⟨e.1, by dsimp only; split_ifs <;> rfl, by dsimp only; split_ifs <;> rfl, by rw [e.2.1], e.2.2⟩
end
theorem proper_key {C j} {a a' : Party → Naming (2 * n)} (e : ∀ p, Named K K' C j p (a p) (a' p)) : Alike K K' j a (proper K' C j a') := fun p => by
  obtain ⟨x, y⟩ := e p
  rw [x, proper]
  rcases q : a' p with z | z
  · rfl
  · rw [q] at y
    show z = Sum.elim (K'.1 (min j p, max j p)) id (if p ∉ C then Sum.inl 0 else
      if e : ∃ b, K'.1 (min j p, max j p) b = z then Sum.inl e.choose else Sum.inr z)
    rw [if_neg (not_not.2 (y rfl))]
    split_ifs with m
    exacts [m.choose_spec.symm, rfl]

/-! ## One call -/
variable (d K K') in
structure Paired (m : Middle T J F n κ × Tab (RoundsKeyed.Cell.Ans (N := N)) × Halves (n := n) N κ)
    (l : Laid T J F n κ × Tab (RoundsKeyed.Cell.Ans (N := N))) : Prop where
  table : m.2.1 = l.2
  twins : Twins K K' m.1.2 l.1.2.2
  fallen : l.1.2.1.fallen = m.1.1.1.1.fallen
  stores : Stores d K' m.1.1.1.1.fallen m.1.1.2 m.2.2.1 m.2.2.2 l.1.1.1 fun j i _ => (m.1.1.1.2 j i).isSome
  holds : ∀ j i, Option.Rel (fun a a' => ∀ p, Named K K' m.1.1.1.1.fallen j.party p (a p) (a' p)) (m.1.1.1.2 j i) (l.1.1.1.holds j i)
def Marked (l : Laid T J F n κ × Tab (RoundsKeyed.Cell.Ans (N := N))) : Prop := ∃ y, (l.1.1.2 y).2
theorem marked_stays (x) (l) (e : Marked l) : ∀ r ∈ (Common.under (cells N) (laid T J loads F n κ d K' s) x l).support, Marked r.2 := by
  intro r hr
  rw [Common.under, laid, lawWith_map, PMF.map_comp] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨z, e⟩ := e
  refine ⟨z, ?_⟩
  cases x <;> first | exact e | (simp only [comp, mark]; split_ifs; exacts [.inl e, e])
theorem call_both (ren : Renames) (hN : N ≤ 128) (good : Good d) (same : K.2 = K'.2) (zero : ∀ p, K.1 p 0 = K'.1 p 0)
    (keys : ∀ p x, x ≠ 0 → K'.1 p x = v (p, x)) (x : Call T J F n κ) (m l) (e : Paired d K K' m l) :
    Coupled (fun r r' => Marked r'.2 ∨ r.1 = r'.1 ∧ Paired d K K' r.2 r'.2) 1 0
      (Common.under (basis v) (middle loads d K s) x m) (Common.under (cells N) (laid T J loads F n κ d K' s) x l) := by
  obtain ⟨⟨⟨⟨b, w⟩, nb⟩, u⟩, t, τ⟩ := m
  obtain ⟨⟨⟨k, mk⟩, b', u'⟩, t'⟩ := l
  obtain ⟨tb, tw, fallen, st, holds⟩ := e
  dsimp only at tb tw fallen st holds
  subst tb
  have stay (mk') : Paired d K K' ((((b, w), nb), u), t, τ) (((k, mk'), b', u'), t) := ⟨rfl, tw, fallen, st, holds⟩
  have moved {α : Type} {p p' mk'} (h : Coupled (Moves (T := T) (J := J) (F := F) (α := α) K K' b b' τ) 1 0 p p') :
      Coupled (fun r r' => Marked r'.2 ∨ r.1 = r'.1 ∧ Paired d K K' r.2 r'.2) 1 0
        (p.map fun r => (r.1.1.1, (((r.1.1.2, w), nb), r.1.2), r.2)) (p'.map fun r => (r.1.1.1, ((k, mk'), r.1.1.2, r.1.2), r.2)) := by
    refine .map (h.mono ?_ le_rfl le_rfl)
    rintro r r' ⟨a, f, f', q, y⟩
    exact .inr ⟨a, ⟨congrArg Prod.fst q, y, f'.trans (fallen.trans f.symm), by dsimp only; rw [f, q]; exact st,
      by dsimp only; rw [f]; exact holds⟩⟩
  have asked {α : Type} (p : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans α) (mk') :
      Coupled (fun r r' => Marked r'.2 ∨ r.1 = r'.1 ∧ Paired d K K' r.2 r'.2) 1 0
        ((lawWith (basis v) (lift p) (t, τ)).map fun r => (r.1, (((b, w), nb), u), r.2))
        ((lawWith (cells N) p t).map fun r => (r.1, ((k, mk'), b', u'), r.2)) := by
    rw [lift, both_left, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun r _ q => q ▸ .inr ⟨rfl, rfl, tw, fallen, st, holds⟩) le_rfl le_rfl)
  unfold Common.under laid
  cases x with
  | move x =>
    by_cases rep : ∃ j i r y g a, x = .reply j i r y g a
    · obtain ⟨j, i, r, y, g, a, rfl⟩ := rep
      have rel := holds j i
      simp only [middle, answer, serving, named]
      generalize w j i = o at rel
      generalize k.holds j i = o' at rel
      cases rel with
      | none =>
        simp only [Option.elim_none, serve_pure, map_pure, lawWith_pure, PMF.pure_map]
        exact .pure (Or.inr ⟨rfl, stay _⟩)
      | some rel =>
        simp only [Option.elim_some, serve_map, serve_call, step_move, lawWith_map, PMF.map_comp]
        exact moved (moving_reply ren same tw j i r y g _ _ (fallen ▸ proper_key rel))
    · have plain : ∀ j i r y g a, x ≠ .reply j i r y g a := fun j i r y g a q => rep ⟨j, i, r, y, g, a, q⟩
      have nm {Q σ : Type} {R : Q → Type} (go : (x : Move T (joint J (2 * n)) F) → Prog Q R (x.Ans T _ F × σ)) (a h) : named go a h x = go x := by
        cases x <;> first | rfl | exact absurd rfl (plain _ _ _ _ _ _)
      simp only [middle, answer, serving, nm, serve_map, serve_call, step_move, lawWith_map, PMF.map_comp]
      exact moved (moving_plain ren same tw x plain)
  | fall j =>
    simp only [middle, answer, serving, step, RoundsKeyed.passing, serve_map, serve_call, lawWith_map, PMF.map_comp, low, lift, both_left]
    refine .map (((ren T N J _ loads E F n K K' s u u' t same tw).1 (.late (.fall j.party)) nofun nofun nofun).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨a, y⟩, q⟩ ⟨⟨a', y'⟩, q'⟩ ⟨rfl, rfl, h⟩
    cases a with
    | none => exact .inr ⟨rfl, rfl, h, fallen, st, holds⟩
    | some a =>
      refine .inr ⟨by rw [same]; rfl, rfl, h, congrArg (insert _) fallen, st.fall hN j, fun i r => ?_⟩
      have rel := holds i r
      show Option.Rel _ (w i r) (k.holds i r)
      generalize w i r = o at rel
      generalize k.holds i r = o' at rel
      cases rel with
      | none => exact .none
      | some rel => exact .some fun p => ⟨(rel p).1, fun z => mem_insert_of_mem ((rel p).2 z)⟩
  | pair a x =>
    simp only [middle, answer, serving, step, RoundsKeyed.passing, serve_map, serve_call, serve_ite, lawWith_map, PMF.map_comp]
    split_ifs
    · exact .map (.pure (.inr ⟨rfl, stay _⟩))
    · simp only [low, lawWith_map, PMF.map_comp]; exact asked _ _
  | own a x =>
    simp only [middle, answer, serving, step, RoundsKeyed.passing, serve_map, serve_call, lawWith_map, PMF.map_comp, low]
    exact asked _ _
  | tag a x =>
    simp only [middle, answer, serving, step, RoundsKeyed.passing, serve_map, serve_call, serve_ite, lawWith_map, PMF.map_comp]
    split_ifs
    · exact .map (.pure (.inr ⟨rfl, stay _⟩))
    · simp only [low, lawWith_map, PMF.map_comp]; exact asked _ _
  | half a l =>
    by_cases hit : (a, l) = cellOf d l ∧ Ours d b.fallen l
    · obtain ⟨q, -, h1, h2, i, ct⟩ := hit
      refine .of_forall _ fun r hr _ => .inl ?_
      rw [lawWith_map, PMF.map_comp] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨(l.1, i, l.2.1), ?_⟩
      simp only [comp, mark, st.fallen]
      rw [if_pos ⟨fun y => ⟨fun z => good.2 _ _ z.1 (z.2.trans ct.symm), fun z => z ▸ ⟨rfl, ct⟩⟩, h1, h2⟩]
      exact .inr ((congrArg Prod.fst q).trans ((congrArg (κ.decaps _) ct.symm).trans (good.1 (l.1, i, l.2.1))))
    have free : ∀ o ∈ k.owed, o.1 ≠ (a, l) := fun o z q => by
      obtain ⟨x, y, -⟩ := st.owed o z
      obtain rfl : o.1.2 = l := congrArg Prod.snd q
      exact hit ⟨q.symm.trans y, x⟩
    simp only [middle, answer, serving, serve_map, serve_call, lawWith_map, lawWith_serve, PMF.map_comp, low, readAt, lawWith_call,
      Keygen.Links.both]
    refine .map ((read_both _ v (st.rest _ free) ((b', u'), t)).mono ?_ le_rfl le_rfl)
    rintro ⟨y, τ'⟩ _ ⟨rfl, q, keep⟩
    dsimp only at q keep; subst q
    refine .inr ⟨rfl, rfl, tw, fallen, st.read keep fun l' z o => ?_, holds⟩
    obtain rfl : l = l' := congrArg Prod.snd z
    exact absurd ⟨z, o⟩ hit
  | hand j i y =>
    have rel := holds j i
    have iso : (k.holds j i).isSome = (w j i).isSome := by
      generalize w j i = o at rel
      generalize k.holds j i = o' at rel
      cases rel <;> rfl
    simp only [middle, serving, st.fallen, iso]
    split_ifs with q
    · exact .map (.pure (.inr ⟨trivial, stay _⟩))
    obtain ⟨hj, new⟩ := not_or.1 q
    have base (p p' : Party) : Named K K' b.fallen p p' default default := ⟨zero _, nofun⟩
    simp only [serve_map, lawWith_map, lawWith_serve, PMF.map_comp]
    refine .map ((handing_both (K := K) _ v hN good keys hj y _ (List.nodup_finRange N) (fun _ _ => new) (u := (default, nb)) (u' := (default, k)) st
      (fun _ => base _ _) ((b', u'), t)).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨a, nb'⟩, t₁, τ₁⟩ ⟨⟨a', k'⟩, _⟩ ⟨rfl, rfl, names, h⟩
    refine .inr ⟨trivial, rfl, tw, fallen, (h.holds _).more fun j' i' _ z => ?_, fun j' i' => ?_⟩ <;> dsimp only [comp]
    · rcases z with z | ⟨rfl, rfl⟩
      · by_cases z₁ : j' = j
        · subst z₁
          rw [update_self]
          by_cases z₂ : (i' : ℕ) = i
          · rw [z₂, update_self]; rfl
          · rwa [update_of_ne z₂]
        · rwa [update_of_ne z₁]
      · simp
    · by_cases z₁ : j' = j
      · subst z₁
        rw [update_self, update_self]
        by_cases z₂ : i' = i
        · subst z₂
          rw [update_self, update_self]
          refine .some fun p => ?_
          unfold spread
          split_ifs with lt
          · have := names ⟨p, lt⟩
            rwa [show Net.Seat.party (N := N) ⟨p, lt⟩ = p from Fin.ext (Nat.mod_eq_of_lt p.isLt)] at this
          · exact base _ _
        · rw [update_of_ne z₂, update_of_ne z₂]; exact holds _ _
      · rw [update_of_ne z₁, update_of_ne z₁]; exact holds _ _

/-! ## The run -/
theorem closing_eq {u u' : RoundsKeyed.Stage T J (2 * n) F} (tw : Twins K K' u u') (f) : closing T J F c K f u = closing T J F c K' f u' := by
  simp only [closing, Wire.onAsk, via_map, via_via, via_call, tw.seats.1, tw.signing]
  rfl
theorem paired_start (zero : ∀ p, K.1 p 0 = K'.1 p 0) : Paired (T := T) (J := J) (F := F) d K K'
    ((((.start _, fun _ _ => none), fun _ => none), .start T J _ F), fun _ => none, fun _ => none, fun _ => False)
    (((.start n κ, fun _ => (0, False)), .start _, .start T J _ F), fun _ => none) :=
  ⟨rfl, ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => zero _⟩, fun _ => .none, rfl, rfl, ⟨rfl, fun _ => rfl⟩, ⟨rfl, fun _ _ => zero _⟩, rfl, rfl⟩,
    rfl, ⟨rfl, rfl, nofun, fun _ _ => rfl, nofun, fun _ z => absurd rfl z, nofun⟩, fun _ _ => .none⟩
theorem run_both (ren : Renames) (hN : N ≤ 128) (good : Good d) (same : K.2 = K'.2) (zero : ∀ p, K.1 p 0 = K'.1 p 0)
    (keys : ∀ p x, x ≠ 0 → K'.1 p x = v (p, x)) (A : Adversary T J F n κ) :
    win (basis v) (midRun loads c d K s A) (fun _ => none, fun _ => none, fun _ => False) ≤ mean (lawWith (cells N) (do
      let r ← (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (laid T J loads F n κ d K' s)
        ((.start n κ, fun _ => (0, False)), .start _, .start T J _ F)
      (·, r.2.1.2) <$> closing T J F c K' r.1 r.2.2.2) fun _ => none) fun r => ind (r.1.1 ∨ ∃ y, (r.1.2 y).2) := by
  rw [win, midRun, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq, mean_lawWith_serve]
  refine (run_until (call_both ren hN good same zero keys) marked_stays _ (paired_start zero) _ _
    (fun _ => mean_ind_le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro r r' (z | ⟨z, h⟩)
  · refine (mean_ind_le_one ..).trans ?_
    rw [mean_lawWith_map]
    exact le_mean _ fun _ _ => (ind_pos (.inr z)).ge
  · obtain ⟨a, m, t, τ⟩ := r
    obtain ⟨a', l, t'⟩ := r'
    obtain rfl : a = a' := z
    obtain rfl : t = t' := h.table
    dsimp only
    rw [lift, both_left, mean_map, mean_lawWith_map, closing_eq h.twins]
    exact mean_mono _ fun _ _ => ind_mono .inl
attribute [local irreducible] midRun laid closing win Moulin.Engine.crs in
theorem _root_.Graupel.Adaptive.Keygen.Made.couples (ren : Renames) : Couples := fun T N J loads E F c n K₀ _ _ κ A hN => by
  beta_reduce
  rw [forge_eq]
  refine mean_mono _ fun d _ => ?_
  split_ifs with good
  · rw [worth]
    refine le_of_le_of_eq (mean_mono _ fun K _ => ?_) (mean_merged _)
    rw [mean_comm]
    exact mean_mono _ fun v _ => mean_mono _ fun s _ =>
      run_both (K := K) (K' := merged K v) ren hN good rfl (fun _ => by simp only [merged, if_true]) (fun _ _ z => if_neg z) A
  · exact mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => win_le_one ..
end Graupel.Adaptive.Keygen.Made.Coupling
