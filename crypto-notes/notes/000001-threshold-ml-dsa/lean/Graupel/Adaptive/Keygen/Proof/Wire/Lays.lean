import Graupel.Adaptive.Keygen.Proof.Wire.LaysStore
/-! # Real messages under adaptive corruption: a win lies in the cell of the least party that never falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Laying
open Classical Finset Function Common Common.Threshold
open Common.Channels (Cp Only win)
open Graupel.Keygen.Whole (Names honest lead)
open Graupel.Keygen.Links (Tools Seat Order prim)
open Graupel.Keygen.Links.Counts (Weighs Rates step_none step_some step_moves weighs_among weighs_last)
open Graupel.Proof.Whole (costs_add costs_map costs_ite)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first fallen_corrupt signing_corrupt answer_falls leaves_onQuery Falls)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## Party h commits once -/
def once : Rates := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
theorem rated (i ι) : Keygen.Links.Counts.Rated (Λ := Λ) once T N i ι (vows h) := ⟨fun _ => le_rfl, fun x _ => by
  cases x <;> first | exact le_rfl | (simp only [vows, once, Rates.of]; split_ifs <;> simp)⟩
theorem speak_free (s : Seat Λ) {ι : ℕ} (l : ι ≠ 30) : Weighs (vows h) (s.speak T N ι) 0 := by
  have one (x) (e : vows h (.inr x) = 0) : Weighs (vows h) (prim (Λ := Λ) x) 0 := ⟨e.le, fun _ => trivial⟩
  have tags (b : Seat Λ) (x) : Weighs (vows h) (b.tagsTo N x) 0 := (rated (T := T) b.me 0).tagsTo x
  unfold Seat.speak; dsimp only; split
  · exact costs_ite (fun _ => costs_add (n := 0) (m := 0) (one _ rfl) fun _ => costs_add (n := 0) (m := 0)
      (weighs_among (n := 0) fun _ _ => one _ rfl) fun _ => weighs_last (weighs_among (n := 0) fun _ _ => one _ rfl)) trivial
  · exact weighs_last (costs_map (one _ rfl))
  · exact costs_add (costs_map (one _ rfl)) fun _ => weighs_last (tags ..)
  · exact weighs_last (costs_map (one _ rfl))
  · exact (l rfl).elim
  · exact costs_add (one _ rfl) fun _ => weighs_last (tags ..)
  · exact weighs_last (costs_map (one _ rfl))
theorem step_free (s : Seat Λ) (l : s.round ≠ 29) (o : Order Λ) : Weighs (vows h) (s.step T N loads o) 0 := by
  have r (ι) := rated (Λ := Λ) (T := T) (N := N) (h := h) s.me ι
  cases o with
  | begin name past names keys =>
    unfold Seat.step; dsimp only; split_ifs
    · trivial
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => costs_map (speak_free _ (by decide))⟩⟩
    · exact ⟨le_rfl, fun _ => costs_map (speak_free _ (by decide))⟩
  | reply p sealed tags =>
    rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · rw [step_none _ _ e]; trivial
    rw [step_some _ _ e]
    refine costs_add (n := 0) (m := 0) ((r 0).hear ..) fun ok => costs_ite (fun _ => trivial)
      (costs_add (n := 0) (m := 0) (costs_ite (fun _ => (r 0).gather) trivial) fun y => costs_add (n := 0) (m := 0) ((r 0).take e) fun v => ?_)
    unfold Keygen.Links.Counts.finish; dsimp only; split_ifs
    · exact costs_map (costs_add (n := 0) (m := 0) (weighs_among (n := 0) fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ =>
        ⟨le_rfl, fun _ => weighs_last ((rated (T := T) _ 0).tagsTo _)⟩)
    · exact costs_map (speak_free _ (by omega))
    · trivial
theorem step_other (s : Seat Λ) (l : s.me ≠ h) (o : Order Λ) : Weighs (vows h) (s.step T N loads o) 0 :=
  Keygen.Links.Counts.Rated.step (W := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (k := 0) ⟨fun _ => le_rfl, fun x u => by
    cases x <;> first | exact le_rfl | exact (if_neg fun e => l (u.symm.trans e)).le⟩ (by simp [Rates.Fits]) o

/-! ## One call -/
abbrev Left := Stage Λ T N F × Big Λ
abbrev Right := Laid Λ T N F × Three Λ
variable (h) in
structure Linked (a : Left (Λ := Λ) (T := T) (N := N) (F := F)) (b : Right (Λ := Λ) (T := T) (N := N) (F := F)) : Prop where
  named : b.1.2.1 = a.1.1
  seats : b.1.2.2.1 = a.1.2.1
  signs : b.1.2.2.2.2 = a.1.2.2.2
  stores : Stores h a.1.2.2.1 a.2 b.1.2.2.2.1 b.2
  safe : h ∉ fallen T N F a.1.2.2.2.1
  me : ∀ i, (a.1.2.1 i).me = i
  waits : a.1.1 = false → (a.1.2.1 h).round = 21
  vowed : a.1.2.2.1.1.vowed h ≠ none → (a.1.2.1 h).round = 0 ∨ 30 ≤ (a.1.2.1 h).round
theorem pieces_eq {α : Type} (p : Keygen.Code α) : onPieces p = (onAsk Λ p).via plain := by
  rw [onAsk, via_via]; rfl
theorem ask_cp {α : Type} (p : Keygen.Code α) {w t w' u} (k : Stores h w t w' u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Stores h w r.2 w' r'.2) (lawWith (ro (Cell.law Λ)) (onAsk Λ p) t) (lawWith reals (onPieces p) u) := by
  rw [pieces_eq]
  have only : Only (place h · ≠ 3) (onAsk Λ p) := by
    refine Only.via (fun _ _ => ?_) (Only.all p)
    exact ⟨(by decide : (0 : ℕ) ≠ 3), fun _ => trivial⟩
  exact (code_cp only k.2.1).imp fun r r' e =>
    ⟨e.1, k.1, e.2.1, k.2.2.1.kept rfl e.2, k.2.2.2⟩
theorem cell_step (z : Cell Λ) (hz : place h z ≠ 3) {w t w' u} (k : Stores h w t w' u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Stores h w r.2 w' r'.2) (lawWith (ro (Cell.law Λ)) (call z) t) (lawWith reals (plain z) u) := by
  rw [lawWith_call]
  exact (cell_cp z t u hz ⟨k.2.1, rfl, fun _ _ => rfl⟩).imp fun r r' e => ⟨e.1, k.1, e.2.1, k.2.2.1.kept rfl e.2, k.2.2.2⟩
theorem signing_leaves (x : Move (scheme F T N)) (u) : Leaves (fun r => Falls x u.1 r.2.1) (onAsk Λ (signing T N F x u)) :=
  Plays.leaves_via _ (Hop.leaves_bind (leaves_onQuery (answer_falls x u.1)) fun _ e => e.1)
theorem falls_le {x} {g g' : Config (scheme F T N)} (e : Falls x g g') :
    fallen T N F g ⊆ fallen T N F g' ∧ (#(fallen T N F g) < T → #(fallen T N F g') < T) := by
  rcases e with e | ⟨i, -, lt, new, e⟩ <;> rw [e]
  exacts [⟨Subset.rfl, id⟩, ⟨subset_insert .., fun _ => by rwa [card_insert_of_notMem new]⟩]
theorem stores_fallen (g : Config (scheme F T N)) (i) (o : Option Secrets) : fallen T N F
    (o.elim g fun p => ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩) = fallen T N F g := by cases o <;> rfl
/-- How an answer of the real game moves the fallen parties. -/
theorem answer_moves (x) (a : Stage Λ T N F) : Leaves (fun r => fallen T N F a.2.2.2.1 ⊆ fallen T N F r.2.2.2.2.1 ∧
    (#(fallen T N F a.2.2.2.1) < T → #(fallen T N F r.2.2.2.2.1) < T)) (answer Λ T N loads F x a) := by
  obtain ⟨b, s, w, g, l⟩ := a
  rcases x with (x | z | x | ⟨i, o⟩ | i | z | _) | σ <;> rw [answer] <;> (try dsimp only) <;> (try split_ifs) <;>
    first | exact ⟨Subset.rfl, id⟩ | exact fun _ => ⟨Subset.rfl, id⟩ | exact fun _ _ => ⟨Subset.rfl, id⟩
          | exact Hop.leaves_bind (signing_leaves _ _) fun _ e => falls_le e
          | exact Hop.leaves_map _ fun y => by simp only [stores_fallen]; exact ⟨Subset.rfl, id⟩
/-- A call other than a fall of h leaves h honest, and it does not end the engine. -/
theorem answer_keeps {x : Call Λ T N F} (nf : x ≠ .fall h) (a : Stage Λ T N F) (safe : h ∉ fallen T N F a.2.2.2.1) :
    Leaves (fun r => h ∉ fallen T N F r.2.2.2.2.1 ∧ r.2.1 = a.1) (answer Λ T N loads F (.inl x) a) := by
  obtain ⟨b, s, w, g, l⟩ := a
  have sign {y} (ne : y ≠ .corrupt h) {g' : Config (scheme F T N)} (e : Falls y g g') : h ∉ fallen T N F g' := by
    rcases e with e | ⟨i, rfl, -, -, e⟩ <;> rw [e]
    exacts [safe, fun m => (mem_insert.1 m).elim (fun a => ne (a ▸ rfl)) safe]
  rcases x with x | z | x | ⟨i, o⟩ | i | z | _ <;> rw [answer] <;> (try dsimp only) <;> (try split_ifs with op) <;>
    first | exact ⟨safe, rfl⟩ | exact fun _ => ⟨safe, rfl⟩
          | exact Hop.leaves_bind (signing_leaves _ _) fun _ e => ⟨sign (by rintro ⟨⟩; first | exact nf rfl | exact op) e, rfl⟩
          | exact Hop.leaves_map _ fun y => ⟨(stores_fallen ..).symm ▸ safe, rfl⟩
/-- The results of one call: h has fallen, or the answers are equal and the states are linked. -/
def Alike {α : Type} (r : (α × Stage Λ T N F) × Big Λ) (r' : (α × Laid Λ T N F) × Three Λ) : Prop :=
  h ∈ fallen T N F r.1.2.2.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Linked h (r.1.2, r.2) (r'.1.2, r'.2)
theorem linked_call (whole : Bool) (x : Call Λ T N F ⊕ Names) (fits : (∃ j y, x = .inl (.seat j y)) ∨ x.isRight → whole) (a b) (k : Linked h a b) :
    Cp (Alike (h := h)) (lawWith (ro (Cell.law Λ)) (answer Λ T N loads F x a.1) a.2) (lawWith reals (laid Λ T N h loads F whole x b.1) b.2) := by
  obtain ⟨⟨n, s, w, g, l⟩, t⟩ := a
  obtain ⟨⟨B, n', s', w', u⟩, v⟩ := b
  obtain ⟨e₁, e₂, e₃, st, safe, me, waits, vowed⟩ := k
  dsimp only at e₁ e₂ e₃ st safe me waits vowed
  subst n' s' u
  have keep {t v g l B} (st : Stores h w t w' v) (safe : h ∉ fallen T N F g) : Linked h ((n, s, w, g, l), t) ((B, n, s, w', g, l), v) :=
    ⟨rfl, rfl, rfl, st, safe, me, waits, vowed⟩
  rcases x with (x | z | x | ⟨i, o⟩ | i | z | ⟨j, y⟩) | σ
  · rw [answer, laid]; split_ifs with op
    swap
    · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    rw [lawWith_map, lawWith_map]
    refine Coupled.map (((ask_cp _ st).left (lawWith_leaves (signing_leaves x (g, l)) t)).imp ?_)
    rintro ⟨r, t'⟩ ⟨_, v'⟩ ⟨⟨rfl, st'⟩, f⟩
    exact (Classical.em _).imp_right fun m => ⟨rfl, keep st' m⟩
  · rw [answer, laid, lawWith_map, lawWith_map]
    exact Coupled.map ((cell_step (.inl (.inr z)) (by decide : (0 : ℕ) ≠ 3) st).imp fun r r' e => .inr ⟨e.1, keep e.2 safe⟩)
  · rw [answer, laid, lawWith_map, lawWith_map]
    exact Coupled.map ((cell_step (.inr (.inl x)) (by decide : (1 : ℕ) ≠ 3) st).imp fun r r' e => .inr ⟨e.1, keep e.2 safe⟩)
  · rw [answer, laid]; dsimp only; split_ifs with hi
    swap
    · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    rw [lawWith_map, lawWith_map, running_eq]
    rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with q | ⟨low, q⟩
    · rw [q]
      exact Coupled.map (Coupled.pure (.inr ⟨rfl, by simpa only [update_eq_self, Option.elim_none] using keep st safe⟩))
    have few : ∃ m ≤ 1, Weighs (vows h) ((s i).step T N loads o) m ∧ (m = 1 → i = h ∧ (s i).round = 29) := by
      by_cases a : i = h ∧ (s i).round = 29
      · exact ⟨1, le_rfl, (rated ..).step (k := 1) (by simp [Rates.Fits, once]) o, fun _ => a⟩
      · exact ⟨0, zero_le_one, (not_and_or.1 a).elim (fun a => step_other _ (by rwa [me]) o) fun a => step_free _ a o, nofun⟩
    obtain ⟨m, one, few, at29⟩ := few
    refine Coupled.map (((steps_cp safe _ few one st fun e => by_contra fun d => ?_).left
      (lawWith_leaves (Plays.leaves_serve _ q w) t)).imp ?_)
    · obtain ⟨rfl, r⟩ := at29 e
      have := vowed d; omega
    rintro ⟨⟨y, w₁⟩, t'⟩ ⟨⟨_, w₂⟩, v'⟩ ⟨⟨rfl, st', same⟩, y₁, y₂⟩
    refine .inr ⟨rfl, rfl, rfl, rfl, st', (stores_fallen ..).symm ▸ safe, fun j => ?_, fun e => ?_, fun d => ?_⟩ <;> dsimp only at *
    · rcases eq_or_ne j i with rfl | ne
      · rw [update_self, y₁, me]
      · rw [update_of_ne ne, me]
    · have := waits e
      rwa [update_of_ne (by rintro rfl; omega)]
    · rcases eq_or_ne h i with rfl | ne
      · rw [update_self]
        by_cases z : m = 0
        · have := vowed (same z ▸ d); omega
        · have := (at29 (by omega)).2; omega
      · rw [update_of_ne ne]
        exact vowed (same (by_contra fun z => ne (at29 (by omega)).1.symm) ▸ d)
  · rw [answer, laid]
    by_cases far : N ≤ i.val
    · rw [if_pos far, if_pos (.inl far)]; exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    by_cases m : i = h
    · rw [if_neg far, if_pos (.inr m), signing_corrupt]
      split_ifs
      · exact Coupled.pure (.inl ((fallen_corrupt g i).symm ▸ mem_insert.2 (.inl m.symm)))
      · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    rw [if_neg far, if_neg (not_or.2 ⟨far, m⟩), lawWith_map, lawWith_map]
    refine Coupled.map ((ask_cp _ st).imp ?_)
    rintro ⟨r, t'⟩ ⟨_, v'⟩ ⟨rfl, st'⟩
    exact (Classical.em _).imp_right fun m => ⟨rfl, keep st' m⟩
  · rcases z with z | z <;> rw [answer, laid] <;> split_ifs with sh
    · rw [lawWith_map]
      refine (lawWith_map (h := reals) _ (readAt (lookAt N B s w' (.inl z))) _).symm ▸ ?_
      exact Coupled.map ((cell_step (.inr (.inr (.inl z))) (by decide : (2 : ℕ) ≠ 3) st).imp fun r r' e =>
        .inr ⟨congrArg some e.1, keep e.2 safe⟩)
    · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    · rw [lawWith_map, lawWith_map]
      refine Coupled.map ((cell_step (.inr (.inr (.inr z))) ?_ st).imp fun r r' e => .inr ⟨congrArg some e.1, keep e.2 safe⟩)
      cases z
      case opening _ i _ _ => exact (if_neg fun e : i = h => safe (e ▸ sh)).trans_ne (by decide)
      all_goals exact (by decide : (2 : ℕ) ≠ 3)
    · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
  · obtain rfl := fits (.inl ⟨j, y, rfl⟩)
    rw [answer, laid, seated, if_neg fun e => e.1 rfl]
    exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
  · obtain rfl := fits (.inr rfl)
    cases n
    swap
    · exact Coupled.pure (.inr ⟨rfl, keep st safe⟩)
    refine Cp.same _ fun d => Cp.same _ fun y => Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, st, safe, me, nofun, fun e => ?_⟩)
    have := vowed e; have := waits rfl; omega

theorem linked_step (x : Call Λ T N F ⊕ Names) (a b) (k : Linked h a b) :
    Cp (fun r r' => h ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Linked h r.2 r'.2)
      (under (ro (Cell.law Λ)) (answer Λ T N loads F) x a) (under reals (laid Λ T N h loads F true) x b) :=
  Coupled.map (linked_call true x (fun _ => rfl) a b k)

/-! ## The sum over the cells -/
variable (c) in
/-- The chance that the forgery f wins on the last state. -/
def wins (f : Forgery types) (a : Left (Λ := Λ) (T := T) (N := N) (F := F)) : ℝ≥0∞ := win (ro (Cell.law Λ))
  (((∃ i, (a.1.2.1 i).round = 32) ∧ ·) <$> onAsk Λ (onQuery ((model F T N).forged 4 (c.new T N F a.1.2.2.2.2) f a.1.2.2.2.1))) a.2
def opening : Left (Λ := Λ) (T := T) (N := N) (F := F) :=
  ((false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅), first T N F, []), fun _ => none)
theorem linked_first : Linked h (opening (Λ := Λ) (T := T) (N := N) (F := F)) ((none, false, Seat.blank,
    (⟨default, 0, fun _ => none⟩, fun _ => ∅), first T N F, []), fun _ => none, (fun _ => none, fun _ => none), fun _ => none) :=
  ⟨rfl, rfl, rfl, ⟨by simp only [bare, opening, update_eq_self], ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    .inl ⟨rfl, rfl, fun _ _ => rfl⟩, notMem_empty h⟩, fallen_first ▸ notMem_empty h, fun _ => rfl, fun _ => rfl, fun e => absurd rfl e⟩
variable (A : Adversary Λ T N F)
theorem forge_eq : .ofReal (forge Λ T N loads F c A) =
    mean (lawWith (under (ro (Cell.law Λ)) (answer Λ T N loads F)) (A ()) opening) fun r => wins c r.1 r.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  exact (mean_pure ..).trans ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))
theorem cell_le (fit : Plays.Fit T N h) : (mean (lawWith (under (ro (Cell.law Λ)) (answer Λ T N loads F)) (A ()) opening) fun r =>
    ind (#(fallen T N F r.2.1.2.2.2.1) < T ∧ lead N (fallen T N F r.2.1.2.2.2.1) = h) * wins c r.1 r.2) ≤
      parts true Keygen.Links.Plant.real (fun _ => none) (laidRun Λ T N h loads F c true A) := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : Left => h ∈ fallen T N F u.1.2.2.2.1) (Rel := Linked h) (fun x u lost r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (lawWith_leaves (answer_moves (loads := loads) x u.1) _ y hy).1 lost)
    (linked_step (loads := loads)) (A ()) linked_first
  rw [parts, win, laidRun, mean_lawWith_seq, mean_lawWith_serve]
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, a⟩ ⟨f', ⟨B, n, s, w, u⟩, v⟩ e
  by_cases m : #(fallen T N F a.1.2.2.2.1) < T ∧ lead N (fallen T N F a.1.2.2.2.1) = h
  swap
  · rw [ind_neg m, zero_mul]; exact zero_le
  obtain ⟨rfl, k⟩ := e.resolve_left (Plays.mem_honest.1 (m.2 ▸ (Plays.lead_mem fit.1 fit.2.1 m.1).1)).2
  obtain rfl : s = _ := k.seats
  obtain rfl : u = _ := k.signs
  dsimp only [wins]
  rw [ind_pos m, one_mul, win, mean_lawWith_map, verdict, onPieces, via_map, mean_lawWith_map]
  refine ((ask_cp _ k.stores) _ _ (fun _ => ind_le_one _) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  exact ind_mono fun won => ⟨m.2, won.1, e.1 ▸ won.2⟩
omit A in
theorem _root_.Graupel.Adaptive.Keygen.Wire.lays : Lays := fun Λ T N loads E F c A pos room most => by
  rw [forge_eq]
  refine le_trans (mean_mono _ fun r hr => Plays.le_cells room most ?_ _) ((mean_sum ..).le.trans
    (sum_le_sum fun h hh => cell_le A ⟨room, most, (mem_filter.1 hh).2⟩))
  refine lawWith_inv (Inv := fun u : Left => #(fallen T N F u.1.2.2.2.1) < T) (fun x u few r hr => ?_) _ ?_ r hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (lawWith_leaves (answer_moves x u.1) _ y hy).2 few
  · exact (congrArg card fallen_first).trans_lt pos

/-! ## The protocol of one cell -/
omit A in
theorem seated_self (b C) (s : Party → Seat Λ) (j y) : seated N h b C s j y h = s h :=
  iteInduction (motive := fun u : Party → Seat Λ => u h = s h) (fun e => update_of_ne (Ne.symm e.2.2.1) ..) fun _ => rfl
omit A in
theorem seated_me {b C} {s : Party → Seat Λ} {j y} (me : ∀ i, (s i).me = i) (i) : (seated N h b C s j y i).me = i := by
  refine iteInduction (motive := fun u : Party → Seat Λ => (u i).me = i) (fun _ => ?_) fun _ => me i
  rw [update_apply]; split_ifs with e; exacts [e ▸ me j, me i]
omit A in
theorem alone_call (x : Call Λ T N F) (a b) (k : Linked h a b) : Cp (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = a.1.1 ∧ Linked h (r.1.2, r.2) (r'.1.2, r'.2))
    (lawWith (ro (Cell.law Λ)) ((cellHost Λ T N h loads F c).answer x a.1 : Code Λ (x.Ans × Stage Λ T N F)) a.2)
    (lawWith reals (laid Λ T N h loads F false (.inl x) b.1) b.2) := by
  have main (ne : ∀ j y, x ≠ .seat j y) (nf : x ≠ .fall h) : Cp (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = a.1.1 ∧ Linked h (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (ro (Cell.law Λ)) (answer Λ T N loads F (.inl x) a.1) a.2) (lawWith reals (laid Λ T N h loads F false (.inl x) b.1) b.2) :=
    ((linked_call false (.inl x) (by rintro (⟨j, y, e⟩ | e); exacts [(ne j y (Sum.inl.inj e)).elim, nomatch e]) a b k).left
      (lawWith_leaves (answer_keeps nf a.1 k.safe) a.2)).imp fun r r' e => have := e.1.resolve_left e.2.1; ⟨this.1, e.2.2, this.2⟩
  cases x
  case seat j y =>
    obtain ⟨⟨n, s, w, g, l⟩, t⟩ := a
    obtain ⟨⟨B, n', s', w', u⟩, v⟩ := b
    obtain ⟨e₁, e₂, e₃, st, safe, me, waits, vowed⟩ := k
    dsimp only at e₁ e₂ e₃ st safe me waits vowed
    subst n' s' u
    have same := seated_self (N := N) (h := h) false (fallen T N F g) s j y
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, st, safe, seated_me me, fun e => (congrArg (·.round) same).trans (waits e),
      fun e => by simpa only [← same] using vowed e⟩
  case fall i =>
    by_cases e : i = h
    · obtain ⟨⟨B, n', s', w', u⟩, v⟩ := b
      rw [laid, if_pos (.inr e)]
      exact (congrArg (lawWith _ · _) (if_pos e)).symm ▸ Coupled.pure ⟨rfl, rfl, k⟩
    · exact (congrArg (lawWith _ · _) (if_neg e)).symm ▸ main nofun fun a => e (Call.fall.inj a)
  all_goals exact main nofun nofun
omit A in
theorem _root_.Graupel.Adaptive.Keygen.Wire.laysAlone : LaysAlone := fun Λ T N h loads E F c _ A _ => by
  have run := Cp.run (G := fun _ => True) (h := under (ro (Cell.law Λ)) ((cellHost Λ T N h loads F c).ideal N (others N h)))
    (h' := under reals (laid Λ T N h loads F false)) (I := fun a b => a.1.1 = a.1.2.1 ∧ Linked h (a.1.2, a.2) b) (fun x a b _ k => by
      obtain ⟨⟨n, a⟩, t⟩ := a
      obtain ⟨e, k⟩ := k
      obtain rfl : n = a.1 := e
      refine Coupled.map ?_
      rcases x with x | σ
      · exact (lawWith_map (h := ro (Cell.law Λ)) _ _ _).symm ▸ (PMF.map_id (lawWith reals ..)).symm ▸
          Coupled.map ((alone_call x _ b k).imp fun r r' e => ⟨e.1, e.2.1.symm, e.2.2⟩)
      obtain ⟨n, s, w, g, l⟩ := a
      obtain ⟨⟨B, n', s', w', u⟩, v⟩ := b
      obtain ⟨e₁, e₂, e₃, st, safe, me, waits, vowed⟩ := k
      dsimp only at e₁ e₂ e₃ st safe me waits vowed
      subst n' s' u
      cases n
      swap
      · exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, st, safe, me, waits, vowed⟩
      refine Cp.same _ fun d => Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, st, safe, fun i => ?_, nofun, fun e => ?_⟩
      · show (update s h _ i).me = i
        rw [update_apply]; split_ifs with e; exacts [e ▸ me h, me i]
      · have := vowed e; have := waits rfl; omega)
    (Only.all (A ())) (s := ((false, opening.1), fun _ => none)) ⟨rfl, linked_first⟩
  refine ((Env.ofReal_pr ..).trans (Env.law_true ..)).trans_le ?_
  rw [parts, win, laidRun, mean_lawWith_seq, mean_lawWith_serve]
  refine (mean_pure ..).trans_le ?_
  refine ((mean_lawWith_seq (ro (Cell.law Λ)) _ ((A ()).serve ((cellHost Λ T N h loads F c).ideal N (others N h)) (false, opening.1))
    (fun r => (cellHost Λ T N h loads F c).last r.1 r.2.2) _).trans (mean_lawWith_serve ..)).trans_le ?_
  refine le_trans (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_) ((add_zero _).trans (one_mul _)).le
  rintro ⟨f, ⟨n, a⟩, t⟩ ⟨f', ⟨B, n', s, w, u⟩, v⟩ ⟨rfl, -, k⟩
  obtain rfl : s = _ := k.seats
  obtain rfl : u = _ := k.signs
  exact le_trans (ask_cp _ k.stores _ _ (fun _ => ind_le_one _) fun r r' e => (congrArg ind e.1).le) ((add_zero _).trans (one_mul _)).le
end Graupel.Adaptive.Keygen.Wire.Laying
