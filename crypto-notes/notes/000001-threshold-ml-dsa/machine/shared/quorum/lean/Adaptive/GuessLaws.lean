import Adaptive.GuessDef
import Moulin.TCoins
/-! The laws for the game and for the game with a clock. -/
namespace Threshold.Moulin.Guess
open Skel Classical
open E2E (Y)
variable {Q σ α : Type} {m : Machine Q σ} {V : Num → Com} {w w' : World σ} {t t' : Time} {K : Clock}

theorem laws_plain (m : Machine Q σ) (V : Num → Com) : Laws plain m V fun _ _ _ => True :=
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ c _ e => ⟨c, rfl, fun _ => by cases e; exact ⟨rfl, rfl, fun _ => rfl⟩⟩,
    fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩,
    fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => trivial⟩, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩
theorem rank_some {p : α → Bool} {a : α} (ha : p a = true) : ∀ {l : List α} {h : Nat}, l[h]? = some a → (l.filter p)[(l.take h).countP p]? = some a
  | b :: l, 0, e => by cases e; simp [ha]
  | b :: l, h + 1, e => by
    have := rank_some ha (l := l) (h := h) e
    cases c : p b <;> simp [c, this]
theorem rank_none {p : α → Bool} {l : List α} {h : Nat} (e : l[h]? = none) : (l.filter p)[(l.take h).countP p]? = none := by
  rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 e), List.countP_eq_length_filter]
  exact List.getElem?_eq_none (Nat.le_refl _)
noncomputable def pick (V : Num → Com) (l : List Id) (x : List α) : List α := ((l.zip x).filter (Honest V ·.1)).map (·.2)
theorem pick_eq : ∀ (l : List (Proc σ)) (x : List α), ((l.zip x).filter (Honest V ·.1.who)).map (·.2) = pick V (l.map (·.who)) x
  | [], _ => rfl
  | _ :: _, [] => rfl
  | P :: l, a :: x => by
    have := pick_eq l x
    unfold pick at this ⊢
    by_cases c : Honest V P.who <;> simp [c, this]
theorem pick_snoc {l : List Id} {x : List α} (e : x.length = l.length) (p : Id) (a : α) :
    pick V (l ++ [p]) (x ++ [a]) = if Honest V p then pick V l x ++ [a] else pick V l x := by
  unfold pick
  rw [List.zip_append e.symm]
  by_cases c : Honest V p <;> simp [c]
theorem len_who (w : World σ) : w.procs.length = (w.procs.map (·.who)).length := (List.length_map _).symm
theorem len_out (w : World σ) : (out V w).procs.length = (w.procs.map (·.who)).countP (Honest V ·) := by
  rw [List.countP_map, List.countP_eq_length_filter]; rfl
theorem RT.same (h : RT V w t t') (e : w'.procs.map (·.who) = w.procs.map (·.who)) : RT V w' t t' :=
  ⟨h.1, by rw [len_who, e, ← len_who]; exact h.2.1, by rw [pick_eq, e, ← pick_eq]; exact h.2.2.1, h.2.2.2⟩
theorem RT.acts (h : RT V w t t') {a a'} (e : a' ⊆ a) : RT V w { t with acts := a } { t' with acts := a' } := ⟨h.1, h.2.1, h.2.2.1, e⟩
theorem RT.snoc (h : RT V w t t') {p : Id} (e : w'.procs.map (·.who) = w.procs.map (·.who) ++ [p]) (x : Nat × Bool) :
    RT V w' { t with procs := t.procs ++ [x] } { t' with procs := if Honest V p then t'.procs ++ [x] else t'.procs } :=
  ⟨h.1, by rw [len_who, e]; simp [h.2.1], by
    show _ = _
    rw [pick_eq, e, pick_snoc (h.2.1.trans (len_who w)), ← pick_eq, ← h.2.2.1], h.2.2.2⟩
theorem RT.at (h : RT V w t t') {j : Nat} {P : Proc σ} (e : w.procs[j]? = some P) (c : Honest V P.who) : ∃ x, t.procs[j]? = some x ∧
    (out V w).procs[(w.procs.take j).countP (Honest V ·.who)]? = some P ∧ t'.procs[(w.procs.take j).countP (Honest V ·.who)]? = some x := by
  have lt : j < t.procs.length := h.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  refine ⟨t.procs[j], List.getElem?_eq_getElem lt, rank_some (p := fun y : Proc σ => decide (Honest V y.who)) (decide_eq_true c) e, ?_⟩
  have z : (w.procs.zip t.procs)[j]? = some (P, t.procs[j]) := List.getElem?_zip_eq_some.2 ⟨e, List.getElem?_eq_getElem lt⟩
  have r := rank_some (p := fun y : Proc σ × Nat × Bool => decide (Honest V y.1.who)) (decide_eq_true c) z
  have n : (w.procs.take j).countP (Honest V ·.who) = ((w.procs.zip t.procs).take j).countP (Honest V ·.1.who) := by
    conv => lhs; rw [← List.map_fst_zip (l₁ := w.procs) (l₂ := t.procs) (Nat.le_of_eq h.2.1.symm), ← List.map_take, List.countP_map]
    rfl
  rw [h.2.2.1, List.getElem?_map, n, r]; rfl
theorem lens_same (e : w'.procs.map (·.who) = w.procs.map (·.who)) :
    w'.procs.length = w.procs.length ∧ (out V w').procs.length = (out V w).procs.length := by
  rw [len_who, len_who w, len_out, len_out, e]; exact ⟨rfl, rfl⟩
theorem lens_snoc {p : Id} (e : w'.procs.map (·.who) = w.procs.map (·.who) ++ [p]) :
    w'.procs.length ≠ w.procs.length ∧ (Honest V p → (out V w').procs.length ≠ (out V w).procs.length) := by
  rw [len_who, len_who w, len_out, len_out, e]
  exact ⟨by simp, fun c => by simp [c]⟩
theorem mask_who (P : Proc σ) : (mask m V P).who = P.who ∧ (mask m V P).task.coins = P.task.coins := by
  unfold mask; split <;> exact ⟨rfl, rfl⟩

theorem timed_who {c : Timed Q} {q : Cmd Q} (e : inner K w t c = some q) :
    ∃ q', c.cmd = some q' ∧ ∀ v : World σ, v.actor q' = v.actor q ∧ owner v q' = owner v q ∧
      ∀ W, Vouched W v q' = Vouched W v q := by
  cases c with
  | tick d => cases e
  | base c =>
    refine ⟨c, rfl, fun v => ?_⟩
    cases c with
    | call h en inp msg =>
      simp only [inner] at e
      split at e
      · split at e <;> cases e
        exact ⟨rfl, rfl, fun _ => rfl⟩
      · cases e
    | _ => cases e; exact ⟨rfl, rfl, fun _ => rfl⟩
theorem timed_known {v : World σ} (c : Timed Q) (e : v.procs = w.procs.map (mask m V)) :
    inner K v t c = inner K w t c ∧ ∀ n, later K v t n c = later K w t n c := by
  cases c with
  | tick d => exact ⟨rfl, fun _ => rfl⟩
  | base c =>
    cases c with
    | call h en inp msg =>
      simp only [inner, later, e, List.getElem?_map]
      cases w.procs[h]? <;> cases t.procs[h]? <;> simp [mask_who]
    | start => exact ⟨rfl, fun n => by simp only [later, e, List.length_map, List.any_map, Function.comp_def, mask_who]⟩
    | copy => exact ⟨rfl, fun n => by simp only [later, e, List.length_map]⟩
    | _ => exact ⟨rfl, fun _ => rfl⟩
theorem timed_own (h : RT V w t t') {c : Timed Q} {p : Id} (o : c.cmd.bind (owner w) = some p) (n : ¬ Honest V p)
    (g : match inner K w t c with | some q => Grew w w' q | none => w' = w) : RT V w' (later K w t w'.procs.length c) t' := by
  cases c with
  | tick d => cases o
  | base c =>
    cases c with
    | call j en inp msg =>
      have e : w'.procs.map (·.who) = w.procs.map (·.who) := by
        simp only [inner] at g
        split at g
        · next q i =>
          split at i
          · split at i <;> cases i
            exact g.resolve_right fun x => x.1
          · cases i
        · rw [g]
      simp only [later]
      split
      · split
        · exact h.same e
        · split
          · exact (h.same e).acts (List.subset_cons_of_subset _ h.2.2.2)
          · exact h.same e
      · exact h.same e
    | start p' en d a b inp seed =>
      simp only [later]
      rcases g with e | ⟨-, p'', u, e⟩
      · rw [if_pos (lens_same (V := V) e).1]; exact h.same e
      · cases o; cases u
        have := h.snoc e (t.now, w.procs.any fun P => P.who = p ∧ P.task.coins = (stamp K t.now seed).nat)
        rw [if_neg n] at this
        rw [if_neg (lens_snoc (V := V) e).1]
        refine this.acts ?_
        split
        · exact List.subset_cons_of_subset _ h.2.2.2
        · exact h.2.2.2
    | copy j kg =>
      simp only [later]
      rcases g with e | ⟨-, p'', u, e⟩
      · rw [if_pos (lens_same (V := V) e).1]; exact h.same e
      · cases o.symm.trans u
        have := h.snoc e ((t.procs.getD j (0, true)).1, true)
        rw [if_neg n] at this
        rw [if_neg (lens_snoc (V := V) e).1]; exact this
    | _ => exact h.same (g.resolve_right fun x => x.1)
theorem timed_far (h : RT V w t t') {c : Timed Q} (o : ∀ p ∈ c.cmd.bind w.actor, Honest V p) :
    inner K (out V w) t' ((timed K).fwd V w c) = (inner K w t c).map (shift V w) ∧
      ∀ w', (match inner K w t c with | some q => Grew w w' q | none => w' = w) →
        RT V w' (later K w t w'.procs.length c) (later K (out V w) t' (out V w').procs.length ((timed K).fwd V w c)) := by
  cases c with
  | tick d =>
    refine ⟨rfl, fun w' g => ?_⟩
    cases g
    show RT V w (if t.now + d < 2 ^ 64 then _ else _) (if t'.now + d < 2 ^ 64 then _ else _)
    rw [h.1]
    split
    · exact ⟨rfl, h.2⟩
    · exact h
  | base c =>
    rw [show (timed K).fwd V w (.base c) = .base (shift V w c) from rfl]
    cases c with
    | call j en inp msg =>
      cases e : w.procs[j]? with
      | none =>
        have z : (out V w).procs[(w.procs.take j).countP (Honest V ·.who)]? = none := rank_none e
        simp only [inner, later, shift, e, z]
        exact ⟨rfl, fun w' g => g ▸ h⟩
      | some P =>
        obtain ⟨x, a1, a2, a3⟩ := h.at e (o _ (by simp [Timed.cmd, World.actor, e]))
        simp only [inner, later, shift, e, a1, a2, a3, h.1]
        by_cases u : x.1 + K.life ≤ t.now
        · simp only [if_pos u]
          exact ⟨rfl, fun w' g => g ▸ h⟩
        · simp only [if_neg u]
          refine ⟨rfl, fun w' g => ?_⟩
          have s := h.same (g.resolve_right fun x => x.1)
          split
          · exact ⟨rfl, s.2.1, s.2.2.1, List.cons_subset_cons _ h.2.2.2⟩
          · exact s
    | start p en d a b inp seed =>
      have c : Honest V p := o p rfl
      simp only [inner, later, shift, h.1]
      refine ⟨rfl, fun w' g => ?_⟩
      rcases g with e | ⟨-, p', u, e⟩
      · rw [if_pos (lens_same (V := V) e).1, if_pos (lens_same e).2]; exact h.same e
      · cases u
        have ag : ((out V w).procs.any fun P => P.who = p ∧ P.task.coins = (stamp K t.now seed).nat) =
            w.procs.any fun P => P.who = p ∧ P.task.coins = (stamp K t.now seed).nat := by
          rw [out, List.any_filter]
          refine congrArg _ (funext fun P => ?_)
          by_cases z : P.who = p <;> simp [z, c]
        have := h.snoc e (t.now, w.procs.any fun P => P.who = p ∧ P.task.coins = (stamp K t.now seed).nat)
        rw [if_pos c] at this
        rw [if_neg (lens_snoc (V := V) e).1, if_neg ((lens_snoc e).2 c), ag]
        refine ⟨rfl, this.2.1, this.2.2.1, ?_⟩
        dsimp only
        split
        · exact List.cons_subset_cons _ h.2.2.2
        · exact h.2.2.2
    | copy j kg =>
      simp only [inner, later, shift]
      refine ⟨rfl, fun w' g => ?_⟩
      rcases g with e | ⟨-, p, u, e⟩
      · rw [if_pos (lens_same (V := V) e).1, if_pos (lens_same e).2]; exact h.same e
      · have c : Honest V p := o p u
        obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 u
        obtain ⟨x, a1, -, a3⟩ := h.at a c
        have := h.snoc e (x.1, true)
        rw [if_pos c] at this
        rw [if_neg (lens_snoc (V := V) e).1, if_neg ((lens_snoc e).2 c), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, a1, a3]
        exact this
    | _ => exact ⟨rfl, fun w' g => h.same (g.resolve_right fun x => x.1)⟩
theorem laws_timed (K : Clock) (m : Machine Q σ) (V : Num → Com) : Laws (timed K) m V (RT V) :=
  ⟨fun q _ _ _ a => by cases q <;> first | exact a.elim | exact ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ => timed_who,
    fun w w' e => (by cases w; cases w'; cases e; exact ⟨rfl, rfl, rfl⟩), fun _ _ _ => timed_known,
    fun _ _ _ _ h => timed_far h, fun _ _ _ _ _ h o n _ => timed_own h o n⟩
end Threshold.Moulin.Guess
