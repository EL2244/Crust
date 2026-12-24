-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgGo`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgDefs
import MoulinMajority.Adaptive.Static.Proof.Programs.Rules
open Moulin
noncomputable section
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Function
variable {α β γ : Type}

abbrev Tape := (ℕ → ℕ) × List (Relation Fp)
abbrev Halt (α : Type) := Option (Option (α × ℕ) × Tape)
variable (R : ℕ → ℕ → Fp × Fp) (H : ℕ)
def go : Program Fp α → ℕ → Tape → Halt α
  | .done b, t, s => some (some (b, t), s)
  | .fail, _, _ => none
  | .step c k, t, s => if t < H then
      go (k ((List.range c.length).map fun j => R t (s.1 t + j))) (t + 1) (update s.1 t (s.1 t + c.length), s.2)
    else some (none, s.1, c.reverse ++ s.2)
def Halt.next (x : Halt α) (f : α → ℕ → Tape → Halt β) : Halt β :=
  x.bind fun y => y.1.elim (some (none, y.2)) fun a => f a.1 a.2 y.2
def meet (g : α → β → γ) (x : Option (α × ℕ)) (y : Option (β × ℕ)) : Option (γ × ℕ) :=
  x.bind fun a => y.map fun b => (g a.1 b.1, max a.2 b.2)
def Halt.beside (g : α → β → γ) (x : Halt α) (f : Tape → Halt β) : Halt γ :=
  x.bind fun y => (f y.2).map fun z => (meet g y.1 z.1, z.2)

theorem go_bind (f : α → Program Fp β) : ∀ (p : Program Fp α) t s,
    go R H (p >>= f) t s = (go R H p t s).next fun a => go R H (f a)
  | .done _, _, _ => rfl
  | .fail, _, _ => rfl
  | .step c k, t, s => by
    show go R H (.step c fun r => k r >>= f) t s = _
    simp only [go]; split_ifs
    exacts [go_bind f _ _ _, rfl]
theorem go_map (f : α → β) (p : Program Fp α) (t s) :
    go R H (f <$> p) t s = (go R H p t s).map fun y => (y.1.map fun a => (f a.1, a.2), y.2) := by
  rw [show f <$> p = p >>= fun a => .done (f a) from rfl, go_bind]
  rcases go R H p t s with _ | ⟨_ | _, _⟩ <;> rfl
theorem go_le : ∀ (p : Program Fp α) t s {a s'}, go R H p t s = some (some a, s') → t ≤ a.2
  | .done _, _, _, _, _, h => by cases h; rfl
  | .fail, _, _, _, _, h => by cases h
  | .step c k, t, s, _, _, h => by
    simp only [go] at h; split_ifs at h
    exacts [(Nat.le_succ t).trans (go_le _ _ _ h), by cases h]
theorem go_frame (u x : ℕ) : ∀ (p : Program Fp α) t (s : Tape), u < t →
    go R H p t (update s.1 u x, s.2) = (go R H p t s).map fun y => (y.1, update y.2.1 u x, y.2.2)
  | .done _, _, _, _ => rfl
  | .fail, _, _, _ => rfl
  | .step c k, t, s, h => by
    simp only [go]; split_ifs
    · rw [update_of_ne h.ne', update_comm h.ne]; exact go_frame u x _ _ (_, s.2) (by omega)
    · rfl
theorem go_keeps (u : ℕ) (p : Program Fp α) (t) (s : Tape) (h : u < t) {y} (e : go R H p t s = some y) : y.2.1 u = s.1 u := by
  have := go_frame R H u (s.1 u) p t s h
  rw [update_eq_self, e] at this
  have := congrArg (fun z : Option (α × ℕ) × Tape => z.2.1 u) (Option.some.inj this)
  simpa using this
theorem go_par : ∀ (p : Program Fp α) (q : Program Fp β) t s,
    go R H (p.par q) t s = (go R H p t s).beside Prod.mk (go R H q t)
  | .done a, q, t, s => by
    rw [show (Program.done a).par q = (a, ·) <$> q by cases q <;> rfl, go_map]
    rcases e : go R H q t s with _ | ⟨_ | b, _⟩ <;> simp [go, Halt.beside, meet, e]
    exact go_le R H _ _ _ e
  | .fail, q, t, s => by cases q <;> rfl
  | .step c k, .fail, t, s => by simp [Program.par, go, Halt.beside]
  | .step c k, .done b, t, s => by
    rw [Program.par, go_map]
    rcases e : go R H (.step c k) t s with _ | ⟨_ | a, _⟩ <;> simp [go, Halt.beside, meet]
    exact go_le R H _ _ _ e
  | .step c k, .step c' k', t, s => by
    rw [Program.par]
    by_cases h : t < H
    · simp only [go, if_pos h]
      rw [go_par, List.length_append, List.range_add, List.map_append, List.take_left' (by simp), List.drop_left' (by simp),
        ← update_idem (a := t) (s.1 t + c.length) (s.1 t + (c.length + c'.length)) s.1,
        go_frame R H t _ _ (t + 1) (update s.1 t (s.1 t + c.length), s.2) (by omega)]
      rcases e : go R H (k _) (t + 1) (update s.1 t (s.1 t + c.length), s.2) with _ | y
      · rfl
      · have := go_keeps R H t _ _ _ (by omega) e
        simp only [update_self] at this
        simp only [Halt.beside, Option.map_some, Option.bind_some, this, List.map_map, Function.comp_def, Nat.add_assoc]
    · simp [go, h, Halt.beside, meet]

def sideBySide (l : List (Program Fp α)) : Program Fp (List α) :=
  l.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])
theorem go_side (q : Program Fp α) (t) : ∀ (l : List (Program Fp α)) s, go R H (sideBySide (l ++ [q])) t s =
    (go R H (sideBySide l) t s).beside (fun a b => a ++ [b]) (go R H q t)
  | [], s => by
    show go R H (_ <$> q.par (.done [])) t s = Halt.beside _ (some (some ([], t), s)) _
    rw [go_map, go_par]
    rcases e : go R H q t s with _ | ⟨_ | b, _⟩ <;> simp [go, Halt.beside, meet, e, max_comm]
  | p :: l, s => by
    show go R H (_ <$> p.par (sideBySide (l ++ [q]))) t s = Halt.beside _ (go R H (_ <$> p.par (sideBySide l)) t s) _
    rw [go_map, go_par, go_map, go_par]
    rcases go R H p t s with _ | ⟨x, s₁⟩
    · rfl
    simp only [Halt.beside, Option.bind_some, go_side q t l]
    rcases go R H (sideBySide l) t s₁ with _ | ⟨y, s₂⟩
    · rfl
    simp only [Option.bind_some, Option.map_some]
    rcases go R H q t s₂ with _ | ⟨z, s₃⟩
    · rfl
    cases x <;> cases y <;> cases z <;> simp [meet, max_assoc]
theorem side_length (t) : ∀ (l : List (Program Fp α)) s {a s'}, go R H (sideBySide l) t s = some (some a, s') →
    a.1.length = l.length
  | [], _, _, _, h => by cases h; rfl
  | p :: l, s, a, s', h => by
    change go R H (_ <$> p.par (sideBySide l)) t s = _ at h
    rw [go_map, go_par] at h
    rcases e : go R H p t s with _ | ⟨_ | x, s₁⟩ <;> simp only [e, Halt.beside, Option.bind_some, Option.bind_none] at h
    · cases h
    · simp [meet] at h
    rcases e' : go R H (sideBySide l) t s₁ with _ | ⟨_ | y, s₂⟩ <;> simp [e', meet] at h
    rw [← h.1, List.length_cons, List.length_cons, side_length t l s₁ e']
theorem go_all_succ [Zero α] (n : ℕ) (p : ℕ → Program Fp α) (t s) : go R H (all (n + 1) p) t s =
    (go R H (all n p) t s).beside (fun a b => update a n b) (go R H (p n) t) := by
  show go R H (_ <$> sideBySide _) t s = Halt.beside _ (go R H (_ <$> sideBySide _) t s) _
  rw [List.range_succ, List.map_append, List.map_singleton, go_map, go_side, go_map]
  rcases e : go R H (sideBySide _) t s with _ | ⟨x, s₁⟩
  · rfl
  simp only [Halt.beside, Option.bind_some, Option.map_some]
  rcases go R H (p n) t s₁ with _ | ⟨z, s₂⟩
  · rfl
  rcases x with _ | x
  · rfl
  rcases z with _ | z
  · rfl
  have := side_length R H t _ s e
  simp only [List.length_map, List.length_range] at this
  simp only [meet, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [update_of_ne h.ne, List.getD_append _ _ _ _ (by omega)]
  · rw [update_self, List.getD_append_right _ _ _ _ (by omega)]; simp [this]
  · rw [update_of_ne h.ne', List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem go_reach : ∀ (p : Program Fp α) t (s : Tape), t ≤ H → (∀ i, t ≤ i → s.1 i = 0) →
    match reach R (H - t) t p with
    | .done b => ∃ t' s', go R H p t s = some (some (b, t'), s') | .fail => go R H p t s = none
    | .step c _ => ∃ o, go R H p t s = some (none, o, c.reverse ++ s.2)
  | .done b, t, s, _, _ => by rw [reach_done]; exact ⟨_, _, rfl⟩
  | .fail, t, s, _, _ => by rw [reach_fail]; rfl
  | .step c k, t, s, h, h' => by
    by_cases e : t < H
    · rw [show H - t = H - (t + 1) + 1 by omega, reach]
      simp only [go, if_pos e, h' t le_rfl, zero_add]
      exact go_reach _ (t + 1) (_, s.2) e fun i g => by
        show update s.1 t _ i = 0
        rw [update_of_ne (by omega)]; exact h' i (by omega)
    · rw [show H - t = 0 by omega, reach_zero]; exact ⟨s.1, by simp only [go, if_neg e]⟩
end MoulinMajority.Adaptive.Code.Replay
