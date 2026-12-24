import RobustTables.Proof.Both.RowsCount
import RobustTables.Proof.Both.Defs

/-! # The records of a run are short, and take an entry at the reveal alone

The claims of this file hold whatever answers the oracles, the service for signatures and the steps of accounts. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTables.Both (Records first)
open RobustTables.Rowing (Roomy)
namespace Recording

section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop} {c : Prog Q R α}
theorem lv_bind {f : α → Prog Q R β} (h : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem lv_true (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (c >>= f) := lv_bind (lv_true c) fun a _ => hf a
theorem lv_any (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> c) := lv_seq c hf
theorem lv_map {f : α → β} (h : Leaves (fun a => P' (f a)) c) : Leaves P' (f <$> c) := lv_bind h fun _ h => h
theorem lv_mono {P' : α → Prop} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by simpa using lv_bind (f := pure) h i
theorem lv_via (h : Leaves P c) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact lv_seq (g x) fun r => ih r (h r)
theorem lv_serve (h : Leaves P c) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact lv_seq (g x s) fun r => ih r.1 (h r.1) r.2
theorem lv_stays {B : σ → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (stay : ∀ x s, B s → Leaves (fun r => B r.2) (g x s)) (c : Prog Q R α) {s : σ}
    (hs : B s) : Leaves (fun r => B r.2) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact lv_bind (stay x s hs) fun r hr => ih r.1 hr
end Leaves

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open Firm.Course (Sight Track Turn running)

/-! ## One step of a run -/
/-- Each run stays, and its view loses no reply. -/
def Grows (T T' : J.R.Track) : Prop := ∀ j b u x, T.runs j b = some (u, x) → ∃ u' x', T'.runs j b = some (u', x') ∧ u.said.length ≤ u'.said.length
theorem Grows.refl (T : J.R.Track) : Grows T T := fun _ _ u x h => ⟨u, x, h, le_rfl⟩
theorem grows_put {T : J.R.Track} {j b u x} (h : ∀ v y, T.runs j b = some (v, y) → v.said.length ≤ u.said.length) : Grows T (T.put j b u x) := fun l a v y e => by
  by_cases c : l = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := c
    exact ⟨u, x, by simp [Track.put], h v y e⟩
  · refine ⟨v, y, Eq.trans ?_ e, le_rfl⟩
    by_cases c' : l = j
    · subst c'; simp [Track.put, show a ≠ b from fun k => c ⟨rfl, k⟩]
    · simp [Track.put, c']
/-- What an answered start and a further message say of the views. -/
def Sent (T T' : J.R.Track) : (x : J.R.Turn C) → x.Reply → Prop
  | .start j b _, some _ => T'.runs j b ≠ none
  | .reply j b _, some (.inl _) => ∃ u x u' x', T.runs j b = some (u, x) ∧ T'.runs j b = some (u', x') ∧ u'.said.length = u.said.length + 1 ∧
      u'.said.length < Sight.rounds J.R b
  | _, _ => True
variable {Q : Type} {A : Q → Type} (U : Sets p.Party p.f)
theorem lv_onBatch {β : Type} {P : β → Prop} {F v j b} {T : J.R.Track} {no : J.R.Over C Q A β} {f} (h : Leaves P no) (h' : ∀ G, Leaves P (f G)) :
    Leaves P (Course.onBatch F v T j b no f) := by
  unfold Course.onBatch
  split
  · split_ifs; exacts [h' _, h]
  · exact h
theorem running_leaves (F v) (T : J.R.Track) (x : J.R.Turn C) : Leaves (fun r => Grows T r.2.1 ∧ Sent T r.2.1 x r.1) (running (Q := Q) (A := A) U F v T x) := by
  have same := Grows.refl T
  cases x with
  | ask z => exact lv_any _ fun _ => ⟨same, trivial⟩
  | fix k => exact ⟨same, trivial⟩
  | offer b o =>
    rw [running]; split_ifs
    exacts [lv_any _ fun _ => ⟨same, trivial⟩, ⟨same, trivial⟩]
  | start j b x =>
    rw [running]; refine lv_onBatch ⟨same, trivial⟩ fun G => ?_
    split_ifs with h
    · exact lv_seq _ fun g => lv_seq _ fun m => ⟨grows_put (T := T) (by simp [h.1]), by simp [Sent, Track.put]⟩
    · exact ⟨same, trivial⟩
  | reply j b y =>
    rw [running]; refine lv_onBatch ⟨same, trivial⟩ fun G => ?_
    split
    · rename_i u e
      have up {a x} : Grows T (T.put j b { u with last := a.1, said := u.said ++ [(y, (a : J.R.Dg × J.R.Coins).2)] } x) :=
        grows_put fun v z k => by rw [e] at k; cases k; simp
      split_ifs
      · refine lv_seq _ fun a => ?_
        dsimp only
        split_ifs with c d
        · exact ⟨up, trivial⟩
        · exact lv_seq _ fun m => ⟨up, u, _, _, _, e, (congrFun (update_self ..) b).trans (update_self ..), by simp, d⟩
        · exact lv_seq _ fun h => ⟨up, by cases h <;> trivial⟩
      · exact ⟨same, trivial⟩
    · exact ⟨same, trivial⟩
  | root j b ρ =>
    rw [running]; refine lv_onBatch ⟨same, trivial⟩ fun G => ?_
    split
    exacts [lv_any _ fun _ => ⟨same, trivial⟩, ⟨same, trivial⟩]
  | list j b E =>
    rw [running]; refine lv_onBatch ⟨same, trivial⟩ fun G => ?_
    split
    · rename_i u e
      refine lv_any _ fun r => ⟨?_, trivial⟩
      dsimp only
      split_ifs
      exacts [same, grows_put fun v z k => by rw [e] at k; cases k; exact le_rfl]
    · exact ⟨same, trivial⟩
variable (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (N : ℕ) (key : Key)
theorem inside_turn (x : J.R.Turn C) (s : J.Inside C) :
    Leaves (fun r => Grows s.1.2.1 r.2.1.2.1 ∧ Sent s.1.2.1 r.2.1.2.1 x r.1) (inside U w t N key (.inr (.inr x)) s) := by
  refine lv_map (lv_via (lv_serve (P := fun r : x.Reply × X.State × J.R.Track × Prop => Grows s.1.2.1 r.2.2.1 ∧ Sent s.1.2.1 r.2.2.1 x r.1) ?_ _ _) _)
  refine lv_bind (running_leaves U _ _ _ x) ?_
  rintro ⟨r, T, _ | y⟩ h
  exacts [h, lv_any _ fun _ => h]
theorem inside_move (x : X.Move) (s : J.Inside C) : Leaves (fun r => r.2.1.2.1 = s.1.2.1) (inside U w t N key (.inr (.inl x)) s) :=
  lv_map (lv_via (lv_serve (P := fun r : x.Reply × X.State × J.R.Track × Prop => r.2.2.1 = s.1.2.1) (lv_any _ fun _ => rfl) _ _) _)

/-! ## The records -/
/-- A record holds at most one message more than the view has replies, and no more than the run has rounds. -/
def Short (T : J.R.Track) (K : Records J) : Prop := ∀ j b r, K j b = some r →
  ∃ u x, T.runs j b = some (u, x) ∧ r.said.length ≤ u.said.length + 1 ∧ r.said.length ≤ Sight.rounds J.R b
theorem Short.grows {T T' : J.R.Track} {K} (h : Short T K) (g : Grows T T') : Short T' K := fun j b r e =>
  let ⟨u, x, a, l, l'⟩ := h j b r e; let ⟨u', x', a', k⟩ := g j b u x a; ⟨u', x', a', by omega, l'⟩
theorem Short.put {T : J.R.Track} {K} (h : Short T K) {j b r}
    (n : ∃ u x, T.runs j b = some (u, x) ∧ r.said.length ≤ u.said.length + 1 ∧ r.said.length ≤ Sight.rounds J.R b) :
    Short T (update K j (update (K j) b (some r))) := fun l a v e => by
  by_cases c : l = j
  · subst c
    by_cases c' : a = b
    · subst c'; rw [update_self, update_self] at e; cases e; exact n
    · rw [update_self, update_of_ne c'] at e; exact h _ _ _ e
  · rw [update_of_ne c] at e; exact h _ _ _ e
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem one_round (b : Name) : 1 ≤ Sight.rounds J.R b := by rw [Sight.rounds]; cases J.R.blocks b <;> simp
theorem recorded_short (E : Ports J C Q A) (B : J.Board) {T T' : J.R.Track} (h : Short T B.records) (x : J.R.Turn C) (r : x.Reply) (g : Grows T T') (s : Sent T T' x r) :
    Leaves (Short T') (Joint.recorded E B x r) := by
  have h' := h.grows g
  cases x with
  | start j b x =>
    obtain _ | m := r
    · exact h'
    refine lv_any _ ?_
    rintro (_ | d)
    · exact h'
    · obtain ⟨⟨u, y⟩, e⟩ := Option.ne_none_iff_exists'.1 s
      exact h'.put ⟨u, y, e, by simp, one_round b⟩
  | reply j b y =>
    obtain _ | m := r
    · exact h'
    rw [Joint.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h'
    | some v =>
      refine lv_any _ ?_
      rintro (_ | a)
      · exact h'
      refine h'.put ?_
      obtain m | d := m
      · obtain ⟨u, x, u', x', k, k', l, l'⟩ := s
        obtain ⟨u₀, x₀, k₀, n, -⟩ := h j b v e
        rw [k] at k₀; cases k₀
        exact ⟨u', x', k', by simp; omega, by simp; omega⟩
      · simpa using h' j b v e
  | root j b ρ =>
    obtain _ | m := r
    · exact h'
    rw [Joint.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h'
    | some v => refine h'.put ?_; exact h' j b v e
  | _ => exact h'
/-- A call of the adversary is a step of a run, or leaves runs and records as they are. -/
theorem host_leaves {P : J.R.Track → Records J → Prop} (x : Bytes ⊕ J.Deed C) (s : J.Inside C × Records J × J.Oath C) (same : P s.1.1.2.1 s.2.1)
    (turn : ∀ y, x = .inr (.move (.inr y)) → ∀ (B : J.Board) T r, B.records = s.2.1 → Grows s.1.1.2.1 T → Sent s.1.1.2.1 T y r →
      Leaves (P T) (Joint.recorded (truePorts w t key s.1) B y r)) : Leaves (fun r => P r.2.1.1.2.1 r.2.2.1) (host U w t N key x s) := by
  obtain ⟨s, K, O⟩ := s
  have move (y) : Leaves (fun r => P r.2.1.2.1 K) (inside U w t N key (.inr (.inl y)) s) := lv_mono (inside_move U w t N key y s) fun _ e => e ▸ same
  rcases x with z | x
  · exact lv_any _ fun _ => same
  cases x with
  | move x =>
    refine lv_map (lv_via (lv_via ?_ _) _)
    rcases x with x | x
    · cases x
      case name y m n => exact lv_map (move _)
      all_goals
        rw [Joint.moving]
        · split_ifs
          exacts [same, lv_map (move _)]
        all_goals nofun
    · exact lv_bind (inside_turn U w t N key x s) fun r h => lv_bind (turn x rfl _ _ _ rfl h.1 h.2) fun _ k => k
  | _ => exact lv_any _ fun _ => same
/-- The record of `j` on the batch `b` holds the entry `e`. -/
def Entered (K : Records J) (j : p.Party) (b : Name) (e : J.R.Λ) : Prop := ∃ r, K j b = some r ∧ r.entry = some e
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem entered_put {K : Records J} {j b e l a r} (h : Entered (update K l (update (K l) a (some r))) j b e) : Entered K j b e ∨ l = j ∧ a = b ∧ r.entry = some e := by
  obtain ⟨v, k, n⟩ := h
  by_cases c : j = l
  · subst c
    by_cases c' : b = a
    · subst c'; rw [update_self, update_self] at k; cases k; exact .inr ⟨rfl, rfl, n⟩
    · rw [update_self, update_of_ne c'] at k; exact .inl ⟨v, k, n⟩
  · rw [update_of_ne c] at k; exact .inl ⟨v, k, n⟩
theorem recorded_entry (E : Ports J C Q A) (B : J.Board) (x : J.R.Turn C) (r : x.Reply) (j b e) : Leaves (fun K => Entered K j b e → Entered B.records j b e ∨
    ∃ ρ m, x = .root j b ρ ∧ HEq r (some m : Option (J.R.Shown C)) ∧ m.1 () = e) (Joint.recorded E B x r) := by
  have none' {l a r} (n : r.entry = none) (h : Entered (update B.records l (update (B.records l) a (some r))) j b e) : Entered B.records j b e :=
    (entered_put h).resolve_right fun k => by rw [n] at k; exact nomatch k.2.2
  cases x with
  | start l a x =>
    obtain _ | m := r
    · exact .inl
    refine lv_any _ ?_
    rintro (_ | d)
    exacts [.inl, fun h => .inl (none' rfl h)]
  | reply l a y =>
    obtain _ | m := r
    · exact .inl
    rw [Joint.recorded]; dsimp only
    cases B.records l a with
    | none => exact .inl
    | some v =>
      refine lv_any _ ?_
      rintro (_ | d)
      exacts [.inl, fun h => .inl (none' rfl h)]
  | root l a ρ =>
    obtain _ | m := r
    · exact .inl
    rw [Joint.recorded]; dsimp only
    cases B.records l a with
    | none => exact .inl
    | some v => exact fun h => (entered_put h).imp_right fun ⟨k, k', n⟩ => ⟨ρ, m, by rw [k, k'], .rfl, Option.some.inj n⟩
  | _ => exact .inl
end Recording
open Recording

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f)
  (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (N : ℕ) (key : Key)
/-- **A record holds no more messages than its run has rounds.** This holds at each end of each adversary that starts from the first state, whatever answers the oracles, the service
for signatures and the steps of accounts. -/
theorem records_short {α : Type} (A : J.Player C α) : Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → r.said.length ≤ Course.Sight.rounds J.R b)
    (A.serve (host U w t N key) (first J C, fun _ _ => none, {})) :=
  lv_mono (lv_stays (B := fun s => Short s.1.1.2.1 s.2.1) (fun x s h => host_leaves U w t N key x s h fun y _ B _ r e g k =>
    recorded_short _ B (e ▸ h) y r g k) A nofun) fun _ h j b r e => let ⟨_, _, _, _, l⟩ := h j b r e; l
/-- **The account of each run is admitted.** Let the caps have room for the rows, inputs and folds of a run. At each end of each adversary that starts from the first state, whatever
answers the oracles, the statement on each record is valid, of degree two and within the caps. -/
theorem records_admitted (ok : J.Ok C) (room : Roomy J) {α : Type} (A : J.Player C α) :
    Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → Admitted C (onRun b j r)) (A.serve (host U w t N key) (first J C, fun _ _ => none, {})) :=
  lv_mono (records_short U w t N key A) fun _ k j b r e => Rowing.roomyAdmitted p X J C b j r ok room ((k j b r e).trans (by
    have := ok.course.blocks b
    rw [Course.Sight.rounds]
    cases c : J.R.blocks b <;> simp only [c, Option.elim] at this ⊢ <;> omega))
/-- **A record takes an entry at the reveal alone.** From any state, and whatever answers the oracles, a call other than the root of `j` on `b` puts no new entry into the record. The
root puts in the entry that its answer shows. -/
theorem entry_at_reveal (s : J.Inside C × Records J × J.Oath C) (j : p.Party) (b : Name) (e : J.R.Λ) :
    (∀ x, (∀ ρ, x ≠ .inr (.move (.inr (.root j b ρ)))) → Leaves (fun y => Entered y.2.2.1 j b e → Entered s.2.1 j b e) (host U w t N key x s)) ∧
    ∀ ρ, Leaves (fun y => Entered y.2.2.1 j b e → Entered s.2.1 j b e ∨ ∃ m, y.1 = some (some m) ∧ m.1 () = e)
      (host U w t N key (.inr (.move (.inr (.root j b ρ)))) s) := by
  refine ⟨fun x hx => host_leaves U w t N key (P := fun _ K => Entered K j b e → Entered s.2.1 j b e) x s id fun y k B _ r n _ _ =>
    lv_mono (recorded_entry _ B y r j b e) fun _ h c => (h c).elim (n ▸ id) fun ⟨ρ, _, a, _⟩ => (hx ρ (a ▸ k)).elim, fun ρ => ?_⟩
  refine lv_map (lv_via (lv_via ?_ _) _)
  rw [Joint.moving]
  refine lv_seq _ fun r => lv_bind (recorded_entry _ _ (.root j b ρ) r.1 j b e) fun K h => ?_
  exact fun c => (h c).imp_right fun ⟨_, m, _, a, n⟩ => ⟨m, congrArg some (eq_of_heq a), n⟩

end RobustTables.Witness
