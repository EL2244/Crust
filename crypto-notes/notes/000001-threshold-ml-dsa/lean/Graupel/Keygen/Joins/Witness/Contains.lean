import Graupel.Keygen.Joins.Witness.FormsSpec
import Graupel.Keygen.Joins.Proof.Staged.Over
import Graupel.Keygen.Joins.Proof.Many.Guess
import Graupel.Keygen.Links.Proof.SplitSeat
/-! # The game on real messages with plain signing is a case of the new game -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Common.Threshold Whole _root_.Graupel.Keygen.Joins Links.Many
open Keygen.Joins.Control (renamed)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

section
variable {Q β γ γ' : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β}
theorem leaves_of (h : Only (fun _ => True) P p) : Leaves P p := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h.2 r)
theorem only_of (h : Leaves P p) : Only (fun _ => True) P p := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem below_maps (h : Only (fun _ => True) P p) {f : β → γ} {f' : β → γ'} {κ κ'} (e : ∀ a, P a → (κ (f a)).Below (κ' (f' a))) :
    (f <$> p >>= κ).Below (f' <$> p >>= κ') := by
  rw [bind_map_left, bind_map_left]; exact below_leaves (leaves_of h) e
end
theorem alone_run {β : Type} (p : Prog Oracle Oracle.Ans β) (t) : (p.via Routing.alone.route).serve (keeps Routing.alone.ν) t = (·, t) <$> p := by
  induction p with
  | ret => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
/-- A party keeps its place, and it reaches round 32 by its store alone. -/
theorem step_facts (s : Seat Λ) (o : Order Λ) : Only (fun _ => True) (fun y => y.2.2.me = s.me ∧ (∀ p ∈ y.2.1, p.id = s.me ∧ y.2.2.round = 32) ∧
    (y.2.1 = none → (y.2.2.round = 32 ↔ s.round = 32)) ∧ (s.round = 21 → y.2.2.round = 21)) (s.step T N loads o) := by
  cases o with
  | begin m past names keys =>
    unfold Seat.step; dsimp only
    refine Only.ite (fun _ => ⟨rfl, nofun, fun _ => .rfl, id⟩) fun r => (asks_all _).bind fun _ => Only.ite (fun _ => (asks_all _).bind fun _ => ?_) fun _ => ?_
    all_goals exact Only.map (only_of (Split.leaves_speak _)) fun y u => ⟨u.1, nofun, fun _ => by have := u.2.2.2; dsimp only; omega, by omega⟩
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with u | ⟨next, e, u⟩ <;> rw [u]
    · exact ⟨rfl, nofun, fun _ => .rfl, id⟩
    have low := (take_round e).1
    have high : s.round ≠ 32 := fun c => by rw [c] at e; cases p <;> cases e
    have stop : (0 = 32 ↔ s.round = 32) ∧ (s.round = 21 → 0 = 21) := by omega
    refine (asks_all _).bind fun ok => Only.ite (fun _ => ⟨rfl, nofun, fun _ => stop.1, stop.2⟩) fun _ => (asks_all _).bind fun y =>
      (asks_all _).bind fun v => Only.ite (fun _ => ⟨rfl, nofun, fun _ => stop.1, stop.2⟩) fun _ => Only.ite (fun _ => ?_) fun c => ?_
    · refine Only.map (P := fun y : Message × Secrets => y.2.id = s.me) ((asks_all _).bind fun _ => (asks_all _).bind fun _ => (asks_all _).bind fun _ => rfl)
        fun _ u => ⟨rfl, fun _ e => ⟨Option.some.inj e ▸ u, rfl⟩, nofun, by omega⟩
    · refine Only.map (only_of (Split.leaves_speak _)) fun y u => ⟨u.1, nofun, fun _ => ?_, by omega⟩
      have a : y.2.round = s.round + 1 := u.2.2.2
      have b : s.round ≠ 31 := c
      dsimp only; omega

variable (Λ T N C F) in
abbrev After₀ : After Λ.Hist (Forgery types) := (plain F T N C).later T N C .answered Λ.Hist
/-- The new game holds the state of Links.wire, and its parties that have stored are those at round 32. -/
structure Holds (a : Bool × (Links.wire Λ T N C loads F).S) (b : Bool × (wire Λ T N C loads (After₀ Λ T N C F)).S) : Prop where
  (named : b.1 = a.1) (seats : b.2.1.1 = a.2.1.1) (ring : b.2.2 = a.2.2) (game : b.2.1.2.2.1.2 = a.2.1.2) (placed : ∀ i, (a.2.1.1 i).me = i)
  (stored : ∀ i, i ∈ b.2.1.2.2.1.1.1 ↔ (a.2.1.1 i).round = 32) (early : a.1 = false → ∀ i, (a.2.1.1 i).round = 21)
theorem served {β γ γ' ρ : Type} {P : β → Prop} {p : Steps Λ β} (u : Only (fun _ => True) P p) {q : Steps Λ (ρ × γ)} {q' : Steps Λ (ρ × γ')} {f f'}
    (e : q = f <$> p) (e' : q' = f' <$> p) {n : Bool} {w} {κ : ρ × Bool × γ × Ring Λ → Base Λ Prop} {κ' : ρ × Bool × γ' × Ring Λ → Base Λ Prop}
    (h : ∀ a w, P a → (κ ((f a).1, n, (f a).2, w)).Below (κ' ((f' a).1, n, (f' a).2, w))) :
    ((fun r => (r.1, n, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> q.serve (below Λ N C) w) >>= κ).Below
      (((fun r => (r.1, n, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> q'.serve (below Λ N C) w) >>= fun r => pure (r.1, r.2)) >>= κ') := by
  subst e e'
  simp only [serve_map, Functor.map_map, bind_pure_comp]
  exact below_maps (Only.serve (ok := fun _ => True) u (fun _ _ _ => asks_all _) w) fun r => h r.1 r.2
theorem last_below {Q : Type} {R : Q → Type} (p : Prog Oracle Oracle.Ans Prop) (r : (z : Oracle) → Prog Q R z.Ans) (a b : Prop) (t) :
    ((a ∧ ·) <$> p.via r).Below ((a ∧ ·) <$> (Prod.fst <$> (((b ∨ ·) <$> p).via Routing.alone.route).serve (keeps Routing.alone.ν) t).via r) := by
  simp only [alone_run, Functor.map_map, via_map (h := r)]
  exact Prog.Below.map _ fun b h => ⟨h.1, .inr h.2⟩
theorem maps {β γ γ' γ'' γ''' : Type} (p : Prog Oracle Oracle.Ans β) (a : β → γ) (b : γ → γ') (c : γ' → γ'') (d : γ'' → γ''') :
    d <$> onOracles Λ (c <$> b <$> a <$> p) = (fun x => d (c (b (a x)))) <$> onOracles Λ p := by
  simp only [onOracles, via_map, Functor.map_map]
theorem entries_any (κ κ' g x r) : Tamper.Release.entries F T N Tamper.Release.Answered κ g x r =
    Tamper.Release.entries F T N Tamper.Release.Answered κ' g x r := by
  unfold Tamper.Release.entries; rfl
theorem contains : Keygen.Joins.Control.Contains := fun E F Λ T N C loads A => by
  refine Prog.Below.pr ?_ _
  show ((A ()).serve _ _ >>= _).Below (((A ()).via _).serve _ _ >>= _)
  refine Eq.mpr (congrArg (fun q => Prog.Below _ (q >>= _)) (serve_via ..)) ?_
  refine Along.serve (I := Holds) ?_ _ ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨fun m => absurd m (notMem_empty _), fun c => absurd (show 21 = 32 from c) (by decide)⟩, fun _ _ => rfl⟩ ?_
  swap
  · rintro a ⟨n, ⟨s, g, l⟩, w⟩ ⟨_, ⟨_, f, ⟨u, _⟩, t⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩
    exact last_below (Release.goal F T N l a g) _ _ _ t
  rintro x ⟨n, ⟨s, g, l⟩, w⟩ ⟨_, ⟨_, f, ⟨⟨U, r, sp⟩, _⟩, t⟩, _⟩ κ κ' ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, placed, stored, early⟩ next
  have same {ρ} := next ρ (n, (s, g, l), w) (n, (s, f, ((U, r, sp), g, l), t), w) ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨_, x⟩) | z | x | ⟨i, o⟩) | σ
  · refine served (p := .ask (.inl (.inl z)) .ret) (asks_all _) (f := fun a => (a, s, g, l)) (if_pos trivial) rfl fun a w _ => ?_
    exact next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
  · by_cases c : (s i).round = 32
    · refine served (p := onOracles Λ ((model F T N).answer (.step i run x) g)) (asks_all _) (if_pos c)
        (f' := fun a => (a.1, s, f, ((U, r, sp), a.2, Whole.entries T N F g (.step i run x) a.1 ++ l), t)) ?_
        fun a w _ => next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
      refine (congrArg (fun q => _ <$> onOracles Λ (_ <$> q)) ((alone_run ..).trans (congrArg _ (if_pos ((stored i).2 c))))).trans ?_
      refine (maps ..).trans (congrArg (· <$> _) (funext fun a => ?_))
      exact congrArg (fun y => (a.1, s, f, ((U, r, sp), a.2, y ++ l), t)) (entries_any (carrying 0) ..)
    · refine served (p := pure ()) trivial (P := fun _ => True) (f := fun _ => (none, s, g, l)) (if_neg c)
        (f' := fun _ => (none, s, f, ((U, r, sp), g, l), t)) ?_ fun _ w _ => next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
      exact congrArg (fun q => _ <$> onOracles Λ (_ <$> q)) ((alone_run ..).trans (congrArg _ (if_neg (mt (stored i).1 c))))
  · refine Eq.mpr (congrArg (fun q => Prog.Below (_ <$> (_ <$> Prog.serve _ q w) >>= κ) _) (if_neg not_false)) same
  · exact x.elim
  · exact Prog.Below.right (call _) fun _ => same
  · exact served (p := prim (.G x)) (asks_all _) rfl rfl fun a w _ => next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
  · by_cases c : i ∉ honest N C
    · exact served (p := pure ()) trivial (P := fun _ => True) (f := fun _ => (none, s, g, l)) (if_pos c)
        (f' := fun _ => (none, s, f, ((U, r, sp), g, l), t)) (if_pos c) fun _ w _ => next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, stored, early⟩
    refine served (step_facts (s i) o) (if_neg c) (if_neg c) ?_
    rintro ⟨m, k, b⟩ w ⟨me, kept, none, low⟩
    have seats (j) : (update s i b j).me = j ∧ (n = false → (update s i b j).round = 21) := by
      rcases eq_or_ne j i with rfl | e
      · rw [update_self]; exact ⟨me.trans (placed j), fun c => low (early c j)⟩
      · rw [update_of_ne e]; exact ⟨placed j, fun c => early c j⟩
    rcases k with _ | p
    · refine next _ _ _ ⟨rfl, rfl, rfl, rfl, fun j => (seats j).1, fun j => (stored j).trans ?_, fun c j => (seats j).2 c⟩
      show _ ↔ (update s i b j).round = 32
      rcases eq_or_ne j i with rfl | e
      · rw [update_self]; exact (none rfl).symm
      · rw [update_of_ne e]
    obtain ⟨id, last⟩ := kept p rfl
    obtain rfl : p.id = i := id.trans (placed i)
    refine next _ _ _ ⟨rfl, rfl, rfl, rfl, fun j => (seats j).1, fun j => mem_insert.trans ?_, fun c j => (seats j).2 c⟩
    show _ ↔ (update s p.id b j).round = 32
    rcases eq_or_ne j p.id with rfl | e
    · rw [update_self]; exact iff_of_true (.inl rfl) last
    · rw [update_of_ne e, or_iff_right e]; exact stored j
  · cases n
    · refine Prog.Below.right (sample Whole.Drawn.law) fun d => next _ _ _ ⟨rfl, rfl, rfl, rfl, placed, fun j => (stored j).trans ?_, nofun⟩
      exact iff_of_false (by rw [early rfl j]; decide) nofun
    · exact same
end Graupel.Keygen.Links.Joins.Control
