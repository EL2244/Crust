import RobustTables.Proof.Ahead.Feigned.Plan
import RobustTables.Proof.Ahead.Keeps.Step

/-! # Each move of the caller keeps the invariant -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy Sound)
open Keeps (ends_then ends_map ends_ite ends_elim ends_step ends_booked taken)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}

variable (C C' key g) in
/-- The part of the invariant on the record after the message, against the names `N`. -/
structure Rest (N : Option Item → Option (Named X.R)) (W : X.Held) (V : Vault p) : Prop where
  sound : Sound C C' key (basesOf g) (latesOf g) W V
  named : ∀ k m, W.desk.named k = some m → N k = some m
  keyed : W.desk.book.key = none ∨ W.desk.book.key = some key.pub
  bare : W.desk.book.key = none → W.desk.book.made = ∅
variable {N : Option Item → Option (Named X.R)} {W W' : X.Held} {V V' : Vault p}
theorem Rest.went (i : Rest C C' key g N W V) {take} (w : Keeps.Went key take W.desk V W'.desk V') (s : Sound C C' key (basesOf g) (latesOf g) W' V')
    (n : ∀ k m, W'.desk.named k = some m → N k = some m) : Rest C C' key g N W' V' := by
  refine ⟨s, n, ?_, fun e => ?_⟩
  · rcases w.pub with e | e
    exacts [e ▸ i.keyed, .inr e]
  · have : W.desk.book.key = none := by_contra fun c => c ((w.keyed c).symm.trans e)
    exact (w.bare this).trans (i.bare this)
/-- A move after the message that takes no item. -/
theorem rest_step (i : Rest C C' key g N W V) {x : X.Step} (n : taken x = none) {t u}
    (e : u ∈ (lawWith (rearBy h (basesOf g) (latesOf g)) (step C C' Q key x (W, V)) t).support) : Rest C C' key g N u.1.2.1 u.1.2.2 := by
  have w := (ends_step C Q key C' x W V).law _ t u e
  exact i.went w (Pairs.step_keeps i.sound x e).1 fun k m c => i.named k m (w.still n ▸ c)
/-- The names that the desk holds after an item is taken. -/
theorem ends_hold (j y named) : Ends (fun r => ∀ k m, r.2.1.desk.named k = some m → W.desk.named k = some m ∨ (k = none ∨ k = some y) ∧ m = named k)
    (step C C' Q key (.call (.hold j y) named) (W, V)) := by
  refine ends_ite (fun _ => ends_then fun r => ?_) fun _ _ _ => .inl
  intro k m e
  simp only [Core.note, Desk.note] at e
  split_ifs at e with u
  · cases z : W.desk.named k with
    | none => exact .inr ⟨u.2, by simpa [z] using e.symm⟩
    | some v => exact .inl (by simpa [z] using e)
  · exact .inl e
theorem rest_hold (ok : X.Ok ε) {F : X.Front} (b : Base C F W) (i : Rest C C' key g F.names W V) {j y} (m : F.MayHold j y) {t u}
    (e : u ∈ (lawWith (rearBy h (basesOf g) (latesOf g)) (step C C' Q key (.call (.hold j y) F.at') (W, V)) t).support) :
    Rest C C' key g F.names u.1.2.1 u.1.2.2 := by
  refine i.went ((ends_step C Q key C' _ W V).law _ t u e) (Pairs.step_keeps i.sound _ e).1 fun k v c => ?_
  rcases (ends_hold j y F.at').law _ t u e k v c with d | ⟨d, w⟩
  · exact i.named k v d
  have busy : Busy (F.stage j (X.batch y)) := by
    cases y with
    | attempt a => exact .inr (.inr m.1)
    | _ => exact .inr m
  obtain ⟨-, n₀, n₁⟩ := b.locked j _ busy
  have : F.names k ≠ none := by
    rcases d with rfl | rfl
    exacts [n₀, n₁ y (((ok.items _).2 y).2 rfl)]
  obtain ⟨v', z⟩ := Option.ne_none_iff_exists'.1 this
  simp [w, Front.at', z]
theorem rest_commit (i : Rest C C' key g N W V) {a split t u} (S)
    (e : u ∈ (lawWith (wireBy h (basesOf g)) (booked C Q key C' (.commit a split) (W.desk, V)) t).support) :
    Rest C C' key g N { W with desk := { W.desk with book := u.1.1.2, committed := S } } V := by
  have w := (ends_booked C C' Q key (.commit a split) W.desk V).law _ t u e
  refine ⟨(Pairs.commit_keeps i.sound S e).1, i.named, ?_, fun c => ?_⟩
  · rcases w.pub with c | c
    exacts [c ▸ i.keyed, .inr c]
  · have : W.desk.book.key = none := by_contra fun z => z ((w.keyed z).symm.trans c)
    exact (w.bare this).trans (i.bare this)

theorem rest_move (ok : X.Ok ε) (x : X.Move) (s : St X τ) (b : Base C s.1.front s.2.1) (i : Rest C C' key g s.1.front.names s.2.1 s.2.2.1) :
    ∀ r ∈ (ev C ν g (host C C' Q h .late key x s)).support, Rest C C' key g s.1.front.names r.2.2.1 r.2.2.2.1 := by
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask | keys => exact ends_ev (ends_map fun _ => i)
  | shown | name | spoil | ready | pass | dismiss => exact ends_ev (q := pure _) i
  | lock => exact ends_ev (ends_ite (fun _ => ends_then fun _ => ends_then fun _ => i) fun _ => i)
  | audit => exact ends_ev (ends_ite (fun _ => ends_then fun _ => ends_then fun _ => ends_map fun _ => i) fun _ => i)
  | sums => exact ends_ev (ends_ite (fun _ => ends_then fun _ => ends_then fun _ => i) fun _ => i)
  | single => exact ends_ev (ends_ite (fun _ => ends_map fun _ => i) fun _ => i)
  | judge j c =>
    refine ends_ev (ends_ite (fun _ => ?_) fun _ => i)
    cases c
    exacts [ends_map fun _ => i, i]
  | hold j y =>
    simp only [host]
    split_ifs with c
    · intro r e
      rw [ev_map, ev_rear] at e
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
      exact rest_hold ok b i c hu
    · exact ends_ev (q := pure _) i
  | commit j a =>
    simp only [host]
    by_cases c : G.front.MayHold j (.attempt a) ∧ W.desk.Waits j a
    swap
    · rw [if_neg c]; exact ends_ev (q := pure _) i
    intro r e
    rw [if_pos c, ev_seq, ev_rear, Pairs.law_lift] at e
    obtain ⟨u, hu, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    have k := rest_commit i (insert (j, a) W.desk.committed) hu
    refine ends_ev (P := fun r => Rest C C' key g G.front.names r.2.2.1 r.2.2.2.1) ?_ r e
    exact ends_ite (fun _ => ends_ite (fun _ => ends_then fun _ => ends_map fun _ => k) fun _ => k) fun _ => i
  | late x =>
    by_cases c : taken x = none
    swap
    · cases x with
      | call x named => cases x <;> first | exact (c rfl).elim | exact ends_ev (q := pure _) i
      | _ => exact (c rfl).elim
    have a : host C C' Q h .late key (.late x) (G, W, V, t) =
        (fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key x (W, V)) t := by
      cases x with
      | call x named => cases x <;> first | rfl | cases c
      | _ => rfl
    intro r e
    rw [a, ev_map, ev_rear] at e
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    exact rest_step i c hu

theorem holds_of (k : Ahead.Keeps) : Holds := fun p X C C' Q ε ν key τ h F g x s i r e => by
  obtain ⟨b, w⟩ := ends_ev (k p X C C' Q ε τ h .late key x s F i.base) r e
  have z := rest_move (ν := ν) F.ok x s i.base ⟨i.sound, i.named, i.keyed, i.bare⟩ r e
  exact ⟨b, z.sound, fun y m c => w.names y m (z.named y m c), z.keyed, z.bare⟩

end RobustTables.Ahead.Feigned
