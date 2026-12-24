import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Joined.Game.Blind

/-! # Calls of the hash and moves of the game below -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open MoulinCores (coupled_maps coupled_binds)
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g g' : Fns J C} {ε : ℝ}
namespace Moving

/-- A move of the holders that is passed on. -/
theorem moved (keeps : KeepsMove) {β : Type} (fine : X.Fine C U.1 ε) (k : Linked g g') (x : X.Move) (hx : ¬ Ledger.Gone x)
    (hm : ∀ y m n, x = .name y m n → Residues m ∧ ∀ i, y = some (.attempt i) → m.slot = J.R.slotOf i) (f : x.Reply → β) {O L L' b u N s}
    (h : Tied U w key g' ((wiped s, u.1.records, O), L, b, ()) ((u, O), L', b, N, s, ())) :
    Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied U w key g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (r.1, r.2.1, r.2.2, O)) <$>
        port ((fun r => (f r.1, r.2, u.1.records)) <$> inside U w.1 w.2 Q key (.inr (.inl x)) (wiped s))) (L, b, ()))
      (lawWith (tower (own (V := Extra.Val)) (inner U w Q key g')) ((fun r => (r.1, ({ r.2.1.1 with records := r.2.2 }, r.2.1.2), O)) <$>
        port ((fun r => (f r.1, r.2, u.1.records)) <$> (fun r => (r, followed u (.inl x) r)) <$> play (.inl x))) (L', b, N, s, ())) := by
  rw [lawWith_map, lawWith_map, tower_port, tower_port, lawWith_map, lawWith_map, lawWith_map, law_byFun,
    blind p X J C U w Q key g g' (.inl x) s k (by rintro _ ⟨⟩; exact hx), inner_play]
  simp only [PMF.map_comp]
  refine coupled_maps _ fun r hr => ⟨rfl, ?_⟩
  obtain ⟨a, c, d⟩ := keeps p X J C U w Q ε key (mid g') x s _ fine h.kept hm r hr
  exact ⟨rfl, rfl, rfl, h.said, rfl, d u h.tracks, a, h.books.grow (List.Subset.refl _) c⟩
/-- A step of a run, with the records after it. -/
theorem turn (keeps : KeepsTurn) (fine : X.Fine C U.1 ε) (k : Linked g g') (x : J.R.Turn C) {O L L' b u N s}
    (h : Tied U w key g' ((wiped s, u.1.records, O), L, b, ()) ((u, O), L', b, N, s, ())) :
    Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied U w key g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (r.1, r.2.1, r.2.2, O)) <$> port (moving (truePorts w.1 w.2 key (wiped s)) (boardOf (wiped s) u.1.records)
        (fun x => inside U w.1 w.2 Q key (.inr x) (wiped s)) (wiped s) (.inr x))) (L, b, ()))
      (lawWith (tower (own (V := Extra.Val)) (inner U w Q key g')) ((fun r => (r.1, ({ r.2.1.1 with records := r.2.2 }, r.2.1.2), O)) <$>
        port (moving (falsePorts u.1) u.1 (fun x => (fun r => (r, followed u x r)) <$> play x) u (.inr x))) (L', b, N, s, ())) := by
  obtain ⟨all, start⟩ := keeps p X J C U w Q ε key (mid g') s _ fine h.kept
  rw [lawWith_map, lawWith_map, tower_port, tower_port, Knit.moving, Knit.moving, lawWith_seq, lawWith_seq, lawWith_map, law_byFun,
    blind p X J C U w Q key g g' (.inr x) s k nofun, inner_play]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine coupled_binds _ fun r hr => ?_
  obtain ⟨a, c, d⟩ := all x r hr
  simp only [comp_apply]
  rw [lawWith_seq, lawWith_seq, law_recorded (c := (mid g').links) _ x r.1 (fun _ _ _ => true_chain k _ _ ()) fun _ _ _ _ _ => true_chain k _ _ (),
    law_recorded (c := (mid g').links) _ x r.1 (fun _ _ _ => false_chain U w Q key g' N r.2 u.1 nofun) fun j i y e ne => false_chain U w Q key g' N r.2 u.1 ?_]
  · simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, h.said, rfl, d u h.tracks, a, h.books.grow (List.Subset.refl _) c⟩
  · rintro _ _ ⟨⟩
    subst e
    exact start j i y r hr fun z => ne (heq_of_eq z)
end Moving
open Moving

theorem onMove_of (move : KeepsMove) (step : KeepsTurn) : OnMove := by
  rintro p X J _ _ C U w Q ε key g g' x fine ok k hx ⟨⟨s₀, K, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : K = u.1.records := h.records
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rcases hx with ⟨z, rfl⟩ | ⟨x | x, rfl⟩
  · simp only [left, right, under, Knit.host, Knit.feigned]
    rw [tower_port_map _ _ _ _ _ (lawWith_call (byFun g) (.inl (.inl (.inl (.inl (.inl z))))) ()), tower_port_map _ _ _ _ _ (inner_hash U w Q key g' N s z),
      PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨k.base _ (by rintro ⟨l, e | e⟩ <;> cases e), h⟩)
  swap
  · exact Coupled.map ((turn step fine k x h).mono (fun _ _ e => .inr e) le_rfl le_rfl)
  by_cases e : ∃ y m n, x = .name y m n
  · obtain ⟨y, m, n, rfl⟩ := e
    refine Coupled.map ((moved move fine k (Ledger.trimmed (.name y (placed J y m) n)) id ?_ (fun _ => some ()) h).mono (fun _ _ e => .inr e) le_rfl le_rfl)
    rintro _ _ _ ⟨⟩
    exact ⟨⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, by rintro _ rfl; rfl⟩
  have e' : ∀ y m n, x ≠ .name y m n := fun y m n c => e ⟨y, m, n, c⟩
  have same {Z σ : Type} {V : Z → Type} (E : Ports J C Z V) (B : J.Board) (f : (x : X.Move ⊕ J.R.Turn C) → Prog Z V (Course.Calls.Reply (.inr x) × σ)) (s : σ) :
      moving E B f s (.inl x) = if Ledger.Gone x then pure (none, s, B.records) else (fun r => (some r.1, r.2, B.records)) <$> f (.inl x) := by
    cases x <;> first | rfl | exact (e' _ _ _ rfl).elim
  simp only [left, right, under, Knit.host, Knit.feigned, same]
  by_cases hx : Ledger.Gone x
  · simp only [if_pos hx]
    rw [tower_port_map (t' := ()) _ _ _ _ _ (lawWith_pure ..), tower_port_map _ _ _ _ _ (lawWith_pure ..), PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  · simp only [if_neg hx]
    exact Coupled.map ((moved move fine k x hx (fun y m n c => (e' y m n c).elim) some h).mono (fun _ _ e => .inr e) le_rfl le_rfl)

end RobustTables.Knitting
