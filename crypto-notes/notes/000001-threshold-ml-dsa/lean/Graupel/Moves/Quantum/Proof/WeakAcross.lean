import Graupel.Moves.Quantum.Proof.WalkCountTop
import Graupel.Moves.Quantum.Proof.WalkEntries
import Graupel.Moves.Quantum.Proof.WalkUnread
import Graupel.Moves.Quantum.Proof.WeakLift
import Graupel.Moves.Quantum.Proof.WeakPlan
/-! # Under full tests the way there leads to the way back -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Common Adaptive.Tables Adaptive.Tables.Above Steady.Walk Steady.Walk.Entry
open Function hiding eval
open Adaptive.Tables.Box (Distinct hiddenCall symbols)
open Quantum (after plain_map plain_served)
open Quantum.Puncture renaming Asks → Reaches
open scoped ENNReal

/-! ## Trees under two hosts -/
section
variable {Q Q' G α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {S : Quantum.Regs}
theorem serve_after (g : (y : Q') → τ → Prog G RG (R' y × τ)) (fin : α → τ → Prog G RG β) (p : Prog Q' R' γ) (k : γ → Quantum.Tree S Q' R' α) (u) :
    (after p k).serve g fin u = after (p.serve g u) fun r => (k r.1).serve g fin r.2 := by
  induction p generalizing u with
  | ret => rfl
  | draw q f ih => exact congrArg (Quantum.Tree.draw q) (funext fun b => ih b u)
  | ask x f ih => exact (congrArg (after (g x u)) (funext fun r => ih r.1 r.2)).trans (Quantum.after_bind ..).symm
theorem serve_twice (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (y : Q') → τ → Prog G RG (R' y × τ)) (fin : α → σ → Prog Q' R' β)
    (out : β → τ → γ) (t : Quantum.Tree S Q R α) (s u) : (t.serve h fin s).serve g (fun b u => .ret (out b u)) u =
      t.serve (Law.nest h g) (fun a z => (fun r => out r.1 r.2) <$> (fin a z.1).serve g z.2) (s, u) := by
  induction t generalizing s u with
  | ret => exact (serve_after ..).trans (Quantum.Puncture.after_map ..).symm
  | draw q k ih => exact congrArg (Quantum.Tree.draw q) (funext fun b => ih b s u)
  | ask x k ih => simp only [Quantum.Tree.serve, serve_after, ih, Law.nest, Quantum.Puncture.after_map]
  | act m op k ih => exact congrArg (Quantum.Tree.act m op) (funext fun o => ih o s u)
  | layer l f k ih => simp only [Quantum.Tree.serve, ih, Law.serve_serve, Common.serve_map, Functor.map_map]
theorem asks_map {P : Q → Prop} (f : α → β) (p : Prog Q R α) : Reaches P (f <$> p) ↔ Reaches P p := by
  cases p
  iterate 2 exact iff_of_false (fun ⟨_, _, e, _⟩ => nomatch e) fun ⟨_, _, e, _⟩ => nomatch e
  exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩⟩
end
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) {n : L.Place → ℕ} (σ : Seeded kem) {S : Source}
  (rel : Bool) (B : QuantumAdversary F S)

/-! ## The stores between the players and the box -/
variable (n) in
/-- Tests count while capsules differ and no event in the ledger ends the comparison. -/
def middle (back : Bool) : Middle (box L σ n) (Beside.Ans (L := L) (kem := kem)) (Two (Hatch.Reply (L := L) (kem := kem)) Oracles.Ans) Bool
    ((box L σ n).Public × St kem n) ((Seat L → kem.EK) × (Seat L → Ring kem)) where
  T := ⟨B.S, B.start, fun i => after ((checked F S rel).first i.1) fun y => (B.tree y.1).serve (checked F S rel).host (checked F S rel).last y.2⟩
  o := Sum.elim Sum.isRight fun _ => true
  low x s := (fun r => (r.1, s.1, r.2)) <$> Walk.below F σ back s.1 x s.2
  pre := rings L kem
  init i k := (i, fresh (.first i.1 k.2))
  out b s := Won F true b s.2.2 ∨ ¬ Distinct s.1
  live s := Walk.Calm true s.2.2 ∧ Distinct s.1
  pointwise := by
    rintro ((_ | z) | z) s o
    · cases o
    · exact ⟨(s.2.1.v.peek (shelled s.1 s.2.1) z.1 z.2).via (widen σ n), Walk.Count.plain_widen (Walk.Count.one_reading ..).1, by
        simp only [Walk.below, booked, shells, via_map, Functor.map_map]⟩
    · exact ⟨call (Box.Call.other (Sum.inr z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  off x s o := by
    rcases x with (x | x) | x <;> simp only [Walk.below, booked, via_map, Functor.map_map] <;>
      refine all_leaves _ (fun _ => ?_) _
    exacts [fun c => o ⟨c.1.suffix (List.suffix_append ..), c.2⟩, o, o]
attribute [local irreducible] rings in
theorem middle_player (back) : (middle F n σ rel B back).player = prover F n σ S rel back B := by
  refine congrArg (Quantum.Attacker.mk B.S B.start) (funext fun i => Eq.trans ?_ (prover_tree F σ S back i rel B).symm)
  rw [bind_eq, Quantum.after_bind]
  refine congrArg _ (funext fun k => (tree_state (h' := Walk.below F σ back i) (e := (i, ·)) (fun _ _ => rfl) _ _ _).trans ((serve_after ..).trans ?_))
  exact congrArg _ (funext fun y => serve_twice _ _ _ (fun b (s : St kem n) => Won F true b s.2 ∨ ¬ Distinct i) ..)
variable {F} in
theorem middle_meets {q d h} (c : B.Caps (isOracle F) 1 q d h) (back) :
    (middle F n σ rel B back).T.Meets (fun _ => false) (Law.Plain (middle F n σ rel B back).o · 1) q d 0 :=
  ⟨c.1, fun _ => Quantum.caps_after_none fun _ => Quantum.caps_serve _ (c.2 _) (fun _ s u => plain_served (k := 1) (by
    rintro ((((z | z) | _ | _ | _) | _) | _) s o <;> try cases o
    exacts [⟨call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by rcases s with s | s <;> rfl⟩,
      ⟨call (Sum.inl (Sum.inr z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]) u s) _⟩
theorem middle_keeps (back) {I : (box L σ n).Public → List (Mark L kem.CT) → Prop} (a : ∀ i l l', l <:+ l' → I i l → I i l') (x s) (i : I s.1 s.2.2) :
    Leaves (fun r => I r.2.1 r.2.2.2) ((middle F n σ rel B back).low x s) := by
  rcases x with (x | x) | x <;> simp only [middle, Walk.below, booked, via_map, Functor.map_map] <;>
    refine all_leaves _ (fun _ => ?_) _
  exacts [a _ _ _ (List.suffix_append ..) i, i, i]

/-! ## The tables of the box beside those of the players -/
abbrev All (kem : Kem) (n : L.Place → ℕ) := Tab (Two (Beside.Ans (L := L) (kem := kem)) fun _ : Pt kem n => Key)
def near (e : All kem n) : Tab (Val kem n) | .inl s => e (.inl (.inl s)) | .inr p => e (.inr p)
def side (e : All kem n) : Tab Oracles.Ans := fun z => e (.inl (.inr z))
abbrev tabs (kem : Kem) (n : L.Place → ℕ) := ro (laws (laws (Spot.law (L := L) (CT := kem.CT)) Oracles.dist) fun _ : Pt kem n => unif Key)
theorem near_spot (e : All kem n) (s v) : (near (upd e (.inl (.inl s)) v), side (upd e (.inl (.inl s)) v)) = (upd (near e) (.inl s) v, side e) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => Entry.upd_ne (T := e) (by simp))
  by_cases i : y = .inl s
  · subst i; exact (Entry.upd_self (T := e)).trans (Eq.symm (Entry.upd_self (T := near e)))
  · refine Eq.trans ?_ (Entry.upd_ne i).symm
    cases y <;> exact Entry.upd_ne (T := e) (by simp_all)
theorem near_point (e : All kem n) (s v) : (near (upd e (.inr s) v), side (upd e (.inr s) v)) = (upd (near e) (.inr s) v, side e) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => Entry.upd_ne (T := e) (by simp))
  by_cases i : y = .inr s
  · subst i; exact (Entry.upd_self (T := e)).trans (Eq.symm (Entry.upd_self (T := near e)))
  · refine Eq.trans ?_ (Entry.upd_ne i).symm
    cases y <;> exact Entry.upd_ne (T := e) (by simp_all)
theorem near_side (e : All kem n) (x v) : (near (upd e (.inl (.inr x)) v), side (upd e (.inl (.inr x)) v)) = (near e, upd (side e) x v) := by
  refine Prod.ext (funext fun y => by cases y <;> exact Entry.upd_ne (T := e) (by simp)) (funext fun y => ?_)
  by_cases i : y = x
  exacts [by subst i; exact (Entry.upd_self (T := e)).trans (Entry.upd_self (T := side e)).symm, (Entry.upd_ne (T := e) (by simpa using i)).trans (Entry.upd_ne (T := side e) i).symm]
theorem frame (p : Boxed σ n α) (u) (e : All kem n) :
    (lawWith (tabs kem n) ((p.via (widen σ n)).serve (Adaptive.Tables.plain Box.State.entry Beside.Ans) u) e).map
      (fun r => ((r.1.1, r.1.2, near r.2), side r.2)) = (lawWith (world n σ) p (u, near e)).map (·, side e) := by
  have spot (s) (e : All kem n) : (tabs kem n (.inl (.inl s)) e).map (fun r => ((r.1, near r.2), side r.2)) =
      (ro (law kem n) (.inl s) (near e)).map (·, side e) := by
    unfold tabs
    rcases h : e (.inl (.inl s)) with _ | v
    · rw [ro_none _ h, ro_none (z := Sum.inl s) (T := near e) _ h, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (fun y => ((v, y.1), y.2)) (near_spot e s v))
    · rw [ro_some _ h, ro_some (z := Sum.inl s) (T := near e) _ h, PMF.pure_map, PMF.pure_map]
  have point (s) (e : All kem n) : (tabs kem n (.inr s) e).map (fun r => ((r.1, near r.2), side r.2)) =
      (ro (law kem n) (.inr s) (near e)).map (·, side e) := by
    unfold tabs
    rcases h : e (.inr s) with _ | v
    · rw [ro_none _ h, ro_none (z := Sum.inr s) (T := near e) _ h, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (fun y => ((v, y.1), y.2)) (near_point e s v))
    · rw [ro_some _ h, ro_some (z := Sum.inr s) (T := near e) _ h, PMF.pure_map, PMF.pure_map]
  have one (c u) (e : All kem n) : (lawWith (tabs kem n) ((widen σ n c).serve (Adaptive.Tables.plain Box.State.entry Beside.Ans) u) e).map
      (fun r => ((r.1.1, r.1.2, near r.2), side r.2)) = (world n σ c (u, near e)).map (·, side e) := by
    refine ext_mean fun φ => ?_
    rw [world, Common.under, mean_map, mean_map, mean_map]
    cases c <;> simp only [widen, Prog.serve, Box.host]
    case hash p x =>
      split
      · have := congrArg (mean · fun r => φ ((some r.1.1, u, r.1.2), r.2)) (point (u.entry p x) e)
        simpa only [mean_map, lawWith, Prog.bind, mean_bind, mean_pure] using this
      · exact (mean_pure ..).trans (Eq.symm (mean_pure ..))
    case «open» b c => cases Box.pickOne fun e => (box L σ n).dest e = b ∧ u.pub.2 e = c <;> exact (mean_pure ..).trans (Eq.symm (mean_pure ..))
    case other z =>
      have := congrArg (mean · fun r => φ ((r.1.1, u, r.1.2), r.2)) (spot z e)
      rw [mean_map, mean_map] at this
      rw [← bind_eq, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_map, lawWith_call, lawWith_call]
      exact (congrArg _ (funext fun _ => mean_pure ..)).trans this
    all_goals exact (mean_pure ..).trans (Eq.symm (mean_pure ..))
  induction p generalizing u e with
  | ret => exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  | draw q k ih => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun b => ih b u e)).trans (PMF.map_bind ..).symm)
  | ask c k ih =>
    rw [Prog.ask_eq, via_bind, via_call, serve_seq, lawWith_seq, lawWith_call_seq, PMF.map_bind, PMF.map_bind]
    simp only [ih]
    have := congrArg (PMF.bind · fun y => (lawWith (world n σ) (k y.1.1) y.1.2).map (·, y.2)) (one c u e)
    rwa [PMF.bind_map, PMF.bind_map] at this
theorem framed {p p' : Boxed σ n α} {u u'} {e e' : All kem n} {X} (c : Coupled X 1 0 (lawWith (world n σ) p (u, near e)) (lawWith (world n σ) p' (u', near e')))
    (a : side e = side e') : Coupled (fun r r' => X (r.1.1, r.1.2, near r.2) (r'.1.1, r'.1.2, near r'.2) ∧ side r.2 = side r'.2) 1 0
      (lawWith (tabs kem n) ((p.via (widen σ n)).serve (Adaptive.Tables.plain Box.State.entry Beside.Ans) u) e)
      (lawWith (tabs kem n) ((p'.via (widen σ n)).serve (Adaptive.Tables.plain Box.State.entry Beside.Ans) u') e') := by
  have := Coupled.map (f := (·, side e)) (g := (·, side e')) (Rel := fun r r' => X r.1 r'.1 ∧ r.2 = r'.2) (c.mono (fun _ _ x => ⟨x, a⟩) le_rfl le_rfl)
  rw [← frame, ← frame] at this
  exact this.of_map

/-! ## The tests agree -/
variable {σ} {u : (box L σ n).State} {z : (box L σ n).Coins} {t : Shell kem n} {l : List (Mark L kem.CT)}
theorem asks_widen (p : Boxed σ n α) : Reaches (hiddenCall u) (p.via (widen σ n)) ↔ Reaches (hiddenCall u) p := by
  rcases p with _ | _ | ⟨c, k⟩
  iterate 2 exact iff_of_false (fun ⟨_, _, e, _⟩ => nomatch e) fun ⟨_, _, e, _⟩ => nomatch e
  cases c <;> exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact ⟨_, _, rfl, h⟩⟩
theorem asks_peek (d : Distinct (shown σ z)) (b : Book u z t l) (v : Vault L kem) (k x) :
    Reaches (hiddenCall u) (v.peek (shelled (shown σ z) (Entry.bare t)) k x) ↔ Reaches (hiddenCall u) (v.peek (shelled (shown σ z) t) k x) := by
  have one (x) : Reaches (hiddenCall u) (plain (shown σ z) (Entry.bare t) k x) ↔ Reaches (hiddenCall u) (plain (shown σ z) t k x) := by
    change Reaches _ (hash (.str k) x) ↔ _
    unfold Steady.plain
    cases o : t.noted.find? fun y => y.2 = x ∧ ∃ c ∈ t.coins y.1, (kem.encaps ((shown σ z).1 y.1.1) c).2 = k with
    | none => rfl
    | some y =>
      have w := List.find?_some o
      simp only [decide_eq_true_eq] at w
      obtain ⟨rfl, c, i, -⟩ := w
      refine iff_of_false ?_ fun ⟨_, _, e, _, _, h⟩ => by cases e; exact h
      rintro ⟨_, _, e, -, e', h⟩
      cases e
      obtain ⟨h, _, _, m⟩ := h
      exact h (d _ _ (Option.some.inj ((b.noted _ _ (List.mem_of_find?_eq_some o)).1.symm.trans (b.pub ▸ m))) ▸ (b.coin _ c i).2)
  have pub : Reaches (hiddenCall u) ((shelled (shown σ z) (Entry.bare t)).pub k x) ↔ Reaches (hiddenCall u) ((shelled (shown σ z) t).pub k x) := by
    cases x <;> first | exact one (_, _, _, _, _) | rfl
  rw [peek_eq, peek_eq]
  rcases v.shown k x with _ | h
  · exact pub
  by_cases o : Early h
  · simp only [Walk.reading, shelled, Option.elim, if_pos o, Entry.bare]
  · simp only [Walk.reading, shelled, Option.elim, if_neg o]; exact pub

/-! ## The two runs -/
variable (σ z) in
/-- The states of the two runs while tests count. -/
def Tied (s s' : (((box L σ n).Public × St kem n) × (box L σ n).State × Prop) × All kem n) : Prop := ∃ t l u f f' e e',
  s = (((shown σ z, Entry.bare t, l), u, f), e) ∧ s' = (((shown σ z, t, l), u, f'), e') ∧ ¬ f ∧ ¬ f' ∧ Walk.Calm true l ∧
    Inv u (near e) (near e') z t l ∧ side e = side e'
theorem across_value {q d h} (c : B.Caps (isOracle F) 1 q d h) (z : (box L σ n).Coins) (k) : let m := middle F n σ rel B
    (m false).value (laws Spot.law Oracles.dist) (m false).blind (m false).hit 0 (fun b f => ind (Middle.Clean (.done (b, f))))
      (ind (Middle.Clean (.found false))) (ind (Middle.Clean (.found true))) z k ≤
    (m true).value (laws Spot.law Oracles.dist) (m true).blind (m true).hit 0 (fun b f => ind (Middle.Loose (.done (b, f))))
      (ind (Middle.Loose (.found false))) (ind (Middle.Loose (.found true))) z k := by
  intro m
  have high (t : Quantum.Tree B.S _ _ Bool) (ψ s) (i : s.1.2.2 ∨ ¬ Distinct s.1.1.1 ∨ Gained F true s.1.1.2.2) :
      worth (Common.under (tabs kem n) ((m true).host (m true).blind)) (fun s => (m true).hit s.1) 0
        (fun b s => ind (Middle.Loose (.done ((m true).out b s.1.1, s.1.2.2)))) (ind (Middle.Loose (.found false))) (ind (Middle.Loose (.found true))) t ψ s = 1 := by
    refine settled (I := fun s => s.1.2.2 ∨ ¬ Distinct s.1.1.1 ∨ Gained F true s.1.1.2.2) (fun x s i r j => i.imp (stays_raised _ _ _ x s · r j)
      ((m true).keeps (I := fun s => ¬ Distinct s.1 ∨ Gained F true s.2.2) (middle_keeps F σ rel B true (I := fun i l => ¬ Distinct i ∨ Gained F true l) fun _ _ _ a => .imp_right (·.mono a)) _ x s · r j))
      (fun s x i a => i.elim a.2.2.1 fun i => i.elim (· a.1.2) fun ⟨e, l, i, j⟩ => a.1.1 ⟨e, l, i, j.1⟩)
      (fun b s i => ind_pos ⟨_, rfl, i.symm.imp_left (·.symm.imp_left (·.won))⟩) t ψ s i
  by_cases d : Distinct (shown σ z)
  swap; · exact (worth_le_one (fun _ _ => ind_le_one _) (ind_le_one _) (ind_le_one _) ..).trans (high _ _ _ (.inr (.inl d))).ge
  have tests (s s') (r : Tied σ z s s') (x) : (m false).hit s.1 x ↔ (m true).hit s'.1 x := by
    obtain ⟨t, l, u, f, f', e, e', rfl, rfl, a, a', -, i, -⟩ := r
    refine and_congr_right fun _ => and_congr_right fun o => and_congr (iff_of_true a a') ?_
    rcases x with (_ | x) | x
    · cases o
    · simp only [m, middle, Walk.below, booked, shells, asks_map, asks_widen]
      exact asks_peek d i.1 ..
    · exact iff_of_false (fun ⟨_, _, e, _, _, h⟩ => by cases e; exact h) fun ⟨_, _, e, _, _, h⟩ => by cases e; exact h
  have looks (x s s') (o : (m false).o x) (r : Tied σ z s s') : Coupled (fun r r' => r.1 = r'.1 ∧ Tied σ z r.2 r'.2) 1 0
      (Common.under (tabs kem n) ((m false).host (m false).blind) x s) (Common.under (tabs kem n) ((m true).host (m true).blind) x s') := by
    obtain ⟨t, l, u, f, f', e, e', rfl, rfl, a, a', j, i, w⟩ := r
    have b (back f) (a : ¬ f) (t) : (m back).blind ((shown σ z, t, l), u, f) = Adaptive.Tables.plain Box.State.entry Beside.Ans := if_pos ⟨⟨j, d⟩, a⟩
    simp only [Common.under, raised, if_pos o, if_pos (show (m true).o x from o), b _ _ a, b _ _ a', lawWith_map, PMF.map_comp]
    refine .map ?_
    rcases x with (_ | x) | x
    · cases o
    · simp only [m, middle, Walk.below, booked, shells, via_map, Functor.map_map, id_map']
      exact (framed σ (both_reading d i.1 t.v x.1 x.2 _ _ _ i.2) w).mono (fun _ _ r => ⟨r.1.1, t, l, u, f, f', _, _, rfl, rfl, a, a', j, ⟨i.1, r.1.2.2.2⟩, r.2⟩) le_rfl le_rfl
    · have one (back t) (e : All kem n) : lawWith (tabs kem n) ((Prod.fst <$> (m back).low (.inr x) (shown σ z, t, l)).serve
          (Adaptive.Tables.plain Box.State.entry Beside.Ans) u) e = (tabs kem n (.inl (.inr x)) e).map fun r => ((r.1, u), r.2) := rfl
      erw [one, one]
      refine .map ((ro_both (z := Sum.inl (Sum.inr x)) (z' := Sum.inl (Sum.inr x)) (H := e) (H' := e') id (PMF.map_id _) ((congrFun w x).trans Option.map_id'.symm)).mono ?_ le_rfl le_rfl)
      rintro ⟨y, _⟩ ⟨_, _⟩ ⟨r₁, r₂, r₃⟩
      dsimp only [id] at r₁ r₂ r₃
      subst r₁ r₂ r₃
      have b := Prod.ext_iff.1 (near_side e x y); have b' := Prod.ext_iff.1 (near_side e' x y)
      exact ⟨rfl, t, l, u, f, f', _, _, rfl, rfl, a, a', j, (congrArg₂ (Inv u · · z t l) b.1 b'.1).mpr i,
        b.2.trans ((congrArg (upd · x y) w).trans b'.2.symm)⟩
  refine worth_le (Rel := Tied σ z) (Low := fun s => s.1.2.2 ∨ Distinct s.1.1.1 ∧ Lost F true s.1.1.2.2 ∧ ¬ Walk.Calm true s.1.1.2.2)
    (fun _ _ => ind_le_one _) (ind_le_one _) (ind_le_one _) (fun t ψ s i => ?_) high ?_ (by simp [Middle.Clean]) ?_
    (fun s s' r => .inr fun x _ => tests s s' r x) looks ((middle_meets σ rel B c false).2 _) _ ?_
  · refine settled (I := fun s => s.1.2.2 ∨ Distinct s.1.1.1 ∧ Lost F true s.1.1.2.2 ∧ ¬ Walk.Calm true s.1.1.2.2)
      (fun x s i r j => i.imp (stays_raised _ _ _ x s · r j) ((m false).keeps (I := fun s => Distinct s.1 ∧ Lost F true s.2.2 ∧ ¬ Walk.Calm true s.2.2)
        (middle_keeps F σ rel B false (I := fun i l => Distinct i ∧ Lost F true l ∧ ¬ Walk.Calm true l) fun _ _ _ a => .imp_right (.imp (·.mono a) (mt (·.suffix a)))) _ x s · r j))
      (fun s x i a => i.elim a.2.2.1 fun i => i.2.2 a.1.1) (fun b s i => ind_neg ?_) t ψ s i
    rintro ⟨_, ⟨⟩, w, f⟩
    exact i.elim f fun i => w.elim i.2.1.lost (· i.1)
  · rintro b _ _ ⟨t, l, u, f, f', e, e', rfl, rfl, -⟩
    exact ind_mono fun ⟨_, e, w⟩ => ⟨_, rfl, .inl (by cases e; exact w.1)⟩
  · intro x s s' r
    by_cases a : (m false).hit s.1 x
    · exact .inl ⟨a, .inl (by simp [Middle.Clean])⟩
    refine .inr (.inr ⟨a, mt (tests s s' r x).2 a, ?_⟩)
    by_cases o : (m false).o x
    · exact (looks x s s' o r).mono (fun _ _ => .inl) le_rfl le_rfl
    obtain ⟨t, l, u, f, f', e, e', rfl, rfl, -, -, -, i, w⟩ := r
    rcases x with (x | _) | _ <;> try exact absurd rfl o
    have b := framed σ (door_done F d i x) w
    rw [← unflag (hit := hiddenCall) _ (u, f), ← unflag (hit := hiddenCall) _ (u, f'), lawWith_map, lawWith_map] at b
    simp only [Common.under, raised, if_neg o, if_neg (show ¬ (m true).o (.inl (.inl x)) from o)]
    simp only [Law.nest, m, middle, Walk.below, booked, via_map, Common.serve_map, lawWith_map, PMF.map_comp]
    refine .map (b.of_map.mono ?_ le_rfl le_rfl)
    rintro ⟨⟨⟨_, _⟩, _, g⟩, _⟩ ⟨⟨⟨y, t'⟩, u', g'⟩, _⟩ ⟨⟨⟨⟩, ⟨⟩, j⟩, w⟩
    by_cases a : g; · exact .inr (.inl (.inl a))
    by_cases a' : g'; · exact .inr (.inr (.inl a'))
    by_cases c : Walk.Calm true (ledger F l t.v t'.v x y)
    exacts [.inl ⟨rfl, t', _, _, g, g', _, _, rfl, rfl, a, a', c, j c, w⟩, .inr ((decided c).symm.imp (.inr ⟨d, ·, c⟩) (.inr <| .inr ·))]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, id, id, ever_nil, ⟨⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun⟩, fun _ _ => rfl, fun _ _ => rfl, nofun,
      fun _ _ _ => rfl, fun _ _ _ _ w => absurd rfl w, fun _ _ _ w => absurd rfl w⟩, rfl⟩
/-- **One walk on each way.** -/
theorem across : Across := fun S E L kem F B q d h M n u z cap σ rel s J X W s0 W0 => by
  intro A finds
  have t : Quantum.Tabled (around L kem) fun _ => true := (Quantum.Lifting.mixtures.1 _ _ _).2 _
  have c := middle_meets (n := n) σ rel B cap.1
  have e := middle_player F (n := n) σ rel B
  have a := (middle F n σ rel B false).there _ (c false) t s0 W0 (by rw [e]; exact finds false)
  have b := (middle F n σ rel B true).back _ (c true) t s0 W0 (by rw [e]; exact finds true)
  have mid := (ENNReal.ofReal_le_ofReal_iff (Quantum.Textbook.pr_nonneg ..)).1
    (((middle F n σ rel B false).outcome_eq _ (c false) (Middle.blind_points _) 0 _).trans_le (le_of_le_of_eq
      ((middle F n σ rel B false).total_mono (across_value F rel B cap.1)) ((middle F n σ rel B true).outcome_eq _ (c true) (Middle.blind_points _) 0 _).symm))
  have ends (back) := one_ends (Walk.counts S E L kem F B q d h M n u z cap σ rel back) t symbols id
  rw [e] at a b
  rw [(ends true).2.2] at b
  have p {back w V} : 0 ≤ wout symbols (around L kem) (A back) w V := Quantum.Textbook.pr_nonneg ..
  have p' {back} : 0 ≤ wcalls symbols (around L kem) (A back) 1 := Quantum.Textbook.pr_nonneg ..
  have x0 := reach_nonneg s0 J d X W
  have := root_add p (add_nonneg p p') (p' (back := false)) (y := 2 * Box.reach s J d X W) (by linarith)
    (a.trans ((add_le_add ((Real.sqrt_le_sqrt mid).trans b) le_rfl).trans_eq (by ring)))
  refine (Real.sqrt_le_sqrt (ends false).2.1).trans (this.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  rw [Fintype.sum_bool]
  linarith [(ends true).1]
end Graupel.Reshare.Moves.Steady.Weak
