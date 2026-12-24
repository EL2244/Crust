import Graupel.Turns.Crew.Proof.MasksExit
import Graupel.Turns.Crew.Proof.Pass.Base
/-! # Graupel by turns, the count at a pass: the keys of the masks stay hidden until all pieces were sent -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold Common.Hop Masks
open Graupel.Proof.Text (via_twice serve_then map_then then_map map_twice then_assoc)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type} (aim : Aim F Z (α × Noted))

def masked (A : Adversary F Z α) (ω : Start F Z) : Asking F Z C Bool :=
  (A ω.1).serve (keeping hostD) ((ω.2, ()), []) >>= fun r => verdictD aim (r.1, r.2.2) r.2.1.1.log
theorem masked_calls {A : Adversary F Z α} {qH : ℕ} (h : ∀ x, Law.Calls Move.isOracle (A x) qH) (ω) :
    Law.Calls Sealed.Call.counts ((masked (C := C) aim A ω).via down) qH := by
  have one : Law.Calls counts (masked (C := C) aim A ω) qH := by
    refine calls_le (m := 0) (Out.Mu.calls_serveBy (fun x u => Law.calls_map.2 ?_) (h _) _) (fun r => free_of (Only.map
      ((only_true _).via fun _ _ => free_call rfl))) le_rfl
    obtain ⟨⟨g, u⟩, l⟩ := u
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · refine Law.calls_map.2 (Law.calls_map.2 ?_)
      cases z <;> exact calls_one _
    · rw [hostD, hosting_step]
      refine free_of (Only.ite (Only.map ?_) trivial)
      cases input Z (g.state i : State E).secrets x
      exacts [trivial, (actD_free ..).map]
    · trivial
    · exact x.elim
  have := calls_via (k := 1) (c' := Sealed.Call.counts) (r := down) one fun
    | .inl c => calls_call _ (one_mul _).ge
    | .inr _ => Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  rwa [one_mul] at this
theorem entry (A : Adversary F Z α) : (tabled F Z C aim true).chance A ≤
    (Sealed.game (box F Z C) false false).chance fun ω => (masked aim A ω).via down := by
  rw [Sealed.game, chance_on, ← lazy_route]
  refine (chance_on ..).trans_le ?_
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  rw [Masks.fixed_route]
  refine (fixed_play ..).trans_le (le_of_le_of_eq ?_ (fixed_play ..).symm)
  rw [start_eq]
  refine avg_le_avg fun ω m => ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) ((fixed_replies (Masks.boxed g) (early g ω) (·.1 = ω) (fun c s e => ?_) _ _ rfl).trans
    (Masks.fixed_via (early g ω) (a := early' g ω) (fun | .inl _ => rfl | .inr _ => rfl) _))).symm
  swap
  · obtain ⟨s', u⟩ := host_early g ω c s.2
    exact ⟨(s.1, s'), by rw [fixed_map, e, u, PMF.pure_map], e⟩
  rw [masked]
  refine (fixed_run _ _ (judged F Z aim) ..).trans_le (le_of_le_of_eq ?_
    (fixed_run _ _ (fun a (c : (Conf F Z × Unit) × Noted) => verdictD aim (a, c.2) c.1.1.log) ..).symm)
  refine val_le_rel (fun c c' => (c.1.1.log = c'.1.1.log ∧ c.1.1.state = c'.1.1.state ∧ Steady ω C c.1.1.log c.1.1.state) ∧ c.2 = c'.2)
    (fun a c c' h => ?_) (keeping_le (fun _ _ h => by rw [h.2.1])
    (hosting_le F Z g (early' g ω) (fun w s _ s' _ => s = s' ∧ Steady ω C w s) (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl)
      (fun w s u s' u' z h => ?_) (fun w s u s' u' i r x h _ _ => ⟨h.1, fun j m => List.mem_cons_of_mem _ (h.2.1 j m), h.2.2⟩)
      fun w s u s' u' i r x y h ok _ => ?_)) _ _ _ ⟨⟨rfl, rfl, steady_start g _ ω m⟩, rfl⟩
  · rw [← h.1.1, ← h.2, judged, verdict, verdictD, fixed_map, fixed_map]
    refine (congrArg (fun p : PMF Prop => p.map (fun b => decide b) true) ?_).le
    exact (only_true _).fixed_eq fun _ _ => rfl
  · rw [fixed_map, fixed_map]
    exact below_of_eq (by cases z <;> rfl) fun _ _ => ⟨rfl, h⟩
  · obtain ⟨rfl, st⟩ := h
    have id : (s i).secrets.id = i := (st.2 i).1 ▸ (st.2 i).2
    rw [fixed_map, fixed_map]
    exact below_of_eq (act_early g (id.symm ▸ fun u => ok.1 (st.1 i u)) (id.symm ▸ (st.2 i).1) r y) fun b m =>
      ⟨rfl, rfl, st.step _ i (mem_fixed (Proof.Text.leaves_via (step_secrets (s i) r y) _) g b m)⟩
variable (C) in
def flipped (A : Adversary F Z α) : Prog Flip Flip.Ans Bool :=
  Masks.lift (opening F Z C oraCell) >>= fun ω => (masked (C := C) aim A ω).serve (hostF ω) [] >>= fun r => pure r.1
theorem leave (A : Adversary F Z α) : (Sealed.game (box F Z C) true true).chance (fun ω => (masked aim A ω).via down) ≤
    (lazy Cells.dist ((flipped C aim A).via plain) (fun _ => none) true).toReal := by
  rw [Sealed.game, chance_on, ← lazy_route]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  rw [Masks.fixed_route, flipped, Hop.via_bind, lift_plain, fixed_bind, bind_true]
  refine (fixed_play ..).trans_le ?_
  rw [start_eq]
  refine avg_le_avg fun ω _ => ?_
  rw [Hop.via_bind, Hop.via_serve, serve_via]
  refine (fixed_run _ _ (fun b _ => pure b) ..).trans_le (le_of_le_of_eq ?_ (fixed_run _ _ (fun b _ => pure b) ..).symm)
  refine val_le_rel (fun s t => s = (ω, t)) (fun a _ _ _ => le_of_eq (b := fixed g (pure a) true) rfl) (fun x s t G G' e le => ?_) _ _ _ rfl
  subst e
  rcases x with c | ⟨x, r⟩
  · rw [Masks.down, serve_call, hostF, lift_plain, Masks.fixed_route, fixed_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · exact (avg_pure ..).trans_le ((le _ _ _ rfl).trans_eq (avg_pure ..).symm)
theorem arrive (A : Adversary F Z α) : (lazy Cells.dist ((flipped C aim A).serve Masks.flip (fun _ => none) >>= fun r => pure r.1)
    (fun _ => none) true).toReal ≤ (late F Z C aim false).chance A := by
  refine le_of_le_of_eq ?_ (chance_on ..).symm
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  have only : Only Apart' (opening F Z C oraCell) := Only.map ((only_true _).via fun _ _ => only_call nofun)
  rw [flipped, serve_then, then_assoc, fixed_bind, bind_true, flip_still g only, avg_map]
  refine le_of_le_of_eq (avg_le_avg fun ω m => ?_) (fixed_play ..).symm
  let ora := fun z (_ : Party → State E) (v : Unit × List Piece × Flips) => (fun y => (y.1.1, y.1.2, y.2)) <$>
    ((·, v.1) <$> oraD (F := F) (Z := Z) (C := C) z).serve (both ω) v.2
  let act := fun r x s (_ : Party → State E) (v : Unit × List Piece × Flips) => (fun y => (y.1.1, y.1.2, y.2)) <$>
    ((·, v.1) <$> actD (F := F) (Z := Z) (C := C) r x s).serve (both ω) v.2
  have e : ((masked (C := C) aim A ω).serve (hostF ω) [] >>= fun r => pure r.1).serve Masks.flip (fun _ => none) >>= (fun r => pure r.1) =
      (A ω.1).serve (keeping (hosting F Z ora act)) ((ω.2, (), [], fun _ => none), []) >>= fun r =>
        (verdictD (C := C) aim (r.1, r.2.2) r.2.1.1.log).serve (both ω) r.2.1.2.2 >>= fun y => pure y.1 := by
    rw [serve_then, serve_serve_pair, map_then, then_assoc, masked, serve_then, then_assoc]
    erw [serve_under (h' := keeping (hosting F Z ora act)) (fun c => ((c.1.1, c.1.2.1), c.2)) (·.1.2.2)
      (fun x c => keeping_serve _ _ _ x c.1.1 c.1.2.1 c.2 c.1.2.2) (A ω.1) ((ω.2, (), [], fun _ => none), []), map_then]
    rfl
  refine (congrArg (fixed g · true) e).trans_le ((fixed_run _ _ (fun a (c : (Conf F Z × Unit × List Piece × Flips) × Noted) =>
    (verdictD (C := C) aim (a, c.2) c.1.1.log).serve (both ω) c.1.2.2 >>= fun y => pure y.1) ..).trans_le
    (le_of_le_of_eq ?_ (fixed_run _ _ (judged F Z aim) ..).symm))
  refine val_le_rel (fun c c' => (c.1.1.log = c'.1.1.log ∧ c.1.1.state = c'.1.1.state ∧ Steady ω C c.1.1.log c.1.1.state ∧
      Same c.1.2.2 c'.1.2) ∧ c.2 = c'.2) (fun a c c' h => ?_) (keeping_le (fun _ _ h => by rw [h.2.1])
    (hosting_le F Z g g (fun w s (u : Unit × List Piece × Flips) s' v => s = s' ∧ Steady ω C w s ∧ Same u.2 v)
      (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl) (fun w s u s' v z h G G' le => ?_)
      (fun w s u s' u' i r x h _ _ => ⟨h.1, ⟨fun j m => List.mem_cons_of_mem _ (h.2.1.1 j m), h.2.1.2⟩, h.2.2⟩)
      fun w s u s' v i r x y h ok hx G G' le => ?_)) _ _ _
    ⟨⟨rfl, rfl, steady_start g _ ω m, fun _ => Iff.rfl, fun _ => by simp [Late.start], fun _ => rfl⟩, rfl⟩
  · rw [judged, ← h.1.1, ← h.2, verdict, verdictD, serve_map, map_then, serve_via, fixed_bind, bind_true,
      fixed_still g (h := fun y s => (oraD (.inl (.H y))).serve (both (C := C) ω) s) (s := c.1.2.2) (r := fun y => oraCell (.H y))
        (fun y _ => (PMF.pure_map (·, c.1.2.2) _).symm) (only_true _), avg_map, fixed_map, map_true]
    refine avg_le_avg fun b _ => ?_
    show PMF.pure (decide b) true ≤ indB (decide b)
    cases decide b <;> simp [indB]
  · obtain ⟨rfl, st, same⟩ := h
    simp only [ora, serve_map, fixed_map, avg_map]
    exact ora_both g ω st same z _ _ fun a b e => le _ _ ⟨e.1, rfl, st, e.2⟩
  · obtain ⟨rfl, st, same⟩ := h
    simp only [act, serve_map, fixed_map, avg_map]
    exact act_both g ω same r y (fun _ e => input_noSign Z (e ▸ hx)) _ _ fun a b e =>
      le _ _ ⟨congrArg Prod.fst e.1, congrArg (update s i ·.2) e.1, st.step _ i e.2.1, e.2.2⟩
theorem masks (near : Sealed.Near) {A : Adversary F Z α} {qH M} (h : Bounded F Z A qH M) :
    (tabled F Z C aim true).chance A ≤ (late F Z C aim false).chance A + qH / 2 ^ 256 := by
  have a := entry (C := C) aim A
  have b := (near (box F Z C) (1 / 2 ^ 256) _ qH (by positivity) (box_fits F Z C) (masked_calls aim fun x => (h x).1)).1
  have c := leave (C := C) aim A
  rw [flip_eq _ _ _ (fun _ => none) ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩] at c
  have d := arrive (C := C) aim A
  rw [mul_one_div] at b
  exact a.trans (b.trans (add_le_add_left (c.trans d) _))
end Graupel.Turns.Crew.Pass
