import Graupel.Turns.Crew.Proof.PlacedStep
/-! # Graupel by turns: pads and coins may be read at Graupel's views -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop Paths
open Common (via_call via_self)
open Graupel.Proof.Text (leaves_then leaves_via via_twice serve_then map_twice map_then then_assoc lazy_of_fixed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β : Type}

variable (F Z C) in
abbrev lateHost := hosting F Z (Late.answer F C) fun r x s _ => Late.act F Z C true r x s
variable (F Z C) in
abbrev namedHost := hosting F Z (Ghost.answer F C aside') fun r x s _ => Ghost.act F Z C aside' readAt r x s
/-- No collision so far, and each entry of the log has a known source. -/
def Good (C : Finset Party) (handle : Digest) (c : Conf F Z) (u : Late) (γ : Ghost E) (log : List Entry) : Prop :=
  (∀ i ∈ C, c.log.Corrupt i) ∧ Apart F.toPrimitives γ.hashed ∧ Sound F Z C handle c.state u γ ∧
    ∃ str, ∀ n ∈ log, From F C handle c.state u γ str n
def Frozen (F : Primitives E) (γ : Ghost E) (log : List Entry) : Prop := ¬ Apart F.toPrimitives γ.hashed ∧ Rename.Matched log
theorem apart_mono {l l' : List (HashInput E)} (h : Apart F.toPrimitives l') (s : l ⊆ l') : Apart F.toPrimitives l :=
  fun a m b m' => h a (s m) b (s m')
theorem act_other (r x s u γ log) : (Ghost.act F Z C aside' readAt r (.other x) s (u, γ)).serve naming log =
    let x := u.guarded C s r x; let i := s.secrets.id; let v := γ.under i r
    (fun y => (((.other y.1.1, y.1.2), u, { γ with hashed := y.2.1, under := update γ.under i (update (γ.under i) r
      (match y.1.1 with | .valueShares _ => lowView F v x 0 | _ => v)) }), y.2.2)) <$>
      (Graupel.step s r x).serve (logging F C s.secrets v x) (γ.hashed, log) := by
  refine (serve_map ..).trans ?_
  dsimp only
  rw [logging, Law.serve_serve, map_twice]; rfl
theorem plain_leaves {p : Here α} {f : α → β} {P : β × List Entry → Prop} {log} (h : ∀ a, P (f a, log)) :
    Leaves P ((f <$> p.via aside').serve naming log) := by
  rw [serve_map, plain_serve, map_twice]; exact leaves_map _ h
theorem Frozen.move {c : Conf F Z} {u γ log} (h : Frozen F γ log) (x) :
    Leaves (fun y => Frozen F y.1.2.2.2 y.2) ((namedHost F Z C x (c, u, γ)).serve naming log) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact (congrArg (Leaves _) (serve_map ..)).mpr (leaves_then (plain_leaves (P := fun y => Frozen F y.1.2.2 y.2) fun _ => h) fun _ => id)
  · rw [namedHost, hosting_step]
    split_ifs
    swap; · exact h
    refine (congrArg (Leaves _) (serve_map ..)).mpr (leaves_then (P := fun y => Frozen F y.1.2.2 y.2) ?_ fun _ => id)
    rcases input Z (c.state i : State E).secrets x with _ | _ | _ | x
    · exact h
    · refine plain_leaves fun y => ?_
      rcases y with ⟨_, _, _ | d⟩
      exacts [h, ⟨fun ap => h.1 (apart_mono ap fun _ m => .tail _ (.tail _ m)), h.2⟩]
    · refine plain_leaves fun y => ?_
      rcases y with ⟨_, _, _ | d⟩ <;> exact h
    · exact (congrArg (Leaves _) (act_other (Z := Z) ..)).mpr (leaves_then (logging_stays _ h.1) fun y w => ⟨w.1, w.2 ▸ h.2⟩)
  · exact h
  · exact x.elim
variable (g : (z : Wide) → z.Ans)
theorem plain_avg {p : Here α} (h : Only Plain p) (f : α → β) (log) (φ) :
    avg (fixed g ((f <$> p.via aside').serve naming log)) φ = avg (fixed (high g) p) fun a => φ (f a, log) := by
  rw [serve_map, plain_serve, map_twice, fixed_map, avg_map, plain_fixed g h]; rfl
theorem opening_batch (r S rid I msg) (s : State E) (u) : Leaves (fun y => ∀ d, s.batch d ≠ none → y.1.2.batch d ≠ none)
    (Late.opening F Z C r S rid I msg s u) := by
  unfold Late.opening
  split
  swap; · exact fun _ => id
  split_ifs
  swap; · exact fun _ => id
  refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ d a e => ?_
  by_cases c : d = rid
  · subst c; exact nomatch (update_self ..).symm.trans e
  · exact a ((update_of_ne c ..).symm.trans e)
theorem other_le (one : OneSet) {handle state u γ i r y str} {log : List Entry} (z : Sound F Z C handle state u γ) (hi : i ∉ C)
    (ap : Apart F.toPrimitives γ.hashed) (src : ∀ n ∈ log, From F C handle state u γ str n) (no : NoSign y) {φ φ' : _ → ℝ≥0∞}
    (le₁ : ∀ a, φ a ≤ 1) (le : ∀ (a : Output × State E) γ' (log' : List Entry), Apart F.toPrimitives γ'.hashed →
      Sound F Z C handle (update state i a.2) u γ' → (∃ str, ∀ n ∈ log', From F C handle (update state i a.2) u γ' str n) →
      φ (a, u) ≤ φ' ((a, u, γ'), log')) (out : ∀ b, Frozen F b.1.2.2 b.2 → 1 ≤ φ' b) :
    avg (fixed (high g) (Late.act F Z C true r (.other y) (state i) u)) φ ≤
      avg (fixed g ((Ghost.act F Z C aside' readAt r (.other y) (state i) (u, γ)).serve naming log)) φ' := by
  have id' := (z.secrets i hi).1
  have walk := walk_step F (γ.under i r) γ.hashed (state i) r (u.guarded C (state i) r y) (guarded_ne (by rintro _ _ _ _ rfl; exact no))
  rw [act_other]
  simp only [id', Late.act, step, old, if_true, Hop.via_map, via_twice, via_call, map_twice, fixed_map, avg_map]
  refine walk.le g (fun a l ρ w e m => ((z.entries (str := str) hi w γ.under).1 e m).2)
    (walk.logged (log₀ := log) fun n m => .inl m) (fun _ => le₁ _) ?_ ?_
  · rintro ⟨a, l, log'⟩ ⟨ρ, w, new⟩ ap'
    obtain ⟨z', sub, -⟩ := z.after hi w
    obtain ⟨-, str', k, fresh⟩ := z.entries (str := str) hi w (update γ.under i (update (γ.under i) r (match a.1 with
      | .valueShares _ => lowView F (γ.under i r) (u.guarded C (state i) r y) 0 | _ => γ.under i r)))
    refine le _ _ _ ap' z' ⟨str', fun n m => (new n m).elim (fun m => (src n m).mono
      ⟨List.Subset.refl _, sub, List.Subset.refl _, List.prefix_rfl⟩ k) fun ⟨e, m, add⟩ => ?_⟩
    rw [add.2, id']; exact fresh e m
  · rintro ⟨a, l, log'⟩ ⟨ρ, w, new⟩ no
    have old (n) (m : n ∈ log') : n ∈ log := (new n m).resolve_right fun ⟨e, m, add⟩ =>
      no (((z.entries (str := str) hi w γ.under).1 e m).1 ▸ add.1)
    exact out _ ⟨no, fun a m b m' => matched one z ap src a (old a m) b (old b m')⟩
theorem batch_stays {state : Party → State E} {i} {s' : State E} (k : ∀ d, (state i).batch d ≠ none → s'.batch d ≠ none) (j rid)
    (a : (state j).batch rid ≠ none) : (update state i s' j).batch rid ≠ none := by
  by_cases e : j = i
  · subst e; rw [update_self]; exact k rid a
  · rwa [update_of_ne e]
theorem Good.move (one : OneSet) {handle} {c : Conf F Z} {u γ log} (h : Good C handle c u γ log) (x) {G G' : _ → ℝ≥0∞} (le₁ : ∀ a, G a ≤ 1)
    (le : ∀ r c' u' γ' log', Good C handle c' u' γ' log' → G (r, c', u') ≤ G' ((r, c', u', γ'), log'))
    (out : ∀ y, Frozen F y.1.2.2.2 y.2 → 1 ≤ G' y) :
    avg (fixed (high g) (lateHost F Z C x (c, u))) G ≤ avg (fixed g ((namedHost F Z C x (c, u, γ)).serve naming log)) G' := by
  obtain ⟨bad, ap, z, str, src⟩ := id h
  have either {r c' u' γ'} (b : ∀ i ∈ C, Log.Corrupt (Config.log c') i) (z' : Sound F Z C handle c'.state u' γ') (gr : Grows u γ u' γ')
      (k : ∀ i rid, (c.state i : State E).batch rid ≠ none → (c'.state i : State E).batch rid ≠ none) :
      G (r, c', u') ≤ G' ((r, c', u', γ'), log) := by
    by_cases ap' : Apart F.toPrimitives γ'.hashed
    · exact le _ _ _ _ _ ⟨b, ap', z', str, fun n m => (src n m).mono gr fun i rid a => ⟨k i rid a, rfl⟩⟩
    · exact (le₁ _).trans (out _ ⟨ap', matched one z ap src⟩)
  have stay {r} : avg (.pure (r, c, u)) G ≤ avg (.pure ((r, c, u, γ), log)) G' := by
    rw [avg_pure, avg_pure]; exact le _ _ _ _ _ h
  rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine (congrArg (avg · G) (fixed_map ..)).trans_le ((avg_map ..).trans_le (le_of_le_of_eq ?_
      ((congrArg (fun p => avg (fixed g (Prog.serve naming p log)) G') (map_twice ..)).trans (plain_avg g (plain_answer ..) ..)).symm))
    exact avg_le_avg fun y m => let w := mem_fixed (z.answer q) _ y m; either bad w.1 w.2 fun _ _ => id
  · rw [lateHost, namedHost, hosting_step, hosting_step]
    split_ifs with ok
    swap; · exact stay
    have hi : i ∉ C := fun m => ok.1 (bad i m)
    have id' := (z.secrets i hi).1
    have bad' {y} (j) (m : j ∈ C) : (after F Z c i r x y).log.Corrupt j := List.mem_cons_of_mem _ (bad j m)
    have keep := @batch_stays E c.state i
    rcases e : input Z (c.state i : State E).secrets x with _ | ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | y
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact either bad' (by simpa only [after, update_eq_self] using z) .refl (keep fun _ => id)
    · refine (congrArg (avg · G) ((congrArg _ (map_twice ..)).trans (fixed_map ..))).trans_le ((avg_map ..).trans_le (le_of_le_of_eq ?_
        ((congrArg (fun p => avg (fixed g (Prog.serve naming p log)) G') (map_twice ..)).trans (plain_avg g (plain_opening ..) ..)).symm))
      refine avg_le_avg fun y m => ?_
      have w := mem_fixed (z.opening (r := r) hi S rid I msg) _ y m
      simp only [id']
      exact either bad' w.2.1 w.2.2 (keep (mem_fixed (opening_batch ..) _ y m))
    · refine (congrArg (avg · G) ((congrArg _ (map_twice ..)).trans (fixed_map ..))).trans_le ((avg_map ..).trans_le (le_of_le_of_eq ?_
        ((congrArg (fun p => avg (fixed g (Prog.serve naming p log)) G') (map_twice ..)).trans (plain_avg g (plain_approval ..) ..)).symm))
      refine avg_le_avg fun y m => ?_
      have w := mem_fixed (z.approval (i := i) S rid D msg) _ y m
      exact either bad' (by simpa only [after, w.1, update_eq_self] using w.2.1) w.2.2 (keep fun _ => w.1 ▸ id)
    · refine (congrArg (avg · G) (fixed_map ..)).trans_le ((avg_map ..).trans_le (le_of_le_of_eq ?_
        ((congrArg (avg · G') ((congrArg _ (serve_map ..)).trans (fixed_map ..))).trans (avg_map ..)).symm))
      exact other_le g one z hi ap src (input_noSign Z e) (fun _ => le₁ _)
        (fun a γ' log' ap' z' src' => le _ _ _ _ _ ⟨bad', ap', z', src'⟩) fun b h => out _ h
  · exact stay
  · exact x.elim
variable (aim : Aim F Z α)
/-- The rest of the run in the box, from a state and a log. -/
def namedRest (p : Prog (Move (scheme F Z)) (Moves F Z) α) (s : Conf F Z × Late × Ghost E) (log : List Entry) : ℝ≥0∞ :=
  avg (fixed g ((p.serve (namedHost F Z C) s).serve naming log)) fun y =>
    fixed g ((Ghost.last F Z aside' aim y.1.1 y.1.2).serve naming y.2 >>= fun r => pure (r.1 && decide (Rename.Matched r.2))) true
theorem namedRest_ask (x k s log) : namedRest (C := C) g aim (.ask x k) s log =
    avg (fixed g ((namedHost F Z C x s).serve naming log)) fun y => namedRest (C := C) g aim (k y.1.1) y.1.2 y.2 :=
  (congrArg (fun p => avg (fixed g p) _) (serve_then ..)).trans ((congrArg (avg · _) (fixed_bind ..)).trans (avg_bind ..))
theorem Frozen.rest (p) : ∀ c u γ log, Frozen F γ log → 1 ≤ namedRest (C := C) g aim p (c, u, γ) log := by
  induction p with
  | ret a =>
    intro c u γ log h
    refine le_of_eq (Eq.symm ((avg_pure ..).trans ?_))
    simp only [Ghost.last, if_neg h.1]
    exact (congrArg (PMF.pure · true) (by simpa using h.2)).trans (PMF.pure_apply_self _)
  | draw q k ih =>
    exact fun c u γ log h => ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b c u γ log h)).trans_eq (avg_bind ..).symm
  | ask x k ih =>
    intro c u γ log h
    rw [namedRest_ask]
    exact (avg_const ..).ge.trans (avg_le_avg fun y m => ih _ _ _ _ _ (mem_fixed (h.move x) g y m))
theorem Good.rest (one : OneSet) {handle} (p) : ∀ c u γ log, Good C handle c u γ log →
    fixed (high g) (p.serve (lateHost F Z C) (c, u) >>= fun r => verdict F Z aim r.1 r.2.1.log) true ≤
      namedRest (C := C) g aim p (c, u, γ) log := by
  induction p with
  | ret a =>
    intro c u γ log ⟨_, ap, z, _, src⟩
    refine le_of_eq (Eq.symm ((avg_pure ..).trans ?_))
    simp only [Ghost.last, if_pos ap, plain_serve, map_then, matched one z ap src, decide_true, Bool.and_true, bind_pure]
    exact congrArg (· true) (plain_fixed g (plain_verdict ..))
  | draw q k ih =>
    exact fun c u γ log h => (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b c u γ log h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro c u γ log h
    rw [namedRest_ask]
    refine ((congrArg (fixed _ · true) (then_assoc ..)).trans ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..))).trans_le ?_
    exact h.move g one x (fun _ => PMF.coe_le_one ..) (fun r c' u' γ' log' h' => ih r c' u' γ' log' h')
      fun y h' => h'.rest g aim _ _ _ _ _
theorem by_name (one : OneSet) (A : Adversary F Z α) : (late F Z C aim true).chance A ≤
    (lazy Wide.dist (boxed true (whole F Z C aim aside' readAt A)) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans_le ?_
  rw [← seat_keeps true]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  have plain : Only Plain (opening F Z C oraCell) := ((only_true _).via fun _ _ => only_call trivial).map
  rw [fixed_route]
  unfold boxed whole play
  rw [← opening_via, serve_then, then_assoc, fixed_bind, fixed_bind g, bind_true, bind_true,
    plain_avg g plain, fixed_map, avg_map]
  refine avg_le_avg fun y m => ?_
  obtain ⟨⟨ev, share, K, st⟩, -⟩ := mem_fixed (leaves_opening F Z C _) _ y m
  refine (Good.rest g aim one (handle := F.hash (.sharing y.2.log.pub.toPublished (Z.f + 1) Z.N)) _ _ _ Ghost.start []
    ⟨fun i m => (congrArg (_ ∈ ·) ev).mpr (List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩), nofun, ?_, fun _ _ => 0, nofun⟩).trans_eq ?_
  · rw [st]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => trivial, nofun, nofun, nofun, nofun, nofun, fun _ _ => .inl rfl⟩
  · rw [serve_then, then_assoc, fixed_bind, bind_true]; rfl
theorem placed_le : Placed := fun _ one _ F Z C _ aim A =>
  (by_name aim one A).trans ((boxed_eq Cells.dist (fun c : PrfCall => c.2.dist) _).trans_le (by_place F Z C aim A))
end Graupel.Turns.Crew
