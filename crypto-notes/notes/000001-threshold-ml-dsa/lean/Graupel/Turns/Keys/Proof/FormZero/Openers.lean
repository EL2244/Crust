import Graupel.Turns.Crew.Proof.BoxTop
import Graupel.Turns.Crew.Proof.Openers
import Graupel.Turns.Keys.Proof.FormZero.Runs
/-! # After key generation, form 0 by turns: the openers of a session stay hidden until it is open -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (lazy_of_fixed serve_const map_then map_twice)
open Graupel.Turns.Crew (Sizes Aim Here Cells Conf Mask Name Late Only only_true only_call hosting_le ownCell oracles)
open Graupel.Turns.Crew.Pass (Noted Host guardedHost)
open Graupel.Turns.Crew.Hidden (box Up up Hid Few pull names Rel oraBox actBox fixed_via only_same run_bind tied_oracle tied_step)
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
namespace Boxed
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} {α σ : Type}

/-! ## Strings that are read at listed points -/
/-- The calls of the box, with the strings of sessions read as in the wrapper. -/
def shifted (l : List Mask) : (c : Crew.Sealed.Call (box F Z C)) → Up F Z C (c.Reply _)
  | .other c => (routed l c).via fun c => call (Crew.Sealed.Call.other (S := box F Z C) c)
  | c => call c
abbrev Table (F : Crew.Primitives E) (Z C) := (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _
/-- The table as it is read through the list l. -/
def shift (l : List Mask) (g : Table F Z C) : Table F Z C
  | .other c => Hop.eval (fun c => g (.other c)) (routed l c)
  | c => g c
variable {g : Table F Z C} {guard : Bool} {ω : (box F Z C).Ω} {l : List Mask}
theorem fixed_routed (p : Here α) : fixed (pull g) (p.via (routed l)) = fixed (pull (shift l g)) p := by
  refine (fixed_via _ ?_ p).trans (congrArg (fixed · p) (funext ?_))
  · rintro (c | (_ | _ | ⟨x, a⟩) | n) <;> try exact noDraw_call _
    simp only [routed, moved]; cases l.find? _ <;> exact noDraw_call _
  rintro ((z | c) | (_ | _ | ⟨x, a⟩) | n) <;> try rfl
  · cases z <;> rfl
  · show _ = Hop.eval _ _
    simp only [routed, moved]; cases l.find? _ <;> rfl
theorem run_shifted (p : Up F Z C α) (b) : Crew.Hidden.run g guard ω (p.via (shifted l)) b = Crew.Hidden.run (shift l g) guard ω p b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun y => ih y b)
  | ask x k ih =>
    refine (run_bind (shifted l x) _).trans (Eq.trans ?_ (run_bind (call x) k).symm)
    refine congr (congrArg _ ?_) (funext fun y => ih ..)
    have look (x) : Only (fun c => g c = shift l g c) (Crew.Sealed.look (box F Z C) ω x) :=
      Only.map (Crew.only_mapM (fun _ => Only.map (only_call (by rfl))) _)
    rcases x with (c | (_ | _ | ⟨x, a⟩) | n) | c | x | _ | ⟨y, x⟩ <;> try rfl
    · show _ = PMF.pure (Hop.eval _ _, b)
      simp only [shifted, routed, moved]; cases l.find? _ <;> rfl
    · exact only_same (p := Crew.Sealed.host _ false guard ω (.test y x) b >>= pure)
        (Only.bind (Only.map (Only.ite trivial (look x).map)) fun _ => trivial) fun _ => id
theorem few_shifted {p : Up F Z C α} {n} (h : Few p n) : Few (p.via (shifted l)) n := by
  refine Law.calls_mono (calls_via (k := 1) h ?_) (by omega)
  rintro (c | c | x | ⟨k, x⟩ | ⟨k, x⟩) <;> try exact calls_call _ le_rfl
  exact calls_via (k := 0) (Crew.Hidden.calls_none _) fun _ => calls_call _ le_rfl

/-! ## The caller -/
/-- The host h on the box, which lists the calls of the oracle for masks before the change. -/
def watching (h : Host F Z (Crew.Sealed.Call.Reply (box F Z C)) σ) : Host F Z (Crew.Sealed.Call.Reply (box F Z C)) (σ × Bool × List Mask)
  | .oracle (.inr q), (g, u, false, l) => (·, g, u, false, q :: l) <$> up (ownCell (.base q))
  | x, (g, u, b, l) => (fun r => (r.1, r.2.1, r.2.2, b, l)) <$> (h x (g, u)).via (shifted l)
def start : Hid := ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩
abbrev sealing : Host F Z (Crew.Sealed.Call.Reply (box F Z C)) Hid :=
  Crew.hosting F Z (Crew.Hidden.answer F Z C) fun r x s _ => Crew.Hidden.act F Z C r x s
variable (aim : Aim F Z (α × Noted)) (A : Player o (Crew.scheme F Z) Tamper.Change α)
variable (C) in
/-- The caller plays all stages, and it does not read the first value of the box. -/
def holder : Crew.Sealed.Caller (box F Z C) := fun _ => Runs.run (dealt F Z C) o C
  (fun z => (oracles z).via fun c => call (Crew.Sealed.Call.other (S := box F Z C) c)) (start, false, []) (watching sealing)
  (noting F Z Opens) (fun a l g => up (judged F Z aim a l g)) false (turning F Z C fun t u => { u with touched := t }) A
theorem few_sealing (x c) : Few (sealing (F := F) (Z := Z) (C := C) x c) (if x.isOracle then 1 else 2 ^ 13) := by
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Law.calls_map.2 (Crew.Hidden.few_answer ..)
  · rw [sealing, Crew.hosting_step]
    refine calls_ite (Law.calls_map.2 ?_) trivial
    cases e : Crew.input Z (g.state i : State E).secrets x
    exacts [trivial, Crew.Hidden.few_act _ (fun y w => Crew.input_noSign Z (w ▸ e)) ..]
  · trivial
  · exact x.elim
theorem few_holder {A : Player o (Crew.scheme F Z) Tamper.Change α} {qH M} (h : Bounded o A qH M) (ω) :
    Few (holder C aim A ω) (qH + 2 ^ 13 * M) := by
  refine calls_le (n := 0) (Law.calls_map.2 (calls_via (k := 0) (Crew.Hidden.calls_none _) fun _ => calls_via (k := 0)
    (Crew.Hidden.calls_none _) fun _ => calls_call _ le_rfl)) (fun _ => calls_le (m := 0) (Crew.Hidden.calls_serve (k := 1) (k' := 2 ^ 13)
      ?_ (h _).1 (h _).2 _) ?_ le_rfl) (by omega)
  · rintro ((x | d) | c) ⟨t, b, ⟨κ, g, u, v, l⟩, n⟩
    · refine calls_ite (Law.calls_map.2 (Law.calls_map.2 ?_)) trivial
      rcases x with (_ | _) | _ | _ | _ <;> cases v <;> refine Law.calls_map.2 ?_ <;>
        first | exact few_shifted (few_sealing ..) | exact Crew.Hidden.few_up (calls_one _)
    · trivial
    · exact calls_ite (fun _ _ => trivial) trivial
  · rintro ⟨a, t, _ | b, s⟩
    exacts [trivial, Law.calls_map.2 (Crew.Hidden.few_up
      (Law.calls_map.2 (calls_via (k := 0) (Crew.Hidden.calls_none _) fun _ => calls_call _ le_rfl)))]

/-! ## The two games move alike -/
abbrev Left (F : Crew.Primitives E) (Z) := Conf F Z × Late × Bool × List Mask
abbrev Right (F : Crew.Primitives E) (Z) := Conf F Z × (Hid × Bool × List Mask) × List Name
variable (guard ω) in
/-- The caller's host, served by the box. -/
def served (x : Move (Crew.scheme F Z)) (s : Right F Z) : Crew.Sealed.Code (box F Z C) (x.Reply × Right F Z) :=
  (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (watching sealing x (s.1, s.2.1)).serve (Crew.Sealed.host _ false guard ω) s.2.2
variable (C) in
def Early (c : Left F Z) (d : Right F Z) : Prop :=
  ∃ l, Runs.Idle F Z C c.1 ∧ c.2 = (.start, false, l) ∧ d = (c.1, (start, false, l), [])
variable (g) in
def After (c : Left F Z) (d : Right F Z) : Prop := ∃ l, c.2.2 = (true, l) ∧ d.2.1.2 = (true, l) ∧ c.1.log = d.1.log ∧
  Rel (shift l g) c.1.log c.1.state c.2.1 d.1.state (d.2.1.1, d.2.2)
theorem early_move {x : Move (Crew.scheme F Z)} {c d} (m : x.isOracle) (h : Early C c d) : ∃ r c' d', Early C c' d' ∧
    fixed (pull g) (aware (guardedHost F Z C guard) x c) = .pure (r, c') ∧ fixed g (served guard ω x d) = .pure (r, d') := by
  obtain ⟨c, _⟩ := c
  obtain ⟨l, idle, rfl, rfl⟩ := h
  rcases x with (z | q) | _ | _ | _ <;> try cases m
  · exact ⟨_, _, _, ⟨l, idle, rfl, rfl⟩, rfl, by cases z <;> rfl⟩
  · exact ⟨_, (c, _, _, q :: l), _, ⟨_, idle, rfl, rfl⟩, rfl, rfl⟩
theorem Early.filled {c d} (h : Early (F := F) (Z := Z) C c d) (b) :
    Early C ((dealt F Z C).filled b c.1, c.2) ((dealt F Z C).filled b d.1, d.2) := by
  obtain ⟨l, idle, e, rfl⟩ := h
  exact ⟨l, idle.filled b, e, rfl⟩
theorem Early.changed {c d} (h : Early (F := F) (Z := Z) C c d) (x κ) : let c' := (dealt F Z C).changed x κ c.1
    let d' := (dealt F Z C).changed x κ d.1
    After g (c', turning F Z C (fun t u => { u with touched := t }) c' c.2)
      (d', turning F Z C (fun t u => { u with touched := t }) d' d.2.1, d.2.2) := by
  obtain ⟨c, _⟩ := c
  obtain ⟨l, idle, rfl, rfl⟩ := h
  have := idle.changed x κ
  dsimp only at this ⊢
  generalize (dealt F Z C).changed x κ c = c at this ⊢
  obtain ⟨w, s, _⟩ := c
  obtain ⟨bad, p, t, id, rfl⟩ := this
  refine ⟨_, rfl, rfl, rfl, bad, rfl, by simp [turning, Hid.late, Late.start, start], p, fun _ => none, fun _ => rfl,
    fun i => (id i).1, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => nofun, nofun, fun _ _ => False.elim, fun y a m => .inl fun c n => ?_⟩
  obtain ⟨q, k, ⟨⟩⟩ := List.mem_map.1 m
  have hit : Hits F C _ q := of_decide_eq_true (List.mem_filter.1 k).2
  exact (hit.2.1.subset n).elim
theorem After.noting {c d} (h : After g c d) (κ) : noting F Z Opens κ c.1 = noting F Z Opens κ d.1 := by
  obtain ⟨l, -, -, -, -, e, -⟩ := h
  refine Runs.noting_congr (fun j => ⟨_, by rw [e]; rfl⟩) (fun j r _ _ _ _ => ?_) κ
  rw [e]
  show Crew.Hidden.fillRun _ _ ((d.1.state j : State E).run r) = _ ↔ _
  cases (d.1.state j : State E).run r <;> simp [Crew.Hidden.fillRun]
theorem left_after (x c u) : fixed (pull g) (aware (guardedHost F Z C guard) x (c, u, true, l)) =
    (fixed (pull (shift l g)) (guardedHost F Z C guard x (c, u))).map fun r => (r.1, r.2.1, r.2.2, true, l) := by
  rw [← fixed_routed, ← fixed_map]
  rcases x with (_ | _) | _ | _ | _ <;> rfl
theorem right_after (x c u b) : fixed g (served guard ω x (c, (u, true, l), b)) =
    (fixed (shift l g) (Crew.hosting F Z (oraBox guard ω) (actBox guard ω) x (c, u, b))).map
      fun r => (r.1, r.2.1, (r.2.2.1, true, l), r.2.2.2) := by
  have e : watching sealing x (c, u, true, l) = (fun r => (r.1, r.2.1, r.2.2, true, l)) <$> (sealing x (c, u)).via (shifted (C := C) l) := by
    rcases x with (_ | _) | _ | _ | _ <;> rfl
  rw [served, e, serve_map, map_twice, fixed_map]
  erw [show fixed g _ = _ from run_shifted (sealing x (c, u)) b, Crew.Hidden.run, Crew.hosting_serve, fixed_map, PMF.map_comp]
  rfl
theorem last_eq (a n) (d : Conf F Z × σ) (b) : fixed g (Prod.fst <$> (up (judged F Z aim a n d)).serve (Crew.Sealed.host _ false guard ω) b) =
    fixed (pull g) (Crew.verdict F Z aim (a, n) d.1.log) := by
  have n : Only Crew.Hidden.NotName (Crew.verdict F Z aim (a, n) d.1.log) :=
    Only.map ((only_true _).via fun y _ => (Crew.Hidden.quiet_ora (.H y)).2)
  rw [fixed_map, ← only_same n Crew.Hidden.seen_pull]
  exact (congrArg (PMF.map _) (Crew.Hidden.run_via ..)).trans ((PMF.map_comp ..).trans (PMF.map_id _))
theorem fixed_opening : fixed g (((dealt F Z C).opening C).via fun z => (oracles z).via fun c =>
    call (R := Crew.Sealed.Cell.Ans _) (Crew.Sealed.Cell.other c)) = fixed (pull g) (((dealt F Z C).opening C).via oracles) := by
  refine Only.fixed_eq (P := fun z => _ = _) ?_ fun _ => id
  refine Only.map (Only.map (Only.via (P := fun z => g (.other (.inl (.inl z))) = pull g (.inl (.inl z))) ?_
    fun z e => only_call (congrArg PMF.pure e)))
  refine Only.bind ?_ fun _ _ _ => trivial
  exact fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
theorem holder_run : Prod.fst <$> (holder C aim A ω).serve (Crew.Sealed.host _ false guard ω) [] = Runs.run (dealt F Z C) o C
    (fun z => (oracles z).via fun c => call (R := Crew.Sealed.Cell.Ans _) (Crew.Sealed.Cell.other c)) ((start, false, []), [])
    (served guard ω) (noting F Z Opens)
    (fun a l s => Prod.fst <$> (up (judged F Z aim a l (s.1, s.2.1))).serve (Crew.Sealed.host _ false guard ω) s.2.2) false
    (fun g s => (turning F Z C (fun t u => { u with touched := t }) g s.1, s.2)) A :=
  Runs.run_serve _ _ _ _ _ (fun z => by cases z <;> rfl) ..
theorem late_eq (guard : Bool) :
    (late F Z o C aim guard).chance A = (Crew.Sealed.game (box F Z C) false guard).chance (holder C aim A) := by
  refine (Runs.chance_gameOf ..).trans ?_
  rw [Crew.Sealed.game, chance_on, Crew.Hidden.placed (F := F) (Z := Z) (C := C)]
  refine congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => ?_) (lazy_of_fixed _ fun g => ?_)) <;>
    rw [Crew.Hidden.fixed_placed, play, map_then, fixed_bind, bind_true, ← avg_const (fixed g (Prog.via _ (box F Z C).start)) (fixed (pull g) _ true)] <;>
    refine avg_le_avg fun ω _ => ?_ <;> rw [serve_const, map_then] <;>
    erw [show (_ >>= _) = _ from holder_run aim A] <;>
    rw [Runs.fixed_run, Runs.fixed_run, fixed_opening] <;> refine avg_le_avg fun y m => ?_ <;>
    have idle := Crew.mem_fixed (Runs.idle_opening F Z C _) _ y m
  · refine Runs.phases_le o (Rel := After g) (Early := Early C) (fun _ _ _ h => h.noting _) ?_ (fun _ _ _ ⟨_, _, _, e⟩ => by rw [e])
      (fun x c d G G' m h le => ?_) (fun _ _ _ h => h.filled _) (fun _ _ _ _ h => h.changed ..)
      (fun a n c d ⟨_, _, _, e, _⟩ => by rw [last_eq, ← e]; rfl) rfl _ _ _ ⟨[], idle, rfl, rfl⟩
    swap
    · obtain ⟨r, c', d', k, u, v⟩ := early_move (g := g) (guard := guard) (ω := ω) m h
      erw [u, v, avg_pure, avg_pure]; exact le _ _ _ k
    rintro x ⟨c, u, _⟩ ⟨d, ⟨v, _⟩, b⟩ G G' ⟨l, rfl, rfl, h⟩ le
    erw [left_after, right_after, avg_map, avg_map]
    refine hosting_le F Z _ _ (Rel (shift l g)) (fun _ _ _ _ _ i x h _ => h.same i x) (fun _ _ _ _ _ z h => ?_)
      (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _) (fun _ _ _ _ _ _ _ _ _ h ok e => ?_) x (c, u) (d, v, b) _ _ h
      fun r c d k => le _ _ _ ⟨l, rfl, rfl, k⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).left _ fun _ _ => id
    · rw [actBox, fixed_map]; exact (tied_step h ok e).left _ fun _ _ => id
  · refine Runs.phases_le o (Rel := fun d c => After g c d) (Early := fun d c => Early C c d) (fun _ _ _ h => (h.noting _).symm) ?_
      (fun _ _ _ ⟨_, _, _, e⟩ => by rw [e]) (fun x d c G G' m h le => ?_) (fun _ _ _ h => h.filled _) (fun _ _ _ _ h => h.changed ..)
      (fun a n d c ⟨_, _, _, e, _⟩ => by rw [last_eq, ← e]; rfl) rfl _ _ _ ⟨[], idle, rfl, rfl⟩
    swap
    · obtain ⟨r, c', d', k, u, v⟩ := early_move (g := g) (guard := guard) (ω := ω) m h
      erw [u, v, avg_pure, avg_pure]; exact le _ _ _ k
    rintro x ⟨d, ⟨v, _⟩, b⟩ ⟨c, u, _⟩ G G' ⟨l, rfl, rfl, e, h⟩ le
    erw [left_after, right_after, avg_map, avg_map]
    refine hosting_le F Z _ _ (fun w s' v s u => Rel (shift l g) w s u s' v) (fun _ _ _ _ _ i x h _ => (h.same i x).symm)
      (fun _ _ _ _ _ z h => ?_) (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _) (fun _ _ _ _ _ _ _ _ _ h ok e => ?_) x (d, v, b) (c, u) _ _
      ⟨e.symm, e ▸ h⟩ fun r d c k => le _ _ _ ⟨l, rfl, rfl, k.1.symm, k.1 ▸ k.2⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).right _ fun _ _ k => ⟨k.1.symm, k.2⟩
    · rw [actBox, fixed_map]; exact (tied_step h ok ((h.same ..).trans e)).right _ fun _ _ k => ⟨k.1.symm, k.1 ▸ k.2⟩
end Boxed
open Boxed in
theorem openers : Openers := fun _ F Z o C A aim qH M h => by
  have := (Crew.Sealed.near (box F Z C) (1 / 2 ^ 384) (holder C aim A) _ (by positivity) Crew.Hidden.fits (few_holder aim h)).2
  rw [late_eq aim A, late_eq aim A]
  refine this.trans_eq ?_
  rw [show (2 : ℝ) ^ 384 = 2 ^ 383 * 2 from pow_succ ..]
  generalize (2 : ℝ) ^ 383 = y
  push_cast; ring
end Graupel.Turns.Keys.FormZero
