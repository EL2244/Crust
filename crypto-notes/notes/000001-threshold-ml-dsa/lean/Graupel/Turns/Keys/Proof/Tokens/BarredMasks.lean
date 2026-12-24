import Graupel.Turns.Keys.Proof.Naming
import Graupel.Turns.Keys.Proof.Tokens.BarredPlan
import Graupel.Turns.Whole.Proof.BarredMasksExit
/-! # After key generation, Graupel with tokens: the keys of the masks stay hidden until all pieces were sent -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
namespace Masking
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Mask Late Only only_true only_call)
open Graupel.Turns.Whole (Sizes)
open Graupel.Turns.Whole.Barred (Cells Here Aim oracles ownCell oraCell answers kind kind_noSign)
open Graupel.Turns.Whole.Barred.Masks (box Start Ask Asking oraD actD hostD verdictD route boxed early' Steady Flip plain Flips hostF lift Same)
open Graupel.Tamper (Named mm bm)
open Graupel.Tamper.Release (Opens)
open Graupel.Proof.Text (serve_then then_assoc)
open scoped ENNReal
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} {α β : Type}

/-! ## Strings that are read at listed points -/
section
variable (l : List Mask) (g : (c : Cells) → c.Ans)
/-- The table as it is read through the listed calls. -/
def through : (c : Cells) → c.Ans
  | .inr (.inl (.own x a)) => (l.find? fun q => q.session = x ∧ q.attempt = a).elim (g (.inr (.inl (.own x a)))) fun q =>
      g (.inr (.inl (.base q)))
  | c => g c
theorem fixed_routed (p : Here β) : fixed g (p.via (routed l)) = fixed (through l g) p := Whole.Barred.Masks.fixed_via g (fun c => by
  rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> try rfl
  simp only [routed, through]
  cases l.find? fun q => q.session = x ∧ q.attempt = a <;> rfl) p
/-- An opener at a listed spot is masked by the value at the listed point. -/
def routedF : (c : Flip) → Prog Flip Whole.Barred.Masks.Flip.Ans c.Ans
  | .inl c => lift (routed l c)
  | .inr (x, r) => (l.find? fun q => q.session = x.1 ∧ q.attempt = x.2).elim (call (R := Whole.Barred.Masks.Flip.Ans) (Sum.inr (x, r)))
      fun q => Graupel.xor r <$> lift (ownCell (.base q))
theorem routed_plain (p : Prog Flip Whole.Barred.Masks.Flip.Ans β) :
    fixed g ((p.via (routedF l)).via plain) = fixed (through l g) (p.via plain) := by
  rw [Proof.Text.via_twice]
  refine (only_true p).fixed_eq fun c _ => ?_
  rcases c with c | ⟨x, r⟩
  · rw [routedF, Whole.Barred.Masks.lift_plain, ← fixed_routed, plain, via_call]
  · show _ = PMF.pure (Graupel.xor r (through l g (.inr (.inl (.own x.1 x.2)))))
    rw [routedF, through]
    cases l.find? fun q => q.session = x.1 ∧ q.attempt = x.2 <;> rfl
/-- The listed spots count as read, and they hide nothing. -/
def mark (f : Flips) : Flips := fun x => if (l.find? fun q => q.session = x.1 ∧ q.attempt = x.2).isSome then some 0 else f x
theorem routed_flip (p : Prog Flip Whole.Barred.Masks.Flip.Ans β) (f) : fixed (through l g) (p.serve Whole.Barred.Masks.flip (mark l f)) =
    (fixed g ((p.via (routedF l)).serve Whole.Barred.Masks.flip f)).map fun r => (r.1, mark l r.2) := by
  rw [serve_via]
  refine fixed_along g _ (mark l) (fun c f => ?_) p f
  have old {x : Whole.Barred.Masks.Spot} {q} (e : l.find? (fun q => q.session = x.1 ∧ q.attempt = x.2) = some q) : mark l f x = some 0 :=
    if_pos (by rw [e]; rfl)
  have new {x : Whole.Barred.Masks.Spot} (e : l.find? (fun q => q.session = x.1 ∧ q.attempt = x.2) = none) :
      mark l f x = f x ∧ ∀ v, update (mark l f) x v = mark l (update f x v) := by
    refine ⟨if_neg (by rw [e]; nofun), fun v => funext fun y => ?_⟩
    by_cases u : y = x
    · subst u; rw [update_self, mark, if_neg (by rw [e]; nofun), update_self]
    · rw [update_of_ne u, mark, mark, update_of_ne u]
  have done {γ : Type} {P : Here (γ × Flips)} (y) (e : fixed g P = .pure y) {z} (u : z = (y.1, mark l y.2)) :
      PMF.pure z = (fixed g P).map fun r => (r.1, mark l r.2) := by rw [e, PMF.pure_map, u]
  rcases c with (_ | (_ | _ | ⟨x, a⟩) | _) | ⟨⟨x, a⟩, r⟩ <;> try exact done (_, f) rfl rfl
  · show PMF.pure (Graupel.xor (through l g (.inr (.inl (.own x a)))) ((mark l f (x, a)).getD 0),
      update (mark l f) (x, a) (some ((mark l f (x, a)).getD 0))) = PMF.map _ (fixed g ((lift (routed l (.inr (.inl (.own x a))))).serve _ f))
    rw [through, routed]
    cases e : l.find? fun q => q.session = x ∧ q.attempt = a with
    | none => rw [(new (x := (x, a)) e).1, (new (x := (x, a)) e).2]; exact done _ rfl rfl
    | some q =>
      refine done (_, f) rfl ?_
      rw [old (x := (x, a)) e, Option.getD_some, Crew.Masks.xor_zero', ← old (x := (x, a)) e, update_eq_self]; rfl
  · show PMF.pure ((mark l f (x, a)).elim (through l g (.inr (.inl (.own x a)))) (fun h => Graupel.xor r
      (Graupel.xor (through l g (.inr (.inl (.own x a)))) h)), update (mark l f) (x, a) (some ((mark l f (x, a)).getD r))) = _
    rw [through, routedF]
    cases e : l.find? fun q => q.session = x ∧ q.attempt = a with
    | none => rw [(new (x := (x, a)) e).1, (new (x := (x, a)) e).2]; exact done _ rfl rfl
    | some q =>
      refine done (_, f) rfl ?_
      rw [old (x := (x, a)) e, Option.getD_some, Option.elim_some, Crew.Masks.xor_zero', ← old (x := (x, a)) e, update_eq_self]; rfl
end

/-! ## The caller and the worlds of the box -/
abbrev Boxed (F : Whole.Primitives E) (Z : Sizes) (C : Finset Party) := Box.State (box F Z C)
abbrev Told (F : Whole.Primitives E) (Z : Sizes) (C : Finset Party) := Named (Whole.Barred.Masks.Ask.Ans F Z C) (Start F Z)
abbrev tabledHost (F : Whole.Primitives E) (Z : Sizes) (C : Finset Party) : Host F Z Unit := Whole.hosting F Z
  (fun z _ u => (·, u) <$> oracles z) fun r x s _ u => (·, u) <$> (Whole.step Z s r x).via (answers F C true s.secrets)
abbrev lateHost (F : Whole.Primitives E) (Z : Sizes) (C : Finset Party) : Host F Z Late := Whole.hosting F Z
  (Whole.Barred.Late.answer F C) fun r x s _ => Whole.Barred.Late.act F Z C false r (kind x) s
def startOf (c : Conf F Z) : Start F Z := ((c.log.pub, fun _ => none), c)
abbrev Held (F : Whole.Primitives E) (Z : Sizes) (σ : Type) := Dealt.Held (Whole.scheme F Z) σ Whole.Pass.Entry
variable (aim : Aim F Z α) (A : Caller F Z o α)
def ending (a : α) (s : Held F Z Unit) : Asking F Z C Bool := verdictD aim a s.1.2.1.log
variable (C) in
def caller := (dealt F Z C).caller o C (noting F Z Opens) A oraD (hostD (C := C)) (ending aim) fun s => startOf s.1.2.1
def passed : (x : Ask F Z C ⊕ Start F Z) → Prog (Box.Call (box F Z C) ⊕ Start F Z) (Named (Box.Call.Reply _) (Start F Z)) (Told F Z C x)
  | .inl x => unnamed (Whole.Barred.Masks.down x)
  | .inr ω => call (R := Named (Box.Call.Reply (box F Z C)) (Start F Z)) (Sum.inr ω)
def refused : (x : Box.Call (box F Z C)) → x.Reply _
  | .other z => ((box F Z C).ν z).support_nonempty.some | .piece _ | .eval _ | .ask .. => fun _ => 0 | .test .. => false
theorem only_opening : Only (fun z => ∃ y, z = .inl y) ((dealt F Z C).opening C) :=
  Crew.Only.map (Crew.Only.bind ((only_true _).via fun _ _ => only_call ⟨_, rfl⟩) fun _ _ _ _ => trivial)
theorem calls_caller {qH : ℕ} (h : ∀ x, Law.Calls (isOracle o) (A x) qH) :
    Law.Calls (onBelow Box.Call.counts) ((caller C aim A).via passed) qH := by
  have one : Law.Calls (onBelow Whole.Barred.Masks.counts) (caller C aim A) qH := by
    refine Dealt.calls_caller o _ A _ only_opening Whole.Barred.Masks.free_of (by rintro _ ⟨y, rfl⟩; exact Whole.Barred.Masks.free_call rfl)
      (fun x ⟨g, u⟩ => ?_) (fun _ _ => Crew.Only.map ((only_true _).via fun _ _ => Whole.Barred.Masks.free_call rfl)) h
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · refine Law.calls_map.2 (Law.calls_map.2 ?_)
      cases z <;> exact calls_one _
    · rw [hostD, Whole.hosting_step]
      refine Whole.Barred.Masks.free_of (Crew.Only.ite (Crew.Only.map ?_) trivial)
      cases Whole.input Z (g.state i : Whole.State E).secrets x
      exacts [trivial, (Whole.Barred.Masks.actD_free _ _ _ fun _ => kind_noSign).map]
    · trivial
    · exact x.elim
  have := calls_via (k := 1) (c' := onBelow Box.Call.counts) (r := passed) one fun
    | .inl (.inl c) => calls_call _ (one_mul _).ge
    | .inl (.inr _) => ⟨le_rfl, fun _ => trivial⟩
    | .inr _ => calls_call _ le_rfl
  rwa [one_mul] at this
/-- The box answers the caller, on the game's cells. -/
def world (late : Bool) (x : Ask F Z C ⊕ Start F Z) (s : Boxed F Z C) : Here (Told F Z C x × Boxed F Z C) :=
  ((passed x).serve (Box.host _ refused late) s).via route
def named (ω : Start F Z) : Boxed F Z C → Boxed F Z C | (none, l, s) => (some ω, Box.hits ω l, s) | s => s
theorem world_name (late) (ω : Start F Z) (s : Boxed F Z C) : world late (.inr ω) s = pure ((), named ω s) := by
  obtain ⟨_ | _, l, s⟩ := s <;> rfl
theorem chance_box (late) (p : Prog _ (Told F Z C) Bool) : (Box.game _ refused late).chance (fun _ => p.via passed) =
    (lazy Whole.Barred.Cells.dist (p.serve (world late) (none, [], []) >>= fun r => pure r.1) (fun _ => none) true).toReal := by
  rw [Box.game, chance_on, ← Whole.Barred.Masks.lazy_route]
  refine congrArg (fun q => (lazy _ q _ true).toReal) ((Hop.via_bind route
    ((p.via passed).serve (Box.host _ refused late) (none, [], [])) fun r => pure r.1).trans (congrArg (· >>= _) ?_))
  exact (congrArg (Prog.via route) (serve_via ..)).trans (Hop.via_serve ..)
def masksOf (l : List ((Key × Key) × Whole.Barred.Masks.Spot)) : List Mask := l.map fun p => ⟨p.2.1, p.2.2, p.1⟩
variable (g : (c : Cells) → c.Ans)
theorem world_named (late) (ω : Start F Z) (l s) (x : Ask F Z C) : fixed g (world late (.inl x) (some ω, l, s)) =
    (fixed (boxed (through (masksOf (if late then l else [])) g)) ((Whole.Barred.Masks.down x).serve (Crew.Sealed.host _ late late ω) s)).map
      fun r => (r.1, some ω, l, r.2) := by
  rw [world, passed, Box.serve_named, erase_unnamed, ← Hop.via_serve, Whole.Barred.Masks.fixed_route, fixed_map, Box.fixed_routed]
  congr 2
  funext c
  rcases c with (_ | _) | _ | x | _ <;> try rfl
  show _ = through _ g (.inr (.inl (.own x.1 x.2)))
  rw [Box.through, through, masksOf, List.find?_map, show (fun q : Mask => decide (q.session = x.1 ∧ q.attempt = x.2)) ∘ _ =
    fun p : (box F Z C).K × (box F Z C).X => @decide (p.2 = x) (propDecidable _) from funext fun p => decide_eq_decide.2 Prod.ext_iff.symm]
  cases e : List.find? (fun p => @decide (p.2 = x) (propDecidable _)) (if late then l else []) with
  | none => rfl
  | some p => obtain rfl : p.2 = x := by simpa using List.find?_some e
              rfl
/-- The corrupt parties are logged, and each record holds the number of its party. -/
def Good (C : Finset Party) (c : Conf F Z) : Prop := Steady (startOf c) C c.log c.state
theorem good_opening : ∀ y ∈ (fixed g (((dealt F Z C).opening C).via oracles)).support, Good C y.2.2 := by
  refine Crew.mem_fixed (Proof.Text.leaves_via (Proof.Text.leaves_then (P := fun y => ∀ i, (y.2.1 i : Whole.State E).secrets.id = i) ?_
    fun y h => ⟨fun i u => List.mem_map.2 ⟨i, Finset.mem_toList.2 u, rfl⟩, fun i => ⟨rfl, h i⟩⟩) _) g
  exact leaves_bind (leaves_true _) fun _ _ _ _ _ _ => rfl
theorem Good.filled {c : Conf F Z} (h : Good C c) (b) : Good C ((dealt F Z C).filled b c) := ⟨h.1, fun i => ⟨rfl, (h.2 i).2⟩⟩
theorem Good.changed {c : Conf F Z} (h : Good C c) (d κ) : Good C ((dealt F Z C).changed d κ c) := ⟨h.1, fun i => ⟨rfl, (h.2 i).2⟩⟩

/-! ## The game on random functions is the early world -/
theorem signing_early {c : Conf F Z} (good : Good C c) (κ n l q) :
    val (fun x s => fixed g (Dealt.kept (tabledHost F Z C) (noting F Z Opens) x s)) (fun a s => fixed g (Whole.Barred.verdict F Z aim a s.1.2.1.log) true)
      q ((κ, c, ()), n) ≤ fixed g ((q.serve (Dealt.kept hostD (noting F Z Opens)) ((κ, c, ()), n) >>= fun r => ending aim r.1 r.2).serve
        (fun y => world (C := C) false (.inl y)) (some (startOf c), l, []) >>= fun r => pure r.1) true := by
  let ω := startOf c
  refine le_of_le_of_eq ?_ (congrArg (· true) (Whole.Barred.Masks.fixed_replies g (early' g ω) (·.1 = some ω) (fun x u e => ?_) _ _ rfl)).symm
  swap
  · obtain ⟨_, l, u⟩ := u
    cases e
    have same : through (masksOf (if false then l else [])) g = g := funext fun c => by rcases c with _ | (_ | _ | _) | _ <;> rfl
    rw [world_named, same]
    rcases x with x | ⟨x, r⟩
    · obtain ⟨u', e⟩ := Whole.Barred.Masks.host_early g ω x u
      exact ⟨(some ω, l, u'), by rw [Whole.Barred.Masks.down, serve_call, e, PMF.pure_map]; rfl, rfl⟩
    · obtain ⟨u', e⟩ := Whole.Barred.Masks.host_early g ω (.eval x) u
      exact ⟨(some ω, l, u'), by rw [Whole.Barred.Masks.down, serve_map, serve_call, fixed_map, e, PMF.pure_map, PMF.pure_map]; rfl, rfl⟩
  refine le_of_le_of_eq ?_ (fixed_run _ _ (ending aim) ..).symm
  let R (c c' : Conf F Z × Unit) := c.1.log = c'.1.log ∧ c.1.state = c'.1.state ∧ Steady ω C c.1.log c.1.state
  refine val_le_rel (fun c c' : Held F Z Unit => c.1.1 = c'.1.1 ∧ R c.1.2 c'.1.2 ∧ c.2 = c'.2) (fun a c c' h => ?_)
    (Dealt.kept_below (Rel := R) (fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by cases h.1; cases h.2.1; rfl)
    (Whole.hosting_le F Z g (early' g ω) (fun w s _ s' _ => s = s' ∧ Steady ω C w s) (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl)
      (fun w s u s' u' z h => ?_) (fun w s u s' u' i r x h _ _ => ⟨h.1, fun j m => List.mem_cons_of_mem _ (h.2.1 j m), h.2.2⟩)
      fun w s u s' u' i r x y h ok _ => ?_)) _ _ _ ⟨rfl, ⟨rfl, rfl, good⟩, rfl⟩
  · rw [ending, ← h.2.1.1, Whole.Barred.verdict, verdictD, fixed_map, fixed_map]
    refine (congrArg (fun p : PMF Prop => p.map (fun b => decide b) true) ?_).le
    exact (only_true _).fixed_eq fun _ _ => rfl
  · rw [fixed_map, fixed_map]
    exact Whole.Barred.Masks.below_of_eq (by cases z <;> rfl) fun _ _ => ⟨rfl, h⟩
  · obtain ⟨rfl, st⟩ := h
    have id : (s i).secrets.id = i := (st.2 i).1 ▸ (st.2 i).2
    rw [fixed_map, fixed_map]
    exact Whole.Barred.Masks.below_of_eq ((congrArg (fun p => fixed g (Prog.via _ p)) (Whole.Barred.step_kind Z (s i) r y)).trans
      (Whole.Barred.Masks.act_early g (id.symm ▸ fun u => ok.1 (st.1 i u)) (id.symm ▸ (st.2 i).1) r _ fun _ => kind_noSign)) fun b m =>
      ⟨rfl, rfl, st.step _ i (Crew.mem_fixed (Proof.Text.leaves_via (Whole.step_secrets Z (s i) r y) _) g b m)⟩
theorem entry : (tabled F Z o C aim true).chance A ≤ (Box.game _ refused false).chance fun _ => (caller C aim A).via passed := by
  rw [chance_box]
  refine (Dealt.chance_playing ..).trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_))
  refine (Dealt.fixed_playing (last := fun a _ s => Whole.Barred.verdict F Z aim a s.1.log) ..).trans_le ?_
  rw [caller, Dealt.fixed_caller o g oracles _ A _ only_opening (world_name false) _
    (by rintro _ ⟨y, rfl⟩; exact (PMF.pure_map (·, none, [], []) _).symm)]
  refine avg_le_avg fun y m => ?_
  let R (s : Held F Z Unit) (s' : Held F Z Unit × Boxed F Z C) := ∃ l, s' = (s, none, l, []) ∧ Good C s.1.2.1
  have ora (x : Move (Whole.scheme F Z)) (s s') (G G' : _ → ℝ≥0∞) (hx : x.isOracle) (r : R s s')
      (le : ∀ r t t', R t t' → G (r, t) ≤ G' (r, t')) : avg (fixed g (Dealt.kept (tabledHost F Z C) (noting F Z Opens) x s)) G ≤
        avg (fixed g (stacked (Dealt.kept hostD (noting F Z Opens)) (fun y => world false (.inl y)) x s')) G' := by
    obtain ⟨l, rfl, good⟩ := r
    rcases x with (z | q) | _ | _ | _ <;> try cases hx
    all_goals exact (avg_pure ..).trans_le ((le _ _ _ ⟨_, rfl, good⟩).trans_eq (avg_pure ..).symm)
  refine staged_le R R ora (fun c s s' ⟨l, e, good⟩ => e ▸ ⟨rfl, fun k _ => ⟨rfl, l, rfl, good.filled _⟩⟩) ora
    (fun d s s' q ⟨l, e, good⟩ short => ?_) _ _ _ ⟨[], rfl, good_opening g y m⟩
  subst e
  exact ⟨short, (signing_early aim g (good.changed d _) ..).trans_eq (val_stacked g _ (ending aim) ..).symm⟩

/-! ## The late world, with masks as calls of their own -/
def masking : (x : Ask F Z C ⊕ Start F Z) → Boxed F Z C → Prog Flip Whole.Barred.Masks.Flip.Ans (Told F Z C x × Boxed F Z C)
  | .inl x, (some ω, l, s) => (fun r => (r.1, some ω, l, r.2)) <$> (hostF ω x s).via (routedF (masksOf l))
  | x, s => lift (world true x s)
theorem leave (p : Prog _ (Told F Z C) Bool) (s) : fixed g (p.serve (world true) s >>= fun r => pure r.1) true ≤
    fixed g ((p.serve masking s >>= fun r => pure r.1).via plain) true := by
  rw [Hop.via_bind, Hop.via_serve]
  refine (fixed_run _ _ (fun b _ => pure b) ..).trans_le (le_of_le_of_eq ?_ (fixed_run _ _ (fun b _ => pure b) ..).symm)
  refine le_of_eq (congrArg (val · _ p s) (funext₂ fun x s => ?_))
  obtain ⟨_ | ω, l, s⟩ := s <;> rcases x with x | ω' <;> try exact congrArg (fixed g) (Whole.Barred.Masks.lift_plain _).symm
  rw [world_named, masking, Hop.via_map, fixed_map, routed_plain, if_pos rfl, ← Whole.Barred.Masks.fixed_route]
  rcases x with c | ⟨x, r⟩
  · rw [Whole.Barred.Masks.down, serve_call, hostF, Whole.Barred.Masks.lift_plain]
  · rfl
theorem masking_named (ω : Start F Z) (l s f) (p : Prog _ (Whole.Barred.Masks.Ask.Ans F Z C) Bool) :
    fixed g (p.serve (fun x => stacked masking Whole.Barred.Masks.flip (.inl x)) ((some ω, l, s), f) >>= fun r => pure r.1) true ≤
      fixed (through (masksOf l) g) (p.serve (Whole.Barred.Masks.both ω) (s, mark (masksOf l) f) >>= fun r => pure r.1) true := by
  refine (fixed_run _ _ (fun b _ => pure b) ..).trans_le (le_of_le_of_eq ?_ (fixed_run _ _ (fun b _ => pure b) ..).symm)
  refine val_le_rel (fun u u' => ∃ s f, u = ((some ω, l, s), f) ∧ u' = (s, mark (masksOf l) f)) (fun a _ _ _ => le_refl (PMF.pure a true))
    (fun x _ _ G G' ⟨s, f, e, e'⟩ le => ?_) _ _ _ ⟨s, f, rfl, rfl⟩
  subst e e'
  rw [stacked, masking, Whole.Barred.Masks.both, fixed_map, fixed_map, routed_flip, serve_map, fixed_map, avg_map, avg_map, avg_map, avg_map]
  exact avg_le_avg fun y _ => le _ _ _ ⟨_, _, rfl, rfl⟩
theorem hit_iff {c : Conf F Z} (good : Good C c) (p) : Box.Hit (box F Z C) (startOf c) p ↔ Hits F C c.state ⟨p.2.1, p.2.2, p.1⟩ := by
  have id : (c.state p.2.1.party : Whole.State E).secrets.id = p.2.1.party := (good.2 _).2
  simp only [Box.Hit, Hits, Whole.Barred.Masks.Start.secrets, startOf]
  by_cases bad : p.2.1.party ∈ C
  · simp [bad]
  simp only [bad, if_false, not_false_iff, true_and, Option.some.injEq]
  generalize (c.state p.2.1.party : Whole.State E).secrets = s at id
  have none : Whole.Barred.Masks.pieces C s p.2.1 = [] ↔ Crew.needs C s.handle p.2.1 = ∅ := by
    simp only [List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem, Whole.Barred.Masks.mem_pieces, Crew.needs,
      Whole.Barred.Masks.gatePiece, Whole.Barred.Masks.approvalOf, id, Set.mem_ofPred_eq]
  refine (and_congr_right fun e => ?_).trans (and_congr_left' none)
  have all (j) (no : j ∉ C) : j ∉ p.2.1.crew.erase s.id ∧ j ∉ p.2.1.signers \ p.2.1.crew := by
    have := fun c => mt (Whole.Barred.Masks.mem_pieces C s (x := p.2.1) (c := c)).2 (by simp [e])
    exact ⟨fun m => this _ ⟨j, no, .inl ⟨m, rfl⟩⟩, fun m => this _ ⟨j, no, .inr ⟨m, rfl⟩⟩⟩
  rw [eq_comm, show Whole.Barred.Masks.keysAt F C s _ p.2.1 = ownKeys F s p.2.1 from Prod.ext (congrArg Crew.xorAll (funext fun j => ?_))
    (congrArg Crew.xorAll (funext fun j => ?_))]
  · exact ite_congr rfl (fun m => congrArg _ (if_pos (not_not.1 fun no => (all j no).1 m))) fun _ => rfl
  · exact ite_congr rfl (fun m => congrArg _ (if_pos (not_not.1 fun no => (all j no).2 m))) fun _ => rfl
theorem signing_late {c : Conf F Z} (good : Good C c) (κ n l q) :
    fixed (through l g) ((q.serve (Dealt.kept hostD (noting F Z Opens)) ((κ, c, ()), n) >>= fun r => ending aim r.1 r.2).serve
        (Whole.Barred.Masks.both (C := C) (startOf c)) ([], mark l fun _ => none) >>= fun r => pure r.1) true ≤
      val (fun x s => fixed g (Dealt.kept (aware (lateHost F Z C)) (noting F Z Opens) x s))
        (fun a s => fixed g (Whole.Barred.verdict F Z aim a s.1.2.1.log) true) q
        ((κ, c, { Crew.Late.start with touched := l.map fun q => (q.session, q.attempt) }, true, l), n) := by
  let ω := startOf c; let g' := through l g
  rw [← val_stacked g' _ (ending aim)]
  refine val_le_rel (fun s s' => ∃ κ, ∃ c : Conf F Z, ∃ n u v, s = (((κ, c, ()), n), u) ∧ s' = ((κ, c, v, true, l), n) ∧ Steady ω C c.log c.state ∧
    Same u v) (fun a _ _ h => ?_) (fun x _ _ G G' h le => ?_) _ _ _
    ⟨_, _, _, _, _, rfl, rfl, good, fun _ => Iff.rfl, fun x => ?_, fun x => ?_⟩
  · obtain ⟨κ, c, n, u, v, rfl, rfl, -⟩ := h
    rw [ending, Whole.Barred.verdict, verdictD, serve_map, bm, serve_via, fixed_bind, bind_true,
      Whole.Barred.Masks.fixed_still g' (h := fun y s => (oraD (.inl (.H y))).serve (Whole.Barred.Masks.both (C := C) ω) s) (s := u)
        (r := fun y => oraCell (.H y)) (fun y _ => (PMF.pure_map (·, u) _).symm) (only_true _), avg_map, fixed_map, map_true,
      (only_true _).fixed_eq (g := g') (g' := g) (f' := fun y => oraCell (.H y)) fun _ _ => rfl]
    refine avg_le_avg fun b _ => ?_
    show PMF.pure (decide b) true ≤ indB (decide b)
    cases decide b <;> simp [indB]
  · obtain ⟨κ, c, n, u, v, rfl, rfl, st, same⟩ := h
    have e : aware (lateHost F Z C) x (c, v, true, l) =
        (fun r => (r.1, r.2.1, r.2.2, true, l)) <$> (lateHost F Z C x (c, v)).via (routed l) := by
      rcases x with (_ | _) | _ | _ | _ <;> rfl
    rw [stacked, Dealt.kept, Dealt.kept, serve_map, hostD, Whole.hosting_serve, e, mm, mm, mm, fixed_map, fixed_map, fixed_routed,
      avg_map, avg_map]
    refine Whole.hosting_le F Z g' g' (fun w s (u : Unit × List Crew.Piece × Flips) s' v => s = s' ∧ Steady ω C w s ∧ Same u.2 v)
      (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl) (fun w s u s' v z h G G' le => ?_)
      (fun w s u s' u' i r x h _ _ => ⟨h.1, ⟨fun j m => List.mem_cons_of_mem _ (h.2.1.1 j m), h.2.1.2⟩, h.2.2⟩)
      (fun w s u s' v i r x y h ok hx G G' le => ?_) x _ _ _ _ ⟨rfl, rfl, st, same⟩
      fun r ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by cases h.1; cases h.2.1; exact le _ _ _ ⟨_, _, _, _, _, rfl, rfl, h.2.2⟩
    · obtain ⟨rfl, st, same⟩ := h
      simp only [serve_map, fixed_map, avg_map]
      exact Whole.Barred.Masks.ora_both g' ω st same z _ _ fun a b e => le _ _ ⟨e.1, rfl, st, e.2⟩
    · obtain ⟨rfl, st, same⟩ := h
      simp only [serve_map, fixed_map, avg_map]
      exact Whole.Barred.Masks.act_both g' ω same r (kind y) (fun _ => kind_noSign) _ _ fun a b e =>
        le _ _ ⟨congrArg Prod.fst e.1, congrArg (update s i ·.2) e.1, st.step _ i e.2.1, e.2.2⟩
  · simp [mark, Prod.ext_iff]
  · dsimp only [mark]; split_ifs <;> rfl
theorem arrive : (lazy Whole.Barred.Cells.dist (((caller C aim A).serve masking (none, [], []) >>= fun r => pure r.1).serve Whole.Barred.Masks.flip
    (fun _ => none) >>= fun r => pure r.1) (fun _ => none) true).toReal ≤ (late F Z o C aim false).chance A := by
  refine le_of_le_of_eq ?_ (Dealt.chance_playing ..).symm
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  refine le_of_le_of_eq ?_ (Dealt.fixed_playing (last := fun a _ s => Whole.Barred.verdict F Z aim a s.1.log) ..).symm
  have e : (((caller C aim A).serve masking (none, [], []) >>= fun r => pure r.1).serve Whole.Barred.Masks.flip (fun _ => none) >>=
      fun r => pure r.1) = (caller C aim A).serve (stacked masking Whole.Barred.Masks.flip) ((none, [], []), fun _ => none) >>= fun r => pure r.1 := by
    rw [serve_then, serve_serve_pair, bm, then_assoc]; rfl
  rw [e, caller, Dealt.fixed_caller o g oracles _ A _ only_opening (named := fun ω u => (named ω u.1, u.2))
    (fun ω u => by obtain ⟨⟨_ | _, l, s⟩, f⟩ := u <;> rfl) _
    (by rintro _ ⟨y, rfl⟩; exact (PMF.pure_map (·, (none, [], []), fun _ => none) _).symm)]
  refine avg_le_avg fun y m => ?_
  let R (s : Held F Z Unit × Boxed F Z C × Flips) (s' : Held F Z (Late × Bool × List Mask)) := ∃ κ c n l,
    s = (((κ, c, ()), n), (none, l, []), fun _ => none) ∧ s' = ((κ, c, Crew.Late.start, false, masksOf l), n) ∧ Good C c
  have ora (x : Move (Whole.scheme F Z)) (s s') (G G' : _ → ℝ≥0∞) (hx : x.isOracle) (r : R s s')
      (le : ∀ r t t', R t t' → G (r, t) ≤ G' (r, t')) :
      avg (fixed g (stacked (Dealt.kept hostD (noting F Z Opens)) (fun y => stacked masking Whole.Barred.Masks.flip (.inl y)) x s)) G ≤
        avg (fixed g (Dealt.kept (aware (lateHost F Z C)) (noting F Z Opens) x s')) G' := by
    obtain ⟨κ, c, n, l, rfl, rfl, good⟩ := r
    rcases x with (z | q) | _ | _ | _ <;> try cases hx
    all_goals exact (avg_pure ..).trans_le ((le _ _ _ ⟨_, _, _, _, rfl, rfl, good⟩).trans_eq (avg_pure ..).symm)
  refine staged_le R R ora (fun _ s s' ⟨κ, c, n, l, e, e', good⟩ => e ▸ e' ▸
    ⟨rfl, fun k _ => ⟨rfl, _, _, _, l, rfl, rfl, good.filled _⟩⟩) ora
    (fun d s s' q ⟨κ, c, n, l, e, e', good⟩ short => ?_) _ _ _ ⟨_, _, _, [], rfl, rfl, good_opening g y m⟩
  subst e e'
  have good := good.changed d κ
  have e : masksOf (Box.hits (S := box F Z C) (startOf ((dealt F Z C).changed d κ c)) l) =
      (masksOf l).filter fun q => decide (Hits F C ((dealt F Z C).changed d κ c).state q) :=
    (congrArg _ (List.filter_congr fun p _ => decide_eq_decide.2 (hit_iff good p))).trans (Eq.symm (by exact List.filter_map))
  refine ⟨short, (val_stacked g _ (ending aim) ..).trans_le ((masking_named ..).trans ((signing_late aim g good ..).trans_eq ?_))⟩
  erw [e]; rfl
end Masking
open Masking
theorem masks : Masks := fun near _ F Z o C _ aim A qH _ h => by
  have a := Masking.entry (C := C) aim A
  have b := near (Whole.Barred.Masks.box F Z C) (1 / 2 ^ 256) refused (fun _ => (caller C aim A).via passed) qH (by positivity) (Whole.Barred.Masks.box_fits F Z C)
    (calls_caller aim A fun x => (h x).1)
  have c := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (Proof.Text.lazy_of_fixed Whole.Barred.Cells.dist fun g => leave g (caller C aim A) (none, [], []))
  rw [Whole.Barred.Masks.flip_eq _ _ _ (fun _ => none) ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩, ← chance_box] at c
  rw [mul_one_div] at b
  exact a.trans (b.trans (add_le_add_left (c.trans (arrive aim A)) _))
end Graupel.Turns.Keys.WithTokens.Barred
