import Graupel.Turns.Crew.Proof.BoxTop
import Graupel.Turns.Keys.Proof.Tokens.BarredOpenersBox
/-! # After key generation, Graupel with tokens: the openers of a session stay hidden until it is open -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (lazy_of_fixed serve_const serve_then map_then then_assoc)
open Graupel.Turns.Crew (Mask Name Late Only only_true mem_fixed)
open Graupel.Turns.Whole.Barred (Cells Here Aim oracles ownCell oraCell kind)
open Graupel.Turns.Whole.Barred.Hidden hiding caller few_caller late_eq
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {α β γ δ : Type}

/-- Two distributions give one mean to functions that agree on related values. -/
def Even (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  ∀ G G' : _ → ℝ≥0∞, (∀ a b, Rel a b → G a = G' b) → avg p G = avg q G'
theorem Even.tied {Rel : α → β → Prop} {p q} (h : Tied Rel p q) : Even Rel p q := fun G G' e => by
  obtain ⟨φ, rfl, k⟩ := h
  rw [avg_map]; exact le_antisymm (avg_le_avg fun y m => (e _ _ (k y m)).le) (avg_le_avg fun y m => (e _ _ (k y m)).ge)
theorem Even.pure {Rel : α → β → Prop} {a b} (h : Rel a b) : Even Rel (.pure a) (.pure b) := .tied (.pure h)
theorem Even.map {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p q} (h : Even Rel p q) {f : α → γ} {f' : β → δ}
    (e : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Even Rel' (p.map f) (q.map f') := fun G G' u => by
  rw [avg_map, avg_map]; exact h _ _ fun a b r => u _ _ (e a b r)
variable {g : (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω} {o : Origin}

variable (F Z C guard) in
abbrev drawnFirst : Host F Z Late := Whole.hosting F Z (Whole.Barred.Late.answer F C)
  fun r x s _ => Whole.Barred.Late.act F Z C guard r (kind x) s
theorem even_moves {c c' : Conf F Z} {u v b} (e : c.log = c'.log) (h : Rel g c.log c.state u c'.state (v, b)) (x) :
    Even (fun a y => a.1 = y.1.1 ∧ a.2.1.log = y.1.2.1.log ∧ Rel g a.2.1.log a.2.1.state a.2.2 y.1.2.1.state (y.1.2.2, y.2))
      (fixed (pull g) (drawnFirst F Z C guard x (c, u))) (run g guard ω (moves F Z C x (c', v)) b) := by
  obtain ⟨w, s, _⟩ := c
  obtain ⟨_, s', _⟩ := c'
  cases e
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine (fixed_map ..).symm ▸ (run_map ..).symm ▸ (Even.tied (tied_oracle h z)).map fun a y k => ⟨k.1, rfl, k.2⟩
  · rw [drawnFirst, moves, Whole.hosting_step, Whole.hosting_step]
    dsimp only
    split_ifs with ok
    swap; · exact .pure ⟨rfl, rfl, h⟩
    erw [fixed_map, run_map, ← h.same i x]
    cases Whole.input Z (s i : Whole.State E).secrets x with
    | none =>
      refine Even.map (.pure (Rel := fun a y => a = _ ∧ y = _) ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      have := h.refused (.step i r x Whole.Output.refused [])
      rw [← update_eq_self i s, ← update_eq_self i s'] at this
      exact ⟨rfl, rfl, this⟩
    | some y =>
      exact (Even.tied (tied_step h ok fun _ => Whole.Barred.kind_noSign)).map fun a y k =>
        ⟨congrArg (fun v => some (v, [])) k.1, congrArg (fun v => w.add (.step i r x v [])) k.1, k.2⟩
  · exact .pure ⟨rfl, rfl, h⟩
  · exact x.elim
theorem Idle.rel {c : Conf F Z} (h : Idle F Z C c) {l : List Mask} (hit : ∀ q ∈ l, Hits F C c.state q) :
    let t := l.map fun q => (q.session, q.attempt)
    Rel g c.log c.state { Crew.Late.start with touched := t } c.state ({ blank with touched := t }, []) := by
  obtain ⟨e, d, h⟩ := h
  refine ⟨fun i m => ?_, funext fun i => ?_, by simp [Crew.Hidden.Hid.late, Crew.Late.start, blank], fun i => _, fun _ => none,
    fun _ => rfl, fun i => (h i).1, fun _ _ _ _ => rfl, fun i _ _ _ _ _ _ _ u => ?_, nofun, fun _ _ => False.elim, fun x a m => .inl ?_⟩
  · rw [Log.Corrupt, e]; exact List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩
  · obtain ⟨-, -, -, run, batch⟩ := h i
    generalize (c.state i : Whole.State E) = s at run batch ⊢
    obtain ⟨_, _, _, _⟩ := s
    cases run; cases batch; rfl
  · rw [(h i).2.2.2.1] at u; cases u
  · obtain ⟨q, k, ⟨⟩⟩ := List.mem_map.1 m
    exact fun y n => by rw [(hit q k).2.1] at n; cases n

variable (g) in
/-- Before the change the two sides hold the same idle parties. After it they are related as without stages, at the table
that the hosts read. -/
inductive Link : Staged (Dealt.Held (Whole.scheme F Z) (Late × Bool × List Mask) Whole.Pass.Entry) →
    Staged (Dealt.Held (Whole.scheme F Z) (Hid × Bool × List Mask) Whole.Pass.Entry) → List Name → Prop
  | early {t κ c l n n'} : Idle F Z C c →
      Link (t, none, (κ, c, Crew.Late.start, false, l), n) (t, none, (κ, c, blank, false, l), n') []
  | late {f κ c c' u v l n n' b} : c.log = c'.log → Rel (shifted l g) c.log c.state u c'.state (v, b) →
      Link (none, some f, (κ, c, u, true, l), n) (none, some f, (κ, c', v, true, l), n') b
variable (F Z C) in
def touching (g : Conf F Z) (u : Late × Bool × List Mask) : Late × Bool × List Mask :=
  let l := u.2.2.filter fun q => decide (Hits F C g.state q)
  ({ u.1 with touched := l.map fun q => (q.session, q.attempt) }, true, l)
theorem even_move {s t b} (h : Link g s t b) (x) : Even (fun a y => a.1 = y.1.1 ∧ Link g a.2 y.1.2 y.2)
    (fixed (pull g) ((dealt F Z C).hosted o (aware (drawnFirst F Z C guard)) (noting F Z Opens) (touching F Z C) x s))
    (run g guard ω ((dealt F Z C).hosted o (boxed F Z C) (noting F Z Opens) (marked F Z C) x t) b) := by
  rcases h with @⟨t, κ, c, l, n, n', h⟩ | @⟨f, κ, c, c', u, v, l, n, n', b, e, h⟩ <;> rcases x with (x | d) | k
  · simp only [staged]
    split_ifs with w
    swap; · exact .pure ⟨rfl, .early h⟩
    obtain ⟨z | q, rfl⟩ : ∃ z, x = .oracle z := by cases x <;> first | exact ⟨_, rfl⟩ | simp [Move.isOracle] at w
    · cases z <;> exact Even.pure (a := (_, _)) (b := ((_, _), _)) ⟨rfl, .early h⟩
    · exact Even.pure (a := (_, _)) (b := ((_, _), _)) ⟨rfl, .early h⟩
  · cases t
    · exact .pure ⟨rfl, .late rfl ((h.changed d κ).rel fun q m => of_decide_eq_true (List.mem_filter.1 m).2)⟩
    · exact .pure ⟨rfl, .early h⟩
  · cases t
    · exact .pure ⟨rfl, .early h⟩
    · exact fun G G' u => (avg_bind ..).trans (Eq.trans (congrArg (avg _) (funext fun k => Even.pure (a := (_, _)) (b := ((_, _), _))
        (Rel := fun a y => a.1 = y.1.1 ∧ Link g a.2 y.1.2 y.2) ⟨rfl, .early (h.filled _)⟩ G G' u)) (avg_bind ..).symm)
  · have right : boxed F Z C x (c', v, true, l) =
        (fun r => (r.1, r.2.1, r.2.2, true, l)) <$> (moves F Z C x (c', v)).via (listed l) := by
      rcases x with (_ | _) | _ | _ | _ <;> rfl
    simp only [staged, Dealt.kept]
    rw [if_pos (.inl ⟨rfl, rfl⟩), if_pos (.inl ⟨rfl, rfl⟩), aware_signing, right, fixed_map, fixed_map, fixed_map, run_map, run_map,
      run_map, fixed_routed, run_listed, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact (even_moves e h x).map fun a y k => ⟨k.1, .late k.2.1 k.2.2⟩
  · exact .pure ⟨rfl, .late e h⟩
  · exact .pure ⟨rfl, .late e h⟩
theorem run_plain {p : Here α} (h : Only NotName p) (b) : run g guard ω (up p) b = (fixed (pull g) p).map (·, b) := by
  rw [up, run_via, only_same h seen_pull]
variable (aim : Aim F Z α)
theorem even_serve (q : Prog _ (Reply o (Whole.Moves F Z) Shift) α) : ∀ {s t b}, Link g s t b →
    fixed (pull g) (q.serve ((dealt F Z C).hosted o (aware (drawnFirst F Z C guard)) (noting F Z Opens) (touching F Z C)) s >>= fun r =>
      ended false (fun a s => Whole.Barred.verdict F Z aim a s.1.2.1.log) r.1 r.2) true =
    (run g guard ω (q.serve ((dealt F Z C).hosted o (boxed F Z C) (noting F Z Opens) (marked F Z C)) t >>= fun r =>
      ended false (fun a s => up (Whole.Barred.verdict F Z aim a s.1.2.1.log)) r.1 r.2) b).map Prod.fst true := by
  induction q with
  | ret a =>
    rintro _ _ _ (h | ⟨e, -⟩)
    · exact congrArg (fun q : PMF Bool => q true) (PMF.pure_map Prod.fst (false, _)).symm
    refine congrArg (fun q : PMF Bool => q true) ((fixed_map ..).trans (Eq.symm ((congrArg _ (run_map ..)).trans ?_)))
    dsimp only
    rw [run_plain (p := Whole.Barred.verdict ..) (Only.map ((only_true _).via fun y _ => (quiet_ora (.H y)).2)), PMF.map_comp,
      PMF.map_comp, e]
    rfl
  | draw q k ih =>
    exact fun h => (bind_true ..).trans (Eq.trans (congrArg _ (funext fun y => ih y h))
      ((congrArg (fun q : PMF Bool => q true) (PMF.map_bind ..)).trans (bind_true ..)).symm)
  | ask x k ih =>
    intro s t b h
    refine (congrArg (fixed _ · true) (then_assoc ..)).trans (Eq.trans ?_ (congrArg (fun p => (run g guard ω p b).map Prod.fst true)
      (then_assoc ..)).symm)
    rw [fixed_bind, bind_true, run_bind, PMF.map_bind, bind_true]
    refine even_move h x _ _ ?_
    rintro ⟨r, s⟩ ⟨⟨_, t⟩, b⟩ ⟨⟨⟩, h⟩
    exact ih r h
theorem late_eq (guard : Bool) (A : Caller F Z o α) :
    (late F Z o C aim guard).chance A = (Crew.Sealed.game (box F Z C) false guard).chance (caller F Z C o aim A) := by
  refine (chance_gameOf ..).trans ?_
  rw [Crew.Sealed.game, chance_on, placed (F := F) (Z := Z) (C := C)]
  have same (g : (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _) (ω) :
      fixed (pull g) (played F Z o C aim (Crew.Late.start, false, []) (aware (drawnFirst F Z C guard)) (touching F Z C) A) true =
        (run g guard ω (caller F Z C o aim A ω) []).map Prod.fst true := by
    have start : (dealt F Z C).begun (N := Whole.Pass.Entry) C (fun z => up (F := F) (Z := Z) (C := C) (oracles z)) (blank, false, []) =
        (fun y => (y.1, some (), none, (y.2.2.2.1.1, y.2.2.2.1.2.1, blank, false, ([] : List Mask)), [])) <$>
          up ((dealt F Z C).begun (N := Whole.Pass.Entry) C oracles (Crew.Late.start, false, ([] : List Mask))) := by
      simp only [Dealt.begun, up, Hop.via_map, Proof.Text.via_twice, Proof.Text.map_twice]
    rw [played, caller, play, play, start, map_then, fixed_bind, run_bind,
      run_plain (p := Dealt.begun ..) (Only.map ((only_true _).via ?_)), PMF.map_bind, bind_true, bind_true, avg_map]
    · refine le_antisymm (avg_le_avg fun y m => ?_) (avg_le_avg fun y m => ?_) <;>
        obtain ⟨_, _, h, e⟩ := mem_fixed (leaves_begun oracles _) _ y m <;> obtain ⟨y, _⟩ := y <;> obtain rfl := e
      exacts [(even_serve aim _ (.early h)).le, (even_serve aim _ (.early h)).ge]
    · rintro (z | q) -
      exacts [(quiet_ora z).2, (quiet_own _).2]
  refine congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => le_of_eq ?_) (lazy_of_fixed _ fun g => ge_of_eq ?_))
  all_goals
    rw [fixed_placed, play, map_then]
    refine Eq.trans ?_ ((congrArg (fun q : PMF Bool => q true) (fixed_bind ..)).trans (bind_true ..)).symm
    refine (avg_const ..).symm.trans (congrArg (avg _) (funext fun ω => (same g ω).trans ?_))
    rw [serve_const, map_then]
    exact congrArg (fun q : PMF Bool => q true) (fixed_map ..).symm
theorem openers : Openers := fun _ F Z o C _ aim A qH M h => by
  have := (Crew.Sealed.near (box F Z C) (1 / 2 ^ 384) (caller F Z C o aim A) _ (by positivity) fits (few_caller aim h)).2
  rw [late_eq aim, late_eq aim]
  refine this.trans_eq ?_
  rw [show (2 : ℝ) ^ 384 = 2 ^ 383 * 2 from pow_succ ..]
  generalize (2 : ℝ) ^ 383 = y
  push_cast; ring
end Graupel.Turns.Keys.WithTokens.Barred
