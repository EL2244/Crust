import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NamesBase
import MoulinMajority.Adaptive.Static.Proof.EndHom
/-! # Names: the game with its caller as a caller of `Ser` -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Moulin.Engine (nth)
variable {G : Setup} {Q Z Z' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## The game's code reads H through any route -/
def hooks (G : Setup) (g : (z : Ora) → Prog Z V z.Ans) : Hooks G (Prog Z V) := ⟨fun p => p.via g, fun _ => drawWideMask.via g, fun _ _ => pure⟩
def viaHom (G : Setup) (η : (z : Z) → Prog Z' V' (V z)) : Hom (StateT (State G) (Prog Z V)) (StateT (State G) (Prog Z' V')) where
  f p s := (p s).via η
  pure' _ := rfl
  bind' p _ := funext fun s => Common.via_bind η (p s) _
  map' _ p := funext fun s => Common.via_bind η (p s) _
section
variable (g : (z : Ora) → Prog Z V z.Ans) (η : (z : Z) → Prog Z' V' (V z))
theorem settle_via (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G,
    State.settle (hooks G fun z => (g z).via η) c p s = (State.settle (hooks G g) c p s).via η := by
  induction p with
  | done b => exact fun _ => rfl
  | fail => exact fun _ => rfl
  | send m k ih =>
    intro s; simp only [State.settle]
    cases s.runs[c]? <;> rfl
  | ask x k ih =>
    intro s; simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, Common.via_bind, hooks, Common.via_via]
      exact congrArg _ (funext fun y => ih y.1 y.2)
variable [Bad]
theorem enter_via (e : Entry G) (s : State G) : State.enter (hooks G fun z => (g z).via η) e s = (State.enter (hooks G g) e s).via η := by
  unfold State.enter
  dsimp only
  split <;> simp only [Common.via_bind, Common.via_map, Common.via_pure, hooks, Common.via_via] <;>
    exact congrArg _ (funext fun y => settle_via g η ..)
theorem online_via (x : OnlineMove G) (s : State G) :
    State.answer (hooks G fun z => (g z).via η) x s = (State.answer (hooks G g) x s).via η := by
  cases x with
  | ora z => simp only [State.answer, hooks, Common.via_map, Common.via_via]
  | look => rfl
  | next c r p =>
    simp only [State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.take s.tags (fun _ => False) r p with _ | y | y
    exacts [rfl, rfl, settle_via g η ..]
  | sign c ts m =>
    simp only [State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    dsimp only
    rw [Common.via_ite, settle_via]; rfl
omit [Bad] in
theorem open_via (c ts m) (s : State G) : State.open (hooks G fun z => (g z).via η) c ts m s = (State.open (hooks G g) c ts m s).via η := by
  simp only [State.open]
  rcases s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · rfl
  · rfl
  dsimp only
  rw [Common.via_ite, settle_via, Common.via_map]; rfl
theorem begin_via {μ μ'} (h : (viaHom G η).Carries μ μ') (j : Party G) (t : Task G) (w : World G) :
    begin μ' j t w = (viaHom G η).f (begin μ j t w) := by
  simp only [begin, (viaHom G η).bind', h.takes]
  congr 1
  funext b
  split_ifs
  exacts [h.settle .., ((viaHom G η).pure' _).symm]
theorem host_via {μ μ'} (h : (viaHom G η).Carries μ μ') (x : Move G) (z : GameState G) : host μ' x z = (host μ x z).via η := by
  unfold host
  rw [h.answer, Common.via_map]; rfl
end
/-- A move of the game with falls, through any route. -/
theorem move_via (g : (z : Ora) → Prog Z V z.Ans) (η : (z : Z) → Prog Z' V' (V z)) {μ μ'} (h : (viaHom G η).Carries μ μ') (x : Move G) (z : Stand G) :
    z.move (hooks G fun y => (g y).via η) μ' x = (z.move (hooks G g) μ x).via η := by
  let _ := Bad.of z.fallen
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [Stand.move, Common.via_map, host_via η h, begin_via η h, open_via]
  rfl

/-! ## The moves over a small type of calls -/
inductive Tiny (G : Setup) | side (z : Ora) | table (a b : Party G) | listed | known | dither (c : Fin 64)
abbrev Tiny.Ans : Tiny G → Type | side z => z.Ans | table .. => PairStreams | listed | known => Bool | dither _ => Pair
def tinyHooks (G : Setup) : Hooks G (Prog (Tiny G) Tiny.Ans) := hooks G fun z => call (Tiny.side z)
def tinyMode (G : Setup) [Bad] : Mode G (StateT (State G) (Prog (Tiny G) Tiny.Ans)) :=
  let μ := mode (tinyHooks G) fun _ _ _ => pure 0
  { μ with
    table := fun w z => call Tiny.listed >>= fun k =>
      if k then (·, z) <$> each G.n fun a => each G.n fun c => call (Tiny.table a c) else μ.table w z
    dither := fun w a z => call Tiny.known >>= fun k =>
      if k then (fun v => (nth v, z)) <$> each 64 fun c => call (Tiny.dither c) else μ.dither w a z }
def low (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) : (t : Tiny G) → Low G t.Ans
  | .side z => .ask (.inr z) .ret
  | .table a b => o.elim (pure 0) fun o => if (u.listed.lookup o.1.rid).isSome then up (tabled late u o.1.rid a b) else pure 0
  | .listed => pure (o.any fun o => (u.listed.lookup o.1.rid).isSome)
  | .known => pure (o.any fun o => (u.sown.lookup o.1).isSome)
  | .dither c => o.elim (pure 0) fun o => up ((ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2 c).under late u)
theorem carries [Bad] (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) :
    (viaHom G (low late u o)).Carries (tinyMode G) (fed late u o) := by
  have e : lowHooks G = hooks G fun z => (call (Tiny.side z)).via (low late u o) := rfl
  refine ⟨fun w => funext fun z => ?_, fun w a => funext fun z => ?_, fun _ _ => rfl, fun _ _ _ => rfl,
    fun x => funext fun z => (congrArg (State.enter · x z) e).trans (enter_via ..),
    fun x => funext fun z => (congrArg (State.answer · x z) e).trans (online_via ..)⟩
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Common.via_bind, Common.via_call, low, Option.any_some, pure_bind, Option.filter_some]
      cases v : (u.listed.lookup o.1.rid).isSome with
      | false => rfl
      | true => simp only [if_true, Option.elim, Common.via_map, Common.via_each, Common.via_call, low, up, v, tabled]
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Common.via_bind, Common.via_call, low, Option.any_some, pure_bind, Option.filter_some]
      cases (u.sown.lookup o.1).isSome with
      | false => rfl
      | true => simp only [if_true, Option.elim, Common.via_map, Common.via_each, Common.via_call, low, up]
/-- A move over the small type of calls. -/
def tiny (x : Move G) (z : Stand G) : Prog (Tiny G) Tiny.Ans (x.Reply × Stand G) := letI := Bad.of z.fallen; z.move (tinyHooks G) (tinyMode G) x
def embed (o : Option (Sown G × Dig)) : (t : Tiny G) → Prog (Ser G) Ser.Ans t.Ans
  | .side z => .ask (.side z) .ret
  | .table a b => o.elim (pure 0) fun o => .ask (.table o.1.rid a b) .ret
  | .listed => o.elim (pure false) fun o => .ask (.listed o.1.rid) .ret
  | .known => o.elim (pure false) fun o => .ask (.known o.1) .ret
  | .dither c => o.elim (pure 0) fun o => ditherAt o.1.i <$> .ask (.aid (.dither o.1 o.2 c)) .ret
theorem embed_low (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) (t : Tiny G) :
    (embed o t).serve (ser late) u = (·, u) <$> low late u o t := by
  cases t with
  | side z => rfl
  | table a b =>
    cases o with
    | none => rfl
    | some o => exact Common.serve_call (ser late) (.table o.1.rid a b) u
  | listed => cases o <;> rfl
  | known => cases o <;> rfl
  | dither c =>
    cases o with
    | none => rfl
    | some o =>
      refine (Common.serve_map ..).trans ((congrArg _ (Common.serve_call (ser late) (.aid (.dither o.1 o.2 c)) u)).trans ?_)
      have : (Aid.dither o.1 o.2 c).under late u = (·, u) <$> (Prod.fst <$> (Aid.dither o.1 o.2 c).under late u) := by
        simp only [Aid.under, Aid.serve]
        cases late <;> cases u.sown.lookup o.1 <;>
          simp only [Bool.false_eq_true, if_false, if_true, Option.elim, Option.isSome_none, Option.isSome_some, map_pure, Functor.map_map]
      show _ <$> up _ = _ <$> up _
      rw [this]; simp only [up, Common.via_map, Functor.map_map]

/-! ## The layer -/
def moved (o : Option (Sown G × Dig)) : (x : Act G) → Stand G → Prog (Ser G) Ser.Ans (x.Reply × Stand G)
  | .move (.online (.ora y)), z => .ask (.ora y) fun r => .ret (r, z)
  | .move x, z => (tiny x z).via (embed o)
  | .fall j, z => pure (if z.May j then (some (z.history j), z.without j) else (none, z))
def unrolled : (x : Call G) → Stand G → Prog (Ser G) Ser.Ans (x.Ans × Stand G)
  | .inl x, z => moved x.2 x.1 z
  | .inr x, z => .ask (.aid x) fun r => .ret (r, z)
variable {ω : Type} {ver : ω → Stand G → X Bool}
def verdict (ver : ω → Stand G → X Bool) (w : ω) (z : Stand G) : Prog (Ser G) Ser.Ans Bool := (ver w z).via fun y => .ask (.side y) .ret
def unroll (G : Setup) (ver : ω → Stand G → X Bool) : Common.Layer Unit (Call.Ans (G := G)) ω Unit (Ser.Ans (G := G)) Bool where
  σ := Stand G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (pure ((), Stand.init))
  host x s := alone (unrolled x s)
  last w s := alone (verdict ver w s)
theorem unroll_run (B : Unit → Calls G ω) :
    (unroll G ver).run B () = (B ()).serve unrolled Stand.init >>= fun r => verdict ver r.1 r.2 := by
  rw [← aside_only (unroll G ver).ν (_ >>= _)]
  simp only [MoulinMajority.Sealed.alone, Common.via_bind, Common.via_serve]; rfl
theorem nested (late : Bool) (x : Call G) (s : Stand G × Shelf G) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (unrolled x s.1).serve (ser late) s.2 = lazyHost late x s := by
  rcases x with ⟨x | j, o⟩ | x
  · let _ := Bad.of s.1.fallen
    have e : (tiny x s.1 |>.via (embed o)).serve (ser late) s.2 = (·, s.2) <$> s.1.move (lowHooks G) (fed late s.2 o) x := by
      rw [Common.serve_via, serve_at (embed_low late s.2 o)]
      exact congrArg _ (move_via _ _ (carries late s.2 o) x s.1).symm
    have e' : (moved o (.move x) s.1).serve (ser late) s.2 = (·, s.2) <$> s.1.move (lowHooks G) (fed late s.2 o) x := by
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
      exacts [e, e, e, e, rfl, e, e, e]
    show _ <$> (moved o (.move x) s.1).serve (ser late) s.2 = _ <$> _
    rw [e', Functor.map_map]
  · rfl
  · show _ <$> (up (x.under late s.2) >>= fun r => pure ((r.1, s.1), r.2)) = _ <$> _
    rw [bind_pure_comp, Functor.map_map]
theorem unroll_chance (late : Bool) (B : Unit → Calls G ω) : (lazily G ver late).chance B = (serGame G late).chance ((unroll G ver).run B) := by
  rw [lazily, serGame, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, pure_bind, unroll_run, Common.serve_seq, Common.serve_serve_pair, nested, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  have e := serve_at (h := fun x s => Prog.serve (ser late) (.ask (Ser.side x) .ret) s) (g := fun y => (.ask (.inr y) .ret : Low G _)) (s := r.2.2)
    (fun _ => rfl) (ver r.1 r.2.1)
  rw [verdict, Common.serve_via]
  exact ((congrArg (· >>= _) e).trans ((bind_map_left ..).trans (bind_pure _))).symm

/-! ## What the calls name -/
theorem few_same {f : Q → Option β} {p : Prog Q R α} {n : ℕ} : ∀ {S}, Few f p S n → MoulinMajority.Sealed.Few f p S n := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h r => ih r (h r)
/-- The calls that a move makes. -/
def Inside : Ser G → Prop | .side _ | .table .. | .listed _ | .known _ | .aid (.dither ..) => True | _ => False
theorem only_embed (o : Option (Sown G × Dig)) (p : Prog (Tiny G) Tiny.Ans α) : Only Inside (p.via (embed o)) := by
  refine Only.via (fun t => ?_) p
  cases t <;> cases o <;> first | exact ⟨trivial, fun _ => trivial⟩ | trivial
theorem only_moved (o : Option (Sown G × Dig)) (x : Act G) (z : Stand G) :
    Only (fun y => Inside y ∨ x.isOra ∧ ∃ w, y = .ora w) (moved o x z) := by
  rcases x with x | j
  swap; · trivial
  have e := (only_embed o (tiny x z)).mono fun y (u : Inside y) => (.inl u : _ ∨ (Act.move x).isOra ∧ ∃ w, y = .ora w)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
  exacts [e, e, e, e, ⟨.inr ⟨rfl, _, rfl⟩, fun _ => trivial⟩, e, e, e]
theorem only_verdict (w : ω) (z : Stand G) : Only (fun y => ∃ c, y = Ser.side c) (verdict ver w z) := by
  unfold verdict
  refine Only.via (fun y => ?_) _
  exact ⟨⟨y, rfl⟩, fun _ => trivial⟩
/-- These calls are not marked, read no cell and name nothing. -/
theorem Inside.plain {y : Ser G} (v : Inside y) : y.marked = false ∧ y.barred = false ∧ y.rid = none ∧ y.sown = none := by
  rcases y with y | _ | _ | _ | _ | _
  · cases y <;> first | exact v.elim | exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals first | exact v.elim | exact ⟨rfl, rfl, rfl, rfl⟩
theorem unroll_plain {B : Unit → Calls G ω} {M : ℕ} (h : Blind B M) : Plain ((unroll G ver).run B) M := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [unroll_run]
  · refine only_iff.2 ((Only.serve (fun x s u => ?_) _ _ (only_iff.1 h.cells)).bind fun r => (only_verdict ..).mono ?_)
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩)
      exacts [v.plain.2.1, rfl]
    · refine ⟨?_, fun _ => trivial⟩
      cases x with
      | cell c =>
        cases c with
        | base x => cases x <;> first | exact decide_eq_false id | cases u
        | _ => first | exact decide_eq_false id | cases u
      | _ => rfl
  · refine MoulinMajority.Sealed.Few.serve (fun x s => ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ (few_same h.rids)
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩) b m
      · rw [v.plain.2.2.1] at m; cases m
      · cases m
    · refine ⟨fun b m => ?_, fun _ => trivial⟩
      cases x <;> exact m
  · refine MoulinMajority.Sealed.Few.serve (fun x s => ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ (few_same h.sown)
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩) b m
      · rw [v.plain.2.2.2] at m; cases m
      · cases m
    · refine ⟨fun b m => ?_, fun _ => trivial⟩
      cases x <;> exact m

/-! ## Gains -/
theorem unroll_own (B : Unit → Calls G ω) : (unroll G ver).Own Call.marked (onBelow Ser.marked) B 0 := by
  have grow (p : Calls G ω) : ∀ s n n', (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n → n ≤ n' →
      (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n' := fun _ _ _ h l => Pass.mine_mono h l
  have mine (p : Calls G ω) : ∀ s, (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s 0 := by
    induction p with
    | ret a => exact fun s => quiet_alone ((only_verdict a s).mono (by rintro _ ⟨_, rfl⟩; rfl))
    | draw q k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Common.Layer.Mine
      split
      · exact fun r => ih r s
      rename_i u
      refine Law.spends_of_calls (quiet_alone ?_) le_rfl fun r m v => ?_
      · rcases x with ⟨x, o⟩ | x
        · refine (only_moved o x s).mono ?_
          rintro y (v | ⟨v, -⟩)
          exacts [v.plain.1, (u v).elim]
        · exact ⟨by cases x <;> first | rfl | exact (u rfl).elim, fun _ => trivial⟩
      · exact grow _ _ _ _ (ih r.1 r.2) v
  exact fun _ => mine _ _
theorem unroll_profile : (unroll G ver).Profile Call.marked Ser.marked id := fun x s u => by
  rcases x with ⟨x | j, o⟩ | x
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> try cases u
    exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
  · cases u
  · refine ⟨.ask (.inl (.aid x)) .ret, rfl, fun k => And.intro ?_ ⟨le_rfl, fun _ => trivial⟩⟩
    cases x <;> first | rfl | cases u
theorem unrolls : Unrolls := fun G _ ver B v _ hv h =>
  ⟨(unroll G ver).run B, v.under id 0, fun late => unroll_chance late B, unroll_plain h,
    (tools.passes _ _ _ _ _ _ _ _ (unroll G ver) _ _ id unroll_profile).1 ⟨Stand.init⟩ B v 0 (unroll_own B) hv, rfl, rfl⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Naming
