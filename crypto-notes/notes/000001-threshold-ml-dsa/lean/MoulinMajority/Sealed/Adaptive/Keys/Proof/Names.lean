import MoulinMajority.Sealed.Adaptive.Keys.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Proof.Names
/-! # Names: listed run keys and seeds of batches are hidden until their release

The game with late names and its caller are a caller of `Naming.Ser`, with the further cells as private oracles. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sealed.Naming hiding Tiny tinyHooks tinyMode tiny low carries embed embed_low moved unrolled verdict unroll unroll_run nested unroll_chance
  Inside only_embed only_moved only_verdict unroll_plain unroll_own unroll_profile settle_via enter_via online_via toNames Handle Names Held Kept Inside.plain
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Moulin.Engine (nth)
variable {G : Setup} {Q Q' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## The game's code reads H and its wide integers through any route -/
def widened (G : Setup) (g : (z : Ora) → Prog Z V z.Ans) (w : Prog Z V Vals) : Hooks G (Prog Z V) := ⟨fun p => p.via g, fun _ => w, fun _ _ => pure⟩
section
variable (g : (z : Ora) → Prog Z V z.Ans) (w : Prog Z V Vals) (η : (z : Z) → Prog Z' V' (V z))
theorem settle_via (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G,
    State.settle (widened G (fun z => (g z).via η) (w.via η)) c p s = (State.settle (widened G g w) c p s).via η := by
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
      simp only [Option.elim, Common.via_bind, widened, Common.via_via]
      exact congrArg _ (funext fun y => ih y.1 y.2)
variable [Bad]
theorem enter_via (e : Entry G) (s : State G) :
    State.enter (widened G (fun z => (g z).via η) (w.via η)) e s = (State.enter (widened G g w) e s).via η := by
  unfold State.enter
  dsimp only
  split <;> simp only [Common.via_bind, Common.via_map, Common.via_pure, widened] <;>
    exact congrArg _ (funext fun y => settle_via g w η ..)
theorem online_via (x : OnlineMove G) (s : State G) :
    State.answer (widened G (fun z => (g z).via η) (w.via η)) x s = (State.answer (widened G g w) x s).via η := by
  cases x with
  | ora z => simp only [State.answer, widened, Common.via_map, Common.via_via]
  | look => rfl
  | next c r p =>
    simp only [State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.take s.tags (fun _ => False) r p with _ | y | y
    exacts [rfl, rfl, settle_via g w η ..]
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
end

/-! ## The moves over a small type of calls -/
inductive Tiny (G : Setup) | side (z : Ora) | table (a b : Party G) | listed | known | dither (c : Fin 64) | wide
abbrev Tiny.Ans : Tiny G → Type | side z => z.Ans | table .. => PairStreams | listed | known => Bool | dither _ => Pair | wide => Vals
def tinyMode (G : Setup) [Bad] : Mode G (StateT (State G) (Prog (Tiny G) Tiny.Ans)) :=
  let μ := mode (widened G (fun z => call (Tiny.side z)) (call Tiny.wide)) fun _ _ _ => pure 0
  { μ with
    table := fun w z => call Tiny.listed >>= fun k =>
      if k then (·, z) <$> each G.n fun a => each G.n fun c => call (Tiny.table a c) else μ.table w z
    dither := fun w a z => call Tiny.known >>= fun k =>
      if k then (fun v => (nth v, z)) <$> each 64 fun c => call (Tiny.dither c) else μ.dither w a z }
/-- The cell of the streams from a to b in a key run. -/
def keyCell (u : Shelf G) (rid : Dig) (a b : Party G) : Low G PairStreams :=
  if u.Listed rid (pairOf a b) ∧ ¬ Opened u.fallen (pairOf a b) then peek (.flow rid a b) else peek (.idle rid a b)
def low (late : Bool) (u : Shelf G × Used G) (o : Context G) : (t : Tiny G) → Low G t.Ans
  | .side z => .ask (.inr z) .ret
  | .table a b => o.elim (pure 0) fun o => if o.2.2 then keyCell u.1 o.1.rid a b else
      if (u.1.listed.lookup o.1.rid).isSome then up (tabled late u.1 o.1.rid a b) else pure 0
  | .listed => pure (o.any fun o => (u.1.listed.lookup o.1.rid).isSome)
  | .known => pure (o.any fun o => ¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome)
  | .dither c => o.elim (pure 0) fun o => up ((ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2.1 c).under late u.1)
  | .wide => (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
theorem carries [Bad] (late : Bool) (u : Shelf G × Used G) (o : Context G) :
    (viaHom G (low late u o)).Carries (tinyMode G) (fed late u o) := by
  have e : (⟨down, fun _ => low late u o .wide, fun _ _ => pure⟩ : Hooks G (Low G)) =
      widened G (fun z => (call (Tiny.side z)).via (low late u o)) ((call Tiny.wide).via (low late u o)) := by
    rw [Common.via_call]; rfl
  refine ⟨fun w => funext fun z => ?_, fun w a => funext fun z => ?_, fun _ _ => rfl, fun _ _ _ => rfl,
    fun x => funext fun z => (congrArg (State.enter · x z) e).trans (enter_via ..),
    fun x => funext fun z => (congrArg (State.answer · x z) e).trans (online_via ..)⟩
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Common.via_bind, Common.via_call, low, Option.any_some, pure_bind, Option.filter_some]
      cases v : (u.1.listed.lookup o.1.rid).isSome with
      | false => rfl
      | true => simp only [if_true, Option.elim, Common.via_map, Common.via_each, Common.via_call, low, v, tabled, keyCell]
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Common.via_bind, Common.via_call, low, Option.any_some, pure_bind, Option.filter_some]
      cases decide (¬ o.2.2 ∧ (u.1.sown.lookup o.1).isSome) with
      | false => rfl
      | true => simp only [if_true, Option.elim, Common.via_map, Common.via_each, Common.via_call, low, up]
/-- A move over the small type of calls. -/
def tiny (x : Move G) (z : Stand G) : Prog (Tiny G) Tiny.Ans (x.Reply × Stand G) := letI := Bad.of z.fallen
  (z.late (.move x)).move (hooks G fun z => call (Tiny.side z)) (tinyMode G) x
abbrev Both (G : Setup) := Prog (Ser G ⊕ Extra G) (Two Ser.Ans Extra.Ans)
def toSer (x : Ser G) : Both G x.Ans := .ask (.inl x) .ret
def toExtra (x : Extra G) : Both G x.Ans := .ask (.inr x) .ret
/-- The moves read the listed parties and the fallen ones from the copy c. -/
def embed (c : Shelf G) (l : Used G) (o : Context G) : (t : Tiny G) → Both G t.Ans
  | .side z => toSer (.side z)
  | .table a b => o.elim (pure 0) fun o => if o.2.2 then
      (if c.Listed o.1.rid (pairOf a b) ∧ ¬ Opened c.fallen (pairOf a b) then toExtra (.flow o.1.rid a b) else toExtra (.idle o.1.rid a b))
    else toSer (.table o.1.rid a b)
  | .listed => o.elim (pure false) fun o => toSer (.listed o.1.rid)
  | .known => o.elim (pure false) fun o => if o.2.2 then pure false else toSer (.known o.1)
  | .dither k => o.elim (pure 0) fun o => ditherAt o.1.i <$> toSer (.aid (.dither o.1 o.2.1 k))
  | .wide => (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ l).elim (drawWideMask.via fun z => toSer (.side z)) fun o =>
      wideOf <$> toExtra (.wide o.1.i o.1.s o.2.1)
/-- The places of the cells, in the other order. -/
def place : Extra G ⊕ Cell G ⊕ Ora → (Cell G ⊕ Extra G) ⊕ Ora | .inl c => .inl (.inr c) | .inr (.inl c) => .inl (.inl c) | .inr (.inr z) => .inr z
def back : (z : Extra G ⊕ Cell G ⊕ Ora) → Below G (place z) → Two Extra.Ans (Sealed.Below G) z | .inl _, y | .inr (.inl _), y | .inr (.inr _), y => y
def ren (z : Extra G ⊕ Cell G ⊕ Ora) : Low G (Two Extra.Ans (Sealed.Below G) z) := back z <$> call (place z)
def ser' (late : Bool) (x : Ser G ⊕ Extra G) (u : Shelf G) : Low G (Two Ser.Ans Extra.Ans x × Shelf G) := (Hop.under Extra.Ans (ser late) x u).via ren
theorem ren_up (p : Cells G α) : (second (V₀ := Extra.Ans) (Sealed.up p)).via ren = up p := by
  simp only [second, Sealed.up, Common.via_via]; rfl
theorem ser_aid (late : Bool) (x : Aid G) (u : Shelf G) : ser' late (.inl (.aid x)) u = up (x.under late u) := ren_up _
/-- The listed parties and the fallen ones. -/
def copy (u : Shelf G) : Shelf G := { listed := u.listed, fallen := u.fallen }
theorem embed_low (late : Bool) (u : Shelf G × Used G) (o : Context G) (t : Tiny G) :
    (embed (copy u.1) u.2 o t).serve (ser' late) u.1 = (·, u.1) <$> low late u o t := by
  cases t with
  | side z => rfl
  | table a b =>
    rcases o with _ | ⟨x, v, _ | _⟩
    · rfl
    · refine (Common.serve_call (ser' late) (.inl (.table x.rid a b)) u.1).trans ?_
      simp only [ser', Hop.under, ser, second, Common.via_map, low, Option.elim, Bool.false_eq_true, if_false]
      split
      exacts [congrArg _ (ren_up _), rfl]
    · simp only [embed, low, keyCell, Option.elim, if_true]
      by_cases c : u.1.Listed x.rid (pairOf a b) ∧ ¬ Opened u.1.fallen (pairOf a b)
      · rw [if_pos c, if_pos (show (copy u.1).Listed x.rid (pairOf a b) ∧ ¬ Opened (copy u.1).fallen (pairOf a b) from c)]; rfl
      · rw [if_neg c, if_neg (show ¬ ((copy u.1).Listed x.rid (pairOf a b) ∧ ¬ Opened (copy u.1).fallen (pairOf a b)) from c)]; rfl
  | listed => cases o <;> rfl
  | known =>
    rcases o with _ | ⟨x, v, _ | _⟩
    · rfl
    · show (pure ((u.1.sown.lookup x).isSome, u.1) : Low G _) = pure (decide (¬ false = true ∧ (u.1.sown.lookup x).isSome = true), u.1)
      simp only [Bool.false_eq_true, not_false_eq_true, true_and, Bool.decide_eq_true]
    · show (pure (false, u.1) : Low G _) = pure (decide (¬ true = true ∧ (u.1.sown.lookup x).isSome = true), u.1)
      simp only [not_true, false_and, decide_false]
  | dither c =>
    cases o with
    | none => rfl
    | some o =>
      refine (Common.serve_map ..).trans ((congrArg _ ((Common.serve_call (ser' late) (.inl (.aid (.dither o.1 o.2.1 c))) u.1).trans (ser_aid ..))).trans ?_)
      have : (Aid.dither o.1 o.2.1 c).under late u.1 = (·, u.1) <$> (Prod.fst <$> (Aid.dither o.1 o.2.1 c).under late u.1) := by
        simp only [Aid.under, Aid.serve]
        cases late <;> cases u.1.sown.lookup o.1 <;>
          simp only [Bool.false_eq_true, if_false, if_true, Option.elim, Option.isSome_none, Option.isSome_some, map_pure, Functor.map_map]
      show _ <$> up _ = _ <$> up _
      rw [this]; simp only [up, Common.via_map, Functor.map_map]
  | wide =>
    simp only [embed, low]
    cases o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2 with
    | none =>
      show (drawWideMask.via _).serve _ _ = _ <$> down _
      rw [Common.serve_via]
      exact serve_at (g := fun z => (.ask (.inr z) .ret : Low G _)) (fun _ => rfl) _
    | some o => rfl

/-! ## The layer -/
/-- The copy after the call x. -/
def noted : Aid G → Shelf G → Shelf G
  | .list rid s, u => if (u.listed.lookup rid).isSome then u else { u with listed := (rid, s \ u.fallen.toFinset) :: u.listed }
  | .fall j, u => { u with fallen := u.fallen ++ [j] }
  | _, u => u
theorem copy_under (late : Bool) (x : Aid G) (u : Shelf G) :
    (fun r => (r, noted x (copy u))) <$> x.under late u = (fun r => (r, copy r.2)) <$> x.under late u := by
  cases x with
  | list rid s =>
    simp only [Aid.under, Aid.serve, noted, map_pure]
    by_cases c : (u.listed.lookup rid).isSome
    · rw [if_pos c, if_pos (show ((copy u).listed.lookup rid).isSome from c)]
    · rw [if_neg c, if_neg (show ¬ ((copy u).listed.lookup rid).isSome from c)]; rfl
  | showSeed x c => simp only [Aid.under, Aid.serve, map_pure]; cases u.sown.lookup x <;> rfl
  | dither x salt c =>
    simp only [Aid.under, Aid.serve]
    cases late <;> cases u.sown.lookup x <;> first | rfl | (simp only [if_true, Option.isSome_some, Functor.map_map]; rfl)
  | _ => simp only [Aid.under, Aid.serve]; (repeat' split) <;> first | rfl | (simp only [Functor.map_map]; rfl)
def moved (c : Shelf G) (l : Used G) (o : Context G) : (x : Act G) → Stand G → Both G (x.Reply × Stand G)
  | .move (.online (.ora y)), z => (·, z) <$> toSer (.ora y)
  | .move x, z => (tiny x z).via (embed c l o)
  | .fall j, z => pure (if z.May j then (some (z.history j), z.without j) else (none, z))
/-- The draws under which moves of key runs were made. -/
def used (x : Act G × Context G) (l : Used G) : Used G := match x.1 with
  | .move y => if y.isOra then l else ((x.2.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ l
  | .fall _ => l
def further : (c : Extra G) → Both G c.Ans | .given i u th _ => toExtra (.wide i u th) | c => toExtra c
abbrev Upper (G : Setup) := Stand G × Shelf G × Used G
def unrolled : (x : Call G) → Upper G → Both G (x.Ans × Upper G)
  | .inl x, s => (fun r => (r.1, r.2, s.2.1, used x s.2.2)) <$> moved s.2.1 s.2.2 x.2 x.1 s.1
  | .inr (.inl x), s => (·, s.1, noted x s.2.1, s.2.2) <$> toSer (.aid x)
  | .inr (.inr c), s => (·, s) <$> further c
variable {ω : Type} {ver : ω → Stand G → X Bool}
def verdict (ver : ω → Stand G → X Bool) (w : ω) (z : Upper G) : Both G Bool := (ver w z.1).via fun y => toSer (.side y)
def unroll (G : Setup) (ver : ω → Stand G → X Bool) : Common.Layer Unit (Call.Ans (G := G)) ω Unit (Ser.Ans (G := G)) Bool where
  σ := Upper G
  Z := Extra G
  V := Extra.Ans
  ν := Extra.law
  first _ := pure ((), Stand.init, {}, [])
  host := unrolled
  last := verdict ver
def turn (s : Stand G × Shelf G × Used G) : Upper G × Shelf G := ((s.1, copy s.2.1, s.2.2), s.2.1)
theorem nested (late : Bool) (x : Call G) (s : Stand G × Shelf G × Used G) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (unrolled x (turn s).1).serve (ser' late) s.2.1 = (fun r => (r.1, turn r.2)) <$> lazyHost late x s := by
  rcases x with ⟨x | j, o⟩ | x | c
  · let _ := Bad.of s.1.fallen
    have e : (tiny x s.1 |>.via (embed (copy s.2.1) s.2.2 o)).serve (ser' late) s.2.1 = (·, s.2.1) <$>
        (s.1.late (.move x)).move ⟨down, fun _ => down drawWideMask, fun _ _ => pure⟩ (fed late s.2 o) x := by
      rw [Common.serve_via, serve_at (embed_low late s.2 o)]
      exact congrArg _ (move_via _ _ (carries late s.2 o) x _).symm
    have e' : (moved (copy s.2.1) s.2.2 o (.move x) s.1).serve (ser' late) s.2.1 = (·, s.2.1) <$>
        (s.1.late (.move x)).move ⟨down, fun _ => down drawWideMask, fun _ _ => pure⟩ (fed late s.2 o) x := by
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
      exacts [e, e, e, e, rfl, e, e, e]
    show _ <$> Prog.serve _ (_ <$> moved (copy s.2.1) s.2.2 o (.move x) s.1) s.2.1 = _ <$> _ <$> _
    rw [Common.serve_map, e', Functor.map_map, Functor.map_map, Functor.map_map]; rfl
  · rfl
  · show _ <$> Prog.serve _ (_ <$> toSer (.aid x)) s.2.1 = _ <$> _ <$> up _
    rw [Common.serve_map, show (toSer (.aid x)).serve (ser' late) s.2.1 = _ from (Common.serve_call (ser' late) (.inl (.aid x)) s.2.1).trans (ser_aid ..),
      Functor.map_map, Functor.map_map]
    have := congrArg (fun p => (fun r : (x.Ans × Shelf G) × Shelf G => (r.1.1, (s.1, r.2, s.2.2), r.1.2)) <$> up p) (copy_under late x s.2.1)
    simp only [up, Common.via_map, Functor.map_map] at this
    exact this
  · cases c <;> rfl
theorem serve_turn {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} (φ : σ → τ)
    (e : ∀ x s, h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Prog Q R α) : ∀ s, p.serve h' (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    show h' x (φ s) >>= _ = _ <$> (h x s >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem unroll_chance (late : Bool) (B : Unit → Calls G ω) : (lazily G ver late).chance B = (serGame G late).chance ((unroll G ver).run B) := by
  rw [serGame, comp_on]
  refine Eq.trans ?_ (on_via (ν := laws Extra.law (Sealed.belowLaw G)) (ν' := belowLaw G) ren (fun p => tools.tables.1 _ _ _ _ _ _ _ place back p
    (by rintro (_ | _ | _) (_ | _ | _) e <;> cases e <;> rfl) (by rintro (_ | _ | _) <;> exact PMF.map_id _)) _ _ _ B)
  rw [lazily, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  show Prog.serve (lazyHost late) (B ()) (Stand.init, {}, []) >>= _ =
    Prog.serve (fun x s => (Law.nest unrolled (Hop.under Extra.Ans (ser late)) x s).via ren) (B ()) (turn (Stand.init, {}, [])) >>= _
  rw [serve_turn (h := lazyHost late) turn (fun x s => ?_)]
  · refine Eq.trans (congrArg _ (funext fun r => ?_)) (bind_map_left ..).symm
    have e := serve_at (h := fun x s => Prog.serve (ser' late) (toSer (Ser.side x)) s) (g := fun y => (.ask (.inr y) .ret : Low G _)) (s := r.2.2.1)
      (fun _ => rfl) (ver r.1 r.2.1)
    show down _ = (Prog.serve (Hop.under Extra.Ans (ser late)) (verdict ver r.1 (turn r.2).1) r.2.2.1 >>= fun y => second (pure y.1)).via ren
    rw [Common.via_bind, Common.via_serve, verdict, Common.serve_via]
    exact ((congrArg (· >>= _) e).trans ((bind_map_left ..).trans (bind_pure _))).symm
  · rw [← nested, Law.nest, Common.via_map, Common.via_serve]; rfl

/-! ## What the calls name -/
/-- The calls that a move makes. -/
def Inside : Ser G ⊕ Extra G → Prop
  | .inr _ | .inl (.side _) | .inl (.table ..) | .inl (.listed _) | .inl (.known _) | .inl (.aid (.dither ..)) => True
  | _ => False
theorem only_embed (c : Shelf G) (l : Used G) (o : Context G) (p : Prog (Tiny G) Tiny.Ans α) : Only Inside (p.via (embed c l o)) := by
  refine Only.via (fun t => ?_) p
  cases t with
  | side z => exact ⟨trivial, fun _ => trivial⟩
  | table a b =>
    rcases o with _ | ⟨x, v, _ | _⟩
    · trivial
    · exact ⟨trivial, fun _ => trivial⟩
    · simp only [embed, Option.elim, if_true]; split <;> exact ⟨trivial, fun _ => trivial⟩
  | listed => cases o; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  | known => rcases o with _ | ⟨x, v, _ | _⟩; exacts [trivial, ⟨trivial, fun _ => trivial⟩, trivial]
  | dither c => cases o; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  | wide =>
    simp only [embed]
    cases o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ l
    exacts [Only.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _, ⟨trivial, fun _ => trivial⟩]
/-- These calls are not marked, read no cell and name nothing. -/
theorem Inside.plain {y : Ser G} (v : Inside (.inl y)) : y.marked = false ∧ y.barred = false ∧ y.rid = none ∧ y.sown = none := by
  rcases y with y | _ | _ | _ | _ | _
  · cases y <;> first | exact v.elim | exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals first | exact v.elim | exact ⟨rfl, rfl, rfl, rfl⟩
/-- The calls that answer x. -/
def From : Call G → Ser G ⊕ Extra G → Prop
  | .inl x, y => Inside y ∨ x.1.isOra ∧ ∃ w, y = .inl (.ora w)
  | .inr (.inl x), y => y = .inl (.aid x)
  | .inr (.inr _), y => ∃ c, y = .inr c
theorem only_unrolled (x : Call G) (s) : Only (From x) (unrolled x s) := by
  rcases x with ⟨x | j, o⟩ | x | c
  · refine MoulinMajority.Sealed.Naming.Only.bind (p := moved s.2.1 s.2.2 o (.move x) s.1) ?_ fun _ => trivial
    have e := (only_embed s.2.1 s.2.2 o (tiny x s.1)).mono fun y (u : Inside y) => (.inl u : From (.inl (.move x, o)) y)
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
    exacts [e, e, e, e, ⟨.inr ⟨rfl, _, rfl⟩, fun _ => trivial⟩, e, e, e]
  · trivial
  · exact ⟨rfl, fun _ => trivial⟩
  · cases c <;> exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
theorem only_verdict (w : ω) (z) : Only (fun y => ∃ c, y = Sum.inl (Ser.side c)) (verdict ver w z) :=
  Only.via (fun y => by exact ⟨⟨y, rfl⟩, fun _ => trivial⟩) _
theorem only_keeps (ν : (z : Z) → PMF (V z)) (x : Q ⊕ Z) (T) : Only (fun y => x = .inl y) (Common.keeps (V := R) ν x T) := by
  rcases x with x | z
  · exact ⟨rfl, fun _ => trivial⟩
  · simp only [Common.keeps]; split
    exacts [trivial, fun _ _ => trivial]
theorem unroll_run (B : Unit → Calls G ω) : (unroll G ver).run B () =
    ((B ()).serve unrolled (Stand.init, {}, []) >>= fun r => verdict ver r.1 r.2).serve (Common.keeps Extra.law) (fun _ => none) >>= fun r => pure r.1 := rfl
theorem few_run {f : Call G → Option β} {f' : Ser G → Option β} {B : Unit → Calls G ω} {n : ℕ} (h : Few f (B ()) ∅ n)
    (u : ∀ x y, From x (.inl y) → ∀ b ∈ f' y, b ∈ f x) (u' : ∀ c, f' (.side c) = none) : MoulinMajority.Sealed.Few f' ((unroll G ver).run B ()) ∅ n := by
  rw [unroll_run]
  refine MoulinMajority.Sealed.Few.serve (f := Sum.elim f' fun _ => none) (l := fun a _ => pure a) (fun x T => (only_keeps _ x T).mono ?_) (fun _ _ => trivial) _ _ _
    (MoulinMajority.Sealed.Few.serve (fun x s => (only_unrolled x s).mono ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ (few_same h))
  · rintro y rfl b m; exact m
  · rintro (y | c) v b m
    exacts [u x y v b m, by cases m]
  · rintro _ ⟨c, rfl⟩; exact u' c
theorem unroll_plain {B : Unit → Calls G Win} {ver : Win → Stand G → X Bool} {M : ℕ} (h : Blind B M) : Plain ((unroll G ver).run B) M := by
  refine ⟨?_, few_run h.rids (fun x y v b m => ?_) fun _ => rfl, few_run h.sown (fun x y v b m => ?_) fun _ => rfl⟩
  · rw [unroll_run]
    refine only_iff.2 ((Only.serve (P := fun y => ∀ x, y = .inl x → Ser.barred x = false) (fun x T u => (only_keeps _ x T).mono fun y e => u y e) _ _
      ((Only.serve (fun x s u => (only_unrolled x s).mono ?_) _ _ (only_iff.1 h.cells)).bind fun r => (only_verdict ..).mono ?_)).bind fun _ => trivial)
    swap; · rintro _ ⟨_, rfl⟩ _ e; cases e; rfl
    rintro _ v y rfl
    rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      exacts [v.plain.2.1, by cases e; rfl]
    · cases v
      cases x with
      | cell c =>
        cases c with
        | base x => cases x <;> first | exact decide_eq_false id | cases u
        | _ => first | exact decide_eq_false id | cases u
      | _ => rfl
    · obtain ⟨_, v⟩ := v; cases v
  · rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      · rw [v.plain.2.2.1] at m; cases m
      · cases e; cases m
    · cases v; cases x <;> exact m
    · obtain ⟨_, v⟩ := v; cases v
  · rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      · rw [v.plain.2.2.2] at m; cases m
      · cases e; cases m
    · cases v; cases x <;> exact m
    · obtain ⟨_, v⟩ := v; cases v

/-! ## Gains -/
theorem unroll_own (B : Unit → Calls G ω) : (unroll G ver).Own Call.marked (onBelow Ser.marked) B 0 := by
  have grow (p : Calls G ω) : ∀ s n n', (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n → n ≤ n' →
      (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n' := fun _ _ _ h l => Pass.mine_mono h l
  have mine (p : Calls G ω) : ∀ s, (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s 0 := by
    induction p with
    | ret a => exact fun s => only_iff.2 ((only_verdict a s).mono (by rintro _ ⟨_, rfl⟩; rfl))
    | draw q k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Common.Layer.Mine
      split
      · exact fun r => ih r s
      rename_i u
      refine Law.spends_of_calls (only_iff.2 ((only_unrolled x s).mono fun y v => ?_)) le_rfl fun r m v => grow _ _ _ _ (ih r.1 r.2) v
      rcases x with ⟨x, o⟩ | x | c
      · rcases v with v | ⟨v, -⟩
        · rcases y with y | _
          exacts [v.plain.1, rfl]
        · exact (u v).elim
      · cases v; cases x <;> first | rfl | exact (u rfl).elim
      · exact (u rfl).elim
  exact fun _ => mine _ _
theorem unroll_profile : (unroll G ver).Profile Call.marked Ser.marked (max · 1) := fun x s u => by
  rcases x with ⟨x | j, o⟩ | x | c
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> try cases u
    exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
  · cases u
  · refine ⟨.ask (.inl (.aid x)) .ret, ?_, fun k => And.intro ?_ ⟨le_max_left .., fun _ => trivial⟩⟩ <;>
      cases x <;> first | rfl | cases u
  · exact ⟨further c, rfl, fun k => by cases c <;> exact And.intro (le_max_right ..) fun _ => trivial⟩
set_option exponentiation.threshold 600 in
theorem toNames : ToNames := fun G ver B v M mono hv blind => by
  have near := near_names _ _ ((tools.passes _ _ _ _ _ _ _ _ (unroll G ver) _ _ _ unroll_profile).1 ⟨(Stand.init, {}, [])⟩ B v 0 (unroll_own B) hv) (unroll_plain blind)
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [card, ← unroll_chance, ← unroll_chance] at near
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' 2 512]
  have pos : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = N at *
  have big : (M : ℝ) ≤ secrets G M := by exact_mod_cast (by unfold secrets; nlinarith [Nat.zero_le (G.n ^ 2), Nat.zero_le G.n] : M ≤ secrets G M)
  obtain ⟨x₁, e₁, -, -⟩ := mono.hide 0 0 (M / N) (secrets G M / N) le_rfl (div_nonneg (Nat.cast_nonneg _) pos.le) (div_le_div_of_nonneg_right big pos.le)
  obtain ⟨-, -, x₂, e₂⟩ := mono.hide 0 0 (secrets G M / N) _ le_rfl (div_nonneg (Nat.cast_nonneg _) pos.le) le_rfl
  have few : (Fintype.card (Sealed.Naming.Handle G M) : ℝ) ≤ secrets G M := by
    have : Fintype.card (Sealed.Naming.Handle G M) ≤ secrets G M := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, secrets]; nlinarith [Nat.zero_le (G.n ^ 2), Nat.zero_le G.n, Nat.zero_le (M * G.n)]
    exact_mod_cast this
  have c : (Fintype.card (Sealed.Naming.Handle G M) : ℝ) ^ 2 / (2 * N) ≤ 2 * secrets G M ^ 2 / (2 * N) := by
    have : (Fintype.card (Sealed.Naming.Handle G M) : ℝ) ^ 2 ≤ secrets G M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) few 2
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (secrets G M : ℝ)]) (by linarith)
  exact near.trans (add_le_add (Real.sqrt_le_sqrt (by show (lazily G ver true).chance B + _ ≤ _; linarith)) (by linarith))
end MoulinMajority.Adaptive.Sealed.Keys.Naming
