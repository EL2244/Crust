import MoulinHelped.Sealed.OnBytes.Proof.NamesBase
import MoulinHelped.Proof.EndHom
import Common.Hops.Proof.ToolsHold
import Common.Hops.Proof.On
/-! # Names: the game with its caller as a caller of `Ser` -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Moulin.Engine (nth)
open MoulinMajority (Vals)
variable {G : Setup} {Q Q' Z Z' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## The game's code reads H through any route -/
def hooks (G : Setup) (g : (z : Ora) → Prog Z V z.Ans) : Hooks G (Prog Z V) := 
  ⟨fun p => p.via g, fun _ => drawWideMask.via g, fun _ _ => pure, fun a f x s => (State.padded a f x s).via g⟩
def viaHom (G : Setup) (η : (z : Z) → Prog Z' V' (V z)) : Hom (StateT (State G) (Prog Z V)) (StateT (State G) (Prog Z' V')) where
  f p s := (p s).via η
  pure' _ := rfl
  bind' p k := funext fun s => Common.via_bind η (p s) _
  map' k p := funext fun s => Common.via_bind η (p s) _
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
theorem enter_via (e : Entry G) (s : State G) : State.enter (hooks G fun z => (g z).via η) e s = (State.enter (hooks G g) e s).via η := by
  unfold State.enter
  dsimp only
  split <;> simp only [Common.via_bind, Common.via_map, Common.via_pure, settle_via, hooks, Common.via_via] <;>
    exact congrArg _ (funext fun y => settle_via g η ..)
theorem fast_via (c : ℕ) (y : Vals) (p : PostCommit G Unit) : ∀ s : State G,
    State.fastSettle (hooks G fun z => (g z).via η) c y p s = (State.fastSettle (hooks G g) c y p s).via η := by
  induction p with
  | done b => exact fun _ => rfl
  | fail => exact fun _ => rfl
  | send m k ih =>
    intro s; simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, hooks, Common.via_map, Common.via_via]
  | ask x k ih =>
    intro s; simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, Common.via_bind, hooks, Common.via_via]
      exact congrArg _ (funext fun y => ih y.1 y.2)
theorem peek_via (a : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) :
    State.peekProbed (hooks G fun z => (g z).via η) a s y p = (State.peekProbed (hooks G g) a s y p).via η := by
  induction p with
  | done b => rfl
  | fail => rfl
  | send m k ih => rfl
  | ask x k ih =>
    simp only [State.peekProbed, Common.via_bind, hooks, Common.via_via]
    exact congrArg _ (funext fun y => ih y.1)
theorem online_via (x : OnlineMove G) (s : State G) :
    State.answerProbed (hooks G fun z => (g z).via η) x s = (State.answerProbed (hooks G g) x s).via η := by
  cases x with
  | peek c r =>
    simp only [State.answerProbed]
    cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> first | rfl | simp only [Common.via_map, peek_via]
  | fastNext c r y =>
    simp only [State.answerProbed, State.answer]
    cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> first | rfl | exact fast_via g η ..
  | fastSign c ts m y =>
    simp only [State.answerProbed, State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    dsimp only
    rw [Common.via_ite, fast_via]; rfl
  | ora z => simp only [State.answerProbed, State.answer, hooks, Common.via_map, Common.via_via]
  | look => rfl
  | next c r p =>
    simp only [State.answerProbed, State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.take s.tags (fun _ => False) r p with _ | y | y
    exacts [rfl, rfl, settle_via g η ..]
  | sign c ts m =>
    simp only [State.answerProbed, State.answer]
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
inductive Tiny (G : Setup) | side (z : Ora) | table (a b : Party G) | known | dither (c : Fin 64) | lane (a b : Party G)
abbrev Tiny.Ans : Tiny G → Type | side z => z.Ans | table .. => PairStreams | known => Bool | dither _ => Pair | lane .. => Lane
def tinyMode (G : Setup) (b : Bool) : Mode G (StateT (State G) (Prog (Tiny G) Tiny.Ans)) :=
  let μ := modeProbed (hooks G fun z => call (Tiny.side z)) fun _ _ _ => pure 0
  { μ with
    table := fun w z => if b then (·, z) <$> each G.n fun a => each G.n fun c => call (Tiny.table a c) >>= fun y =>
      if a < c then update y .online <$> call (Tiny.lane a c) else pure y else μ.table w z
    dither := fun w a z => if b then call Tiny.known >>= fun k =>
      if k then (fun v => (nth v, z)) <$> each 64 fun c => call (Tiny.dither c) else μ.dither w a z else μ.dither w a z }
def low (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) : (t : Tiny G) → Low G t.Ans
  | .side z => .ask (.inr z) .ret
  | .table a b => o.elim (pure 0) fun o => up (if late ∨ ¬ Shut (pairOf a b) then read (.streams o.1.rid a b) else do
      read (.base (.streams (← read (.key o.1.rid (pairOf a b))) a b)))
  | .known => pure (o.any fun o => (u.sown.lookup o.1).isSome)
  | .dither c => o.elim (pure 0) fun o => up ((ditherAt o.1.i ·.1) <$> (Aid.dither o.1 o.2 c).under late u)
  | .lane a b => o.elim (pure 0) fun o => up (read (.lane o.1.rid (a, b)))
theorem carries (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) :
    (viaHom G (low late u o)).Carries (tinyMode G o.isSome) (fed late u o) := by
  have e : lowHooks G = hooks G fun z => (call (Tiny.side z)).via (low late u o) := rfl
  refine ⟨fun w => funext fun z => ?_, fun w a => funext fun z => ?_, fun _ _ => rfl, fun _ _ _ => rfl,
    fun x => funext fun z => (congrArg (State.enter · x z) e).trans (enter_via ..),
    fun x => funext fun z => (congrArg (State.answerProbed · x z) e).trans (online_via ..)⟩
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Option.elim, Option.isSome_some, if_true, Common.via_map, Common.via_each, Common.via_call, low, up,
        Common.via_bind, Common.via_ite, Common.via_pure]
      refine congrArg _ (congrArg _ (funext fun a => congrArg _ (funext fun b => ?_)))
      split_ifs <;> simp only [Common.via_bind, LawfulMonad.bind_assoc, Common.via_map, Common.via_pure]
  · cases o with
    | none => rfl
    | some o =>
      simp only [fed, tinyMode, viaHom, Option.isSome_some, if_true, Common.via_bind, Common.via_call, low, Option.any_some, pure_bind, Option.filter_some]
      cases (u.sown.lookup o.1).isSome with
      | false => rfl
      | true => simp only [if_true, Option.elim, Common.via_map, Common.via_each, Common.via_call, low, up]
theorem host_low (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) (x : Move G) (z : GameState G) :
    host (fed late u o) x z = (host (tinyMode G o.isSome) x z).via (low late u o) := by
  unfold host
  rw [(carries late u o).answer, Common.via_map]; rfl
def embed (o : Option (Sown G × Dig)) : (t : Tiny G) → Prog (Ser G) Ser.Ans t.Ans
  | .side z => .ask (.side z) .ret
  | .table a b => o.elim (pure 0) fun o => .ask (.table o.1.rid a b) .ret
  | .known => o.elim (pure false) fun o => .ask (.known o.1) .ret
  | .dither c => o.elim (pure 0) fun o => ditherAt o.1.i <$> .ask (.aid (.dither o.1 o.2 c)) .ret
  | .lane a b => o.elim (pure 0) fun o => .ask (.lane o.1.rid (a, b)) .ret
theorem embed_low (late : Bool) (u : Shelf G) (o : Option (Sown G × Dig)) (t : Tiny G) :
    (embed o t).serve (ser late) u = (·, u) <$> low late u o t := by
  cases t with
  | side z => rfl
  | table a b =>
    cases o with
    | none => rfl
    | some o => exact Common.serve_call (ser late) (.table o.1.rid a b) u
  | known => cases o <;> rfl
  | lane => cases o <;> rfl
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
theorem serve_at {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q) → Prog Q' R' (R x)} {s : σ} (e : ∀ x, h x s = (·, s) <$> g x)
    (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show h x s >>= _ = _ <$> (g x >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)

/-! ## The layer -/
def moved (o : Option (Sown G × Dig)) : (x : Move G) → GameState G → Prog (Ser G) Ser.Ans (x.Reply × GameState G)
  | .online (.ora y), z => .ask (.ora y) fun r => .ret (r, z)
  | x, z => (host (tinyMode G o.isSome) x z).via (embed o)
def unrolled : (x : Call G) → GameState G → Prog (Ser G) Ser.Ans (x.Ans × GameState G)
  | .inl x, z => moved x.2 x.1 z
  | .inr x, z => .ask (.aid x) fun r => .ret (r, z)
variable {ω : Type} {ver : ω → GameState G → X Bool}
def verdict (ver : ω → GameState G → X Bool) (w : ω) (z : GameState G) : Prog (Ser G) Ser.Ans Bool := (ver w z).via fun y => .ask (.side y) .ret
def unroll (G : Setup) (ver : ω → GameState G → X Bool) : Common.Layer Unit (Call.Ans (G := G)) ω Unit (Ser.Ans (G := G)) Bool where
  σ := GameState G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (pure ((), GameState.init))
  host x s := alone (unrolled x s)
  last w s := alone (verdict ver w s)
theorem aside_only (ν) (p : Prog Q R α) : aside ν (alone p) = p := by
  have : ∀ t, Prod.fst <$> (alone p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
theorem unroll_run (B : Unit → Calls G ω) :
    (unroll G ver).run B () = (B ()).serve unrolled GameState.init >>= fun r => verdict ver r.1 r.2 := by
  rw [← aside_only (unroll G ver).ν (_ >>= _)]
  simp only [alone, Common.via_bind, Common.via_serve]; rfl
theorem nested (late : Bool) (x : Call G) (s : GameState G × Shelf G) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (unrolled x s.1).serve (ser late) s.2 = lazyHost late x s := by
  rcases x with ⟨x, o⟩ | x
  · have e : (host (tinyMode G o.isSome) x s.1 |>.via (embed o)).serve (ser late) s.2 = (·, s.2) <$> host (fed late s.2 o) x s.1 := by
      rw [Common.serve_via, serve_at (embed_low late s.2 o), host_low]
    have e' : (moved o x s.1).serve (ser late) s.2 = (·, s.2) <$> host (fed late s.2 o) x s.1 := by
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
      exacts [e, e, e, e, rfl, e, e, e, e, e, e]
    show _ <$> (moved o x s.1).serve (ser late) s.2 = _ <$> _
    rw [e', Functor.map_map]
  · show _ <$> (up (x.under late s.2) >>= fun r => pure ((r.1, s.1), r.2)) = _ <$> _
    rw [bind_pure_comp, Functor.map_map]
theorem unroll_chance (late : Bool) (B : Unit → Calls G ω) : (lazilyOn G ver late).chance B = (serGame G late).chance ((unroll G ver).run B) := by
  rw [lazilyOn, serGame, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, pure_bind, unroll_run, Common.serve_seq, Common.serve_serve_pair, nested, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  have e := serve_at (h := fun x s => Prog.serve (ser late) (.ask (Ser.side x) .ret) s) (g := fun y => (.ask (.inr y) .ret : Low G _)) (s := r.2.2)
    (fun _ => rfl) (ver r.1 r.2.1)
  rw [verdict, Common.serve_via]
  exact ((congrArg (· >>= _) e).trans ((bind_map_left ..).trans (bind_pure _))).symm

/-! ## What the calls name -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.bind {P : Q → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Only P p) (h' : ∀ a, Only P (k a)) : Only P (p >>= k) := by
  induction p with
  | ret a => exact h' a
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.via {P : Q' → Prop} {η : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Only P (η x)) (p : Prog Q R α) : Only P (p.via η) := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact (h x).bind ih
theorem Only.mono {P P' : Q → Prop} {p : Prog Q R α} (h : Only P p) (u : ∀ x, P x → P' x) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨u _ h.1, fun r => ih r (h.2 r)⟩
theorem only_iff {c : Q → Bool} {p : Prog Q R α} : Law.Calls c p 0 ↔ Only (c · = false) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact forall_congr' fun b => imp_congr_right fun _ => ih b
  | ask x f ih =>
    refine and_congr (show (c x).toNat ≤ 0 ↔ c x = false by cases c x <;> simp) (forall_congr' fun r => ?_)
    rw [Nat.zero_sub]; exact ih r
theorem _root_.MoulinHelped.Sealed.OnBytes.Few.anti {f : Q → Option β} {p : Prog Q R α} {n : ℕ} : ∀ {S S' : Finset β}, Few f p S n → S' ⊆ S → Few f p S' n := by
  induction p with
  | ret a => exact fun h u => (card_le_card u).trans h
  | draw q k ih => exact fun h u b m => ih b (h b m) u
  | ask x k ih =>
    refine fun h u r => ih r (h r) ?_
    cases f x
    exacts [u, insert_subset_insert _ u]
theorem _root_.MoulinHelped.Sealed.OnBytes.Few.bind {f : Q → Option β} {q : Prog Q R α} {k : α → Prog Q R γ} {S₁ : Finset β} {n : ℕ}
    (h : Only (fun y => ∀ b ∈ f y, b ∈ S₁) q) (h' : ∀ r, Few f (k r) S₁ n) : ∀ S ⊆ S₁, Few f (q >>= k) S n := by
  induction q with
  | ret a => exact fun S u => (h' a).anti u
  | draw p g ih => exact fun S u b m => ih b (h b m) S u
  | ask x g ih =>
    refine fun S u r => ih r (h.2 r) _ ?_
    cases e : f x with
    | none => exact u
    | some b => exact insert_subset (h.1 b e) u
theorem _root_.MoulinHelped.Sealed.OnBytes.Few.serve {f : Q → Option β} {f' : Q' → Option β} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {l : α → σ → Prog Q' R' γ} {n : ℕ}
    (u : ∀ x s, Only (fun y => ∀ b ∈ f' y, b ∈ f x) (h x s)) (u' : ∀ a s, Only (f' · = none) (l a s)) (p : Prog Q R α) :
    ∀ S s, Few f p S n → Few f' (p.serve h s >>= fun r => l r.1 r.2) S n := by
  induction p with
  | ret a =>
    intro S s c
    show Few f' (l a s) S n
    rw [← bind_pure (l a s)]
    exact Few.bind ((u' a s).mono fun y e b m => by rw [e] at m; cases m) (fun _ => c) S Subset.rfl
  | draw q k ih => exact fun S s c b m => ih b S s (c b m)
  | ask x k ih =>
    intro S s c
    show Few f' ((h x s >>= fun r => (k r.1).serve h r.2) >>= _) S n
    rw [LawfulMonad.bind_assoc]
    refine Few.bind (S₁ := (f x).elim S (insert · S)) ((u x s).mono fun y e b m => ?_) (fun r => ih r.1 _ r.2 (c r.1)) S ?_
    · rw [Option.mem_def.1 (e b m)]; exact mem_insert_self ..
    · cases f x
      exacts [Subset.rfl, subset_insert ..]
theorem Only.serve {P : Q → Prop} {P' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, P x → Only P' (h x s))
    (p : Prog Q R α) : ∀ s, Only P p → Only P' (p.serve h s) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun s c b m => ih b s (c b m)
  | ask x k ih => exact fun s c => (u x s c.1).bind fun r => ih r.1 r.2 (c.2 r.1)
/-- The calls that a move makes. -/
def Inside (o : Option (Sown G × Dig)) : Ser G → Prop
  | .side _ | .known _ | .aid (.dither ..) | .lane .. => True
  | .table rid .. => ∃ y ∈ o, y.1.rid = rid
  | _ => False
theorem only_embed (o : Option (Sown G × Dig)) (p : Prog (Tiny G) Tiny.Ans α) : Only (Inside o) (p.via (embed o)) := by
  refine Only.via (fun t => ?_) p
  cases t <;> cases o
  exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial, ⟨⟨_, rfl, rfl⟩, fun _ => trivial⟩, trivial,
    ⟨trivial, fun _ => trivial⟩, trivial, ⟨trivial, fun _ => trivial⟩, trivial, ⟨trivial, fun _ => trivial⟩]
theorem only_moved (o : Option (Sown G × Dig)) (x : Move G) (z : GameState G) :
    Only (fun y => Inside o y ∨ x.isOra ∧ ∃ w, y = .ora w) (moved o x z) := by
  have e := (only_embed o (host (tinyMode G o.isSome) x z)).mono fun y (u : Inside o y) => (.inl u : _ ∨ x.isOra ∧ ∃ w, y = .ora w)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  exacts [e, e, e, e, ⟨.inr ⟨rfl, _, rfl⟩, fun _ => trivial⟩, e, e, e, e, e, e]
theorem only_verdict (w : ω) (z : GameState G) : Only (fun y => ∃ c, y = Ser.side c) (verdict ver w z) := by
  unfold verdict
  refine Only.via (fun y => ?_) _
  exact ⟨⟨y, rfl⟩, fun _ => trivial⟩
theorem unroll_plain {B : Unit → Calls G ω} {M : ℕ} (h : Blind B M) : Plain ((unroll G ver).run B) M := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [unroll_run]
  · refine only_iff.2 ((Only.serve (fun x s u => ?_) _ _ (only_iff.1 h.cells)).bind fun r => (only_verdict ..).mono ?_)
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩)
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | rfl | exact v.elim
        all_goals rfl
      · rfl
    · refine ⟨?_, fun _ => trivial⟩
      cases x with
      | cell c =>
        cases c with
        | base x => cases x <;> first | exact u | rfl | exact decide_eq_false id | cases u
        | _ => first | exact decide_eq_false id | cases u
      | _ => rfl
  · refine Few.serve (fun x s => ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ h.rids
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩) b m
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | exact v.elim | cases m
        · obtain ⟨y, e, rfl⟩ := v
          cases Option.mem_def.1 e; exact m
        all_goals cases m
      · cases m
    · refine ⟨fun b m => ?_, fun _ => trivial⟩
      cases x <;> first | exact m | cases m
  · refine Few.serve (fun x s => ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ h.sown
    swap; · rintro _ ⟨_, rfl⟩; rfl
    rcases x with ⟨x, o⟩ | x
    · refine (only_moved o x s).mono ?_
      rintro y (v | ⟨-, _, rfl⟩) b m
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | exact v.elim | cases m
        all_goals cases m
      · cases m
    · refine ⟨fun b m => ?_, fun _ => trivial⟩
      cases x <;> first | exact m | cases m

/-! ## Gains -/
theorem quiet_alone {c : Q → Bool} {p : Prog Q R α} (h : Only (c · = false) p) : Law.Calls (onBelow c) (alone p) 0 :=
  only_iff.2 (by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun b m => ih b (h b m)
    | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩)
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
          · rcases y with y | _ | _ | _ | _ | _
            · cases y <;> first | rfl | exact v.elim
            all_goals first | rfl | exact v.elim
          · exact (u v).elim
        · exact ⟨by cases x <;> first | rfl | exact (u rfl).elim, fun _ => trivial⟩
      · exact grow _ _ _ _ (ih r.1 r.2) v
  exact fun _ => mine _ _
theorem unroll_profile : (unroll G ver).Profile Call.marked Ser.marked id := fun x s u => by
  rcases x with ⟨x, o⟩ | x
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _) <;> try cases u
    exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
  · refine ⟨.ask (.inl (.aid x)) .ret, rfl, fun k => And.intro ?_ ⟨le_rfl, fun _ => trivial⟩⟩
    cases x <;> first | rfl | cases u
theorem unrolls : Unrolls := fun G _ ver B v M hv h =>
  ⟨(unroll G ver).run B, v.under id 0, fun late => unroll_chance late B, unroll_plain h,
    (tools.passes _ _ _ _ _ _ _ _ (unroll G ver) _ _ id unroll_profile).1 ⟨GameState.init⟩ B v 0 (unroll_own B) hv, rfl, rfl⟩
end MoulinHelped.Sealed.OnBytes.Naming
