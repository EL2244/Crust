import AllLive.Proof.Sessions.Merge
import Rime.Proof.Oracle.Lifted.PadGamePTop
/-! # Seeds are drawn when they are shown: the code over the box of sealed cells -/
noncomputable section
namespace AllLive.Proof.Hide
open Classical Function Common Common.Hop Couple Merge
open scoped ENNReal
variable {G : Setting} {α : Type}
abbrev Stem (G : Setting) := Dig × G.Party
abbrev Cell (G : Setting) : Stem G → Type := fun _ => Dig × G.r.Wraps
abbrev BoxCall (G : Setting) := Common.Hide.Call (PadGame.Msg (Stem G)) (Spot G)
abbrev BoxReply (G : Setting) : BoxCall G → Type := Common.Hide.Call.Reply (PadGame.Msg.Reply Seed (Cell G)) (PadGame.Ans Seed (Cell G))
abbrev Over (G : Setting) : BoxCall G ⊕ Low G → Type := Two (BoxReply G) Low.Ans
def toBox (c : BoxCall G) : Prog _ (Over G) (BoxReply G c) := call (Sum.inl c)
def toSide (z : Low G) : Prog _ (Over G) z.Ans := call (Sum.inr z)
/-- Digests and pads come from the box, and all else from the side. -/
def route : (z : Low G) → Prog _ (Over G) z.Ans
  | .s (.commit gid j sd) => (·.1) <$> toBox (.ask ((gid, j), sd))
  | .s (.commitPad gid j sd k) => (·.2 k) <$> toBox (.ask ((gid, j), sd))
  | z => toSide z
/-- The code of `early` and `late` for a way to read cells and a way to send messages to the box. -/
def sealed {Q : Type} {R : Q → Type} (low : (z : Low G) → Prog Q R z.Ans)
    (send : (c : PadGame.Msg (Stem G)) → Prog Q R (c.Reply Seed (Cell G))) : Sim G R := { early.via low with
  close := fun b gid i n => do
    (← (nonces byDraw b gid i n 0).via low).elim (pure none) fun y => (fun r : Option (Dig × G.r.Wraps) =>
      some ⟨n, 0, y, 0, (r.getD 0).1, cellsOf b.k.a.2 y + (r.getD 0).2⟩) <$> send (.close (gid, i) n)
  shown := fun a => (fun r : Option Seed => { a with sd := r.getD 0 }) <$> send (.reveal a.n) }
theorem sealed_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (low : (z : Low G) → Prog Q R z.Ans) (send) (r : (x : Q) → Prog Q' R' (R x)) :
    (sealed low send).via r = sealed (fun z => (low z).via r) fun c => (send c).via r := by
  simp only [sealed, Sim.via, via_via, Common.via_bind, Common.via_map, Sim.mk.injEq, true_and, and_true]
  funext b gid i n
  congr 1; funext o; cases o
  · rfl
  · exact Common.via_map ..
def sealing : Sim G (Over G) := sealed route fun c => toBox (.send c)
def toSeal (ρ : PMF (Start G.r)) : Layer (Input G) (Reply G) Output Unit (BoxReply G) Bool :=
  ⟨All G, Low G, Low.Ans, Low.law false, fun _ => begin ρ, reply sealing, final sealing false⟩
abbrev Beneath (G : Setting) := PadGame.Box Seed (Cell G) × Tab (PadGame.Ans Seed (Cell G)) × LowTab G
def sealHost (G : Setting) (late : Bool) : Host (Over G) (Beneath G) :=
  beneath (fun _ => unif _) (Low.law false) (PadGame.world (Y := Cell G) (fun _ => unif _) G.qc late)
theorem seal_chance (ρ) (late : Bool) (A : Adversary G) :
    PadGame.chance (Y := Cell G) (fun _ => unif _) G.qc late ((toSeal ρ).run A ()) =
      (avg (lawWith (sealHost G late) (wholeRun sealing ρ false A) (.empty, fun _ => none, fun _ => none))
        fun r => if r.1 = true ∨ late = false ∧ ¬ r.2.1.shown.Nodup then 1 else 0).toReal := by
  unfold PadGame.chance
  congr 1
  show lazy _ (_ <$> (Prod.fst <$> (wholeRun sealing ρ false A).serve (keeps _) _).serve _ _) _ _ = _
  rw [map_eq_pure_bind Prod.fst, show ∀ p f s, Prog.serve _ (p >>= f) s = _ from Law.serve_bind, lazy_map, lazy_eq_map]
  erw [lazyT_bind, law_beneath]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_apply, avg]
  refine tsum_congr fun r => congrArg _ ?_
  show PMF.map _ (PMF.map _ (PMF.pure _)) _ = _
  simp only [PMF.pure_map, PMF.pure_apply, eq_iff_iff, true_iff]

/-! ## Reads -/
abbrev joinedHost (G : Setting) := lazyHost (joinedLaw G)
/-- The joined table is the tables of the box and of the side. -/
def Synced (T : Tab (Joined G)) (u : Beneath G) : Prop := (∀ p, u.2.1 p = T (.inr p)) ∧ ∀ z, u.2.2 z = T (.inl z)
variable {late : Bool} {T : Tab (Joined G)} {u : Beneath G}
theorem law_side (z : Low G) : lawWith (sealHost G late) (toSide z) u =
    peek (Low.law false z) (u.2.2 z) u fun v => (u.1, u.2.1, update u.2.2 z (some v)) := by
  rw [toSide, law_call, sealHost, beneath, lazyT_call]; exact peek_map _ _ _ _ fun T => (u.1, u.2.1, T)
theorem Synced.side (s : Synced T u) (z : Low G) (v : z.Ans) :
    Synced (update T (.inl z) (some v)) (u.1, u.2.1, update u.2.2 z (some v)) := by
  refine ⟨fun p => (s.1 p).trans (update_of_ne (by simp) ..).symm, fun y => ?_⟩
  by_cases e : y = z
  · subst e; simp only [update_self]
  · rw [update_of_ne (fun e' => e (Sum.inl.inj e'))]; exact (update_of_ne e ..).trans (s.2 y)
theorem Synced.spot (s : Synced T u) (p : Spot G) (v : Dig × G.r.Wraps) (B) :
    Synced (update T (.inr p) (some v)) (B, update u.2.1 p (some v), u.2.2) := by
  refine ⟨fun q => ?_, fun y => (s.2 y).trans (update_of_ne (by simp) ..).symm⟩
  by_cases e : q = p
  · subst e; simp only [update_self]
  · rw [update_of_ne (fun e' => e (Sum.inr.inj e'))]; exact (update_of_ne e ..).trans (s.1 q)
theorem law_ask (p : Spot G) : lawWith (sealHost G late) (toBox (.ask p)) u = (u.1.cells p).elim
    (peek (unif _) (u.2.1 p) u fun v => (u.1, update u.2.1 p (some v), u.2.2)) fun v => .pure (v, u) := by
  rw [toBox, law_call, sealHost, beneath, PadGame.world, lazyT_map]
  cases u.1.cells p with
  | some v => simp only [Option.elim, lazyT_pure, PMF.pure_map]
  | none =>
    rw [Option.elim, Option.elim, lazyT_call, PMF.map_comp, ← peek_map _ _ u.2.1 _ fun T => (u.1, T, u.2.2)]
    congr! 4
theorem law_close (st : Stem G) {n : ℕ} (h1 : u.1.next ≤ n) (h2 : n < G.qc) :
    lawWith (sealHost G late) (toBox (.send (.close st n))) u = (unif Seed).bind fun sd =>
      (if late then peek (unif _) none u.2.1 (fun _ => u.2.1) else peek (unif _) (u.2.1 (st, sd)) u.2.1 fun v => update u.2.1 (st, sd) (some v)).map
        fun r => (some r.1, { u.1 with next := n + 1, made := update u.1.made n (some ⟨st, sd, r.1⟩) }, r.2, u.2.2) := by
  rw [toBox, law_call, sealHost, beneath, PadGame.world, if_pos ⟨h1, h2⟩]
  erw [lazyT_draw]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun sd => ?_)
  cases late
  · simp only [Bool.false_eq_true, if_false]
    refine Eq.trans (congrArg (PMF.map _) (lazyT_bind (call (st, sd)) _ _)) ?_
    rw [PMF.map_bind, lazyT_call, PMF.map]
    congr! 4
    rw [lazyT_pure, PMF.pure_map]; rfl
  · simp only [if_true]
    refine Eq.trans (congrArg (PMF.map _) (lazyT_draw _ _ _)) ?_
    rw [PMF.map_bind, peek, Option.elim, PMF.map_comp]
    exact congrArg _ (funext fun r => Eq.trans (PMF.pure_map _ (_, _)) rfl)
theorem law_reveal {n : ℕ} {st sd v} (e : u.1.made n = some ⟨st, sd, v⟩) :
    lawWith (sealHost G late) (toBox (.send (.reveal n))) u = (if late then unif Seed else .pure sd).map fun sd =>
      (some sd, { u.1 with made := update u.1.made n none, shown := (st, sd) :: u.1.shown
                           cells := if late then update u.1.cells (st, sd) (some v) else u.1.cells }, u.2) := by
  rw [toBox, law_call, sealHost, beneath, PadGame.world, e]
  cases late
  · simp only [Option.elim, Bool.false_eq_true, if_false, PMF.pure_map]; exact PMF.pure_map ..
  · simp only [Option.elim, if_true]
    erw [lazyT_draw]
    rw [PMF.map_bind]
    exact congrArg _ (funext fun sd => Eq.trans (PMF.pure_map _ (_, _)) (congrArg PMF.pure (by congr!)))
theorem law_spot (p : Spot G) : lawWith (joinedHost G) (call (Sum.inr p)) T =
    peek (unif (Dig × G.r.Wraps)) (T (.inr p)) T fun v => update T (.inr p) (some v) := (law_read ..).trans (by congr!)
theorem law_other (z : Low G) : lawWith (joinedHost G) (call (Sum.inl z)) T =
    peek (Low.law false z) (T (.inl z)) T fun v => update T (.inl z) (some v) := (law_read ..).trans (by congr!)
/-- Reads of a cell that holds a value. -/
theorem law_held {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {v : V z} {T : Tab V} (e : T z = some v) {n : ℕ}
    (f : Fin n → V z → α) : lawWith (lazyHost ν) (each n fun k => .ask z fun y => .ret (f k y)) T = .pure (fun k => f k v, T) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, T)) (Subsingleton.elim ..)
  | succ n ih =>
    refine Eq.trans (congrArg (PMF.bind · _) ((lazyT_call ν z T).trans (by rw [e]; rfl))) ((PMF.pure_bind ..).trans ?_)
    refine (lawWith_bind (each n fun k => .ask z fun y => .ret (f k.succ y)) _ T).trans ?_
    rw [ih, PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (x, T)) (funext fun k => by cases k using Fin.cases <;> rfl)
theorem avg_ends (b : Fixed G) (gid i n fresh y sd F) : avg (lawWith (joinedHost G) ((ends b gid i n fresh y sd).via merge) T) F =
    avg (peek (unif (Dig × G.r.Wraps)) (T (.inr ((gid, i), sd))) T fun v => update T (.inr ((gid, i), sd)) (some v))
      fun r => F (some ⟨n, fresh, y, sd, r.1.1, cellsOf b.k.a.2 y + r.1.2⟩, r.2) := by
  have one (v : Dig × G.r.Wraps) (T : Tab (Joined G)) (e : T (.inr ((gid, i), sd)) = some v) :
      avg (lawWith (joinedHost G) (((each G.r.K fun k => call (Low.s (.commitPad gid i sd k))) >>= fun pad =>
        pure (some ⟨n, fresh, y, sd, v.1, cellsOf b.k.a.2 y + pad⟩) : L G (Option (Tok G.r))).via merge) T) F =
        F (some ⟨n, fresh, y, sd, v.1, cellsOf b.k.a.2 y + v.2⟩, T) := by
    simp only [Common.via_bind, via_each, Common.via_call]
    refine (congrArg (avg · F) ((lawWith_bind ..).trans (congrArg (PMF.bind · _) (law_held _ e fun k y => y.2 k)))).trans ?_
    rw [PMF.pure_bind]; exact avg_pure ..
  refine (congrArg (avg · F) (congrArg (PMF.bind · _) ((law_call _ _ _).symm.trans (law_spot ((gid, i), sd))))).trans ((avg_bind' ..).trans ?_)
  cases e : T (.inr ((gid, i), sd)) with
  | some v => simp only [peek, Option.elim, avg_pure]; exact one v T e
  | none =>
    simp only [peek, Option.elim, avg_map']
    exact congrArg _ (funext fun v => one v _ (update_self ..))
end AllLive.Proof.Hide
