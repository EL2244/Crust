import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
/-! # The game between is built from its primitive steps -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene}

/-- Programs made of reads, fresh values, draws, flags and notes. -/
inductive Built : {α : Type} → Traced c α → Prop
  | pure {α} (a : α) : Built (pure a)
  | bind {α β} {m : Traced c α} {f : α → Traced c β} : Built m → (∀ a, Built (f a)) → Built (m >>= f)
  | use (s) : Built (use s)
  | fresh (s) : Built (fresh s)
  | draw {α} (l : PMF α) : Built (draw l)
  | flag (P) : Built (flag P)
  | note (l) : Built (note l)
  | again : Built (fun t => Pure.pure ((), { t with twice := True }))
  | look {α} {m : Trace c → Traced c α} : (∀ t, Built (m t)) → Built (fun t => m t t)
namespace Built
variable {α β : Type}
theorem map {m : Traced c α} (f : α → β) (h : Built m) : Built (f <$> m) := by
  have : f <$> m = m >>= fun a => Pure.pure (f a) := rfl
  rw [this]; exact h.bind fun _ => .pure _
theorem each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Built (f i)) : Built (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem mapM {f : β → Traced c α} (h : ∀ i, Built (f i)) (l : List β) : Built (l.mapM f) := by
  have loop (l : List β) (acc : List α) : Built (List.mapM.loop f l acc) := by
    induction l generalizing acc with
    | nil => exact .pure _
    | cons x l ih => exact (h x).bind fun _ => ih _
  exact loop l []
theorem foldlM {f : β → α → Traced c β} (h : ∀ k a, Built (f k a)) (l : List α) (k : β) : Built (l.foldlM f k) := by
  induction l generalizing k with
  | nil => exact .pure _
  | cons x l ih => exact (h k x).bind ih
theorem ite {P : Prop} [Decidable P] {m m' : Traced c α} (h : Built m) (h' : Built m') : Built (if P then m else m') := by
  split <;> assumption
theorem serveT {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Built (h x s)) (p : Prog Q R α) (s : σ) :
    Built (serveT h p s) := by
  induction p generalizing s with
  | ret a => exact .pure _
  | draw l k ih => exact (Built.draw l).bind fun b => ih b s
  | ask x k ih => exact (hh x s).bind fun r => ih r.1 r.2
theorem own (x) : Built (own (c := c) x) := by
  rcases x with (z | z | z) | x
  · exact .use _
  · exact .use _
  · exact (Built.use _).bind fun s => (Built.use _).map _
  · exact .use _
theorem hidden (r : Option (Run c.p)) (z) : Built (hidden r z) := by
  cases r
  · exact .draw _
  · exact .fresh _
theorem pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r P d) (f : Stream → Γ) : Built (pairsAt (c := c) r P d f) :=
  .each fun _ => .each fun _ => .ite ((hidden _ _).map _) (.draw _)
theorem frontAt (n z) : Built (frontAt (c := c) n z) := by
  unfold Hashed.frontAt
  split
  · exact (Built.fresh _).map _
  · exact .draw _
theorem digAt (z) : Built (digAt (c := c) z) := (Built.use _).map _
theorem linkAt (n msg l) : Built (linkAt (c := c) n msg l) := by
  induction l with
  | nil => exact digAt _
  | cons x l ih => exact ih.bind fun _ => digAt _
end Built
/-- The places of a request are read by built programs. -/
structure Where.Made (w : Where c) : Prop where
  coinIn : ∀ V t, Built (w.coinIn V t)
  lockIn : ∀ y, Built (w.lockIn y)
  labelIn : Built w.labelIn
  link : Built w.link
  rid : Built w.rid
theorem Where.built_none : (Where.none (c := c)).Made := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, .pure _⟩
theorem Where.Made.raw {w : Where c} (h : w.Made) (x) : Built (w.raw x) := by
  rcases x with ⟨y | y, t⟩ | y | ⟨lab, g, a, j⟩ | d | d | d
  · exact (h.coinIn _ _).bind fun _ => .frontAt _ _
  · exact .draw _
  · exact (h.lockIn _).bind fun _ => .frontAt _ _
  · refine h.labelIn.bind fun l => ?_
    cases l
    · exact .draw _
    · exact (Built.hidden _ _).map _
  all_goals exact h.link.bind fun _ => .pairsAt ..
theorem built_cached {w : Where c} (h : w.Made) (x T) : Built (cached w x T) := by
  rcases x with y | x
  · exact y.elim
  · simp only [cached]
    split
    · exact .pure _
    · exact (h.raw x).map _
variable (ω : Table c.p lock) (key : Keys c) (k : Notes c)
theorem built_takeCells (run ρ j rid) (C : Cells c) : Built (takeCells run ρ j rid C) :=
  .foldlM (fun _ _ => .ite (.pure _) ((Built.hidden _ _).map _)) _ _
theorem built_back {w : Where c} (h : w.Made) (mv B) : Built (back ω w mv B) := by
  have plain {α : Type} (p : Act c.p lock W.Q W.R α) (T) := Built.serveT (built_cached h) p T
  cases mv with
  | join n ns =>
    refine (plain _ _).bind fun y => ?_
    split
    · exact h.rid.bind fun _ => (built_takeCells ..).bind fun _ => .pure _
    · exact .pure _
  | round3 a j psi psi' =>
    simp only [back]
    split
    · exact h.link.bind fun _ => (Built.hidden _ _).bind fun _ => (Built.flag _).bind fun _ => (Built.pure _).bind fun _ =>
        (plain _ _).bind fun _ => .pure _
    · exact (Built.pure _).bind fun _ => (plain _ _).bind fun _ => .pure _
  | _ => exact (plain _ _).bind fun _ => .pure _
theorem built_whereOf (q : Query c) : (whereOf key k q).Made := by
  have n := Where.built_none (c := c)
  unfold whereOf
  split
  · exact { n with lockIn := fun _ => .pure _, coinIn := fun _ _ => .pure _ }
  · split
    · refine { n with rid := .digAt _, coinIn := fun _ _ => ?_ }
      dsimp only
      split <;> first | exact (Built.digAt _).bind fun _ => .pure _ | exact (Built.pure _).bind fun _ => .pure _ | exact .pure _
    · exact n
  · split
    · exact { n with labelIn := (Built.use _).map _ }
    · exact n
  · split
    · exact { n with link := .linkAt .. }
    · exact n
  · split
    · split
      · exact { n with link := .linkAt .. }
      · exact n
    · exact n
  · split
    · split
      · exact { n with link := .linkAt .., lockIn := fun _ => (Built.linkAt ..).map _ }
      · exact n
    · exact n
  · exact n
theorem built_probe (r : Run c.p) (z v) : Built (probe r z v) := by
  have : probe r z v = fun t => (if Spot.hid r (.mac z) ∈ t.read then fun t => pure ((), { t with twice := True }) else
      (do let u : Fin 32 → Fin 256 ← use (.hid r (.mac z)); flag fun _ => ofFn u = v) : Traced c Unit) t := by
    funext t; unfold probe; split <;> rfl
  rw [this]
  exact Built.look fun _ => .ite .again ((Built.use _).bind fun _ => .flag _)
theorem built_macOf (r : Run c.p) (x) : Built (macOf r x) := by
  unfold macOf
  split <;> first | exact (Built.use _).map _ | exact .pure _
theorem built_probes (q : Query c) : Built (probes key k q) := by
  unfold probes
  split
  · split
    · refine .ite ?_ (.pure _)
      split
      · split
        · exact built_probe ..
        · exact .pure _
      · exact .pure _
    · exact .pure _
  · split
    · refine .ite ?_ (.pure _)
      split
      · exact (Built.use _).bind fun _ => (Built.mapM (fun _ => built_macOf ..) _).bind fun _ => built_probe ..
      · exact .pure _
    · exact .pure _
  · exact .pure _
theorem built_serve {w : Where c} (h : w.Made) (x B) : Built (serve ω w x B) := by
  rcases x with mv | x
  · exact built_back ω h mv B
  · exact (Built.own x).map _
theorem built_streamAt (x B) : Built (streamAt ω key k x B) := by
  unfold streamAt
  dsimp only
  split
  · exact (built_back ω (built_whereOf ..) _ _).bind fun _ => (Built.use _).bind fun _ => .pure _
  · refine (Built.serveT (built_serve ω (built_whereOf ..)) _ _).bind fun _ => (Built.use _).bind fun _ => ?_
    split
    · exact .pure _
    · exact (Built.use _).map _
theorem built_served (q : Query c) (B) : Built (served ω key k q B) := by
  unfold served
  split
  · exact built_streamAt ..
  · exact Built.serveT (built_serve ω (built_whereOf ..)) _ _
theorem built_step (q : Query c) (st) : Built (step ω key q st) :=
  (built_probes ..).bind fun _ => (built_served ..).bind fun _ => (Built.note _).bind fun _ => (Built.flag _).bind fun _ => .pure _
end Refine.GyreHelpedBatch.Play.Hashed
