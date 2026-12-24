import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.ComCoinCount
import MoulinUnaided.Proof.Shared.Plan
import MoulinUnaided.Proof.Whole.Crs.ChainPlan
open Common Common.Hop MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
open Common (Two ofCoins)
open Common.Law (Calls)
open Common (Layer onBelow)
open Common.Hop (Weigh)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map calls_side spends_true weigh_map)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (calls_call calls_serve)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β ι X : Type} {D : Finset (Fin 256)}

def isRing : Tell F ι X → Bool | .ring (.string ..) | .start _ _ (.string ..) | .block _ => true | _ => false
theorem ring_calls {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ} (x : Moulin.Engine.Act (upper F)) (u : Book G ι) :
    Calls isRing (layer (X := X) D name gate nb μ x u) 2 := by
  have one (y : Tell F ι X) (hy : isRing y = false := by rfl) : Calls isRing (call y : Telling F ι X y.Reply) 0 :=
    Moulin.Engine.Maj.Com.calls_call y hy
  have look : Calls isRing (look (F := F) (ι := ι) (X := X)) 0 := one (.move .look)
  have other (y : Tell F ι X) {γ : Type} (g : y.Reply → γ) {n} (hy : isRing y = false := by rfl) :
      Calls isRing (g <$> (call y : Telling F ι X y.Reply)) n := Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (one y hy)) (Nat.zero_le _)
  have opens (n : ℕ) (u : Book G ι) : Calls isRing (opens (F := F) (X := X) n u) 0 := by
    refine Moulin.Engine.Toss.calls_bind (n := 0) (m := 0) look fun s => ?_
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      have fin {p : Prop} {i : Decidable p} (d l) :
          Calls isRing (if p then call (Tell.last d l) else pure () : Telling F ι X Unit) 0 := by
        split
        exacts [one (.last d l), trivial]
      split
      · split
        · exact Moulin.Engine.Toss.calls_bind (n := 0) (m := 0) (one (.lead _)) fun y => Moulin.Engine.Toss.calls_map _ (fin ..)
        · exact Moulin.Engine.Toss.calls_map _ (fin ..)
      · exact Moulin.Engine.Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | d | ⟨n, v⟩ | ⟨n, r, q, o⟩ | _) | p
  · exact other (.move (.base (y, none))) _
  · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (Moulin.Engine.Maj.Com.calls_call (b := true) (Tell.block s) rfl)) (by decide)
  · simp only [layer]
    split
    · trivial
    split
    swap
    · trivial
    have most (y : Tell F ι X) : Calls isRing (call y : Telling F ι X y.Reply) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
    refine Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) look fun s => Moulin.Engine.Toss.calls_bind (n := 1) (m := 1) (most (.start ..)) fun y => ?_
    cases y
    · trivial
    exact Moulin.Engine.Toss.calls_bind (n := 1) (m := 0) (most (.ring _)) fun _ =>
      Moulin.Engine.Toss.calls_bind (n := 0) (m := 0) (one (.ring (.fixed _))) fun _ _ _ => trivial
  · exact other (.move (.audit n)) _
  · trivial
  · refine Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) look fun s => ?_
    split
    · split
      · exact Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) (one (.move (.pass ..))) fun _ => trivial
      · trivial
    · trivial
  · have go (u : Book G ι) : Calls isRing (call (Tell.move (F := F) (X := X) (.reply n r q o)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) 2 :=
      Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) (one (.move (.reply n r q o))) fun _ => Moulin.Engine.Toss.calls_map _ (Moulin.Engine.Toss.calls_mono (opens n u) (Nat.zero_le _))
    refine Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) look fun s => ?_
    repeat' split
    all_goals first
      | exact other (.move (.audit n)) _
      | exact go _
      | exact Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) (one (.ask _)) fun _ => Moulin.Engine.Toss.calls_bind (n := 0) (m := 2) (one (.fix ..)) fun _ => go _
  · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ look) (Nat.zero_le _)
  · exact other (.ask p) _

variable (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Moulin.Engine.Rules G) (n : ℕ) (k : Supply D G)
abbrev Ask := Redraw.Call (Option Moulin.Engine.Piece) (Moulin.Engine.Piece × Bits)
abbrev Ask.Reply : Ask → Type := Redraw.Call.Reply Block
abbrev Side : Moulin.Engine.Point G ⊕ K.Z → Type := Two (fun _ => Moulin.Engine.Val G) K.V
abbrev Over := Prog (Ask ⊕ Moulin.Engine.Point G ⊕ K.Z) (Two Ask.Reply (Side K))
def far (p : Prog K.Z K.V β) : Over K β :=
  (p.via (R' := Side K) fun z => call (Sum.inr z)).via fun z => call (Sum.inr z)
def readB (s : Option Moulin.Engine.Piece) (T : Written) : Over K Block :=
  (T.1 s).elim (call (R := Two Ask.Reply (Side K)) (Sum.inl (.ask s))) pure
def picks (m : Lead G) : PMF (List (Option Moulin.Engine.Piece) × Moulin.Engine.Piece × Bits) :=
  (Moulin.Engine.Maj.Com.late m.K m.made).map fun y => ([some (k.total { m with y := y })], y)
def picked (m : Lead G) : Over K (Moulin.Engine.Piece × Bits) :=
  call (R := Two Ask.Reply (Side K)) (Sum.inl (.set (picks k m))) >>= fun z : Option (List (Option Moulin.Engine.Piece) × Moulin.Engine.Piece × Bits) =>
    z.elim (sample (Moulin.Engine.Maj.Com.late m.K m.made)) fun z => pure z.2
def stepB (s : Moulin.Engine.Crs G) (y : Moulin.Engine.Move (SeedLayer.lower F (ComKeys G) Unit)) (w : Moulin.Engine.World G × K.σ × Written) : Over K (y.Reply × Moulin.Engine.World G × K.σ × Written) :=
  (fun r : (y.Reply × Moulin.Engine.World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
    far K ((ofCoins (answer ρ (fun _ => s) (real ρ) y w.1)).serve K.around w.2.1)
def consts : Block := (k.first.1 none).getD 0
def boxT : (x : Tell F (ComKeys G) Unit) → Moulin.Engine.World G × K.σ × Written → Over K (x.Reply × Moulin.Engine.World G × K.σ × Written)
  | .move y, w => stepB K ρ noStr y w
  | .start j t (.fixed _), w => stepB K ρ ((consts k).str (consts k)) (.start j t) w
  | .start j t (.string s _), w => readB K (some s) w.2.2 >>= fun b => stepB K ρ ((consts k).str b) (.start j t) w
  | .ask p, w => (·, w) <$> call (R := Two Ask.Reply (Side K)) (Sum.inr (Sum.inl p))
  | .fix e d g, w => pure ((), w.1.fix e d g, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> readB K s w.2.2
  | .ring (.fixed b), w => pure (((consts k).keys b, (consts k).keys b), w)
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> readB K (some s) w.2.2
  | .lead m, w => if m.Keys then (if m.n = n then (·, w) <$> picked K k m else
    (fun T => (m.y, w.1, w.2.1, T)) <$> sample (if m.n < n then k.write m w.2.2 else .pure w.2.2)) else pure (m.y, w)
def boxing : Layer F.I (Reply (F := upper F)) α Unit Ask.Reply Bool where
  σ := Book G (ComKeys G) × Moulin.Engine.World G × K.σ × Written
  Z := Moulin.Engine.Point G ⊕ K.Z
  V := Side K
  ν := laws (fun _ => unif _) K.ν
  first _ := far K ((fun y => (y.1.2, .empty, ⟨[], [], [], []⟩, y.2, k.first)) <$> K.init)
  host x t := (fun r => (r.1.1, r.1.2, r.2)) <$>
    (layer (X := Unit) D name gate ρ.nb (loosely n) x t.1).serve (boxT K ρ n k) t.2
  last a t := (· && !t.2.2.2.2) <$> far K (K.last a t.2.2.1)
abbrev isAsk : Ask → Bool := (· matches .ask _)
theorem far_calls (p : Prog K.Z K.V β) (m : ℕ) : Calls (onBelow isAsk) (far K p) m :=
  Moulin.Engine.Toss.calls_mono (calls_side _ _) (Nat.zero_le _)
theorem readB_calls (s T) : Calls (onBelow isAsk) (readB K s T) 1 := by
  unfold readB
  cases T.1 s
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem boxing_steps (o : F.Q → Bool) : (boxing name gate K ρ n k).Steps (marks o) (onBelow isAsk) (fun _ => True) 2 := by
  refine ⟨fun _ => spends_true (far_calls ..), fun x t _ _ => spends_true ?_, fun _ _ _ => Moulin.Engine.Toss.calls_map _ (far_calls ..)⟩
  refine Moulin.Engine.Toss.calls_map _ (calls_serve (c := isRing) (fun y w => ?_) (ring_calls x t.1) t.2)
  rcases y with y | ⟨j, a, b | ⟨s, n⟩⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, n⟩) | m
  · exact Moulin.Engine.Toss.calls_map _ (far_calls ..)
  · exact Moulin.Engine.Toss.calls_map _ (far_calls ..)
  · exact Moulin.Engine.Toss.calls_bind (n := 1) (m := 0) (readB_calls ..) fun _ => Moulin.Engine.Toss.calls_map _ (far_calls ..)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · exact Moulin.Engine.Toss.calls_map _ (readB_calls ..)
  · trivial
  · exact Moulin.Engine.Toss.calls_map _ (readB_calls ..)
  simp only [boxT]
  split
  swap
  · trivial
  split
  · exact Moulin.Engine.Toss.calls_map _ ⟨le_rfl, fun z => by cases z; exacts [fun _ _ => trivial, trivial]⟩
  · exact fun _ _ => trivial
theorem weigh_far {c m : ℕ} {p : Prog (Empty ⊕ K.Z) (Two Nothing K.V) β} (h : Weigh (fun _ => false) c p m) :
    Weigh isAsk c (far K (raise p)) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact h
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
attribute [local irreducible] Moulin.Engine.answer in
theorem boxing_profile {o : F.Q → Bool} (hK : K.ideal.Profile (o ·.1) (fun _ => false) fun _ => 1) :
    (boxing name gate K ρ n k).Profile (marks o) isAsk (max · 1) :=
    fun x (t : Book G (ComKeys G) × Moulin.Engine.World G × K.σ × Written) hx => by
  rcases x with ((y | s) | _ | _ | _ | _ | _ | _) | p
  rotate_left
  · refine ⟨(fun b : Block => (some b, [])) <$> readB K s t.2.2.2, ?_, fun c => ?_⟩
    · show _ <$> Prog.bind (boxT K ρ n k (.block s) t.2) _ = _
      simp only [boxT, readB]
      cases t.2.2.2.1 s <;> rfl
    · simp only [readB]
      cases t.2.2.2.1 s
      exacts [⟨rfl, le_max_left _ _, fun _ => trivial⟩, trivial]
  iterate 6 cases hx
  · exact ⟨call (R := Two Ask.Reply (Side K)) (Sum.inr (Sum.inl p)), rfl, fun c => ⟨le_max_right _ _, fun _ => trivial⟩⟩
  obtain ⟨g, e, hw⟩ : ∃ g : Prog K.Z K.V (F.R y), K.answer (y, none) t.2.2.1 = (·, t.2.2.1) <$> g ∧
      ∀ c, Weigh isAsk c (far K g) 1 :=
    let ⟨f, hf, hw⟩ := hK (y, none) t.2.2.1 hx
    ⟨raise f, (raise_lower _).symm.trans ((congrArg raise hf).trans (raise_map _ _)),
      fun c => weigh_far K (hw c)⟩
  by_cases ho : (SeedLayer.lower F (ComKeys G) Unit).outer (y, none)
  · refine ⟨(fun r => (some r, [])) <$> far K g, ?_, fun c => Moulin.Engine.Toss.weigh_map _ (hw c) (le_max_right _ _)⟩
    show _ <$> Prog.bind (boxT K ρ n k (.move (.base (y, none))) t.2) _ = _
    rw [boxT, stepB, answer_late (F := SeedLayer.lower F (ComKeys G) Unit) (x := .base (y, none)) _ _ _ id, Moulin.Engine.answer, if_pos ho]
    show _ <$> Prog.bind (_ <$> far K (Prog.bind (K.answer (y, none) t.2.2.1) _)) _ = _
    rw [e]
    clear e hw
    induction g with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
  · refine ⟨pure (none, []), ?_, fun _ => trivial⟩
    show _ <$> Prog.bind (boxT K ρ n k (.move (.base (y, none))) t.2) _ = _
    rw [boxT, stepB, answer_late (F := SeedLayer.lower F (ComKeys G) Unit) (x := .base (y, none)) _ _ _ id, Moulin.Engine.answer, if_neg ho]; rfl
end MoulinUnaided.Whole.CrsLayer.Chain
