import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.ComCoinCount
import MoulinUnaided.Proof.Shared.RunBase
import MoulinUnaided.Proof.Whole.Crs.CoinBase
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical Finset
open _root_.Common (Two ofCoins)
open Common.Law (Calls)
open _root_.Common (Layer onBelow)
open Common.Hop (Weigh)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map calls_side spends_true weigh_map)
open MoulinUnaided.Whole.LatticeCommit (Reply Bits)
open Moulin.Engine.Maj.Com (calls_call calls_serve)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Store Suits)
variable {G : Setup} {F : Face G} {α β ι X : Type} {D : Finset (Fin 256)}

def isPoint : Tell F ι X → Bool | .ask _ => true | _ => false
theorem point_calls {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ} (x : Act (upper F)) (u : Book G ι) :
    Calls isPoint (layer (X := X) D name gate nb μ x u) 1 := by
  have one (y : Tell F ι X) (hy : isPoint y = false := by rfl) : Calls isPoint (call y : Telling F ι X y.Reply) 0 := Maj.Com.calls_call y hy
  have look : Calls isPoint (CrsLayer.look (F := F) (ι := ι) (X := X)) 0 := one (.move .look)
  have other (y : Tell F ι X) {γ : Type} (g : y.Reply → γ) {n} (hy : isPoint y = false := by rfl) :
      Calls isPoint (g <$> (call y : Telling F ι X y.Reply)) n := Toss.calls_mono (Toss.calls_map _ (one y hy)) (Nat.zero_le _)
  have opens (n : ℕ) (u : Book G ι) : Calls isPoint (opens (F := F) (X := X) n u) 0 := by
    refine Toss.calls_bind (n := 0) (m := 0) look fun s => ?_
    have fin {p : Prop} {i : Decidable p} (d l) :
        Calls isPoint (if p then call (Tell.last d l) else pure () : Telling F ι X Unit) 0 := by
      split
      exacts [one (.last d l), trivial]
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      split
      · split
        · exact Toss.calls_bind (n := 0) (m := 0) (one (.lead _)) fun y => Toss.calls_map _ (fin ..)
        · exact Toss.calls_map _ (fin ..)
      · exact Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | ⟨e, d⟩ | ⟨n, v⟩ | ⟨n, r, held, off⟩ | _) | p
  · exact other (.move (.base (y, none))) _
  · exact other (.block s) _
  · simp only [layer]
    split
    · trivial
    split
    swap
    · trivial
    refine Toss.calls_bind (n := 0) (m := 1) look fun s => Toss.calls_bind (n := 0) (m := 1) (one (.start ..)) fun y => ?_
    cases y
    · trivial
    exact Toss.calls_bind (n := 0) (m := 1) (one (.ring _)) fun _ => Toss.calls_bind (n := 0) (m := 1) (one (.ring _)) fun _ _ _ => trivial
  · exact other (.move (.audit n)) _
  · trivial
  · refine Toss.calls_bind (n := 0) (m := 1) look fun s => ?_
    split
    · split
      · exact Toss.calls_bind (n := 0) (m := 1) (one (.move (.pass ..))) fun _ => trivial
      · trivial
    · trivial
  · have go (u : Book G ι) (m) : Calls isPoint (call (Tell.move (F := F) (X := X) (.reply n r held off)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) m :=
      Toss.calls_mono (Toss.calls_bind (n := 0) (m := 0) (one (.move (.reply n r held off))) fun _ => Toss.calls_map _ (opens n u)) (Nat.zero_le _)
    refine Toss.calls_bind (n := 0) (m := 1) look fun s => ?_
    repeat' split
    all_goals first
      | exact other (.move (.audit n)) _
      | exact go _ _
      | exact Toss.calls_bind (n := 1) (m := 0) (Maj.Com.calls_call (b := true) (Tell.ask _) rfl) fun _ =>
          Toss.calls_bind (n := 0) (m := 0) (one (.fix ..)) fun _ => go _ _
  · exact Toss.calls_mono (Toss.calls_map _ look) (Nat.zero_le _)
  · exact Toss.calls_map _ (Maj.Com.calls_call (b := true) (Tell.ask p) rfl)

variable (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (k : Supply D G)
abbrev Ask (G : Setup) := Redraw.Call (Point G) (Piece × Bits)
abbrev Ask.Reply : Ask G → Type := Redraw.Call.Reply (Val G)
abbrev Side : Option Piece ⊕ K.Z → Type := Two (fun _ => Block) K.V
abbrev Over := Prog (Ask G ⊕ Option Piece ⊕ K.Z) (Two Ask.Reply (Side K))
def far (p : Prog K.Z K.V β) : Over K β :=
  (p.via (R' := Side K) fun z => call (Sum.inr z)).via fun z => call (Sum.inr z)
abbrev Floor := World G × (after K k).σ
def runB (y : Move (coordinator (Named F D))) (w : Floor K k) : Over K (y.Reply × Floor K k) :=
  (fun r : (y.Reply × World G) × (after K k).σ => (r.1.1, r.1.2, r.2)) <$>
    far K ((ofCoins (Engine.Shared.answer ρ ((naming D G).str k.2) (Engine.Shared.real ρ) y w.1)).serve (after K k).around w.2)
def stepB : (y : Move (Named F D)) → Floor K k → Over K (y.Reply × Floor K k)
  | .base y, w => runB K ρ k (.base (.inl y)) w
  | .start j t, w => runB K ρ k (.start j t) w
  | .audit c, w => runB K ρ k (.audit c) w
  | .coin e d, w => runB K ρ k (.coin e d) w
  | .pass c v, w => if ∃ a ∈ (seenOf w.1)[c]?, Suits a.2.1.1 v.2 then runB K ρ k (.pass c v) w else pure (none, w)
  | .reply c r held off, w => runB K ρ k (.reply c r held off) w
  | .look, w => runB K ρ k .look w
def readB (s : Option Piece) (T : Written) : Over K Block :=
  (T.1 s).elim (call (R := Two Ask.Reply (Side K)) (Sum.inr (Sum.inl s))) pure
def picks (m : Lead G) : PMF (List (Point G) × Piece × Bits) := (Maj.Com.late m.K m.made).map fun y => ([point name k m y], y)
def picked (m : Lead G) : Over K (Piece × Bits) :=
  call (R := Two Ask.Reply (Side K)) (Sum.inl (.set (picks name k m))) >>= fun z : Option (List (Point G) × Piece × Bits) =>
    z.elim (sample (Maj.Com.late m.K m.made)) fun z => pure z.2
def boxT : (y : Call F D) → Floor K k × Written → Over K (y.Reply × Floor K k × Written)
  | .move y, w => (fun r => (r.1, r.2, w.2)) <$> stepB K ρ k y w.1
  | .start j t _, w => (fun r => (r.1, r.2, w.2)) <$> stepB K ρ k (.start j t) w.1
  | .ask p, w => (·, w) <$> call (R := Two Ask.Reply (Side K)) (Sum.inl (.ask p))
  | .fix e d v, w => pure ((), (w.1.1.fix e d v, if e = .four then (w.1.2.1, some v.2) else w.1.2), w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> readB K s w.2
  | .ring s, w => pure (((k.1.ring s.slot).1, s.slot), w)
  | .lead m, w => (if Good G m.source then picked name K k m else pure m.y) >>= fun y =>
    (fun W => (y, w.1, W)) <$> if m.Keys then sample (k.write { m with y := y } w.2) else pure w.2
def boxing : Layer F.I (Reply (F := upper F)) α Unit (Ask.Reply (G := G)) Bool where
  σ := Book G (Slot G) × Floor K k × Written
  Z := Option Piece ⊕ K.Z
  V := Side K
  ν := laws (fun _ => unif _) K.ν
  first _ := far K ((fun y => (y.1.2, .empty, (.empty, (k.1, y.2), none), k.first)) <$> K.init)
  host y t := (fun r => (r.1.1, r.1.2, r.2)) <$> (layer D name gate ρ.nb (loose (G := G)) y t.1).serve (boxT name K ρ k) t.2
  last a t := far K ((after K k).last a t.2.1.2)
abbrev isAsk : Ask G → Bool := (· matches .ask _)
theorem far_calls (p : Prog K.Z K.V β) (m : ℕ) : Calls (onBelow isAsk) (far K p) m :=
  Toss.calls_mono (calls_side _ _) (Nat.zero_le _)
theorem readB_calls (s T) : Calls (onBelow isAsk) (readB K s T) 0 := by
  unfold readB
  cases T.1 s
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem stepB_calls (y w) : Calls (onBelow isAsk) (stepB K ρ k y w) 0 := by
  cases y with
  | pass c v => rw [stepB]; split; exacts [Toss.calls_map _ (far_calls ..), trivial]
  | _ => exact Toss.calls_map _ (far_calls ..)
theorem boxing_steps (o : F.Q → Bool) : (boxing name gate K ρ k).Steps (marks o) (onBelow isAsk) (fun _ => True) 1 := by
  refine ⟨fun _ => spends_true (far_calls ..), fun y t _ _ => spends_true ?_, fun _ _ _ => far_calls ..⟩
  refine Toss.calls_map _ ((one_mul 1).symm ▸ calls_serve (c := isPoint) (fun y w => ?_) (point_calls y t.1) t.2)
  rcases y with y | _ | p | _ | _ | s | s | m
  · exact Toss.calls_map _ (stepB_calls ..)
  · exact Toss.calls_map _ (stepB_calls ..)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · exact Toss.calls_map _ (readB_calls ..)
  · trivial
  refine Toss.calls_bind (n := 0) (m := 0) ?_ fun y => Toss.calls_map _ ?_ <;> split
  exacts [⟨le_rfl, fun z => by cases z; exacts [fun _ _ => trivial, trivial]⟩, trivial, fun _ _ => trivial, trivial]
theorem weigh_far {c m : ℕ} {p : Prog (Empty ⊕ K.Z) (Two Nothing K.V) β} (h : Weigh (fun _ => false) c p m) :
    Weigh isAsk c (far K (raise p)) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact h
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
attribute [local irreducible] Engine.Shared.answer Moulin.Engine.answer in
theorem boxing_profile {o : F.Q → Bool} (hK : K.ideal.Profile (o ·.1) (fun _ => false) fun _ => 1) :
    (boxing name gate K ρ k).Profile (marks o) isAsk (max · 1) := fun y (t : Book G (Slot G) × Floor K k × Written) hy => by
  rcases y with ((y | s) | _ | _ | _ | _ | _ | _) | p
  rotate_left
  · refine ⟨(fun b : Block => (some b, [])) <$> readB K s t.2.2, ?_, fun c => ?_⟩
    · show _ <$> Prog.bind (boxT name K ρ k (.block s) t.2) _ = _
      simp only [boxT, readB]
      cases t.2.2.1 s <;> rfl
    · simp only [readB]
      cases t.2.2.1 s
      exacts [⟨le_max_right _ _, fun _ => trivial⟩, trivial]
  iterate 6 cases hy
  · exact ⟨call (R := Two Ask.Reply (Side K)) (Sum.inl (.ask p)), rfl, fun c => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
  obtain ⟨g, e, hw⟩ : ∃ g : Prog K.Z K.V (F.R y), K.answer (y, none) t.2.1.2.1.2 = (·, t.2.1.2.1.2) <$> g ∧
      ∀ c, Weigh isAsk c (far K g) 1 :=
    let ⟨f, hf, hw⟩ := hK (y, none) t.2.1.2.1.2 hy
    ⟨raise f, (raise_lower _).symm.trans ((congrArg raise hf).trans (raise_map _ _)),
      fun c => weigh_far K (hw c)⟩
  by_cases ho : (coordinator (Named F D)).outer (.inl (y, none))
  · refine ⟨(fun r => (some r, [])) <$> far K g, ?_, fun c => Toss.weigh_map _ (hw c) (le_max_right _ _)⟩
    show _ <$> Prog.bind (boxT name K ρ k (.move (.base (y, none))) t.2) _ = _
    rw [boxT, stepB, runB, answer_base, Moulin.Engine.answer, if_pos ho]
    show _ <$> Prog.bind (_ <$> _ <$> far K (Prog.bind (_ <$> _ <$> K.answer (y, none) t.2.1.2.1.2) _)) _ = _
    rw [e]
    clear e hw
    induction g with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
  · refine ⟨pure (none, []), ?_, fun _ => trivial⟩
    show _ <$> Prog.bind (boxT name K ρ k (.move (.base (y, none))) t.2) _ = _
    rw [boxT, stepB, runB, answer_base, Moulin.Engine.answer, if_neg ho]; rfl
end MoulinUnaided.Whole.CrsLayer.Land
