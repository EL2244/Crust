import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Whole.Crs.CoinBoxCount
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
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
open MoulinUnaided.Whole.CrsLayer.Land (Ask Side Over far readB isAsk far_calls readB_calls weigh_far)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf)
variable {G : Setup} {F : Face G} {α β : Type} {D : Finset (Fin 256)}

def isPoint : Call F D → Bool | .inl (.ask _) => true | _ => false
theorem point_calls {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ} (x : Act (upper F)) (u : Book G (Slot G)) :
    Calls isPoint (layer D name gate nb μ x u) 1 := by
  have one (y : Land.Call F D) (hy : isPoint (.inl y) = false := by rfl) : Calls isPoint (tell y) 0 := Maj.Com.calls_call (Sum.inl y) hy
  have look : Calls isPoint (seen (F := F) (D := D)) 0 := one (.move .look)
  have other (y : Land.Call F D) {γ : Type} (g : y.Reply → γ) {n} (hy : isPoint (.inl y) = false := by rfl) :
      Calls isPoint (g <$> tell y) n := Toss.calls_mono (Toss.calls_map _ (one y hy)) (Nat.zero_le _)
  have opens (n : ℕ) (u : Book G (Slot G)) : Calls isPoint (opens (F := F) (D := D) n u) 0 := by
    refine Toss.calls_bind (n := 0) (m := 0) look fun s => ?_
    have fin {p : Prop} {i : Decidable p} (d l) :
        Calls isPoint (if p then tell (F := F) (D := D) (Tell.last d l) else pure () : Asking F D Unit) 0 := by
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
        split
        · exact Toss.calls_bind (n := 0) (m := 0) (Maj.Com.calls_call (b := false) (Sum.inr _) rfl) fun y => Toss.calls_map _ (fin ..)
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
  · have go (u : Book G (Slot G)) (m) : Calls isPoint (tell (F := F) (D := D) (Tell.move (.reply n r held off)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G))) <$> Fourth.opens n u) m :=
      Toss.calls_mono (Toss.calls_bind (n := 0) (m := 0) (one (.move (.reply n r held off))) fun _ => Toss.calls_map _ (opens n u)) (Nat.zero_le _)
    refine Toss.calls_bind (n := 0) (m := 1) look fun s => ?_
    repeat' split
    all_goals first
      | exact other (.move (.audit n)) _
      | exact go _ _
      | exact Toss.calls_bind (n := 1) (m := 0) (Maj.Com.calls_call (b := true) (Sum.inl (Tell.ask _)) rfl) fun _ =>
          Toss.calls_bind (n := 0) (m := 0) (one (.fix ..)) fun _ => go _ _
  · exact Toss.calls_mono (Toss.calls_map _ look) (Nat.zero_le _)
  · exact Toss.calls_map _ (Maj.Com.calls_call (b := true) (Sum.inl (Tell.ask p)) rfl)

variable (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (k : Supply D G) (π : Trapdoor (naming D G).N)
  (x : Fin 256) (E : Event G)
abbrev Floor := World G × K.σ × Option Coin
def runB (y : Move (coordinator (Named F D))) (w : Floor K) : Over K (y.Reply × Floor K) :=
  (fun r : (y.Reply × World G) × K.σ × Option Coin => (r.1.1, r.1.2, r.2)) <$>
    far K ((ofCoins (Engine.Shared.answer ρ (strs k) (mode ρ k π F) y w.1)).serve (closed D K (keysOf k)).around w.2)
def stepB : (y : Move (Named F D)) → Floor K → Over K (y.Reply × Floor K)
  | .base y, w => runB K ρ k π (.base (.inl y)) w
  | .start j t, w => runB K ρ k π (.start j t) w
  | .audit c, w => runB K ρ k π (.audit c) w
  | .coin e d, w => runB K ρ k π (.coin e d) w
  | .pass c v, w => if ∃ a ∈ (seenOf w.1)[c]?, Suits a.2.1.1 v.2 then runB K ρ k π (.pass c v) w else pure (none, w)
  | .reply c r held off, w => runB K ρ k π (.reply c r held off) w
  | .look, w => runB K ρ k π .look w
def picks (o : Opening G) : PMF (List (Point G) × Piece × Bits) := (Maj.Com.late o.K o.made).map fun y => ([o.spot name k y.1], y)
def picked (o : Opening G) : Over K (Piece × Bits) :=
  call (R := Two Land.Ask.Reply (Land.Side K)) (Sum.inl (.set (picks name k o))) >>= fun z : Option (List (Point G) × Piece × Bits) =>
    z.elim (sample (Maj.Com.late o.K o.made)) fun z => pure z.2
def Opening.Fair (o : Opening G) : Prop := o.j ∈ o.d.1.new \ G.C
def askB (p : Point G) (T : Coins G) : Over K (Val G) :=
  (T p).elim (call (R := Two Land.Ask.Reply (Land.Side K)) (Sum.inl (.ask p))) pure
def boxT : (y : Call F D) → Floor K × Written × Coins G → Over K (y.Reply × Floor K × Written × Coins G)
  | .inl (.move y), w => (fun r => (r.1, r.2, w.2)) <$> stepB K ρ k π y w.1
  | .inl (.start j t _), w => (fun r => (r.1, r.2, w.2)) <$> stepB K ρ k π (.start j t) w.1
  | .inl (.ask p), w => (·, w) <$> askB K p w.2.2
  | .inl (.fix e _ v), w => pure ((), if e = .four then (w.1.1, w.1.2.1, some v.2) else w.1, w.2)
  | .inl (.last ..), w => pure ((), w)
  | .inl (.block s), w => (·, w) <$> readB K s w.2.1
  | .inl (.ring s), w => pure ((keysOf k s.slot, s.slot), w)
  | .inl (.lead m), w => sample (unif (Val G)) >>= fun v => (fun W => (m.y, w.1, W,
      (peek w.1.1 m.e m.d).elim w.2.2 fun c => Function.update w.2.2 (Land.point name k m m.y) (some (m.e.mix c v)))) <$>
      if m.Keys then sample (k.write m w.2.1) else pure w.2.1
  | .inr o, w => (·, w) <$> if o.K = keyAt k x then
      if o.Closes x ∧ o.Fair then picked name K k o else sample (Maj.Com.late o.K o.made) else pure o.y
def boxing : Layer F.I (Reply (F := upper F)) α Unit (Land.Ask.Reply (G := G)) Bool where
  σ := Book G (Slot G) × Floor K × Written × Coins G
  Z := Option Piece ⊕ K.Z
  V := Land.Side K
  ν := laws (fun _ => unif _) K.ν
  first _ := far K ((fun y => (y.1.2, .empty, (.empty, y.2, none), k.first, fun _ => none)) <$> K.init)
  host y t := (fun r => (r.1.1, r.1.2, r.2)) <$> (layer D name gate ρ.nb (loosely k x) y t.1).serve (boxT name K ρ k π x) t.2
  last _ t := pure (decide (E t.1 (strs k) t.2.1.1))
theorem stepB_calls (y w) : Calls (onBelow isAsk) (stepB K ρ k π y w) 0 := by
  cases y with
  | pass c v => rw [stepB]; split; exacts [Toss.calls_map _ (far_calls ..), trivial]
  | _ => exact Toss.calls_map _ (far_calls ..)
theorem boxing_steps (o : F.Q → Bool) : (boxing name gate K ρ k π x E).Steps (marks o) (onBelow isAsk) (fun _ => True) 1 := by
  refine ⟨fun _ => spends_true (far_calls ..), fun y t _ _ => spends_true ?_, fun _ _ _ => trivial⟩
  refine Toss.calls_map _ ((one_mul 1).symm ▸ calls_serve (c := isPoint) (fun y w => ?_) (point_calls y t.1) t.2)
  rcases y with (y | _ | p | _ | _ | s | s | m) | o
  · exact Toss.calls_map _ (stepB_calls ..)
  · exact Toss.calls_map _ (stepB_calls ..)
  · simp only [boxT, askB]
    cases w.2.2 p
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · trivial
  · exact Toss.calls_map _ (readB_calls ..)
  · trivial
  · refine Toss.calls_bind (n := 0) (m := 0) (fun _ _ => trivial) fun v => Toss.calls_map _ ?_
    split
    exacts [fun _ _ => trivial, trivial]
  simp only [boxT]
  refine Toss.calls_map _ ?_
  split
  · split
    · exact ⟨le_rfl, fun z => by cases z; exacts [fun _ _ => trivial, trivial]⟩
    · exact fun _ _ => trivial
  · trivial
attribute [local irreducible] Engine.Shared.answer Moulin.Engine.answer in
theorem boxing_profile {o : F.Q → Bool} (hK : K.ideal.Profile (o ·.1) (fun _ => false) fun _ => 1) :
    (boxing name gate K ρ k π x E).Profile (marks o) isAsk (max · 1) := fun y (t : Book G (Slot G) × Floor K × Written × Coins G) hy => by
  rcases y with ((y | s) | _ | _ | _ | _ | _ | _) | p
  rotate_left
  · refine ⟨(fun b : Block => (some b, [])) <$> readB K s t.2.2.1, ?_, fun c => ?_⟩
    · show _ <$> Prog.bind (boxT name K ρ k π x (.inl (.block s)) t.2) _ = _
      simp only [boxT, readB]
      cases t.2.2.1.1 s <;> rfl
    · simp only [readB]
      cases t.2.2.1.1 s
      exacts [⟨le_max_right _ _, fun _ => trivial⟩, trivial]
  iterate 6 cases hy
  · refine ⟨askB K p t.2.2.2, ?_, fun c => ?_⟩
    · show _ <$> Prog.bind (boxT name K ρ k π x (.inl (.ask p)) t.2) _ = _
      simp only [boxT, askB]
      cases t.2.2.2 p <;> rfl
    · simp only [askB]
      cases t.2.2.2 p
      exacts [⟨rfl, le_max_left _ _, fun _ => trivial⟩, trivial]
  obtain ⟨g, e, hw⟩ : ∃ g : Prog K.Z K.V (F.R y), K.answer (y, none) t.2.1.2.1 = (·, t.2.1.2.1) <$> g ∧
      ∀ c, Weigh isAsk c (far K g) 1 :=
    let ⟨f, hf, hw⟩ := hK (y, none) t.2.1.2.1 hy
    ⟨raise f, (raise_lower _).symm.trans ((congrArg raise hf).trans (raise_map _ _)),
      fun c => weigh_far K (hw c)⟩
  by_cases ho : (coordinator (Named F D)).outer (.inl (y, none))
  · refine ⟨(fun r => (some r, [])) <$> far K g, ?_, fun c => Toss.weigh_map _ (hw c) (le_max_right _ _)⟩
    show _ <$> Prog.bind (boxT name K ρ k π x (.inl (.move (.base (y, none)))) t.2) _ = _
    rw [boxT, stepB, runB, answer_base, Moulin.Engine.answer, if_pos ho]
    show _ <$> Prog.bind (_ <$> _ <$> far K (Prog.bind (_ <$> K.answer (y, none) t.2.1.2.1) _)) _ = _
    rw [e]
    clear e hw
    induction g with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
  · refine ⟨pure (none, []), ?_, fun _ => trivial⟩
    show _ <$> Prog.bind (boxT name K ρ k π x (.inl (.move (.base (y, none)))) t.2) _ = _
    rw [boxT, stepB, runB, answer_base, Moulin.Engine.answer, if_neg ho]; rfl
end MoulinUnaided.Whole.CrsLayer.Fourth
