import Moulin.Proof.Majority.Link.FirmScribeReal
import Moulin.Proof.Majority.Roster.FirmPlan
import Moulin.Proof.Majority.Roster.FirmScribeBase
import Moulin.Proof.Majority.String.AfterAll
open Moulin.Proof.FirmUp Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof
namespace Taken
namespace Firm
namespace Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Engine (M Top draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled)
open Moulin.Proof.FirmUp (Book Plea verdict noting)
open MoulinUnaided.Whole.CheckLayer (Low Reading up)
open Moulin.Proof.Real.Firm (adds)
open Moulin.Proof.Real.Firm.Scribe hiding Tied View
open Common (Nothing)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α ι Y : Type} {n : Real.Firm.Scribe.Notes G} {F : ℕ → Run G → Prop} {l : Book}

theorem commits_calm (k) {x : Low G} (w : MoulinUnaided.Whole.CheckLayer.Notes G × MoulinUnaided.Whole.PadLayer.State G) (hx : CalmLow x) (K : Real.Firm.Scribe.Kept w.2.w.1 n F l) :
    Sure (fun r => Real.Firm.Scribe.Kept r.2.2.w.1 n F l) (MoulinUnaided.Whole.CheckKeys.commits k true MoulinUnaided.Whole.CheckLayer.padded x w) := by
  obtain ⟨m, w⟩ := w
  cases x with
  | pass x => exact .map (.of (Real.Firm.Scribe.pad_calm hx w K))
  | seats r => exact K
  | commit r j => exact .any fun _ => .any fun _ => K
  | opening r j σ => exact K.same rfl rfl rfl
  | waive r j L =>
    show Real.Firm.Scribe.Kept (waived w.w.1 r j L) n F l
    have := K.pools r j
    unfold waived
    split
    · next e => rw [e] at this; exact K.put (r := r) (j := j) (by exact this) rfl rfl rfl
    · exact K
def Fits (z : (Post G × Book) × Real.Firm.Scribe.Notes G) : Prop := Real.Firm.Scribe.Kept z.1.1.2.2.2.w.1 z.2 z.2.counts z.1.2
def see (z : Post G × Book) : MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.look (G := G)) := ((viewAt 0 z.1.2.2.2.w.1, none), [])
variable (pads : Bool) (last : α → MoulinUnaided.Box.State G → Book → X Bool)
theorem booked_look (z) : (booked pads last).answer looks z = pure (see z, z) := rfl
theorem host_fits (k x log m) (w : MoulinUnaided.Whole.PadLayer.State G) (h : Real.Firm.Scribe.Kept w.w.1 n n.counts l) : let n' := note x ((viewAt 0 w.w.1, none), [])
    Sure (fun r => Real.Firm.Scribe.Kept r.2.2.2.w.1 (n' r.1 n) (n' r.1 n).counts (Real.Firm.adds x w.w.1 l)) (MoulinUnaided.Whole.CheckKeys.host 0 k true MoulinUnaided.Whole.CheckLayer.padded x (log, m, w)) := by
  refine .map ?_
  rcases ask_cases x with ⟨hx, e, e'⟩ | ⟨c, y, rfl⟩ | ⟨rid, a, u, out, rfl⟩
  · simp only [e, e']
    exact ((layer_calm 0 k hx log).keeps (J := fun w : MoulinUnaided.Whole.CheckLayer.Notes G × MoulinUnaided.Whole.PadLayer.State G => Real.Firm.Scribe.Kept w.2.w.1 n n.counts l) (fun x w => commits_calm k w)
      (.all fun _ => trivial) (m, w) h).mono fun _ j => j.2
  · rw [show MoulinUnaided.Whole.CheckKeys.layer 0 k _ log = (fun m => ((m, []), log)) <$> call (Low.pass (.up ⟨.turn c y, trivial⟩)) from rfl,
      Real.Firm.Scribe.serve_map, Real.Firm.Scribe.serve_call]
    have := pad_up (P := fun s => Real.Firm.Scribe.Kept s _ _ _) (x := .turn c y) trivial w (turn_real (c := c) 0 h y) nofun
    rw [← turned_at 0] at this
    exact .map (.map (.of this))
  · rw [show MoulinUnaided.Whole.CheckKeys.layer 0 k _ log = (fun m => ((m, []), log)) <$> call (Low.pass (.gate rid a u out)) from rfl,
      Real.Firm.Scribe.serve_map, Real.Firm.Scribe.serve_call]
    refine .map (.map ((pad_gate rid a u out w h).mono fun r j => ?_))
    simpa only [note, counts_began, Real.Firm.adds] using j
theorem booked_fits (x z) (h : Fits z) :
    Sure (fun r => Fits (r.2, noted x (see z.1) r.1 z.2)) ((booked pads last).answer x z.1) := by
  obtain ⟨⟨⟨k, log, m, w⟩, l⟩, n⟩ := z
  refine .map ?_
  rcases naming_cases (fun l => MoulinUnaided.Whole.CheckKeys.host 0 (l.keys id) true MoulinUnaided.Whole.CheckLayer.padded) only x (k, log, m, w) with ⟨_, _, _, _, rfl⟩ | ⟨φ, e⟩
  · exact h
  · exact (congrArg (Sure _) e).mpr (.map (host_fits _ x.1 log m w h))

abbrev Steps (G : Setup) := Engine.Top (MoulinUnaided.Whole.SeedLayer.lower (MoulinUnaided.Whole.CheckLayer.face G) (ComKeys (eng G)) Unit)
def noteTop : (x : Steps G) → MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.look (G := G)) → x.Reply _ → Real.Firm.Scribe.Notes G → Real.Firm.Scribe.Notes G
  | .base x, v, r, n => noted x v r n
  | .draw .., _, _, n => n
  | .enter _ e, _, r, n => if r.isSome then n.began (enterTies e) else n
theorem around_fits (x z) (h : Fits z) :
    Sure (fun r => Fits r.2) (Real.Firm.Scribe.both (lk := .base looks) (booked pads last).around see noteTop x z) := by
  cases x with
  | base x => exact .map (booked_fits pads last x z h)
  | draw => exact .map (.map (.all fun _ => h))
  | enter rid e =>
    refine .map (.map (.map (.of ((pad_enter pads rid.1 e _ h).mono fun r j => ?_))))
    simpa only [Fits, noteTop, counts_began] using j
theorem init_fits : Sure (fun y => Fits (y.2, Notes.empty)) (booked pads last).init := by
  have : (Notes.empty : Real.Firm.Scribe.Notes G).counts = fun _ _ => False := funext₂ fun c u => propext (by simp [Notes.counts, Notes.empty])
  show Real.Firm.Scribe.Kept State.init Notes.empty Notes.empty.counts []
  rw [this]; exact kept_init
theorem init_fst {β} (last' : β → MoulinUnaided.Box.State G → X Bool) : (MoulinUnaided.Whole.CheckKeys.bound pads last').init =
    (fun y : _ × Post G × Book => (y.1, y.2.1)) <$> (booked pads last).init :=
  rfl
theorem answer_fst {β} (last' : β → MoulinUnaided.Box.State G → X Bool) (x) (z : Post G × Book) : (MoulinUnaided.Whole.CheckKeys.bound pads last').answer x z.1 =
    (fun r : _ × Post G × Book => (r.1, r.2.1)) <$> (booked pads last).answer x z := drop_list _ _
theorem chance_eq {Q I σ τ : Type} {R : Q → Type} {lk : Q} {see : τ → R lk} {note} {f : X (I × τ)} {f' h h'}
    {π : τ → σ} {list : τ → Book} {get : σ → MoulinUnaided.Box.State G} (hf' : f' = (fun y => (y.1, π y.2)) <$> f)
    (e : ∀ x z, h' x (π z) = (fun r => (r.1, π r.2)) <$> h x z)
    (hl : ∀ z, h lk z = pure (see z, z)) {J : τ × Real.Firm.Scribe.Notes G → Prop}
    (hJ : ∀ x z, J z → Sure (fun r => J r.2) (Real.Firm.Scribe.both h see note x z)) (hf : Sure (fun y => J (y.2, .empty)) f)
    (book : ∀ z, J z → list z.1 = cook (get (π z.1)) z.2 z.2.counts) (b B) :
    (Game.on Ora.law f h fun o z => FirmUp.verdict b o (get (π z)) (list z)).chance B =
      (Game.on Ora.law f' h' fun o z => judged b o (get z)).chance (scribed lk note .empty B) := by
  have c g := Real.Firm.Scribe.compare hl hJ .empty hf (fun o z => FirmUp.verdict b o (get (π z)) (list z)) (fun o z => judged b o (get (π z))) B g
  refine le_antisymm (on_le _ fun g => ?_) (on_le _ fun g => ?_) <;> rw [hf', play_onto (π := π) e]
  · exact (c g).2 fun a z j => by rw [book z j]; rfl
  · exact (c g).1 fun a z j => by rw [book z j]; rfl
theorem tops_eq (b B) : (tops (booked (G := G) pads (FirmUp.verdict b))).chance B =
    (tops (MoulinUnaided.Whole.CheckKeys.bound pads (judged b))).chance (scribed (.base looks) noteTop .empty B) :=
  chance_eq (Q := Steps G) (R := Top.Reply _) (lk := .base looks) (see := see) (note := noteTop) (h := (booked pads (FirmUp.verdict b)).around)
    (h' := (MoulinUnaided.Whole.CheckKeys.bound pads (judged b)).around) (π := Prod.fst) (list := Prod.snd) (get := fun z : Post G => z.2.2.2.w.1)
    (init_fst pads (FirmUp.verdict b) (judged b)) (fun x z => by
      cases x with
      | base x => exact answer_fst pads (FirmUp.verdict b) (judged b) x z
      | draw => rfl
      | enter rid e => exact drop_list _ _)
    (fun z => booked_look pads (FirmUp.verdict b) z) (around_fits pads (FirmUp.verdict b)) (init_fits pads (FirmUp.verdict b)) (fun _ j => j.book) b B
end Scribe
theorem carried : Carried := fun G b B => by
  rw [Scribe.tops_eq, Scribe.tops_eq]
  exact (MoulinUnaided.Whole.CheckKeys.claims.1 G _ _).1 _
end Firm
end Taken
end Moulin.Proof
