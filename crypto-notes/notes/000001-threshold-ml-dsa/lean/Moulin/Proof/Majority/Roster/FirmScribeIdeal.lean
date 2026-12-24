import Moulin.Proof.Engine.WholeJoin
import Moulin.Proof.Majority.Link.FirmScribeIdeal
import Moulin.Proof.Majority.Roster.FirmScribeBox
import Moulin.Proof.Majority.Roster.HalfAll
open Common.Hop Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts.Layouts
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
variable {G : Setup} {α β ι Y : Type} {n : Real.Firm.Scribe.Notes G}

theorem via_calm (p : X α) : Real.Firm.Scribe.Only (Left Real.Firm.Scribe.Calm) (p.via fun z => Prod.fst <$> Half.pass (G := G) (.up ⟨.ora z, trivial⟩)) := by
  induction p with
  | ret b => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact .bind (.map (.call trivial)) ih
theorem opens_calm (K) (x : Low G) (m) (hx : CalmLow x) : Real.Firm.Scribe.Only (Left Real.Firm.Scribe.Calm) (Half.opensLate K x m) := by
  cases x with
  | pass x => exact .bind (.call hx) fun _ => (via_calm _).map
  | commit => exact .map .sample
  | opening => exact .map (by split_ifs; exacts [.sample, trivial])
  | _ => trivial
theorem opens_pass (K) (x : Ask G) (m z) {N : MoulinUnaided.Whole.PadLayer.Reply x → Real.Firm.Scribe.Notes G} (h : Sure (fun r => Real.Firm.Scribe.Holds (N r.1) r.2.2) (mid x z)) :
    Sure (fun r => Real.Firm.Scribe.Holds (N r.1.1) r.2.2) ((Half.opensLate K (.pass x) m).serve (bare mid) z) := by
  rw [Half.opensLate, Real.Firm.Scribe.serve_bind, Half.pass, Real.Firm.Scribe.serve_call]
  exact h.bind fun r j => ((via_calm _).map.keeps mid_calm (P := fun a => a.1 = r.1) (.map (.all fun _ => rfl)) _ j).mono
    fun a e => e.1 ▸ e.2
theorem layer_pass (b K) (x : Ask G) (log m z) (e : MoulinUnaided.Whole.CheckKeys.layer b K x log = (fun m => ((m, []), log)) <$> call (Low.pass x))
    {N : MoulinUnaided.Whole.PadLayer.Reply x → Real.Firm.Scribe.Notes G} (h : Sure (fun r => Real.Firm.Scribe.Holds (N r.1) r.2.2) (mid x z)) :
    Sure (fun r => Real.Firm.Scribe.Holds (N r.1.1.1.1) r.2.2) (((MoulinUnaided.Whole.CheckKeys.layer b K x log).serve (Half.opensLate K) m).serve (bare mid) z) := by
  rw [e, Real.Firm.Scribe.serve_map, Real.Firm.Scribe.serve_call, Real.Firm.Scribe.serve_map]
  exact .map (opens_pass K x m z h)
theorem layer_holds (b K) (x : Ask G) (log m) (z : MoulinUnaided.Whole.PadLayer.Kept G × MoulinUnaided.Box.State G × Book) (h : Real.Firm.Scribe.Holds n z.2) :
    Sure (fun r => Real.Firm.Scribe.Holds (note x ((viewAt b z.2.1, none), []) r.1.1.1 n) r.2.2)
      (((MoulinUnaided.Whole.CheckKeys.layer b K x log).serve (Half.opensLate K) m).serve (bare mid) z) := by
  rcases ask_cases x with ⟨hx, e, -⟩ | ⟨c, y, rfl⟩ | ⟨rid, a, u, out, rfl⟩
  · simp only [e]
    exact (((layer_calm _ _ hx _).serve (opens_calm _) _).keeps mid_calm (.all fun _ => trivial) _ h).mono fun _ j => j.2
  · exact layer_pass b K _ log m z rfl (N := fun _ => n.turned c (viewAt b z.2.1) y) (by rw [turned_at]; exact mid_turn 0 c y z h)
  · exact layer_pass b K (.gate rid a u out) log m z rfl (N := fun r => if Option.isSome r then n.began (gateTies a u out) else n)
      (mid_gate rid a u out z h)

variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
abbrev late := Half.late (G := G) (α := Unit) ring k
def top := Law.nest (late ring k).host (bare mid)
def first : X ((Y × Unit) × (late ring k).σ × MoulinUnaided.Whole.PadLayer.Kept G × MoulinUnaided.Box.State G × Book) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((late ring k).first ()).serve (bare mid) (([], fun _ => (∅, 0)), .init, [])
theorem play_ideal (l : α → MoulinUnaided.Box.State G × Book → X β) (A : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α) :
    play (pure ((), .init, [])) (noting MoulinUnaided.Box.answer FirmUp.adds) l (ideal ring k A) =
      play (first ring k) (top ring k) (fun a z => l a z.2.2) A := by
  have e : play (pure ((), .init, [])) (noting MoulinUnaided.Box.answer FirmUp.adds) l (ideal ring k A) =
      play (pure ((), .init, [])) Real.Firm.Scribe.low l (MoulinUnaided.Whole.PadLayer.plain.run ((Half.late ring k).run A)) := by
    rw [ideal, relay_run]; simp only [play, Real.Firm.Scribe.serve_via]; rfl
  exact e.trans ((play_layer ..).trans (play_layer ..))

def sees (z : (late ring k).σ × MoulinUnaided.Whole.PadLayer.Kept G × MoulinUnaided.Box.State G × Book) : MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.look (G := G)) :=
  ((viewAt (z.1.2.1.values ring z.1.1) z.2.2.1, none), [])
theorem top_look (z) : top ring k looks z = pure (sees ring k z, z) := rfl
theorem top_holds (x) (z : ((late ring k).σ × MoulinUnaided.Whole.PadLayer.Kept G × MoulinUnaided.Box.State G × Book) × Real.Firm.Scribe.Notes G) (h : Real.Firm.Scribe.Holds z.2 z.1.2.2) :
    Sure (fun r => Real.Firm.Scribe.Holds r.2.2 r.2.1.2.2) (Real.Firm.Scribe.both (lk := looks) (top ring k) (sees ring k) noted x z) := by
  refine .map ?_
  obtain ⟨⟨⟨y, w⟩, s⟩, n⟩ := z
  rcases naming_cases (fun l x w => let K := l.keys (ring y · |>.1); (fun r => (r.1.1, r.1.2, r.2)) <$>
    (MoulinUnaided.Whole.CheckKeys.layer (l.values ring y) K x w.1).serve (Half.opensLate K) w.2) (fun _ i => i) x w with ⟨_, _, _, _, rfl⟩ | ⟨φ, e⟩
  · exact h
  · refine .map ?_
    simp only [late, Half.late, e, Real.Firm.Scribe.serve_map]
    exact .map (.map (.map (layer_holds _ _ x.1 _ _ s h)))
theorem first_holds : Sure (fun y => Real.Firm.Scribe.Holds (G := G) .empty y.2.2.2) (first ring k) :=
  .map (((draws_only _).map.keeps mid_calm (.all fun _ => trivial) _ ⟨⟨_, kept_init, nofun⟩, shown_init⟩).mono fun _ j => j.2)

theorem ideal_le (b) (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y Plea) :
    (game (judged b)).chance (ideal ring k (scribed looks noted .empty B)) ≤ (FirmUp.game b).chance (ideal ring k B) := by
  unfold game FirmUp.game
  refine Real.Firm.Scribe.on_le _ fun g => ?_
  have e := play_onto (h := MoulinUnaided.Box.answer) (h' := noting MoulinUnaided.Box.answer FirmUp.adds) (π := Prod.fst) (fun x z => drop_list _ _)
    (pure ((), (.init : MoulinUnaided.Box.State G), [])) (judged b) (ideal ring k (scribed looks noted .empty B))
  rw [map_pure] at e
  rw [e, play_ideal, play_ideal]
  refine (Real.Firm.Scribe.compare (top_look ring k) (J := fun z => Real.Firm.Scribe.Holds z.2 z.1.2.2) (top_holds ring k) .empty (first_holds ring k)
    (fun a z => FirmUp.verdict b a z.2.2.1 z.2.2.2) (fun a z => judged b a z.2.2.1) B g).1 fun a z ⟨⟨F, K, hF⟩, _⟩ => ?_
  rw [K.book]
  exact verdict_mono g b a _ _ hF
end Scribe
theorem boxed_holds : Boxed := fun G ι Y ring k Hides ε b B good covered => by
  have h := Half.claims.1 G _ ι Y ring k Hides ε _ (Real.Firm.Scribe.scribed Scribe.looks Scribe.noted .empty B) good
    (fun y => Scribe.scribed_calls rfl _ (covered y)) (Scribe.judged_unlisted (b := b))
  rw [MoulinUnaided.Whole.PadLayer.claims.2.2.1 G _ _ _ Real.Firm.Scribe.judged_unread, MoulinUnaided.Join.boxed G _ _ _ Real.Firm.Scribe.judged_blind, ← relay_run] at h
  rw [Scribe.boxed_eq]
  exact h.trans (add_le_add (Scribe.ideal_le ring k b B) le_rfl)
end Firm
end Taken
end Moulin.Proof
