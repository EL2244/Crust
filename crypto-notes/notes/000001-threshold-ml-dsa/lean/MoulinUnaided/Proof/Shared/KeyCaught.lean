import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Proof.Shared.KeyCaughtGame
import MoulinUnaided.Proof.Shared.KeySteps
import MoulinUnaided.Proof.Shared.NumberTop
open Moulin.Engine Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Moulin.Proof.Tally
open Moulin.Engine (Mid Top Move World Task Rules Mode inTop settle_eq)
open MoulinUnaided.Engine.Shared (Naming answer hybrid Peeks answer_early answer_late)
open MoulinUnaided.Whole.CrsLayer.Caught
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.Parts.Layouts (Cnt)
variable {G : Box.Setup} {α β : Type} {D : Finset (Fin 256)}
namespace Catch

theorem rules_ok (nb : ℕ) : (rules G nb).Ok := Rules.Ok.numbered
  (Proof.Names.layoutFits placing G.cls (fun _ ht => Proof.Placing.placingOk _ (valid ht)) nb)
theorem tenth (ok : G.Ok) (nb : ℕ) : Tenth (rules G nb) := fun a u out lay good hh hub keeps r hr => by
  have := Taken.Lone.tenth ok nb a.back u out (lay.trans (by unfold rules Layouts.rules layoutOf; rfl)) good.back
    (a.t.back_old.symm ▸ hh) hub (a.back_keeps.symm ▸ keeps) r (a.t.back_to.symm ▸ hr)
  have e := congrFun a.back_points u
  rw [show a.back.zero u = a.zero u from congrFun e none,
    show a.back.holds u = a.holds u from funext fun j => congrFun e (some j)] at this
  exact this

abbrev tally := onHub (F := Keyed G D) (nBind (G := G) (ι := Names G))
def gates : Moulin.Engine.Top (coordinator (Keyed G D)) → Bool | .base (.inl (.gate .., _)) => true | _ => false
theorem still_boxing {p : Mid (coordinator (Keyed G D)) β} (h : Cnt gates p 0) : Still (Tally.below tally) (inIdeal p) := fun m => by
  induction p with
  | ret b => rfl
  | coin n f ih => exact fun b => ih b (h b (PMF.mem_support_uniformOfFintype _))
  | ask x f ih =>
    rcases x with (⟨_ | _ | _, _⟩ | _) | _ | _
    exacts [fun r => ih r (h.2 r), fun r => ih r (h.2 r), absurd h.1 (Nat.not_succ_le_zero 0), fun r => ih r (h.2 r), fun r => ih r (h.2 r),
      ih _ (h.2 _)]
theorem cnt_four (μ : Mode (coordinator (Keyed G D))) (w : World (eng G)) (d) : Cnt gates (w.four μ d) 0 := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [.map _ ⟨le_rfl, fun _ => trivial⟩, trivial]
theorem cnt_other (ρ : Rules (eng G)) (s : Crs (eng G)) (μ : Mode (coordinator (Keyed G D))) (x : Move (coordinator (Keyed G D)))
    (hx : ∀ c v, x ≠ .pass c v) (w) : Cnt gates (Moulin.Engine.answer ρ s μ x w) 0 := by
  have hd (x l) : gates (G := G) (D := D) (.draw x l) = false := rfl
  cases x <;> simp only [Moulin.Engine.answer]
  · next y =>
    split
    · next h => rcases y with ⟨_, _⟩ | _
                · obtain ⟨_, rfl⟩ := h; exact .map _ (.call le_rfl)
                · exact .map _ (.call le_rfl)
    · trivial
  · refine .ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (cnt_four _ _ _)) trivial) trivial
  · exact absurd rfl (hx _ _)
  · split
    · split
      · exact .ite (.ite ((cnt_four _ _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _)
          (cnt_settle hd _ _ _ _ _)) trivial
      · trivial
    · trivial
  · trivial
theorem listing (ρ : Rules (eng G)) (S π) (x : Move (coordinator (Keyed G D))) (w m) :
    Tallies (Tally.below tally) (inIdeal (Engine.Shared.answer ρ S (Engine.Shared.hybrid ρ S π ρ.nb) x w)) m fun _ m' => m'.2 = m.2 ∨ Due ρ S w := by
  by_cases hx : ∀ c v, x ≠ .pass c v
  · refine (still_boxing ?_ m).mono fun _ _ e => .inl (e ▸ rfl)
    by_cases hp : Peeks w x
    · obtain ⟨e, d, rfl, he⟩ := hp.coin
      rw [answer_early ρ S _ he]; trivial
    · rw [answer_late ρ S _ hp]; exact cnt_other _ _ _ _ hx _
  push Not at hx
  obtain ⟨c, v, rfl⟩ := hx
  rw [answer_gate]
  rcases hc : w.runs[c]? with _ | a <;> simp only [Moulin.Engine.answer, hc]
  · exact .inl rfl
  split
  swap
  · exact .inl rfl
  next g =>
  simp only [Engine.Shared.hybrid]
  split
  swap
  · simp only [Engine.Shared.real, Moulin.Engine.real]
    cases w.entry ρ _ a <;> exact .inl rfl
  unfold World.finalCall
  rcases hk : a.kept with _ | κ
  · exact .inl rfl
  dsimp only
  rcases ho : κ.out with _ | out
  · exact .inl rfl
  rintro ⟨_ | y, _⟩
  · exact .inl rfl
  show (noted (w.past ρ (S a.dg.1) a κ).back true m).2 = m.2 ∨ _
  by_cases off : (w.past ρ (S a.dg.1) a κ).back.Off
  · obtain ⟨r, hr, off⟩ := off
    exact .inr ⟨c, a, κ, out, ⟨hc, g.1, g.2.1, g.2.2.2⟩, hk, ho, r, Task.back_to _ ▸ hr, off⟩
  · exact .inl (if_neg off)
theorem boxing_bind {E} {F : Face E} (p : Mid F α) (f : α → Mid F β) :
    inIdeal (p >>= f) = inIdeal p >>= fun a => inIdeal (f a) := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    cases x
    exacts [congrArg (Prog.ask _) (funext ih), congrArg (Prog.draw _) (funext ih), ih _]
theorem tallies_bind {p : Mid (coordinator (Keyed G D)) α} {f : α → Mid (coordinator (Keyed G D)) β} {m P P'}
    (h : Tallies (Tally.below tally) (inIdeal p) m P) (hf : ∀ b m', P b m' → Tallies (Tally.below tally) (inIdeal (f b)) m' P') :
    Tallies (Tally.below tally) (inIdeal (p >>= f)) m P' := (boxing_bind p f).symm ▸ h.bind hf
attribute [local irreducible] crs trapdoors in
theorem lists (ν : Naming (eng G)) (ρ : Rules (eng G)) : CrsLayer.Caught.Lists (F := Keyed G D) (nBind (G := G) (ι := Names G)) ν ρ (·.2) := by
  refine ⟨fun β i m => ?_, fun x t m => ?_⟩
  · refine tallies_bind (still_boxing cnt_string m) fun s _ e => ?_
    exact tallies_bind (still_boxing (Shapes.cnt_planting ν fun _ _ => rfl) _) fun π _ e' => ⟨rfl, e'.trans e⟩
  · exact tallies_bind (listing ρ _ _ x t.2 m) fun _ _ e => e
end Catch

attribute [local irreducible] Game.chance Layer.run in
theorem caught : Caught := fun G _ D nb last B ok =>
  (listed_le (pulled (ProtocolLayer.bound false last) Store.ring (KeyStore.withTrapdoors D)) (0, []) ((serves G).2.2.2 ok) (Catch.rules_ok nb)
    (Catch.tenth ok nb) (Catch.lists _ _) rfl ((coinsOf D nb).run B)).trans_eq
      (hitting_eq D _ _ (ProtocolLayer.bound false last) (rules G nb) _ B).symm
end MoulinUnaided.Whole.Parts
