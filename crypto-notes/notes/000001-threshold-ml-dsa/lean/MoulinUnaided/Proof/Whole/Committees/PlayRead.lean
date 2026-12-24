import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Committees.PlayLift
open Common MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Over (Site Level)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)
variable {G : Box.Setup} {α : Type} {π : Plan G α} {y : Spot π.s π.k π.last}

theorem opens {w v b w₀ v₀} {r : Committee} (hd : π.d = .of π.k.K w v) (hr : π.dr = .of π.k.K w₀ v₀) (pass : Wit.Passes π.k π.d.pk b r)
    (hk : π.keys = r.keys) (hρ : π.ρ = π.k.number (π.k.index b) (r.shape π.d.pk)) :
    ∃ y, Opens π.d b π.ρ y ∧ Three π [] (π.at (zero 0) (empty _)) y := by
  let t : π.site.new.σ := (π.d, .init, π.d.pk, (π.d.pk, ⟨[], ∅, Lines.start _⟩), .empty)
  have first : Walk π.site.high (π.site.new.first ()) (((π.d.pk, ()), π.d.pk), t) :=
    (hd ▸ (Walk.unif (w, v)).map _ : Walk _ (Pairwise.OnHosts.hosts π.k.K) π.d).bind (.ret _)
  have take : (taking (β := α) π.k (world π.s π.k π.last)).host (.take b) (π.d.pk, []) = (fun _ => (some π.ρ, π.taken)) <$>
      call (Sum.inl (Up.seat (Wit.hosts π.d.pk π.ρ π.keys))) := by
    rw [Plan.taken, hk, hρ]
    simp only [taking, pass.1, Option.filter, pass.2.1, decide_true, if_true]
    rfl
  obtain ⟨T₀, m₀, q₀⟩ := (walk_up (π := π) (p := (whole π.s π.k π.last).first ()) (a := (_, (π.d.pk, []), t))
    ((Wit.Gate.walk_right first).bind (.ret _))).tabled ans_mem (fun _ => none) nofun
  let u : Notes π.k.N (T G) := { Notes.init with host := Wit.hosts π.d.pk π.ρ π.keys }
  let t' : π.site.new.σ := (π.d, u, π.d.pk, (π.d.pk, ⟨[], ∅, Lines.start _⟩), ⟨[], [], false, Wit.hosts π.d.pk π.ρ π.keys⟩)
  obtain ⟨T₁, m₁, q₁⟩ := (walk_up (π := π) (under_call.1 (Wit.Gate.comp_walk (L := taking (β := α) π.k (world π.s π.k π.last))
    (Γ := linked π.k (world π.s π.k π.last)) (O₀ := fun _ => ()) (O := π.site.high) (r := ()) (s' := t) (s'' := t') take (.ret _)))).tabled
    ans_mem T₀ q₀
  let z' : CheckKeys.Post G := ([], (zero (G := G) 0).2)
  refine ⟨((π.taken, t'), T₁), ⟨_, (_, T₀), m₀, rfl, m₁⟩, (π.dr, .init, (), (.empty, Engine.Shared.Carry.lay _ .empty ⟨[], [], [], []⟩ z'), ⟨[], [], false⟩),
    t', ⟨_, rfl, rfl, _, _, _, _, z', rfl, rfl, ⟨rfl, ⟨rfl, rfl, nofun⟩, fun _ _ h => (by simp [empty] at h), le_rfl,
      fun _ h => (by cases h), .nil⟩, List.nil_prefix⟩, ⟨[], u, rfl, rfl, ?_, rfl, fun _ _ => rfl, fun _ _ => .inl ⟨rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simp [u, Notes.init, Pairwise.Notes.init]⟩, rfl, q₁⟩
  exact congrArg (fun l => (π.d, u, π.d.pk, (π.d.pk, Lines.Ends.All.mk [] ∅ l), _)) (Function.update_eq_self _ _).symm
end MoulinUnaided.Whole.Committees.Play
