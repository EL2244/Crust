import MoulinUnaided.Proof.EngineWitness.TextAll
import MoulinUnaided.Proof.Shared.WitSound
import MoulinUnaided.Proof.Whole.Crs.Key
import MoulinUnaided.Proof.Whole.Flat.PathGateEnd
open Common Moulin.Proof Moulin.Proof.Late.Wit MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Layouts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk hiding Shows st does acts_reply below mid
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew Ahead echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.DigestLayer.Lines (wide widen)
open MoulinUnaided.Whole.Pairwise.OnHosts.Path (walk_keyed)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown Shows)
open MoulinUnaided.Whole.ProtocolView.Path.Flat (does acts_reply acts_gate)
open Moulin.Proof.Late.Wit (At E task T op Halt waits sends Others old_new mem_all keyed_iff place at_head mem_of_lookup all_old filter_self echo_old Blind blind index)
variable {G : Box.Setup} {π : Plan G} {OK : (z : (V G).Z) → (V G).V z} {OG : Point (E G) → Val (E G)}
  {z : (V G).σ} {c : ℕ} {j h : Box.Party G} {r : Box.Party G → Late.Wit.Halt G} {y : Box.Party G → Said π.k}

open MoulinUnaided.Engine.Witness.Small (lone lone_mem)

theorem lone_block (y) : ∃ c : CrsLayer.Block, c.str (G := E G) c = lone y :=
  ⟨(fun _ => 0, fun _ _ _ => valsOf 16 Q0 0, bareOf (lone (G := E G) y)),
    str_eq (lawM_string (G := E G) 0 ▸ lone_mem y)⟩
theorem unif_mem {β : Type} [Fintype β] [Nonempty β] (b : β) : b ∈ (unif β).support := PMF.mem_support_uniformOfFintype b
theorem answers (hO : ∀ z, OK z ∈ ((V G).ν z).support) (z : (OneWorld.game π.k π.Φ).Z) :
    outer (W₀ := Nothing) (fun _ => ()) (top π OK OG) (.inr z) ∈ ((OneWorld.game π.k π.Φ).ν z).support := by
  rcases z with z | (z | z | z) | z
  · exact z.elim
  · exact hO z
  · exact unif_mem (OG z)
  · exact unif_mem π.blk
  · exact unif_mem (β := z.Reply) _
theorem opens {w v b} {ro : Committee} (hd : π.dr = .of π.k.K w v) (pass : Passes π.k π.dr.pk b ro) (hk : π.keys = ro.keys)
    (hρ : π.ρ = π.k.number (π.k.index b) (ro.shape π.dr.pk)) : ∃ i t₀,
    Walk (outer (W₀ := Nothing) (fun _ => ()) (top π OK OG)) ((OneWorld.game π.k π.Φ).first ()) (i, t₀) ∧
    Path π OK OG (call (OneWorld.Call.take b)) t₀ (some π.ρ) (pack zero (empty π)) := by
  let t : (OneWorld.linked π.k π.Φ).σ := (π.dr, .init, π.dr.pk, (π.dr.pk, ⟨[], Lines.start _⟩), .empty)
  have first : Walk (top π OK OG) ((OneWorld.linked π.k π.Φ).first ()) (((π.dr.pk, ()), π.dr.pk), t) :=
    (hd ▸ (Walk.unif (w, v)).map _ : Walk _ (Pairwise.OnHosts.hosts π.k.K) π.dr).bind (.ret _)
  have take : (OneWorld.taking (β := Bool) π.k π.Φ).host (.take b) (π.dr.pk, []) = (fun _ => (some π.ρ, π.dr.pk, [(π.ρ, π.keys)])) <$>
      call (Sum.inl (Up.seat (hosts π.dr.pk π.ρ π.keys))) := by
    rw [hk, hρ]
    simp only [OneWorld.taking, pass.1, Option.filter, pass.2.1, decide_true, if_true]
    rfl
  refine ⟨_, ((π.dr.pk, []), t), (walk_right first).bind (.ret _),
    comp_walk (L := OneWorld.taking π.k π.Φ) (Γ := OneWorld.linked π.k π.Φ) (r := ()) take ?_⟩
  have e : rows π [] .empty (st _ .empty ⟨[], [], [], []⟩ zero) = (π.dr.pk, ⟨[], Lines.start _⟩) :=
    congrArg (fun x => (π.dr.pk, Lines.Stay.All.mk [] x)) (Function.update_eq_self _ _)
  simp only [inner, empty, e]
  exact .ret _
attribute [local irreducible] crs in
theorem stops {ρ : ℕ} (nb : ℕ) (hG : G.Ok) (ht : (task (G := G) ρ).Ok) (ho : h ∈ (task (G := G) ρ).old) : let t := task (G := G) ρ
    ∃ y, ∃ (a : Box.Party G → Moulin.Engine.Kept (E G)) (r : Box.Party G → Late.Wit.Halt G), (a h).out.isSome ∧
      Ahead t ((Parts.rules G nb).lay t) 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) r ∧ ∀ j ∈ t.old,
        Enter.Hops (crew (scene (Parts.rules G nb) (lone y) t) j) (r j) ∧ (r j).Obeys True ((List.range' 0 21).map (echoAt t 14 j)) Enter.Keeps := by
  intro t
  obtain ⟨hP, hL⟩ := Wit.programs (eng G) (placing (kindOf t)) t (G.cls (homeOf t)).row ht (Wit.placed _ ht)
  have hF : ((Layouts.rules G nb).lay t).Fits t := (Wit.witnesses.2.1 G Unit Unit (fun _ _ => pure false) nb (fun _ _ => True) hG).2.1 _ ht
  obtain ⟨y, a, hk, hout, -⟩ := Wit.plain_calm ((serves G).2.2.2 hG) ht hF hP hL ho
  let D := scene (Layouts.rules G nb) (lone y) t
  have mem : (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) ∈
      (honestRun D 0 fun j => do D.party j (← Moulin.Engine.drawn j)).support := by
    rw [lifts, PMF.mem_support_bind_iff]
    refine ⟨fun j => plainTape (if j = h then 1 else 0) 0, by
      rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ (nulls _ j 0 rfl _ (by split_ifs <;> simp)).1, ?_⟩
    rw [PMF.mem_support_bind_iff]
    exact ⟨fun _ _ => Wit.dull, PMF.mem_support_uniformOfFintype _,
      (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  obtain ⟨r, h1, h2⟩ := together_round (p := crew D) ⟨h, mem_all.2 ho⟩ mem fun j hj => by rw [if_pos hj]; rfl
  exact ⟨y, a, r, hout, h2, fun j hj => ⟨h1 j (mem_all.2 hj),
    eq_true hj ▸ (Enter.obeys_crew (D := D) hF hP (mem_all.2 hj)).hops (h1 j (mem_all.2 hj))⟩⟩
end MoulinUnaided.Whole.Committees.Wit.Even
