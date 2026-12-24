import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.EngineWitness.TextAll
import MoulinUnaided.Proof.Shared.LinkWitJoin
import MoulinUnaided.Proof.Shared.LinkWitNet
import MoulinUnaided.Whole.Parts.Rules
open Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Shared.Carry MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Shared.Carry (Pair Sides Reads Rel)
open Moulin.Proof.Late.Wit (E W T top)
open _root_.Common (Two)
open _root_.Common (Nothing)
variable {G : Box.Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

abbrev late : Late.Kit G := ⟨k.nb, k.N, fun _ => [], k.K, k.A, k.f, k.pk⟩
def Post (z : BaseLayer.Post G) (z' : CheckKeys.Post G) : Prop := z.1 = 0 ∧ z'.2 = z.2 ∧ ∀ y ∈ z'.1, y.2 = 0
theorem host_zero {τ Q : Type} {R : Q → Type} (h : CheckLayer.Inner G τ R) (x z) : CheckKeys.host 0 0 true h x z = CheckLayer.host 0 0 true h x z := by
  have a : CheckKeys.layer (G := G) 0 0 x z.1 = CheckLayer.layer 0 0 x z.1 := by
    rcases x with ⟨y, hy⟩ | _ | _
    · cases y <;> rfl
    all_goals rfl
  have b : CheckKeys.commits 0 true h = CheckLayer.commits 0 true h := funext fun y => funext fun ⟨_, _⟩ => by cases y <;> rfl
  rw [CheckKeys.host, CheckLayer.host, a, b]
theorem keys_zero {l : Rings G (ComKeys (eng G))} (h : ∀ y ∈ l, y.2 = 0) : l.keys id = 0 := by
  funext r j
  unfold Rings.keys
  rcases e : l[r]? with _ | y
  · rfl
  · rw [Option.elim_some, id, h y (List.mem_of_getElem? e)]; exact ite_self _
theorem key_zero : SeedLayer.keyOf 0 = 0 := by
  have : lifted 0 = 0 := by
    rw [lifted, show (Moulin.Engine.nth fun k : Fin 256 => (((0 : Fin 256 → ZMod LatticeCommit.p) k).val : ℤ)) = fun _ => 0 from
      funext fun _ => by unfold Moulin.Engine.nth; split <;> rfl]
    unfold Moulin.Engine.poly; simp
  unfold SeedLayer.keyOf
  simp only [Pi.zero_apply, this]
  rfl
variable (OK : (y : Box.Ora) → y.Ans) (OG : Point (E G) → Val (E G)) (b₀ : CrsLayer.Block) (s : Crs (E G)) (𝒯 : Moulin.Engine.Task (E G) → Prop)
  (g₀ : List (Option (ℕ × Piece × ℕ)))
theorem pair (hb : b₀.1 = 0) : Pair (W := W G) (K := ProtocolLayer.bound true last) (Layouts.rules G k.nb) OK OK b₀ sidOf Post where
  base := by
    rintro _ ⟨_, z⟩ ⟨l, _⟩ r z₁ ⟨y, rfl⟩ ⟨rfl, rfl, h⟩ w
    obtain ⟨a, w', e⟩ := walk_map.1 w
    cases e
    refine ⟨(l, a.2), ?_, rfl, rfl, h⟩
    show Walk OK ((fun r => (r.1, l, r.2)) <$> CheckKeys.host 0 (Rings.keys l id) true padded (.up y) _) _
    rw [keys_zero h, host_zero]
    exact w'.map _
  enter := by
    rintro v e ⟨_, z⟩ ⟨l, _⟩ y z₁ ⟨rfl, rfl, h⟩ w
    obtain ⟨a, w', e'⟩ := walk_map.1 w
    cases e'
    have back : ({ e with t := (e.t.at 0).back } : Outputs (E G)) = e := by rw [Carry.at_back]
    refine ⟨_, Walk.map _ (back.symm ▸ w'), rfl, rfl, fun y hy => ?_⟩
    dsimp only at hy
    split at hy
    · rcases List.mem_append.1 hy with hy | hy
      exacts [h y hy, List.mem_singleton.1 hy ▸ funext fun _ => ite_self _]
    · exact h y hy
  keys b := funext fun j => by rw [CrsLayer.Block.keys, hb]; exact key_zero
  plain t ht := ⟨Proof.Names.layoutFits Layout.placing G.cls Wit.placed k.nb t ht,
    _, (Wit.programs (eng G) _ t _ ht (Wit.placed t ht)).1⟩
  name _ := Carry.rid_dig
theorem sides : Sides (W := W G) (K := ProtocolLayer.bound true last) Post (BaseLayer.side k.pk) (ProtocolLayer.side k.pk).refinal (ProtocolLayer.side k.pk).pads
    (ProtocolLayer.side k.pk).repad where
  regate := by rintro Q π ⟨_, z⟩ ⟨l, _⟩ ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, rfl, h⟩
  pads := by rintro ⟨_, z⟩ ⟨l, _⟩ ⟨rfl, rfl, h⟩; rfl
  repad := by rintro g L j π ⟨_, z⟩ ⟨l, _⟩ ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, rfl, h⟩
theorem free_still {y x r x₁} (h : (Late.stack (late k) Late.Wit.idle).free y)
    (w : Walk (Walk.mid (W := W G) OK OG) ((Late.below (late k) Late.Wit.idle true).host y x) (r, x₁)) : x₁ = x := by
  rcases y with (y | _ | _ | _ | _ | _ | _) | p <;> try cases h
  · rcases y with ⟨y, hy⟩ | _ | _ <;> try cases h
    cases y <;> try cases h
    rw [Late.Wit.below_asks] at w
    cases w with | ask w => cases w; rfl
  · cases w with | ask w => cases w; rfl
abbrev top' := Path.high (Λ := digests k last) (T G) k.N (Carry.mid (K := ProtocolLayer.bound true last) OK OG b₀)
def Beside (x : (Late.linked (late k) Late.Wit.idle).σ) (x' : (game k last).σ) : Prop := ∃ z' : (digests k last).σ,
  x' = (x.1, x.2.1, x.2.2.1, z', x.2.2.2.2) ∧ z'.1 = x.2.2.2.1.1 ∧ Carry.Rel (W := W G) (K := ProtocolLayer.bound true last) s k.D
    (fun no => (recOf no).run) Post g₀ (x.2.2.2.1.1.gates.map (·.d.1)) x.2.2.2.1.2 z'.2
def Within (x : (Late.linked (late k) Late.Wit.idle).σ) : Prop := ∀ y ∈ x.2.2.2.1.1.runs, 𝒯 y.task
def Takes : Prop := ∀ t, 𝒯 t → Carry.Reads (Layouts.rules G k.nb) b₀ s t ∧
  ∀ v : Carry.Ledger (E G), g₀ <+: v.gates → Carry.Fit k.D (fun no => (recOf no).run) v t
variable {k last OK OG b₀ s 𝒯 g₀} (hb : b₀.1 = 0) (hT : Takes k b₀ s 𝒯 g₀)
  {x x₁ : (Late.linked (late k) Late.Wit.idle).σ}
include hb hT
theorem carried : Pairwise.Carry.Carries (Λ := Late.digests (late k) Late.Wit.idle) (Λ' := digests k last)
    ((Carry.twin (W := W G) (K := ProtocolLayer.bound true last) k.D (BaseLayer.side k.pk) (ProtocolLayer.side k.pk).refinal (ProtocolLayer.side k.pk).pads
      (ProtocolLayer.side k.pk).repad).net (Λ := Late.below (late k) Late.Wit.idle true) (Λ' := below k last true) k.A (Late.Start G) Unit)
    (Walk.mid (W := W G) OK OG) (Carry.mid (K := ProtocolLayer.bound true last) OK OG b₀)
    (DigestLayer.sight k.A (Late.stack (late k) Late.Wit.idle)) (DigestLayer.sight (I := Unit) k.A (stack k last))
    (DigestLayer.Carry.Level (Λ := Late.below (late k) Late.Wit.idle true) (Λ' := below k last true)
      (Carry.Rel (W := W G) (K := ProtocolLayer.bound true last) s k.D (fun no => (recOf no).run) Post g₀))
    (Carry.Within (Λ := Late.below (late k) Late.Wit.idle true) 𝒯) :=
  Carry.Carries.keys k.A (Carry.carries _ _ _ _ (pair k last OK b₀ hb) (sides k last) hT fun _ _ _ _ => free_still k OK OG)
theorem step_over {a y} (h : Walk (top OK OG (late k)) ((Late.linked (late k) Late.Wit.idle).host a x) (y, x₁))
    (f : Within k 𝒯 x₁) : Within k 𝒯 x ∧ ∀ x', Beside k last s g₀ x x' → ∃ x₁', Beside k last s g₀ x₁ x₁' ∧
      (x₁' = x' ∨ ∃ a' y', Walk (top' k last OK OG b₀) ((game k last).host a' x') (y', x₁')) :=
  Carry.step_both (carried hb hT) h f
end MoulinUnaided.Whole.Parts.Link.Wit
