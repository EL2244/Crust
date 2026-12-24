import MoulinUnaided.Proof.Shared.OneIdleTop
import MoulinUnaided.Proof.Whole.Flat.OneFrom
open Common.ExpandA Moulin.Proof MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Marking
noncomputable section
namespace MoulinUnaided.Whole.Real.Wit
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.Draws.Quit (Only run_only run_none beside only_weigh)
open Moulin.Proof.Late.Quit (top only_boxing sign_zero)
open MoulinUnaided.Whole.Committees.Solvers (leads_own)
open MoulinUnaided.Whole.Parts.Sizes (inLine boxed_only)
open Common.Hop (tools)
open Common.Hop (leaves_map leaves_true)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool} {a : α}
  {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing

def early (c : Low l k last ⊕ Pairwise.OnHosts.Public k.N) : Bool := free l k last c || c.isRight
theorem flat_only {B} (h : Only (early ·) (· = a) (B ())) : Only (inLine G ·) (· = a) ((toFlat l k last).run B ()) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := (fitting G α l k last).2.2
  obtain ⟨⟨_, r⟩, -⟩ := DigestLayer.OnKeys.passing (eng G) _ _ _ _ _ _ α _ 0 _ (family l k last).B k.A (ProtocolLayer.telling G) k.nb
    (family l k last).route (family l k last).Λ (fun _ => []) (family l k last).ask 0 2 2048 b1 b2 b3 b4 b5
  refine Only.aside (Only.bind (h.serve (Inv := fun _ => True) (fun y t hy _ => ?_) trivial) fun r hr => ?_) _
  swap
  · exact hr.1
  rcases y with y | p
  swap
  · trivial
  obtain ⟨f, e, w⟩ := (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (.inl y) t ((Bool.or_false _).symm.trans hy)
  exact e ▸ (only_weigh (w 1)).map fun _ _ => trivial
attribute [local irreducible] Layer.run
theorem hashless_only (i) : Only (inLine G ·) (· = a) (hashless (l := l) (k := k) (last := last) (fun _ => .ret a) i) := by
  have t (i) : Only (fun _ => False) (· = a) (taken (l := l) (k := k) (last := last) (fun _ => .ret a) i) :=
    run_none (registering l k last) (A := fun _ => .ret a) (P := (· = a)) (fun _ => rfl) (Inv := fun _ => True) i trivial fun _ _ e _ => e
  have u (i) : Only (fun _ => False) (· = a) ((toKeys l k last).run _ i) :=
    run_none (toKeys l k last) t (Inv := fun _ => True) i trivial fun _ _ e _ => e
  have h : Only (ExpandA.Ask.isOra early ·) (fun _ => True)
      (Pairwise.OnHosts.KemCode.hosts (N := k.N) k.K fun z => asks l k last (.inr z)) :=
    fun _ => (Only.of_leaves (leaves_true _)).via fun z _ => by rcases z with _ | _ <;> exact ⟨rfl, fun _ => trivial⟩
  have v (i) : Only (ExpandA.Ask.isOra early ·) (· = a) ((toAsks l k last).run _ i) :=
    run_none (toAsks l k last) u (Inv := fun _ => True) i (Only.via (ok := (ExpandA.Ask.isOra early ·))
      (h.bind fun _ _ => by exact ⟨rfl, fun _ => trivial⟩) fun _ h => ⟨h, fun _ => trivial⟩) fun _ _ e _ => e
  have w : Only (early ·) (· = a) (keyless (l := l) (k := k) (last := last) (fun _ => .ret a) ()) := by
    rw [keyless, show (ahead l k last).run _ = _ from (tools.composes ..).trans (tools.composes ..)]
    exact run_only (toMat l k last) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (narrow_reads fun _ => rfl)).1
      (fun _ h => h) v (Inv := fun _ => True) () trivial fun _ _ e _ => e
  exact flat_only w
variable (P : Lines.Passing)
include P
theorem lined_only (x i) : Only (inLine G ·) (· = name (rank []) a)
    (lined (l := l) (k := k) (last := last) idle name (fun _ => .ret a) x i) := by
  obtain ⟨⟨_, r⟩, -⟩ := P G α l k.nb last (idle x) x name
  refine run_only (apart l k.nb last (idle x) x name) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (fun _ h => h) hashless_only
    (Inv := (·.1.recs = [])) i rfl fun b t e h => ?_
  subst e
  show name (rank t.1.recs) _ = _
  rw [h]
theorem solved_zero {out : α → Sim G → Box.Boxed Box.Output} (ho : ∀ c b m, Law.Calls c (out b m) 1)
    (e : out (name (rank []) a) .init = pure ⟨none, []⟩) (x r) : let A : Player l k last := fun _ => .ret a
    learned idle name A out x r + targeted idle name A out x r ≤ 0 :=
  let s : Committees.Split G := ⟨0, fun _ => but x, fun _ _ => none⟩
  have u := same (idle := idle) (name := name) out x r (fun _ => .ret a : Player l k last)
  (congrArg₂ _ (Chain.Wide.mlwe_same _ u) (Chain.Wide.sis_same _ u)).symm.trans_le (Late.Quit.sign_zero _ r fun i =>
    (run_only (ok' := fun _ => True) (Parts.ownOf (but x) out) ((leads_own s 0 ho).profile tools) (fun _ _ => trivial)
      (boxed_only (s := s) (k := k) 0 (lined_only P x)) (Inv := (·.2.2.2.2.2 = .init)) i (top (leaves_map _ fun _ => rfl)) fun b t e' h => by
        subst e'
        show Only _ _ (Box.below (out _ t.2.2.2.2.2))
        rw [h, e]; rfl).leaves)
end MoulinUnaided.Whole.Real.Wit
