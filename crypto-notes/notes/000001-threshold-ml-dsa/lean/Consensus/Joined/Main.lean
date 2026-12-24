import Consensus.Main
import Consensus.Joined.Statement
import Aggregate.Built.Main
import Aggregate.Flat.Main
/-! # The joins -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields
  Aggregate.Iop.KeyLists Aggregate.Iop.Oracle Aggregate.Reader.Mod Aggregate.Outer.Proof
noncomputable section
namespace Consensus.Joined
open Classical Finset Aggregate Aggregate.Built Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
  Aggregate.Reader Aggregate.Form Fips204
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes NoDraw)

theorem noDraw_bind {Q : Type} {R : Q → Type} {α β : Type} (p : Common.Prog Q R α) (f : α → Common.Prog Q R β)
    (hp : Common.NoDraw p) (hf : ∀ a, Common.NoDraw (f a)) : Common.NoDraw (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem noDraw_prog {O : Type} (p : Calls O) : Common.NoDraw (Outer.prog p) := by
  induction p with
  | ret o => trivial
  | call c n ih => exact fun v => ih v
theorem noDraw_via {Q Q' V α : Type} (p : Common.Prog Q (fun _ => V) α) (g : Q → Q') (hp : Common.NoDraw p) :
    Common.NoDraw (p.via (R' := fun _ => V) fun c => Common.call (g c)) := by
  induction p with
  | ret a => trivial
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem noDraw_built (F : Mod.Scheme.Fixed Nw) (x π) : Common.NoDraw ((Outer.system F).verify x π) :=
  fun _ _ => noDraw_via _ _ (noDraw_bind _ _ (noDraw_prog _) fun _ => trivial)


theorem noDraw_flat (x π) : NoDraw (Flat.system.verify x π) :=
  fun _ _ _ => noDraw_via _ _ (noDraw_via _ _ (noDraw_bind _ _ (noDraw_prog _) fun _ => trivial))

theorem likeStandard : LikeStandard := by
  intro b rnd key M
  have e : integerToBytes 0 1 = [0] := by decide +kernel
  refine ⟨rfl, ?_, fun sig h => ?_⟩
  · simp only [internal, standard]
    congr 1
    funext r
    cases h : signInternal ml65 real b key (0 :: 0 :: M) r <;> simp [unformat, Fips204.sign, e, h]
  · simp [standard, unformat, Fips204.verify, e] at h
    exact decide_eq_true ⟨b, h⟩

theorem valid_iff {b rnd pk m s} : Valid (internal b rnd).scheme pk m s ↔ Valid (mldsa65 real b) pk m s :=
  decide_eq_true_iff
theorem inner_back {b rnd} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form (mldsa65 real b) D}
    (Z : (moved rnd F).Player (Option (moved rnd F).Candidate)) : Form.inner Z = Form.inner (back Z) := by
  simp only [Aggregate.Form.inner, wins_eq, atEnd, back, valid_iff]
  refine congrArg _ (congrArg _ (funext fun a => tsum_congr fun z => congrArg _ (tsum_congr fun s => congrArg _ ?_)))
  generalize Z.plays a.2 z.1 (D.shift a.1 z.2) s = p
  show _ = wp (Common.Prog.serve _ (Common.Prog.bind p fun o => .ret _) []) _
  erw [Aggregate.serve_bind, wp_bind]
  refine congrArg _ (funext fun r => congrArg Aggregate.ind
    (propext ⟨fun ⟨y, h1, h3⟩ => ⟨⟨y.sub, y.wit, y.pair⟩, ?_, h3⟩, ?_⟩))
  · exact Option.mem_map_of_mem _ h1
  · rintro ⟨_, h1, h3⟩
    obtain ⟨y, h2, e⟩ := Option.mem_map.1 h1
    subst e
    exact ⟨y, h2, h3⟩

theorem flat : Flat := by
  intro b rnd L valid n m d A hL hA
  have h0 := provedSafety _ n Unit _ _ d A hL noDraw_flat
  have h1 := Aggregate.flat (internal b rnd).scheme n (Proved.aggregateForger _ n d A).machine
    (F := moved rnd (Flat.form b)) fun T s lists o w e a r he =>
      (Flat.faithful b T s lists o w e a r he).imp_right (And.imp_right fun ⟨X, p, q⟩ => ⟨X, p, valid_iff.2 q⟩)
  have h2 := Aggregate.extraction (internal b rnd).scheme Unit _ (moved rnd (Flat.form b)) n _ m Flat.error
    Flat.extracts.1 hA
  exact sub_le_iff_le_add'.2 (h0.trans (add_le_add le_rfl (h1.trans (add_le_add h2 le_rfl))))

theorem twoLayers : TwoLayers := by
  intro b rnd L valid n m F₀ sol salting d A hL hs hA
  have h0 := provedSafety _ n Addr _ _ d A hL (noDraw_built _)
  have h1 := Aggregate.twoLayer (internal b rnd).scheme Addr (moduleDigest Addr)
    (moved rnd (form (closedForm F₀ sol) b salting)) n (Proved.aggregateForger _ n d A).machine addr (fun _ _ => rfl)
  have h2 := Aggregate.extraction (internal b rnd).scheme Addr (moduleDigest Addr)
    (moved rnd (form (closedForm F₀ sol) b salting)) n _ m Outer.error (extracts_closed.2 F₀ sol hs) hA
  dsimp only at h1 ⊢
  refine sub_le_iff_le_add'.2 (h0.trans (add_le_add le_rfl (h1.trans (add_le_add h2 (sum_le_sum fun u _ => ?_)))))
  exact add_le_add (add_le_add (moduleHides Addr _) le_rfl) (inner_back _).le

end Consensus.Joined
