import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Functions
import Rime.Proof.Tools.BoxSpec
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Soon
open Classical Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {β : Type}

def route : (z : Cell ρ W) → D ρ W z.Ans
  | .f y => deep (.f y) | .gm h => deep (.gm h) | .ct tk mu => (·.2) <$> deep (.entry tk mu)
  | .digits tk mu k => (·.1 k) <$> deep (.entry tk mu) | .offset tk mu k => (· k) <$> deep (.offsets tk mu)
def Bit (ρ : Row) : Bool → Option (Fin ρ.K) → Type
  | true, none => Dig | true, some _ => Digits ρ | false, none => Unit | false, some _ => Offsets
instance : ∀ b w, Finite (Bit ρ b w)
  | true, none => inferInstanceAs (Finite Dig) | true, some _ => inferInstanceAs (Finite (Digits ρ))
  | false, none => inferInstanceAs (Finite Unit) | false, some _ => inferInstanceAs (Finite Offsets)
instance (b w) : Fintype (Bit ρ b w) := Fintype.ofFinite _
theorem unif_inst {α : Type} (i i' : Fintype α) [Nonempty α] : @unif α i _ = @unif α i' _ := by
  rw [Subsingleton.elim i i']
theorem unif_map {α γ : Type} (e : α ≃ γ) (i : Fintype α) (i' : Fintype γ) [Nonempty α] [Nonempty γ] :
    (@unif α i _).map e = @unif γ i' _ := unif_map_equiv e
instance : ∀ b w, Nonempty (Bit ρ b w)
  | true, none => inferInstanceAs (Nonempty Dig) | true, some _ => inferInstanceAs (Nonempty (Digits ρ))
  | false, none => inferInstanceAs (Nonempty Unit) | false, some _ => inferInstanceAs (Nonempty Offsets)
abbrev Plain : Bytes ⊕ B 55 → Type := Two (fun _ => Out) fun _ => B 9
abbrev At (W : World ρ.n) := Bool × Fin W.qC × Dig
abbrev Fine (W : World ρ.n) : (Bytes ⊕ B 55) ⊕ (_ : At W) × Option (Fin ρ.K) → Type := Two Plain fun c => Bit ρ c.1.1 c.2
abbrev Coarse (W : World ρ.n) : (Bytes ⊕ B 55) ⊕ At W → Type := Two Plain fun x => (w : Option (Fin ρ.K)) → Bit ρ x.1 w
def fine : Cell ρ W → (Bytes ⊕ B 55) ⊕ (_ : At W) × Option (Fin ρ.K)
  | .f y => .inl (.inl y) | .gm h => .inl (.inr h) | .ct tk mu => .inr ⟨(true, tk, mu), none⟩
  | .digits tk mu k => .inr ⟨(true, tk, mu), some k⟩ | .offset tk mu k => .inr ⟨(false, tk, mu), some k⟩
def fineAns : (z : Cell ρ W) → Fine W (fine z) → z.Ans | .f _ | .gm _ | .ct .. | .digits .. | .offset .. => id
def coarse : (Bytes ⊕ B 55) ⊕ At W → Deep ρ W
  | .inl (.inl y) => .f y | .inl (.inr h) => .gm h | .inr (true, tk, mu) => .entry tk mu | .inr (false, tk, mu) => .offsets tk mu
def entryOf : Mixes ρ × Dig ≃ ((w : Option (Fin ρ.K)) → Bit ρ true w) :=
  ⟨fun v => fun | none => v.2 | some k => v.1 k, fun g => (fun k => g (some k), g none), fun _ => rfl,
    fun g => funext fun | none => rfl | some _ => rfl⟩
def offsetsOf : (Fin ρ.K → Offsets) ≃ ((w : Option (Fin ρ.K)) → Bit ρ false w) :=
  ⟨fun v => fun | none => () | some k => v k, fun g k => g (some k), fun _ => rfl,
    fun g => funext fun | none => rfl | some _ => rfl⟩
def coarseAns : (z : (Bytes ⊕ B 55) ⊕ At W) → (coarse z).Ans → Coarse W z
  | .inl (.inl _) | .inl (.inr _) => id | .inr (true, _) => entryOf | .inr (false, _) => offsetsOf
theorem via_via {Z Z' Z'' : Type} {V : Z → Type} {V' : Z' → Type} {V'' : Z'' → Type} (r : (z : Z) → Prog Z' V' (V z))
    (r' : (z : Z') → Prog Z'' V'' (V' z)) (p : Prog Z V β) : (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind r' (r z) _).trans (congrArg _ (funext ih))
theorem keeps (T : Tools) (p : X ρ W β) : lazy Deep.law (p.via route) (fun _ => none) = lazy Cell.law p fun _ => none := by
  let νO : (z : Bytes ⊕ B 55) → PMF (Plain z) := laws (fun _ => unif _) fun _ => unif _
  have a := T.tables.1 _ _ β Cell.Ans (Fine W) Cell.law (laws νO fun _ => unif _) fine fineAns p
    (fun x y h => by cases x <;> cases y <;> simp_all [fine]) fun z => by
      cases z
      exacts [PMF.map_id _, PMF.map_id _, (PMF.map_id _).trans (unif_inst _ _), (PMF.map_id _).trans (unif_inst _ _),
        (PMF.map_id _).trans (unif_inst _ _)]
  have b := T.tables.2.1 _ (At W) β Plain νO (fun _ => Option (Fin ρ.K)) (fun x w => Bit ρ x.1 w)
    (p.via fun z => fineAns z <$> call (fine z))
  have c := T.tables.1 _ _ β (Coarse W) Deep.Ans (laws νO fun _ => unif _) Deep.law coarse coarseAns
    ((p.via fun z => fineAns z <$> call (fine z)).via curried)
    (by rintro ((x | x) | ⟨_ | _, x, x'⟩) ((y | y) | ⟨_ | _, y, y'⟩) h <;> simp_all [coarse]) (by
      rintro ((x | x) | ⟨_ | _, x, x'⟩)
      exacts [PMF.map_id _, PMF.map_id _, unif_map offsetsOf _ _, unif_map entryOf _ _])
  have m : (fun x : At W => unif ((w : Option (Fin ρ.K)) → Bit ρ x.1 w)) =
      fun x => @unif _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) _ := funext fun x => unif_inst _ _
  rw [m, b, a, via_via, via_via] at c
  rw [← c]
  refine congrArg (fun r => lazy Deep.law (p.via r) fun _ => none) (funext fun z => ?_)
  cases z <;> rfl
theorem fixed_route (g : (z : Deep ρ W) → z.Ans) (p : X ρ W β) : fixed g (p.via route) = fixed (fun z => Hop.eval g (route z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
end Rime.Mldsa87.Box.Soon
