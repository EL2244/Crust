import NistP.Small.Paths
import NistP.Small.Check.ExtraText
/-! # Calls with any trees, path by path -/
namespace NistP.Small.Extra
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p} {ι : ℕ → List ℕ} {A : Atoms} {F : Calls}

/-- The trees of a call, without (true) and with its run on secrets -/
structure Trees where
  tree : Bool → Expected
  natural : ∀ e, Expected.Natural (tree e)
  same : Expect.paths (tree true unit) = Expect.paths (tree false unit)
  tests : ∀ {α δ} (S : Sig α δ) π, along false (tree true S) π = along false (tree false S) π

namespace Trees
variable (E : Trees)
def expected (w : Bool) (π : List Bool) : Expected := fun S => lower (along w (E.tree (!w) (lift (cap S))) π)
def refused (bytes : ℕ) (π : List Bool) : Expected := fun S => match lower (along true (E.tree true (lift (cap S))) π) with
  | .ret N _ => .ret (fine S ++ N) (S.num 1 :: .replicate bytes (S.num 0))
  | t => t
def bt (A : Atoms) (early : Bool) : BT := BT.of A.look (E.tree early (lift (cap A.sig)))

omit rt in
theorem map {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {f g} (e) (H : SigHom S T f g) : (E.tree e S).map g = E.tree e T := E.natural e H
omit rt in
theorem to_unit {α δ} (S : Sig α δ) (e) : (E.tree e S).map (fun _ => ()) = E.tree e unit :=
  E.map e (f := fun _ => ()) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
omit rt in
theorem bt_paths (e) : (E.bt A e).paths = Expect.paths (E.tree e unit) := by rw [bt, BT.paths_of, ← E.to_unit, paths_map]
omit rt in
theorem expected_natural (w π) : Expected.Natural (E.expected w π) := fun H => by
  simp only [expected, ← E.map _ (lift_hom (cap_hom H)), ← along_map]
  cases along w _ π <;> simp [lower, RTree.map, Function.comp_def]
omit rt in
theorem refused_natural (b π) : Expected.Natural (E.refused b π) := fun H => by
  simp only [refused, ← E.map _ (lift_hom (cap_hom H)), ← along_map]
  cases along true _ π <;> simp [lower, RTree.map, Function.comp_def, fine_map H, H.num]
omit rt in
theorem expects {w π} : Expects A (E.expected w π) ((E.bt A (!w)).along w π) := fun x e => by
  obtain ⟨n, v, e1, e2, e3⟩ := BT.along_of e
  exact ⟨_, by simp only [expected, e1, lower, e2], e3⟩
omit rt in
theorem expects_refused {b π} : Expects A (E.refused b π) ((E.bt A true).refused (bitsAny A.look (fine A.sig) 0) b π) := fun x e => by
  obtain ⟨r, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n, v, e1, -, e3⟩ := BT.along_of e0
  refine ⟨_, by simp only [refused, e1, lower]; rfl, fun i h => bits_append ?_⟩
  rw [show (Nat.lor _ _).testBit i = _ from Nat.testBit_or .., Bool.or_eq_true] at h ⊢
  exact h.imp_right (e3 i)

omit rt in
theorem lower_real {p : ℕ} [NeZero p] {I : Ideal} (B : I.Basic) (ι w e π r) (h : (along w (E.tree e (real p I ι)) π).Holds I r) :
    (lower (along w (E.tree e (lift (real p I ι))) π)).Holds I r := by
  let L := lift (real p I ι)
  let U : Sig (ZMod p) {x : List ℕ × Option (ZMod p) // ∀ a, x.2 = some a → x.1 = [a.val]} :=
    { L.toOps with
      cast := fun d => L.cast d.1, get := fun a => ⟨L.get a, by rintro _ ⟨⟩; rfl⟩, num := fun n => ⟨L.num n, nofun⟩, inp := fun n => ⟨L.inp n, nofun⟩
      call := fun f j l => ⟨L.call f j (l.map (·.1)), fun a e => by
        simp only [L, lift] at e ⊢
        split at e
        · rename_i c
          obtain ⟨rfl, rfl, c⟩ := c
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by simpa using c)
          have := x.2 a (by simpa using e)
          simp [real, this, B.set]
        · cases e⟩ }
  have a1 : SigHom U L id (·.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have a2 : SigHom U (real p I ι) id (·.1.1) := ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun ⟨⟨d, a⟩, h⟩ => by
    cases a with
    | none => rfl
    | some a => obtain rfl : d = _ := h a rfl; simp [U, L, lift, real], fun _ => rfl, fun _ _ l => by simp [U, L, lift, Function.comp_def], fun _ => rfl, fun _ => rfl⟩
  rw [← E.map e a2, ← along_map] at h
  rw [← E.map e a1, ← along_map]
  revert h
  cases e' : along w (E.tree e U) π
  · simp [lower, RTree.map, Function.comp_def]
  · exact absurd e' (along_ne _ _ _ _ _ _ _)
  · exact id
end Trees

omit rt in
theorem along_some {look w} : ∀ {T : RTree (Option DT × Option (Option Poly))} {π n v}, along w T π = .ret n v → ∃ b, (BT.of look T).along w π = some (b, v.map (·.1))
  | .ret n v, [], _, _, e => by cases w <;> cases e <;> exact ⟨_, rfl⟩
  | .fork n c a b, y :: π, _, _, e => by
    simp only [along] at e
    cases q : along w (if y then a else b) π with
    | ret n' v' =>
      rw [q] at e; cases e
      obtain ⟨k, z⟩ := along_some (look := look) q
      refine ⟨Nat.lor (bitsAny look (n.map fun x => (x.1, x.2.map (·.1))) 0) k, ?_⟩
      cases y <;> cases w <;> simp only [BT.of, BT.along, cond_true, cond_false] <;> simp at z <;> simp [z]
    | fork => exact absurd q (along_ne _ _ _ _ _ _ _)
    | more => rw [q] at e; cases e
  | .ret .., _ :: _, _, _, e | .fork .., [], _, _, e | .more, _, _, _, e => by simp [along] at e

/-- On inputs like ι, the late tree gives an answer, or the run on secrets is reached with a string that it refuses. -/
def Decided (E : Trees) (C : Curve) (D : Dump) (R : C.S) (ι : ℕ → List ℕ) (bytes : ℕ) (secrets : List (ℕ × Side)) (Q : List (List ℕ) → Prop) : Prop :=
  ∀ ι', (∀ i < rawBase, ι' i = ι i) → (∃ out, (E.tree false (real C.p (ideal C R) ι')).Holds (ideal C R) out ∧ Q out) ∨
    (E.tree true (real C.p (ideal C R) ι')).Holds (ideal C R) [] ∧ Q (refusal bytes) ∧ ∃ h ∈ secrets, ∀ ι'' ρ, (∀ i < rawBase, ι'' i = ι i) → h.2.Holds D R ι'' ρ

theorem over_paths {R : C.S} {E : Trees} {bytes stops secrets Q} (H : Decided E C D R ι bytes secrets Q) (sig : stops = true → (ι 5).length = D.form.size ∧ (ι 6).length = D.form.size)
    {A : List Bool → Atoms} {c : List Bool → Ctx} (V : ∀ π ∈ paths (E.tree false unit), (c π).Valid (A π) D X R F) {given : List Given} {w : List W} (G : ∀ g ∈ given, g.Holds X ι w) {σ : List Bool → ℕ → W} {rev : List Bool → Rev} {outs : List Bool → List Node} {base : List Bool → ℕ}
    (c1 : ∀ π ∈ paths (E.tree false unit), Sats F (σ π) (rev π) ∧ (∀ i < base π, σ π i = w.getD i 0) ∧
      Reaches (c π) given (base π) (rev π) (aims bytes (bitsAny (A π).look (fine (A π).sig) 0) stops secrets (E.bt (A π) true) (E.bt (A π) false) π (outs π))) :
    ∃ π ∈ paths (E.tree false unit), π.length < (outs π).length ∧ ∃ ks out, Outcomes ks π ∧ Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks ∧
      Shows X ((results π.length (outs π)).map (·.eval (σ π))) (resultWant bytes) out ∧ Q out := by
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  have ps (b) : paths (E.tree b (real C.p (ideal C R) ι0)) = paths (E.tree b unit) := by rw [← E.to_unit, paths_map]
  have lt (π) (m : π ∈ paths (E.tree false unit)) : π.length < (outs π).length := by
    obtain ⟨v, _, -, e⟩ := (c1 π m).2.2 _ (.head _)
    exact Nat.blt_eq.mp (Bool.and_eq_true_iff.1 e).1
  have tests (π) (m : π ∈ paths (E.tree false unit)) {ks} (oc : Outcomes ks π) (t : (along false (E.tree true (real C.p (ideal C R) ι0)) π).Holds (ideal C R) ks) :
      Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks := by
    obtain ⟨S, hw, c1⟩ := c1 π m
    obtain ⟨v, e⟩ := c1 _ (.head _)
    refine gives_sound ((V π m).but v) S hw G e (fun _ z => (Bool.and_eq_true_iff.1 z).2) (E.expected_natural false π) E.expects
      (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ t) fun ι' ρ vs sd e ev z => ?_
    simp only [stopsAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at z
    obtain ⟨z, v, hv, tr, rfl⟩ := z
    obtain ⟨lr, ls⟩ := sig (by cases stops <;> simp at z ⊢)
    refine ⟨?_, by simp [DT.eval, e 5 (by decide), lr], by simp [DT.eval, e 6 (by decide), ls]⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_zip, lt_min_iff] at hi
    subst ev
    obtain ⟨u, a1, a2⟩ := oc.get (i := i) (by simpa using hi.1) hi.2
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip] at a1 a2 tr ⊢
    rw [a1]; simpa using a2.2 tr
  rcases H ι0 (fun i hi => if_pos hi) with ⟨out, t, q⟩ | ⟨t, q, h, hh, bad⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps] at m
    refine ⟨π, m, lt π m, ks, out, oc, tests π m oc (E.tests _ π ▸ t1), ?_, q⟩
    obtain ⟨S, hw, c1⟩ := c1 π m
    obtain ⟨v, e⟩ := c1 _ (.tail _ (.head _))
    exact gives_sound ((V π m).but v) S hw G e (fun _ => id) (E.expected_natural true π) E.expects
      (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ t2) (by simp)
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps, E.same] at m
    refine ⟨π, m, lt π m, ks, _, oc, tests π m oc t1, ?_, q⟩
    have bare : ((E.bt (A π) true).along true π).any (·.2.isEmpty) = true := by
      have u (α δ) (S : Sig α δ) : (along true (E.tree true S) π).map (fun _ => ()) = along true (E.tree true unit) π := by rw [along_map, E.to_unit]
      have z := (u _ _ (real C.p (ideal C R) ι0)).trans (u _ _ (lift (cap (A π).sig))).symm
      cases a : along true (E.tree true (real C.p (ideal C R) ι0)) π <;> rw [a] at t2 z
      · cases b : along true (E.tree true (lift (cap (A π).sig))) π <;> rw [b] at z <;> simp only [RTree.map, RTree.ret.injEq, reduceCtorEq] at z
        obtain ⟨k, y⟩ := along_some (look := (A π).look) b
        have := congrArg List.length z.2
        rw [Trees.bt, y]
        obtain rfl := t2.2
        simpa using this.symm
      · exact absurd a (along_ne _ _ _ _ _ _ _)
      · exact t2.elim
    obtain ⟨S, hw, c1⟩ := c1 π m
    obtain ⟨v, e⟩ := c1 _ (.tail _ (.tail _ (List.mem_map_of_mem (a := h) (by rwa [if_pos bare]))))
    refine gives_sound ((V π m).but v) S hw G e (fun _ => id) (E.refused_natural bytes π) E.expects_refused (fun ι' e => ?_) fun ι' ρ vs sd e' _ z => ?_
    · have := E.lower_real (basic (C := C) (R := R)).toBasic _ _ _ _ _ t2
      simp only [Trees.refused, cp ι' e]
      split
      · rename_i z; rw [z] at this; exact ⟨List.forall_mem_append.2 ⟨fine_real, this.1⟩, rfl⟩
      · rename_i z
        revert this z
        cases along true (E.tree true (lift (real C.p (ideal C R) ι0))) π <;> simp [lower, RTree.Holds]
    · exact beq_iff_eq.1 z ▸ bad ι' ρ e'

end NistP.Small.Extra
