import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The strong forms under adaptive corruption: the counts of the first layers and of the layer that notes points -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer Nothing Sends onBelow)
open Graupel.OneMore (marked pack unpack High)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_call costs_each costs_ite costs_map costs_via)
open Graupel.Proof.Sign (Yields yields_recompute yields_verify Valid)
open Graupel.Proof.Sign.Low (Gives gives_all yields_exact yields_mapM unpack_nil)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.LastMessage (Does sideOk)
namespace Count
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type} {d g e : ℕ}

/-! ## The layer noting -/
theorem rated_point (A μ S rid x o a) : Rated (E := E) d e (pointOf A μ S rid x o a) (160 * d) := by
  refine (costs_add (n := 128 * d) (m := 16 * d + 16 * d) (costs_map (costs_each fun j => costs_ite (fun _ => costs_map (rated_oracle _)) (by exact trivial)))
    fun r => ?_).mono (by omega)
  cases r
  · trivial
  · exact costs_add (costs_each fun _ => rated_oracle _) fun _ => costs_map (costs_each fun _ => costs_map (rated_oracle _))
theorem pays_noting : Pays (noting F T N) (byMark Wide.Call.isOra d g) e (byMark Wide.Call.isOra d (g + 160 * d)) (3 * d) 0 := by
  have one (x : Wide.Call E) : Whole.Costs (sided (byMark Wide.Call.isOra d g) e) (Falls.wide x) (byMark Wide.Call.isOra d g x) :=
    costs_call _ le_rfl
  refine ⟨fun i => costs_map (Whole.costs_le (one _) (fun _ => costs_add (one _) fun _ => costs_add (m := 0) (one _) fun _ => trivial)
    (show d + (d + (d + 0)) ≤ 3 * d by omega)), fun x s => ?_, fun _ _ => trivial⟩
  cases x
  case steer j B a o =>
    refine costs_add (one _) fun r => ?_
    split
    · refine costs_map (costs_via (w := callRate d d) ?_ (rated_point ..))
      rintro (z | x | ⟨j, x⟩)
      exacts [one _, trivial, one _]
    · trivial
  case ora z => exact costs_map (one _)
  all_goals exact costs_map ((one _).mono (Nat.le_add_right ..))
theorem profile_noting : (noting F T N).Profile Wide.Call.isOra Wide.Call.isOra id := by
  intro x s hx
  cases x <;> try cases hx
  exact ⟨Falls.wide (.ora _), rfl, fun k => Wide.Steady.weigh_below rfl le_rfl⟩

/-! ## The first layers -/
/-- The weight d for an oracle call, and g for another move. -/
abbrev moves (d g : ℕ) : Move (scheme F T N) → ℕ := byMark Move.isOracle d g
section
variable {last : (Bytes → Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) Out) → PK → α →
    Prog (Move (scheme F T N) ⊕ Empty) (Two (Moves F T N) Nothing) β}
theorem profile_ending : (ending F T N last).Profile Move.isOracle Move.isOracle id :=
  fun _ _ h => ⟨_, rfl, fun _ => Wide.Steady.weigh_below h le_rfl⟩
theorem pays_ending {k : ℕ} (h : ∀ hash, (∀ y, Whole.Costs (sided (moves F T N d g) e) (hash y) d) → ∀ pk a,
    Whole.Costs (sided (moves F T N d g) e) (last hash pk a) k) : Pays (ending F T N last) (moves F T N d g) e (moves F T N d g) 0 k :=
  ⟨fun _ => trivial, fun _ _ => costs_map (costs_call _ le_rfl), fun _ _ => h _ (fun _ => costs_call _ le_rfl) ..⟩
end
theorem pays_sifting (n) : Pays (sifting F T N n) (moves F T N d g) e (moves F T N d g) 0 (d * (4 * n)) := by
  have all {Q : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} (h : ∀ y, Whole.Costs w (hash y) d) (pk m) (l : List Sig) :
      Whole.Costs w (l.mapM fun s => (·, s) <$> accepts hash 55 pk m s) (d * (4 * l.length)) := by
    have one (s) : Whole.Costs w (accepts hash 55 pk m s) (d + d + d + d) := costs_map (costs_add (costs_add (costs_add (h _) fun _ =>
      costs_map (h _)) fun _ => costs_map (h _)) fun ⟨_, _, _⟩ => costs_map (h _))
    induction l with
    | nil => trivial
    | cons s l ih =>
      rw [List.mapM_cons]
      exact (costs_add (costs_map (one s)) fun _ => costs_map ih).mono (by rw [List.length_cons]; ring_nf; omega)
  exact pays_ending F T N fun _ h _ a => costs_map ((all h ..).mono
    (Nat.mul_le_mul_left d (Nat.mul_le_mul_left 4 (List.length_take_le n a.2.2))))
theorem pays_packing (n) : Pays (packing F T N n) (moves F T N d g) e (moves F T N d g) 0 (d * (7 * 1 * n)) :=
  pays_ending F T N fun _ h _ _ => costs_map (OneMore.Solver.costs_marked n h ..)
theorem pays_single : Pays (single F T N) (moves F T N d g) e (moves F T N d g) 0 0 := pays_ending F T N fun _ _ _ _ => trivial
theorem pays_both : Pays (both F T N) (moves F T N d g) e (moves F T N d g) 0 0 := pays_ending F T N fun _ _ _ _ => trivial
/-- The first layer passes all moves on, and its last step makes k oracle calls. -/
structure Front (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) β) (k : ℕ) : Prop where
  pays : ∀ d g e, Pays P (moves F T N d g) e (moves F T N d g) 0 (d * k)
  profile : P.Profile Move.isOracle Move.isOracle id
theorem front_sorted (n) : Front F T N (sorted F T N n) (11 * n) :=
  ⟨fun d _ _ => (show d * (4 * n) + d * (7 * 1 * n) = d * (11 * n) by ring) ▸ (pays_sifting F T N n).comp (pays_packing F T N n),
    Pass.profile_comp (profile_ending F T N) (profile_ending F T N)⟩
theorem front_alone : Front F T N (alone F T N) 7 :=
  ⟨fun d _ _ => (show 0 + d * (7 * 1 * 1) = d * 7 by ring) ▸ (pays_single F T N).comp (pays_packing F T N 1),
    Pass.profile_comp (profile_ending F T N) (profile_ending F T N)⟩
section
variable {F T N} {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) β} {k M : ℕ} (f : Front F T N P k) {A}
  (sends : Sends Move.isOracle A M)
include f sends
theorem Front.own : P.Own Move.isOracle (onBelow Move.isOracle) A k :=
  (f.pays 1 0 0).own (k := 0) sends (fun x hx => (if_neg hx).le)
    (by rintro (y | y); exacts [by show _ ≤ byMark _ 1 0 y; unfold byMark; cases h : y.isOracle <;> simp [h], le_rfl]) (by omega)
theorem Front.passes : Sends Move.isOracle (P.run A) M :=
  Pass.sends_layer f.profile ((f.pays 0 1 0).own (k := 1) sends (fun x hx => (if_neg hx).le)
    (by rintro (y | y); exacts [by show _ ≤ byMark _ 0 1 y; unfold byMark; cases h : y.isOracle <;> simp [h], le_rfl]) (by omega))
end

/-! ## Sound lists -/
variable (v : Bytes → Out) (rho : Key) (A : Mat)
def trueMove : (x : Move (scheme F T N)) → Moves F T N x → Prop | .oracle (.inl (.H y)), o => o = v y | _, _ => True
def trueWide : (x : Wide.Call E) → x.Reply → Prop
  | .ora (.inl (.H y)), o => o = v y | .ora (.inl (.expandA r)), B => r = rho → B = A | _, _ => True
theorem sound_packing (n) (B : Threshold.Adversary (scheme F T N) Many) (i : Given E) :
    Gives (trueMove F T N v) (fun f => Sign.Low.Sound v i.1.pk (some (f.msg, f.sig))) ((packing F T N n).run B i) := by
  refine Does.map (Gives.serve (ok := sideOk (trueMove F T N v)) (P := fun f : Forgery types => Sign.Low.Sound v i.1.pk (some (f.msg, f.sig)))
    (fun x T => ?_) ?_ _) fun _ => id
  · rcases x with x | z
    · exact ⟨trivial, fun _ => id⟩
    · exact z.elim
  have keep (p : Prog (Move (scheme F T N)) (Moves F T N) Many) : Gives (sideOk (trueMove F T N v)) (fun r => r.2 = i.1.pk)
      (p.serve (packing F T N n).host i.1.pk) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih
    | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
  refine (keep (B i)).bind ?_
  rintro ⟨a, _⟩ rfl
  have hash (P : Forgery types → Prop) (y) : Yields (Gives (sideOk (V := Nothing) (trueMove F T N v)) P)
      (call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.inl (.H y))))) (v y) := yields_exact (fun _ => Iff.rfl) P
  have acc (P) (s : Sig) : Yields (Gives (sideOk (V := Nothing) (trueMove F T N v)) P) (accepts (fun x =>
      call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.inl (.H x))))) 55 i.1.pk a.2.1 s)
      (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55) := (yields_verify (hash P) _ _ _).bind (.pure _)
  have all (P) := yields_mapM (f' := fun s => (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55, highOf v i.1.pk s, s))
    (f := fun s => do
      pure (← accepts (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.inl (.H x))))) 55 i.1.pk a.2.1 s,
        (← recompute (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.inl (.H x))))) i.1.pk a.2.1 s).2.1, s))
    (fun s => (acc P s).bind ((yields_recompute (hash P) _ _ _).bind (.pure _))) (a.2.2.take n)
  refine (all _ _).mpr ?_
  rintro _ ⟨⟩
  dsimp only
  split_ifs with c
  swap; · rw [unpack_nil]; exact ⟨nofun, .nil⟩
  have each (e : High × Sig) (m : e ∈ ((a.2.2.take n).map fun s =>
      (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55, highOf v i.1.pk s, s)).map (·.2)) :
      Valid v i.1.pk (a.2.1, e.2) ∧ Common.weight e.2.h ≤ 55 ∧ e.1 = highOf v i.1.pk e.2 := by
    obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
    have := c.1 d md
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 md
    exact ⟨this.1, this.2, rfl⟩
  rw [OneMore.unpacks _ fun e m => (congrArg List.length (each e m).1.2).trans (length_take48 _)]
  refine ⟨each, ?_⟩
  have d := c.2
  simp only [List.map_map, comp_def] at d ⊢
  exact d
theorem sound_front (n) (B : Threshold.Adversary (scheme F T N) Many) (i : Wide.Public engine) :
    Gives (trueWide v i.rho A) (Sign.Low.Sound v ⟨i.rho, A, high i.T⟩) ((front F T N).run ((packing F T N n).run B) i) := by
  refine Gives.run (ok := trueMove F T N v) (P := fun f => Sign.Low.Sound v ⟨i.rho, A, high i.T⟩ (some (f.msg, f.sig))) (front F T N)
    ⟨trivial, fun M e => ⟨trivial, fun a _ => ⟨trivial, fun a' _ => ?_⟩⟩⟩ (fun x s => ?_) fun f s u => ?_
  · obtain rfl : M = A := e rfl
    exact sound_packing F T N v n B (Table.above ⟨i, M, a, a'⟩, fun _ => none)
  · rcases x with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _ | _ | _ <;>
      first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  · show Sign.Low.Sound _ _ (if _ then _ else _)
    split_ifs; exacts [u, nofun]
theorem sound_imitate {P : Wide.Output → Prop} {X : Wide.Caller E} {i} (h : Gives (trueWide v rho A) P (X i)) :
    Gives (trueSum v rho A) P ((Wide.Steady.imitate F T N).run X i) := by
  refine Gives.run (Wide.Steady.imitate F T N) ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => h⟩⟩⟩ (fun x s => ?_) fun _ _ u => u
  cases x
  case ora z =>
    rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  all_goals exact gives_all _ fun _ => trivial
theorem light (n) (B : Threshold.Adversary (scheme F T N) Many) (x) :
    Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) ((packing F T N n).run B x) :=
  Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun _ _ _ => Leaves.map _ (.of_forall (fun _ => by simp [Common.weight]) _)) x
end Count
open Graupel.Adaptive.Strong.Count
theorem noted' : Noted := fun _ F n N _ m sends =>
  ⟨profile_noting F n N, (pays_noting F n N (d := 1) (g := 0) (e := 0)).own (k := 160) sends (fun _ h => (if_neg h).le)
      (by rintro (x | ⟨⟨⟩⟩); cases x <;> rfl) (by omega),
    (pays_noting F n N (d := 0) (g := 1) (e := 0)).own (k := 1) sends (fun _ h => (if_neg h).le)
      (by rintro (x | ⟨⟨⟩⟩); cases x <;> rfl) (by omega)⟩
attribute [local irreducible] Does Layer.run in
theorem packed : Packed := fun _ F T N => by
  refine ⟨fun k => ⟨(front_sorted F T N k).profile, ⟨(⟨0, 0, 0⟩, ⟨0, 0, 0⟩)⟩, fun A M s =>
      ⟨(front_sorted F T N k).own s, (front_sorted F T N k).passes s, ?_⟩⟩,
    (front_alone F T N).profile, ⟨(⟨0, 0, 0⟩, ⟨0, 0, 0⟩)⟩, fun A M s => ⟨(front_alone F T N).own s, (front_alone F T N).passes s, ?_⟩⟩
  · rw [sorted, composes]
    exact ⟨light F T N k _, fun v B i => sound_imitate F T N v i.rho B (sound_front F T N v B k _ i)⟩
  · rw [alone, composes]
    exact ⟨light F T N 1 _, fun v B i => sound_imitate F T N v i.rho B (sound_front F T N v B 1 _ i)⟩
end Graupel.Adaptive.Strong
