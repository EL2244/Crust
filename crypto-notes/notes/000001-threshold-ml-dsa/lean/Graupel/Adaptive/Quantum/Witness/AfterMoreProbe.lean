import Graupel.Adaptive.Quantum.Proof.AfterMore.Hash
import Graupel.Adaptive.Quantum.Witness.AfterMoreSpec
/-! # After an altered dealer, by hashes: a program with a call in superposition -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Control Graupel.KeySeed Graupel.Proof
open Graupel.Adaptive.After.Strong (sifting packing sorted)
open Graupel.Adaptive.After.Strong.Control (nested_void mute_hash no_msis void_none)
open Graupel.Adaptive.Control (Long top refused)
open Graupel.Adaptive.Strong.Control (Void)
open Graupel.Key (leaves_run)
open Graupel.OneMore (marked)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
namespace Probe
/-- A list of one signature with a long response is packed into the empty string. -/
theorem sorted_void (n) {A : Given E → Player dealer F T N Many} (f : Forgery types) (l : Long f.sig) (mute : ∀ x, Mute F T N (A x))
    (out : ∀ x, Leaves (· = ((f.origin, f.msg, [f.sig]) : Many)) (A x)) (i) :
    Mute F T N ((sorted dealer F T N n).run A i) ∧ Leaves (·.sig.ct = []) ((sorted dealer F T N n).run A i) := by
  let sift (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) Many := (fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many)) <$>
    (a.2.2.take n).mapM fun s => (·, s) <$> accepts call 55 pk a.2.1 s
  let box (pk : PK) (a : Many) : Prog Bytes (fun _ => Out) (Forgery types) := OneMore.Up.boxed a <$> marked n call pk a
  have once (y) : Prog.via (Strong.hash dealer F T N) (call y) = Strong.hash dealer F T N y := rfl
  have sifted (B) (i) : (sifting dealer F T N n).run B i = B i >>= fun a => (sift i.1.pk a).via (Strong.hash dealer F T N) := by
    refine (Strong.Front.run_first F T N _ B i).trans (bind_congr fun a => ?_)
    rw [Hop.via_map]
    congr 1
    induction a.2.2.take n with
    | nil => rfl
    | cons s l ih =>
      rw [List.mapM_cons, List.mapM_cons, Hop.via_bind, ih]
      simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, accepts, verify, recompute, digest, once]
  have packed (B) (i) : (packing dealer F T N n).run B i = B i >>= fun a => (box i.1.pk a).via (Strong.hash dealer F T N) :=
    (Strong.Front.run_first F T N _ B i).trans (bind_congr fun a => by rw [Hop.via_map, OneMore.Up.via_marked]; simp only [once]; rfl)
  have refuse (pk m) {s : Sig} (l : Long s) : Leaves Not (accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk m s) :=
    Leaves.bind (P := Not) (refused _ _ _ (.inl l)) fun _ h e => h e.1
  have kept (pk) (f : Forgery types) : Leaves (fun a => (∀ s ∈ a.2.2, s = f.sig) ∧ (Long f.sig → a.2.2 = [])) (sift pk (f.origin, f.msg, [f.sig])) := by
    have all (L : List Sig) : Leaves (fun m => ∀ e ∈ m, e.2 ∈ L ∧ (Long e.2 → ¬ e.1))
        (L.mapM fun s => (·, s) <$> accepts (call : Bytes → Prog Bytes (fun _ => Out) Out) 55 pk f.msg s) := by
      induction L with
      | nil => exact (nofun : ∀ e ∈ ([] : List (Prop × Sig)), _)
      | cons s L ih =>
        rw [List.mapM_cons]
        refine Leaves.bind (P := fun e : Prop × Sig => e.2 = s ∧ (Long s → ¬ e.1)) ?_ fun a e => ih.bind fun y u x m =>
          (List.mem_cons.1 m).elim (fun v => v ▸ ⟨e.1 ▸ .head _, e.1 ▸ e.2⟩) fun v => (u x v).imp_left (.tail _)
        by_cases l : Long s
        exacts [(refuse pk _ l).bind fun _ u => ⟨rfl, fun _ => u⟩, (top _).bind fun _ _ => ⟨rfl, (absurd · l)⟩]
    refine (all _).bind fun m u => ?_
    have one s (v : s ∈ ((m.filter fun e => decide e.1).map (·.2)).dedup) : s = f.sig ∧ ¬ Long f.sig := by
      obtain ⟨e, w, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 v)
      obtain ⟨v, ok⟩ := List.mem_filter.1 w
      have same := List.mem_singleton.1 (List.mem_of_mem_take (u e v).1)
      exact ⟨same, fun l => (u e v).2 (same ▸ l) (of_decide_eq_true ok)⟩
    exact ⟨fun s v => (one s v).1, fun l => List.eq_nil_iff_forall_not_mem.2 fun s v => (one s v).2 l⟩
  let q (pk : PK) (f : Forgery types) := sift pk (f.origin, f.msg, [f.sig]) >>= box pk
  have void (pk f) (l : Long f.sig) : Leaves (·.sig.ct = []) (q pk f) := by
    refine (kept pk f).bind fun a u => ?_
    obtain ⟨o, m, L⟩ := a
    obtain rfl : L = [] := u.2 l
    show Leaves _ (_ <$> (List.take n []).mapM _)
    rw [List.take_nil]
    show (OneMore.Up.boxed (o, m, []) []).sig.ct = []
    simp only [OneMore.Up.boxed]
    split_ifs <;> rfl
  have e : (sorted dealer F T N n).run A i = A i >>= fun a => (sift i.1.pk a >>= box i.1.pk).via (Strong.hash dealer F T N) := by
    refine (congrFun (Hop.composes ..) i).trans ((packed _ i).trans ((congrArg (· >>= _) (sifted _ i)).trans ?_))
    exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => (Hop.via_bind ..).symm)
  rw [e]
  exact ⟨(mute i).bind fun _ => mute_hash F T N _, (out i).bind fun a u => u ▸ Release.via_leaves _ (void _ f l)⟩
set_option exponentiation.threshold 600 in
attribute [local irreducible] Mute Leaves in
theorem quiet {X : Given E → Player dealer F T N (Forgery types × Sig)} (f : Forgery types) (l : Long f.sig) (mute : ∀ x, Mute F T N (X x))
    (out : ∀ x, Leaves (· = (f, f.sig)) (X x)) (q d h M : ℕ) (ε) : let c := calls (q + (h + 11)) M; let D := d * q + c
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) X q d h M ε = D * c / 2 ^ 379 + Adaptive.Steady.bound D ε 0 0 0 := by
  have listed (both) (x) : Mute F T N ((listing F T N both).run X x) ∧ Leaves (· = Hash.listed both (f, f.sig)) ((listing F T N both).run X x) := by
    rw [Hash.run_listing]
    exact ⟨Mute.bind (k := fun v => .ret (Hash.listed both v)) (mute x) fun _ => by with_unfolding_all exact fun _ e => e,
      (out x).bind fun _ u => by subst u; with_unfolding_all rfl⟩
  have a : World.rom.msis65 ((Solver.msis F T N).run X) = 0 := (congrArg _ (Hop.composes ..)).trans
    (no_msis F T N 2 fun i => (listed true i).2.mono fun a u => by subst u; exact ⟨f.sig.z, by simp [Hash.listed]⟩)
  have s := sorted_void F T N 1 f l (fun x => (listed false x).1) fun x => (listed false x).2
  have b : World.rom.msis65 ((Strong.toMsis dealer F T N 1).run ((sifting dealer F T N 1).run ((listing F T N false).run X))) = 0 := by
    refine no_msis F T N 1 fun i => (congrArg (Leaves _) (Strong.Front.run_first F T N _ _ i)).mpr ?_
    refine (top _).bind fun a _ => Leaves.map _ ?_
    rcases a.2.2 with _ | ⟨s, l⟩
    · with_unfolding_all exact ⟨0, nofun⟩
    refine (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _) (P := fun e : Prop × Sig => e.2 = s)).bind fun e u => ?_
    with_unfolding_all refine ⟨s.z, fun s' m => ?_⟩
    obtain ⟨e', m', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
    rw [List.mem_singleton.1 (List.mem_filter.1 m').1, u]
  intro c D
  refine (Hash.limit_eq F T N X _ _ q d h M ε).trans (congrArg₂ (· + ·) ((congrArg (· + _) a).trans (zero_add _))
    ((Strong.limit_eq ..).trans ((congrArg (· + _) b).trans ((zero_add _).trans (nested_void F T N (fun x => (s x).1) ?_ _ _)))))
  exact leaves_run (front dealer F T N) (fun x => (s x).2) fun a t h => by
    rcases t with _ | ⟨_ | _, _⟩
    · with_unfolding_all exact void_none
    · with_unfolding_all exact void_none
    with_unfolding_all show Void (if Common.weight a.sig.h ≤ 55 then some (a.msg, a.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact h, nofun]
variable (d : Change) (i j : Party) (f : Forgery types)
theorem shape {α : Type} (B : Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) α) (x y z : Call dealer F T N) (l)
    (r : B.S.X → Player dealer F T N B.S.V) (a : α) (e : ∀ i, B.tree i = .ask x fun _ => .ask y fun _ => .ask z fun _ => .layer l r (.ret a))
    (hx : Mute F T N (call x)) (hy : Mute F T N (call y)) (hz : Mute F T N (call z)) (w : ∀ u, Mute F T N (r u)) (i) :
    Mute F T N (B.shadow i) ∧ Leaves (· = a) (B.shadow i) := by
  unfold Quantum.Attacker.shadow; rw [e]
  have ret {β : Type} (a : β) : Mute (S := dealer) F T N (.ret a) := fun _ e => e
  have ev : Mute F T N (Quantum.every r) := by
    unfold Quantum.every; exact Mute.bind (k := fun v => .ret _) (Steady.Probe.mute_each F T N _ _ fun _ => w _) fun _ => ret _
  have lay : Mute F T N ((Quantum.Tree.layer l r (.ret a)).shadow B.start) := Mute.bind (k := fun _ => .ret a) ev fun _ => ret _
  exact ⟨Mute.bind hx fun _ => Mute.bind hy fun _ => Mute.bind hz fun _ => lay, fun _ _ _ => (top _).bind fun _ _ => rfl⟩
attribute [local irreducible] Mute Leaves in
theorem probe_shape (x) : Mute F T N ((probe F T N d i j f).shadow x) ∧ Leaves (· = (f, f.sig)) ((probe F T N d i j f).shadow x) :=
  shape F T N (probe F T N d i j f) (.inl (.inl (.corrupt i))) (.inr ()) (.inl (.inr d)) univ (fun (view : Digest) =>
    call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j)))))) _
    (by intro _; rfl) (mute_call F T N _ fun _ _ _ e => nomatch e) (mute_call F T N _ fun _ _ _ e => nomatch e)
    (mute_call F T N _ fun _ _ _ e => nomatch e) (fun _ => mute_call F T N _ fun _ _ _ e => nomatch e) x
attribute [local irreducible] Law.Calls in
theorem probe_sends (x) : Law.Calls (!isOracle F T N ·) ((probe F T N d i j f).shadow x) 3 :=
  Steady.thrice (probe F T N d i j f) (.inl (.inl (.corrupt i))) (.inr ()) (.inl (.inr d)) univ (fun (view : Digest) =>
    call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j)))))) _
    (by intro _; rfl) (fun _ => Steady.oracle_silent _) x
theorem probe_caps : (probe F T N d i j f).Caps (isOracle F T N) 1 1 1 0 ∧ ¬ (probe F T N d i j f).Caps (isOracle F T N) 1 0 1 0 :=
  ⟨⟨Adaptive.Steady.probe_mass (F := F) (T := T) (N := N) i j f, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ =>
      ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, trivial⟩⟩⟩⟩⟩,
    fun h => absurd ((((h.2 (.above (Classical.arbitrary _), fun _ => none)).2 none).2 none).2 ()).2.1
      (show ¬ #(univ : Finset (Fin 1)) ≤ 0 by decide)⟩
end Probe
attribute [local irreducible] Mute Leaves Law.Calls Quantum.Attacker.shadow limit in
theorem probed : Probed := fun _ F T N d i j f => ⟨(Probe.probe_caps F T N d i j f).1, (Probe.probe_caps F T N d i j f).2,
  Probe.probe_sends F T N d i j f, fun l => Probe.quiet F T N f l (fun x => (Probe.probe_shape F T N d i j f x).1)
    fun x => (Probe.probe_shape F T N d i j f x).2⟩
end Graupel.Adaptive.After.More
