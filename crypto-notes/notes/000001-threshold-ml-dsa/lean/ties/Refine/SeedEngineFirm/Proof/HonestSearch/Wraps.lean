import Refine.SeedEngineFirm.Proof.HonestSearch.Sender
/-! # Claims and whole vectors in the ring of a test -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe SeedEngineFirm.Proof
open Honest (Beside)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {E : Desk} {x : Member}

variable {P : Plan} {t : Test} {f : Slots.Claims R → Spread}

/-- f puts the claims of the ring into the state of a party. -/
structure Wraps (C : Dead R T) (P : Plan) (t : Test) (f : Slots.Claims R → Spread) : Prop where
  first : ∀ m τ, Spread.first P t m τ = (Slots.first C.toField P t m false τ 0).map (f ·.1)
  fold : ∀ σ m l τ, (f σ).fold P t m l τ = (Slots.fold C.toField P t σ m l τ 0).map (·.1.map f)
  values : ∀ σ m l j, (f σ).values P t m l j = C.wrap (Slots.values C.toField P t σ m l j)
  left : ∀ σ m s, (f σ).left P m s = C.wrap [Slots.left C.toField σ m s]
  total : ∀ σ m j g w, (f σ).total P t m j g w = C.wrap [Spread.totalIn P t m C.toField σ j g w]
  lined : ∀ σ, OnLines P t (f σ) → Slots.Lined P t σ
  back : ∀ l, C.values (C.wrap l) = l
  scale : ∀ l U j s, (C.wrap l).scale (weightsAt P.terms U j s) = C.wrap (l.map (C.weight P.terms U j s * ·))
  add : ∀ a b, (C.wrap a).add (C.wrap b) = C.wrap (List.zipWith (· + ·) a b)
  neg : ∀ a, (C.wrap a).neg = C.wrap (a.map (- ·))
  vec : ∀ planes n d v, IsVec (deg P) planes C.whole n d v → v.There → ∃ l, v = C.wrap l ∧ l.length = n
  whole : IsWhole C.whole ∧ C.whole ≠ .Bit ∧ ∀ v, Vec.first (deg P) C.whole v = v
theorem wraps_of (K : Known P C) (e : t.ring = C.whole) : ∃ f, Wraps C P t f := by
  cases K
  · refine ⟨.k, fun _ _ => by simp only [Spread.first, show t.ring = .K from e]; rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ => id, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ h th => ?_, trivial, nofun, fun _ => rfl⟩
    obtain ⟨a, -, rfl, l⟩ := IsVec.k h th
    exact ⟨_, rfl, by simpa [elsK] using l⟩
  · refine ⟨.f, fun _ _ => by simp only [Spread.first, show t.ring = .F from e]; rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ => id, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ h th => ?_, trivial, nofun, fun _ => rfl⟩
    obtain ⟨a, -, rfl, l, -⟩ := IsVec.f h th
    exact ⟨_, rfl, by simpa [elsF] using l⟩
  · refine ⟨.p, fun _ _ => by simp only [Spread.first, show t.ring = .P26 from e]; rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ => id, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ h th => ?_, trivial, nofun, fun _ => rfl⟩
    obtain ⟨a, -, rfl, l, -⟩ := IsVec.p26 h th
    exact ⟨_, rfl, by simpa [elsP] using l⟩
  · have n : (⟨.ofNat _ 22⟩ : Usize).val = 22 := word_val (by norm_num)
    refine ⟨.l 22, fun m τ => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => id,
      fun l => map_readAt_self l, fun _ _ _ _ => rfl, fun a b => congrArg (Vec.two 22 <| List.zipWith _ a ·) (map_readAt_self b), fun _ => rfl,
      fun _ _ _ _ h th => ?_, trivial, nofun, fun _ => rfl⟩
    · have : ∀ a, a = 22 → (Slots.first (fieldL (deg P) a) P t m false τ 0).map (Spread.l a ·.1) =
          (Slots.first (fieldL (deg P) 22) P t m false τ 0).map (Spread.l 22 ·.1) := by rintro _ rfl; rfl
      simp only [Spread.first, show t.ring = .L ⟨.ofNat _ 22⟩ from e]
      exact this _ n
    · obtain ⟨a, -, rfl, -, l, -⟩ := IsVec.lam (n := ⟨.ofNat _ 22⟩) h th
      have : ∀ k, k = 22 → ∃ l : List (Lam 22), Vec.two k (a.val.map (elL k)) = .two 22 l ∧ l.length = a.val.length := by
        rintro _ rfl; exact ⟨_, rfl, by simp⟩
      exact l ▸ this _ n
theorem Wraps.chain (w : Wraps C P t f) {m g} {views : Slice (Array U8 64#usize)} (l : ℕ) (h : ∀ r ≤ t.weighed.val + l, g[r]! = Slots.view views r) :
    Bridge.chain P t m g 0 l = (Slots.after C.toField P t m views 0 false l).map f := by
  induction l with
  | zero => rw [Bridge.chain, w.first, h t.weighed.val le_rfl, Slots.after, Option.map_map]; rfl
  | succ l ih =>
    rw [Bridge.chain, ih fun r hr => h r (by omega), Slots.after, h _ le_rfl]
    cases Slots.after C.toField P t m views 0 false l with
    | none => rfl
    | some σ =>
      simp only [Option.map_some, Option.bind_some, w.fold, Option.map_map, Slots.coins]
      exact Option.map_congr fun a _ => by obtain ⟨_ | _, _⟩ := a <;> rfl

variable {i : ℕ} {u : Member}
/-- What a state after the weights holds agrees with the end on all that the test reads. -/
theorem still_of (h : FirmOk P) {s n m m'} (q : Frozen P s n m m') (s1 : 1 ≤ s) : Still P s (s - 1) m m' := by
  refine ⟨fun w fw r => q.points w fw ?_ fun lt l hl => ?_, fun p hp r => q.publics p hp (by omega)⟩
  · have N := (h.nodes w fw.1).2.2.2.2
    rcases r with r | ⟨G, j, e | e⟩ | r
    exacts [r.1, by rw [e] at N; have := N.2.2.1; omega, by rw [e] at N; have := N.2.2.1; omega, by omega]
  · have g := late_given (i := 0) h ⟨l, hl, rfl⟩ lt
    rcases r with r | ⟨G, j, e | e⟩ | ⟨e, -⟩
    exacts [r.2 lt l hl, (nomatch g.symm.trans e), (nomatch g.symm.trans e), (nomatch g.symm.trans e)]
/-- The claims that the state u has in work on a test are those of the end. -/
theorem claims_end (h : Ended aes d E x) (F : Forming x u) {m} (em : m.points = u.mem.points ∧ m.publics = u.mem.publics)
    (q : Still x.plan (u.done + 1) u.done m d.b.x) (r : IsRing x.plan (0, i)) (w : Wraps C x.plan (testAt x.plan 0 i) f)
    (lo : (testAt x.plan 0 i).weighed.val ≤ u.done) (hi : u.done + 1 < rounds x.plan) : let t := testAt x.plan 0 i
    ∃ a ∈ u.works, a.check = 0 ∧ a.ring = i ∧ a.level = min (u.done - t.weighed.val) t.blocks.val.length ∧ Slots.Twins x.plan t u.mem d.b.x ∧
      ∃ σ, Slots.after C.toField x.plan t d.b.x d.views 0 false a.level = some σ ∧ a.claims = f σ ∧ Slots.Lined x.plan t σ := by
  intro t
  obtain ⟨f1, f2, f3⟩ := F.same
  have fo := (reached_good h.reached).1.1
  have b := h.done.2.1
  have D := F.works
  have T := F.tracks
  unfold Tracks at T
  rw [f1] at D T
  obtain ⟨a, ha, ea⟩ := List.mem_map.1 ((D.keys (0, i)).2 ⟨r, Nat.lt_succ_of_le lo, by have := (batch_tally fo b).2.1; dsimp only; omega⟩)
  obtain ⟨c0, ci⟩ : a.check = 0 ∧ a.ring = i := Prod.mk.inj ea
  have q' : Still x.plan (u.done + 1) u.done u.mem d.b.x := by unfold Still at q ⊢; rwa [em.1, em.2] at q
  obtain ⟨l1, l2⟩ := Works.bounds fo D ha (by rw [c0, ci]; exact lo)
  have e := T a ha
  rw [c0, ci] at e l1 l2
  rw [chain_still fo b r q' (Nat.lt_succ_of_le lo) l1 l2 fun _ _ => rfl] at e
  have li := chain_lined e
  rw [w.chain _ fun n hn => (f3 n (by omega)).trans (h.views n (by omega)).2.symm] at e
  obtain ⟨σ, e1, e2⟩ := Option.map_eq_some_iff.1 e
  exact ⟨a, ha, c0, ci, by rw [D.level a ha, ea]; rfl, (same_of fo b r q' (Nat.lt_succ_of_le lo) lo).1, σ, e1, e2.symm, w.lined σ (e2 ▸ li)⟩

end Refine.SeedEngineFirm.Dispute
