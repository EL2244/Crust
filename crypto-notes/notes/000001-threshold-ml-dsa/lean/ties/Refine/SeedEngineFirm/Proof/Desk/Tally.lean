import Refine.SeedEngineFirm.Proof.Desk.Base
import Refine.SeedEngineFirm.Proof.Desk.Chain
import Refine.SeedEngineFirm.Proof.Loops
/-! # The desk: commits and reveals -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {c : relay.Relay} {x : Desk}

/-- The state of the code holds x, whatever its turn. -/
structure Holds (P : Plan) (c : relay.Relay) (x : Desk) : Prop where
  engine : Coordinates P c x.toCoordinator
  desk : c.desk.views.val.map (bytes ·.val) = x.views ∧ c.desk.log.val.map (·.val.map (bytes ·.val)) = x.log ∧
    c.desk.commits.val.map (bytes ·.val) = x.commits ∧ c.desk.passed = x.passed ∧ bytes c.desk.appended.val = x.more
theorem Holds.targets (H : Holds P c x) : c.targets.val.length = (allTargets P).length := by rw [← H.engine.targets, nats_length]
/-- The engine's part does not read the desk. -/
theorem Holds.on (H : Holds P c x) (d : relay.firm.Desk) : Coordinates P { c with desk := d } x.toCoordinator :=
  ⟨H.engine.plan, H.engine.targets, H.engine.g, H.engine.next, H.engine.publics, H.engine.tags⟩
theorem digest_at {v : alloc.vec.Vec (Array U8 64#usize)} {L : List Bytes} (e : v.val.map (bytes ·.val) = L) (i : Usize) (hi : i.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) v i ⦃ a => bytes a.val = L[i.val]! ⦄ := by
  subst e
  have hi' : i.val < v.val.length := by simpa using hi
  step as ⟨a, ha⟩
  rw [getElem!_pos _ i.val hi, List.getElem_map, ha]
/-- The rings of a check are those of a tally. -/
theorem rings_facts (h : FirmOk P) {k : ℕ} (hk : k < (tallies P).length) :
    (∀ a ∈ ringsOf P k, CheckRing a) ∧ (ringsOf P k).length ≤ 4 ∧ TallyRings (ringsOf P k) := by
  have sub := (tally_ok h hk).rings.2
  have ok : ∀ a ∈ ringsOf P k, CheckRing a := fun a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    rw [getElem!_pos (tallies P) k hk] at ht
    exact (h.laid.tallies.2 _ (List.getElem_mem hk)).2 t ht
  refine ⟨ok, sub.length_le, ?_⟩
  by_cases c : .L (Build.word (firmBits P)) ∈ ringsOf P k
  · have := RingOk.bits (.inr (ok _ c).ok)
    exact ⟨_, this.1, this.2, sub.nodup (by simp), fun a ha => sub.subset ha⟩
  · refine ⟨1#usize, by simp, by simp, sub.nodup (by simp), fun a ha => ?_⟩
    have := sub.subset ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    rcases this with e | e | e | e
    any_goals simp [e]
    exact (c (e ▸ ha)).elim

variable (W : Words64) (B : Below) (H : Holds P c x) (m : Messages) (hm : m.val.length = (allTargets P).length)
include H hm
theorem sized_spec (n : Usize) : relay.firm.Relay.sized c m n ⦃ o => (o = .Ok () ∧ ∀ j ∈ ranks P, ¬ (Rust.owned m.val)[j]!.length ≠ n.val) ∨
    ∃ U, o = .Err (.Named U) ∧ ∀ y next, naming P y ((Rust.owned m.val)[·]!.length ≠ n.val) next = (.error (.named U.val), y) ⦄ := by
  unfold relay.firm.Relay.sized relay.firm.Relay.sized_loop
  refine spec_bind (Pₘ := fun U => Marks P (allTargets P).length U.val ((Rust.owned m.val)[·]!.length ≠ n.val)) ?_
    fun U hU => spec_mono (named_spec hU) fun _ q => q.imp_right fun q => ⟨U, q⟩
  refine index_loop _ (fun k (U : U32) => Marks P k U.val ((Rust.owned m.val)[·]!.length ≠ n.val)) _ _ _ _ (by simp) .zero ?_ ?_
  · intro j it it' U hj q g
    have hj : j.val < m.val.length := by simpa using hj
    simp only [relay.firm.Relay.sized_loop.body, q, bind_tc_ok]
    step as ⟨v, hv⟩
    refine mark_flag _ H.engine.targets j (hm ▸ hj) _ U g ?_ fun V hV => (spec_ok _).2 ⟨_, rfl, hV⟩
    rw [owned_at hj, bytes_length, ← hv]
    simp only [nums]
  · intro it it' U q g
    simp only [relay.firm.Relay.sized_loop.body, q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hm] using g⟩
include W B
theorem rooted_spec (nm : Array U8 64#usize) (hl : ∀ b ∈ Rust.owned m.val, b.length = 64) : relay.firm.Relay.rooted c nm m ⦃ a c' =>
    bytes a.val = rootOf (bytes nm.val) x.g (Rust.owned m.val) ∧ Holds P c' { x with commits := Rust.owned m.val } ⦄ := by
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.firm.Relay.rooted relay.firm.Relay.rooted_loop
  dsimp only
  step with fromElem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) (array_clone _) as ⟨v, hv⟩
  have lv : v.val.length = m.val.length := by simp [hv]
  refine spec_bind (set_loop (fun y : alloc.vec.Vec (Array U8 64#usize) => y.val) _ (fun j a => bytes a.val = (Rust.owned m.val)[j]!) (fun _ => True)
    _ _ v (by simp) (by simp [lv]) trivial ?_ ?_) fun u ⟨lu, _, hu, _⟩ => ?_
  · intro j it it' y _ hj e ly _ _
    have hj : j.val < m.val.length := by simpa using hj
    simp only [relay.firm.Relay.rooted_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    step as ⟨a, back, a1, a2⟩
    step as ⟨b, hb⟩
    have lb : b.val.length = 64 := by rw [← hl _ (List.mem_map_of_mem (List.getElem_mem hj)), bytes_length, hb]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [lb])) fun s hs => (spec_ok _).2
      ⟨_, a.from_slice s, rfl, by simp [a2], ?_⟩
    rw [owned_at hj, ← hb, hs, Array.from_slice_val _ _ (by simp [lb]), deref_val]
  · intro it it' y e
    simp only [relay.firm.Relay.rooted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · have eu : u.val.map (bytes ·.val) = Rust.owned m.val := List.ext_getElem (by simp [lu, lv]) fun j a b => by
      have := hu j (by simp) (by simpa using b)
      rwa [getElem!_pos u.val j (by simpa using a), getElem!_pos _ j b, ← List.getElem_map (fun y : Array U8 64#usize => bytes y.val)] at this
    refine spec_bind (((B.commits W).2 nm c.g 0#usize 0#usize (Slice.from [] (by simp))).2.2.2.1 u.deref (by rw [deref_val]; omega))
      fun a ha => (spec_ok _).2 ⟨by rw [ha, deref_val, eu, H.engine.g], H.on _, H.desk.1, H.desk.2.1, eu, H.desk.2.2.2⟩
theorem listed_spec (nm view : Array U8 64#usize) (rings : Slice Batch.Ring) (hr : ∀ a ∈ rings.val, CheckRing a) (hl : rings.val.length ≤ 4)
    (ht : TallyRings rings.val) (hc : x.commits.length = (allTargets P).length) : relay.firm.Relay.listed c (nm, view) rings m ⦃ o c' =>
      (∃ U, o = .Err (.Named U) ∧ c' = c ∧ ∀ f, Desk.listed P x (Rust.owned m.val) (bytes nm.val) (bytes view.val) rings.val f = (.error (.named U.val), x)) ∨
      ∃ b, o = .Ok () ∧ Holds P c' { x with passed := b } ∧ ∀ f, Desk.listed P x (Rust.owned m.val) (bytes nm.val) (bytes view.val) rings.val f =
        (.ok (f (Desk.others (Rust.owned m.val))), { x with passed := b }) ⦄ := by
  have E := B.entries W rings hr (by rw [cap_eq]; omega)
  unfold relay.firm.Relay.listed relay.firm.Relay.listed_loop
  dsimp only
  let bad (j : ℕ) : Prop := commitOf (bytes nm.val) (bytes view.val) (holder P j) (Rust.owned m.val)[j]! ≠ x.commits[j]! ∨
    entryOf rings.val (Rust.owned m.val)[j]! = none
  refine spec_bind (Pₘ := fun y => y.1 = c ∧ Marks P (allTargets P).length y.2.val bad) ?_ ?_
  · refine index_loop _ (fun k (U : U32) => Marks P k U.val bad) _ _ _ _ (by simp) .zero ?_ ?_
    · intro j it it' U hj q g
      have hj : j.val < m.val.length := by simpa using hj
      have hj' : j.val < c.targets.val.length := by rw [H.targets]; omega
      simp only [relay.firm.Relay.listed_loop.body, q, bind_tc_ok]
      step as ⟨t, et⟩
      step as ⟨v, hv⟩
      refine spec_bind ((B.commits W).2 nm view t t v.deref).2.1 fun a ha => spec_bind (digest_at H.desk.2.2.1 j (by omega)) fun a' ha' => ?_
      rw [deref_val, et, (target_at H.engine.targets hj').1, hv, ← owned_at hj] at ha
      rw [array_eq, bind_tc_ok]
      refine spec_bind (Pₘ := fun b => (b = true ↔ ¬ bad j.val)) (spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_) fun b hb =>
        mark_flag _ H.engine.targets j (hm ▸ hj) _ U g (by simp [hb]) fun V hV => (spec_ok _).2 ⟨_, rfl, hV⟩
      · have d : a = a' := by simpa using d
        step as ⟨u, hu⟩
        refine spec_bind (E.1 u.deref).2 fun o ho => ?_
        rw [deref_val, hu, ← owned_at hj] at ho
        rcases Take.cases ho with ⟨rfl, e⟩ | ⟨_, _, rfl, e, -⟩ <;> refine (spec_ok _).2 ?_ <;> simp only [bad, e, ← ha, ← ha', d] <;> simp
      · have d : a ≠ a' := by simpa using d
        simp only [bad, ← ha, ← ha', Bool.false_eq_true, false_iff, not_not]
        exact .inl fun e => d (Std.Array.ext _ _ (bytes_inj.1 e))
    · intro it it' U q g
      simp only [relay.firm.Relay.listed_loop.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hm] using g⟩
  rintro ⟨c', U⟩ ⟨e', hU⟩
  obtain rfl : c = c' := e'.symm
  refine spec_bind (named_spec hU) ?_
  rintro _ (⟨rfl, good⟩ | ⟨rfl, q⟩)
  swap
  · simp only [fault_err, bind_tc_ok, fault_on]
    exact (spec_ok _).2 (.inl ⟨_, rfl, rfl, fun _ => q _ _⟩)
  simp only [fault_ok, bind_tc_ok]
  have fin (b : Bool) (e : b = true ↔ ∃ v ∈ (Rust.owned m.val).mapM (entryOf rings.val), Cancel rings.val v) : ∃ b', (.Ok () : core.result.Result Unit firm.Fault) = .Ok () ∧
      Holds P { c with desk := { c.desk with passed := some b } } { x with passed := b' } ∧
      ∀ f, Desk.listed P x (Rust.owned m.val) (bytes nm.val) (bytes view.val) rings.val f = (.ok (f (Desk.others (Rust.owned m.val))), { x with passed := b' }) :=
    ⟨some (decide (∃ v ∈ (Rust.owned m.val).mapM (entryOf rings.val), Cancel rings.val v)), rfl, ⟨H.on _, H.desk.1, H.desk.2.1, H.desk.2.2.1, congrArg some (Bool.eq_iff_iff.2 (e.trans decide_eq_true_iff.symm)), H.desk.2.2.2.2⟩,
      fun f => naming_good good⟩
  refine spec_bind (E.2 m ht) fun o ho => ?_
  have e0 : (Rust.owned m.val).mapM (entryOf rings.val) = m.val.mapM fun e => entryOf rings.val (bytes e.val) := List.mapM_map
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨b, v, rfl, e, hb⟩
  · exact (spec_ok _).2 (.inr (fin false (by simp [e0, e])))
  · exact spec_ite (fun d => (spec_ok _).2 (.inr (fin true (by simpa [e0, e, d] using hb))))
      fun d => (spec_ok _).2 (.inr (fin false (by simpa [e0, e, d] using hb)))

end Refine.SeedEngineFirm.Proof.Desk
