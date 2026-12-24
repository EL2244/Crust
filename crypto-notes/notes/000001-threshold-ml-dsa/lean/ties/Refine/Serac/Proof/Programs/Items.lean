import Refine.Serac.Proof.Programs.Same
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.Blank
import Refine.SeedEngine.Proof.Program.Simple
/-! # The calls of items.rs -/
noncomputable section
namespace Refine.Serac.Proof.Scripts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (Build Build.call Build.act Build.look Build.times Build.source Build.given Build.open Build.product Build.turn word32 Serves preparing gates)
open Refine.NunatakCores.Proof (listed_length mem_listed members_eq_empty members_diff listed_diff preparers_spec')
variable {c c' : nunatak_cores.circuit.Builder}

theorem call_got {α β : Type} {g} {f : α → Build β} {z} (h : (Build.call g >>= f) c = ok z) :
    ∃ a x, g c.program = ok (a, x) ∧ f a { c with program := x } = ok z := call_bind h
theorem given_got {β : Type} {ring count ready} {f : Wire → Build β} {z} (h : (Build.given ring count ready 0 >>= f) c = ok z) (n r : Usize)
    (hn : n.val = count) (hr : r.val = ready) : ∃ a x, Program.given c.program ring n r 0#u32 = ok (a, x) ∧ f a { c with program := x } = ok z := by
  obtain ⟨a, x, u, v⟩ := call_got h
  exact ⟨a, x, by rwa [← word_eq hn, ← word_eq hr, show word32 0 = 0#u32 from (set_eq (x := 0#u32) (n := 0) rfl).symm] at u, v⟩
theorem turn_got {β : Type} {s : Usize} {f : Unit → Build β} {z} (h : (Build.turn s.val >>= f) c = ok z) :
    ∃ x, Program.turn_to c.program s = ok x ∧ f () { c with program := x } = ok z := by
  obtain ⟨x, u, v⟩ := act_bind h
  exact ⟨x, by rwa [word_of_val] at u, v⟩
theorem new_vec (T : Type) : alloc.vec.Vec.new T = Batch.Build.vec [] := (vec_eq' rfl).symm
theorem square_runs {A : ℕ} (n lanes : Usize) (hA : c.wide.val = A) {x} (e : square A n.val lanes.val c = ok (x, c')) :
    items.square c n lanes = ok (x, c') := by
  replace e := call_got e
  obtain ⟨a, p, u1, e⟩ := e
  replace e := call_got e
  obtain ⟨b, q, u2, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  simp only [word_of_val, ← hA, set_of_val] at u1 u2
  simp only [items.square, u1, product_eq, u2, bind_tc_ok, unc]
theorem bits_runs (count lanes : Usize) (hc : count.val < 2 ^ 16) {out} (e : Build.times count.val (Build.source .All .Bit lanes.val) c = ok (out, c')) :
    items.bits c count lanes ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  unfold items.bits items.bits_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d - n ⟨v, rfl, rfl⟩ e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    rw [word_of_val] at e1
    simp only [items.bits_loop.body, n, bind_tc_ok, e1]
    simp at hk
    step*
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [items.bits_loop.body, n]
theorem count_mod (k s : ℕ) (hs : s < k) : ∀ n, ((List.range n).filter (· % k = s)).length = (n + k - 1 - s) / k
  | 0 => by simp; omega
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_mod k s hs n, show n + 1 + k - 1 - s = n + k - 1 - s + 1 by omega,
      Nat.succ_div]
    congr 1
    have : k ∣ n + k - 1 - s + 1 ↔ n % k = s := by
      rw [show n + k - 1 - s + 1 = n + (k - s) by omega, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt n (show 0 < k by omega)
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp only [Nat.sub_zero, Nat.mod_self, Nat.add_zero]
        exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d this, fun e => e ▸ dvd_zero _⟩
      · rw [Nat.mod_eq_of_lt (show k - s < k by omega)]
        refine ⟨fun ⟨m, e⟩ => ?_, fun e => ⟨1, by omega⟩⟩
        rcases m with _ | _ | m
        · omega
        · omega
        · have : k * (m + 1 + 1) = k * m + 2 * k := by ring
          omega
    by_cases h : n % k = s <;> simp [h, this]
theorem in_slot_spec (W : Words64) {p} (count k s : Usize) (hk : k.val = slots p) (hs : s.val < k.val) (hc : count.val ≤ 1024) (h9 : k.val ≤ 32) :
    items.in_slot count k s ⦃ r => r.val = inSlot p count.val s.val ∧ r.val ≤ count.val ⦄ := by
  have := NunatakCores.Proof.Sim.max_eq W
  have e : inSlot p count.val s.val = (count.val + k.val - 1 - s.val) / k.val := by rw [inSlot, ← hk, count_mod _ _ hs]
  unfold items.in_slot
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  have : r.val = inSlot p count.val s.val := by rw [e, hr, hd, hb, ha]
  exact ⟨this, this ▸ (List.length_filter_le ..).trans (by simp)⟩

theorem sum_lt {l : List ℕ} (h : l.Nodup) (hl : ∀ x ∈ l, x < 32) : (l.map (2 ^ ·)).sum < 2 ^ 32 := by
  rw [← List.sum_toFinset _ h]
  exact Nat.geomSum_lt le_rfl fun x hx => hl x (List.mem_toFinset.1 hx)
theorem sum_or {l : List ℕ} {x : ℕ} (h : (l ++ [x]).Nodup) : (l.map (2 ^ ·)).sum ||| 2 ^ x = ((l ++ [x]).map (2 ^ ·)).sum := by
  rw [← List.sum_toFinset _ h, ← List.sum_toFinset _ (List.nodup_append.1 h).1]
  refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_sum, testBit_sum, Nat.testBit_two_pow]
  simp [eq_comm, or_comm]
theorem narrow_loop (v : alloc.vec.Vec Usize) (n : Usize) (hv : (nats v.val).Nodup) (h : ∀ x ∈ nats v.val, x < 32) (hn : n.val ≤ v.val.length) :
    items.builder_loop0 ⟨0#usize, n⟩ v 0#u32 ⦃ r => r.val = (((nats v.val).take n.val).map (2 ^ ·)).sum ⦄ := by
  unfold items.builder_loop0
  refine index_loop _ (fun k (s : U32) => s.val = (((nats v.val).take k).map (2 ^ ·)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    have hl : i.val < (nats v.val).length := by simp [nats]; omega
    obtain ⟨x, hx, ex⟩ := nats_at (v := v.val) rfl hl
    have h32 : x.val < 32 := ex ▸ h _ (List.getElem_mem hl)
    simp only [items.builder_loop0.body, e, bind_tc_ok, unc, (vec_at hx).1, shl_one h32, lift, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have t : (nats v.val).take (i.val + 1) = (nats v.val).take i.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl, ex]; rfl
    rw [UScalar.val_or, hs, set_val (Nat.pow_lt_pow_right (by norm_num) h32), t, sum_or (t ▸ hv.sublist (List.take_sublist ..))]
  · intro it it' s e hs
    simp only [items.builder_loop0.body, e, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, hs⟩
/-- The tests of builder. -/
def Admits (p : profile.Profile) (t : seed_engine.keys.Terms) (S A : ℕ) : Prop :=
  Serves t p.cores ∧ (p.kind = .First → slots p = 1) ∧ (members S).card = T p ∧ (members A).card = preparing p.cores ∧ members S ⊆ members A
theorem takes_iff {p t S A n m} : Takes p t S A n m ↔ Admits p t S A ∧ 1 ≤ n ∧ n ≤ m := by simp only [Takes, Admits, and_assoc]
/-- What builder gives. -/
def Begun (p : profile.Profile) (t : seed_engine.keys.Terms) (S A : U32) (r : Answer (nunatak_cores.circuit.Builder × U32)) : Prop :=
  if Admits p t S.val A.val then ∃ start, blank p t A (word32 (narrow p S.val A.val)) S = ok start ∧
    r = .Ok (⟨start, A⟩, word32 (if slots p = 1 then narrow p S.val A.val else A.val)) else r = .Err .Order
theorem builder_spec (W : Words64) {p} (hp : Row p) (t) (ht : Valid t) (S A : U32) : items.builder p t S A ⦃ Begun p t S A ⦄ := by
  have z := hp.fields
  have mx := NunatakCores.Proof.Sim.max_eq W
  have no {q : Prop} (h : Admits p t S.val A.val → q) (n : ¬ q) : (ok (.Err .Order) : Result _) ⦃ Begun p t S A ⦄ :=
    .ret ((if_neg fun a => n (h a)).mpr rfl)
  unfold items.builder
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = (members S.val).card := by rw [h1, ← hi]; simp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (members S.val).card = T p ∧ (members A.val).card = preparing p.cores) ?_ fun b hb => ?_
  · split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have e3 : i3.val = (members A.val).card := by rw [h3, ← h2]; simp
      step with preparers_spec' hp.cores as ⟨i4, h4⟩
      have : (members S.val).card = T p := by rw [← e1]; scalar_tac
      simp only [decide_eq_true_eq, this, true_and, ← e3, ← h4]
      exact UScalar.eq_equiv _ _
    · have : ¬ (members S.val).card = T p := by rw [← e1]; scalar_tac
      simp [this]
  step as ⟨fit, hf⟩
  split
  swap; · exact no (·.1) fun a => ‹¬ _› (hf.2 a)
  have sv := hf.1 ‹_›
  have rest (k : p.kind = .First → slots p = 1) : (if b = true then do
      let i2 ← lift (~~~A)
      let i3 ← lift (S &&& i2)
      if (i3 != 0#u32) = true then ok (core.result.Result.Err seed_engine.Abort.Order) else do
        let i4 ← lift (~~~S)
        let i5 ← lift (A &&& i4)
        let order1 ← seed_engine.program.members i5
        let v ← seed_engine.program.members S
        let order2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order1 v.deref
        let i6 ← t.f + 1#usize
        let narrow ← items.builder_loop0 ⟨0#usize, i6⟩ order2 0#u32
        let linear ← if t.slots = 1#usize then ok narrow else ok A
        if p.sealed then do
          let p1 ← sealed.Profile.panels p ⟨A, 0#u32, A, narrow, t.slots = 1#usize⟩ S
          let c ← Program.new t p1
          let c1 ← sealed.Profile.guard p c S
          ok (core.result.Result.Ok ((⟨c1, A⟩ : nunatak_cores.circuit.Builder), linear))
        else do
          let p1 ← Program.new t ⟨A, 0#u32, A, narrow, t.slots = 1#usize⟩
          ok (core.result.Result.Ok ((⟨p1, A⟩ : nunatak_cores.circuit.Builder), linear))
      else ok (core.result.Result.Err seed_engine.Abort.Order)) ⦃ Begun p t S A ⦄ := by
    split
    swap; · exact no (fun a => ⟨a.2.2.1, a.2.2.2.1⟩) fun a => ‹¬ _› (hb.2 a)
    obtain ⟨b1, b2⟩ := hb.1 ‹_›
    simp only [lift, bind_tc_ok]
    have e : (S &&& ~~~A).val = 0 ↔ members S.val ⊆ members A.val := by rw [NunatakCores.Proof.members_eq_empty, members_diff, Finset.sdiff_eq_empty_iff_subset]
    split
    · exact no (·.2.2.2.2) fun a => by have := e.2 a; scalar_tac
    have b3 := e.1 (by simpa using ‹¬ (S &&& ~~~A != 0#u32) = true›)
    step with Batch.Proof.members_spec as ⟨o, ho⟩
    step with Batch.Proof.members_spec as ⟨v, hv⟩
    have lo : o.val.length ≤ 32 := by rw [← nats_length, ho]; exact Batch.Proof.listed_le _
    have lv : v.val.length = p.t.val := by rw [← nats_length, hv, listed_length, b1]
    refine spec_bind (extend_spec' _ (fun _ => rfl) o _ (by simp; omega)) fun r hr => ?_
    have er : nats r.val = NunatakCores.order S.val A.val := by rw [NunatakCores.order, ← listed_diff, ← ho, ← hv]; simp [hr, nats]
    have ef : t.f.val = p.cores.f.val := by rw [sv.2.1]
    have es : t.slots.val = slots p := by rw [sv.2.2]
    have nd : (nats r.val).Nodup := by
      rw [er, NunatakCores.order]
      refine List.nodup_append.2 ⟨(listed_nodup _).filter _, listed_nodup _, fun a ha b hb e => ?_⟩
      subst e
      simp [(Batch.Proof.mem_listed.1 hb).2] at ha
    have lt : ∀ x ∈ nats r.val, x < 32 := fun x hx => by
      rw [er, NunatakCores.order] at hx
      rcases List.mem_append.1 hx with h | h
      exacts [(Batch.Proof.mem_listed.1 (List.mem_filter.1 h).1).1, (Batch.Proof.mem_listed.1 h).1]
    step as ⟨i6, h6⟩
    step with narrow_loop r i6 nd lt (by rw [hr]; simp; omega) as ⟨n, hn⟩
    have en : n = word32 (narrow p S.val A.val) := set_eq (by rw [hn, er, h6, ef, narrow])
    have one : (t.slots = 1#usize) = (slots p = 1) := by rw [← es]; apply propext; scalar_tac
    obtain ⟨start, nw⟩ : ∃ c, _ = ok c := ⟨_, blank_eq W p ht A n S⟩
    simp only [one]
    refine spec_bind (Pₘ := fun l => l = word32 (if slots p = 1 then narrow p S.val A.val else A.val)) ?_ ?_
    · split <;> simp [en, set_of_val]
    rintro _ rfl
    have code := blank_code p t A n S fun c => (ok (.Ok (⟨c, A⟩, word32 (if slots p = 1 then narrow p S.val A.val else A.val))) :
      Result (Answer (nunatak_cores.circuit.Builder × U32)))
    rw [nw, bind_tc_ok] at code
    have fin : (ok (.Ok (⟨start, A⟩, word32 (if slots p = 1 then narrow p S.val A.val else A.val))) : Result _) ⦃ Begun p t S A ⦄ :=
      .ret ((if_pos ⟨sv, k, b1, b2, b3⟩).mpr ⟨_, en ▸ nw, rfl⟩)
    split
    · rw [code]; exact fin
    · rw [← code] at fin
      simpa [sealed.Profile.panels, sealed.Profile.guard, *] using fin
  simp only [kindEq_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · split
    · exact no (·.2.1 ‹_›) fun a => by have := congrArg UScalar.val sv.2.2; scalar_tac
    · exact rest fun _ => (hp.first ‹_›).2.2.1
  · exact rest fun a => absurd a ‹_›
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, liftFun2, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  split <;> simp only [spec_ok] <;> scalar_tac
theorem max_spec (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ := by
  simp only [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body, liftFun2, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  split <;> simp only [spec_ok] <;> scalar_tac
theorem chosen_of {p t S A} (hp : Row p) (h : Admits p t S.val A) (e : A = everyone p) : Chosen p (S : U32).val :=
  ⟨h.2.2.1, (within_iff hp S).1 (e ▸ h.2.2.2.2)⟩
theorem no_bytes : Array.to_slice (Std.Array.empty U8) = nothing := rfl
theorem foldr_max (l : List ℕ) (x : ℕ) : (l ++ [x]).foldr max 0 = max (l.foldr max 0) x := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, List.foldr_cons, ih, max_assoc]
/-- The end of a plan. -/
theorem planned_ok {α : Type} {p t S A} {script : Build α} {r start} (e : planned p t S A script = ok r)
    (h : blank p t A (word32 (narrow p S.val A.val)) S = ok start) : ∃ names c a, script ⟨start, A⟩ = ok (names, c) ∧
      Program.finish c.program = ok a ∧ r = match a with | .Ok P => .Ok (names, P) | .Err e => .Err e := by
  unfold planned at e
  rw [h, bind_tc_ok] at e
  replace e := bind_ok e
  obtain ⟨⟨names, c⟩, u1, e⟩ := e
  replace e := bind_ok e
  obtain ⟨a, u2, e⟩ := e
  exact ⟨names, c, a, u1, u2, by cases a <;> exact (Result.ok_injective e).symm⟩

end Refine.Serac.Proof.Scripts
