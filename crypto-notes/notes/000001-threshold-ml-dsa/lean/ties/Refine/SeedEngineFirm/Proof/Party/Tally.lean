import Refine.SeedEngineFirm.Proof.Party.State
import Refine.SeedEngineFirm.Proof.Loops
/-! # Firm parties: salts, commits, reveals and roots -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.run.firm (Phase)
open Refine.Mldsa (Gives)
variable {r : run.Run} {x : Member} {s : run.firm.State}

theorem _root_.Refine.SeedEngineFirm.Acts.state (R : Acts r x) (e : r.firm = some s) : IsState s x := by
  obtain ⟨⟨t, e', S⟩, -⟩ := R.firm
  rw [e] at e'; cases e'; exact S
/-- A change of the phase, the open tally, the claims in work and the passes. -/
theorem _root_.Refine.SeedEngineFirm.Acts.turn (R : Acts r x) (e : r.firm = some s) {ph p y v w a b}
    (h : Option.Rel IsTally p y) (hw : List.Forall₂ (IsWork x.plan) v.val w) (hl : w.length < cap) (ha : a.val = b) (hb : b.length < cap)
    (hj : ph = .Joining → x.phase = .Joining) :
    Acts { r with firm := some { s with phase := ph, pending := p, spreads := v, passed := a } }
      { x with phase := ph, tally := y, works := w, passed := b } := by
  have S := R.state e
  obtain ⟨l1, l2, l3, l4, l5, l6, -, -⟩ := R.logs
  exact ⟨R.fixed, R.view, R.store, R.link, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.seals,
    ⟨⟨_, rfl, ⟨S.fixed.1, rfl, S.fixed.2.2⟩, ⟨S.logs.1, S.logs.2.1, ha⟩, h, hw⟩, R.firm.2⟩, R.crew, ⟨l1, l2, l3, l4, l5, l6, hb, hl⟩,
    fun c => R.joining (hj c)⟩
theorem _root_.Refine.SeedEngineFirm.Acts.tally (R : Acts r x) (e : r.firm = some s) {p y} (h : Option.Rel IsTally p y) :
    Acts { r with firm := some { s with pending := p } } { x with tally := y } := by
  have S := R.state e
  have := R.turn e (ph := s.phase) h S.works R.logs.2.2.2.2.2.2.2 S.logs.2.2 R.logs.2.2.2.2.2.2.1 (S.fixed.2.1 ▸ id)
  rwa [show ({ x with phase := s.phase, tally := y, works := x.works, passed := x.passed } : Member) = { x with tally := y } by
    rw [S.fixed.2.1]] at this
theorem firm_same (e : r.firm = some s) : { r with firm := some s } = r := by rw [← e]

theorem view_at (R : Acts r x) (e : r.firm = some s) (i : Usize) (hi : i.val ≤ x.done) :
    s.views.index_usize i ⦃ a => bytes a.val = x.views[i.val]! ⦄ := by
  have v := (R.state e).logs.1
  have l : i.val < s.views.val.length := by
    have := congrArg List.length v; have := R.logs.1; rw [List.length_map] at *; omega
  step as ⟨a, ha⟩
  simp [← v, ha, l]

theorem secret_spec (R : Acts r x) (e : r.firm = some s) (n : Usize) : run.firm.State.secret s n ⦃ a => bytes a.val = x.secret n.val ⦄ := by
  have k := (R.state e).fixed.2.2.1
  obtain ⟨u, v, c⟩ : ∃ u v, s.coins.val = [u, v] := List.length_eq_two.1 s.coins.property
  simp only [c, List.map_cons, List.map_nil, List.cons.injEq, and_true] at k
  simp only [run.firm.State.secret, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with view_at R e as ⟨g, hg⟩
  step with short_spec _ "seed-engine/firm-salt" _ (by unfold Label; decide +kernel) as ⟨d, hd⟩
  have q : le 4 (n.val % 2 ^ UScalarTy.U32.numBits) = le 4 n.val := le_mod 4 n.val
  simp only [hd, Member.secret, ha, hb, c, ← k.1, ← k.2]
  simp [SeedEngine.joined, parts, u32_to_le, UScalar.cast_val_eq, hg, ← q]

theorem coins_spec (g : Array U8 64#usize) (c : Usize) (ring : Ring) :
    firm.tally.coins g c ring ⦃ st => Gives st (coinsOf (bytes g.val) c.val ring) 0 ⦄ := by
  have q : le 2 (c.val % 2 ^ UScalarTy.U16.numBits) = le 2 c.val := le_mod 2 c.val
  unfold firm.tally.coins
  cases ring <;> simp only [program.firm.class, lift, bind_tc_ok] <;>
    refine spec_mono (oracle_spec "seed-engine/firm-coins" _ (by unfold Label; decide +kernel)) fun st h => ?_ <;>
    simp only [coinsOf, classOf] <;> convert h using 2 <;> simp [SeedEngine.joined, parts, u16_to_le, UScalar.cast_val_eq, ← q] <;>
    rw [← le_one (IScalar.hcast _ _), IScalar.hcast_val_eq] <;> simp [read_discriminant, firm.pads.Class.read_discriminant, le, Fin.ofNat]

/-- The elements of an entry: one for each ring, in the bits of the ring. -/
def AreSums (m : ℕ) (rings : List Ring) (d : List store.Data) (v : List Vec) : Prop :=
  d.length = rings.length ∧ v.length = rings.length ∧ ∀ i (h : i < d.length), IsVec m 1 rings[i]! 1 d[i] v[i]! ∧ v[i]!.There

theorem wholeBytes_length {m ring d v} (c : CheckRing ring) (h : IsVec m 1 ring 1 d v) : (wholeBytes ring v).length ≤ 2 ^ 11 := by
  have one {α : Type} {l : List α} {f : α → Bytes} {n : ℕ} (hl : l.length ≤ 1) (hf : ∀ a, (f a).length ≤ n) : (l.flatMap f).length ≤ n := by
    rcases l with _ | ⟨a, _ | _⟩ <;> simp at hl ⊢
    exact hf a
  have len : v.ks.length ≤ 1 ∧ v.fs.length ≤ 1 ∧ v.ts.length ≤ 1 ∧ ∀ n, (v.ls n).length ≤ 1 := by
    cases d <;> cases v <;> simp only [IsVec] at h <;> simp [Vec.ks, Vec.fs, Vec.ts, Vec.ls]
    · rw [h.2.2.2]; simp
    · rw [← h.2.2, elsK, List.length_map]; omega
    · rw [← h.2.2.2, elsF, List.length_map]; omega
    · rw [← h.2.2.2]; simp [pointsZ]
    · rw [← h.2.2.2, List.length_map]; omega
    · rw [← h.2.2.2, elsP, List.length_map]; omega
  have wide (n : Usize) (e : ring = .L n) : ((v.ls n.val).flatMap fun y => pack n.val (coordsL n.val y)).length ≤ 2 ^ 11 := by
    obtain ⟨k, e', -, b⟩ : ∃ k, Ring.L n = .L k ∧ 1 ≤ k.val ∧ k.val ≤ 41 := by simpa [CheckRing, e] using c
    cases e'
    exact one (len.2.2.2 _) fun a => by rw [Codes.pack_length, (coordsL_spec a).1]; omega
  cases v <;> simp only [wholeBytes]
  case k l => exact one len.1 fun a => by simp [kBytes_length]
  case f l => exact one len.2.1 fun a => by simp [fBytes_length]
  case p26 l => exact one len.2.2.1 fun a => by rw [Codes.pack_length, (pCoeffs_spec a).1]; omega
  all_goals split <;> first | exact wide _ rfl | simp

theorem run_commit_spec (B : Below) (W : Words64) (R : Acts r x) (label : Array U8 64#usize) (n : Usize) (rings : Slice Ring)
    (d : Slice store.Data) {v : List Vec} (hr : ∀ a ∈ rings.val, CheckRing a) (hl : rings.val.length ≤ 4) (A : AreSums (deg x.plan) rings.val d.val v) :
    run.firm.Run.commit r label n rings d ⦃ a r' => bytes a.val = (x.commit (bytes label.val) n.val rings.val v).1 ∧
      Acts r' (x.commit (bytes label.val) n.val rings.val v).2 ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  obtain ⟨a1, a2, a3⟩ := A
  have um := umax W
  have each (i : ℕ) (h : i < d.val.length) : (wholeBytes rings.val[i]! v[i]!).length ≤ 2 ^ 11 :=
    wholeBytes_length (hr _ (by rw [getElem!_pos rings.val i (a1 ▸ h)]; exact List.getElem_mem _)) (a3 i h).1
  have key (u : alloc.vec.Vec U8) (hu : u.val = []) : run.firm.Run.commit_loop ⟨0#usize, d.len⟩ rings d u ⦃ o =>
      bytes o.val = (List.zipWith wholeBytes rings.val v).flatten ∧ o.val.length ≤ 2 ^ 13 ⦄ := by
    unfold run.firm.Run.commit_loop
    refine index_loop _ (fun k o => bytes o.val = ((List.zipWith wholeBytes rings.val v).take k).flatten ∧ o.val.length ≤ 2 ^ 11 * k) _ _ _ _
      (by simp) (by simp [hu]) ?_ ?_
    · rintro i it it' o hi e ⟨h1, h2⟩
      have hi : i.val < d.val.length := by simpa using hi
      simp only [run.firm.Run.commit_loop.body, e, bind_tc_ok]
      step as ⟨ring, hring⟩
      step as ⟨y, hy⟩
      have q : ring = rings.val[i.val]! := by rw [hring, getElem!_pos rings.val _ (a1 ▸ hi)]
      have c := hr ring (hring ▸ List.getElem_mem _)
      obtain ⟨iv, -⟩ := a3 i.val hi
      rw [← q, ← hy] at iv
      step with ((B.wholes W).2.1 o _ ring ring 1 y _ (by omega) (by simp [cap_eq]) c iv).2 (fun n e => by
        subst e
        obtain ⟨k, e, k1, k2⟩ : ∃ k, Ring.L n = .L k ∧ 1 ≤ k.val ∧ k.val ≤ 41 := by simpa [CheckRing] using c
        cases e
        refine ⟨k1, k2, fun h l e => ?_⟩
        rw [e] at iv
        cases y <;> simp [IsVec] at iv
        omega) as ⟨o', ho⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [ho, h1, List.take_add_one, List.flatten_append, q]
        simp [List.getElem?_zipWith, getElem!_pos, a1 ▸ hi, a2 ▸ a1 ▸ hi]
      · have := congrArg List.length ho
        have := each i.val hi
        simp only [bytes_length, List.length_append, q] at *
        omega
    · rintro it it' o e ⟨h1, h2⟩
      simp only [run.firm.Run.commit_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [a1])], ?_⟩
      simp only [Slice.len_val, Slice.length] at h2
      omega
  unfold run.firm.Run.commit
  step with elements_spec W rings hr (by omega) as ⟨i, hi⟩
  have := eachBytes_le fun a ha => (hr a ha).ok
  step as ⟨j, hj⟩
  step with key (alloc.vec.Vec.with_capacity U8 j) rfl as ⟨o, h1, h2⟩
  unfold firm.rule.SALT
  step as ⟨u, hu⟩
  simp only [holds_eq, state_eq e, if_true, bind_tc_ok, lift]
  step with secret_spec R e as ⟨salt, hs⟩
  step as ⟨en, hen⟩
  step with wipe_array as ⟨z, hz⟩
  step with ((B.commits W).2 label r.g r.me r.me (alloc.vec.Vec.deref en)).2.1 as ⟨c, hc⟩
  step as ⟨c', hc'⟩
  have be : bytes en.val = (List.zipWith wholeBytes rings.val v).flatten ++ x.secret n.val := by simp [hen, h1, hs]
  simp only [state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok, Member.commit]
  refine ⟨by rw [hc', hc, deref_val, be, R.view.1, R.fixed.2.1], R.tally e (.some ⟨rfl, R.view.1, be, rfl, rfl, ?_⟩)⟩
  have := congrArg List.length be
  rw [← this, bytes_length, hen, cap_eq]
  simp; omega

theorem reveal_spec (R : Acts r x) : run.firm.Run.reveal r ⦃ o r' => Ends Same o r' x.reveal ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  simp only [run.firm.Run.reveal, state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair, Member.reveal]
  have T := S.tally
  generalize hp : s.pending = p at T
  generalize hy : x.tally = y at T
  have no : Ends Same (.Err .Order) { r with firm := some s } ((.error .Order, x) : Member.Move Bytes) := by
    rw [firm_same e]; exact ⟨rfl, R.remains⟩
  cases T with
  | none => exact (spec_ok _).2 no
  | @some p y T =>
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := T
    have c : p.root.isSome = y.root.isSome := by rw [← t4]; simp
    simp only [core.option.Option.is_some, c, t5]
    by_cases a : y.root.isSome
    · cases b : y.revealed
      · simp only [a, if_true, Bool.false_eq_true, if_false, vec_clone, and_self]
        step
        exact ⟨t3, R.tally e (.some ⟨t1, t2, t3, t4, rfl, t6⟩)⟩
      · simpa [a] using no
    · simpa [a] using no

theorem take_root_spec (R : Acts r x) (b : Slice U8) : run.firm.Run.take_root r b ⦃ o r' => Ends Done o r' (x.takeRoot (bytes b.val)) ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  simp only [run.firm.Run.take_root, state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair, Member.takeRoot]
  have T := S.tally
  generalize hp : s.pending = p at T
  generalize hy : x.tally = y at T
  have no : Ends Done (.Err .Malformed) { r with firm := some s } ((.error .Malformed, x) : Member.Move Unit) := by
    rw [firm_same e]; exact ⟨rfl, R.remains⟩
  cases T with
  | none => exact (spec_ok _).2 no
  | @some p y T =>
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := T
    have c : p.root.isNone = decide (y.root = none) := by rw [← t4]; cases p.root <;> simp
    have l : (Slice.len b = 64#usize) ↔ (bytes b.val).length = 64 := by simp [nums]
    simp only [core.option.Option.is_none, c, l]
    by_cases a : (bytes b.val).length = 64
    · by_cases n : y.root = none
      · simp only [a, n, if_true, decide_true, and_self, lift, bind_tc_ok, Array.to_slice_mut]
        have a' : b.val.length = 64 := by simpa using a
        step as ⟨u, hu⟩
        refine ⟨trivial, R.tally e (.some ⟨t1, t2, t3, ?_, t5, t6⟩)⟩
        simp [Array.from_slice, hu, a']
      · simpa [a, n] using no
    · simp only [a, if_false, false_and]; exact (spec_ok _).2 no

theorem close_spec (R : Acts r x) : run.firm.Run.close r ⦃ r' => Acts r' x.close ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  simp only [run.firm.Run.close, phase_eq R, phaseEq_eq, bind_tc_ok, Member.close, firm.rule.AUDIT_LABELS]
  by_cases c : x.now = .Working
  · simp only [c, decide_true, if_true]
    step as ⟨i, hi⟩
    simp only [holds_eq, state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair, if_true, alloc.vec.Vec.clear, spec_ok]
    exact R.turn e .none .nil (by simp [cap_eq]) S.logs.2.2 R.logs.2.2.2.2.2.2.1 nofun
  · simpa [c] using R

end Refine.SeedEngineFirm.Proof
