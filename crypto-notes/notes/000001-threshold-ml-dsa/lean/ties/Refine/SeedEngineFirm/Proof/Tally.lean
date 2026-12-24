import Refine.SeedEngineFirm.Proof.Tally.Whole
import Refine.SeedEngineFirm.Proof.Sweep
/-! # Whole values in bytes -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
namespace Whole

variable (W : Words64) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59 + 2 ^ 58)
include W ho
theorem put_k_spec (x : Slice k.K) (hx : x.val.length < cap) : firm.tally.put_k out x ⦃ r =>
    bytes r.val = bytes out.val ++ (elsK x.val).flatMap kBytes ∧ r.val.length ≤ out.val.length + 32 * x.val.length ⦄ := by
  have := Reader.usize_max W
  simp only [cap] at hx
  unfold firm.tally.put_k firm.tally.put_k_loop
  rw [elsK, List.flatMap_map]
  refine bytes_loop x out _ 32 (fun a => (kBytes_length _).le) (fun i it it' o h e l => ?_) fun it it' o e => by simp [firm.tally.put_k_loop.body, e]
  simp only [firm.tally.put_k_loop.body, e, bind_tc_ok]
  step*
theorem put_f_spec' (x : Slice fq.F) (hx : x.val.length < cap) (hr : RedF x.val) : firm.tally.put_f out x ⦃ r =>
    bytes r.val = bytes out.val ++ (elsF x.val).flatMap fBytes ∧ r.val.length ≤ out.val.length + 32 * x.val.length ⦄ := by
  simp only [cap] at hx
  unfold firm.tally.put_f firm.tally.put_f_loop
  rw [elsF, List.flatMap_map]
  refine bytes_loop x out _ 32 (fun a => (fBytes_length _).le) (fun i it it' o h e l => ?_) fun it it' o e => by simp [firm.tally.put_f_loop.body, e]
  simp only [firm.tally.put_f_loop.body, e, bind_tc_ok]
  step as ⟨y, hy⟩
  step with put_f_spec W o y (by omega) (hr _ (hy ▸ List.getElem_mem _)) as ⟨r, k⟩
  exact ⟨_, rfl, hy ▸ k⟩
theorem put_p_spec (x : Slice fp.P) (hx : x.val.length < cap) (hr : RedPs x.val) : firm.tally.put_p out x ⦃ r =>
    bytes r.val = bytes out.val ++ (elsP x.val).flatMap (fun y => pack 10 (pCoeffs y)) ∧ r.val.length ≤ out.val.length + 33 * x.val.length ⦄ := by
  simp only [cap] at hx
  unfold firm.tally.put_p firm.tally.put_p_loop
  rw [elsP, List.flatMap_map]
  refine bytes_loop x out _ 33 (fun a => by rw [Codes.pack_length, (pCoeffs_spec _).1]) (fun i it it' o h e l => ?_)
    fun it it' o e => by simp [firm.tally.put_p_loop.body, e]
  simp only [firm.tally.put_p_loop.body, e, bind_tc_ok, Std.lift]
  step as ⟨y, hy⟩
  have red := hr _ (hy ▸ List.getElem_mem h)
  step with put_values_spec W o y.to_slice 10#usize (by omega) (by simp) (by simp) (fun z hz => (red z (by simpa using hz)).trans (by decide)) as ⟨r, k⟩
  have := pCoeffs_spec (elP y)
  exact ⟨_, rfl, by rw [k, ← hy, pOf_inj this.1 (by simp) this.2.1 (nats_lt' red) this.2.2]; simp⟩
theorem put_l_spec (x : Slice lam.Lam) (n : Usize) (hx : x.val.length < cap) (h1 : 1 ≤ n.val) (hn : n.val ≤ 41) : firm.tally.put_l out x n ⦃ r =>
    bytes r.val = bytes out.val ++ (x.val.map (elL n.val)).flatMap fun y => pack n.val (coordsL n.val y) ⦄ := by
  simp only [cap] at hx
  unfold firm.tally.put_l firm.tally.put_l_loop
  rw [List.flatMap_map]
  refine spec_mono (bytes_loop x out _ 1312 (fun a => by rw [Codes.pack_length, (coordsL_spec _).1]; omega) (fun i it it' o h e l => ?_)
    fun it it' o e => by simp [firm.tally.put_l_loop.body, e]) fun _ h => h.1
  simp only [firm.tally.put_l_loop.body, e, bind_tc_ok, Std.lift]
  step as ⟨y, hy⟩
  step with put_wide_spec W o (Array.to_slice y) n (by omega) (by simp) (by omega) as ⟨r, k⟩
  refine ⟨_, rfl, ?_⟩
  rw [k, ← hy, elL, coordsL_list h1, to_slice_val, map_of_get (g := fun i => (nats y.val)[i]! % 2 ^ n.val) (n := 256) (by simp) fun _ _ => rfl]
omit ho in
theorem put_spec {m held count d v} (ho : out.val.length < 2 ^ 59) (hc : count < cap) (hh : CheckRing held) (h : IsVec m 1 held count d v) :
    firm.tally.put out d ⦃ r => bytes r.val = bytes out.val ++ wholeBytes .K v ∧ r.val.length ≤ out.val.length + 2 ^ 40 ⦄ := by
  have main : ∀ a b c, store.Data.k d = ok a → store.Data.f d = ok b → store.Data.p d = ok c → a.val.length < cap → b.val.length < cap →
      c.val.length < cap → RedF b.val → RedPs c.val → firm.tally.put out d ⦃ r => bytes r.val = bytes out.val ++ ((elsK a.val).flatMap kBytes ++
        (elsF b.val).flatMap fBytes ++ (elsP c.val).flatMap fun y => pack 10 (pCoeffs y)) ∧ r.val.length ≤ out.val.length + 2 ^ 40 ⦄ := by
    intro a b c ea eb ec la lb lc rb rc
    unfold firm.tally.put
    simp only [ea, eb, ec, bind_tc_ok]
    step with put_k_spec W out (by omega) a la as ⟨o1, h1, l1⟩
    simp only [cap] at *
    step with put_f_spec' W o1 (by omega) b lb rb as ⟨o2, h2, l2⟩
    exact spec_mono (put_p_spec W o2 (by omega) c lc rc) fun r ⟨h3, l3⟩ => ⟨by simp [h3, h2, h1], by omega⟩
  have c0 : 0 < cap := by simp [cap]
  by_cases t : v.There
  swap
  · obtain rfl : v = .none := not_not.1 t
    obtain rfl := h.none
    exact spec_mono (main _ _ _ rfl rfl rfl c0 c0 c0 nofun nofun) fun _ k => by simpa [wholeBytes, elsK, elsF, elsP] using k
  rcases hh with rfl | rfl | ⟨n, rfl, -⟩ | rfl | rfl | rfl
  · obtain ⟨a, rfl, rfl, l⟩ := h.k t
    exact spec_mono (main _ _ _ rfl rfl rfl (by simpa [l]) c0 c0 nofun nofun) fun _ k => by simpa [wholeBytes, elsF, elsP] using k
  · obtain ⟨a, rfl, rfl, l, r⟩ := h.f t
    exact spec_mono (main _ _ _ rfl rfl rfl c0 (by simpa [l]) c0 (by simpa) nofun) fun _ k => by simpa [wholeBytes, elsK, elsP] using k
  · obtain ⟨a, rfl, rfl, -⟩ := h.lam t
    exact spec_mono (main _ _ _ rfl rfl rfl c0 c0 c0 nofun nofun) fun _ k => by simpa [wholeBytes, elsK, elsF, elsP] using k
  · obtain ⟨a, rfl, rfl, -⟩ := h.six t
    exact spec_mono (main _ _ _ rfl rfl rfl c0 c0 c0 nofun nofun) fun _ k => by simpa [wholeBytes, elsK, elsF, elsP] using k
  · obtain ⟨a, rfl, rfl, l, r⟩ := h.p26 t
    exact spec_mono (main _ _ _ rfl rfl rfl c0 c0 (by simpa [l]) nofun (by simpa)) fun _ k => by simpa [wholeBytes, elsK, elsF] using k
  · obtain ⟨a, rfl, rfl, -⟩ := h.large6 t
    exact spec_mono (main _ _ _ rfl rfl rfl c0 c0 c0 nofun nofun) fun _ k => by simpa [wholeBytes, elsK, elsF, elsP] using k
end Whole
open Whole

theorem wholes_holds : Wholes := by
  refine fun W => ⟨fun t ring count d v ht hc tv h two => ?_, fun out m held ring count d v ho hc hh h => ⟨spec_mono
    (put_spec W out ho hc hh h) fun _ k => k.1, fun hl => ?_⟩, fun m z n x w l => lift_spec W z n x w l, fun m planes x count => cleared_spec W m planes x count⟩
  · unfold firm.tally.whole
    simp only [ringEq_eq, bind_tc_ok]
    have hd := (degree_of ht).1
    by_cases c1 : ring = .K
    · subst c1
      obtain ⟨a, rfl, ev, h⟩ := h.bit tv
      simp only [decide_true, if_true, store.Data.words, bind_tc_ok]
      step as ⟨e, he⟩
      step with whole_k_spec W he count a.deref hc (by rw [deref_val]; exact h) as ⟨r, hr⟩
      rw [if_pos (by simp)]
      exact ⟨rfl, by simpa [elsK] using congrArg List.length hr, hr⟩
    by_cases c2 : ring = .F
    · subst c2
      obtain ⟨a, rfl, rfl, l, h⟩ := h.residue tv
      simp only [decide_true, if_true, store.Data.residues, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
      step with whole_f_spec W count a.deref (by rw [deref_val]; exact l) (by simpa using h) as ⟨r, r1, r2, r3⟩
      rw [if_pos (by simp), deref_val] at *
      simp only [wholeOf, Vec.qs, List.map_map, show ∀ l : List U32, Red l → l.map (ZMod.val ∘ res) = nats l from fun l k =>
        List.map_congr_left fun y hy => ZMod.val_cast_of_lt (k y hy), h, ← r3]
      exact ⟨rfl, r1, r2, rfl⟩
    by_cases c3 : ring = .P26
    · subst c3
      obtain ⟨a, rfl, rfl, l, h⟩ := h.ten tv
      simp only [decide_true, if_true, store.Data.residues, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
      step with fp.elements_spec a.deref (by simpa using h) as ⟨r, r1, r2⟩
      rw [deref_val, l, show (wordsFor (degreeOf t) .P26 count.val).2 / 26 = count.val by simp [wordsFor]] at r2
      rw [if_pos (by simp)]
      simp only [wholeOf, Vec.ss, List.map_map, show ∀ l : List U32, RedS l → l.map (ZMod.val ∘ resS) = nats l from fun l k =>
        List.map_congr_left fun y hy => ZMod.val_cast_of_lt (k y hy), h]
      exact ⟨rfl, by simpa [elsP, pList] using congrArg List.length r2, r1, r2⟩
    simp only [c1, c2, c3, decide_false, Bool.false_eq_true, if_false]
    cases ring <;> try simp_all
    rename_i n
    obtain ⟨a, k, rfl, rfl, -, l, -⟩ := h.z tv
    obtain rfl := two _ _ rfl
    simp only [store.Data.wide, bind_tc_ok]
    step as ⟨e, he⟩
    refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun y hy => ?_
    replace hy : y.val = a.val := by rw [← deref_val a, hy]; rfl
    refine spec_mono ((packs_holds W).1 e _ count y (256 / degreeOf t) he (Nat.div_le_self ..) (by simp [cap] at hc; omega)
      (by rw [hy, l, Nat.mul_comm count.val]; rfl)) fun r hr => ?_
    simpa [wholeOf, widened, wordsFor, hy, Nat.mul_comm count.val] using hr
  · unfold firm.tally.put_in
    step with put_spec W out ho hc hh h as ⟨o, h1, l1⟩
    cases ring
    case L n =>
      obtain ⟨n1, n2, k⟩ := hl n rfl
      have main : ∀ a, store.Data.l d = ok a → a.val.length < cap → (do
          let s ← store.Data.l d; let i ← program.Ring.bytes (.L n) 1#usize; let i1 ← i / 32#usize; firm.tally.put_l o s i1) ⦃ r =>
          bytes r.val = bytes o.val ++ (a.val.map (elL n.val)).flatMap fun y => pack n.val (coordsL n.val y) ⦄ := fun a e l => by
        rw [e, bind_tc_ok]
        step with ringBytes_spec W (.L n) 1#usize (.inr (.inl (.inl ⟨n, .inr rfl, n1, n2⟩))) (by simp) as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        obtain rfl : i1 = n := by simp only [ringBytes] at hi; scalar_tac
        exact put_l_spec W o (by omega) a _ l n1 n2
      have c0 : 0 < cap := by simp [cap]
      by_cases t : v.There
      swap
      · obtain rfl : v = .none := not_not.1 t
        obtain rfl := h.none
        exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes, Vec.ls] using hr
      rcases hh with rfl | rfl | ⟨b, rfl, -⟩ | rfl | rfl | rfl
      · obtain ⟨a, rfl, rfl, -⟩ := h.k t; exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes] using hr
      · obtain ⟨a, rfl, rfl, -⟩ := h.f t; exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes] using hr
      · obtain ⟨a, rfl, rfl, -, l, -⟩ := h.lam t
        refine spec_mono (main _ rfl (by simpa [l])) fun r hr => ?_
        rw [hr, h1]
        simp only [wholeBytes, List.append_nil, Vec.ls, deref_val, List.map_map]
        refine congrArg (fun l => _ ++ List.flatMap _ l) (List.map_congr_left fun y _ => by rw [Function.comp, ← down_eq (k _ _ rfl), elL, elL, along_map, down_gen])
      · obtain ⟨a, rfl, rfl, -⟩ := h.six t; exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes, Vec.ls] using hr
      · obtain ⟨a, rfl, rfl, -⟩ := h.p26 t; exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes] using hr
      · obtain ⟨a, rfl, rfl, -⟩ := h.large6 t; exact spec_mono (main _ rfl c0) fun r hr => by simpa [h1, wholeBytes, Vec.ls] using hr
    all_goals exact (spec_ok _).2 (by rw [h1]; try (cases v <;> rfl))

end Refine.SeedEngineFirm.Proof
