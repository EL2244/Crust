import Refine.GlazeDealer.Proof.Deal.Loops
import Refine.GlazeDealer.Proof.Deal.Pairs
import Refine.Glaze.Proof.Reader.Lists
/-! # deal_pieces -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


theorem draws_mem {α : Type} {draw : ℕ → Option (α × ℕ)} {n i p} (h : draws draw n i = some p) : ∀ x ∈ p.1, ∃ j k, draw j = some (x, k) := by
  induction n generalizing p with
  | zero => cases h; nofun
  | succ n ih =>
    obtain ⟨⟨xs, j⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, k⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro y hy
    exact (List.mem_append.1 hy).elim (ih e1 y) fun hy => ⟨j, k, List.mem_singleton.1 hy ▸ e2⟩
theorem deal_short {r} (hr : IsRow r ∨ IsListed r) {hash seed y} (e : deal r hash seed = some y) :
    y.pieces.length = r.n.val ∧ y.rho.length = 32 ∧ Short (polys r) y.pieces := by
  obtain ⟨⟨x, i⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨fit, b1, b2, -⟩ := pieces_fit hr
  refine ⟨draws_length e1, by simp [Refine.Mldsa.read], fun z hz => ?_⟩
  obtain ⟨j, k, e⟩ := draws_mem e1 z hz
  exact piece_short (t := ⟨[], 1, 0, 0, _, _, _⟩) fit b1 b2 e z (List.mem_singleton_self _)
theorem hash_le {π : Params} (h : Proved π) : π.hash_bytes.val ≤ 64 := by
  obtain ⟨L, m, h⟩ := h
  rw [h.hash]
  simp only [Argument.levels, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> decide
theorem wide (x : Usize) (h : x.val ≤ 64) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le (by simp) (by simp; omega)]

theorem pieces_runs [Ext] (hw : Words64) (hP : Publics) (hπ : ∀ π, dealer.proved π ⦃ b => b = true ↔ Proved π ⦄) {r}
    (hr : IsRow r ∨ IsListed r) (π seed) (h : Dealable r π) :
    Runs (dealer.deal_pieces r π seed) (deal r π.hash_bytes.val (bytes seed.val)) fun x y => ∃ p M, x = .Ok (p, M) ∧ y.Held r p M.val := by
  have big := hw.max
  obtain ⟨d₀, -, -, z⟩ := sized_of hr
  obtain ⟨fit, b1, b2, -⟩ := pieces_fit hr
  have n25 : r.n.val ≤ 25 := z.signers.2.2.2
  have kl := fit.2.2.2.1
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (hπ π)
  unfold dealer.deal_pieces deal
  rw [if_neg (by simp [h.1]), if_neg (by simp [h.2.1]), eb, bind_tc_ok, if_pos (hb.2 h.2.2)]
  refine Runs.step ?_; step as ⟨L, eL⟩
  refine Runs.step ?_; step as ⟨K, eK⟩
  refine Runs.step (spec_mono (variances_spec hr) ?_)
  rintro a ⟨x, y, ea, ev⟩
  refine Runs.step (spec_mono (P₀ := fun y : params.Format × Vec U8 => y.1 = r.format ∧ y.2.val.length = 9 ∧
    text y.2 = label (match r.format with | .MlDsa65 => "ML-DSA-65" | .MlDsa87 => "ML-DSA-87")) ?_ ?_)
  · cases r.format <;> simp only [Array.index_usize, dealer.NAMES, lift, bind_tc_ok, to_vec_eq] <;> simp [Array.make, to_vec_eq, text] <;> decide
  rintro ⟨f, v⟩ ⟨rfl, lv, tv⟩
  dsimp only at lv tv
  have r0 : a.index_usize 0#usize = ok x := by simp [Array.index_usize, ea]
  have r1 : a.index_usize 1#usize = ok y := by simp [Array.index_usize, ea]
  have S := samplers_spec hr a x y ea ev L K eL eK
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at ev
  have w1 := wide r.t (by rw [h.1]; omega); have w2 := wide r.n (by omega); have w3 := wide _ (hash_le h.2.2)
  simp only [r0, r1, lift, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, ct.open]
  refine Runs.step (spec_mono (form_loop hw _ _ rfl v lv (by
    simp only [Rd.make_val, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega)) ?_)
  rintro u ⟨eu, lu⟩
  have eu : text u = form r π.hash_bytes.val := by
    rw [eu, tv, form]
    simp only [Rd.make_val, ints, List.map_cons, List.map_nil, w1, w2, w3, ev, Int.toNat_natCast]
    cases r.format <;> rfl
  have nm : Named (Rust.toStr "glaze/deal") "glaze/deal" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  refine Runs.step (spec_mono (draw_new_spec nm _ (by
    simp only [to_slice_val, Rd.make_val, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    simp [lu])) fun d hd => ?_)
  have hd : Gives d (stream cshake "glaze/deal" [bytes seed.val, form r π.hash_bytes.val]) 0 := by
    simpa [parts, Array.make, ← eu, text] using hd
  refine Runs.step ?_; step with S as ⟨s, hs⟩
  refine Runs.step ?_; step as ⟨m, em⟩
  refine Runs.step ?_; step with Steer.rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 m as ⟨sum, ls, h0⟩
  rw [← h.1]
  refine Runs.bind (pieces_loop hw hs rfl b1 b2 r.t (by rw [h.1]; omega) d hd _ rfl sum (by omega) (by rw [← eL, ← eK, ← em]; exact h0)) ?_
  rintro ⟨d1, X, s1⟩ ⟨xs, i⟩ ex ⟨g1, eX, sh, l1, e1⟩
  have lx : xs.length = r.t.val := draws_length ex
  dsimp only at g1 eX sh l1 e1
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  step with key_spec d1 g1 as ⟨rho, d2, er, g2⟩
  have small : ∀ x ∈ s1.deref.val, Small 49 (ip x) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj : j < (par (setOf r.format)).l + (par (setOf r.format)).k := by simpa [l1] using hj
    refine small_iff.2 fun c hc => ?_
    have := total_le sh hj ⟨c, hc⟩
    rw [← e1 j hj, lx, h.1] at this
    simp only [deref_val, ← getElem!_pos s1.val j (by omega)]
    exact this.trans_lt (by omega)
  obtain ⟨p, ep, pf, kp, low, o3, o1, o2⟩ := spec_imp_exists ((hP hw r.format rho).1 s1.deref (by simp [l1]) small)
  rw [ep, bind_tc_ok, Nonce.wipe_rows _ 0#i64 rfl, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ r.t (Steer.clone_array _ (fun _ => rfl) _)) fun v1 ⟨e3, l3⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ r.t (vec_clone _ (Steer.clone_array _ fun _ => rfl) _)) fun v2 ⟨e4, l4⟩ => ?_
  step with pairs_loop hw r.t rfl (by rw [h.1]; omega) d2 ⟨v2⟩ g2 ⟨l4, fun a ha => by
    rw [e4, getElem!_pos _ a (by simpa using ha), List.getElem_replicate]
    refine ⟨l3, fun b hb => ?_⟩
    rw [e3, getElem!_pos _ b (by simpa using hb), List.getElem_replicate, Array.repeat_val]
    exact (by decide : bytes (List.replicate 32 0#u8) = List.replicate 32 0)⟩ as ⟨d3, P₀, g3, hT₀⟩
  step with own_loop r.t rfl d3 P₀ g3 hT₀ as ⟨P, hT⟩
  replace hT := hT.congr (g' := let f := stream cshake "glaze/deal" [bytes seed.val, form r π.hash_bytes.val]
    fun a b => if a = b then read f (i + 32 + 32 * ((couples r.t.val).length + a)) 32 else read f (i + 32 + 32 * (couples r.t.val).idxOf (min a b, max a b)) 32) fun a _ b _ => by
      dsimp only
      by_cases c : a = b
      · rw [if_pos c, if_pos c, Nat.mul_add, Nat.add_assoc (i + 32)]
      · simp only [if_neg c]
  have lX : X.val.val.length = r.t.val := by rw [← lx, ← eX, List.length_map]
  step with members_loop hw r.t (by rw [h.1]; omega) X P lX hT.1 (alloc.vec.Vec.with_capacity _ r.t) rfl as ⟨M, lM, hM⟩
  have et (A : Matrix r.format) : image A (total 0 none xs) = Fips204.add ((Fips204.matrixVectorNTT A ((Fips204.modq (.ofFn fun j =>
      ip s1.deref.val[j.val]!)).map Fips204.ntt)).map Fips204.intt) (Fips204.modq (.ofFn fun i => ip s1.deref.val[(par (setOf r.format)).l + i.val]!)) := by
    rw [image, Fips204.matrixVectorNTT_intt, deref_val,
      show (fun j : Fin (par (setOf r.format)).l => total 0 none xs j) = fun j => ip s1.val[j.val]! from funext fun j => (e1 _ (by omega)).symm,
      show (fun i : Fin (par (setOf r.format)).k => total 0 none xs ((par (setOf r.format)).l + i)) = fun i =>
        ip s1.val[(par (setOf r.format)).l + i.val]! from funext fun j => (e1 _ (by omega)).symm]
  refine ⟨p, M, rfl, ⟨pf, by rw [Deal.matrix]; dsimp only; rw [← er]; exact kp, by rw [o3, er]⟩, low, ?_, ?_⟩
  · dsimp only [Deal.matrix]
    rw [← er, et]
    exact ⟨o1, o2⟩
  · rw [← h.1]
    refine List.ext_getElem (by simp [lM, lx]) fun j h1 h2 => ?_
    have hj : j < r.t.val := by simpa [lM] using h1
    obtain ⟨m1, m2, m3, m4, m5⟩ := hM j hj _ (List.getElem?_eq_getElem (by omega))
    have ej : (X.val.val[j]!).val.map ip = xs[j] := by simp only [← eX, List.getElem_map, getElem!_pos X.val.val j (by omega)]
    rw [List.getElem_map, List.getElem_mapIdx, m1, m2, m3, m4, m5, ej]
    refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (List.ext_getElem (by rw [strs, List.length_map, (hT.2 j hj).1]; simp) fun b h3 h4 => ?_))))
    have hb : b < r.t.val := by simpa using h4
    rw [List.getElem_map, List.getElem_range]
    refine Eq.trans ?_ ((hT.2 j hj).2 b hb)
    rw [getElem!_pos (P.val.val[j]!).val b (by rw [(hT.2 j hj).1]; exact hb)]
    exact List.getElem_map ..

end Refine.Glaze.Dealer
