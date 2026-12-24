import Refine.GlazeJoined.Proof.Keys.Entries
import Refine.Glaze.Proof.KeyCheck.OfKey
import Refine.Glaze.Witness.World
import Refine.Glaze.Proof.Nonce
/-! # The deal at N = T -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff Runs Flow draws stream key_spec)
open Fips204 (real)
open glaze.dealer (Member)
open List (Forall₂)
variable {r : rows.Row}
attribute [local irreducible] Glaze.Runs

theorem of_key_spec (hw : Words64) (f rho) (s : Slice Ints) : let P := par (setOf f); let A := Mldsa.matrixOf P real Mldsa.used (bytes rho.val)
    s.length = P.l + P.k → (∀ x ∈ s.val, Small 49 (ip x)) → let t := image A fun j => ip s.val[j]!
    glaze.fips.Public.of_key f rho s ⦃ p => p.format = f ∧ KeyIs f p A ∧ Glaze.Dealer.Low f p ∧ p.rho = rho ∧
      text p.pk = Fips204.pkEncode P (bytes rho.val) (t.map (·.map fun x => (Fips204.power2Round x).1)) ∧
      p.t0.val.map ip = (t.map (·.map fun x => (Fips204.power2Round x).2)).toList ⦄ := by
  intro P A ls hs
  simp only [image, ← Fips204.matrixVectorNTT_intt]
  refine spec_mono (Glaze.KeyCheck.ofKey hw f rho s ls.ge hs) fun p ⟨e1, e2, e3, _, e5, e6⟩ => ⟨e1, ?_, ⟨?_, fun x hx v hv => ?_⟩, e5.2, e2, e3⟩
  · obtain ⟨a, ea, -⟩ := spec_imp_exists Glaze.tabled.1
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (l := a.val) (by simp)
    obtain ⟨g, -⟩ := Glaze.Witness.world r (.inl ⟨a, ea, hr⟩) Glaze.Argument.level192 (by simp [Glaze.Argument.levels])
    have k := e6 { g with «public» := p, row := { g.row with format := f }, centre := none } rfl rfl nofun
    exact ⟨k.pk, k.matrix, k.t1, k.tr, k.rho⟩
  · have := congrArg List.length e3
    simp only [List.length_map, Vector.length_toList] at this
    exact this.ge
  · have m := e3 ▸ List.mem_map_of_mem (f := ip) hx
    obtain ⟨w, -, e⟩ := Vector.mem_map.1 (Vector.mem_toList_iff.1 m)
    obtain ⟨a, -, rfl⟩ := Vector.mem_map.1 (e ▸ hv)
    have := Fips204.power2Round_spec a
    rw [abs_le]; constructor <;> omega
theorem whole_row (hr : IsRow r) (h : r.core.t = r.core.n) : r.core.format = .MlDsa87 ∧ ints r.core.widths.val = [1000, 663] := by
  have all : ∀ x ∈ allRows, x.1[4]! = x.1[5]! → x.1[1]! = 87 ∧ x.1[2]! = 1000 ∧ x.1[3]! = 663 := by decide +kernel
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  have := all _ hr.1
  simp only [columns, w, h, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, true_imp_iff] at this
  exact ⟨by cases c : r.core.format <;> simp_all [Glaze.Centred.formatOf], by rw [w, this.2.1, this.2.2]⟩
/-- The variances of a piece at these rows. -/
abbrev piece : Glaze.Nonce.Rest := ⟨[], 1, 0, 0, (1000 ^ 2, 10 ^ 6), (663 ^ 2, 10 ^ 6), (663 ^ 2, 10 ^ 6)⟩
theorem sampler_spec (w : ints r.core.widths.val = [1000, 663]) (L K : Usize) (eL : L.val = 7) (eK : K.val = 8) {β : Type} (k : glaze.nonce.Samplers → Result β) (y) (Q)
    (h : ∀ s, Glaze.Nonce.Ready s 7 8 piece → Runs (k s) y Q) : Runs (β := Deal) (do
      let a ← glaze.dealer.piece_variances r.core; let s ← glaze.nonce.Samplers.with_variances a L K; k s) y Q := by
  obtain ⟨x, z, ea⟩ := List.length_eq_two.1 (show r.core.widths.val.length = 2 by simp)
  simp only [ea, ints, List.map_cons, List.map_nil, List.cons.injEq, and_true] at w
  have r0 : r.core.widths.index_usize 0#usize = ok x := by simp [Array.index_usize, ea]
  have r1 : r.core.widths.index_usize 1#usize = ok z := by simp [Array.index_usize, ea]
  unfold glaze.dealer.piece_variances glaze.nonce.Samplers.with_variances
  rw [Glaze.Dealer.i64s_eq, bind_assoc, bind_tc_ok, if_neg (by
    rw [decide_eq_true_iff]; intro e; rw [e] at ea; simp [glaze.params.WIDTHS_65] at ea; rw [← ea.1] at w; simp at w)]
  simp only [r0, r1, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step as ⟨a, e1⟩
  refine Runs.step ?_; step as ⟨b, e2⟩
  have cast (v : I64) (n : ℕ) (hv : v.val = n) (hn : n < 2 ^ 30) : (IScalar.hcast .U64 v).val = n := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega), hv]; simp
  have c1 := cast a (1000 ^ 2) (by rw [e1, w.1]; rfl) (by norm_num); have c3 := cast b (663 ^ 2) (by rw [e2, w.2]; rfl) (by norm_num)
  have c2 := cast 1000000#i64 (10 ^ 6) rfl (by norm_num)
  have s0 : (Array.make 2#usize [(a, 1000000#i64), (b, 1000000#i64)]).index_usize 0#usize = ok (a, 1000000#i64) := by simp [Array.index_usize, Array.make]
  have s1 : (Array.make 2#usize [(a, 1000000#i64), (b, 1000000#i64)]).index_usize 1#usize = ok (b, 1000000#i64) := by simp [Array.index_usize, Array.make]
  simp only [s0, s1, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_
  step with Gauss.new_spec (IScalar.hcast .U64 a, IScalar.hcast .U64 1000000#i64) (IScalar.hcast .U64 b, IScalar.hcast .U64 1000000#i64) L K
    (by rw [eL, eK]; dsimp only; rw [c1, c2, c3]; decide +kernel) as ⟨sh, es⟩
  step with Glaze.rounder_new_spec as ⟨u, eu⟩
  rw [eL, eK, c1, c2, c3] at es
  exact h _ ⟨es, eu, by rw [if_pos rfl], eL, eK⟩

def total (x : List (List R)) (j : ℕ) : R := .ofFn fun c => (x.map fun y => (y[j]!)[c]).sum
/-- Each piece has 15 polynomials with entries of at most 2^12. -/
def Brief (x : List (List R)) : Prop := ∀ y ∈ x, y.length = 15 ∧ ∀ j < 15, ∀ c : Fin 256, |(y[j]!)[c]| ≤ 2 ^ 12
theorem total_get (x : List (List R)) (j : ℕ) (c : Fin 256) : (total x j)[c] = (x.map fun y => (y[j]!)[c]).sum := Vector.getElem_ofFn c.isLt
theorem total_le {x} (h : Brief x) {j} (hj : j < 15) (c : Fin 256) : |(total x j)[c]| ≤ x.length * 2 ^ 12 := by
  rw [total_get]
  induction x with
  | nil => simp
  | cons y x ih =>
    have := abs_le.1 (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    have := abs_le.1 ((h y (List.mem_cons_self ..)).2 j hj c)
    rw [List.map_cons, List.sum_cons, List.length_cons, abs_le]
    push_cast
    omega
theorem add_spec (n : Usize) (hn : n.val = 15) (s : Sum) (p : Vec Ints) (ls : s.val.val.length = 15) (lp : p.val.length = 15)
    (h : ∀ j < 15, ∀ i < 256, |((s.val.val[j]!).val[i]!).val + ((p.val[j]!).val[i]!).val| < 2 ^ 62) : keys.pieces_loop0_loop0 ⟨0#usize, n⟩ s p ⦃ y =>
      y.val.val.length = 15 ∧ ∀ j < 15, ∀ i < 256, ((y.val.val[j]!).val[i]!).val = ((s.val.val[j]!).val[i]!).val + ((p.val[j]!).val[i]!).val ⦄ := by
  have hN := N_val
  let I (j i : ℕ) (y : Sum) : Prop := y.val.val.length = 15 ∧ ∀ a < 15, ∀ b < 256, ((y.val.val[a]!).val[b]!).val =
    ((s.val.val[a]!).val[b]!).val + if 256 * a + b < 256 * j + i then ((p.val[a]!).val[b]!).val else 0
  unfold keys.pieces_loop0_loop0
  refine index_loop _ (I · 0) _ _ _ _ (by simp) ⟨ls, by simp⟩ ?_ ?_
  · intro j it it' y hj e g
    rw [hn] at hj
    simp only [keys.pieces_loop0_loop0.body, e, bind_tc_ok]
    unfold keys.pieces_loop0_loop0_loop0
    refine spec_bind (index_loop _ (I j) (I (j + 1) 0) _ _ _ (by simp) g ?_ ?_) fun y g => (spec_ok _).2 ⟨_, rfl, g⟩
    · rintro i it it' y hi e ⟨g1, g2⟩
      rw [hN] at hi
      simp only [keys.pieces_loop0_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with Glaze.Comb.vec_read p j (by omega) as ⟨a, ea⟩
      step with read_spec a i hi as ⟨x, ex⟩
      have jy : j.val < y.val.val.length := by omega
      step as ⟨a1, back, e1, eb⟩
      subst eb
      step with read_spec a1 i hi as ⟨z, ez⟩
      rw [← getElem!_pos y.val.val j.val jy] at e1
      have := g2 j hj i hi
      rw [if_neg (lt_irrefl _), add_zero, ← e1, ← ez] at this
      have b := h j hj i hi
      rw [← this, ← ea, ← ex, abs_lt] at b
      step as ⟨w, ew⟩
      step as ⟨a2, e2⟩
      refine ⟨_, rfl, by simpa using g1, fun u hu v hv => ?_⟩
      dsimp only
      rw [Fast.vec_set_get _ _ _ jy]
      by_cases d1 : u = j.val
      · rw [if_pos d1, e2, set_get a1 i w v hi]
        by_cases d2 : v = i.val
        · rw [if_pos d2, if_pos (by omega), ew, this, d1, d2, ex, ea]
        · rw [if_neg d2, e1, ← d1, g2 u hu v hv]; exact congrArg _ (if_congr (by omega) rfl rfl)
      · rw [if_neg d1, g2 u hu v hv]; exact congrArg _ (if_congr (by omega) rfl rfl)
    · rintro it it' y e ⟨g1, g2⟩
      simp only [keys.pieces_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, fun u hu v hv => (g2 u hu v hv).trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
  · rintro it it' y e ⟨g1, g2⟩
    simp only [keys.pieces_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun u hu v hv => (g2 u hu v hv).trans (by rw [if_pos (by omega)])⟩
theorem pieces_loop (hw : Words64) {s} (hs : Glaze.Nonce.Ready s 7 8 piece) (n L K : Usize) (hn : n.val ≤ 25) (hL : L.val = 7 ∧ K.val = 8) {f} (d) (hd : Gives d f 0)
    (x : zeroize.Zeroizing (Vec (Vec Ints))) (hx : x.val.val = []) (sum : Vec Ints) (ls : sum.val.length = 15) (h0 : ∀ j < 15, ∀ c < 256, (sum.val[j]!).val[c]! = 0#i64) :
    Runs (keys.pieces_loop0 ⟨0#usize, n⟩ L K d s x ⟨sum⟩) (draws (Glaze.Nonce.draw₂ 7 8 piece f) n.val 0) fun r y =>
      Gives r.1 f y.2 ∧ r.2.1.val.val.map (·.val.map ip) = y.1 ∧ Brief y.1 ∧ r.2.2.val.val.length = 15 ∧ ∀ j < 15, ip r.2.2.val.val[j]! = total y.1 j := by
  have big := hw.max
  have one (i) : Glaze.Nonce.draw 7 8 piece f i = Glaze.Nonce.draw₂ 7 8 piece f i := by
    unfold Glaze.Nonce.draw
    cases Glaze.Nonce.draw₂ 7 8 piece f i <;> simp
  unfold keys.pieces_loop0
  refine Runs.draws_loop _ _ (fun y i (r : glaze.draw.Draw × zeroize.Zeroizing (Vec (Vec Ints)) × Sum) => Gives r.1 f i ∧
    r.2.1.val.val.map (·.val.map ip) = y ∧ Brief y ∧ r.2.2.val.val.length = 15 ∧ ∀ j < 15, ip r.2.2.val.val[j]! = total y j)
    _ n _ 0 ⟨hd, by simp [hx], nofun, ls, fun j hj => Glaze.ip_ext fun c hc => by rw [h0 j hj c hc]; simp [total]⟩ ?_ ?_
  · rintro i it it' ⟨d, x, sum⟩ y j hi e ly ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h4 h5
    simp only [keys.pieces_loop0.body, e, bind_tc_ok]
    rw [← bind_pure (Glaze.Nonce.draw₂ 7 8 piece f j), ← one]
    refine Runs.bind (Glaze.Nonce.draw_runs hw hs d h1) ?_
    rintro ⟨p, d1⟩ ⟨z, j1⟩ ez ⟨e1, g1⟩
    obtain ⟨a, b⟩ := Glaze.Nonce.draw₂_mem hs.shape.fits (one j ▸ ez)
    have sz : z.length = 15 ∧ ∀ j < 15, ∀ c : Fin 256, |(z[j]!)[c]| ≤ 2 ^ 12 :=
      ⟨a, fun j hj c => (b j hj _ (Vector.getElem_mem c.isLt)).trans (by split_ifs <;> decide +kernel)⟩
    dsimp only at e1 g1
    subst e1
    have lp : p.val.length = 15 := by simpa using sz.1
    have at' (j) (hj : j < 15) : (p.val.map ip)[j]! = ip p.val[j]! := Glaze.Nonce.map_ip _ _ (by omega)
    refine Runs.some ?_
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨m, em⟩
    step with add_spec m (by omega) sum p h4 lp (fun j hj c hc => by
      have a := abs_le.1 (total_le h3 hj ⟨c, hc⟩)
      have b := abs_le.1 (sz.2 j hj ⟨c, hc⟩)
      rw [at' j hj, Fin.getElem_fin, ip_get] at b
      rw [← h5 j hj, Fin.getElem_fin, ip_get] at a
      rw [abs_lt]; dsimp only at a b; omega) as ⟨u, lu, eu⟩
    have lx : x.val.val.length = i.val := by rw [← ly, ← h2, List.length_map]
    step as ⟨w, ew⟩
    refine ⟨_, rfl, g1, by simp [ew, h2], fun z hz => (List.mem_append.1 hz).elim (h3 z) fun hz => List.mem_singleton.1 hz ▸ sz, lu, fun j hj => Vector.ext fun c hc => ?_⟩
    have t1 := total_get y j ⟨c, hc⟩
    have t2 := total_get (y ++ [p.val.map ip]) j ⟨c, hc⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, at' j hj, ← t1, ← h5 j hj] at t2
    simp only [Fin.getElem_fin, ip_get] at t2
    rw [ip_get, eu j hj c hc, t2]
  · rintro it it' ⟨d, x, sum⟩ y j e - h
    simp only [keys.pieces_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.GlazeJoined.Held
