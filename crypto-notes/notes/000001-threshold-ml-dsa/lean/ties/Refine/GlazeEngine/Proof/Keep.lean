import Refine.GlazeEngine.Proof.Place
import Refine.GlazeEngine.Proof.Table
import Refine.MoulinUnaided.Proof.Program.Waits
/-! # The coins that a party keeps -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

/-- The word of Glaze's field holds v. -/
def Moved (a : glaze_proof.field.Fp) (v : Fp) : Prop := Glaze.Canon a ∧ Glaze.fp a = v
theorem all_of {α : Type} [Inhabited α] {l : List α} {n} (hn : l.length = n) {P : α → Prop} (h : ∀ i < n, P l[i]!) : ∀ a ∈ l, P a := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := h i (hn ▸ hi); rwa [getElem!_pos l i hi] at this
/-- A coin from its 23 values. -/
theorem coin_eq {c : glaze.session.Coin} {y : List Fp} {k : ℕ} (e : Moved c.e (y.getD (23 * k) 0))
    (mu : ∀ j < 4, Moved c.mu.val[j]! (y.getD (23 * k + (1 + j)) 0)) (key : ∀ l < 3, Moved c.key.val[l]! (y.getD (23 * k + (5 + l)) 0))
    (macs : ∀ v < 5, ∀ l < 3, Moved c.macs.val[v]!.val[l]! (y.getD (23 * k + (8 + 3 * v + l)) 0)) :
    Glaze.coinOf c = Glaze.Play.coin (coinAt y k) ∧ Glaze.CoinWords c := by
  have back (z : Fp) : Glaze.Play.field (z.val : Glaze.Game.Score) = z := by rw [map_natCast, ZMod.natCast_zmod_val]
  have at' {n : Usize} (a : Std.Array glaze_proof.field.Fp n) {i} (hi : i < n.val) : (a.val.map Glaze.fp)[i]! = Glaze.fp a.val[i]! := by
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos a.val i (by simpa using hi), List.getElem_map]
  have three {a : Std.Array glaze_proof.field.Fp 3#usize} {b} (h : ∀ l < 3, Moved a.val[l]! (y.getD (23 * k + (b + l)) 0)) :
      Glaze.threeOf a = Glaze.Play.ext fun l => (y.getD (23 * k + (b + l)) 0).val :=
    congrArg Moulin.coords.symm (funext fun l => by rw [back, at' a l.2, (h l l.2).2])
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [Glaze.coinOf, Glaze.Play.coin, coinAt, Glaze.Coin.mk.injEq, back]
    refine ⟨e.2, funext fun j => ?_, three key, funext fun j => j.cases (three (macs 0 (by decide))) fun j => ?_⟩
    · exact (at' c.mu j.2).trans ((mu j j.2).2.trans (back _).symm)
    · rw [Fin.cons_succ, show 11 + 3 * j.val = 8 + 3 * j.succ.val by rw [Fin.val_succ]; omega]
      exact three (macs _ j.succ.2)
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hw
    rcases hw with rfl | (h | h) | ⟨a, ha, h⟩
    exacts [e.1, all_of (n := 4) (by simp) (fun i hi => (mu i hi).1) w h, all_of (n := 3) (by simp) (fun i hi => (key i hi).1) w h,
      all_of (n := 5) (P := fun a => ∀ w ∈ a.val, Glaze.Canon w) (by simp)
        (fun v hv => all_of (n := 3) (by simp) fun i hi => (macs v hv i hi).1) a ha w h]
/-- The values under one mask lie in a row. -/
theorem told_at {r : Request} (h : Fits r) {s m k} (hm : Masks r.n s m) (hk : k < r.A) (V) :
    told r V (m, k) = V (number r (m, 0) + k) ∧ number r (m, 0) + k < (shownSlots r).length + (order r).length := by
  obtain ⟨a, b, e⟩ := List.append_of_mem hm.2
  have hp : (before r s ++ a.flatMap (line r)) ++ line r m <+: order r := by
    refine .trans ?_ (before_prefix (s := s + 1) (by rw [last_succ h]; exact hm.1))
    rw [before_succ, round_eq, e, List.flatMap_append, List.flatMap_cons, ← List.append_assoc, ← List.append_assoc]
    exact List.prefix_append ..
  have := hp.length_le
  rw [List.length_append, line_length] at this
  rw [(line_at (V := V) h hp h.1).1, (line_at h hp hk).2.1]
  exact ⟨by rw [Nat.add_zero], by omega⟩
variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p : program.Program} {g : gates.Gates} {s c : ℕ}
variable (hs : last r < s) (st : St r R p (order r) (order r).length c) (idle : p.waiting.val = []) (inv : Inv r R p s g)
include st in
theorem cell_spec {a : Usize} (ha : a.val < oneOf r) {β} {f : U64 → Result β} {Q} (h : ∀ x, Word x (R.σ a.val) → f x ⦃ Q ⦄) :
    (do let w ← program.Wire.slot a; let x ← p.share w; f x) ⦃ Q ⦄ := by
  have := (st.good.den_base le_rfl).2.2; have := st.good.wires_lt; have one := st.one
  refine spec_bind (slot_spec (by omega)) fun w hw => ?_
  have b := st.good.den_base (w := w.val) (by omega)
  exact spec_bind (share_spec st.good ⟨b.2.2, b.1⟩ b.2.1) fun x hx => h x (hw ▸ hx)
include st in
theorem told_spec (F : Fits r) {m t} (hm : Masks r.n t m) {a k : Usize} (ha : a.val = number r (m, 0)) (hk : k.val < r.A) :
    a + k ⦃ i => p.opened i ⦃ x => Word x (told r R.vals (m, k.val)) ⦄ ⦄ := by
  obtain ⟨e, lt⟩ := told_at F hm hk R.vals
  have := st.count; have := st.good.count_lt; have := usize_big
  refine spec_mono (Usize.add_spec (by omega)) fun i hi => ?_
  exact spec_mono (opened_spec st.good.toFormed (by rw [st.heard]; omega)) fun x hx => by rwa [e, ← ha, ← hi]
omit X in
theorem addr_one (F : Fits r) {k x} (hk : k < r.A) (hx : x.Used r.n) : addr r k x < oneOf r := by
  have := addr_lt F hk hx; unfold oneOf; omega
include hs st idle inv
theorem mac_spec {k v l : Usize} (hk : k.val < r.A) (hv : v.val < 5) (hl : l.val < 3) :
    g.mac p k v l ⦃ x => Word x (val r ((wires r R.vals k.val).mac v.val l.val) R.σ) ⦄ := by
  have P := inv.core.placed; have F := P.fits
  have pr := paired_key (n := r.n) hv hl
  obtain ⟨j, hj, e⟩ := joined F pr _ hk
  unfold gates.Gates.mac
  refine spec_bind (mask_spec P hk hv) ?_
  rintro ⟨m, _⟩ ⟨hm, rfl⟩
  refine spec_bind (key_spec P hk _ hl) fun i hi => ?_
  dsimp only at hm hj e
  refine spec_bind (product_spec st.layout (p := j) (by rwa [hi, hm])) fun q hq => ?_
  rw [hi, ← e] at hq
  refine cell_spec st (hq ▸ (product_at F hk pr).2 ▸ place_lt (product_at F hk pr).1) fun x hx => ?_
  refine spec_bind (Pₘ := fun y => Word y (if 3 ≤ v.val then told r R.vals (key true l.val, k.val) else 0)) ?_ fun y hy => ?_
  · split
    · obtain ⟨o, ho, eo⟩ := inv.links (by omega) _ hl
      step as ⟨o', ho'⟩
      obtain rfl : o' = o := by rw [ho']; exact (List.getElem?_eq_some_iff.1 ho).2
      rw [if_pos (of_decide_eq_true ‹_›)]
      exact spec_bind (told_spec st F (t := 0) (m := key true l.val) (by simpa) eo hk) fun _ h => h
    · exact (spec_ok _).2 (by rw [if_neg fun c => ‹¬ decide _ = true› (decide_eq_true c)]; exact fp_zero)
  refine cell_spec st (hm ▸ addr_one F hk pr.2.1) fun z hz => spec_bind (fp_mul hy hz) fun u hu => spec_mono (fp_add hx hu) fun _ h => ?_
  rw [Wires.mac, map_add, map_smul, val_xx F hk pr, val_x F hk pr.2.1]
  rwa [hq, hm] at h
theorem coin_spec {k : Usize} (hk : k.val < r.A) {y : List Fp}
    (hy : ∀ v < 23, y.getD (23 * k.val + v) 0 = val r ((wires r R.vals k.val).output r.n r.far v) R.σ) :
    g.coin p k ⦃ x => Glaze.coinOf x = Glaze.Play.coin (coinAt y k.val) ∧ Glaze.CoinWords x ⦄ := by
  have P := inv.core.placed; have F := P.fits
  let out (v : ℕ) := y.getD (23 * k.val + v) 0
  have set {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) (j : ℕ) (hi : i.val < n.val) :
      (a.set i x).val[j]! = if i.val = j then x else a.val[j]! := by
    rw [Std.Array.set_val_eq, get_set]; exact if_congr (and_iff_left (by simpa using hi)) rfl rfl
  unfold gates.Gates.coin
  refine spec_bind (Glaze.new_spec _) fun _ _ => spec_bind (Glaze.new_spec _) fun _ _ => ?_
  refine spec_bind (told_spec st F (t := last r) (m := mask 0) (by simp [last]) (inv.tie hs).2 hk) fun _ h => spec_bind h fun tie ht => ?_
  refine spec_bind (Pₘ := fun z => (∀ l < 3, Moved z.1.val[l]! (out (5 + l))) ∧ ∀ v < 5, ∀ l < 3, Moved z.2.val[v]!.val[l]! (out (8 + 3 * v + l))) ?_ ?_
  · unfold gates.Gates.coin_loop0
    refine index_loop _ (fun n (z : Std.Array _ 3#usize × Std.Array (Std.Array _ 3#usize) 5#usize) => (∀ l < n, Moved z.1.val[l]! (out (5 + l))) ∧
      ∀ v < 5, ∀ l < n, Moved z.2.val[v]!.val[l]! (out (8 + 3 * v + l))) _ _ _ _ (by simp) ⟨nofun, fun _ _ => nofun⟩ ?_ ?_
    · rintro l it it' ⟨keys, macs⟩ hl e ⟨h1, h2⟩
      have hl : l.val < 3 := by simpa using hl
      have u : (key false l.val).Used r.n := hl
      simp only [gates.Gates.coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (key_spec P hk false hl) fun i hi => cell_spec st (hi ▸ addr_one F hk u) fun d hd => ?_
      rw [hi] at hd
      refine spec_bind (moved_spec hd) fun f hf => ?_
      step as ⟨keys', ek⟩
      refine spec_bind (mac_spec hs st idle inv hk (v := 0#usize) (by simp) hl) fun a ha => spec_bind (fp_mul ht hd) fun b hb =>
        spec_bind (fp_add ha hb) fun _ hc => spec_bind (moved_spec hc) fun f' hf' => ?_
      step as ⟨row, back, er, eb⟩
      step as ⟨row', er'⟩
      refine spec_bind (Pₘ := fun z => ∀ v < 5, ∀ i < l.val + 1, Moved z.val[v]!.val[i]! (out (8 + 3 * v + i))) ?_ fun z hz =>
        (spec_ok _).2 ⟨_, rfl, fun i hi => ?_, hz⟩
      · have put {macs : Std.Array (Std.Array _ 3#usize) 5#usize} {v : Usize} (hv : v.val < 5) {x} (hx : Moved x (out (8 + 3 * v.val + l.val)))
            (h : (∀ u < 5, ∀ i < l.val, Moved macs.val[u]!.val[i]! (out (8 + 3 * u + i))) ∧
              ∀ u < v.val, Moved macs.val[u]!.val[l.val]! (out (8 + 3 * u + l.val))) : let z := macs.set v (macs.val[v.val]!.set l x)
            (∀ u < 5, ∀ i < l.val, Moved z.val[u]!.val[i]! (out (8 + 3 * u + i))) ∧
              ∀ u < v.val + 1, Moved z.val[u]!.val[l.val]! (out (8 + 3 * u + l.val)) := by
          refine ⟨fun u hu i hi => ?_, fun u hu => ?_⟩ <;> rw [set _ _ _ _ hv] <;> split_ifs with c
          · rw [set _ _ _ _ hl, if_neg (by omega), c]; exact h.1 u hu i hi
          · exact h.1 u hu i hi
          · rw [set _ _ _ _ hl, if_pos rfl, ← c]; exact hx
          · exact h.2 u (by omega)
        unfold gates.Gates.coin_loop0_loop0
        have five : place.ROW.val = 5 := by unfold place.ROW; rfl
        refine index_loop _ (fun n (z : Std.Array (Std.Array _ 3#usize) 5#usize) => 1 ≤ n ∧
          (∀ u < 5, ∀ i < l.val, Moved z.val[u]!.val[i]! (out (8 + 3 * u + i))) ∧ ∀ u < n, Moved z.val[u]!.val[l.val]! (out (8 + 3 * u + l.val)))
          _ _ _ _ (by simp [five]) (.intro le_rfl ?a) ?b ?c
        case a =>
          rw [eb, er', er, ← getElem!_pos macs.val]
          refine put (v := 0#usize) (by simp) (hf'.imp_right fun e => e.trans ?_) ⟨h2, nofun⟩
          have o : (wires r R.vals k.val).output r.n r.far (8 + 3 * 0 + l.val) =
              (wires r R.vals k.val).mac 0 l.val + told r R.vals (mask 0, k.val) • (wires r R.vals k.val).x (key false l.val) := by
            obtain e | e | e : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
            all_goals rw [e]; rfl
          exact .symm ((hy (8 + 3 * 0 + l.val) (by omega)).trans (by rw [o, map_add, map_smul, val_x F hk u]; rfl))
        · rintro v it it' z hv e ⟨h0, h⟩
          rw [five] at hv
          simp only [gates.Gates.coin_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          refine spec_bind (mac_spec hs st idle inv hk hv hl) fun a ha => spec_bind (moved_spec ha) fun f hf => ?_
          step as ⟨row, back, er, eb⟩
          step as ⟨row', er'⟩
          refine ⟨_, rfl, by omega, ?_⟩
          rw [eb, er', er, ← getElem!_pos z.val]
          refine put hv (hf.imp_right fun e => e.trans (.symm ((hy _ (by omega)).trans ?_))) h
          rw [Wires.output, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_smul, add_zero,
            show (8 + 3 * v.val + l.val - 8) / 3 = v.val by omega, show (8 + 3 * v.val + l.val - 8) % 3 = l.val by omega]
        · rintro it it' z e ⟨-, h, h'⟩
          simp only [gates.Gates.coin_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, fun u hu i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h u hu i) fun c => c ▸ h' u (five ▸ hu)⟩
      · rw [ek, set _ _ _ _ hl]
        split_ifs with c
        · refine c ▸ hf.imp_right fun e => e.trans (.symm ((hy _ (by omega)).trans ?_))
          rw [Wires.output, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, val_x F hk u]; rfl
        · exact h1 i (by omega)
    · rintro it it' ⟨keys, macs⟩ e h
      simp only [gates.Gates.coin_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨keys, macs⟩ ⟨hkey, hmac⟩
  refine spec_bind (Glaze.new_spec _) fun _ _ => spec_bind (Pₘ := fun z => ∀ j < 4, Moved z.val[j]! (out (1 + j))) ?_ fun mu hmu => ?_
  · unfold gates.Gates.coin_loop1
    refine index_loop _ (fun n (z : Std.Array _ 4#usize) => ∀ j < n, Moved z.val[j]! (out (1 + j))) _ _ _ _ (by simp) nofun ?_ ?_
    · intro j it it' z hj e h
      have hj : j.val < 4 := by simpa using hj
      simp only [gates.Gates.coin_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      have u : (mask i.val).Used r.n := show i.val < 5 by omega
      refine spec_bind (mask_spec P hk u) ?_
      rintro ⟨m, _⟩ ⟨hm, -⟩
      refine cell_spec st (hm ▸ addr_one F hk u) fun d hd => spec_bind (moved_spec hd) fun f hf => ?_
      step as ⟨z', ez⟩
      refine ⟨_, rfl, fun t ht => ?_⟩
      rw [ez, set _ _ _ _ hj]
      split_ifs with c
      · refine c ▸ hf.imp_right fun e => e.trans (.symm ((hy _ (by omega)).trans ?_))
        rw [Wires.output, if_neg (by omega), if_pos (by omega), Nat.add_comm, ← hi, val_x F hk u, ← hm]; rfl
      · exact h t (by omega)
    · intro it it' z e h
      simp only [gates.Gates.coin_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have E := (inv.tie hs).1
  refine spec_bind (at_spec st.good.toFormed E.valid (E.len ▸ hk)) fun w hw => ?_
  refine spec_bind (share_spec st.good ⟨hw.2, hw.1 ▸ E.den _ hk⟩ (rdy_of_none idle _)) fun x hx => spec_bind (moved_spec hx) fun e he => ?_
  exact (spec_ok _).2 (coin_eq (he.imp_right fun e => e.trans (hy 0 (by decide)).symm) hmu hkey hmac)
theorem keep_spec :
    gates.Gates.keep g p ⦃ y => CoinsAre y.val r.A
      (coinAt ((List.range (23 * r.A)).map fun i => val r ((wires r R.vals (i / 23)).output r.n r.far (i % 23)) R.σ)) ⦄ := by
  have P := inv.core.placed; have := few P.fits; have := usize_big
  generalize hy : List.map _ (List.range (23 * r.A)) = y
  unfold gates.Gates.keep gates.Gates.keep_loop
  refine index_loop _ (fun n (v : alloc.vec.Vec _) => CoinsAre v.val n (coinAt y)) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · intro k it it' v hk e h
    rw [P.attempts] at hk
    have len : v.val.length = k.val := by simpa using congrArg List.length h.1
    simp only [gates.Gates.keep_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (coin_spec hs st idle inv hk (y := y) fun i hi => ?_) fun x hx => ?_
    · rw [← hy, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
        show (23 * k.val + i) / 23 = k.val by omega, show (23 * k.val + i) % 23 = i by omega]
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev]
    exact ⟨by rw [List.map_append, h.1, List.range_succ, List.map_append]; exact congrArg (_ ++ [·]) hx.1,
      fun c hc => (List.mem_append.1 hc).elim (h.2 c) fun hc => List.mem_singleton.1 hc ▸ hx.2⟩
  · intro it it' v e h
    simp only [gates.Gates.keep_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, P.attempts ▸ h⟩
end Refine.GlazeEngine.Prog
