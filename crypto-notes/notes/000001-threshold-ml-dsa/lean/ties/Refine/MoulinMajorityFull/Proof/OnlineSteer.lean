import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.SteerJoin
open Common _root_.Rust MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

def digitsAt (wv : ℕ → Fq) (img : Vec 6 Fq) (n : ℕ) : Digits := enc' 14 fun c => wv (1536 * n + c) + img c

def liveIdx (r : Row) (A : Mat) (mu : Bytes) (P : ℕ → Digits) (count : ℕ) : List ℕ :=
  (List.range count).filter fun n => (Steer.steerOf r X.H A mu (P n)).isSome

theorem run_loop0_spec {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {o : Option OutputShares} (he : EnteredIs e pool k o)
    (hnear : k.row.near = 122) {mu : Array U8 64#usize} {ts : List ℕ} {z : ℕ → ℕ → Fq}
    {tries : alloc.vec.Vec (Option Attempt)} (hl : tries.val.length = ts.length)
    (hT : ∀ n (hn : n < ts.length), ∃ tr, tries.val[n]? = some (some tr) ∧
      AttemptIs tr ts[n] ((pool.image ts[n]).getD 0) (z ts[n]) o)
    {w : alloc.vec.Vec field.Fq} {wv : ℕ → Fq} (hw : Audit.Tab IsQ w.val (1536 * ts.length) wv)
    (hsmall : 1536 * (ts.length + 1) ≤ Usize.max)
    (hfull : ∀ n < ts.length, ∀ j, Fips.Full (X.H (take 48 (X.H (points k.row pool.A (bytes mu.val)
      (digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) j))))) :
    run_loop0 ⟨0#usize, tries.len⟩ mu tries e w (alloc.vec.Vec.new _) ⦃ r => r.1 = e ∧
      List.Forall₂ (fun entry n => ∃ pk tr y, entry = some (pk, tr) ∧ tries.val[n]? = some (some tr) ∧
          Steer.steerOf k.row X.H pool.A (bytes mu.val) (digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) = some y ∧
          Steer.PickIs pool.A (digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) pk y)
        r.2.val (liveIdx k.row pool.A (bytes mu.val) (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) ts.length) ⦄ := by
  have hlen : tries.len.val = ts.length := by simp [alloc.vec.Vec.len, hl]
  have lidx : ∀ c, liveIdx (X := X) k.row pool.A (bytes mu.val) (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) (c + 1) =
      liveIdx k.row pool.A (bytes mu.val) (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) c ++
        (if (Steer.steerOf k.row X.H pool.A (bytes mu.val) (digitsAt wv ((pool.image (ts.getD c 0)).getD 0) c)).isSome
         then [c] else []) := by
    intro c; simp only [liveIdx, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  unfold run_loop0
  refine Fips.range_loop _ ts.length (fun c (st : alloc.vec.Vec (Option Attempt) × alloc.vec.Vec (Option (moulin_majority_full.pick.Pick × Attempt))) =>
    (∀ n, c ≤ n → st.1.val[n]? = tries.val[n]?) ∧ st.1.val.length = ts.length ∧
    List.Forall₂ (fun entry n => ∃ pk tr y, entry = some (pk, tr) ∧ tries.val[n]? = some (some tr) ∧
          Steer.steerOf k.row X.H pool.A (bytes mu.val) (digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) = some y ∧
          Steer.PickIs pool.A (digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) pk y)
      st.2.val (liveIdx k.row pool.A (bytes mu.val) (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) c)) _ _ _
    hlen (by simp) ⟨fun _ _ => rfl, hl, by simp [liveIdx]⟩ ?_ ?_
  · rintro c it it' ⟨trs, live⟩ hc en ⟨h1, h2, h3⟩
    simp only [run_loop0.body, en, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hwlen : w.len.val = 1536 * ts.length := by simp [alloc.vec.Vec.len, hw.1]
    have hlt : i2 < w.len := by
      have : 1536 * c.val < 1536 * ts.length := by omega
      scalar_tac
    rw [if_pos hlt]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have hend : (if i6 < w.len then (do let i8 ← c + 1#usize; let i9 ← fips.LEN_K; i9 * i8) else ok w.len) ⦃ en => en.val = 1536 * (c.val + 1) ⦄ := by
      split
      · step*
      · have : 1536 * (c.val + 1) ≤ 1536 * ts.length := Nat.mul_le_mul_left _ hc
        simp only [spec_ok]; scalar_tac
    refine spec_bind hend fun en hen => ?_
    obtain ⟨tr, htr, hTr⟩ := hT c.val hc
    have htr' : trs.val[c.val]? = some (some tr) := by rw [h1 c.val le_rfl]; exact htr
    have hcl : c.val < trs.val.length := by rw [h2]; exact hc
    step as ⟨o1, back, ho1, hback⟩
    have ho : o1 = some tr := by rw [ho1, ← Option.some_inj, ← List.getElem?_eq_getElem hcl]; exact htr'
    rw [ho]
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨sl, hsl⟩
    have hi9v : i9.val = 1536 * c.val := by rw [hi9, hi8]
    have hbound : 1536 * (c.val + 1) ≤ 1536 * ts.length := Nat.mul_le_mul_left _ hc
    have hs := hw.slice (a := i9.val) (b := en.val) (by rw [hen]; exact hbound)
    have hslen : sl.val.length = 1536 := by rw [hsl, hs.1, hen, hi9v]; omega
    have hsw : Audit.Tab IsQ sl.val sl.val.length (fun m => wv (1536 * c.val + m)) := by
      rw [hslen, hsl]
      have e1 : en.val - i9.val = 1536 := by rw [hen, hi9v]; omega
      rw [e1, hi9v] at hs; rw [hi9v]; exact hs
    set img := (pool.image ts[c.val]).getD 0 with himg_def
    have him : Audit.Tab IsQ (alloc.vec.Vec.deref tr.image).val (alloc.vec.Vec.deref tr.image).val.length (nth img) := by
      rw [Audit.deref_val, hTr.image.1]; exact hTr.image
    have himl : (alloc.vec.Vec.deref tr.image).val.length = 1536 := by rw [Audit.deref_val]; exact hTr.image.1
    refine spec_bind (tilde_spec hsw him) fun td htd => ?_
    rw [hslen, himl, min_self] at htd
    have hgd : ts.getD c.val 0 = ts[c.val] := List.getD_eq_getElem _ _ hc
    have hph : Steer.Phased (alloc.vec.Vec.deref td).val (digitsAt wv ((pool.image (ts.getD c.val 0)).getD 0) c.val) := by
      rw [Audit.deref_val, hgd]
      refine ⟨htd.1, fun m hm hm' => ?_⟩
      have := htd.2 m (by rw [htd.1]; exact hm)
      rw [getElem!_pos _ _ (by rw [htd.1]; exact hm), this]
      simp only [digitsAt, Steer.enc_apply, nth, dif_pos hm', ZMod.natCast_zmod_val]
      rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, hcn⟩ := he.class_
    refine spec_bind (Steer.steer_spec he.table hnear (by simp [hcn, hnear]) mu _ hph (hfull c.val hc)) fun o4 ho4 => ?_
    have hset : ∀ n, c.val + 1 ≤ n → (trs.set c none).val[n]? = tries.val[n]? := by
      intro n hn
      simp only [alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega), h1 n (by omega)]
    have hsetl : (trs.set c none).val.length = ts.length := by simp [alloc.vec.Vec.set_val_eq, h2]
    generalize hy : Steer.steerOf k.row X.H pool.A (bytes mu.val) (digitsAt wv ((pool.image (ts.getD c.val 0)).getD 0) c.val) = yo at ho4
    cases ho4 with
    | none =>
      refine (spec_ok _).2 ⟨(back none, live), rfl, ?_, ?_, ?_⟩
      · rw [hback]; exact hset
      · rw [hback]; exact hsetl
      · rw [lidx, if_neg (by rw [hy]; simp)]; simpa using h3
    | some hp =>
      rename_i pick y
      have hlivel : live.val.length < Usize.max := by
        have e1 : live.val.length = _ := h3.length_eq
        have e2 : (liveIdx k.row pool.A (bytes mu.val) (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) c.val).length ≤ c.val := by
          simp only [liveIdx]; exact (List.length_filter_le _ _).trans (by simp)
        have : c.val + 1 ≤ ts.length := hc
        omega
      step as ⟨live1, hlive1⟩
      refine ⟨(back none, live1), rfl, ?_, ?_, ?_⟩
      · rw [hback]; exact hset
      · rw [hback]; exact hsetl
      · rw [lidx, if_pos (by rw [hy]; rfl), hlive1]
        exact List.rel_append h3 (List.Forall₂.cons ⟨pick, tr, y, rfl, htr, hy, hp⟩ List.Forall₂.nil)
  · rintro it ⟨trs, live⟩ en ⟨h1, h2, h3⟩
    simp only [run_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h3⟩
end Refine.MoulinMajorityFull.Online
