import MoulinProg.KEngC
import MoulinProg.KResh
/-! Messages and states of a resharing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable (O : Oracle) {R : Par} {i : Place} {o : Ops} {vi : View} {key : E2E.Vec} {ky : Key} {hd px sx ks inp ix res rho : Vec}
  {tq : List Reply} {gy : Got} {rc : Nat} {c : Common} {x : Reply}

theorem resh_up (hr : R.kind = .reshare) : ¬ R.pk := fun p => by have := p.1; rw [hr] at this; cases this
theorem resh_send (hr : R.kind = .reshare) : R.send vi key i tq = R.sendR vi key i tq := if_pos hr
theorem resh_test (hr : R.kind = .reshare) {cs} : R.test cs c = R.testR cs c := if_pos hr
theorem resh_seeds : (R.sendR vi key i tq).seeds = [] := by
  unfold Par.sendR
  dsimp only
  repeat' split
  all_goals rfl
theorem resh_nums (hr : R.kind = .reshare) : R.D = R.S ∧ R.recv false = R.S ∧ R.recv true = R.N ∧ R.cntP false = 32 ∧ R.cntP true = 2960 ∧
    R.cntQ false = 64 ∧ R.cntQ true = 1312 ∧ outP R = 2944 ∧ outQ R = 1280 ∧ R.stop i = (if i ∈ R.S then 4 else 5) ∧ (R.keeps i ↔ i ∉ R.S) := by
  unfold Par.D Par.recv Par.cntP Par.cntQ outP outQ Par.stop Par.keeps
  simp [hr, resh_up hr]
/-- The text is 48 zeros and the string b. -/
theorem resh_wrote {m : Msg} {x0 n p q : Nat} {a res : Vec} {b : Bytes} {l : List Bytes} (e0 : m.seeds = []) (e : encM (m, []) = b)
    (z : Has a (word hd 288 + x0) (List.replicate 48 0)) (h : Has a (word hd 288 + x0 + 48) b) (hs : Has a 0 (body m.ent))
    (hl : (body m.ent).length ≤ 8192) (h1 : res.size = 4 ∧ rd res 1 = n ∧ rd res 2 = p ∧ rd res 3 = q) (h2 : n = 48 + b.length) (h3 : m.ent.Len (p, q))
    (h4 : n ≤ 30000) (h5 : 200000 ≤ mxK R) :
    Wrote { m with seeds := [] } (if m.seeds = [] then [] else l) x0 (mxK R) hd a res ∧ rd res 1 < 2 ^ 25 - 2 ^ 19 := by
  have t : plain (m, []) [] = List.replicate 48 0 ++ b := by rw [← e]; simp [plain]
  have l : (plain (m, []) []).length = n := by rw [t, List.length_append, List.length_replicate, h2]
  refine ⟨Wrote.plain e0 ⟨?_, ⟨hs, hl⟩, ⟨h1.1, by omega, h1.2.2.1.trans h3.1.symm, h1.2.2.2.trans h3.2.symm⟩, by omega⟩, by omega⟩
  rw [t, Has.append, List.length_replicate]
  exact ⟨z, h⟩
theorem encM_parts {m : Msg} (h1 : m.tell = .nil) (h2 : m.give = .nil) (h3 : ∀ j, m.plain j = .nil ∧ m.kept j = .nil) :
    encM (m, []) = body m.sum ++ body m.ent := by
  have n : body E2E.Vec.nil = [] := rfl
  have f : ids.flatMap (fun j => body (m.plain j) ++ body (m.kept j)) = [] :=
    List.flatMap_eq_nil_iff.2 fun j _ => by rw [(h3 j).1, (h3 j).2]; rfl
  simp only [encM, h1, h2, f, n, List.append_nil, List.flatMap_nil]
theorem sendR_parts (h : 1 ≤ tq.length) : encM (R.sendR vi key i tq, []) = body (R.sendR vi key i tq).sum ++ body (R.sendR vi key i tq).ent := by
  refine encM_parts ?_ ?_ fun j => ?_ <;> unfold Par.sendR <;> simp only [if_neg (show ¬ tq.length = 0 by omega)] <;> repeat' split
  all_goals first | rfl | exact ⟨rfl, rfl⟩
theorem sendR_nil (h : tq.length = 1 ∨ (i ∉ R.S ∧ tq.length ≠ 4)) : R.sendR vi key i tq = {} := by
  unfold Par.sendR
  rcases h with h | h
  · simp [h]
  · simp [h.1, h.2]
section
variable (hr : R.kind = .reshare) {px' a' res' : Vec} {x0 r : Nat} (hh : HdrK R i hd px' a') (F : R.Form i tq.length x)
include hr hh F
/-- A step without a test that ends with a message. -/
theorem resh_go (ht : tq.length ≤ 2) (S : StR R i vi.s (tq ++ [x]) px' a')
    (W : Wrote { R.sendR vi key i (tq ++ [x]) with seeds := [] } (if (R.sendR vi key i (tq ++ [x])).seeds = [] then [] else
      (audOf R ((tq ++ [x]).map (·.com))).map (seedAt ks)) x0 (mxK R) hd a' res' ∧ rd res' 1 < 2 ^ 25 - 2 ^ 19) :
    NextOut (StR R i vi.s) o R i vi key ky tq x hd ks x0 2 px' a' res' := by
  have n := resh_nums (i := i) hr
  refine ⟨hh, Nat.le_refl _, ⟨nofun, fun e => absurd F e⟩, ⟨fun _ => ⟨F, ?_⟩, fun _ => rfl⟩, fun _ => ⟨S, ?_⟩⟩
  · rw [resh_test hr]
    unfold Par.testR
    simp only [List.length_map]
    exact ⟨fun e => by omega, fun e => by omega⟩
  · rw [if_neg fun e => by have := e.1; rw [n.2.2.2.2.2.2.2.2.2.1, List.length_append, List.length_singleton] at this; split at this <;> omega,
      resh_send hr]
    exact W
theorem resh_tested {b : Nat} (T : b = bit (R.testR (tq.map (·.com)) x.com)) (hv : r = b + 1)
    (W : b = 1 → StR R i vi.s (tq ++ [x]) px' a' ∧ if (tq ++ [x]).length = R.stop i ∧ R.keeps i then
      OutAt R (R.out vi i (tq ++ [x])) a' ∧ Kept o R ky ((tq ++ [x]).map (·.com)) px' else
      Wrote { R.sendR vi key i (tq ++ [x]) with seeds := [] } (if (R.sendR vi key i (tq ++ [x])).seeds = [] then [] else
        (audOf R ((tq ++ [x]).map (·.com))).map (seedAt ks)) x0 (mxK R) hd a' res' ∧ rd res' 1 < 2 ^ 25 - 2 ^ 19) :
    NextOut (StR R i vi.s) o R i vi key ky tq x hd ks x0 r px' a' res' := by
  have l : b ≤ 1 := T ▸ bit_le
  refine ⟨hh, by omega, ⟨fun e => by omega, fun e => absurd F e⟩, ?_, fun t => ?_⟩
  · rw [resh_test hr, show (r = 2) = (b = 1) from propext (by omega), T, bit_eq_one]
    exact ⟨fun e => ⟨F, e⟩, fun e => e.2⟩
  · rw [resh_send hr]
    exact W (by omega)
end
theorem kgetD_snoc {n : Nat} (h : n < tq.length) : ((tq ++ [x]).map (·.com)).getD n .nil = (tq.map (·.com)).getD n .nil := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
theorem kgetD_last {n : Nat} (h : n = tq.length) : ((tq ++ [x]).map (·.com)).getD n .nil = x.com := by
  simp [List.getD_eq_getElem?_getD, h]

theorem kwd_move {p : Nat} [FermatPrime p] {a a' : Vec} {s u w n : Nat} {f : Nat → Zp p} (h : Wd s a u n f) (hs : w + s * n ≤ a'.size)
    (e : ∀ k, k < s * n → rd a' (w + k) = rd a (u + k)) : Wd s a' w n f := by
  refine ⟨hs, fun j hj => Eq.trans (le_same fun k hk => ?_) (h.2 j hj)⟩
  have : s * j + k < s * n := Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left s (show j + 1 ≤ n from hj))
  rw [getD_toList, getD_toList, Nat.add_assoc, Nat.add_assoc, e _ this]
theorem resh_quiet {x0 : Nat} {a b : Vec} {l : List Bytes} (e : R.sendR vi key i tq = {}) (z : Has a (word hd 288 + x0) (List.replicate 48 0))
    (h : b.size = 4 ∧ rd b 1 = 48 ∧ rd b 2 = 0 ∧ rd b 3 = 0) (h5 : 200000 ≤ mxK R) :
    Wrote { R.sendR vi key i tq with seeds := [] } (if (R.sendR vi key i tq).seeds = [] then [] else l) x0 (mxK R) hd a b ∧ rd b 1 < 2 ^ 25 - 2 ^ 19 := by
  have := z.1
  rw [e]
  exact resh_wrote (b := []) rfl ((encM_parts rfl rfl fun _ => ⟨rfl, rfl⟩).trans rfl) z ⟨Nat.le_trans (Nat.le_of_eq (by rw [List.length_nil, Nat.add_zero, List.length_replicate])) this, rfl⟩ ⟨Nat.zero_le _, rfl⟩ (Nat.zero_le _) h rfl
    ⟨rfl, rfl⟩ (by omega) h5
theorem len_row (f : Nat → FP) (g : Nat → Fq) : (body ⟨tab 16 f, tab 32 g⟩).length = 168 := by
  rw [body, List.length_append, ← encZ_P, ← encZ_Q, length_encZ, length_encZ, lenZ_P, lenZ_Q]
  simp [tab, lenP]
theorem len_ent {e : E2E.Vec} (h : e.Len (16, 32)) : (body e).length = 168 := by
  rw [body, List.length_append, ← encZ_P, ← encZ_Q, length_encZ, length_encZ, lenZ_P, lenZ_Q, h.1, h.2]
  rfl
theorem sendR_two (h : tq.length = 2) : (R.sendR vi key i tq).ent = .nil := by
  unfold Par.sendR
  simp only [h]
  split
  · omega
  · split <;> rfl
theorem sendR_three (h : tq.length = 3) (hi : i ∈ R.S) :
    R.sendR vi key i tq = { ent := ⟨tab 16 fun n => R.shP vi i tq (.inl n), tab 32 fun n => R.shQ vi i tq (.inl n)⟩ } := by
  unfold Par.sendR
  simp [h, hi]
theorem sendR_four (h : tq.length = 4) : (R.sendR vi key i tq).sum = .nil := by
  unfold Par.sendR
  simp only [h, if_true]
theorem StR.more {a px' a' : Vec} {x : Reply} {lo hi : Nat} (S : StR R i vi.s tq px a) (h1 : 1 ≤ tq.length) (A : (tq ++ [x]).length < R.stop i → Agr a a' lo hi)
    (h2 : lo ≤ oA R) (h3 : oX R ≤ hi) (I : InvR R ((tq ++ [x]).map (·.com)) (tq.length + 1) px') : StR R i vi.s (tq ++ [x]) px' a' := by
  have l : (tq ++ [x]).length = tq.length + 1 := by simp
  refine ⟨fun _ t => ?_, l ▸ I⟩
  rw [shP_more _ h1, shQ_more _ h1]
  exact (S.shares h1 (by omega)).keep (A t) h2 h3
theorem sum_two (hr : R.kind = .reshare) (L : Located (runPlan R i 2 rc) gy inp ix) : gy.1.x.com.sum.Len (2960, 1312) ∧
    (slice inp 8 13320).toList = encZ gy.1.x.com.sum.p ∧ (slice inp 13328 3936).toList = encZ gy.1.x.com.sum.q ∧ 17264 ≤ inp.size := by
  have f : gy.1.x.com.sum.Len (2960, 1312) := by
    have := L.fits.1
    simpa [runPlan, Par.sumLen, hr] using this
  have h := L.sum
  have r : (runPlan R i 2 rc).roots = false := by simp [runPlan]
  rw [r, L.cuts.2.2.2.2.1] at h
  obtain ⟨a, b⟩ := h
  simp only [Bool.false_eq_true, if_false] at a b
  rw [← encZ_P] at a
  rw [← encZ_Q, f.1] at b
  have la : (encZ gy.1.x.com.sum.p).length = 13320 := by rw [length_encZ, lenZ_P, f.1]; rfl
  have lb : (encZ gy.1.x.com.sum.q).length = 3936 := by rw [length_encZ, lenZ_Q, f.2]; rfl
  have b1 := b.1
  exact ⟨f, la ▸ a.slice, lb ▸ b.slice, by rw [lb] at b1; exact b1⟩

theorem kwd_cut {p : Nat} [FermatPrime p] {s : Nat} {a : Vec} {u n : Nat} {f : Nat → Zp p} (h : Wd s a u n f) : Wd s (slice a u (s * n)) 0 n f := by
  have := h.slice (u := u) (l := s * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rwa [Nat.sub_self] at this
theorem kld {a : Vec} {u n : Nat} {f : Nat → FP} (h : W8 a u n f) (ba : Bnd a 256) (hn : n < 2 ^ 40) (x : Vec) (u' l : Nat) (hx : x.size = n)
    (e : u' = u) (e' : l = 8 * n) : j_ld.Does O [] [x, slice a u' l] fun _ out => IsP (out 0) n f := by
  subst e e'; exact ld_spec O Md.P hx (kwd_cut h) ba.slice hn
theorem kld4 {a : Vec} {u n : Nat} {f : Nat → Fq} (h : W4 a u n f) (ba : Bnd a 256) (hn : n < 2 ^ 40) (x : Vec) (u' l : Nat) (hx : x.size = n)
    (e : u' = u) (e' : l = 4 * n) : j_ld4.Does O [] [x, slice a u' l] fun _ out => IsQ (out 0) n f := by
  subst e e'; exact ld4_spec O Md.q hx (kwd_cut h) ba.slice hn
theorem kunpackw {l : List FP} (hl : l.length = 2960) (h : (slice inp 8 13320).toList = encZ l) (hi : 17264 ≤ inp.size) (bp : Bnd px 256)
    (hp : 23712 ≤ px.size) : j_unpackw.Does O [16291530649] [slice px 32 23680, slice inp 8 13320] fun _ out =>
      (out 0).size = 23680 ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 2960 (l.getD · 0) :=
  unpackw_spec O Md.P (n := 2960) (size_slice (by omega)) bp.slice (size_slice (n := 13320) (by omega)) (by omega) (by rw [h]; exact List.prefix_refl _)
    (by decide)
theorem kunpackq {l : List Fq} (hl : l.length = 1312) (h : (slice inp 13328 3936).toList = encZ l) (hi : 17264 ≤ inp.size) (z : Vec) (hz : z.size = 1312) :
    j_unpack.Does O [8380417] [z, slice inp 13328 3936] fun _ out => IsV (out 0) 1312 (l.getD · 0) :=
  unpack_spec O Md.q hz (size_slice (n := 3936) (by omega)) (by omega) (by rw [h]; exact List.prefix_refl _) (by decide)
end Threshold.JPf
