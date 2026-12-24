import NistP.GoSmall.Asm.ArmScan
import NistP.GoSmall.Asm.Runs.ArmScan384
import NistP.GoSmall.Asm.Runs.ArmScan521
import NistP.Spec.Params
/-! # scan384 and scan521 of trios_arm64.s -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Trace
set_option maxHeartbeats 800000
variable {env : Env} {p : Program} {X : Scanning}

theorem digit_word (m : Mem) (δ : W) {j} (hj : j < 4) : digitAt m δ j = (word m δ 0).toNat >>> (16 * j) % 2 ^ 16 := by
  have a := byte_word m δ 0 (2 * j) (by omega)
  have b := byte_word m δ 0 (2 * j + 1) (by omega)
  have := (m (δ + .ofNat 64 (2 * j))).isLt; have := (m (δ + .ofNat 64 (2 * j + 1))).isLt
  have e : digitAt m δ j = (m (δ + .ofNat 64 (2 * j))).toNat + 256 * (m (δ + .ofNat 64 (2 * j + 1))).toNat := by
    simp only [digitAt, Mem.word, Mem.readNat, show min 8 (2 - 8 * 0) = 2 from rfl, BitVec.toNat_ofNat, Nat.mul_zero, BitVec.add_zero, show ∀ a : W, a + 1 = a + .ofNat 64 1 from fun _ => rfl, plus]
    omega
  rw [Nat.mul_zero, Nat.zero_add] at a b
  rw [e, ← a, ← b]
  simp only [byteOf, show 2 * j / 8 = 0 by omega, show (2 * j + 1) / 8 = 0 by omega, show 8 * (2 * j % 8) = 16 * j by omega, show 8 * ((2 * j + 1) % 8) = 16 * j + 8 by omega,
    List.getD_cons_zero, BitVec.toNat_ofNat, Nat.shiftRight_add]
  simp only [Nat.shiftRight_eq_div_pow]; omega

theorem holds_neg {V : Vector} {m c x v} (s : V.limbs = .signed) (r : ∀ e ∈ V.range c, e.1 = -e.2 ∧ e.2 < 2 ^ 63) (h : V.Holds m c x v) : V.Holds m c (x.map (- ·)) (-v) := by
  obtain ⟨l, f, rfl⟩ := h
  simp only [Vector.Holds, Vector.read, s] at f ⊢
  have e : (x.map (- ·)).map (·.toInt) = (x.map (·.toInt)).map (- ·) ∧ List.Forall₂ (fun (l : ℤ) r => r.1 ≤ l ∧ l ≤ r.2) ((x.map (·.toInt)).map (- ·)) (V.range c) := by
    clear l
    generalize V.range c = R at f r
    induction x generalizing R with
    | nil => cases f; exact ⟨rfl, .nil⟩
    | cons a x ih =>
      cases f with
      | cons h t =>
        have k := r _ (.head _)
        dsimp only at h
        have := ih _ t fun e he => r e (.tail _ he)
        refine ⟨?_, .cons ⟨by dsimp only; omega, by dsimp only; omega⟩ this.2⟩
        simp only [List.map_cons, this.1]
        rw [BitVec.toInt_neg_of_ne_intMin fun c => by rw [c, BitVec.toInt_intMin_of_pos (by decide)] at h; omega]
  refine ⟨by simpa using l, e.1 ▸ e.2, ?_⟩
  rw [e.1, List.zip_map_right, List.map_map, ← mul_neg, List.sum_neg]
  simp [Function.comp_def]

theorem looks (hl : Loaded env p) {label c width range m} (at' : p.labels.lookup label = some X.entry) (a : X.small p = true) (b : X.indexOk p = true) (d : X.groupOk p = true) (L : 1 ≤ X.L ∧ X.L ≤ 9)
    (r : ∀ e ∈ range 16, e.1 = -e.2 ∧ e.2 < 2 ^ 63) : Looks env p label { a64 := true } (Trios.vector c X.L width range) m := by
  obtain ⟨T, H⟩ := whole hl a b d
  refine ⟨_, at', fun sh w args => T ⟨sh.headD 0, w, args.getD 1 0, args.getD 4 0, (args.getD 0 0).toNat, (args.getD 2 0).toNat / (4 * X.L), (args.getD 7 0).toNat⟩, ?_⟩
  intro len off count nums sc w τ δ args s u e t low slots E tw dw _ ap
  obtain _ | ⟨D, _ | ⟨n, _ | _⟩⟩ := nums <;> try cases e
  replace e : Trios.scan X.L len off count [D, n] = some sc := e
  simp only [Trios.scan, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, hd, hn, rfl, hm, h0, h1⟩, rfl⟩ := e
  obtain ⟨G, rfl⟩ : ∃ G, len = 2 * (4 * X.L * G) := ⟨len / (8 * X.L), by have := Nat.div_add_mod len (8 * X.L); rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 4 = 8 from rfl]; omega⟩
  have G1 : 1 ≤ G := Nat.pos_of_ne_zero fun c => by simp [c] at h0
  have G2 : G ≤ 64 := Nat.le_of_mul_le_mul_left (show 4 * X.L * G ≤ 4 * X.L * 64 by omega) (by omega)
  rw [Nat.mul_div_cancel_left _ two_pos] at slots
  rcases slots with _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨-, _ | ⟨hδ, _ | ⟨-, _ | ⟨-, _ | ⟨rfl, ⟨⟩⟩⟩⟩⟩⟩⟩⟩⟩
  subst hδ
  rename_i δ _ _
  have half : n * (4 * X.L * G) + 4 * X.L * G ≤ 2 * (4 * X.L * G) := by obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
                                                                        all_goals omega
  have pos : 0 < 4 * X.L * G := Nat.mul_pos (by omega) G1
  have top : 4 * X.L * G ≤ 36 * 64 := Nat.mul_le_mul (by omega) G2
  have nat : (τ + .ofNat 64 (8 * (n * (4 * X.L * G)))).toNat = τ.toNat + 8 * (n * (4 * X.L * G)) := toNat_plus (by omega)
  have lo : low = s.reg A64.spLoc := BitVec.sub_zero _
  let g : Ask := ⟨s.reg A64.spLoc, w, τ + .ofNat 64 (8 * (n * (4 * X.L * G))), δ, D, G, n⟩
  have ro : Abi.room { a64 := true } (192 + 9 * 680) w (s.reg A64.spLoc) 8 = g.room := by simp [Abi.room, Abi.own, Abi.saved, Ask.room, g]
  have a1 := (ap _ (.head _)).1; have a2 := (ap _ (.tail _ (.head _))).1
  simp only [Apart, lo] at a1 a2
  have gv := E.given
  simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.cons.injEq] at gv
  obtain ⟨k, s', ran, ⟨back, mem, got⟩, seen⟩ := H g s s u ⟨rfl, ⟨ro ▸ E.ok.1, rfl, E.aligned.1 rfl, by
    simp only [List.map, List.cons.injEq]; exact ⟨gv.1, gv.2.1, gv.2.2.1, gv.2.2.2.1, gv.2.2.2.2.2.1, gv.2.2.2.2.2.2.2.2⟩, ⟨⟨hd, hn⟩, ⟨G1, G2⟩, L⟩,
    by simp only [g, nat]; omega, by simp only [g]; omega⟩, E.rip⟩
  have same : (⟨(Abi.shown { a64 := true } s).headD 0, w, τ + .ofNat 64 (8 * (n * (4 * X.L * G))), δ, (BitVec.ofNat 64 D).toNat, (BitVec.ofNat 64 (4 * X.L * G)).toNat / (4 * X.L), (BitVec.ofNat 64 n).toNat⟩ : Ask) = g := by
    simp only [BitVec.toNat_ofNat, g]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by omega)]; rfl
  have wr {i} (h : g.target X.L i) : i ∈ t.written := by
    obtain ⟨k, hk, h⟩ := h
    simp only [t, Task.written, List.nil_append, List.flatMap_nil, List.append_nil, List.flatMap_map, List.mem_flatMap, List.mem_range, Trios.el, inPlanes, List.mem_map]
    exact ⟨i - (192 + D + 680 * k), by simp only [g] at h; omega, k, hk, by simp only [g] at h; omega⟩
  refine ⟨k, s', (congrArg (fun z => run env k u s = some (s', T z)) same).mpr ran, back, nofun, fun x hx => ?_, fun a => (mem a).imp_right (Or.imp (fun ⟨_, h, _⟩ => nomatch h) fun ⟨i, h, k⟩ => ⟨i, wr h, k⟩), fun e he => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    intro dg lt v h
    have dv : dg = (word s.mem δ 0).toNat >>> (16 * j) % 2 ^ 16 % 2 ^ 15 := by rw [← digit_word _ _ hj]
    replace lt : dg / 2 < 4 * G := by
      rwa [show (Trios.vector c X.L width range).planes = X.L from rfl, show 2 * (4 * X.L * G) = 2 * X.L * (4 * G) by ac_rfl, Nat.mul_div_cancel_left _ (by omega)] at lt
    have ix : g.index s.mem j = dg / 2 := by
      simp only [Ask.index, g, Nat.shiftRight_add] at dv ⊢
      generalize _ >>> (16 * j) = z at dv ⊢
      rw [Nat.shiftRight_eq_div_pow]; omega
    have od : g.odd s.mem j ↔ n = 1 ∧ dg % 2 = 1 := and_congr_right fun _ => by simp only [g]; omega
    have en : (Trios.vector c X.L width range).entry ((List.range (2 * (4 * X.L * G))).map (word s.mem τ)) 1 (dg / 2) n = (List.range X.L).map fun k => g.found X.L s.mem G (4 * k + j) := by
      simp only [Vector.entry, Trios.vector, Bool.false_eq_true, false_and, if_false, if_true, List.map_map, List.length_map, List.length_range, show ∀ a, (2 * a + 1) / 2 = a from fun _ => by omega]
      refine List.map_congr_left fun k hk => ?_
      have hk := List.mem_range.1 hk
      have q : 4 * X.L * (dg / 2 / 4) + 4 * X.L ≤ 4 * X.L * G := Seg.plane_lt (by omega)
      rw [Ask.found, show (4 * k + j) % 4 = j by omega, show (4 * k + j) / 4 = k by omega, ix, if_pos (by omega), Function.comp, Nat.mul_comm (dg / 2 / 4), getD_range_map _ _ _ _ (by omega)]
      simp only [g, word_plus]; congr 1; omega
    have out : (Trios.el X.L (D + j) 16).cells.map (word s'.mem w) = (List.range X.L).map fun k => if g.odd s.mem j then -g.found X.L s.mem G (4 * k + j) else g.found X.L s.mem G (4 * k + j) := by
      simp only [Trios.el, inPlanes, List.map_map]
      exact List.map_congr_left fun k hk => got k (List.mem_range.1 hk) j hj
    dsimp only at h ⊢
    rw [en] at h; rw [out]
    simp only [od]
    split
    · have := holds_neg rfl r h
      rwa [List.map_map] at this
    · exact h
  · have := seen e ((congrArg (fun z => e ∈ T z) same).mp he)
    replace this : g.room.Sees env p _ _ e := this
    rw [← ro] at this
    rcases this with h | h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (Room.Sees.touches (.inr (.inr (.inr (.inl h)))))
    · exact .inl (Room.Sees.touches (.inr (.inr (.inr (.inr (.inl (h.imp fun _ h => h.imp fun _ h => ⟨h.1, fun j hj => .inl (wr (h.2 j hj))⟩)))))))
    · exact .inr ⟨h.1, h.2.imp (fun ⟨o, l, a⟩ => ⟨_, by simp only [g] at l; omega, a.trans (plus ..)⟩) id⟩

/-- STATUS: scan384, as Go linked it, looks four entries up and negates in constant time, for tables of 4 to 256 entries. -/
theorem scan384_ok (hl : Loaded env armv8) : Looks env armv8 "Lgo_scan384" { a64 := true } trios384 params384.p :=
  by rw [trios384, ← Runs.scan384_at.2]; exact looks hl Runs.scan384_at.1 Runs.scan384_small Runs.scan384_index Runs.scan384_group (by rw [Runs.scan384_at.2]; decide) (by decide +kernel)
/-- STATUS: scan521, as Go linked it, looks four entries up and negates in constant time. -/
theorem scan521_ok (hl : Loaded env armv8) : Looks env armv8 "Lgo_scan521" { a64 := true } trios521 params521.p :=
  by rw [trios521, ← Runs.scan521_at.2]; exact looks hl Runs.scan521_at.1 Runs.scan521_small Runs.scan521_index Runs.scan521_group (by rw [Runs.scan521_at.2]; decide) (by decide +kernel)

end NistP.GoSmall.Asm.Arm
