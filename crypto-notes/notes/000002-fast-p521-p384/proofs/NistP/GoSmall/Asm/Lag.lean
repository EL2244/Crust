import NistP.GoSmall.Asm.LagPass
import NistP.GoSmall.Asm.Passes
/-! # divideNEON: from the checks to the statement -/
namespace NistP.GoSmall.Asm.Lag
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Inversion NistP.Word Isa.Word
open NistP.Cert.Inv (num num_congr)
open NistP.Cert.Inv.Neon hiding num step group Rep
variable {F : Calls} {env : Env} {p : Program}

theorem joined_half (a : List W) {k} (h : k < 18) : (halves (joined a)).getD (76 + k) 0 = t32W (a.getD (38 + k) 0) := by
  rw [halves_getD, joined, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    show (76 + k) % 2 = k % 2 by omega, show (76 + k) / 2 - ((List.range 38).map (a.getD · 0)).length = k / 2 by simp; omega]
  have e (u v : W) : u.ext 0 32 ||| v.ext 0 32 <<< 32 = c2 u 0 32 v 0 32 := BitVec.eq_of_toNat_eq (by
    rw [c2_toNat _ _ _ _ (by omega), BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_comm]
    simp only [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_zero]; congr 1 <;> omega)
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one k with c | c <;> rw [c]
  · rw [(half_pair ..).1, show 38 + 2 * (k / 2) = 38 + k by omega]
  · rw [(half_pair ..).2, show 39 + 2 * (k / 2) = 38 + k by omega]

theorem lags (G : Gives F) {N n : Nat} (hN : N ≤ 60) (a : List W) {x} (hx : x = joined a) (h : 0 < n ∧ n ≤ N ∧ (n = N ∨ loop.exits F (loop.state F x n))) :
    Lags N (spread a) (halves (pad 38 (loop.result F x n))) := by
  intro m X c md h0 hX hc ls p0 p1 v0 v1 v2 v3
  have lx : (pad 38 x).length = 38 := by simp [pad]
  have low (w : W) : (t32W w).toNat = w.toNat % 2 ^ 32 := by rw [t32W, c1_toNat _ _ (by omega)]; simp
  have l76 : (halves (pad 38 a)).length = 76 := by simp [pad, halves, List.range, List.range.loop]
  have same (j) (hj : j < 4) (i) (hi : i < 18) : limbAt (spread a) j i = limbAt (halves (pad 38 x)) j i := by
    rw [show pad 38 x = pad 38 a by rw [hx]; rfl]; exact congrArg (fun w : W => W.sval (w ^^^ 0x55555555) 32) (List.getD_append _ _ _ _ (l76 ▸ by omega))
  rw [show (spread a).drop 76 = a.drop 38 from List.drop_left' l76, show (spread a).getD 95 0 = a.getD 57 0 from (List.getD_append_right _ _ _ _ (l76 ▸ by omega)).trans (by erw [l76]; simp)] at md
  have vals (j) (hj : j < 4) := num_congr (b := 30) (s := 0) (s' := 0) (n := 18) fun i hi => same j hj (0 + i) (by omega)
  have cz : Consts m (loop.given x) := by
    obtain ⟨o, b, c, d, f⟩ := md
    have e (i) (hi : i < 18) : ((a.drop 38).getD i 0).toNat = ((halves (loop.given x)).getD i 0).toNat := by
      have := c i hi
      rw [show (halves (loop.given x)).getD i 0 = (halves x).getD (76 + i) 0 by rw [halves_getD x]; interval_cases i <;> rfl, hx, joined_half _ (by omega), low]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢; omega
    exact ⟨rfl, o, b, fun i hi => e i hi ▸ c i hi, d ▸ num_congr fun i hi => by rw [Nat.zero_add, e i hi], hx ▸ f⟩
  have all : ∀ t ≤ N, Before m c X t (loop.state F x t) := fun t ht => by
    induction t with
    | zero =>
      refine ⟨pad 38 x, ⟨2 ^ 30, 0, 0, 2 ^ 30⟩, 0, by show pad 44 (F.fn 10 _) = _; rw [G 10 start rfl]; kernel_rfl, lx,
        fun j hj => ⟨fun i hi => same j hj i (by omega) ▸ (ls j hj).1 i hi, same j hj 17 (by omega) ▸ (ls j hj).2⟩,
        fun i hi => same 0 (by omega) i (by omega) ▸ p0 i hi, fun i hi => same 1 (by omega) i (by omega) ▸ p1 i hi, by simp [Mat.RowsLe], ?_⟩
      rw [show val _ 0 = _ from (vals 0 (by omega)).symm.trans v0, show val _ 1 = _ from (vals 1 (by omega)).symm.trans v1, show val _ 2 = _ from (vals 2 (by omega)).symm.trans v2,
        show val _ 3 = _ from (vals 3 (by omega)).symm.trans v3]
      exact ⟨by simp [state, Inversion.run, Inversion.start], by simp [state, Inversion.run, Inversion.start], by simp [Inversion.Tracks], by simp [Inversion.Tracks, mul_comm], by simp, by simpa using hc, fun _ => ⟨dvd_zero _, rfl⟩, nofun⟩
    | succ t ih =>
      have b := pass_keeps G cz h0 hX (by omega) (ih (by omega))
      rw [Passes.state, Function.iterate_succ_apply']
      have l : (F.fn 14 (loop.state F x t ++ loop.given x)).length = 44 := by obtain ⟨y, T, w, e, l, -⟩ := b; rw [e]; simp [l, words]
      exact (congrArg _ (pad_self l)).mpr b
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, T, w, e, l, -, -, -, -, -, -, td, -, sd, -, z, last⟩ := all _ h.2.1
  obtain ⟨t0, t2, f, g⟩ := last j rfl
  have r : loop.result F x (j + 1) = y := by
    obtain ⟨lz, -⟩ := cz
    rw [Passes.result, e, show F.fn loop.finish _ = _ from G 12 _ rfl _, ← pad_self l]; kernel_rfl
  rw [r, pad_self l]
  refine ⟨j, by omega, h.2.2.imp id fun k => g ?_, t0, t2, f, td, by push_cast at sd; linarith, fun h => (z h).1⟩
  change (F.fn loop.test _).getD 0 0 = 0 at k
  rw [e, show F.fn loop.test _ = _ from G 11 _ rfl _, ← pad_self l] at k
  change zW (Op.eval .eqz (half w 1) 0 0) = 0 at k
  by_contra c; simp only [zW, Op.eval, decide_eq_false c] at k; cases k

def meaning : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 table
theorem implements : Implements meaning table := close_implements _ _ (by decide +kernel)
theorem total : ∀ i x, meaning.pre i x := implements.pre_all (by decide +kernel) (by decide +kernel) fun i hi x => by rw [meaning, (close_open _ _ i hi).2]; trivial
theorem gives : Gives meaning := fun i g e x => (implements i g e x).1
theorem inlines : InlinesPre meaning inlined := fun i g e =>
  have h := implements i g (by simpa using (pickTable_get _ 0 i g e).2); ⟨fun x => (h x).1, fun x => (h x).2.1⟩

theorem pass_valid (hl : Loaded env p) {c k} (h : passOk p c k = true) : ∀ u ∈ [(⟨13, c, 54, 44⟩ : Use)], u.Valid env p meaning := by
  obtain ⟨⟨d, g⟩, e, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, a⟩, n⟩, s⟩ := h
  refine List.forall_mem_singleton.2 ((check_sound (F := meaning) hl e nofun).mono (fun x _ => noAsserts_pre a _ x) fun x _ => ?_)
  rw [sameFn_sound (fun i g e x => (inlines i g e).1 x) s, gives 13 core rfl]
  show core.eval _ (x.take 54) = _
  exact congrArg (fun σ => core.outs.map (·.eval σ)) (nodes_take meaning core x)

theorem serves (hl : Loaded env p) {c k N shown s l} (h : passOk p c k = true) (hN : 0 < N ∧ N ≤ 60) (ok : (if shown then shownOk p c N l else secretOk p c N s) = true) :
    ∃ f, Serves env p (Divide.label p "divideneon") N shown f ∧ ∀ a, Lags N (spread a) (halves (onCall f a)) := by
  have same (x : List W) : loop.given x = loop.given (x.take 49) ∧ loop.state meaning x 0 = loop.state meaning (x.take 49) 0 := by
    have e (i) (hi : i < 49) : x.getD i 0 = (x.take 49).getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
    exact ⟨List.map_congr_left fun i hi => e i (by revert i; decide), congrArg (fun z => pad 44 (meaning.fn 10 z)) (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))⟩
  cases shown
  · exact ⟨(loop.result meaning · N), (Passes.whole_sound hl (show secretOk p c N s = true from ok) total inlines (pass_valid hl h)).mono (fun _ => id) fun x _ => (Passes.result_congr (same x).1 (same x).2 _).symm,
      fun a => lags gives hN.2 a rfl ⟨hN.1, le_rfl, .inl rfl⟩⟩
  · obtain ⟨n, v, b⟩ := Passes.early_sound hl (show shownOk p c N l = true from ok) total inlines (pass_valid hl h)
    exact ⟨fun x => loop.result meaning x (n (loop.given x) (loop.state meaning x 0)),
      v.mono (fun _ => id) fun x _ => by rw [Passes.result_congr (same x).1 (same x).2, (same x).1, (same x).2], fun a => lags gives hN.2 a rfl (b _)⟩

end NistP.GoSmall.Asm.Lag
