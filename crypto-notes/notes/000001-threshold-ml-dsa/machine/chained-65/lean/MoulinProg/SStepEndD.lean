import MoulinProg.SStepEndC
import MoulinProg.SAdm
/-! The flags of a step, the ends without a sealed message, and the call that seals. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {s v : Nat} {r : Res} {pub₀ sec₀ pub sec hd kt res to pub' sec' : Vec}

/-- The store of a process in state s = 2 or 3. -/
structure Mid (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (s : Nat) (pub sec : Vec) : Prop where
  hs : s = 2 ∨ s = 3
  h0 : rd pub 0 = s
  hp : Pub eng W U P pub sec
  hl : Live U P pub sec
  hk : Keyed U P rid pub sec
  hu : Unready pub
  hc : Clean pub sec
  ht : s = 2 → Tables U P sec
  hr : 2 ≤ P.round ∧ P.round < 255
  h3 : s = 3 → ∀ cs, P.cs = some cs → P.round = cs.length + 2 ∧ (P.hd.kind = .batch →
    (cs.length = (U.par P.hd).k + 7 ∨ cs.length = (U.par P.hd).k + 8) ∧ P.i ∈ (U.par P.hd).S ∧ P.phases = [])
theorem flags {p : Plan} {pl nm fl : Vec} (M : Mid W U P rid s pub₀ sec₀) (ha : Awaits U P s p pl nm fl (hdOf pub₀))
    (h : Outcome W U o P rid s r v pub₀ sec₀ pub sec hd kt res to) :
    rd hd 9 = P.round ∧ ((s = 3 ∧ rd hd 1 % 2 ^ 1 = 0) ∧ rd fl 0 = 0 ↔ Quiet U P s) ∧ (s = 3 ∧ (rd hd 1 = 3 ∨ rd hd 9 = 28) ↔ Reports P s) ∧
      (rd hd 1 = 3 ↔ P.hd.kind = .reshare) ∧ (Quiet U P s → P.i ∈ (U.par P.hd).S ∧ P.phases = []) := by
  have h9 : rd hd 9 = P.round := (h.same 9 (by omega)).trans M.hl.round
  have k := h.hdr.par.1
  have kk : (rd hd 1 % 2 ^ 1 = 0 ↔ P.hd.kind = .batch) ∧ (rd hd 1 = 3 ↔ P.hd.kind = .reshare) := by
    have e : (U.par P.hd).kind = P.hd.kind := rfl
    unfold kindOf at k
    rw [e] at k
    cases c : P.hd.kind <;> simp only [c] at k
    · simp [k]
    · split at k <;> simp [k]
    · simp [k]
  have q : s = 3 → P.hd.kind = .batch → (rd fl 0 = 0 ↔ P.round = (U.par P.hd).k + 10) ∧ P.i ∈ (U.par P.hd).S ∧ P.phases = [] := fun c b => by
    have a := ha.2.2.2.2.2.2.2
    rw [if_neg (by omega)] at a
    obtain ⟨cs, a1, a2, -⟩ := a
    obtain ⟨a3, a4⟩ := M.h3 c cs a1
    obtain ⟨a5, a6⟩ := a4 b
    refine ⟨?_, a6⟩
    rw [a2, bit_eq_zero, Spreads, b]
    simp only [reduceCtorEq, false_and, true_and, false_or]
    omega
  refine ⟨h9, ⟨fun c => ⟨c.1.1, kk.1.1 c.1.2, ((q c.1.1 (kk.1.1 c.1.2)).1.1 c.2)⟩, fun c => ⟨⟨c.1, kk.1.2 c.2.1⟩, (q c.1 c.2.1).1.2 c.2.2⟩⟩, ?_, kk.2,
    fun c => (q c.1 c.2.1).2⟩
  rw [Reports, kk.2, h9]
theorem call_eq {p : Plan} {inp msg : Bytes} (hd : P.dead = false) (hp : stepPlan U P = some p) :
    call o U P .step inp msg = match p.read inp with | some y => reply o U P y.1 y.2.1 y.2.2 | none => still P := by
  unfold call
  rw [if_neg (by rw [hd]; nofun)]
  dsimp only
  rw [hp]; rfl
theorem end_kill {z : Vec} {s₀ : Store} {a : RAns K} {w : Nat} {out : Bytes} (hz : 0 < pub.size) (h : Stops U r a) (z0 : ∀ n, rd z n = 0)
    (ha : (a = .quiet ∧ w = 0 ∧ out = []) ∨ ∃ j : Place, a = .complaint j ∧ w = 2 + j.val ∧ out = [j.val]) :
    Acts W (Rep eng W U o) .step s₀ r [.reveal [w], .commit ((wr pub 0 6).toList, z.toList), .reply out []] := by
  have e : rd (wr pub 0 6) 0 = 6 := rd_wr_same hz
  refine acts_of [[w]] ?_ ?_ (by rw [h.2.1]; nofun) (show State eng W U o r.2.1 (wr pub 0 6) z from ⟨.inl ⟨by rw [size_wr]; exact hz, .inr e, h.2.2⟩, .ended (.inr e) z0⟩) ?_ fun pk c => absurd c (not_born (a := wr pub 0 6) (by omega) pk)
  · rw [h.1]; rcases ha with ⟨rfl, rfl, -⟩ | ⟨j, rfl, rfl, -⟩ <;> exact List.prefix_rfl
  · rw [h.2.1, h.1]; rcases ha with ⟨rfl, -, rfl⟩ | ⟨j, rfl, -, rfl⟩ <;> rfl
  · rw [h.1]; rcases ha with ⟨rfl, -⟩ | ⟨j, rfl, -⟩ <;> nofun
theorem end_ready {s₀ : Store} (h : r.1 = .quiet ∧ r.2.2 = none ∧ State eng W U o r.2.1 pub sec) (h4 : rd pub 0 = 4) :
    Acts W (Rep eng W U o) .step s₀ r [.reveal [0], .commit (pub.toList, sec.toList), .reply [] []] :=
  acts_of [[0]] (by rw [h.1]; exact List.prefix_rfl) (by rw [h.2.1, h.1]; rfl) (by rw [h.2.1]; nofun) h.2.2 (by rw [h.1]; nofun)
    fun pk c => absurd c (not_born (a := pub) (by omega) pk)
theorem end_report {z : Vec} {s₀ : Store} (M : Mid W U P rid s pub₀ sec₀) (h : Outcome W U o P rid s r 1 pub₀ sec₀ pub sec hd kt res to)
    (hr : Reports P s) (z0 : ∀ n, rd z n = 0) :
    Acts W (Rep eng W U o) .step s₀ r [.reveal [1], .commit ((wr pub 0 5).toList, z.toList), .reply (slice pub₀ 7104 64).toList []] := by
  obtain ⟨k, rfl, hk⟩ := h.report rfl hr
  have z1 := M.hp.size.1
  have y1 := h.size.1
  have l := (keyBytes_bytes k).2.2
  have e : (wr pub 0 5).toList.take 1953 = 5 :: k.pk := by
    rw [← toList_slice_zero]
    refine toList_of_rd (by rw [size_slice (by rw [size_wr]; omega), List.length_cons, l]) fun n hn => ?_
    rw [size_slice (by rw [size_wr]; omega)] at hn
    rw [rd_slice_lt hn, Nat.zero_add]
    cases n with
    | zero => exact rd_wr_same (by omega)
    | succ n =>
      have := rd_of_toList (i := n) hk
      rw [ktOf, rd_slice_lt (by omega), keyBytes, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), Nat.add_comm] at this
      rw [rd_wr_ne (by omega), h.low.1 _ (by omega), this, List.getD_cons_succ, List.getD_eq_getElem?_getD]
  have t := M.hk.th.slice
  rw [length_bytesOf] at t
  refine acts_of [[1]] List.prefix_rfl (by rw [t]; rfl) nofun
    (show State eng W U o _ (wr pub 0 5) z from ⟨.inl ⟨by rw [size_wr]; omega, .inl (rd_wr_same (by omega)), over_dead rfl⟩,
      .ended (.inl (rd_wr_same (by omega))) z0⟩)
    (fun _ _ _ _ c => by cases c; exact e) fun pk c => .inr ⟨_, _, k, _, rfl, List.tail_eq_of_cons_eq (e.symm.trans c)⟩

/-- The secret part of the stored share has moved from sec to fs. -/
def Moved (hd sec sec' fs : Vec) (file : Nat) : Prop :=
  Bnd sec' 256 ∧ (∀ n, n < 275040 + word hd 288 ∨ 275040 + word hd 288 + 25280 ≤ n → rd sec' n = rd sec n) ∧
  (file = 1 → fs = slice sec (275040 + word hd 288) 25280) ∧ (file ≠ 1 → sec' = sec)
theorem send_call {O : Oracle} (T : Tied O o) (M : Mid W U P rid s pub₀ sec₀) (h : Outcome W U o P rid s r v pub₀ sec₀ pub sec hd kt res to)
    {P' : SP} {m : Inner} {keys : List Bytes} {fs : Vec} (file : Nat) (ks : Vec) (hks : ks = ksOf sec₀) (kin : Kin P P') (hth : Has hd 544 (bytesOf P'.th))
    (h9 : rd hd 9 = P.round) (hres : res.size = 4 ∧ rd res 1 = (plain m keys).length ∧ rd res 2 < 2 ^ 32 ∧ rd res 3 < 2 ^ 32)
    (text : Has (sxOf sec) (word hd 288 + (48 + 64 * rd to 3) * rd to 2) (plain m keys) ∧ (plain m keys).length ≤ eng.mx (U.par P.hd) + 170000 ∧
      (plain m keys).length ≤ 2 ^ 25) (hf : file ≤ 1 ∧ (file = 1 → (plain m keys).length ≤ 40000)) (sz : sec'.size = sec₀.size)
    (mv : Moved hd sec sec' fs file) :
    j_send.Shows O [file] [pub, sec', hd, ks, kt, res, to] fun r out ms =>
      let a := emit o U P' m keys; let z := outOf a.1; let x := 104704 + word hd 272
      ms = [.reveal z] ∧ (Bnd (out 2) 256 ∧ word (out 2) 280 = word hd 280) ∧ r = 6636 * file + z.length ∧ (out 0).size = pub.size ∧ (out 1).size = sec'.size ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧
      Has (out 0) (x + 6636 * file) z ∧ (file = 1 → Has (out 0) x (bytesOf P'.th ++ kt.toList ++ cut hd.toList 336 12)) ∧
      ktOf (out 0) = kt ∧ rd (out 0) 0 = rd pub 0 ∧ (∀ n, 7168 ≤ n → n < x → rd (out 0) n = rd pub n) ∧
      rd (out 0) 6569 = P'.round + 1 ∧ word (out 0) 6864 = rd res 2 ∧ word (out 0) 6872 = rd res 3 ∧
      (∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd (out 0) (6560 + n) = rd hd n) ∧
      Has (out 1) 1256 a.2.1.sk ∧ a.2.1.sk.length = 48 ∧
      ∀ n, n < 1256 ∨ (1304 ≤ n ∧ n < 75040 + word hd 288) ∨ 75040 + word hd 288 + (28560 + rd res 1) ≤ n → rd (out 1) n = rd sec' n := by
  obtain ⟨z1, z2⟩ := M.hp.size
  obtain ⟨y1, y2⟩ := h.size
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩ : ∃ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11, P' = { P with
      cs := c1, th := c2, sent := c3, key := c4, st := c5, unused := c6, ω := c7, t := c8, out := c9, wh := c10, psk := c11 } :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, kin⟩
  subst hks
  have ss : (sxOf sec').size = (sxOf sec).size := by rw [size_sx (by omega), size_sx (by omega)]; omega
  refine j_send.spec O T m keys pub sec' hd _ kt res to file ⟨by omega, by omega⟩ ⟨h.bnd.1, mv.1⟩
    (hdr_move h.hdr M.hp.adm.sorted h.hdr.size h.hdr.bnd (fun _ _ _ _ => rfl) rfl ss h.hdr.bpx mv.1.slice) ⟨size_ks z2, M.hp.bnd.2.slice⟩ M.hk.pk hth
    ⟨h.key.1, h.key.2.1⟩ hf.1 ⟨h9, M.hr.2⟩ h.peers hres ⟨?_, text.2⟩
  by_cases c : file = 1
  · have a := hf.2 c
    have b : rd to 3 ≤ 1 := h.peers.2.2.2.2.2 ▸ bit_le
    have d := Nat.mul_le_mul (show 48 + 64 * rd to 3 ≤ 112 by omega) h.peers.2.2.2.2.1
    refine text.1.keep ss fun k _ _ => ?_
    rw [rd_sx (by omega), rd_sx (by omega)]; exact mv.2.1 _ (by omega)
  · rw [mv.2.2.2 c]; exact text.1
end Step
end Threshold.JPf
