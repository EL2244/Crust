import Flurry.Witness.HonestShort
/-! # The honest coordinator runs a session -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Strong
variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row} {M : Type → Type 1} [Monad M]
  {ask : (x : Call (group P π1 π2 piece row)) → M x.Value}
  {g : (z : Bytes ⊕ GIn (group P π1 π2 piece row)) → Low (group P π1 π2 piece row) z} {rho : Rho} {A : Mat}
  {nm K : Fin 3 → Fin 3 → PairKey} {pr : Mem (group P π1 π2 piece row) → Fin 3 → Fin 3 → PairKey}
theorem signed0 (v : Fin 3 → Share) : signed (G := group P π1 π2 piece row) {0, 1} 0 v = v 1 := by
  have a : ({0, 1} : Finset (Fin 3)).filter (0 < ·) = {1} := by decide
  have b : ({0, 1} : Finset (Fin 3)).filter (· < 0) = ∅ := by decide
  exact (congrArg₂ (fun a b : Finset (Fin 3) => ∑ j ∈ a, v j - ∑ j ∈ b, v j) (by convert a) (by convert b)).trans (by simp)
theorem signed1 (v : Fin 3 → Share) : signed (G := group P π1 π2 piece row) {0, 1} 1 v = -v 0 := by
  have a : ({0, 1} : Finset (Fin 3)).filter (1 < ·) = ∅ := by decide
  have b : ({0, 1} : Finset (Fin 3)).filter (· < 1) = {0} := by decide
  exact (congrArg₂ (fun a b : Finset (Fin 3) => ∑ j ∈ a, v j - ∑ j ∈ b, v j) (by convert a) (by convert b)).trans (by simp)
theorem dec_two {b : ℕ} (hb : b = 11) (r0 r1 : ZMod 512) (w0 w1 : Vec 6 Fq) (p0 p1 : Cover) :
    dec (lowPart b (rot r0 (full (enc b w0) + p0) + rot r1 (full (enc b w1) + p1) - (rot r0 p0 + rot r1 p1))) =
      dec (rot r0 (enc 11 w0) + rot r1 (enc 11 w1)) := by subst hb; rw [low_two (by decide)]
theorem answers_add {e e' : Fin 256 → ℤ} (ok : (group P π1 π2 piece row).Peak e) (he : e = e') {a0 a1 f0 f1 S : Share}
    {v0 v1 : Fin 3 → Share} (hS : f0 + f1 = S) (hv : v0 1 = v1 0) :
    (shown (G := group P π1 π2 piece row) e (a0 + scale ((group P π1 π2 piece row).clip e) f0 +
      signed (G := group P π1 π2 piece row) {0, 1} 0 v0)).getD 0 +
    (shown (G := group P π1 π2 piece row) e (a1 + scale ((group P π1 π2 piece row).clip e) f1 +
      signed (G := group P π1 π2 piece row) {0, 1} 1 v1)).getD 0 = a0 + a1 + scale e' S := by
  rw [shown, shown, if_pos ok, if_pos ok, Setting.clip, if_pos ok, Option.getD_some, Option.getD_some, signed0, signed1, hv, ← hS,
    Common.scale_add, he]
  abel
variable (P piece row) in
/-- No challenge passes the peak, and pieces and nonces are short. -/
def Easy : Prop := 2402 ≤ P ∧ (row 2).b = 11 ∧ Short piece 1000 150 ∧ Short (row 2).nonce 200000 20000
variable (g rho A) in
/-- The state after the session, from the history m₀. -/
def Done (k : Made (group P π1 π2 piece row)) (msg : Bytes) (m₀ : Mem (group P π1 π2 piece row)) (sg : Sig)
    (m : Mem (group P π1 π2 piece row)) : Prop :=
  m.vouched = m₀.vouched ∧ (∃ e, m.keys 2 = some e ∧ e.nu = none) ∧
  (∃ ct, ct.S = {0, 1} ∧ m.revealed = [(1, k.r, msg, ct), (0, k.r, msg, ct)] ∧ (0, ct) ∈ m.answered ∧ (1, ct) ∈ m.answered) ∧
  (Easy P piece row → okBy (fv g) ⟨rho, A, high k.t⟩ msg sg)
set_option maxHeartbeats 1600000 in
theorem sign_run (J : Judge ask g rho A Used) (hp : ∀ m, m.named = nm → pr m = K) (hK : K 1 0 = K 0 1) (hB : P ≤ (row 2).B)
    {k m s msg Post} (r : Keyed g rho A nm K pr k m s) (h : ∀ sg m' s', Done g rho A k msg m sg m' → Post sg (m', s')) :
    J.W (signRun ask A k msg) (m, s) Post := by
  have t2 := two (i := 0) (j := 1) (by decide)
  have c1 : charge (P * 2 ^ 32) (#({0, 1} : Finset (Fin 3)) - 2 + 1) = P * 2 ^ 32 := by
    rw [card_pair (by decide)]; simp [charge]
  have r1 : P * 2 ^ 32 ≤ initial 2 (row #({0, 1} : Finset (Fin 3))).B #({0, 1} : Finset (Fin 3)) := by
    rw [start (by decide), card_pair (by decide), mul_comm]; exact Nat.mul_le_mul_left _ hB
  obtain ⟨x0, x1, u0, u1, b0, b1, sum, v1, h0, h1, ht, hD, hT, hpk, hn, hx, hr, k0, k1, hs, F1, F0, hv0⟩ := r
  obtain ⟨⟨D, kid, pk, terms⟩, t, ds, dealt, v⟩ := k
  obtain ⟨next, offers, keys, tokens, named, opened, sums', finished, vouched, revealed, answered, charged, invited, given, loose⟩ := m
  obtain ⟨pr', seed, y, F⟩ := s
  dsimp only at ht hD hT hpk hn hx hr k0 k1 hs F1 F0 hv0
  subst hD hT hn hx hr hs
  unfold signRun
  refine J.does ⟨rfl, first ..⟩ (do_enter ⟨show (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide, first .., t2⟩
    (enters (hp _ rfl) hv0 fun nu => ?_))
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_give k0 ⟨rfl, fun _ => r1⟩ ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_take (k := { Flurry.entered [] 0 ⟨{0, 1}, kid, pk, []⟩ ds v with nu := nu }) rfl rfl (fun j hj => ?_) ?_)
  · obtain rfl := mem_singleton.1 hj
    refine does_take ?_
    dsimp only [Flurry.entered]; rw [hp _ rfl, hp _ rfl]
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.did trivial (did_commit rfl fun y0 n0 d0 => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.did trivial (did_commit k1 fun y1 n1 d1 => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.bind (J.does trivial (do_fips (J.does trivial (do_fips (J.pure (J.does trivial (do_h ?_)))))))
  refine J.does trivial (do_reveal rfl rfl rfl ⟨rfl, t2, subset_rfl, first .., rfl, rfl, rfl, fun _ =>
    c1.trans_le ((gain_own 0 _).ge.trans (Nat.le_add_left _ _))⟩ ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (do_reveal k1 rfl rfl ⟨rfl, t2, subset_rfl, one', rfl, rfl, rfl, fun _ => c1.trans_le r1⟩ ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (answers rfl rfl rfl (hp _ rfl) (pairAll rfl rfl) fun w c' β hw hc hβ => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  refine J.does trivial (answers rfl rfl rfl (hp _ rfl) (pairAll rfl rfl) fun w' c'' β' hw' hc' hβ' => ?_)
  try dsimp only [Mem.empty, Mem.afterOffer, Mem.afterOpen, Mem.afterAgree, Mem.afterFinish, Mem.afterCheck,
    Mem.afterCommit, Mem.afterReveal, Mem.afterAnswer, Mem.afterEnter, Mem.afterGive, Mem.afterTake, newKey, Flurry.entered, Key.vouch]
  obtain rfl : w = w' := hw.trans hw'.symm
  obtain rfl : c' = c'' := hc.trans hc'.symm
  obtain rfl : β = β' := hβ.trans hβ'.symm
  refine J.does trivial (do_h (J.does trivial (do_h (J.bind (J.does trivial (do_fips (J.does trivial (do_fips (J.pure (J.pure
    (h _ _ _ ⟨rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, .tail _ (.head _), .head _⟩, ?_⟩)))))))))))
  rintro ⟨e1, e2, e3, e4⟩
  have pk' (o) : (group P π1 π2 piece row).Peak (sampleInBall o) := fun j =>
    (ShortLived.chargeBounds o j).2.trans (Nat.mul_le_mul_right _ e1)
  have two2 : row #({0, 1} : Finset (Fin 3)) = row 2 := rfl
  rw [point, sum01, padsAt, padsAt, if_pos (first ..), if_pos one'] at hc
  dsimp only [Key.row] at n0 n1 hc ⊢
  rw [two2] at n0 n1 hc ⊢
  subst hw hpk
  refine passes_short (e3 _ h0) (e3 _ h1) (e4 _ n0) (e4 _ n1) ht (dec_two e2 ..) rfl ?_
  refine congrArg (· + _) (answers_add (pk' _) (congrArg (fun c => sampleInBall (fv g c)) hc) ?_ ?_)
  · exact (congrArg₂ (fun a b : Share => weight {0, 1} (0 : Fin 3) • a + weight {0, 1} (1 : Fin 3) • b) F0 F1).trans (joined_two ..)
  · rw [if_pos (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)).erase 0 by decide),
      if_pos (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)).erase 1 by decide), hK]; rfl
end Flurry.Wit
