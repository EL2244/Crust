import Moulin.Proof.Chain.WitLive
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Witness.Runs.ReqRun
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem ended_on_curve {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Find.Agree t o)
    {out : Outputs Affine} (r₃ : Broadcast G) (hb : ∀ x k, Below (if · then t.plan.kept else 0) (out.shared x k)) (x : Output) :
    OnCurve t (fun j => (t.plan.ended t out r₃).out j (o j) x) fun c => ∀ k, (c k).1 = read (Find.totals t o) (out.shared x k) := by
  obtain ⟨cp, hcp⟩ := Find.points_onCurve hG ht hn hA
  have hs : ∀ j ∈ t.parties, j ∈ t.dealtTo true := fun j hj => by simpa [Task.dealtTo, hn] using hj
  refine ⟨fun m k => ((out.shared x k).linear (keptOf (cp true m)) + if m = 0 then out.shared x k 0 else 0, match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (cp true m k).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (cp true m (2816 * candidateOf t r₃ τ + k)).2 else 0
    | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
      if k < n.2 then (cp true m (n.1 + k)).2 else 0
    | .tagTest => if t.attempts = 0 ∧ k < 112 then (cp true m (2629 + k)).2 else 0
    | _ => 0), fun j hj => funext fun k => Prod.ext ?_ ?_, fun k => ?_⟩
  · rw [curve_fst, ← held_curve, ← hcp true j (hs j hj)]
    refine hb x k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rfl
  · rw [curve_snd]
    cases x <;> simp only [Plan.ended, hcp true j (hs j hj), curve_snd, mul_zero, sum_const_zero] <;> split_ifs <;> simp
  · show (out.shared x k).linear (keptOf (cp true 0)) + (if (0 : ℕ) = 0 then out.shared x k 0 else 0) = _
    rw [if_pos rfl, ← show out.shared x k (keptOf (cp true 0)) = (out.shared x k).linear (keptOf (cp true 0)) + out.shared x k 0 from
      congrFun (AffineMap.decomp (out.shared x k)) _,
      Find.totals_eq hG ht hn hcp]
    refine hb x k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rfl

variable {y : Vals} {v : Dealt}

theorem sign_sg0 (hv : ∀ n < 36616, seen v n = sg0 n) (hy : ∀ n < 30984, (y n).1 = v false n ^ 2) {n : ℕ} (hn : n < 30984) :
    makeSignAt y v n = -1 := by
  have h := hv n (by omega)
  rw [seen_sign _ hn, sg0, sgTail, if_pos hn] at h
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy n hn, h, sign_neg_root]

theorem digit3_one : digit3 1 = 1 := digit3_of (by simp [tritOf, cubeRoot])
theorem keyAt_sg0 (hv : ∀ n < 36616, seen v n = sg0 n) (_hy : ∀ n < 30984, (y n).1 = v false n ^ 2) : keyAt y v = 0 := by
  have h (j : ℕ) (hj : j < 5632) : v true (33 + j) = 1 := by
    have := hv (30984 + j) (by omega)
    rwa [seen_cube, sg0, sgTail, if_neg (by omega)] at this
  have d (i : ℕ) (hi : i < 2816) : digit9 v i = 4 := Fin.ext (by
    simp only [digit9, h _ (show 2 * i < 5632 by omega), h _ (show 2 * i + 1 < 5632 by omega), digit3_one]; rfl)
  rw [← Chain.key_zero]
  exact congrArg keyOf (Prod.ext (funext fun i => d _ (by have := i.2; omega)) (funext fun i => d _ (by have := i.2; omega)))

theorem qmNat_sg0 (hv : ∀ n < 36616, seen v n = sg0 n) (hy : ∀ n < 30984, (y n).1 = v false n ^ 2) {c : ℕ} (hc : c < 1536) :
    qmNat y v c = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have hj' := mem_range.1 hj
  unfold bitNat
  rw [sign_sg0 hv hy (by omega), if_neg neg_one_ne_one, mul_zero]

theorem plain_zero (r : Row) (k : ℕ) : (MoulinMajority.cut (2944, 0) (keyAndGram r 0) k).1 = 0 := by
  rw [cut_fst, plain_fst]
  simp [flat, nth, Moulin.Proof.gram, Chain.paired_zero]

theorem making_bare (r : Row) (kept e : ℕ → Affine) :
    (keygenProgram r kept e).Gives fun out => out.shared .wideMask = 0 ∧ out.shared .pad = 0 := by
  unfold keygenProgram
  dsimp only
  refine gives_bind _ ?_
  rintro ⟨⟨tied, gm, x1⟩, gates⟩
  dsimp only
  exact gives_bind _ fun _ => gives_bind _ fun _ => .done ⟨rfl, rfl⟩

theorem OnCurve.of {t : Task G} {x x' : Party G → Vals} {P P' : Vals → Prop} (h : OnCurve t x P) (e : ∀ j ∈ t.parties, x' j = x j)
    (hP : ∀ c, P c → P' c) : OnCurve t x' P' := by
  obtain ⟨C, hC, h0⟩ := h
  exact ⟨C, fun j hj => (e j hj).trans (hC j hj), hP _ h0⟩

attribute [local irreducible] keygenProgram in
theorem zero_out : ZeroOut := by
  intro G t ρ o l i κ pad own hG htm ht hA hR hd hsg hpad hown
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have e : Task.plan t = ⟨30984, 6151, 13171, 2741, 44305, 5665, fun e _ => keygenProgram t.row (cell true) e⟩ := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [e]
  have hrun : ∀ a b, t.plan.program a b = keygenProgram t.row (cell true) a := fun a b => by rw [e]
  obtain ⟨r₂, out, -, rfl, hsq, hb, hgives, hsem⟩ := pass_sem planned hG ht hn hA hR hd
  rw [hsig] at hsq
  rw [hrun] at hgives hsem
  have hy : ∀ n < 30984, (r₂.sum n).1 = Find.totals t o false n ^ 2 := fun n hn => (hsq n hn).1
  have hroot : Rooted r₂.sum (Find.totals t o) := fun n hn =>
    ⟨by rw [hy n hn]; exact pow_ne_zero 2 (hsq n hn).2, by rw [hy n hn, sq]⟩
  obtain ⟨ys, P, hP, -, hval⟩ := hsem _ (semMake (G.params t.committee) r₂.sum (Find.totals t o))
  have hval := (hval hroot).2 hP
  obtain ⟨hw, hp⟩ := hgives _ (making_bare _ _ _)
  have hf : ∀ x, x ≠ Output.pad → ∀ j ∈ t.parties, own j x = (t.plan.ended t out r₂).out j (o j) x := fun x hx j hj => by
    rw [hown j hj, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
  have hc := ended_on_curve hG ht hn hA r₂ hb
  refine ⟨(hc .key).of (hf _ (by intro h; cases h)) fun c h k => ?_, (hc .quotient).of (hf _ (by intro h; cases h)) fun c h k => ?_,
    (hc .testBits).of (hf _ (by intro h; cases h)) fun c h => ?_, (hc .seedCoin).of (hf _ (by intro h; cases h)) fun _ _ => trivial,
    (hc .tieMask).of (hf _ (by intro h; cases h)) fun _ _ => trivial, (hc .macKeys).of (hf _ (by intro h; cases h)) fun _ _ => trivial,
    (hc .tagTest).of (hf _ (by intro h; cases h)) fun _ _ => trivial, ?_, fun j hj => ?_⟩
  · rw [h, hval]
    show (MoulinMajority.cut (2944, 0) (keyAndGram _ (keyAt _ _)) k).1 = 0
    rw [keyAt_sg0 hsg hy, plain_zero]
  · rw [h, hval]
    show nth (fun c : Fin 1536 => ((qmNat _ _ c : ℕ) : Moulin.Fp)) k = 0
    unfold nth
    split_ifs with hk
    · exact (congrArg (Nat.cast : ℕ → Moulin.Fp) (qmNat_sg0 hsg hy hk)).trans Nat.cast_zero
    · rfl
  · rw [h, h, hval, hval]
    simp only [withSpare, idealVal, keyAt_sg0 hsg hy, Chain.bits_zero]
    exact ⟨by simp [nth], by simp [nth]⟩
  · rw [← hpad]
    refine sum_congr rfl fun j hj => ?_
    rw [hown j (dealers_subset t hj), Pi.add_apply, Pi.single_eq_same]
    have h0 : (t.plan.ended t out r₂).out j (o j) .pad = 0 := funext fun k => by
      show (t.plan.eval t j (o j) (out.shared .pad k), (0 : Fq)) = 0
      rw [hp]; rfl
    rw [h0, zero_add]
  · rw [hf _ (by intro h; cases h) j hj]
    funext k
    show (t.plan.eval t j (o j) (out.shared .wideMask k), (0 : Fq)) = 0
    rw [hw]; rfl
end MoulinHelped.Witness
