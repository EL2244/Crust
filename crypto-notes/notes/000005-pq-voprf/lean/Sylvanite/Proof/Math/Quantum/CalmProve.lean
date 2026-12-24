import Sylvanite.Proof.Math.Quantum.CalmChain
/-! The honest prover reads `2n` challenges and one query stream that passes the grinding test. -/
open ENNReal
namespace Sylvanite.Nizk
open Sylvanite.Comp hiding pure
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

theorem cost_tree [Inhabited D] {w : Q St Msg Leaf D → ℕ} (hl : ∀ i v, w (.inl (.leaf i v)) = 0)
    (hn : ∀ i a b, w (.inl (.node i a b)) = 0) (f) {α}
    {k : (ℕ → D) → Comp _ (Ans St Msg Leaf D X) α} {C : Comp _ (Ans St Msg Leaf D X) α → Prop}
    (hb : ∀ {β} (c : Comp _ (Ans St Msg Leaf D X) β) (g : β → Comp _ _ α), c.Cost w 0 →
      (∀ b, C (g b)) → C (c >>= g)) (hk : ∀ t, C (k t)) :
    C (P.hashLeaves romOracle f >>= fun ds => Merkle.build (fun i a b => romOracle.hash (.node i a b))
      P.logN (fun x => ds.getD x default) >>= k) := by
  let S : Merkle.Sim (Comp _ (Ans St Msg Leaf D X)) (Comp _ (Ans St Msg Leaf D X)) :=
    ⟨fun x _ => x.Cost w 0, fun _ => .pure _ _, fun h h' => h.bind h'⟩
  have z : ∀ {β} {x : Comp _ (Ans St Msg Leaf D X) β}, S.rel x x → x.Cost w 0 := id
  refine hb _ _ (z ?_) fun ds => hb _ _ (z ?_) hk
  · refine sim_mapM S (fun x => ?_) _
    exact (Cost.ask (w := w) (R := Ans St Msg Leaf D X) (Sum.inl (HQ.leaf _ _))).mono (hl ..).le
  · refine S.build (fun i a b => ?_) ..
    exact (Cost.ask (w := w) (R := Ans St Msg Leaf D X) (Sum.inl (HQ.node _ _ _))).mono (hn ..).le

theorem cost_rounds {w : Q St Msg Leaf D → ℕ} {a : ℕ} (hc : ∀ i h, w (.inr (.chal i h)) ≤ a)
    (ha : ∀ i h m, w (.inl (.absorb i h m)) ≤ a) (st x c r h ms xs) :
    (P.rounds romOracle st x c r h ms xs : Comp _ (Ans St Msg Leaf D X) _).Cost w (2 * a * r) := by
  induction r generalizing h ms xs with
  | zero => exact .pure _ _
  | succ r ih =>
    refine Cost.bind' (m := a + 2 * a * r) ((Cost.ask _).mono (hc ..)) (fun y => ?_) (by ring_nf; omega)
    dsimp only
    split
    · exact ((Cost.ask _).mono (ha ..)).bind fun _ => ih ..
    · exact .pure _ _

theorem cost_nonce (h r s) : (P.findNonce romOracle h r s : Comp _ (Ans St Msg Leaf D X) _).Cost
    warm 0 := by
  induction r generalizing s with
  | zero => exact .pure _ _
  | succ r ih =>
    refine Cost.bind (n := 0) (m := 0) (Cost.ask _) fun y => ?_
    split
    exacts [.pure _ _, ih _]

theorem pays_nonce (h r s) : Owes (passes P.grind)
    (P.findNonce romOracle h r s : Comp _ (Ans St Msg Leaf D X) _) 1 := by
  induction r generalizing s with
  | zero => exact .pure _
  | succ r ih =>
    intro t y
    change Owed _ (if P.grind y then _ else _) (t + if P.grind y then 1 else 0) _
    split
    exacts [le_rfl, ih _ _]

theorem cost_verify [DecidableEq D] {w : Q St Msg Leaf D → ℕ} {a b : ℕ}
    (hc : ∀ i h, w (.inr (.chal i h)) ≤ a) (ha : ∀ i h m, w (.inl (.absorb i h m)) ≤ a)
    (hq : ∀ h s, w (.inr (.query h s)) ≤ b) (h0 : ∀ q : HQ St Msg Leaf D, warm (D := D) (.inl q) = 0 → w (.inl q) = 0)
    (st π) : (P.verify romOracle st π : Comp _ (Ans St Msg Leaf D X) _).Cost w
      (2 * a * π.msgs.length + b) := by
  have hh : ∀ q : HQ St Msg Leaf D, warm (D := D) (.inl q) = 0 →
      (romOracle.hash q : Comp _ (Ans St Msg Leaf D X) _).Cost w 0 := fun q e =>
    (Cost.ask (R := Ans St Msg Leaf D X) (Sum.inl q)).mono (h0 q e).le
  have hr : ∀ ms h xs, (Iop.replay romOracle h xs ms : Comp _ (Ans St Msg Leaf D X) _).Cost w
      (2 * a * ms.length) := fun ms => by
    induction ms with
    | nil => exact fun _ _ => .pure _ _
    | cons mi ms ih =>
      intro h xs
      exact Cost.bind' ((Cost.ask (R := Ans St Msg Leaf D X) (Sum.inr (XQ.chal _ _))).mono (hc ..)) (fun x =>
        ((Cost.ask (R := Ans St Msg Leaf D X) (Sum.inl (HQ.absorb _ _ _))).mono (ha ..)).bind fun _ => ih _ _)
        (by simp only [List.length_cons]; ring_nf; omega)
  let S : Merkle.Sim (Comp _ (Ans St Msg Leaf D X)) (Comp _ (Ans St Msg Leaf D X)) :=
    ⟨fun x _ => x.Cost w 0, fun _ => .pure _ _, fun h h' => h.bind h'⟩
  refine Cost.mono (n := 0 + (0 + (2 * a * π.msgs.length + (b + 0)))) (Cost.bind (hh _ rfl) fun _ =>
    Cost.bind (hh _ rfl) fun _ => Cost.bind (hr ..) fun _ =>
    Cost.bind ((Cost.ask (R := Ans St Msg Leaf D X) (Sum.inr (XQ.query _ _))).mono (hq ..)) fun x => ?_) (by omega)
  split
  · exact .pure _ _
  · have z : ∀ {x : Comp _ _ Bool}, S.rel x x → x.Cost w 0 := id
    exact z <| S.bind (sim_mapM S (fun _ => S.bind (hh _ rfl) fun _ => S.pure _) _) fun _ =>
      S.bind (S.root (fun _ _ _ => hh _ rfl) ..) fun _ => S.pure _

theorem passes_le (g : X → Bool) (q : Q St Msg Leaf D) (r) :
    passes g q r ≤ if isQ q then 1 else 0 := by
  rcases q with _ | _ | _ <;> simp only [passes, isQ] <;> first | exact Nat.zero_le _ | skip
  split_ifs <;> simp_all

variable [Inhabited D]

theorem warm_prove (st x c) :
    (P.prove romOracle st x c : Comp _ (Ans St Msg Leaf D X) _).Cost warm (2 * P.n) := by
  refine Cost.bind' (n := 0) (m := 2 * P.n) (Cost.ask _) (fun _ => ?_) (by omega)
  refine cost_tree P (w := warm) (C := (Cost warm · (2 * P.n))) (fun _ _ => rfl) (fun _ _ _ => rfl) _
    (fun c g h h' => h.bind' h' (by omega)) fun t => ?_
  refine Cost.bind' (n := 0) (m := 2 * P.n) (Cost.ask _) (fun _ => ?_) (by omega)
  refine Cost.bind' (m := 0) (cost_rounds P (a := 1) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) ..)
    (fun o => ?_) (by omega)
  split
  · exact .pure _ _
  refine Cost.bind (n := 0) (m := 0) (cost_nonce P ..) fun o => ?_
  split
  · exact .pure _ _
  split <;> exact .pure _ _

theorem pays_prove (st x c) :
    Owes (passes P.grind) (P.prove romOracle st x c : Comp _ (Ans St Msg Leaf D X) _) 1 := by
  let w : Q St Msg Leaf D → ℕ := fun q => if isQ q then 1 else 0
  have hw : ∀ q r, passes (X := X) P.grind q r ≤ w q := passes_le _
  have b : ∀ {β α} (c : Comp _ (Ans St Msg Leaf D X) β) (g : β → Comp _ _ α), c.Cost w 0 →
      (∀ b, Owes (passes P.grind) (g b) 1) → Owes (passes P.grind) (c >>= g) 1 :=
    fun c g h h' => (h.owes hw).bind h'
  refine b _ _ (Cost.ask _) fun _ => cost_tree P (w := w) (C := (Owes (passes P.grind) · 1))
    (fun _ _ => rfl) (fun _ _ _ => rfl) _ b fun t => b _ _ (Cost.ask _) fun _ =>
    b _ _ ((cost_rounds P (a := 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) ..).mono (by simp))
      fun o => ?_
  split
  · exact .pure _
  refine Owes.bind (m := 0) (pays_nonce P _ _ _) fun o => ?_
  split
  · exact .pure _
  split <;> exact .pure _

end Sylvanite.Nizk

namespace Sylvanite.Consts
open Nizk Quantum
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {a ψ zk : ℕ} {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] (RY : Y → Type)

open Classical in
theorem qext_calm (hc : c.Ok) (hn : c.Norms num(level)) (pk : c.Picks)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk) :
    ProofSys.QExt.Calm (P := (C.full c k).cl) (hc.qext R₂ RY C.hashes hn h.thr pk) warm
      (passes (c.tail C.hashes).iop.grind) (2 * (c.μ + 3) + 1)
      (dlCalm Digest Digest (2 ^ num(level))⁻¹ (2 * (c.μ + 3) + 1) c.cv) (cm384 c.cv) := by
  have h₂ : 2 / (Fintype.card K : ℝ≥0∞) ≤ (2 ^ num(level))⁻¹ := by
    rw [NumA.card_K c.basis]; simpa only [Nat.cast_ofNat, Nat.cast_pow] using div_le_inv_of_nat h.ext
  refine Iop.toSys_calm (P := (c.tail C.hashes).iop) (TailA.rbr _ hc.wf (hc.sound hn) h.thr)
    (hc.wf (H := C.hashes)).pos (fun i _ => ?_) h.epsQuery_le _ _ fun _ _ _ h => decide_eq_true h
  rcases i with _ | _ | _ | i
  · rw [TailA.eps, ZMod.card]; exact h.epsDeg_le
  · exact le_rfl
  · refine le_trans ?_ h₂
    rw [TailA.eps, ← one_div]; gcongr; norm_num
  · exact h₂

end Sylvanite.Consts

namespace Sylvanite
open Nizk
open Sylvanite.Comp hiding pure

/-- The weights `c` add up to at most `p` in a proof and `v` in a verification. -/
structure ProofSys.Spare {St Ctx Wit} (P : ProofSys St Ctx Wit) (c : ∀ q, P.R q → ℕ) (p v : ℕ) :
    Prop where
  le : ∀ q r, c q r ≤ 1
  prove : ∀ st ctx w m, Owes c (P.prove st ctx w m) p
  verify : ∀ st ctx π, Owes c (P.verify st ctx π) v

variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

open Classical in
theorem Consts.spare_warm :
    (C.full c k).cl.Spare (fun q _ => warm q) (2 * (c.μ + 3)) (2 * (c.μ + 3)) where
  le := by rintro ((_ | _ | _ | _ | _) | _ | _) _ <;> simp [warm]
  prove st ctx w m t _ :=
    (warm_prove ((c.tail C.hashes).iop.comap (·, ctx)) ..).owed (fun _ _ => le_rfl) t
  verify st ctx π := by
    change Owes _ (if π.msgs.length = c.μ + 3 then _ else _) _
    by_cases h : π.msgs.length = c.μ + 3
    swap; · erw [if_neg h]; exact .pure _
    erw [if_pos h]
    refine Owes.mono ((cost_verify ((c.tail C.hashes).iop.comap (·, ctx)) (w := warm) (a := 1) (b := 0)
      (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ e => e) st π).owes
      fun _ _ => le_rfl) ?_
    erw [h]; omega

open Classical in
theorem Consts.spare_passes : (C.full c k).cl.Spare (passes (c.tail C.hashes).iop.grind) 1 1 where
  le q r := (passes_le _ q r).trans (by split_ifs <;> simp)
  prove st ctx w m t _ := pays_prove ((c.tail C.hashes).iop.comap (·, ctx)) _ _ _ t
  verify st ctx π := by
    change Owes _ (if π.msgs.length = c.μ + 3 then _ else _) _
    by_cases h : π.msgs.length = c.μ + 3
    swap; · erw [if_neg h]; exact .pure _
    erw [if_pos h]
    refine Owes.mono ((cost_verify ((c.tail C.hashes).iop.comap (·, ctx)) (a := 0) (b := 1)
      (w := fun q => if isQ q then 1 else 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => le_rfl) (fun _ _ => rfl) st π).owes (passes_le _)) ?_
    simp

end Sylvanite
