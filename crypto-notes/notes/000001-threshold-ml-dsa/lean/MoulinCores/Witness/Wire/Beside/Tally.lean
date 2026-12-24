import MoulinCores.Witness.Wire.Beside.Steps
import MoulinCores.Witness.Wire.Beside.Coordinator
import MoulinCores.Witness.Wire.Run.Tally

/-! # The sums of the clerk beside a corrupt set, and the hosts under fixed oracles -/
noncomputable section
namespace MoulinCores.Wire.Witness.Beside
open Common Common.KeyOnly Finset Function Classical Relay Outer
open Run (fixed_keeper fixed_early jobAt jobAt_eq lawWith_each_pure Asks)
variable {p : Profile} {R : Rings p} {α : Type}

/-! ## Entries whose senders have all sent -/
section Parts
variable {g : (z : Table R) → z.Val} {C C' S : Finset p.Party} {J : Job R} {ε : ℝ}
/-- All named points are zero. -/
def Blank (J : Job R) : Prop := J.setting.holds = default ∧ J.setting.marks = noMarks R
theorem known_zero (h : Fits C C' J ε) (z : Blank J) (χ : R.Weights) (l : Label) : known C C' J χ l = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have m (t) (a : R.Held t) (x) := Sums.point_mem h.rings.slots (h.within (mem_inter.1 hi).2) t a x
  have w (O) : R.weighted C' O i J.setting.holds 0 = 0 := by
    rw [z.1]; simp only [Rings.weighted, Rings.Outputs.zip, m]
    show Rings.Outputs.mk _ _ _ _ _ _ _ _ = Rings.Outputs.mk _ _ _ _ _ _ _ _
    congr 1 <;> first | exact mul_zero _ | exact funext fun _ => mul_zero _
  have lo (c) : (0 : R.Values).low c = 0 := by
    show (0 : Vec 6 (R.Λ .low)) - 16 * scale c 0 = 0
    rw [scale_zero]; simp
  have ma (c) : (0 : R.Values).masked c = 0 := by
    simp only [Rings.Outputs.masked, show (0 : R.Values).product = 0 from rfl, show (0 : R.Values).gamma = 0 from rfl,
      show (0 : R.Values).mask = 0 from rfl, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  have t (O) : term C' J.setting 0 0 (0, χ) i l O = 0 := by
    cases l with
    | top a n => funext e; simp only [term, w]; exact map_zero _
    | stage a s v => simp only [term, w, lo, ma, Pi.zero_apply, map_zero]; rfl
    | release a v =>
      refine Prod.ext (funext fun u => funext fun n => ?_) (funext fun e => ?_)
      · have e (o : R.Values) : J.setting.holds.zip o (fun _ _ _ => 0) = (0 : R.Values) := rfl
        simp only [term, Rings.blinded, m, z.2, noMarks, Pi.zero_apply, mul_zero, zero_mul, zero_add,
          show ∀ t, (default : R.Held t).2 i = 0 from fun _ => rfl, e]
        have z₁ : (0 : R.Values).top = 0 ∧ (0 : R.Values).point = 0 ∧ (0 : R.Values).mask = 0 ∧ (0 : R.Values).cells = 0 := ⟨rfl, rfl, rfl, rfl⟩
        cases u <;> simp only [Rings.wires, lo, ma, z₁, Rings.Outputs.passes, Pi.zero_apply, mul_zero, sub_zero, sum_const_zero] <;> rfl
      · simp only [term, w, Rings.Outputs.shift, show (0 : R.Values).s₁ = 0 from rfl, scale_zero, Pi.add_apply, Pi.zero_apply, map_zero, add_zero]; rfl
  rw [funext t]
  cases l with
  | top a n => funext e; simp [Label.gather]
  | stage a s v => exact Prod.ext (funext fun e => by simp [Label.gather]) (by simp [Label.gather])
  | release a v => rfl
theorem part_top (h : Fits C C' J ε) (z : Blank J) (hS : S ⊆ p.signers J.setting.crew \ C) (a m) {i : Place}
    (hi : p.openers J.setting.crew (p.slot i) \ C ⊆ S) : topOf J.fixed.lead (∑ j ∈ S, sent g C C' J j (.top a m)) i = J.fixed.arc i := by
  have e := (opens_top (g := g) h a m).1
  rw [known_zero h z, add_zero] at e
  have : ∀ k, (∑ j ∈ S, sent g C C' J j (.top a m)) (i, k) = R.split (J.fixed.arc i - J.fixed.lead i) k := fun k => by
    refine Eq.trans ?_ (congrFun e (i, k))
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_subset hS fun j hj' hj => if_neg fun x => hj (hi (mem_sdiff.2 ⟨x, (mem_sdiff.1 hj').2⟩))
  simp only [topOf, this]
  rw [leftInverse_invFun h.rings.split, add_sub_cancel]
theorem part_low (h : Fits C C' J ε) (z : Blank J) (hS : S ⊆ p.signers J.setting.crew \ C) (a s v) {i : Place} (hs : p.stage (p.slot i) = s)
    (hi : p.openers J.setting.crew (p.slot i) \ C ⊆ S) : (∑ j ∈ S, sent g C C' J j (.stage a s v)).1 i = J.low v.chal i := by
  have e := congrArg (·.1 i) (opens_stage (g := g) h a s v)
  simp only [known_zero h z, add_zero, if_pos hs] at e
  refine Eq.trans ?_ e
  rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_subset hS fun j hj' hj => if_neg fun x => hj (hi (mem_sdiff.2 ⟨x.2, (mem_sdiff.1 hj').2⟩))
theorem part_mask (h : Fits C C' J ε) (z : Blank J) (a v) :
    (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.stage a p.last v)).2 = J.masked v.chal := by
  simpa only [known_zero h z, add_zero, if_true] using congrArg (·.2) (opens_stage (g := g) h a p.last v)
theorem part_release (h : Fits C C' J ε) (z : Blank J) (a) {v} (hv : J.True v) (hb : Passes J v.mask) :
    some (unlocked (fun z => g (.hash z)) J.setting.crew {n | R.keeper J.setting.crew n ∉ C} a v
      (∑ j ∈ p.signers J.setting.crew \ C, sent g C C' J j (.release a v))) = J.verdict C v := by
  simpa only [known_zero h z, add_zero] using opens_release (g := g) h a hv hb
end Parts

/-! ## The hosts -/
variable (H : Bytes → Out) (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (N : Counts) (key : Key) (c : p.Crew)
def signersHost : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C N x B
/-- The signers on the ideal steps. -/
def onSteps := under (withG H (Vault.answer (p := p) key)) (signersHost C N)
def moves : (x : Bytes ⊕ Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × State (R := R))
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move C C' N key x s
/-- The game on messages. -/
def onWire (x : Bytes ⊕ Move R) (s : State (R := R)) := fixed (oracles H g) (moves C C' N key x s)
/-- The clerk beside it. -/
def onClerk := under (onWire H g C C' N key) (clerk C c)

theorem around_eq (A : Adversary p α) : fixed H ((around C N A).serve (keeper key) {}) =
    (lawWith (onSteps H C N key) A ({}, {})).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [fixed_keeper, show around C N A = A.serve (signersHost C N) {} by unfold around; congr 1, lawWith_serve]; rfl
theorem played_eq (A : Adversary p α) : fixed (oracles H g) (played C C' N key (onMessages C c R A)) =
    (lawWith (onClerk H g C C' N key c) A ({}, {}, {}, 0)).map fun r => (r.1, r.2.2) := by
  rw [show played C C' N key (onMessages C c R A) =
    (Prod.fst <$> A.serve (clerk C c) {}).serve (moves C C' N key) ({}, {}, 0) by unfold played onMessages; congr 1, Run.fixed_serve, lawWith_map,
    lawWith_serve, PMF.map_comp]; rfl
theorem onSteps_hash (z s) : onSteps H C N key (.inl z) s = .pure (H z, s) := by
  simp only [onSteps, under, signersHost, lawWith_map, MoulinCores.hash, lawWith_call, withG, PMF.pure_map]
theorem onClerk_hash (z s) : onClerk H g C C' N key c (.inl z) s = .pure (H z, s) := by
  simp only [onClerk, under, clerk, lawWith_map, play, lawWith_call]
  rw [show onWire H g C C' N key (.inl z) s.2 = .pure (H z, s.2) from rfl, PMF.pure_map, PMF.pure_map]

/-- The message of a step. -/
def outcome (s : State (R := R)) : Option ((p.Party × Label) × Request p) → Option (Message R)
  | some ((j, l), r) => some ⟨l, sent g C C' (jobOf key s.1 s.2.1 s.2.2 r l) j l⟩ | none => none
theorem fixed_sending {β : Type} (r : β) (s : State (R := R)) (t) :
    fixed (oracles H g) (sending C C' key r s t) = .pure ((r, outcome g C C' key s t), s) := by
  rcases t with _ | ⟨⟨j, l⟩, q⟩
  · rfl
  · have : fixed (oracles H g) _ = _ := fixed_send g C C' (jobOf key s.1 s.2.1 s.2.2 q l) H j l
    simp only [sending, Threshold.Witness.fixed_map, ← send_job, this, PMF.pure_map]; rfl
theorem onWire_call {x : Call p} {W : Desk R} (hx : W.Admits N x) (V y) : onWire H g C C' N key (.inr (.call x (fun _ => default) (noMarks R))) (W, V, y) =
    (lawWith (withG H (half key)) (Book.step C N x W.book) V).map fun o =>
      let W' := W.note (fun _ => default) (noMarks R) o.1.2 x o.1.1; let s := (W'.1, o.2, noiseAfter V o.2 y x)
      ((o.1.1, outcome g C C' key s (target o.1.2 W'.2)), s) := by
  rw [onWire, moves, move_call, if_pos hx, Threshold.Witness.fixed_bind, fixed_early]
  exact congrArg _ (funext fun o => fixed_sending ..)
theorem onClerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) (s) : onClerk H g C C' N key c (.inr x) (T, s) =
    (onWire H g C C' N key (.inr (.call x (fun _ => default) (noMarks R))) s).map fun o => ((reading C c T x o.1).1, (reading C c T x o.1).2, o.2) := by
  have : clerk C c (.inr x) T = reading C c T x <$> play (.inr (.call x (fun _ => default) (noMarks R))) := by
    cases x with
    | act n y => cases y <;> first | rfl | exact (hx trivial).elim
    | _ => rfl
  simp only [onClerk, under, this, lawWith_map, play, lawWith_call, PMF.map_comp]; rfl
theorem onClerk_ask (n i) (T : Tally R) (s) : onClerk H g C C' N key c (.inr (.act n (.ask i))) (T, s) =
    .pure (some (some (unlocked (fun z => g (.hash z)) c {n | R.keeper c n ∉ C} (n, i) (T.last (n, i)) (T.sum (.release (n, i) (T.last (n, i)))))), T, s) := by
  have look (z : Hash R) (hz : s.1.Answers z) : lawWith (onWire H g C C' N key) (play (.inr (.hash z))) s = .pure (some (g (.hash z)), s) := by
    rw [play, lawWith_call, onWire, moves, move, if_pos hz]; rfl
  have wrap (a v j k) : lawWith (onWire H g C C' N key) ((fun o : Option (Fin (p.f + 1) → R.Λ .pass) => o.getD 0) <$>
      play (.inr (.hash (wrapAt a v j k)))) s = .pure (g (.hash (wrapAt a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (wrapAt a v j k) trivial)).trans (PMF.pure_map ..))
  have lock (a v j k) : lawWith (onWire H g C C' N key) ((fun o : Option (Vec 5 Fq) => o.getD 0) <$>
      play (.inr (.hash (.lock a v j k)))) s = .pure (g (.hash (.lock a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (.lock a v j k) trivial)).trans (PMF.pure_map ..))
  simp only [onClerk, under, clerk, takeOff, lawWith_map, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun _ => wrap .., PMF.pure_bind, lawWith_each_pure _ _ _ _ fun _ => lock .., PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl

end MoulinCores.Wire.Witness.Beside
