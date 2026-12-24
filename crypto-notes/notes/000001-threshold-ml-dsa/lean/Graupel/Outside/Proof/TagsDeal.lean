import Graupel.Outside.Proof.Signatures
import Common.Hops.Proof.LawVal
/-! # Tags: the deal and the two games in one form -/
noncomputable section
namespace Graupel.Outside
open Common Classical Finset Function
open scoped ENNReal
variable {S α Y : Type}

abbrev Pairs (Y : Type) := Member → Party → Y
/-- The values of a at the pairs in P, and of b at the others. -/
def mix (P : Member → Party → Prop) (a b : Pairs Y) : Pairs Y := fun e i => if P e i then a e i else b e i
theorem mean_mix [Fintype Y] [Nonempty Y] (P : Member → Party → Prop) (f : Pairs Y → ℝ≥0∞) :
    mean (unif (Pairs Y)) (fun a => mean (unif (Pairs Y)) fun b => f (mix P a b)) = mean (unif (Pairs Y)) f := by
  let e : Pairs Y × Pairs Y ≃ Pairs Y × Pairs Y := Involutive.toPerm (fun y => (mix P y.1 y.2, mix P y.2 y.1)) fun y => by
    ext e i <;> by_cases h : P e i <;> simp [mix, h]
  have := mean_unif_equiv e fun y => f y.1
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (congrArg _ (funext fun a => mean_const _ (f a)))
theorem mean_pair [Fintype Y] [Nonempty Y] (e : Member) (i : Party) (f : Y → ℝ≥0∞) :
    mean (unif (Pairs Y)) (fun a => f (a e i)) = mean (unif Y) f :=
  (mean_unif_at e fun g : Party → Y => f (g i)).trans (mean_unif_at i f)
theorem mean_curry [Fintype Y] [Nonempty Y] (f : Pairs Y → ℝ≥0∞) :
    mean (unif (Member × Party → Y)) (fun w => f (curry w)) = mean (unif (Pairs Y)) f := mean_unif_congr (Equiv.curry _ _ _) f
/-- The table of G with the keys K at the pairs in P and the entries h at the pairs in Q, on the strings r. -/
def tab (P : Member → Party → Prop) (r K : Pairs Key) (Q : Member → Party → Prop) (h : Pairs Digest) : Tab G.Ans
  | .key s e i => if P e i ∧ s = r e i then some (K e i) else none
  | .entry s e i => if Q e i ∧ s = r e i then some (h e i) else none
def dealCalls (P : Member → Party → Prop) (r : Pairs Key) : Prog G G.Ans (Pairs (Key × Digest)) :=
  each 256 fun e => each 128 fun i => if P e i then do
    pure (← call (G.key (r e i) e i), ← call (G.entry (r e i) e i)) else pure (0, 0)
abbrev Records := Pairs Digest × Pairs (Key × Key) × (Party → Member → Key × Key)
def records (r : Pairs Key) (y : Pairs (Key × Digest)) : Records :=
  (fun e i => (y e i).2, fun e i => (r e i, (y e i).1), fun i e => (r e i, (y e i).1))
def dealt (P : Member → Party → Prop) (r K : Pairs Key) (h : Pairs Digest) : Records :=
  (mix P h 0, fun e i => (r e i, mix P K 0 e i), fun i e => (r e i, mix P K 0 e i))
theorem dealTags_eq (P : Member → Party → Prop) :
    dealTags P = sample (unif (Pairs Key)) >>= fun r => dealCalls P r >>= fun y => pure (records r y) := rfl
theorem dealCalls_tab (P : Member → Party → Prop) (r K : Pairs Key) (h : Pairs Digest) :
    lawWith (ro G.dist) (dealCalls P r) (tab P r K P h) = .pure (fun e i => (mix P K 0 e i, mix P h 0 e i), tab P r K P h) := by
  refine lawWith_each_pure _ _ _ _ fun e => lawWith_each_pure _ _ _ _ fun i => ?_
  by_cases hP : P e i
  · rw [if_pos hP, lawWith_call_seq, ro_some (z := G.key (r e i) e i) (v := K e i) _ (by simp [tab, hP]), PMF.pure_bind, lawWith_call_seq,
      ro_some (z := G.entry (r e i) e i) (v := h e i) _ (by simp [tab, hP]), PMF.pure_bind]
    simp [mix, hP]
  · simp [mix, hP]
theorem early_keys (P : Member → Party → Prop) (r : Pairs Key) (p : Prog G G.Ans α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro G.dist) p fun _ => none) (fun y => φ y.1) = mean (unif (Pairs Key)) fun K =>
      mean (lawWith (ro G.dist) p (tab P r K (fun _ _ => False) 0)) fun y => φ y.1 := by
  rw [← mean_curry]
  refine (fill_early G.dist (fun x : Member × Party => G.key (r x.1 x.2) x.1 x.2) (fun _ v => v) (fun _ => (PMF.map_id _).symm)
    (fun w A => tab (fun e i => (e, i) ∈ A) r (curry w) (fun _ _ => False) 0) _ (fun w => ?_) (fun w A x a hx => ?_)
    (fun w A x hx => by simp [tab, hx]) p φ {x | P x.1 x.2}).trans
    (congrArg _ (funext fun w => by simp only [mem_filter, mem_univ, true_and]))
  · funext z; cases z <;> simp [tab]
  · funext z
    by_cases hz : z = G.key (r x.1 x.2) x.1 x.2
    · subst hz; simp [tab]
    · rw [update_of_ne hz]
      cases z with
      | entry => rfl
      | key s e i =>
        by_cases he : (e, i) = x
        · subst he
          have : s ≠ r e i := fun h => hz (by rw [h])
          simp [tab, this]
        · simp [tab, he]
theorem early_entries (P : Member → Party → Prop) (r K : Pairs Key) (p : Prog G G.Ans α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro G.dist) p (tab P r K (fun _ _ => False) 0)) (fun y => φ y.1) = mean (unif (Pairs Digest)) fun h =>
      mean (lawWith (ro G.dist) p (tab P r K P h)) fun y => φ y.1 := by
  rw [← mean_curry]
  refine (fill_early G.dist (fun x : Member × Party => G.entry (r x.1 x.2) x.1 x.2) (fun _ v => v) (fun _ => (PMF.map_id _).symm)
    (fun w A => tab P r K (fun e i => (e, i) ∈ A) (curry w)) _ (fun w => ?_) (fun w A x a hx => ?_)
    (fun w A x hx => by simp [tab, hx]) p φ {x | P x.1 x.2}).trans
    (congrArg _ (funext fun w => by simp only [mem_filter, mem_univ, true_and]))
  · funext z; cases z <;> simp [tab]
  · funext z
    by_cases hz : z = G.entry (r x.1 x.2) x.1 x.2
    · subst hz; simp [tab]
    · rw [update_of_ne hz]
      cases z with
      | key => rfl
      | entry s e i =>
        by_cases he : (e, i) = x
        · subst he
          have : s ≠ r e i := fun h => hz (by rw [h])
          simp [tab, this]
        · simp [tab, he]
/-- The deal's keys and entries are uniform, and stand in the table. -/
theorem deal_early (P : Member → Party → Prop) (k : Records → Prog G G.Ans α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro G.dist) (dealTags P >>= k) fun _ => none) (fun y => φ y.1) =
      mean (unif (Pairs Key)) fun r => mean (unif (Pairs Key)) fun K => mean (unif (Pairs Digest)) fun h =>
        mean (lawWith (ro G.dist) (k (dealt P r K h)) (tab P r K P h)) fun y => φ y.1 := by
  rw [dealTags_eq, LawfulMonad.bind_assoc, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun r => ?_)
  rw [early_keys P r]
  refine congrArg _ (funext fun K => ?_)
  rw [early_entries P r K]
  refine congrArg _ (funext fun h => ?_)
  rw [LawfulMonad.bind_assoc, lawWith_seq, dealCalls_tab, PMF.pure_bind]; rfl

variable (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party)
/-- The answers, if the tag of e for i on s is val e i s. -/
def valued (val : Member → Party → S → Key) : (c : (tagged tag pair).Use) → Prog G G.Ans c.Ans
  | .label z => call z
  | .vouch e s => pure fun i => if pair e i then some (val e i s) else none
  | .test e i s w => pure (pair e i ∧ w = val e i s)
theorem valued_congr {val val' : Member → Party → S → Key} (h : ∀ e i s, pair e i → val e i s = val' e i s) :
    valued tag pair val = valued tag pair val' := by
  funext c
  cases c with
  | label => rfl
  | vouch e s => exact congrArg pure (funext fun i => by by_cases hp : pair e i <;> simp [hp, h])
  | test e i s w => exact congrArg pure (propext (and_congr_right fun hp => by rw [h e i s hp]))
/-- The run of the forger from a table. -/
def run (X : (tagged tag pair).Forger) (val : Member → Party → S → Key) (d : Records) (T : Tab G.Ans) :=
  lawWith ((tagged tag pair).hostOf (valued tag pair val)) (X ((tagged tag pair).shown (· ∈ bad) (· ∈ C) d)) (([], []), T)
theorem tagged_eq (X : (tagged tag pair).Forger) : (tagged tag pair).forged bad C X =
    (mean (unif (Pairs Key)) fun r => mean (unif (Pairs Key)) fun K => mean (unif (Pairs Digest)) fun h =>
      mean (run tag pair bad C X (fun e i s => tag (K e i) (e, i, s)) (dealt pair r K h) (tab pair r K pair h))
        fun y => ind (y.2.1.False bad C)).toReal := by
  rw [Vouchers.forged_eq]
  refine congrArg _ ((deal_early pair _ ind).trans ?_)
  refine congrArg _ (funext fun r => congrArg _ (funext fun K => congrArg _ (funext fun h => ?_)))
  have e : (tagged tag pair).answer (dealt pair r K h) = valued tag pair fun e i s => tag (K e i) (e, i, s) := by
    rw [← valued_congr tag pair (val := fun e i s => tag (mix pair K 0 e i) (e, i, s)) fun e i s hp => by simp [mix, hp]]
    funext c; cases c <;> rfl
  rw [e]
  exact Vouchers.mean_run _ _ _ _ (·.False bad C) ind
/-- The pair of an honest evaluator and an honest signer. -/
abbrev Hid (e : Member) (i : Party) : Prop := e ∉ bad ∧ i ∉ C
abbrev Open (e : Member) (i : Party) : Prop := pair e i ∧ ¬ Hid bad C e i
def prfValue (d : Records) (e : Member) (i : Party) (s : S) : Prog (TagInput S ⊕ G) (Two (fun _ => Key) G.Ans) Key :=
  if Hid bad C e i then call (Sum.inl (e, i, s)) else pure (tag (d.2.1 e i).2 (e, i, s))
def prfAnswer (d : Records) : (c : (tagged tag pair).Use) → Prog (TagInput S ⊕ G) (Two (fun _ => Key) G.Ans) c.Ans
  | .label z => call (Sum.inr z)
  | .vouch e s => each 128 fun i => if pair e i then some <$> prfValue tag bad C d e i s else pure none
  | .test e i s w => if pair e i then (w = ·) <$> prfValue tag bad C d e i s else pure False
def withEntries (h : Pairs Digest) (d : Records) : Records := (fun e i => if pair e i ∧ Hid bad C e i then h e i else d.1 e i, d.2)
theorem toTagPrf_eq (X : (tagged tag pair).Forger) : toTagPrf bad C tag pair X = aside G.dist
    (((dealTags (Open pair bad C)).via fun z => call (Sum.inr z)) >>= fun d => sample (unif (Pairs Digest)) >>= fun h =>
      (X ((tagged tag pair).shown (· ∈ bad) (· ∈ C) (withEntries pair bad C h d))).serve
        ((tagged tag pair).noting (prfAnswer tag pair bad C d)) ([], []) >>= fun r => pure (decide (r.2.False bad C))) := by
  unfold toTagPrf
  refine congrArg (aside G.dist) (bind_congr fun d => bind_congr fun h => ?_)
  refine congrArg (fun f => (X _).serve ((tagged tag pair).noting f) ([], []) >>= fun r => pure (decide (r.2.False bad C)))
    (funext fun c => ?_)
  cases c <;> rfl
theorem prfAnswer_filled (f : TagInput S → Key) (d : Records) (c : (tagged tag pair).Use) :
    (prfAnswer tag pair bad C d c).via (filled f) =
      valued tag pair (fun e i s => if Hid bad C e i then f (e, i, s) else tag (d.2.1 e i).2 (e, i, s)) c := by
  have v (e i s) : (prfValue tag bad C d e i s).via (filled f) =
      pure (if Hid bad C e i then f (e, i, s) else tag (d.2.1 e i).2 (e, i, s)) := by
    unfold prfValue; split <;> rfl
  cases c with
  | label z => rfl
  | vouch e s =>
    refine (via_each _ _).trans (Eq.trans (congrArg (each 128) (funext fun i => ?_)) (each_pure _))
    split
    · rw [via_map, v]; rfl
    · rfl
  | test e i s w =>
    simp only [prfAnswer, valued]; split
    · rename_i hp; rw [via_map, v]; exact congrArg Prog.ret (propext (and_iff_right hp).symm)
    · rename_i hp; exact congrArg Prog.ret (propext (iff_of_false id fun h => hp (And.left h)))
theorem fixed_toTagPrf (X : (tagged tag pair).Forger) (f : TagInput S → Key) :
    mean (fixed f (toTagPrf bad C tag pair X)) (fun b => ind (b = true)) =
      mean (unif (Pairs Key)) fun r => mean (unif (Pairs Key)) fun K => mean (unif (Pairs Digest)) fun h =>
        mean (unif (Pairs Digest)) fun h' =>
          mean (run tag pair bad C X (fun e i s => if Hid bad C e i then f (e, i, s) else tag (K e i) (e, i, s))
            (withEntries pair bad C h' (dealt (Open pair bad C) r K h)) (tab (Open pair bad C) r K (Open pair bad C) h))
            fun y => ind (y.2.1.False bad C) := by
  rw [toTagPrf_eq, mean_fixed_aside, via_bind, via_via]
  rw [show (fun z => (call (Sum.inr z) : Prog (TagInput S ⊕ G) (Two (fun _ => Key) G.Ans) _).via (filled f)) = call from rfl, via_self]
  refine (deal_early _ _ fun b => ind (b = true)).trans ?_
  refine congrArg _ (funext fun r => congrArg _ (funext fun K => congrArg _ (funext fun h => ?_)))
  rw [via_bind, via_sample, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun h' => ?_)
  rw [via_bind, via_serve]
  have e : (fun c b => ((tagged tag pair).noting (prfAnswer tag pair bad C (dealt (Open pair bad C) r K h)) c b).via (filled f)) =
      (tagged tag pair).noting (valued tag pair fun e i s => if Hid bad C e i then f (e, i, s) else tag (K e i) (e, i, s)) := by
    funext c b
    rw [Vouchers.noting, via_map, prfAnswer_filled, valued_congr tag pair fun e i s hp => ?_]; · rfl
    by_cases hh : Hid bad C e i
    · simp only [if_pos hh]
    · simp only [if_neg hh, dealt, mix, if_pos (And.intro hp hh)]
  rw [e]
  refine (Vouchers.mean_run _ _ _ _ (fun b => decide (b.False bad C)) fun b => ind (b = true)).trans ?_
  simp only [decide_eq_true_eq]; rfl
theorem served_fixed {Z K : Type} {V : Z → Type} (ν : (e : Empty) → PMF (Nothing e)) (g : K → (z : Z) → V z) (k : K) (D : Prog Z V α) (T) :
    lazy ν (D.serve (fun c k => pure (g k c, k)) k >>= fun r => pure r.1) T = fixed (g k) D := by
  induction D with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext ih)
  | ask x f ih => exact ih _
theorem chance_real (D : Prog (TagInput S) (fun _ => Key) Bool) : (tagPrf tag true).chance (fun _ => D) =
    (mean (unif (Pairs Key)) fun K => mean (fixed (fun c => tag (K c.1 c.2.1) c) D) fun b => ind (b = true)).toReal := by
  rw [tagPrf, Hop.chance_on, ← mean_ind_eq]
  refine congrArg _ ((mean_bind _ _ _).trans (congrArg _ (funext fun K => congrArg (mean · _) ?_)))
  exact served_fixed _ (fun (K : Pairs Key) (c : TagInput S) => tag (K c.1 c.2.1) c) K D _
theorem chance_ideal (D : Prog (TagInput S) (fun _ => Key) Bool) : (tagPrf tag false).chance (fun _ => D) =
    (mean (lazy (fun _ => unif Key) D fun _ => none) fun b => ind (b = true)).toReal := by
  rw [tagPrf, Hop.chance_on, ← mean_ind_eq]
  refine congrArg (fun p => (mean (lazy (fun _ => unif Key) p fun _ => none) fun b => ind (b = true)).toReal) ?_
  show D.serve (fun c u => (·, u) <$> call c) () >>= (fun r => pure r.1) = D
  rw [serve_still, via_self]; simp
end Graupel.Outside
