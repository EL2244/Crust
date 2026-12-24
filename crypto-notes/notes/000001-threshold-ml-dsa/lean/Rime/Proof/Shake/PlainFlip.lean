import Rime.Proof.ExpandA.Hide
import Rime.Proof.ExpandA.Math
import Rime.Proof.Shake.PlainSpec
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Shake.Plain
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Wide Rime.Wide.Hid
variable {I Q α Z β τ : Type} {R : Q → Type} {V : Z → Type}
theorem lazy_not (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) : ∀ T, lazy ν ((!·) <$> p) T = (lazy ν p T).map (!·) := by
  induction p with
  | ret a => exact fun _ => (PMF.pure_map ..).symm
  | draw q k ih => exact fun T => (congrArg q.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    intro T
    show lazy ν (.ask z fun r => (!·) <$> k r) T = _
    cases c : T z with
    | some v => rw [lazy_ask_some _ c, lazy_ask_some _ c]; exact ih v T
    | none => rw [lazy_ask_none _ c, lazy_ask_none _ c, PMF.map_bind]; exact congrArg _ (funext fun v => ih v _)
theorem not_true (q : PMF Bool) : ((q.map (!·)) true).toReal = 1 - (q true).toReal := by
  have e : (q.map (!·)) true = q false := by simp [PMF.map_apply, tsum_fintype]
  have s : q true + q false = 1 := by simpa [tsum_fintype] using q.tsum_coe
  have := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _), ENNReal.toReal_one] at this
  rw [e]; linarith
theorem turn_over {a b x e : ℝ} (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hx : 0 ≤ x) (he : 0 ≤ e) (h : Near (1 - a) (1 - b) x e) :
    b ≤ a + ((√(1 + e) + x) ^ 2 - 1) := by
  have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt (by linarith)] at u
  have : √(1 - b + e) ≤ √(1 + e) := Real.sqrt_le_sqrt (by linarith)
  rw [add_sq, Real.sq_sqrt (by linarith)]
  nlinarith
def kept : (z : Spot ⊕ Z) → Prog (Spot ⊕ Z) (Kept V) (With V z)
  | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret
theorem flip (ν : (z : Z) → PMF (V z)) {o : Q → Bool} {f : Prog (Spot ⊕ Z) (With V) (I × τ)}
    {h : (x : Q) → τ → Prog (Spot ⊕ Z) (With V) (R x × τ)} {l : α → τ → Prog (Spot ⊕ Z) (With V) Bool} {w N : ℕ} (ne : Nonempty τ)
    (one : ∀ x s, o x → ∃ (z : Spot ⊕ Z) (m : With V z → R x), h x s = .ask z fun r => .ret (m r, s))
    (first : Law.Calls Sum.isLeft f w) (step : ∀ x s, ¬ o x → Law.Calls Sum.isLeft (h x s) w) (last : ∀ a s, Law.Calls Sum.isLeft (l a s) w)
    {A : I → Prog Q R α} {v : Gains} (pos : Pos v) (b : v.Bounds o A) (n : Sends o A N) :
    (lazy (laws (fun _ => unif Wide.Full) ν) ((play f h l A).via kept) (fun _ => none) true).toReal ≤
      (lazy (laws (fun _ => unif Wide.Stream) ν) (play f h l A) (fun _ => none) true).toReal + gap v (w * (N + 2)) := by
  have T := tools
  let l' a s := (!·) <$> l a s
  let L := toHide o f h l'
  have prof (c : Hide.Call Z (Spot ⊕ Z) → Bool) (hc : ∀ z, c (.ask z)) : L.Profile o c id := fun x s hx => by
    obtain ⟨z, m, e⟩ := one x s hx
    refine ⟨m <$> Hid.route true z, ?_, fun _ => ⟨hc _, le_rfl, fun _ => trivial⟩⟩
    show (h x s).via (Hid.route (o x)) = _
    rw [e, show o x = true from hx]; rfl
  have steps (c : Hide.Call Z (Spot ⊕ Z) → Bool) (k : ℕ) (hl : ∀ z, (c (.look z)).toNat ≤ k) (hs : ∀ z, c (.send z) = false) :
      L.Steps o (onBelow c) (fun _ => True) (k * w) := by
    have up {γ : Type} {p : Prog (Spot ⊕ Z) (With V) γ} (hp : Law.Calls Sum.isLeft p w) :
        Law.Calls (onBelow c) (p.via (Hid.route false)) (k * w) :=
      calls_via hp fun
        | .inl _ => ⟨(hl _).trans (le_of_eq (mul_one k).symm), fun _ => trivial⟩
        | .inr z => ⟨by show (c (.send z)).toNat ≤ _; simp [hs], fun _ => trivial⟩
    refine ⟨fun _ => spends_of (up first) (leaves_true _), fun x s hx _ => spends_of ?_ (leaves_true _),
      fun a s _ => up (Law.calls_map.2 (last a s))⟩
    show Law.Calls _ ((h x s).via (Hid.route (o x))) _
    rw [show o x = false from Bool.eq_false_iff.2 hx]; exact up (step x s hx)
  have own c k hl hs := (T.owns _ _ _ _ _ _ _ _ L _ _ A N n).1 _ _ (steps c k hl hs)
  have gains c ha (hl : ∀ z, c (.look z) = false) hs := (T.passes _ _ _ _ _ _ _ _ L _ _ _ (prof c ha)).1 ne A v 0
    (by simpa only [zero_mul] using own c 0 (fun z => by simp [hl]) hs) b
  have looks (c : Hide.Call Z (Spot ⊕ Z) → Bool) (ha : ∀ z, c (.ask z) = false) (hs : ∀ z, c (.send z) = false) :
      Law.Calls c (L.run A ()) (w * (N + 2)) := by
    have := (T.passes _ _ _ _ _ _ _ _ L _ _ _ (prof (!c ·) fun z => by simp [ha])).2.1 A _
      (own _ 1 (fun _ => Bool.toNat_le _) fun z => by simp [hs]) ()
    simpa only [Bool.not_not, one_mul] using this
  have near := T.hides _ _ _ _ (L.run A) _ _ (1 / 2 ^ 1400) (by positivity) (gains _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (looks _ (fun _ => rfl) fun _ => rfl) _ _ (Hid.host ν) (fun a _ => pure a) (host_ok _) (host_hidden _ (by positivity) Wide.facts.2.2)
  have rv b : (L.run A ()).via (answers b) = _ := run_via o f h l' A b
  have pl : play f h l' A = (!·) <$> play f h l A := by simp only [play, l', _root_.map_bind]
  rw [Hid.chance_eq, Hid.chance_eq, bind_pure, bind_pure, rv, rv, law_true _ T, law_false _ T, pl, Hop.via_map, lazy_not, lazy_not, not_true,
    not_true] at near
  have le (q : PMF Bool) : (q true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have p := (pos 1 (w * (N + 2))).1 (1 / 2 ^ 1400) (by positivity)
  refine turn_over (le _) ENNReal.toReal_nonneg (le _) p.1 p.2.1 ?_
  convert near using 5
  all_goals rfl
end Rime.Shake.Plain
