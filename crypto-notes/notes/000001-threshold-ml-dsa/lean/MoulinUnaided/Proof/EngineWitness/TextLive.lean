import MoulinUnaided.Proof.EngineWitness.CalmProg
import MoulinUnaided.Proof.EngineWitness.Cube
import MoulinUnaided.Proof.EngineWitness.Text
import MoulinUnaided.Proof.EngineWitness.TextPlain
import MoulinUnaided.Proof.Names.Num
open Moulin.Engine MoulinUnaided.Engine.Witness
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names
open Moulin.Engine (Task Form Cell Heard Layout OnePolynomial)
open MoulinUnaided.Engine.Witness (truly Crew)
variable {G : Engine.Setup} (P : Placing) (φ : Lin →ₗ[Fp] Fp)

def next (V : View) (n : ℕ) : View := V.hear (V.order P n) ((V.order P n).map fun x => φ (V.told x))
def far : ℕ → ℕ → View → View | 0, _, V => V | f + 1, n, V => far f (n + 1) (next P φ V n)
def Upto (n : ℕ) (V : View) : Prop := ∀ x, V.Shows x → x.round V.k < n → V.sh x = φ (V.told x)
variable {P φ} {V : View} {n : ℕ}
theorem next_low (x) (hx : x.round V.k < n) : V.sh x = (next P φ V n).sh x :=
  (if_neg fun h => by have := (mem_order.1 h).2; omega).symm
theorem far_re : ∀ f n (V : View), ∃ s, far P φ f n V = V.re s ∧ ∀ x, x.round V.k < n → V.sh x = s x
  | 0, _, V => ⟨V.sh, rfl, fun _ _ => rfl⟩
  | f + 1, n, V => let ⟨s, e, h⟩ := far_re f (n + 1) (next P φ V n)
    ⟨s, e, fun x hx => (next_low x hx).trans (h x (Nat.lt_succ_of_lt hx))⟩
theorem upto_next (h : Upto φ n V) : Upto φ (n + 1) (next P φ V n) := fun x hx hn => by
  have hn : x.round V.k ≤ n := Nat.le_of_lt_succ hn
  have low := next_low (P := P) (φ := φ) (V := V) (n := n)
  have hx' := (shows_re low hn).2 hx
  refine .trans ?_ ((near_same (φ := φ) (φ' := φ) low rfl (fun _ => rfl) fun _ => rfl).told hx' hn fun _ _ => rfl)
  rcases hn.eq_or_lt with e | e
  · have m := mem_order (P := P).2 ⟨hx', e⟩
    have l := List.idxOf_lt_length_of_mem m
    show ite _ _ _ = _
    rw [if_pos m, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]
  · exact (next_low x e).symm.trans (h x hx' e)
theorem upto_far : ∀ f n (V : View), Upto φ n V → Upto φ (n + f) (far P φ f n V)
  | 0, _, _, h => h
  | f + 1, n, V, h => by rw [far, add_comm f, ← add_assoc]; exact upto_far f _ _ (upto_next h)
theorem steps_live {val g y} (dst) (f : ℕ) : ∀ n (V : View) (h : Heard G), 4 ≤ n → (∀ x, onL val (P.form V.k x) = φ x) →
    (n = 4 → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => (far P φ f n V).sh (.Y l)) y) → (n ≤ 10 → 10 < n + f → (far P φ f n V).Goods) →
    (n ≤ 5 → 5 < n + f → (far P φ f n V).Cubes) →
    (truly val g y (steps P dst f n V) h).1 ≠ none := by
  induction f with
  | zero => intro n V h _ _ _ _ _; rw [steps, truly]; exact Option.some_ne_none _
  | succ f ih =>
    intro n V h hn he hY hG hC
    have e : ((V.order P n).map (P.form V.k ∘ V.told)).map (fun f => f.on val + f.2) = (V.order P n).map fun x => φ (V.told x) := by
      rw [List.map_map]; exact List.map_congr_left fun x _ => by rw [comp_apply, comp_apply, ← onL_apply, he]
    obtain ⟨s, es, hs⟩ := far_re (P := P) (φ := φ) f (n + 1) (next P φ V n)
    rw [steps, truly]
    dsimp only
    rw [e, ← next, if_pos]
    · exact ih (n + 1) _ _ (by omega) he (fun h => by omega) (fun h1 h2 => hG (by omega) (by omega))
        fun h1 h2 => hC (by omega) (by omega)
    refine ⟨fun h4 ρ hρ => ?_, fun h10 => ?_, fun h5 => ?_⟩
    · have := hY h4 ρ hρ
      rw [far, es] at this
      rw [if_pos (by rw [h4, Option.mem_def.1 hρ]; rfl), funext fun l => hs (.Y l) (by show 4 < _; omega)]
      exact this
    · have gd := hG h10.le (by omega)
      rw [far, es] at gd
      have e (c) := hs (.good c) (by show 10 < _; omega)
      exact ⟨fun c hc => by simpa only [e] using gd.1 c hc, fun hk => by simpa only [View.goods, e] using gd.2 hk⟩
    · have gd := hC h5.le (by omega)
      rw [far, es] at gd
      have e (i) := hs (.cube i) (by show 5 < _; omega)
      exact fun hk i => by simpa only [e] using gd hk i

theorem root_one : root 1 = 1 := by
  obtain ⟨h1, h2⟩ := root_spec 1
  rw [mul_one] at h1 h2
  rcases mul_self_eq_one_iff.1 h2 with h | h
  · exact h
  · rw [h] at h1; exact absurd h1 (by decide +kernel)
def minus : States Unit := ⟨fun _ _ => -1, fun _ => 0⟩
theorem good_one (hA : () ∈ Aux minus V) (hq : ∀ s, s.Uses V.k → V.sq s = 1) {c : Cand} (hc : c.Uses V.k) :
    minus.φ V.k () (V.less (.good c)) = 1 := by
  have sq : V.Squares := fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩
  have hs : Sound (minus.φ V.k ()) (V.num (.cand c)) := sound_num hA hc sq (by
    rintro _ ⟨p, rfl⟩
    show V.sq _ = _
    rw [hq (numS (.cand c) p) hc, φ_sign minus (s := numS (.cand c) p) hc, φ_name minus (x := .sign (numS (.cand c) p)) hc]
    simp [minus])
  have b (p) : minus.φ V.k () ((V.num (.cand c)).bit p) = 0 := by
    show minus.φ V.k () (V.bit (numS (.cand c) p)) = 0
    rw [View.bit, View.sign, map_smul, map_add, map_smul, φ_one, hq (numS (.cand c) p) hc, root_one,
      φ_name minus (x := .sign (numS (.cand c) p)) hc]
    simp [minus]
  have seg := seg_segs hA (c := .good c) hc (seg_start hs Moulin.P)
  have lead : ∀ r ≤ 5, ∃ x l, V.segs (.good c) r = x :: l ∧ minus.φ V.k () x.1 = 1 ∧ minus.φ V.k () x.2 = 0 := by
    intro r hr
    induction r with
    | zero =>
      have w := hs.2 (21 : Fin 22)
      rw [b, zero_mul] at w
      refine ⟨(V.num (.cand c)).segment Moulin.P (Fin.last 21), _,
        by rw [View.segs, View.start, List.finRange_succ_last, List.reverse_append]; rfl, ?_⟩
      unfold Num.segment
      rw [show Fin.ofNat 4 (Moulin.P / 4 ^ (Fin.last 21).val) = 3 by decide +kernel]
      simp [sum_filter, Fin.sum_univ_four, φ_one, b, w]
    | succ r ih =>
      obtain ⟨x, l, e, h1, h2⟩ := ih (by omega)
      rw [segs_succ (V := V) _ ⟨r, hr⟩, e]
      rcases l with _ | ⟨y, l⟩
      · exact ⟨x, [], rfl, h1, h2⟩
      obtain ⟨p0, p1⟩ := round_both hA (c := .good c) hc ⟨r, hr⟩ (j := 0) e (seg r (by omega) x (by simp [e]))
        (seg r (by omega) y (by simp [e]))
      refine ⟨_, _, by rw [View.round], by simp only [map_add, h1, p0, h2, zero_mul, add_zero], ?_⟩
      dsimp only
      split_ifs with hl
      exacts [map_zero _, by rw [p1 hl, h2, zero_mul]]
  obtain ⟨x, l, e, h, -⟩ := lead 5 le_rfl
  rw [View.less, e]; exact h
theorem lives {t : Engine.Task G} (ht : t.Ok) (hP : P.Ok (kindOf t)) (r) :
    MoulinUnaided.Engine.Witness.Lives t (P.layout (kindOf t) r t.to) := by
  refine ⟨fun _ => -1, fun D g x hD e1 e2 hz => ?_⟩
  let X : Crew G := ⟨fun j => ⟨x j, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => (0, 0, 1, 0), g⟩
  have hv : X.val D = D.L.exact fun _ => -1 := congrArg _ hz
  have poly ρ := Calm.one_poly X hD (ρ := ρ)
  subst e1
  show (X.ran D).1 ≠ none
  have hg : D.t.to.isSome = true → X.g0 D = X.g := fun h => if_pos h
  let V₀ := P.view (kindOf D.t) r (X.shown D) (X.g0 D)
  let φ := minus.φ (kindOf D.t) ()
  have hq (s) (hs : s.Uses (kindOf D.t)) : V₀.sq s = 1 := by
    show X.shown D _ _ = 1
    rw [Crew.shown, if_pos (by rw [e2]; exact ⟨s, hs, rfl⟩), hv]
    exact (neg_mul_neg _ _).trans (one_mul _)
  have he (f) : onL (X.val D) (P.form (kindOf D.t) f) = φ f := by
    rw [hv, e2]; exact form_ev P hP _ f
  obtain ⟨sh, es, -⟩ := far_re (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (by
      have : x.round (kindOf D.t) ≤ (kindOf D.t).last := (flight_le hx).2
      show x.round (kindOf D.t) < _; omega)
  rw [Calm.ran_eq, program, e2, run_eq,
    if_pos (show V₀.Squares from fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩)]
  refine steps_live (φ := φ) _ _ 4 V₀ _ le_rfl he (fun _ ρ hρ => ?_) (fun _ _ => ?_) fun _ _ => ?_ <;> rw [es]
  · have ky : (kindOf D.t).Deals := by
      unfold kindOf
      cases e : D.t.kind <;> simp [Task.to, e, Kind.Deals] at hρ ⊢
    have h0 := hg (by rw [Option.mem_def.1 hρ]; rfl)
    have := poly ρ hρ
    rw [e2, ← h0, ← funext (told_Y (V := V₀.re sh) (g := X.g0 D) ht r _ _ rfl rfl)] at this
    rw [← h0, funext fun l => (all (.Y l) ky).trans (he _).symm]
    exact this
  · have gd (c) (hc : c.Uses (kindOf D.t)) : sh (.good c) = 1 :=
      (all (.good c) hc).trans (good_one (V := V₀.re sh) (fun m hm => all _ hm) hq hc)
    refine ⟨fun c hc => .inr (gd c hc), fun hk => ?_⟩
    rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (gd (.key c) hk)]
    simp
  · exact cubes_of (Z := minus) (V := V₀.re sh) (ω := ()) (fun m hm => all _ hm) all fun _ _ => neg_ne_zero.2 one_ne_zero
theorem programs : Programs := fun _ _ _ r ht hP => ⟨plain ht hP r, lives ht hP r⟩
end Moulin.Proof.Wit
