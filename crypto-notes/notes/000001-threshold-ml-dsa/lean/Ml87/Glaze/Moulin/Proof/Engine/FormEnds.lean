import Ml87.Glaze.Moulin.Proof.Engine.FormCalc
import Ml87.Glaze.Moulin.Proof.Engine.FormProg
-- A copy of `Moulin.Proof.Engine.FormEnds`, cut to what is used here, with no constant changed.
open Common Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {c e : ℝ≥0∞} (D : Scene G) (j : Party G)

theorem ends_true (p : Steps G α) : Ends (fun _ => True) p.run := ends_iff.2 fun _ _ => trivial
theorem Ends.and {post post' : α → Prop} {p : Steps G α} (hp : Ends post p.run) (hp' : Ends post' p.run) :
    Ends (fun a => post a ∧ post' a) p.run :=
  ends_iff.2 fun a ha => ⟨ends_iff.1 hp a ha, ends_iff.1 hp' a ha⟩
theorem ends_pure {post : α → Prop} {a : α} (h : post a) : Ends post (pure a : Steps G α).run :=
  fun _ hx => Option.some.inj (Option.mem_def.1 hx) ▸ h
theorem ends_failure {post : α → Prop} : Ends post (failure : Steps G α).run := fun _ hx => nomatch hx
theorem ends_guard (P : Prop) {_ : Decidable P} : Ends (fun _ => P) (guard P : Steps G Unit).run := by
  unfold guard; split
  exacts [ends_pure ‹_›, ends_failure]
theorem ends_bind {mid : α → Prop} {post : β → Prop} {p : Steps G α} {f : α → Steps G β} (hp : Ends mid p.run)
    (hf : ∀ a, mid a → Ends post (f a).run) : Ends post (p >>= f).run := ends_iff.2 fun b hb => by
  obtain ⟨_ | a, ha, hb⟩ := leaf_bind (p := p.run).1 hb
  · exact nomatch leaf_pure.1 hb
  · exact ends_iff.1 (hf a (ends_iff.1 hp a ha)) b hb
def after (n : ℕ) (r : Got G) : Scene G := { D with V := fun f => if f.step = n then r.body.ring f else D.V f }
theorem ends_fly (n : ℕ) (m : Sent G) : Ends (fun r => r.2 = after D n r.1) (D.exchange j n m).run :=
  ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_pure rfl
theorem ends_products (y : Fin 192 → O) (pr : Fin 3 → Fin 256 → ℤ) :
    Ends (fun r => r.2 = after D 3 r.1) (D.products j y pr).run :=
  ends_bind (ends_true _) fun _ _ => ends_bind (ends_fly D j 3 _) fun _ hr => ends_bind (ends_true _) fun _ _ => ends_pure hr
theorem ends_shows {ok : Form → Prop} (σ : Var → Fq) (given : Dealt) (fl : Rounds G β) (n : ℕ) (hf : fl.Within ok n)
    (h : Heard G) (seen : List (Form × Fq)) (hs : ∀ y ∈ seen, ok y.1) :
    Ends (fun x => ∀ y ∈ x.2.2, ok y.1) (D.shows j σ given fl h seen).run := by
  induction fl generalizing n h seen with
  | done b => exact ends_pure hs
  | step toss say v k ih =>
    refine ends_bind (ends_true _) fun r _ => ends_bind (ends_true _) fun _ _ => ih _ _ (hf.2.2 _) _ _ fun y hy => ?_
    exact (List.mem_append.1 hy).elim (hs y) fun hy => hf.2.1 _ (List.of_mem_zip hy).1
attribute [local irreducible] Scene.shows opening toss Ends
theorem ends_middle (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) :
    Ends (fun x => x.2 = { D with c2 := x.2.c2, lane := x.2.lane }) (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine ends_bind (ends_true _) ?_
  rintro ⟨_ | out, h, seen⟩ -
  · exact ends_failure
  · exact ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_pure rfl
theorem form_sum {ι : Type} (s : Finset ι) (c : ι → Fq) (y : ι → Form × Fq) (v : Var) (h : (∑ i ∈ s, c i • y i).1.1 v ≠ 0) :
    ∃ i ∈ s, (y i).1.1 v ≠ 0 := by
  by_contra hn
  refine h (sum_induction _ (fun z : Form × Fq => z.1.1 v = 0) (fun a b ha hb => ?_) rfl fun i hi => ?_)
  · exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
  · exact (congrArg (c i * ·) (not_not.1 fun h' => hn ⟨i, hi, h'⟩)).trans (mul_zero _)
theorem form_add {y y' : Form × Fq} {v : Var} (h : (y + y').1.1 v ≠ 0) : y.1.1 v ≠ 0 ∨ y'.1.1 v ≠ 0 :=
  by_contra fun hn => h ((congrArg₂ (· + ·) (not_not.1 (not_or.1 hn).1) (not_not.1 (not_or.1 hn).2)).trans (add_zero 0))
theorem getD_meets {ok : Form → Prop} (h0 : ok 0) {seen : List (Form × Fq)} (hs : ∀ y ∈ seen, ok y.1) (i : ℕ) :
    ok (seen.getD i 0).1 := by
  by_cases hl : i < seen.length
  · rw [List.getD_eq_getElem _ _ hl]; exact hs _ (List.getElem_mem hl)
  · rw [List.getD_eq_default _ _ (not_lt.1 hl)]; exact h0
theorem shown_pair {L : Layout G} {t : Task G} (hL : L.Fits t) {x : Fin 192 × Cell} (hx : L.Shown t x.1 x.2) {y : Fq} {v : Var}
    (hv : ((one (.inr x), y) : Form × Fq).1.1 v ≠ 0) : v.elim (·.1.val < L.cts) (·.1.val < L.pairs.length) := by
  have : v = .inr x := by_contra fun hne => hv (Pi.single_eq_of_ne hne _)
  rw [this]
  exact hL.shown _ _ hx
theorem lanes_of {ι : Type} (hL : D.L.Fits D.t) (S : Finset (Fin 192 × Cell)) (S' : Finset ι) (c2 : Coin2) (a : Fin 3 → Fin 192 × Cell → Fq)
    (b : Fin 3 → ι → Fq) (x : Fin 192 × Cell → Fq) (y : ι → Form × Fq) {_ : DecidablePred fun z : Fin 192 × Cell => D.L.Shown D.t z.1 z.2}
    (hy : ∀ i v, (y i).1.1 v ≠ 0 → v.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length)) :
    Lanes ⟨D.s, D.t, D.L, D.V, D.c1, c2, fun l => ∑ z ∈ S with D.L.Shown D.t z.1 z.2, a l z • (one (.inr z), x z) +
      ∑ i ∈ S', b l i • y i⟩ := fun _ v hv => by
  obtain hv | hv := form_add hv
  · obtain ⟨z, hz, hv⟩ := form_sum _ _ _ v hv
    exact shown_pair hL (mem_filter.1 hz).2 hv
  · obtain ⟨i, -, hi⟩ := form_sum _ _ _ v hv
    exact hy i v hi
theorem ends_lanes (hL : D.L.Fits D.t) (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) :
    Ends (fun x => Lanes x.2) (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine ends_bind (ends_shows D j σ given _ _ (hL.within _ r.g) _ [] fun _ hy => nomatch hy) ?_
  rintro ⟨_ | out, h, seen⟩ hs
  · exact ends_failure
  refine ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun c _ => ends_pure (lanes_of D hL _ _ _ _ _ _ _ ?_)
  · exact fun _ => getD_meets (ok := fun f => ∀ v, f.1 v ≠ 0 → v.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length))
      (fun _ h => absurd rfl h) hs _
theorem ends_midB (hL : D.L.Fits D.t) {pad : O} (x : FirstDraws G) (getYm : Steps G (Fin 3 → Fin 256 → ℤ)) :
    Ends (fun t => Later D t.D ∧ Lanes t.D) (midB D j pad x getYm).run := by
  unfold midB
  refine ends_bind (ends_true _) fun g _ => ends_bind (ends_true _) fun c _ => ends_bind (ends_fly D j 2 _) ?_
  rintro ⟨r2, D2⟩ (rfl : D2 = after D 2 r2)
  refine ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun ym _ => ends_bind (ends_true _) fun u _ =>
    ends_bind (ends_true _) fun pm _ => ends_bind (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ (rfl : D3 = after _ 3 r3)
  refine ends_bind ((ends_middle _ j _ _ _ _).and (ends_lanes _ j (by exact hL) _ _ _ _)) fun x hx => ends_pure ⟨?_, hx.2⟩
  rw [show x.2 = _ from hx.1]
  exact ⟨rfl, rfl, rfl, fun f hf => by simp only [after, hf]; rfl⟩
theorem rest_later {D D' : Scene G} (hD : Later D D') (m : Field G → O) (k : O × O) : D'.rest D'.V m k = D.rest D.V m k := by
  funext s
  cases s <;> simp only [Scene.rest, hD.1, hD.2.2.2 (.ct _) rfl, hD.2.2.2 (.ka _) rfl, hD.2.2.2 (.kb _) rfl]
theorem Read.later {D D' : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R)
    (hD : Later D D') : Read D' j a m R := by
  obtain ⟨k, hk⟩ := h.rest
  refine ⟨hD.2.1 ▸ hD.2.2.1 ▸ h.fits, h.msg.trans ?_, k, hk.trans (rest_later hD m k).symm⟩
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D'
  obtain ⟨rfl, rfl, rfl, -⟩ : s = D.s ∧ t = D.t ∧ L = D.L ∧ _ := hD
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem good_later {D D' : Scene G} (hD : Later D D') {R : Slot G → O} (h : D.Good R) : D'.Good R := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D'
  obtain ⟨rfl, rfl, rfl, -⟩ : s = D.s ∧ t = D.t ∧ L = D.L ∧ _ := hD
  exact h

def wrap (p : Steps G (Kept G)) : Steps G (Kept G) := OptionT.mk <|
  (fun r => r.1.filter fun kept => ∃ y ∈ r.2, D.Sound y.1 y.2.1 y.2.2 kept) <$> logged p
theorem run_eq (own : Code G) : D.run j own = wrap D (whole D j own) := rfl
theorem worth_wrap {σ : Type} (h : Network G σ) (p : Steps G (Kept G)) (s : σ) (g : Kept G → σ → ℝ≥0∞) :
    worth true h (wrap D p) s g = worth true h.logged p (none, s)
      fun kept w => if ∃ y ∈ w.1, D.Sound y.1 y.2.1 y.2.2 kept then g kept w.2 else 0 := by
  refine (congrArg (mean · _) (flows_map h s _ _)).trans ?_
  rw [flows_logged, mean_map, mean_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | a, u, s'⟩ := r
  · rfl
  · simp only [Option.filter, decide_eq_true_eq, Option.elim_some]; split <;> rfl
theorem keeps_logged {σ : Type} (h : Network G σ) : Keeps h.logged := fun c s r hr => by
  obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact if_pos (.inr (.inr rfl))
theorem logged_stays {σ : Type} (h : Network G σ) (p : PartyProg G α) (y : Log G) (s : σ) :
    ∀ r ∈ (flows true h.logged p (some y, s)).support, r.2.1 = some y := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | coin n k ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih i s r hi
  | ask x k ih =>
    intro r hr
    cases x with
    | draw l => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih i s r hi
    | send m =>
      obtain ⟨i, hi', hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hi'
      exact ih _ r'.2 r hi
theorem Under.wrap {p p' : Steps G (Kept G)} (h : Under c e p p') : Dom c e (Hiding.wrap D p) (Hiding.wrap D p') := fun _ k s g hg => by
  rw [worth_wrap, worth_wrap]
  exact h _ _ (keeps_logged k) _ _ fun a w => by split <;> simp only [hg, zero_le]
theorem fly_mono {σ : Type} (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞) (n : ℕ) (m : Sent G) {f f' : Got G × Scene G → Steps G α}
    (hf : ∀ r ∈ (h m s).support, worth true h (f (r.1, after D n r.1)) r.2 g ≤ worth true h (f' (r.1, after D n r.1)) r.2 g) :
    worth true h (D.exchange j n m >>= f) s g ≤ worth true h (D.exchange j n m >>= f') s g := by
  have hg (c : Prop) (i : Decidable c) (s : σ) (k : Unit → Steps G α) := worth_guard_bind (exact := true) h s g c k
  unfold Scene.exchange
  rw [bind_assoc, bind_assoc, liftM_eq, worth_lift_bind, worth_lift_bind, flows_fly]
  refine mean_mono _ fun r hr => ?_
  rw [bind_assoc, bind_assoc, hg, hg, pure_bind, pure_bind]
  split
  exacts [hf r hr, le_rfl]
theorem rest_after (r : Got G) (m : Field G → O) (k : O × O) :
    (after D 1 r).rest (after D 1 r).V m k = D.rest r.body.ring m k := by
  funext z; cases z <;> rfl
theorem ifGood_pos {m : Field G → O} {r : Got G × Scene G} {keys : O × O} (hk : r.1.rest = some keys)
    (hg : r.2.Good (r.2.rest r.2.V m keys)) (f : (Slot G → O) → Steps G (Kept G)) : ifGood m r f = f (r.2.rest r.2.V m keys) := by
  unfold ifGood guard
  simp only [hk, if_pos hg, pure_bind]
theorem wrap_good {q : Steps G α} (hq : Quiet q.run) (m : α → Field G → O) (f : α → Got G × Scene G → Steps G (Kept G)) :
    Dom 1 0 (wrap D (q >>= fun a => D.exchange j 1 { body.ring := m a } >>= f a))
      (wrap D (q >>= fun a => D.exchange j 1 { body.ring := m a } >>= fun r => ifGood (m a) r fun _ => f a r)) := fun _ k s g hg => by
  rw [worth_wrap, worth_wrap, one_mul, add_zero, worth_bind, worth_bind, worth_quiet _ _ hq, worth_quiet _ _ hq]
  refine mean_mono _ fun o _ => ?_
  obtain _ | a := o
  · exact le_refl (0 : ℝ≥0∞)
  rw [Option.elim_some, Option.elim_some]
  refine fly_mono D j _ _ _ 1 _ fun r hr => ?_
  obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  by_cases hgood : ∃ keys ∈ r'.1.rest, D.Good (D.rest r'.1.body.ring (m a) keys)
  · obtain ⟨keys, hk, hgood⟩ := hgood
    rw [ifGood_pos (keys := keys) hk (by rw [rest_after]; exact hgood)]
  · refine le_of_eq_of_le ((mean_eq_zero_iff _ _).2 ?_) zero_le
    rintro ⟨_ | kept, w⟩ hw
    · rfl
    refine if_neg fun ⟨y, hy, keys, hk, hgood', _⟩ => hgood ?_
    obtain rfl := Option.some.inj ((Option.mem_def.1 hy).symm.trans (logged_stays k _ _ _ _ hw))
    exact ⟨keys, hk, hgood'⟩
theorem below_ifGood (m : Field G → O) (r : Got G × Scene G) (p : Steps G (Kept G)) : Below (ifGood m r fun _ => p) p := by
  unfold ifGood
  cases r.1.rest
  · exact fun _ h _ s g => (worth_failure h s g).trans_le zero_le
  · exact Below.guard _ p
theorem under_ifGood (m : Field G → O) (r : Got G × Scene G) {f f' : (Slot G → O) → Steps G (Kept G)}
    (h : ∀ keys, r.2.Good (r.2.rest r.2.V m keys) → Under c e (f (r.2.rest r.2.V m keys)) (f' (r.2.rest r.2.V m keys))) :
    Under c e (ifGood m r f) (ifGood m r f') := by
  unfold ifGood
  cases r.1.rest
  · exact fun _ h _ s g _ => (worth_failure h s g).trans_le zero_le
  · exact Under.bind_of (ends_guard _) fun _ hg => h _ hg
end Moulin.Engine.Hiding
