import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.BoxJoinWait
import Rime.Proof.Box.ManyJoinLaw
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample each_unif mean_each_map mean_each_pair)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {κ κ' α β : Type} (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
def close (o : Option (Open ρ)) : PMF (Option (Plan ρ)) :=
  o.elim (pure none) fun q => (each ρ.K fun k => (q k).2.map ((q k).1, ·)).map some
abbrev laid (t : Front ρ W (Wait ρ W)) : PMF (At W → Option (Plan ρ)) := piPMF fun c => close (t.x.plan c)
abbrev fill (t : Front ρ W (Wait ρ W)) (q : At W → Option (Plan ρ)) : Front ρ W (Staged ρ W) := put t ⟨t.x.img, q⟩
def hide (t : Front ρ W (Wait ρ W)) : PMF (Front ρ W (Staged ρ W)) := (laid t).map (fill t)
theorem flags_law (h : 1 ≤ ρ.M) (H : Finset (Fin ρ.n)) : (each ρ.n fun j => if j ∈ H then Constants.coin ρ.rate else pure false) =
    (unif (Fin ρ.n → Fin (2 ^ 128))).map fun b j => decide (j ∈ H) && Ideal.heads ρ (b j) := by
  refine ext_mean fun F => ?_
  rw [mean_map, ← each_unif, ← mean_each_map (fun _ => unif (Fin (2 ^ 128))) fun j r => decide (j ∈ H) && Ideal.heads ρ r]
  refine congrArg (mean · F) (congrArg _ (funext fun j => ?_))
  by_cases e : j ∈ H
  · simp only [e, if_true, decide_true, Bool.true_and]; exact (heads_law h).symm
  · simp only [e, if_false, decide_false, Bool.false_and]; exact (PMF.map_const ..).symm
omit [Fintype Cn] [Nonempty Cn] in
theorem planned_law (h : 1 ≤ ρ.M) (t : Front ρ W (Wait ρ W)) (q a u p) (F : Plan ρ → ℝ≥0∞) :
    mean (planned O .peeled (fill t q) a u p) F = mean (unif (Coins ρ)) fun b =>
      mean (each ρ.K fun k => (one O t a k (u k) (p k) (b k)).2.map ((one O t a k (u k) (p k) (b k)).1, ·)) F := by
  simp only [mean_each_map]
  rw [← each_unif, ← mean_each_pair (fun _ => unif _) (fun k b => (one O t a k (u k) (p k) b).2)
    fun k b z => ((one O t a k (u k) (p k) b).1, z)]
  refine congrArg (mean · F) (congrArg _ (funext fun k => ext_mean fun Φ => ?_))
  rcases p k with _ | y
  · simp [one]
  · simp only [Option.elim_some, planLaw, reduceCtorEq, or_self, if_false, flag, flags_law h, mean_map, mean_bind, one]
    refine congrArg _ (funext fun b => ?_)
    by_cases e : ∀ j ∈ honest a.S, Ideal.heads ρ (b j)
    · rw [if_pos fun j hj => by simp [hj, e j hj], if_pos e]; simp only [sumOf, mean_map]; rfl
    · rw [if_neg fun k => e fun j hj => by simpa [hj] using k j hj, if_neg e]; simp
theorem split_law {K : ℕ} (P : Fin K → PMF (Option α)) (E : Fin K → Prop) (Φ : (Fin K → Option α) → (Fin K → Option α) → ℝ≥0∞) :
    mean (each K P) (fun v => Φ (fun k => if E k then v k else none) v) =
    mean (each K fun k => if E k then P k else pure none) fun z => mean (each K fun k => if E k then pure (z k) else P k) (Φ z) := by
  have a := mean_each_map P (fun k v => (if E k then v else none, v)) fun w => Φ (fun k => (w k).1) fun k => (w k).2
  have b := mean_each_pair (fun k => if E k then P k else pure none) (fun k z => if E k then pure z else P k) (fun _ z v => (z, v))
    fun w => Φ (fun k => (w k).1) fun k => (w k).2
  refine a.symm.trans (Eq.trans (congrArg (mean · _) (congrArg _ (funext fun k => ext_mean fun Ψ => ?_))) b)
  by_cases e : E k <;> simp [e]
theorem laid_update (t s' : Front ρ W (Wait ρ W)) (c : At W) (q : Open ρ) (e : s'.x.plan = update t.x.plan c (some q))
    (Φ : (At W → Option (Plan ρ)) → ℝ≥0∞) : mean (laid s') Φ =
    mean (each ρ.K fun k => (q k).2) fun v => mean (laid t) fun y => Φ (update y c (some fun k => ((q k).1, v k))) := by
  have u : (fun c' => close (s'.x.plan c')) = update (fun c' => close (t.x.plan c')) c (close (some q)) :=
    funext fun c' => by rw [e]; exact apply_update (fun _ => close) t.x.plan c (some q) c'
  rw [laid, u, mean_update, close, Option.elim_some, mean_map, mean_each_map]
theorem shows_law (t : Front ρ W (Wait ρ W)) (n tk mu i a x) (q : Open ρ)
    (F : (Call.ask n tk mu : Call ρ W).Reply × Front ρ W (Staged ρ W) → ℝ≥0∞) :
    mean (each ρ.K fun k => (q k).2.map ((q k).1, ·)) (fun w => mean (laid t) fun v =>
      let b := t.book.give n a (.inl (tk, mu)) (fun k => (w k).1 i) x
      F (some (some fun k => ((w k).1 i, if b.Released a (.inl (tk, mu)) k then (w k).2 else none)),
        ⟨t.k, t.asked, t.img, t.shares, t.lost, b, t.x.img, update v (tk, mu) (some w)⟩)) =
    mean (showsLaw t n tk mu i a x q) fun z => mean (hide (showsMk t n tk mu i a x q z).2) fun s =>
      F ((showsMk t n tk mu i a x q z).1, s) := by
  simp only [showsLaw, showsMk, hide, mean_map, mean_each_map]
  rw [split_law (fun k => (q k).2) _ fun z v => mean (laid t) fun y => F (some (some fun k => ((q k).1 i, z k)),
    ⟨t.k, t.asked, t.img, t.shares, t.lost, _, t.x.img, update y (tk, mu) (some fun k => ((q k).1, v k))⟩)]
  refine congrArg _ (funext fun z => ?_)
  let b := t.book.give n a (.inl (tk, mu)) (fun k => (q k).1 i) x
  let Q : Open ρ := fun k => ((q k).1, if b.Released a (.inl (tk, mu)) k then pure (z k) else (q k).2)
  let s' : Front ρ W (Wait ρ W) := { t with book := b, x := { t.x with plan := update t.x.plan (tk, mu) (some Q) } }
  exact (laid_update t s' (tk, mu) Q rfl fun q' => F (some (some fun k => ((q k).1 i, z k)), fill s' q')).symm
theorem swap {X : Type} (π : PMF X) (p : PMF β) {G : β → X → ℝ≥0∞} {G' : β → ℝ≥0∞} (h : ∀ b, mean π (G b) ≤ G' b) :
    mean π (fun q => mean p fun b => G b q) ≤ mean p G' := (mean_comm ..).trans_le (mean_mono _ fun b _ => h b)
theorem common_put (x : Call ρ W) (s : Front ρ W κ) (y : κ') :
    common C' x (put s y) = (fun r => (r.1, put r.2 y)) <$> common C' x s := by
  have m {γ : Type} (p : D ρ W γ) : (·, put s y) <$> p = (fun r => (r.1, put r.2 y)) <$> ((·, s) <$> p) := by
    rw [Functor.map_map]
  cases x with
  | f _ | gm _ => exact m _
  | ct tk mu | digits tk mu _ | offset tk mu _ => exact m _
  | tries => rfl
  | deal img => show pure _ = pure _; unfold Front.deal; split_ifs <;> rfl
  | load i E =>
    show pure _ = pure _
    obtain ⟨k, a, im, sh, l, b, x⟩ := s
    rcases im with _ | im
    · rfl
    · simp only [Front.load]; split_ifs <;> rfl
  | activate tk total lists => rfl
  | commit i S => rfl
  | ask n tk mu => rfl
  | askOff n ct c => rfl
theorem fixed_leaves {Q : α → Prop} (g : (z : Sp W) → SV W Cn z) {p : SP W Cn α} (l : Leaves Q p) :
    ∀ a ∈ (fixed g p).support, Q a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; exact l
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (l c) b hc
  | ask z k ih => exact ih _ (l _)
theorem keep_step (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) (t : Front ρ W (Wait ρ W)) (w : SP W Cn (x.Reply × Front ρ W (Wait ρ W)))
    (hw : ∀ q, (staging C' O .peeled x (fill t q)).via route = (fun r => (r.1, fill r.2 q)) <$> w)
    (hl : Leaves (fun r => r.2.x.plan = t.x.plan) w) (F) :
    mean (hide t) (fun s => mean (fixed g ((staging C' O .peeled x s).via route)) F) ≤
      mean (fixed g w) fun r => mean (hide r.2) fun s => F (r.1, s) := by
  simp only [hide, mean_map, hw, Core.Join.fixed_map]
  refine (mean_comm ..).trans_le (mean_mono _ fun r hr => ?_)
  have e : laid r.2 = laid t := by simp only [laid, fixed_leaves g hl r hr]
  rw [e]
theorem common_fill (x : Call ρ W) (t : Front ρ W (Wait ρ W)) (q) :
    (common C' x (fill t q)).via route = (fun r => (r.1, fill r.2 q)) <$> (common C' x t).via (route (Cn := Cn)) := by
  rw [show common C' x (fill t q) = _ from common_put C' x (put t ()) (⟨t.x.img, q⟩ : Staged ρ W),
    show common C' x t = _ from common_put C' x (put t ()) t.x, Common.via_map, Common.via_map, Functor.map_map]
theorem common_plans (x : Call ρ W) (t : Front ρ W (Wait ρ W)) :
    Leaves (fun r => r.2.x.plan = t.x.plan) ((common C' x t).via (route (Cn := Cn))) := by
  rw [show common C' x t = _ from common_put C' x (put t ()) t.x, Common.via_map]
  exact leaves_map _ fun _ => rfl
theorem common_step (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) (t : Front ρ W (Wait ρ W)) (get : At W → SP W Cn (Coins ρ))
    (hs : ∀ s, staging C' O .peeled x s = common C' x s) (hw : waiting C' O get x t = (common C' x t).via route) (F) :
    mean (hide t) (fun s => mean (fixed g ((staging C' O .peeled x s).via route)) F) ≤
      mean (fixed g (waiting C' O get x t)) fun r => mean (hide r.2) fun s => F (r.1, s) := by
  rw [hw]
  exact keep_step C' O g x t _ (fun q => (congrArg (Prog.via route) (hs _)).trans (common_fill C' x t q)) (common_plans C' x t) F
theorem reply_step (h : 1 ≤ ρ.M) (g : (z : Sp W) → SV W Cn z) (t : Front ρ W (Wait ρ W)) (n tk : Fin W.qC) (mu : Dig)
    (i : Fin ρ.n) (a : Slot ρ W) (u : Mixes ρ) (x : Fin ρ.K → Bytes) (p : Fin ρ.K → Option Pick) (F) :
    mean (laid t) (fun q => mean (fixed g ((sample (reply O .peeled (fill t q) n tk mu i a u x p) : D ρ W _).via route)) F) ≤
      mean (fixed g (late O (fun _ => sample (unif _)) t n tk mu i a u x p)) fun r => mean (laid r.2) fun q => F (r.1, fill r.2 q) := by
  simp only [via_sample, fixed_sample]
  by_cases full : (a.full t.x.img tk).isSome
  · have r (q) : reply O .peeled (fill t q) n tk mu i a u x p = ((q (tk, mu)).elim (planned O .peeled (fill t q) a u p) pure).map
        fun w => (some (some fun k => ((w k).1 i, if (t.book.give n a (.inl (tk, mu)) (fun k => (w k).1 i) x).Released a
          (.inl (tk, mu)) k then (w k).2 else none)), ⟨t.k, t.asked, t.img, t.shares, t.lost,
          t.book.give n a (.inl (tk, mu)) (fun k => (w k).1 i) x, t.x.img, update q (tk, mu) (some w)⟩) := if_pos full
    have l : late O (fun _ => sample (unif _)) t n tk mu i a u x p = (t.x.plan (tk, mu)).elim
        (sample (unif (Coins ρ)) >>= fun b => let q := fun k => one O t a k (u k) (p k) (b k)
          showsMk t n tk mu i a x q <$> sample (showsLaw t n tk mu i a x q))
        fun q => showsMk t n tk mu i a x q <$> sample (showsLaw t n tk mu i a x q) := if_pos full
    simp only [r, l, mean_map]
    have key := shows_law t n tk mu i a x
    simp only [hide, mean_map] at key
    rw [laid, ← update_eq_self (tk, mu) fun c => close (t.x.plan c), mean_update]
    rcases e : t.x.plan (tk, mu) with _ | q
    · simp only [close, Option.elim_none, mean_pure', update_self, update_idem, Core.Join.fixed_bind, fixed_sample, mean_bind,
        planned_law O h]
      refine (mean_comm ..).trans_le (mean_mono _ fun b _ => ?_)
      rw [Core.Join.fixed_map, fixed_sample, mean_map]
      exact ((mean_comm ..).trans (key _ F)).le
    · simp only [close, Option.elim_some, mean_map, update_self, update_idem, Option.elim, mean_pure']
      rw [Core.Join.fixed_map, fixed_sample, mean_map]
      exact (key q F).le
  · have r (q) : reply O .peeled (fill t q) n tk mu i a u x p = (tosses ρ.rate p).map fun f =>
        (some (some fun k => (f k, none)), ⟨t.k, t.asked, t.img, t.shares, t.lost, t.book.note n (.inl (tk, mu)) f, t.x.img, q⟩) :=
      if_neg full
    have l : late O (fun _ => sample (unif _)) t n tk mu i a u x p = (fun f => (some (some fun k => (f k, none)),
        { t with book := t.book.note n (.inl (tk, mu)) f })) <$> sample (tosses ρ.rate p) := if_neg full
    simp only [r, l, Core.Join.fixed_map, fixed_sample, mean_map]
    exact (mean_comm ..).le
theorem mix_step (h : 1 ≤ ρ.M) (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) (t : Front ρ W (Wait ρ W)) (F) :
    mean (hide t) (fun s => mean (fixed g ((staging C' O .peeled x s).via route)) F) ≤
      mean (fixed g (waiting C' O (fun _ => sample (unif _)) x t)) fun r => mean (hide r.2) fun s => F (r.1, s) := by
  have im : imageLaw ρ .peeled t.k.A = unif _ := if_neg (by decide)
  cases x
  case commit i S =>
    refine keep_step C' O g _ t _ (fun q => ?_) ?_ F
    · have hf : (fill t q).fresh i S = t.fresh i S := rfl
      simp only [staging, waiting, im, hf]
      rcases t.fresh i S with _ | n
      · rfl
      · simp only [Common.via_bind, Common.map_bind]
        refine congrArg _ (funext fun b => ?_)
        cases b
        · simp only [Bool.false_eq_true, if_false, Common.via_map, Functor.map_map]; rfl
        · rfl
    · simp only [waiting]
      rcases t.fresh i S with _ | n
      · exact rfl
      · exact fun b => by cases b; exacts [leaves_map _ fun _ => rfl, rfl]
  case askOff n ct c =>
    refine keep_step C' O g _ t _ (fun q => ?_) ?_ F
    · have hf : ((fill t q).book.mayOff n ct).filter (fun _ => ¬ (fill t q).lost) =
          (t.book.mayOff n ct).filter fun _ => ¬ t.lost := rfl
      simp only [staging, waiting, hf]
      rcases (t.book.mayOff n ct).filter fun _ => ¬ t.lost with _ | ⟨i, S⟩
      · rfl
      · simp only [Common.via_bind, Common.map_bind]
        refine congrArg _ (funext fun b => ?_)
        cases b
        · simp only [Bool.false_eq_true, if_false, Common.via_map, Functor.map_map]; rfl
        · rfl
    · simp only [waiting]
      rcases (t.book.mayOff n ct).filter fun _ => ¬ t.lost with _ | ⟨i, S⟩
      · exact rfl
      · exact fun b => by cases b; exacts [leaves_map _ fun _ => rfl, rfl]
  case ask n tk mu =>
    simp only [hide, mean_map]
    rcases hm : (t.book.may n tk mu).filter (fun _ => ¬ t.lost) with _ | ⟨i, a⟩
    · simp only [staging, waiting, fill, put, hm, Common.via_pure, Core.Join.fixed_pure, mean_pure']
      exact le_rfl
    simp only [staging, waiting, fill, put, hm, Common.via_bind, Core.Join.fixed_bind, mean_bind]
    refine swap _ _ fun r => ?_
    rcases r with _ | u
    · simp only [Option.elim_none, Common.via_pure, Core.Join.fixed_pure, mean_pure']; exact le_rfl
    simp only [Option.elim_some, Common.via_bind, via_sample, Core.Join.fixed_bind, fixed_sample, mean_bind]
    refine swap _ _ fun b => ?_
    cases b
    swap
    · simp only [if_true, Common.via_pure, Core.Join.fixed_pure, mean_pure']; exact le_rfl
    simp only [Bool.false_eq_true, if_false, Common.via_bind, Core.Join.fixed_bind, mean_bind]
    refine swap _ _ fun p => ?_
    exact reply_step O h g t n tk mu i a u p.1 p.2 F
  all_goals exact common_step C' O g _ t _ (fun _ => rfl) rfl F
theorem opening_put (exact guard) (x : κ) (y : κ') :
    (opening exact guard y : D ρ W _) = (fun r => (r.1, put r.2 y)) <$> opening exact guard x := rfl
theorem mean_pi_pure {ι : Type} [Fintype ι] (a : α) (F : (ι → α) → ℝ≥0∞) : mean (piPMF fun _ => pure a) F = F fun _ => a := by
  refine (mean_congr _ fun q hq => congrArg F (funext fun c => ?_)).trans (mean_const ..)
  by_contra e
  exact hq (prod_eq_zero (mem_univ c) (PMF.pure_apply_of_ne _ _ e))
theorem mixes (G : Given) (h : 1 ≤ ρ.M) (B : Caller ρ W) :
    (staged C' O .peeled).chance B ≤ (waits C' O fun _ => sample (unif _)).chance B := by
  rw [staged, ← on_via route (keep (Cn := Cn) G)]
  refine mix_le hide (fun g F => ?_) (fun g x t F => mix_step C' O h g x t F) (fun g a t => ?_) B
  · rw [fixed_route, fixed_route, opening_put true (Both ρ) () (⟨fun _ => .mute, fun _ => none⟩ : Staged ρ W),
      opening_put true (Both ρ) () (⟨fun _ => .mute, fun _ => none⟩ : Wait ρ W)]
    simp only [Core.Join.fixed_map, mean_map, hide, laid, close, Option.elim_none, mean_pi_pure]
    exact le_rfl
  · rw [hide, mean_map]; exact le_of_eq_of_le (by rfl) (mean_const ..).le
end Rime.Mldsa87.Box.Join
