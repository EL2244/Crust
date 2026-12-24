import MoulinMajority.Sealed.Identify.Proof.SeekEnd
/-! # A false sum that opens costs a search -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V} {g g' : Pinned G}

abbrev cw (z : Cell G ⊕ Ora) : ℕ := (covers z).toNat
def fare : Svc G → ℕ | .want _ (.close ..) | .want _ (.pub (.cover ..)) | .ask _ => 1 | _ => 0
theorem pay_stiff (z : Cell G ⊕ Ora) : Pay cw (stiff g g' z) (cw z) fun _ => True := by
  by_cases c : covers z
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z
    any_goals cases c
    cases x <;> first | cases c | skip
    rw [show stiff g g' _ = _ from stiff_cover g g' ..]; unfold pin; split
    exacts [.ret trivial, .ask _ id le_rfl fun _ => trivial]
  · rw [stiff_plain g g' c]; exact .ret trivial
theorem pay_look (c : Cell G) {n} (h : cw (.inl c) ≤ n) : Pay cw (look c) n fun _ => True := .ask (Sum.inl c) id h fun _ => trivial
theorem pay_mark (s : Mid G) (l a b v) : Pay cw (s.mark l a b v) 0 fun _ => True := by unfold Mid.mark; split <;> exact pay_look _ le_rfl
theorem pay_list {γ : Type} {f : γ → Low G α} (h : ∀ a, Pay cw (f a) 0 fun _ => True) (l : List γ) : Pay cw (l.mapM f) 0 fun _ => True := by
  simpa using (Pay.mapM (n := 0) l fun a _ => h a).mono le_rfl fun _ _ => trivial
theorem pay_tag (s : Mid G) (S l j i v) : Pay cw (tag s S l j i v) 0 fun _ => True := by
  unfold tag; split
  · exact Pay.bind (m := 0) (pay_list (fun _ => pay_mark ..) _) fun _ _ => Pay.bind (m := 0) (pay_look _ le_rfl) fun _ _ => .ret trivial
  · exact pay_mark ..
theorem pay_pivoted (x : Svc G) (s : Mid G) : Pay cw (pivoted x s) (fare x) fun _ => True := by
  have one (x : Point G) {n} (h : cw (.inl (.base x)) ≤ n) : Pay cw ((·, s) <$> s.ask false x) n fun _ => True := by rw [ask_plain]; exact .map _ (pay_look _ h)
  cases x with
  | ora z | side z => exact .ask (Sum.inr z) _ le_rfl fun _ => trivial
  | ask x => exact one x (Bool.toNat_le _)
  | key | hedge => exact .ret trivial
  | want i x =>
    cases x with
    | ora z => exact .ask (Sum.inr z) _ le_rfl fun _ => trivial
    | hash | nonce | seeds => exact .map _ (pay_look _ le_rfl)
    | pub x => exact one x (by cases x <;> exact le_rfl)
    | runKey => exact .map _ (by split <;> exact pay_look _ le_rfl)
    | tag => exact .map _ (by unfold Mid.echo; split <;> exact pay_look _ le_rfl)
    | check =>
      simp only [pivoted, mid, Mid.want]; split
      exacts [.map _ (by unfold Mid.echo; split <;> exact pay_look _ le_rfl), .ret trivial]
    | due => rw [pivoted]; split; exacts [.ret trivial, .map _ (pay_list (fun _ => pay_tag ..) _)]
    | expects =>
      rw [pivoted]; split
      · split; exacts [.map _ (pay_tag ..), .ret trivial]
      · exact .ret trivial
    | close l v S last m =>
      rw [pivoted]; split
      · exact .ret trivial
      refine Pay.bind (n := 0) (m := 1) (pay_list (fun _ => pay_tag ..) _) fun _ _ => Pay.bind (n := 0) (m := 1) (pay_list (fun _ => pay_tag ..) _) fun _ _ => ?_
      dsimp only; split
      · exact Pay.bind (n := 0) (m := 1) (pay_list (fun _ => by exact pay_look _ le_rfl) _) fun _ _ => Pay.bind (n := 1) (m := 0) (pay_look _ le_rfl) fun _ _ => .ret trivial
      · exact Pay.bind (n := 0) (m := 1) (P := fun _ => True) (.ret trivial) fun _ _ => Pay.bind (n := 1) (m := 0) (pay_look _ le_rfl) fun _ _ => .ret trivial
theorem fare_tested (R : List (Read G)) (H) : Pay fare (tested R H) (2 * R.length) fun _ => True := by
  have le : (sums R).length ≤ R.length := List.length_filterMap_le ..
  have w (i : Party G) (x : Want G) {n} (h : fare (.want i x) ≤ n) : Pay fare (wish i x) n fun _ => True := .ask (Svc.want i x) id h fun _ => trivial
  unfold tested; dsimp only; split
  · exact .ret trivial
  split
  swap; · exact .ret trivial
  refine Pay.up (n := H.length * 0 + 2 * R.length) ((Pay.mapM (n := 0) H fun _ _ => by exact w _ _ le_rfl).bind fun y _ => ?_) (by omega)
  split
  swap; · exact .ret trivial
  refine Pay.up (n := (sums R).length * 1 + (sums R).length * 1) ((Pay.mapM (n := 1) _ fun _ _ => .map _ (by exact w _ _ le_rfl)).bind fun Z e => .map _ (((Pay.mapM (n := 1) Z fun z _ => ?_).mono
    (by rw [e]) fun _ _ => trivial))) (by omega)
  refine Pay.up (n := _ * 0 + (1 + 0)) ((Pay.mapM (n := 0) _ fun j _ => ?_).bind fun _ _ => (w _ _ le_rfl).bind fun _ _ => .ret trivial) (by omega)
  simp only [tagOf]; split
  exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, .ret trivial]
theorem testing_played (A : Threshold.Adversary (layered D) (Out G α)) :
    (testing D).run A () = Hop.play (opening' D) moving' (fun y _ => tested y.1.2 y.2) A := by
  rw [← alone_aside (testing (α := α) D).ν (Hop.play ..), alone, via_play]; rfl
def head (D : Form G V) : Low G (Start D × Seats D × Mid G) := ((fun K => ((), { keys := K })) <$> sample (unif (Keys G)) : Low G (Unit × Mid G)) >>= fun y =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve pivoted y.2
def tail (y : Out G α) (s : Seats D × Mid G) : Low G Bool := (tested y.1.2 y.2).serve pivoted s.2 >>= fun r => pure (r.1 && decide r.2.Apart)
theorem turned_play (A : Threshold.Adversary (layered D) (Out G α)) : (turned G).chance ((testing D).run A) =
    (lazy (belowLaw G) (Hop.play (head D) (Law.nest moving' pivoted) tail A) (fun _ => none) true).toReal := by
  rw [turned, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, head, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [testing_played, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [Sessions.serve_bind', LawfulMonad.bind_assoc, Sessions.serve_nest, bind_map_left]
  rfl
theorem low_pay {p : Low G α} {n P} (h : Pay cw p n P) : Pay (fun z => (onSide (Q' := Empty) covers z).toNat) (lower (p.via (stiff g g'))) n P :=
  (h.via pay_stiff).via fun z => .ask (Sum.inr z) id le_rfl fun _ => trivial
theorem seeks : Seeks := fun G V α D A M v hG fits hv => by
  have := Guard.countable_below (G := G)
  rw [turned_play]
  refine ENNReal.toReal_le_of_le_ofReal (le_max_left ..) (pin_le _ (fun z => ¬ covers z) _ _ fun g => pin_le _ (Aims g) _ _ fun g' => ?_)
  rw [via_via, via_play]
  refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (le_max_left ..)).2 ((chance_on ..).symm.trans_le ?_)
  obtain ⟨x₀, x₁, -⟩ := world_pays (D := D) (w := fare) (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 1) (u := 0) (e := 0) hG
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => by constructor <;> intros <;> exact le_rfl
  refine seldom_le (belowLaw G) ((head D).via (stiff g g')) (fun x s => (Law.nest moving' pivoted x s).via (stiff g g')) A covers Threshold.Move.isOracle
    (fun y s => (tail y s).via (stiff g g')) (rare g g') (fun y s L => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv (fun z w => ?_) fun _ => ?_
  · rw [tail, Hop.via_bind, Sessions.serve_bind']
    exact Rule.leaves_bind (ends_tested ..) fun r u b => u (Bool.and_eq_true_iff.1 b).1
  · rcases x with (z | z) | _ | _ | _
    any_goals cases o
    · refine ⟨pure (g (.inr z)), ?_, fun _ => trivial⟩
      show lower ((stiff g g' (.inr z)).bind _) = _
      rw [stiff_plain g g' (by simp [covers])]; rfl
    · refine ⟨lower (stiff g g' (.inl (.base z))), ?_, fun _ => ?_⟩
      · show lower (Prog.via _ (_ <$> (((·, s.2) <$> s.2.ask false z : Low G _) >>= _))) = _
        rw [ask_plain]
        show lower ((stiff g g' (.inl (.base z))).bind _) = _
        exact Hop.via_bind ..
      · by_cases c : covers (.inl (.base z))
        · cases z <;> first | cases c | skip
          rw [show stiff g g' _ = _ from stiff_cover g g' ..]; unfold pin; split
          exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
        · rw [stiff_plain g g' c]; trivial
  · rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z
    any_goals cases w
    cases x <;> first | cases w | skip
    rename_i l y u i
    refine le_of_eq_of_le ?_ (mass (n := 48) (first48 (target g g' l u i)))
    rw [← first_law, PMF.toOuterMeasure_map_apply]; rfl
  · have h₀ : Pay cw (head D) 0 fun y => y.2.1.Fit := Pay.bind (n := 0) (m := 0) (P := fun _ => True) (fun _ _ => trivial) fun y _ => .map _ (x₀.serve pay_pivoted _)
    refine (low_pay h₀).spends (Nat.zero_le _) fun y n hy l => ?_
    have (p : Prog _ _ (Out G α)) : ∀ (s : Seats D × Mid G) n m k, s.1.Fit → Law.Calls (!·.isOracle) p m → Tally (!·.isOracle) G.n p k (fun y k => y.1.2.length ≤ k) →
        (1 + 2 * G.n) * m + 2 * k ≤ n → Layer.Mine (Game.on (belowLaw G) ((head D).via (stiff g g')) (fun x s => (Law.nest moving' pivoted x s).via (stiff g g'))
          fun y s => (tail y s).via (stiff g g')) Threshold.Move.isOracle (onSide covers) p s n := by
      induction p with
      | ret a =>
        exact fun s n m k _ _ t l => Law.calls_mono (low_pay (P := fun _ => True) (Pay.bind (m := 0) ((fare_tested ..).serve pay_pivoted _) fun _ _ => .ret trivial)).calls
          (by have : a.1.2.length ≤ k := t; omega)
      | draw q f ih => exact fun s n m k u c t l x hx => ih x s n m k u (c x hx) (t x) l
      | ask x f ih =>
        intro s n m k u c t l
        show ite _ _ _
        split
        · rename_i o
          exact fun r => ih r s n m k u (by simpa [o] using c.2 r) (by simpa [o] using t r) l
        · rename_i o
          have c₁ := c.1; simp only [o, Bool.not_false, Bool.toNat_true] at c₁
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.mul_succ] at l
          have step : Pay cw (Law.nest moving' pivoted x s) 1 fun r => r.2.1.Fit := .map _ (((x₁ x s.1 o u).up (by simp [rate])).serve pay_pivoted _)
          exact (low_pay step).spends (by omega) fun r n' w l' => ih r.1 r.2 n' m (k + G.n) w (by simpa [o] using c.2 r.1) (by simpa [o] using t r.1) (by omega)
    exact this _ _ _ M 0 hy (fits.sends _) (fits.tally _) (le_trans (by
      have : (1 + 2 * G.n) * M ≤ 2 * ((G.n + 1) * M) := by nlinarith
      have := Nat.mul_le_mul (show 2 ≤ 2 ^ 8 * G.n + 2 ^ 17 by omega) (Nat.le_add_right ((G.n + 1) * M) 2)
      unfold own widened; omega) l)
end MoulinMajority.Sealed.Identify.Seek
