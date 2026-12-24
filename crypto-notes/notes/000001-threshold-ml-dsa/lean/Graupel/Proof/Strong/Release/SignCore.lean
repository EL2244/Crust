import Graupel.Proof.Strong.Release.SignBase
import Graupel.Proof.TwoSignCoreFlag
open Common.Hop Graupel.Rejection
/-! # Graupel: the rejection test, with the record of picked points -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel (Key)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open Graupel.Proof.Two.Sign (avg_holders holders_mem)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

section
variable (C : Caps) (E : Sign.Engine) (g : (z : Inner) → z.Ans)
open Graupel.Proof.Hops.Core (Join.image_scale)
/-- Both codes pick the same point. -/
theorem opens_pick (k : Holder) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) (cl) (x : Open) (mu b set) (c : ℝ≥0∞)
    {F F' : Vec 6 Fq × Option Held × Cover → ℝ≥0∞} (h : ∀ w a a' s, Sign.Alike (staged a) (staged a') →
      a.map (fun a => (a.2.1.v, a.2.1.pick)) = a'.map (fun a => (a.2.1.v, a.2.1.pick)) → F (w, a, s) ≤ c * F' (w, a', s)) :
    avg (fixed g ((late C E k cl).opens x mu b set)) F ≤
      .ofReal phi * c * avg (fixed g ((shooting C E (E.shot k.s k.γ) k).opens x mu b set)) F' := by
  rw [fixed_late, fixed_shooting, avg_bind', avg_bind', ← avg_mul]
  refine avg_le_avg fun o _ => ?_
  rw [Core.avg_map, Core.avg_map, after, armOf, mul_assoc, ← avg_mul]
  have flat (a : Pair → Option Held) (a'' : Option Held) (u : ∀ y, Sign.Alike (staged (a y)) (staged a'') ∧
      (a y).map (fun a => (a.2.1.v, a.2.1.pick)) = a''.map fun a => (a.2.1.v, a.2.1.pick)) :
      avg (dither E x b) (fun y => F (image k.pk.A y, a y, set.put (x.cells k.pk.A mu (image k.pk.A y)) o)) ≤ .ofReal phi *
        avg ((unif _).map (·, a'')) fun r => c * F' (r.1, r.2, set.put (x.cells k.pk.A mu r.1) o) := by
    rw [Core.avg_map]
    exact (avg_le_avg fun y _ => h _ _ _ _ (u y).1 (u y).2).trans
      (avg_image G x.wide _ fun w => c * F' (w, a'', set.put (x.cells k.pk.A mu w) o))
  cases firstGood (ballsOf (seen g set) o) with
  | none => exact flat (fun _ => none) none fun _ => ⟨trivial, rfl⟩
  | some j =>
    simp only [Option.elim, Option.map, keepOf, Engine.shot, outcome]
    generalize E.gate b x.k (ballsOf (seen g set) o j) k.s k.γ = v
    cases acc : v.2 (rangeOf v.1) with
    | false =>
      rw [if_neg Bool.false_ne_true, law_pure, PMF.pure_bind]
      exact flat (fun y => some (short (o j), ⟨j, v.1, v.2⟩, modq (y.1 + scale (ballsOf (seen g set) o j) k.s.1)))
        (some (kept o j (v.1, none))) fun _ => ⟨⟨rfl, acc, fun e => absurd (acc.symm.trans e) Bool.false_ne_true⟩, rfl⟩
    | true =>
      rw [if_pos rfl, PMF.bind_map, avg_bind', ← sub_add_eq_add_sub]
      refine le_trans (avg_le_avg fun y _ => ?_) (avg_shift x.wide _ _ k.s _)
      have e : image k.pk.A (y + (scale (ballsOf (seen g set) o j) k.s.1, scale (ballsOf (seen g set) o j) k.s.2)) -
          scale (ballsOf (seen g set) o j) k.T = image k.pk.A y := by
        rw [Figures.image_add, Core.Join.image_scale, T, add_sub_cancel_right]
      simp only [comp, shownW, Option.elim, law_pure, PMF.pure_map, avg_pure, e]
      exact h _ (some (_, ⟨j, v.1, v.2⟩, _)) (some (kept o j (v.1, some _))) _ ⟨rfl, acc, fun _ => rfl⟩ rfl
theorem picks_step (k : Holder) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) (x) (s s') (F F') (h : Twins E s s')
    (u : ∀ r t t', Twins E t t' → (∀ y w, (⟨x, r⟩ : (x : Sign.Call Inner (Fin 8)) × InReply x) = ⟨.use (.moment y), some w⟩ →
      ∀ c, pickAt c (t.1.stage y.τ) = pickAt c (t'.1.stage y.τ)) → F (r, t) ≤ Sign.left C E t * F' (r, t')) :
    avg (fixed g ((code C E .hidden k).serve C k.pk x s)) F ≤
      Sign.left C E s * avg (fixed g ((code C E .early k).serve C k.pk x s')) F' := by
  by_cases one : ∃ y b, x = .use (.moment y) ∧ Ready C y s.1 b
  swap
  · refine le_trans (avg_le_avg (F' := fun r => if ∀ y w, (⟨x, r.1⟩ : (x : Sign.Call Inner (Fin 8)) × InReply x) ≠
      ⟨.use (.moment y), some w⟩ then F r else 0) fun r m => (if_pos ?_).ge) (twins_step C E g k T G x s s' _ F' h fun r t t' w => ?_)
    · rintro y w e
      obtain ⟨rfl, -⟩ := Sigma.mk.inj e
      rw [serve_refused _ _ _ _ fun b r => one ⟨y, b, rfl, r⟩] at m
      cases (PMF.mem_support_pure_iff ..).1 m
      cases e
    · split_ifs with c
      exacts [u r t t' w fun y w e => (c y w e).elim, zero_le]
  obtain ⟨x, b, rfl, r⟩ := one
  obtain ⟨t, set⟩ := s; obtain ⟨t', _⟩ := s'; obtain ⟨hb, hu, hm, rfl, hs⟩ := h
  dsimp only at hb hu hm hs r
  have r' : Ready C x t' b := ⟨hb ▸ r.1, by
    have := hs x.τ; rw [r.2.1] at this; cases e : t'.stage x.τ <;> simp_all [Sign.Alike], hu ▸ r.2.2⟩
  have more : Sign.left C E (t, set) = .ofReal phi * Sign.left C E (t.shut x, set) := by
    have := r.2.2.2
    rw [Sign.left, Sign.left, ← pow_succ']; congr 1; simp only [Tries.shut, List.length_cons]; omega
  rw [more]
  cases m : x.m with
  | none =>
    have a : fixed g ((code C E .hidden k).split x b) = (dither E x b).map (image k.pk.A) := rfl
    have a' : fixed g ((code C E .early k).split x b) = unif _ := PMF.bind_pure _
    rw [serve_split _ _ _ _ r m, serve_split _ _ _ _ r' m, fixed_map, fixed_map, avg_map, avg_map, mul_assoc, ← avg_mul,
      a, a', Hops.Core.avg_map]
    refine le_trans ?_ (avg_image G x.wide (scaledNonce (E.nonce b x.k) - x.u) _)
    refine avg_le_avg fun y _ => u _ _ _ ?_ ?_
    · exact ⟨hb, congrArg (_ :: ·) hu, hm, rfl, alike_update hs _ trivial⟩
    · rintro _ _ ⟨⟩ c; simp only [Tries.shut, update_self]
  | some m' =>
    have y {δ : Type} := yields_read (ev := (fixed g : Prog Inner Inner.Ans δ → _)) (Yields.call g) set
    rw [serve_opens _ _ _ _ r m, serve_opens _ _ _ _ r' m]
    refine le_of_eq_of_le (congrArg (avg · F) ((yields_digest y _ _ _).trans (fixed_map ..)))
      (le_of_le_of_eq ?_ (congrArg (_ * avg · F') ((yields_digest y _ _ _).trans (fixed_map ..))).symm)
    rw [avg_map, avg_map]
    refine opens_pick C E g k T G _ x _ b set _ fun w a a' s al e => ?_
    have e' : a.map (·.2.1.v) = a'.map (·.2.1.v) := by simpa only [Option.map_map, comp_def] using congrArg (Option.map Prod.fst) e
    simp only [comp, e']
    refine u _ _ _ ⟨hb, congrArg (_ :: ·) hu, congrArg (_ :: ·) hm, rfl, alike_update hs _ al⟩ ?_
    rintro _ _ ⟨⟩ c
    simp only [Tries.opened, update_self]
    rcases a with _ | a <;> rcases a' with _ | a'
    exacts [rfl, (nomatch e), (nomatch e), congrArg (fun j => some (c j)) (Prod.mk.inj (Option.some.inj e)).2]
end

section
variable {Q β : Type} {R : Q → Type} (C : Caps)
/-- The chosen signature is valid, at a point that is not spent. -/
abbrev verdict (c : Sign.Code R Inner.Ans β (Fin 8) Unit Cover) (pk : PK) (o : Sign.Output) (s : (Tries β × Cover) × Points) :
    Prog Q R Bool := s.2.beaten (c.hash s.1.2) pk o
/-- The run against the code c, with this verdict. -/
def testing (c : Sign.Code R Inner.Ans β (Fin 8) Unit Cover) (pk : PK) (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) :
    Prog Q R Bool := running c C pk (verdict c pk) p (.start, fun _ => none)
variable (E : Sign.Engine)
/-- The chance that the caller forges against the holder k. -/
def worth (m : Mode) (B : Sign.Given → Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (testing C (code C E m k) k.pk (B k.given)) (fun _ => none) true
theorem worth_le (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth C E .hidden B k ≤ .ofReal phi ^ C.tries * worth C E .early B k := by
  refine (lazy_le _ _ (testing C (code C E .early k) k.pk (B k.given)) (pure false) (.ofReal phi ^ C.tries) 0 fun g => ?_).trans
    (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [testing, testing, running, running, fixed_run, fixed_run]
  refine val_le_scaled (fun s s' : _ × Points => Twins E s.1 s'.1 ∧ s.2 = s'.2) (fun s => Sign.left C E s.1) (fun o s t h => ?_)
    (fun x s t F F' h u => ?_) _ _ _ ⟨⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩, rfl⟩
  · have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
    rw [(yields_beaten s.2 k.pk (hash := (code C E .hidden k).hash s.1.2) (y s.1.2) o).fixed,
      (yields_beaten t.2 k.pk (hash := (code C E .early k).hash t.1.2) (y t.1.2) o).fixed, h.1.set, h.2]
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
  · rw [fixed_serving, fixed_serving, avg_map, avg_map]
    exact picks_step C E g k T G x _ _ _ _ h.1 fun r a b w p =>
      u r (a, _) (b, _) ⟨w, h.2 ▸ s.2.next_alike _ h.1.stage w.mus x r p⟩
variable (shot : E.Shot) (k : Holder)
def environment (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  aside Inner.dist (testing C (aiming C k) k.pk p)
def fired (p : Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) : ℝ≥0∞ :=
  lazy Inner.dist (testing C (shooting C E shot k) k.pk p) (fun _ => none) true
theorem fired_eq (p) : fired C E shot k p = val (answers C E shot) (fun b _ => indB b) (environment C k p) ([], []) := by
  rw [environment, val_aside]
  refine lazy_same _ fun g => ?_
  rw [testing, testing, running, running, fixed_run, fixed_nest]
  refine val_eq_rel (fun (s : _ × Points) (u : (_ × Points) × _) => Sign.Joined E s.1 (u.1.1, u.2) ∧ s.2 = u.1.2)
    (fun o s u h => ?_) (fun x s u F F' h e => ?_) _ _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, .slnil⟩, rfl⟩
  · have y := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s.1.2
    rw [(yields_beaten s.2 k.pk (hash := (shooting C E shot k).hash s.1.2) y o).fixed, fixed_map, h.1.set, h.2]
    have := yields_beaten u.1.2 k.pk (hash := (aiming C k).hash u.1.1.2) (under_read (δ := Bool) C E shot g u.2 u.1.1.2) o pure
    rw [bind_pure] at this
    exact congrArg (· true) ((congrArg (PMF.map Prod.fst) this).trans (PMF.pure_map ..)).symm
  · rw [fixed_serving, avg_map]
    refine (joined_step C E shot k g x _ (u.1.1, u.2) _ (fun r => F' (r.1, (r.2.1, u.1.2.next k.pk.A u.1.1.1 r.2.1.1 x r.1), r.2.2)) h.1
      fun r a b w => e r (a, _) ((b.1, _), b.2) ⟨w, h.2 ▸ s.2.next_congr _ h.1.stage w.mus w.stage x r⟩).trans ?_
    refine Eq.trans ?_ (congrArg (fun p => avg (PMF.map _ p) F') (under_map C E shot g u.2 _ _)).symm
    rw [avg_map, avg_map, avg_map]; rfl
theorem fired_real (p) : (completes C E shot).chance (fun _ => environment C k p) = (fired C E shot k p).toReal := by
  rw [completes_eq, fired_eq]
theorem flags_fired (law) (p) : (flags E law C.tries).chance
    (fun _ => Prod.fst <$> (environment C k p).serve (flagging C E) ([], [])) =
    (avg law fun r => fired C E (E.mock r) k p).toReal := by
  rw [flags_eq]
  exact congrArg _ (congrArg _ (funext fun r => (val_map ..).trans ((flagged ..).symm.trans (fired_eq ..).symm)))
theorem plain_eq (t B) : (plain C E t).chance B = (avg (unif Mat) fun A => avg (t A) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian C.bits) fun r => fired C E (E.mock r) (bare rho A T) (B (rho, A, T))).toReal := by
  rw [plain, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Core.avg_map ..).trans ?_)))
  exact congrArg _ (funext fun r => congrArg (lazy Inner.dist · _ true)
    (run_noting C (simulated C E call) (·.pk) (ending (simulated C E call) (·.pk)) ..))
theorem fired_le (p) : fired C E shot k p ≤ 1 := PMF.coe_le_one _ _
end

variable (C : Caps) (E : Two.Sign.Engine)
theorem tried_eq (m B) : (tried C E m).chance B = (avg (Two.Sign.holders E) (worth C E m B)).toReal := by
  rw [tried, chance_mean]; simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders E) (worth C E m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
theorem hop13 : Hop13 := fun C E B => by
  have pos : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have fin := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := C.tries) (ENNReal.ofReal_ne_top (r := phi))) (worth_top C E .early B)
  rw [tried_eq, tried_eq, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_ofReal phi_nonneg, ← ENNReal.toReal_pow,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_add fin ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_
  have bad : avg (Two.Sign.holders E) (fun k => rough k.pk.A) ≤ .ofReal eSmooth := by
    rw [avg_holders]; simp only [avg_const]
    refine le_of_eq_of_le ?_ smooth_few
    rw [chance, PMF.toOuterMeasure_apply]
    exact tsum_congr fun A => by by_cases s : Smooth A <;> simp [s, rough]
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← avg_mul, ← avg_add, avg_holders, avg_holders]
  refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun s _ => avg_le_avg fun γ _ => avg_le_avg fun D _ => ?_
  unfold rough; split_ifs with G
  exacts [(worth_le C E B _ rfl G).trans le_self_add, (PMF.coe_le_one ..).trans le_add_self]
theorem hop14 : Hop14 := fun C E L P B => by
  obtain ⟨cg, es, -⟩ := P.signs
  rw [tried_eq, tried_eq, lift_bound (worth_top C E _ B) (worth_top C E _ B) cg es (by norm_num)]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (Moment.jensen _ _ (by norm_num) (by norm_num)) _) _)
  rw [← avg_mul, ← avg_const (Two.Sign.holders E) (.ofReal L.est), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  have := P.theoremG _ (holders_mem E hk).1 _ (holders_mem E hk).2 fun _ => environment C k (B k.given)
  rw [fired_real, fired_real] at this
  exact (lift_bound (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) cg es (by norm_num)).1 this
theorem hop15 : Hop15 := fun C E L P B => by
  obtain ⟨-, -, eg, fr, -⟩ := P.signs
  have ps : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have lift {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : 0 ≤ c) :
      a.toReal ≤ L.eγ + c * b.toReal ↔ a ≤ .ofReal c * b + .ofReal L.eγ := by
    simpa only [Real.rpow_one, ENNReal.rpow_one, add_comm] using lift_bound ha hb hc eg zero_le_one
  rw [tried_eq, plain_eq, lift (worth_top C E _ B) (top_of fun _ => avg_le_one fun _ => avg_le_one fun _ =>
    avg_le_one fun _ => fired_le ..) (mul_nonneg fr ps), avg_holders, Sign.avg_comm, ← avg_mul,
    ← avg_const (unif Mat) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun A _ => ?_
  rw [Core.avg_map, Sign.avg_comm Stock.key, ← avg_mul, ← avg_const (unif Key) (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun rho _ => ?_
  rw [ENNReal.ofReal_mul fr, mul_assoc]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right (avg_le_of_le keyed_le _) _) _)
  rw [← avg_mul, ← avg_const testedKey (.ofReal L.eγ), ← avg_add]
  refine avg_le_avg fun s _ => ?_
  have := P.gamma (E.centre s) fun _ => Prod.fst <$>
    (environment C (bare rho A (image A s)) (B (rho, A, image A s))).serve (flagging C E) ([], [])
  rw [flags_fired, flags_fired, lift (top_of fun _ => fired_le ..) (top_of fun _ => fired_le ..) fr, Core.avg_map] at this
  exact le_of_eq_of_le (congrArg _ (funext fun γ => avg_const Lock.secrets
    (fired C E (E.mock (E.rounding s γ)) (bare rho A (image A s)) (B (rho, A, image A s))))) this
end Graupel.Release.Marks
