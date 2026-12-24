import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Common.OracleGames.Proof.Move
import Common.Tools.Encoding
import Common.Tools.Mean
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.MsisBytes
import Rime.Mldsa87.Masked.Proof.MsisCore
import Rime.Mldsa87.Masked.Proof.MsisSpec
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Sess
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {G : Setting} {T : Signer G}

theorem leaves_serve {Inv : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (p := h x s) (keep x s hs) fun r hr => ih r.1 hr
theorem lazy_sample {β : Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (k : α → Prog Z V β) (t : Tab V) (b : β) :
    lazy ν (sample p >>= k) t b = avg p fun a => lazy ν (k a) t b := PMF.bind_apply ..
theorem avg_sample {β : Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (k : α → Prog Z V β) (t : Tab V) (φ) :
    avg (lazy ν (sample p >>= k) t) φ = avg p fun a => avg (lazy ν (k a) t) φ := avg_bind ..
theorem pair_map {β γ : Type} (E : α × β → γ) (p : Prog Z V α) (q : Prog Z V β) :
    E <$> (p >>= fun a => (a, ·) <$> q) = p >>= fun a => q >>= fun b => pure (E (a, b)) :=
  (Law.bind_assoc ..).trans (congrArg _ (funext fun _ => Law.bind_assoc ..))
theorem eval_pointOf (g : (z : Z) → V z) (f : Bytes → Prog Z V Out) (k : PK) (msg y : Bytes) :
    Hop.eval g (pointOf f k msg y) = (Strong.sigDecode y).bind fun s =>
      let H := fun b => Hop.eval g (f b); let x := take 64 (H (take 64 (H k.encode) ++ msg)) ++ w1Encode (Strong.Twice.w1At k s (H s.ct))
      if size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (H x) then some x else none := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, eval_bind, eval_pure, Option.bind]; rfl
theorem noDraw_pointOf {f : Bytes → Prog Z V Out} (hf : ∀ y, NoDraw (f y)) (k : PK) (msg y : Bytes) :
    NoDraw (pointOf f k msg y) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s =>
    simp only [Option.elim, verify, recompute, digest]
    repeat first | exact hf _ | exact noDraw_pure _ | refine noDraw_bind ?_ fun _ => ?_
theorem w1Encode_inj {w w' : Vec 8 (ZMod 16)} (h : w1Encode w = w1Encode w') : w = w' :=
  funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (by decide) (fun i => ZMod.val_lt (w i))
    (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
def zOf (y : Bytes) : Vec 7 Fq := (Strong.sigDecode y).elim 0 (·.z)
def Solves (A : Mat) (x : Vec 7 Fq × Vec 8 Fq) : Prop :=
  x ≠ 0 ∧ A.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048334 ∧ size (centred x.2) ≤ 1047554
theorem solves_of_points {g : (z : Z) → V z} {f : Bytes → Prog Z V Out} {k : PK} {msg y y' x : Bytes} (ne : y ≠ y')
    (h : Hop.eval g (pointOf f k msg y) = some x) (h' : Hop.eval g (pointOf f k msg y') = some x) :
    Solves k.A (zOf y - zOf y', -k.A.app (zOf y - zOf y')) := by
  rw [eval_pointOf, Option.bind_eq_some_iff] at h h'
  obtain ⟨s, hs, h⟩ := h; obtain ⟨s', hs', h'⟩ := h'
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨⟨n, c⟩, e⟩ := h; obtain ⟨⟨n', c'⟩, e'⟩ := h'
  have ct : s.ct = s'.ct := by rw [c, c', e, e']
  have w := w1Encode_inj (List.append_cancel_left (e.trans e'.symm))
  rw [← ct] at w
  simp only [zOf, hs, hs', Option.elim]
  refine Strong.Twice.solution rfl w n n' fun hz => ne (Strong.oneString y y' s hs (hs'.trans ?_))
  obtain ⟨a, b, c⟩ := s; obtain ⟨a', b', c'⟩ := s'
  have := Strong.Twice.hints_eq hz w
  simp only at ct hz this; subst ct hz this; rfl

variable (C' : PieceSet G)
def Keeps (A : Mat) (s : Dealt.State T) : Prop := s.A = A ∧ ∀ g ∈ s.group, g.A = A
theorem keeps_answer (A : Mat) (x : Dealt.Call T) (s : Dealt.State T) (h : Keeps A s) :
    Leaves (fun r => Keeps A r.2) (Dealt.answer C' x s) := by
  cases x <;> simp only [Dealt.answer]
  case s | f => exact leaves_map _ fun _ => h
  case tries => split; exact leaves_map _ fun _ => h; exact h
  case deal => show Keeps A _; split <;> exact h
  case load => show Keeps A _; split; split; split_ifs <;> exact h; exact h; exact h
  case name =>
    show Keeps A _; split; split
    · exact ⟨h.1, fun g e => by cases e; exact h.1⟩
    all_goals exact h
  case request => split; exact leaves_map _ fun _ => h; exact h
def lastBy (c : Win) (o : Dealt.Output) (s : Dealt.State T) : Prog (Dealt.Ora T) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
def run (B : Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) (rho : Key) (A : Mat) (ks : Party G → Key) :=
  lazyT Dealt.Ora.law ((B (rho, A, fun i => (G.W.identity.gen (ks i)).1)).serve (Dealt.answer C')
    ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩) fun _ => none
theorem dealt_eq (c : Win) (B) : ENNReal.ofReal ((dealtGame T c C').chance B) = avg (unif Key) fun rho => avg (unif Mat) fun A =>
    avg (unif (Party G → Key)) fun ks => avg (run C' B rho A ks) fun r => lazy Dealt.Ora.law (lastBy c r.1.1 r.1.2) r.2 true := by
  rw [ofReal_chance]
  simp only [Game.play, dealtGame, raise_lower]
  refine (bind_true _ _).trans (congrArg _ (funext fun rho => (bind_true _ _).trans (congrArg _ (funext fun A =>
    (bind_true _ _).trans (congrArg _ (funext fun ks => ?_))))))
  exact (congrArg (· true) (lazy_bind ((B _).serve (Dealt.answer C') _) (fun r => lastBy c r.1 r.2) _)).trans (bind_true _ _)
def route : Dealt.Ora T → Bytes ⊕ Dealt.Ora T | .f y => .inl y | z => .inr z
def back : (z : Dealt.Ora T) → Two (fun _ => Out) Dealt.Ora.Ans (route z) → z.Ans
  | .f _, v => v | .s _, v => v | .own .., v => v | .pair .., v => v
theorem msis_eq (U : Tools) (B) : ENNReal.ofReal (Strong.msis ((toMsis T C').run B)) = avg (unif Mat) fun A =>
    avg (unif Key) fun rho => avg (unif (Party G → Key)) fun ks => avg (run C' B rho A ks) fun r =>
      indB (decide (Solves A (zOf r.1.1.2.2.1 - zOf r.1.1.2.2.2, -r.1.2.A.app (zOf r.1.1.2.2.1 - zOf r.1.1.2.2.2)))) := by
  have o : Strong.msis ((toMsis T C').run B) = (lazy (fun _ => unif Out) (sample (unif Mat) >>= fun A =>
      (toMsis T C').run B A >>= fun x => pure (Solves A x)) (fun _ => none) True).toReal := by rw [← older.1]; rfl
  rw [o, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [lazy_sample]
  refine congrArg _ (funext fun A => ?_)
  let q : Prog (Dealt.Ora T) Dealt.Ora.Ans (Vec 7 Fq × Vec 8 Fq) := do
    let rho ← sample (unif Key); let ks ← sample (unif (Party G → Key))
    let r ← (B (rho, A, fun i => (G.W.identity.gen (ks i)).1)).serve (Dealt.answer C')
      ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩
    pure (zOf r.1.2.2.1 - zOf r.1.2.2.2, -r.2.A.app (zOf r.1.2.2.1 - zOf r.1.2.2.2))
  have e : lazy (fun _ => unif Out) ((toMsis T C').run B A) (fun _ => none) = lazy Dealt.Ora.law q fun _ => none := by
    refine (moved _ _ _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (U.tables.1 _ _ _ _ _ Dealt.Ora.law (laws (fun _ => unif Out) Dealt.Ora.law) route back q
      (fun a b h => by cases a <;> cases b <;> simp_all [route]) fun z => by cases z <;> exact PMF.map_id _)
    have r : (fun z => back z <$> call (route z)) = fun z : Dealt.Ora T =>
        (match z with | .f y => call (Sum.inl y) | z => call (Sum.inr z) :
          Prog (Bytes ⊕ Dealt.Ora T) (Two (fun _ => Out) Dealt.Ora.Ans) z.Ans) := by funext z; cases z <;> rfl
    congr 1
    · funext z; cases z <;> rfl
    · simp only [q, r, Hop.via_bind, Hop.via_serve]; rfl
    · funext z; cases z <;> rfl
  have m : lazy (fun _ => unif Out) ((toMsis T C').run B A >>= fun x => pure (Solves A x)) (fun _ => none) True =
      avg (lazy Dealt.Ora.law q fun _ => none) fun x => indB (decide (Solves A x)) := by
    rw [← map_eq_bind, lazy_map, e, PMF.map_apply]
    exact tsum_congr fun x => by by_cases h : Solves A x <;> simp [h, indB]
  refine m.trans ?_
  simp only [q]
  rw [avg_sample]; refine congrArg _ (funext fun rho => ?_)
  rw [avg_sample]; refine congrArg _ (funext fun ks => ?_)
  simp only [lazy_bind, avg_bind, lazy_pure, avg_pure, run]; rfl
theorem last_le (A : Mat) (o : Dealt.Output) (s : Dealt.State T) (h : Keeps A s) (t : Tab Dealt.Ora.Ans) :
    lazy Dealt.Ora.law (lastBy .strong o s) t true ≤ lazy Dealt.Ora.law (lastBy .released o s) t true +
      indB (decide (Solves A (zOf o.2.2.1 - zOf o.2.2.2, -s.A.app (zOf o.2.2.1 - zOf o.2.2.2)))) := by
  by_cases hs : Solves A (zOf o.2.2.1 - zOf o.2.2.2, -s.A.app (zOf o.2.2.1 - zOf o.2.2.2))
  · simp only [hs, decide_true, indB, if_true]; exact (PMF.coe_le_one _ _).trans le_add_self
  refine le_trans ?_ le_self_add
  unfold lastBy
  split; exact le_rfl
  cases hg : s.group with
  | none => exact le_rfl
  | some g =>
    let f := fun y => call (R := Dealt.Ora.Ans) (Dealt.Ora.f (T := T) y)
    let l := pointOf f g.pk (format o.1 o.2.1) o.2.2.1 >>= fun a => (a, ·) <$> pointOf f g.pk (format o.1 o.2.1) o.2.2.2
    have nd : NoDraw l := noDraw_bind (noDraw_pointOf (fun _ => noDraw_call _) ..) fun _ =>
      noDraw_map _ (noDraw_pointOf (fun _ => noDraw_call _) ..)
    have v (c : Win) : verdict T c f g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2 = (fun r : Option Bytes × Option Bytes =>
        decide (o.1.length < 256 ∧ ∃ x ∈ r.1, match c with
          | .weak => ∀ i S ct, (i, .bind S ct (format o.1 o.2.1)) ∉ s.log | .released => ¬ T.Released s.log (format o.1 o.2.1) x
          | .strong => ¬ T.Released s.log (format o.1 o.2.1) x ∨ (o.2.2.1 ≠ o.2.2.2 ∧ r.2 = some x))) <$> l := by
      rw [pair_map]; cases c <;> rfl
    simp only [Option.elim]
    rw [v, v, lazy_map, lazy_map, map_true, map_true, lazy_eq_map, avg_map, avg_map]
    refine avg_le_avg fun r hr => ?_
    obtain ⟨g', hg'⟩ := exists_agrees Dealt.Ora.law r.2
    have e := (fixed_of_path nd hr hg').symm.trans (fixed_eval g' nd)
    have e : r.1 = Hop.eval g' l := by simpa using congrArg (· r.1) e
    simp only [comp, indB]
    split_ifs with a b
    · exact le_rfl
    · refine (hs ?_).elim
      simp only [decide_eq_true_eq] at a b
      obtain ⟨n, x, hx, a⟩ := a
      obtain ⟨ne, y⟩ := a.resolve_left fun a => b ⟨n, x, hx, a⟩
      simp only [e, l, eval_bind, eval_map] at hx y
      have := solves_of_points ne hx y
      rw [h.1, ← h.2 g hg]; exact this
    all_goals exact zero_le
theorem twice (U : Tools) : Twice := fun G T C' B => by
  have n : 0 ≤ Strong.msis ((toMsis T C').run B) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg ..) n), ENNReal.ofReal_add (chance_nonneg ..) n,
    dealt_eq, dealt_eq, msis_eq C' U]
  simp only [avg_eq_mean]
  rw [mean_comm (unif Mat), ← mean_add]
  refine mean_mono _ fun rho _ => ?_
  rw [← mean_add]; refine mean_mono _ fun A _ => ?_
  rw [← mean_add]; refine mean_mono _ fun ks _ => ?_
  rw [← mean_add]; refine mean_mono _ fun r hr => last_le A _ _ ?_ _
  exact leaves_of_path (leaves_serve (keeps_answer C' A) _ ⟨rfl, fun _ e => by cases e⟩) r hr
end Rime.Mldsa87.MaskedForm.Sess
