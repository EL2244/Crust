import Graupel.Flat.Proof.Ending.Loop
import Graupel.Flat.Proof.Ending.Nma
/-! # Flat Graupel: a valid signature at an unwritten point is a key-only forgery -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Held values Valid yields_digest pure_true)
open Graupel.Proof.Hops.Core (muOf highOf length_muOf support_fixed avg_add)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.LastMessage.End (vis point val_proj val_add val_leaves)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {α : Type} (C : Caps) (G : Answers) (k : Plain)

/-! ## The forger's run with the flag -/
def flagged (x : Call Inner (Fin 8)) (s : Board × Bool) : PMF (InReply x × Board × Bool) :=
  fixed G (Law.nest ((forger C k).serve C k.1.pk) flagger x s)
theorem flagged_fst (x s) : answers C G k (forger C k) x s.1 = (flagged C G k x s).map fun r => (r.1, r.2.1) := by
  rw [flagged, Law.nest, fixed_map, PMF.map_comp, answers, ← fixed_flag G _ s.2]; rfl
theorem forger_keeps (x) (t : Tries PlainBlock Try) (s : Cover) :
    Leaves (fun r => r.2.2 = s) ((forger C k).serve C k.1.pk x (t, s)) ∨
      ∃ τ msg W d, x = .use (.opens τ msg W) ∧ t.stage τ = .fixed d := by
  cases view C t x with
  | ora z => exact .inl (leaves_fmap (leaves_map _ fun _ => rfl))
  | more nb =>
    rw [serve_more]
    refine .inl (leaves_fmap ?_)
    show Leaves _ (fresh C (fun _ => Rejection.idealBlock) nb _ s)
    unfold fresh; split_ifs
    exacts [fun _ => leaves_map _ fun _ => rfl, rfl]
  | fix x b e => rw [serve_fix _ _ _ _ e]; exact .inl (leaves_map _ fun _ => rfl)
  | opens τ msg W d e => exact .inr ⟨τ, msg, W, d, rfl, e⟩
  | tell τ y μ d e f => rw [serve_tell _ _ _ _ e f]; exact .inl (leaves_map _ fun _ => rfl)
  | close x μ d e =>
    rw [serve_close _ _ _ _ e]
    have c (p : Held → PMF x.Symbols) (m) : Leaves (fun r => r.2 = s)
        (closing C x d (fun h => (·, s) <$> sample (p h)) m s : Prog Inner Inner.Ans _) := by
      unfold closing; cases d.held
      · rfl
      · simp only [Option.elim]; split_ifs
        exacts [fun _ _ => rfl, fun _ => rfl]
    refine .inl (leaves_fmap ?_)
    show Leaves _ (unlocked C _ _ x d s)
    unfold unlocked; split_ifs
    exacts [fun uk => c (fun _ => _) _, c (fun _ => _) _]
  | refused u e => rw [serve_refused _ _ _ _ e]; exact .inl rfl
attribute [local irreducible] unmarked in
theorem opens_writes (d μ W s) : Leaves (fun r => ∀ z, r.2.2 z ≠ none → s z ≠ none ∨ ∃ w, z = μ ++ w)
    ((forger C k).opens d μ W s) := by
  rw [forger_opens]; split_ifs
  · exact fun z u => (Proof.Sign.put_ne u).imp_right fun ⟨j, e⟩ => ⟨_, e.symm⟩
  · refine leaves_bind (leaves_true _) fun gk _ => unmarked_erases k _ d μ W s gk
      (fun T => ∀ z, T z ≠ none → s z ≠ none ∨ ∃ w, z = μ ++ w) fun z u => .inl fun c => u ?_
    rw [LastMessage.erase]; split_ifs; exacts [rfl, c]
theorem read_free {s : Cover} {y} (h : s y = none) (K : Out → Prog Inner Inner.Ans α) (b) :
    fixed G ((read call s y >>= K).serve flagger b) =
      fixed G ((K (truth G y)).serve flagger (b || decide (rare (.inl (.H y)) (truth G y)))) := by
  unfold read; rw [h]; rfl
def tr : Bytes := take 64 (truth G k.1.pk.encode)
/-- An input that begins with tr is written only after the flag is set. -/
def Sane (s : Board × Bool) : Prop := Shaped s.1.2 ∧ ∀ m, s.1.2 (tr G k ++ m) ≠ none → s.2 = true
theorem Shaped.off {s : Cover} (h : Shaped s) {y : Bytes} (l : y.length ≠ 832) : s y = none := by_contra fun c => l (h y c)
theorem flagged_sane (x s) (h : Sane G k s) : ∀ r ∈ (flagged C G k x s).support, Sane G k r.2 := by
  obtain ⟨⟨t, s⟩, b⟩ := s
  intro r hr
  refine ⟨forger_shaped C G k x t s h.1 (r.1, r.2.1)
    (flagged_fst C G k x ((t, s), b) ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩), fun m u => ?_⟩
  rw [flagged, Law.nest, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  rcases forger_keeps C k x t s with c | ⟨τ, msg, W, d, rfl, e⟩
  · obtain ⟨a, a'⟩ := support_fixed G (leaves_flag c b) r hr
    exact a' (h.2 m (a ▸ u))
  by_cases n : b = true
  · exact (support_fixed G (leaves_flag (leaves_true _) b) r hr).2 n
  have free (m) : s (tr G k ++ m) = none := by_contra fun c => n (h.2 m c)
  dsimp only at hr
  rw [serve_opens _ _ _ _ e, digest, LawfulMonad.bind_assoc] at hr
  replace hr := (congrArg (r ∈ ·.support) (read_free G (h.1.off (by rw [Key.length_encode]; decide)) _ b)).mp hr
  rw [LawfulMonad.bind_assoc] at hr
  replace hr := (congrArg (r ∈ ·.support) (read_free G (free msg) _ _)).mp hr
  obtain ⟨a, a'⟩ := support_fixed G (leaves_flag (leaves_fmap (P := fun r : Option GateKey × Board => ∀ z, r.2.2 z ≠ none →
    s z ≠ none ∨ ∃ w, z = take 64 (truth G (tr G k ++ msg)) ++ w) (opens_writes C k d _ W s)) _) r hr
  obtain ⟨w, e⟩ := (a _ u).resolve_left (not_not.2 (free m))
  refine a' (Bool.or_eq_true_iff.2 (.inr (decide_eq_true ?_)))
  exact (List.append_inj e ((length_take64 _).trans (length_take64 _).symm)).1.symm.trans (List.take_left' (length_take64 _)).symm
theorem valid_true {s : Board × Bool} (h : Sane G k s) (n : s.2 ≠ true) {f} (w : Valid (seen G s.1.2) k.1.pk f)
    (e : s.1.2 (point (seen G s.1.2) k.1.pk f) = none) : Valid (truth G) k.1.pk f := by
  have free {y} (e : s.1.2 y = none) : seen G s.1.2 y = truth G y := by rw [seen, e]; rfl
  obtain ⟨a, b⟩ := w
  have short : seen G s.1.2 f.2.ct = truth G f.2.ct := free (h.1.off (by rw [b, length_take48]; decide))
  have mu : muOf (seen G s.1.2) k.1.pk f.1 = muOf (truth G) k.1.pk f.1 := by
    unfold muOf
    rw [free (h.1.off (y := k.1.pk.encode) (by rw [Key.length_encode]; decide))]
    exact congrArg _ (free (by_contra fun c => n (h.2 _ c)))
  unfold point at e
  rw [free e, mu, show highOf (seen G s.1.2) k.1.pk f.2 = highOf (truth G) k.1.pk f.2 by unfold highOf; rw [short]] at b
  exact ⟨a, b⟩

/-! ## The box that writes nothing -/
variable (g : Tables)
theorem vis_none (s : Cover) : vis (s, fun _ => none) = s := funext fun _ => Option.or_none
theorem late_plain (spread : Spread) (part : Parting k.1.wMatrix) (x) (s : Board) (n) (h : Room C (s, n, fun _ => none)) :
    ∃ n', late C g false k x (s, n, fun _ => none) =
      (answers C (merged g) k (forger C k) x s).map fun r => (r.1, r.2, n', fun _ => none) := by
  obtain ⟨t, s⟩ := s
  rcases calm_or t x with c | ⟨τ, msg, W, d, rfl, e, w⟩
  · exact ⟨n, by rw [late_calm C g false k c, look_none]⟩
  refine ⟨n + 1, ?_⟩
  have o (μ) : (forger C k).opens d μ W s = sample gateKeys >>= unmarked k call d μ W s := if_neg (by simp [w])
  rw [late_opens C g false k spread part e w msg W s (h.lt C e).1, answers, serve_opens _ _ _ _ e,
    yields_digest (hash := (forger C k).hash s) (yields_seen _ s), o, fixed_map, PMF.map_comp, Proof.Hops.Core.fixed_sample,
    PMF.map_bind]
  simp only [Bool.false_eq_true, if_false, PMF.bind_const, look_none, vis_none]; rfl
def forged (o : Output) : ℝ≥0∞ := if ∃ f ∈ o, Valid (truth G) k.1.pk f then 1 else 0
theorem late_le (spread : Spread) (p : Caller) : val (late C g false k) (ends g k) p onset ≤
    val (flagged C (merged g) k) (fun o s => forged (merged g) k o + indB s.2) p (outset, false) := by
  by_cases fine : Fine k
  swap; · exact ((avg_le_avg fun _ _ => (if_neg fine).le).trans (avg_const ..).le).trans zero_le
  refine val_le_rel (fun s u => s.1 = u.1 ∧ (s.2.2 = fun _ => none) ∧ Tidy C s ∧ Sane (merged g) k u) ?_ ?_ p _ _
    ⟨rfl, rfl, tidy_onset C, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
  · rintro o ⟨s, n, _⟩ ⟨_, b⟩ ⟨rfl, rfl, -, h⟩
    rw [ends, if_pos fine, event, vis_none]
    split_ifs with w
    swap; · exact zero_le
    obtain ⟨f, rfl, a, -, c⟩ := w
    by_cases e : b = true
    · exact le_add_left (if_pos e).ge
    · exact le_add_right (if_pos ⟨f, rfl, valid_true _ k h e a c⟩).ge
  · rintro x ⟨s, n, _⟩ ⟨_, b⟩ F F' ⟨rfl, rfl, h, h'⟩ i
    have keep := late_tidy C g false k spread fine.2.1 x _ h
    obtain ⟨n', e⟩ := late_plain C k g spread fine.2.1 x s n h.1
    rw [e, flagged_fst C _ k x (s, b), PMF.map_comp] at keep ⊢
    rw [Proof.Hops.Core.avg_map]
    exact avg_le_avg fun r hr => i r.1 _ r.2
      ⟨rfl, rfl, keep _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩), flagged_sane C _ k x _ h' r hr⟩
theorem forged_le (p : Caller) (few : Leaves Key.Hinted p) :
    val (flagged C G k) (fun o _ => forged G k o) p (outset, false) ≤
      fixed G (running C k p >>= fun r => accepting k.1.pk r.1) true := by
  refine (val_proj Prod.fst (flagged_fst C G k) (fun o _ => forged G k o) p (outset, false)).symm.trans_le
    (le_of_le_of_eq (val_leaves (fun o _ h => ?_) few _) (fixed_run G _ (fun o _ => accepting k.1.pk o) p _).symm)
  unfold forged
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨y, rfl, a⟩ := w
  rw [fixed_accepting, decide_eq_true ⟨a, h y rfl⟩]; exact (PMF.pure_apply_self _).ge
theorem flag_eq (p : Caller) : val (flagged C G k) (fun _ s => indB s.2) p (outset, false) =
    fixed G (Prod.snd <$> (running C k p).serve flagger false) true := by
  have e := fixed_run G (Law.nest ((forger C k).serve C k.1.pk) flagger) (fun _ s => pure s.2) p (outset, false)
  rw [Law.serve_serve, bind_map_left] at e
  exact Eq.trans (congrArg (val _ · _ _) (funext fun _ => funext fun s => (pure_true s.2).symm)) e.symm
variable (law : Mat → PMF (Vec 6 Fq))
def looping (B : Given → Caller) : Prog Inner Inner.Ans Bool :=
  Prod.snd <$> (sample (plainsOn C law) >>= fun k => running C k (B k.1)).serve flagger false
theorem looping_le (B) (n : ℕ) (few : Few B n) :
    (lazy Inner.dist (looping C law B) (fun _ => none) true).toReal ≤ (n + own C) / 2 ^ 512 := by
  have := left_start C
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (flag_few _ (n + own C) _ (fun k _ => ?_) fun _ _ e => by cases e)).trans_eq ?_
  · exact calls_served (o := Call.isOra) (fun s : Board => left C s.1) (spare_spends C (fun z => calls_one z)
      (fun _ _ => calls_sample _) k k.1.pk) (few k.1) (by show left C .start + n ≤ _; unfold own; omega)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), mul_one_div, Nat.cast_add]
theorem forges : Forges := fun spread boxes C law B n few hint => by
  obtain ⟨P, e, e'⟩ := boxes C law false B
  have h := lazy_le bothLaw P ((forging C law B).via route) ((looping C law B).via route) 1 0 fun g => by
    rw [e', one_mul, add_zero, fixed_route, fixed_route]
    refine le_of_le_of_eq (avg_le_avg fun k _ => ?_) ((avg_add ..).trans (congrArg₂ _ (bind_true ..) (bind_true ..)).symm)
    exact (late_le C k g spread _).trans ((val_add ..).trans_le
      (add_le_add (forged_le C _ k _ (hint _)) (flag_eq C _ k _).le))
  rw [one_mul, add_zero, lazy_route, lazy_route] at h
  refine le_trans ?_ (add_le_add_right (looping_le C law B n few) _)
  rw [e, accepted_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
end Graupel.Flat.Signer.End
