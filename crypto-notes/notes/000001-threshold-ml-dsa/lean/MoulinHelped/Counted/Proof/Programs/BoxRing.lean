import MoulinHelped.Counted.Proof.Programs.BoxCoreHost
import MoulinHelped.Counted.Proof.Programs.BoxStep
open Cost Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Box
open Classical Finset Shared.Games Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

open MoulinMajority.Reduction (below)
open MoulinMajority.IdealSigner (Call)
variable {π r κ : ℕ} {φ : Fees} {l : List KeyState} {k : KeyState}

def ringParts (l : List KeyState) := (l.length, fun i : ℕ => l[i]?)
abbrev ring : _root_.Cost.Rep (List KeyState) := via' ringParts (_root_.Cost.both tally (table (maybe holder)))
theorem ev_count (h : Ev E v l ring c m) : Ev E v l.length tally (.comp .fst c) (m + 1 + 1) := h.comp fun _ g => ev_fst' g.1
theorem ev_keys (h : Ev E v l ring c m) : Ev E v (fun i : ℕ => l[i]?) (table (maybe holder)) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ g => ev_snd'' g.2
theorem get_append : (fun i : ℕ => (l ++ [k])[i]?) = Function.update (fun i => l[i]?) l.length (some k) := by
  funext i; rw [Function.update_apply, List.getElem?_append]; split_ifs with e e' e'
  · omega
  · rfl
  · simp [e']
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem get_set (e : κ < l.length) : (fun i : ℕ => (l.set κ k)[i]?) = Function.update (fun i => l[i]?) κ (some k) := by
  funext i; rw [Function.update_apply, List.getElem?_set]
  by_cases h : i = κ
  · rw [if_pos h, if_pos h.symm, if_pos e]
  · rw [if_neg h, if_neg (Ne.symm h)]
theorem ev_write {g : ℕ → Option α} {i x} {s : _root_.Cost.Rep α} (h : Ev E v g (table (maybe s)) c m) (h' : Ev E v i (sized b) c' m')
    (h'' : Ev E v x s c'' m'') : Ev E v (Function.update g i (some x)) (table (maybe s)) (ap .put c (.pair c' (.pair (.num 1) c'')))
      (m + (m' + (m'' + 3) + 1) + 1 + 2 * b + 1) := inferInstance
def grow (l : List KeyState) (cls : Moulin.Proof.Class) (s : Pair) : Option ℕ × List KeyState :=
  (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩])
theorem grow_made : Made (2 ^ 7) fun c => ∀ E (x : List KeyState × Moulin.Proof.Class × Pair) w, x.1.length < 2 ^ 260 →
    _root_.Cost.both ring (_root_.Cost.both (sized 2) secret) x w → Ev E w (grow x.1 x.2.1 x.2.2) (_root_.Cost.both (maybe cnt) ring) c (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E x w e p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have h₀ := ev_count (E := E) (ev_fst' p.1)
    have h₁ : Ev E w x.1.length (sized (wd (2 ^ 260))) _ _ := h₀.as fun _ => upto_sized
    have h₂ := ev_keys (E := E) (ev_fst' p.1)
    have h₃ : Ev E w (⟨x.2.1, x.2.2, [], none, none, ⟨[], []⟩⟩ : KeyState) holder _ _ := inferInstance
    have h₄ := ev_write h₂ h₁ h₃
    refine ((ev_pair (ev_some (h₁.as (r' := cnt) fun _ => sized_le (by decide +kernel))) (ev_pair (tally_succ h₀ e le_rfl) h₄)).as
      fun _ g => ⟨g.1, ?_⟩).le (by decide +kernel)
    change _root_.Cost.both tally _ (_, _) _
    rw [grow, List.length_append, get_append]; exact g.2
  · exact Sized.out.trans (by decide +kernel)
def settled (l : List KeyState) (κ : ℕ) (o : Option (α × KeyState)) : Option α × List KeyState :=
  o.elim (none, l) fun x => (some x.1, l.set κ x.2)
theorem settled_made : Made (2 ^ 7) fun c => ∀ E (α : Type) (s : _root_.Cost.Rep α) (x : List KeyState × ℕ) o t w, x.2 < x.1.length →
    _root_.Cost.both ring (sized (2 ^ 16)) x t → maybe (_root_.Cost.both s holder) o w →
    Ev E (pair t w) (settled x.1 x.2 o) (_root_.Cost.both (maybe s) ring) c (2 ^ 18) := by
  apply Exists.intro; refine ⟨fun E α s x o t w e p p' => ?_, ?_⟩
  · have : Has _ x t := ⟨p⟩
    have h := Ev.caseOption (E := E) (v := pair t w) (r' := _root_.Cost.both (maybe s) ring) (settled x.1 x.2) (ev_snd p') (ev_pair evNone inferInstance)
      fun z => have L : Ev E (pair (pair t w) z.w) x.1 ring _ _ := inferInstance
        (ev_pair (ev_some (inferInstance : Ev E _ z.a.1 s _ _)) (ev_pair (ev_count L) (ev_write (ev_keys L)
          (inferInstance : Ev E _ x.2 (sized (2 ^ 16)) _ _) (inferInstance : Ev E _ z.a.2 holder _ _)))).as fun _ g => ⟨g.1, by
          change _root_.Cost.both tally _ ((x.1.set x.2 z.a.2).length, fun i : ℕ => (x.1.set x.2 z.a.2)[i]?) _
          rw [List.length_set, get_set e]; exact g.2⟩
    exact h.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

abbrev onePort (E : Library) (b : ℕ) (φ : Fees) := atop E (boxPort b φ)
theorem askBelow {z : Ora} {t u} (h : sized (big b) z u) : _root_.Cost.Ex E δ (onePort E b φ) (pair t u) (call (.inl (.ora z))) (oraReply z)
    (.comp .ask (.pair (.num 0) .snd)) (3 + (big b + 2) + (φ.ora + 70) + 1) :=
  exAsk (J := onePort E b φ) (x := .inl (.ora z)) ⟨pair (num 0) u, _, rfl, ⟨⟨_, rfl, ⟨rfl, h⟩, by simp [Val.fst, MoulinMajority.IdealSigner.Call.isOra]⟩, by
    have := h.2; simp only [Val.size, Nat.size_zero]; omega⟩, le_rfl⟩ le_rfl
theorem viaBelow : Via E δ (onePort E b φ) v (fun z => call (.inl (.ora z))) (oraPort b (big b + φ.ora + 100)) (.num 0)
    (.comp .ask (.pair (.num 0) .snd)) 1 :=
  Via.of (x := ()) (r' := any) ⟨_, _, rfl, trivial, le_rfl⟩ fun t _ => Vias.of (fun _ _ g => by cases g.1) fun z u g => by
    obtain rfl := Sum.inl.inj g.1
    exact ⟨_, askBelow ⟨rfl, g.2⟩, by change _ ≤ big b + φ.ora + 100; omega⟩

variable (C : Caps) (r)
theorem host_key (cls) : (oneKey C r).host (.key cls) l = if l.length = lim r ∧ lim r < lim C.keys then
      call (R := Two MoulinMajority.IdealSigner.Call.Reply Nothing) (.inl (.key cls)) >>= fun _ => pure (grow l cls 0)
    else if l.length < lim C.keys then sample keyLaw >>= fun s => pure (grow l cls s) else pure (none, l) := by
  change ite _ _ (MoulinMajority.Reduction.below (ite _ _ _)) = _
  by_cases e : l.length = r ∧ r < C.keys
  · rw [if_pos e, if_pos (show l.length = lim r ∧ lim r < lim C.keys from e), grow, e.1]; rfl
  · rw [if_neg e, if_neg (show ¬ (l.length = lim r ∧ lim r < lim C.keys) from e)]
    by_cases e' : l.length < C.keys
    · rw [if_pos e', if_pos (show l.length < lim C.keys from e')]; rfl
    · rw [if_neg e', if_neg (show ¬ l.length < lim C.keys from e')]; rfl
theorem key_one : Made (2 ^ 13) fun c => ∀ [Bounded C] [Fact (r ≤ 2 ^ 260)] (E : Library) [Dice E] δ b φ cls l t, ring l t →
    _root_.Cost.Ex E δ (onePort E b φ) (pair (code (1, cls)) t) ((oneKey C r).host (.key cls) l) (_root_.Cost.both (maybe cnt) ring) c (2 ^ 28 + φ.move) := by
  apply Exists.intro; refine ⟨fun E _ δ b φ cls l t p => ?_, ?_⟩
  · have z : (code cls).size ≤ 2 := by cases cls <;> decide
    have L : Ev E (pair (code (1, cls)) t) l.length tally _ _ := ev_count (ev_snd p)
    have K : Ev E (pair (code (1, cls)) t) cls (sized 2) (.comp .snd .fst) 3 := ⟨_, _, rfl, ⟨rfl, z⟩, le_rfl⟩
    have Z : ∀ u, Ev E u (0 : Pair) secret _ _ := fun u => (inferInstance : Ev E u ((0, 0) : Pair) (pairOf' 3) _ _).into'
    rw [host_key]
    refine (Chain.Ex.if (r' := _root_.Cost.both (maybe cnt) ring) inferInstance (fun e => Chain.Ex.next
      (exAsk (J := onePort E b φ) (x := .inl (.key cls)) (s := 5) (f := φ.move + 70) (c := .fst) (m := 1) ⟨_, _, rfl,
        ⟨⟨_, rfl, rfl, by simp [code, Val.fst, MoulinMajority.IdealSigner.Call.isOra]⟩, by
          change (pair (num 1) (code cls)).size ≤ 5; simp only [Val.size, sz]; omega⟩, le_rfl⟩ le_rfl) fun _ u _ =>
        Chain.Ex.done ((ev_pair (ev_snd p).inRound (ev_pair K.inRound (Z _))).comp fun w =>
          grow_made.spec E (l, cls, 0) w (e.1.trans_lt (e.2.trans_le Bounded.keys))))
      fun _ => Chain.Ex.if inferInstance (fun e => Chain.Ex.next (keyLaw_made.spec E δ _ _ _ _) fun s u g =>
        Chain.Ex.done ((ev_pair (ev_snd p).inRound (ev_pair K.inRound (ev_snd g))).comp fun w =>
          grow_made.spec E (l, cls, s) w (e.trans_le Bounded.keys))) fun _ => Chain.Ex.done (ev_pair evNone (ev_snd p))).mono
      (fun _ _ => id) ?_
    norm_num [wd_eq, size_log']; omega
  · exact Sized.out.trans (by decide +kernel)
theorem host_under (y) : (oneKey C r).host (.under κ y) l = if κ = lim r then
      call (R := Two MoulinMajority.IdealSigner.Call.Reply Nothing) (.inl (.under 0 y)) >>= fun o => pure (o, l)
    else l[κ]?.elim (pure (none, l)) fun k => MoulinMajority.Reduction.below (MoulinMajority.IdealSigner.step C y k) >>= fun o => pure (settled l κ o) := by
  change ite _ _ _ = _
  by_cases e : κ = r
  · exact (if_pos e).trans (if_pos e).symm
  · refine (if_neg e).trans (Eq.trans ?_ (if_neg e).symm)
    rw [MoulinMajority.IdealSigner.answer]
    cases l[κ]?
    · rfl
    · exact (via_map _ _ _).trans (congrArg (· <$> _) (funext fun o => by cases o <;> rfl))
theorem under_one : Made (2 ^ 21 + 2 ^ 10) fun c => ∀ [Bounded C] [Fact (r ≤ 2 ^ 260)] (E : Library) [Dice E] [Flips E] δ π [Gauss E δ π]
    b φ κ y l u p t, sized (2 ^ 16) κ u → stepCall b y p → ring l t →
    _root_.Cost.Ex E δ (onePort E b φ) (pair (pair u p) t) ((oneKey C r).host (.under κ y) l) (_root_.Cost.both (maybe (stepValue y)) ring) c
                  (2 ^ 43 + 2 ^ 34 + 2 ^ 9 * b + 11264 * π + 34 * φ.ora + φ.move) := by
  apply Exists.intro; refine ⟨fun E _ _ δ π _ b φ κ y l u p t hu hp ht => ?_, ?_⟩
  · have z := stepCall_size hp
    have K : Ev E (pair (pair u p) t) κ (sized (2 ^ 16)) (.comp .fst .fst) 3 := ⟨_, _, rfl, hu, le_rfl⟩
    have F := ev_keys (E := E) (ev_snd (v := pair u p) ht)
    have G : Ev E (pair (pair u p) t) l[κ]? (maybe holder) (ap .get _ _) _ :=
      F.op .get K fun _ _ g g' => ⟨by rw [g'.1]; exact g κ, Nat.mul_le_mul_left 2 g'.2⟩
    rw [host_under]
    refine (Chain.Ex.if (r' := _root_.Cost.both (maybe (stepValue y)) ring) inferInstance (fun _ => Chain.Ex.next
      (exAsk (J := onePort E b φ) (x := .inl (.under 0 y)) (s := b + 2 ^ 23 + 8) (f := φ.move + 70)
        (c := .pair (.num 2) (.pair (.num 0) (.pair (.comp .snd .fst) (.num 0)))) (m := 11) ⟨_, _, rfl,
        ⟨⟨_, rfl, ⟨num 0, p, rfl, ⟨rfl, by decide⟩, hp⟩, by simp [Val.fst, MoulinMajority.IdealSigner.Call.isOra]⟩, by
          simp only [Val.size, Val.fst, Val.snd, sz]; omega⟩, by decide +kernel⟩ le_rfl) fun o w g =>
        Chain.Ex.done (ev_pair (ev_snd g) (ev_snd ht).inRound))
      fun _ => Chain.Ex.some G (fun e => exAs' (by rw [e]; rfl) (Chain.Ex.done (ev_pair evNone (ev_snd ht)))) fun k w e g =>
        exAs' (by rw [e]; rfl) (Chain.Ex.next (k := fun o => pure (settled l κ o)) (Ex.via (H := viaBelow)
          (h := ((step_made C).spec E δ π b _ y k p w hp g).after (c' := .pair (.comp .snd (.comp .fst .fst)) .snd) rfl)) fun o w' g' =>
          Chain.Ex.done ((ev_pair (ev_snd ht) K).inRound.inRound.via (ev_snd g') fun _ _ =>
            settled_made.spec E _ _ (l, κ) o _ _ (List.getElem?_eq_some_iff.1 e).1))).mono (fun _ _ => id) ?_
    rw [big]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Box
