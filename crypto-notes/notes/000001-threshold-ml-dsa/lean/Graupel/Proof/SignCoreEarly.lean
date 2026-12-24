import Graupel.Proof.SignCoreSwap
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Lock (Stage)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q α σ τ : Type} {R : Q → Type}

theorem val_le_scaled {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (W : σ → ℝ≥0∞) (last : ∀ a s t, Rel s t → fin a s ≤ W s * fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ W s' * F' (r, t')) →
      avg (h x s) F ≤ W s * avg (h' x t) F') (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ W s * val h' fin' p t := by
  induction p with
  | ret a => exact fun s t r => by rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => exact fun s t r => by rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih => exact fun s t r => by rw [val_ask, val_ask]; exact step x s t _ _ r fun y s' t' => ih y s' t'
theorem avg_le_one {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
  (avg_le_avg fun a _ => h a).trans (avg_const ..).le

variable (C : Caps) (E : Engine) (g : (z : Inner) → z.Ans)
structure Twins (s s' : Tries E.Block × Cover) : Prop where
  (blocks : s.1.blocks = s'.1.blocks) (used : s.1.used = s'.1.used) (mus : s.1.mus = s'.1.mus) (set : s.2 = s'.2)
  (stage : ∀ τ, Alike (s.1.stage τ) (s'.1.stage τ))
def left (s : Tries E.Block × Cover) : ℝ≥0∞ := .ofReal phi ^ (C.tries - s.1.used.length)
theorem alike_update {f f' : Name → Stage (Vec 5 Fq)} (h : ∀ τ, Alike (f τ) (f' τ)) (τ) {a a'} (u : Alike a a') (τ') :
    Alike (update f τ a τ') (update f' τ a' τ') := by
  by_cases e : τ' = τ
  · subst e; simpa using u
  · simpa [update_of_ne e] using h τ'
theorem twins_step (k : Holder) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) (x) (s s') (F F') (h : Twins E s s')
    (u : ∀ r t t', Twins E t t' → F (r, t) ≤ left C E t * F' (r, t')) :
    avg (fixed g ((code C E .hidden k).serve C k.pk x s)) F ≤
      left C E s * avg (fixed g ((code C E .early k).serve C k.pk x s')) F' := by
  obtain ⟨t, set⟩ := s; obtain ⟨t', _⟩ := s'; obtain ⟨hb, hu, hm, rfl, hs⟩ := h
  dsimp only at hb hu hm hs
  have same : Twins E (t, set) (t', set) := ⟨hb, hu, hm, rfl, hs⟩
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, avg_map, avg_map, ← avg_mul]
    exact avg_le_avg fun r _ => u _ _ _ same
  · rw [serve_more, serve_more, fixed_map, fixed_map, avg_map, avg_map, ← avg_mul, ← hb]
    refine avg_le_avg fun r _ => ?_
    rcases r with _ | r
    exacts [u _ _ _ same, u _ _ _ ⟨congrArg (· ++ _) hb, hu, hm, rfl, hs⟩]
  · by_cases ready : ∃ b, Ready C x t b
    · obtain ⟨b, r⟩ := ready
      have r' : Ready C x t' b := ⟨hb ▸ r.1, by
        have := hs x.τ; rw [r.2.1] at this; cases e : t'.stage x.τ <;> simp_all [Alike], hu ▸ r.2.2⟩
      have more : left C E (t, set) = .ofReal phi * left C E (t.shut x, set) := by
        have := r.2.2.2
        rw [left, left, ← pow_succ']; congr 1; simp only [Tries.shut, List.length_cons]; omega
      rw [more]
      cases m : x.m with
      | none =>
        have a : fixed g ((code C E .hidden k).split x b) = (dither E x b).map (image k.pk.A) := rfl
        have a' : fixed g ((code C E .early k).split x b) = unif _ := PMF.bind_pure _
        rw [serve_split _ _ _ _ r m, serve_split _ _ _ _ r' m, fixed_map, fixed_map, avg_map, avg_map, mul_assoc, ← avg_mul,
          a, a', Hops.Core.avg_map]
        refine le_trans ?_ (avg_image G x.wide (scaledNonce (E.nonce b x.k) - x.u) _)
        refine avg_le_avg fun y _ => u _ _ _ ?_
        exact ⟨hb, congrArg (_ :: ·) hu, hm, rfl, alike_update hs _ trivial⟩
      | some m' =>
        have y {δ : Type} := yields_read (ev := (fixed g : Prog Inner Inner.Ans δ → _)) (Yields.call g) set
        rw [serve_opens _ _ _ _ r m, serve_opens _ _ _ _ r' m]
        refine le_of_eq_of_le (congrArg (avg · F) ((yields_digest y _ _ _).trans (fixed_map ..)))
          (le_of_le_of_eq ?_ (congrArg (_ * avg · F') ((yields_digest y _ _ _).trans (fixed_map ..))).symm)
        rw [avg_map, avg_map]
        refine opens_le C E g k T G _ x _ b set _ fun w a a' s al e => ?_
        simp only [comp, e]
        exact u _ _ _ ⟨hb, congrArg (_ :: ·) hu, congrArg (_ :: ·) hm, rfl, alike_update hs _ al⟩
    · have no : ∀ b, ¬ Ready C x t' b := fun b r => ready ⟨b, hb ▸ r.1, by
        have := hs x.τ; rw [r.2.1] at this; cases e : t.stage x.τ <;> simp_all [Alike], hu ▸ r.2.2⟩
      rw [serve_refused _ _ _ _ (not_exists.1 ready), serve_refused _ _ _ _ no, fixed_pure, fixed_pure, avg_pure, avg_pure]
      exact u _ _ _ same
  · have al := hs x.τ
    cases e : t.stage x.τ <;> cases e' : t'.stage x.τ <;> rw [e, e'] at al <;> try exact al.elim
    case ready.ready =>
      rw [serve_lock _ _ _ _ e, serve_lock _ _ _ _ e', fixed_map, fixed_map, avg_map, avg_map, ← avg_mul]
      refine le_of_eq_of_le (congrArg (fun p => avg (fixed g p) _) (unlocked_alike C call x al)) (avg_le_avg fun r _ => ?_)
      exact u _ _ _ ⟨hb, hu, hm, rfl, alike_update hs _ trivial⟩
    all_goals
      rw [serve_locked _ _ _ _ (by simp [e]), serve_locked _ _ _ _ (by simp [e']), fixed_pure, fixed_pure, avg_pure, avg_pure]
      exact u _ _ _ same
def running (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : Prog Inner Inner.Ans Bool :=
  run (code C E m k) C k.pk ((code C E m k).forges k.pk) (B k.given) (.start, fun _ => none)
def worth (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (running C E m B k) (fun _ => none) true
theorem worth_le (B k) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) :
    worth C E .hidden B k ≤ .ofReal phi ^ C.tries * worth C E .early B k := by
  refine (lazy_le _ _ (running C E .early B k) (pure false) (.ofReal phi ^ C.tries) 0 fun g => ?_).trans
    (by simp [lazy_pure, worth])
  refine le_trans ?_ (le_self_add.trans le_self_add)
  rw [running, running, run, run, fixed_run, fixed_run]
  refine val_le_scaled (Twins E) (left C E) (fun o s t h => ?_) (twins_step C E g k T G) _ _ _
    ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩
  have y (s : Cover) := yields_read (ev := (fixed g : Prog Inner Inner.Ans Bool → _)) (Yields.call g) s
  rw [(yields_forges _ _ o s (y s.2)).fixed, (yields_forges _ _ o t (y t.2)).fixed, h.set, h.mus]
  exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_phi))
def rough (A : Mat) : ℝ≥0∞ := if Smooth A then 0 else 1
end Graupel.Proof.Sign
