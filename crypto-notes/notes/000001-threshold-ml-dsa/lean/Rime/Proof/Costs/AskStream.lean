import Common.Hops.Proof.PassTop
import Rime.Proof.Costs.AskSpec
import Rime.Proof.Costs.Tool
import Rime.Proof.OpenSessions.OnceCalm
import Rime.Proof.OpenSessions.StreamVia
open Common Common.Hop
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Sess
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ℓ : Line}
theorem avg_on (p : PMF β) {f f' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = f' b) : avg p f = avg p f' :=
  le_antisymm (avg_le_avg fun b e => (h b e).le) (avg_le_avg fun b e => (h b e).ge)
theorem val_one {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (good : σ → Prop)
    (stay : ∀ x s, good s → ∀ r ∈ (h x s).support, good r.2) (one : ∀ a s, good s → fin a s = 1) (p : Prog Q R α) :
    ∀ s, good s → val h fin p s = 1 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (one a s b)
  | draw q k ih => exact fun s b => by rw [val_draw, avg_on _ fun y _ => ih y s b]; exact avg_const ..
  | ask x k ih => exact fun s b => by rw [val_ask, avg_on _ fun r e => ih r.1 r.2 (stay x s b r e)]; exact avg_const ..
theorem val_same {h h' : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (good : σ → Prop)
    (stay : ∀ x s, good s → ∀ r ∈ (h x s).support, good r.2) (stay' : ∀ x s, good s → ∀ r ∈ (h' x s).support, good r.2)
    (same : ∀ x s, ¬ good s → h x s = h' x s) (one : ∀ a s, good s → fin a s = 1) (p : Prog Q R α) (s : σ) :
    val h fin p s = val h' fin p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact avg_on _ fun b _ => ih b s
  | ask x k ih =>
    by_cases b : good s
    · rw [val_one good stay one _ s b, val_one good stay' one _ s b]
    · rw [val_ask, val_ask, same x s b]; exact avg_on _ fun r _ => ih r.1 r.2
variable (W : World ℓ.n)
theorem box_won (f : Bytes → Prog Q R Out) (draw x) (s : Tries.State ℓ) : Leaves (·.2.2 = true) (boxAnswer W f draw x (s, true)) := by
  cases x
  case bind =>
    simp only [boxAnswer]
    split
    · split
      · refine leaves_bind (leaves_true _) fun o _ => ?_
        cases o
        · rfl
        · exact leaves_bind (leaves_true _) fun _ _ => rfl
      · rfl
    · rfl
  all_goals exact leaves_map _ fun _ => rfl
theorem cut_won (f : Bytes → Prog Q R Out) (draw x) (s : Tries.State ℓ) : Leaves (·.2.2 = true) (cutAnswer W f draw x (s, true)) := by
  cases x
  case bind => rfl
  all_goals exact box_won W f draw _ s
theorem cut_open (f : Bytes → Prog Q R Out) (draw x) (s : Tries.State ℓ) : cutAnswer W f draw x (s, false) = boxAnswer W f draw x (s, false) := by
  cases x <;> rfl
theorem via_cut (r : (x : Q) → Prog Q' R' (R x)) (f : Bytes → Prog Q R Out) (draw x s) :
    (cutAnswer W f draw x s).via r = cutAnswer W (fun y => (f y).via r) (fun P => (draw P).via r) x s := by
  obtain ⟨s, _ | _⟩ := s
  · rw [cut_open, cut_open, via_boxAnswer]
  · have k := via_boxAnswer r W f draw x (s, true)
    cases x
    case bind => rfl
    all_goals exact k
theorem lazy_of (p p' : P Bool) (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    lazy fipsLaw p (fun _ => none) true ≤ lazy fipsLaw p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le fipsLaw p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
theorem odds_cut (weak : Bool) (B) (μ : PMF β) (φ : β → Strings) :
    odds (((toStreamsCut ℓ W weak).run B ()).via fun _ => φ <$> sample μ) = (boxBy W weak (twice (φ <$> sample μ))).chance B := by
  have l : (toStreamsCut ℓ W weak).run B () = aside fipsLaw (play boxFirst (cutAnswer W (fun y => call (Sum.inr y)) (twice (Sess.above ())))
    (boxLast (fun y => call (Sum.inr y)) weak) B) := rfl
  have f {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) : (boxFirst (ℓ := ℓ)).via r = boxFirst := rfl
  have e : odds (((toStreamsCut ℓ W weak).run B ()).via fun _ => φ <$> sample μ) = (Game.on (V := fun _ => Out) fipsLaw boxFirst
      (cutAnswer W call (twice (φ <$> sample μ))) (boxLast call weak)).chance B := by
    have r : (Game.on (V := fun _ => Out) fipsLaw boxFirst (cutAnswer W call (twice (φ <$> sample μ))) (boxLast call weak)).run B () =
      aside fipsLaw (play (lower boxFirst) (fun x s => lower (cutAnswer W call (twice (φ <$> sample μ)) x s))
        (fun a s => lower (boxLast call weak a s)) B) := rfl
    rw [Game.chance, l, r, aside, aside, Hop.via_map, via_keeps, via_play]
    simp only [lower, via_cut, via_boxLast, via_twice, f]
    rfl
  have k (g : Bytes → Out) : fixed g (play boxFirst (cutAnswer W call (twice (φ <$> sample μ))) (boxLast call weak) B) true =
      fixed g (play boxFirst (boxAnswer W call (twice (φ <$> sample μ))) (boxLast call weak) B) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run]
    refine avg_on _ fun y _ => val_same (·.2 = true) ?_ ?_ ?_ ?_ _ _
    · rintro x ⟨s, _⟩ ⟨⟩; exact leaves_fixed (cut_won W _ _ x s) g
    · rintro x ⟨s, _⟩ ⟨⟩; exact leaves_fixed (box_won W _ _ x s) g
    · rintro x ⟨s, _ | _⟩ b
      · rw [cut_open]
      · exact absurd rfl b
    · rintro a ⟨s, _⟩ ⟨⟩; simp [boxLast, fixed_pure]
  rw [e, boxBy, chance_on, chance_on]
  exact congrArg ENNReal.toReal (le_antisymm (lazy_of _ _ fun g => (k g).le) (lazy_of _ _ fun g => (k g).ge))
theorem none_side {γ : Type} (p : P γ) : Law.Calls (onBelow (Q' := Unit) fun _ => true)
    (p.via (R' := Common.Two (fun _ : Unit => Strings) fun _ : Bytes => Out) fun y => call (Sum.inr y)) 0 :=
  calls_via (k := 0) (c := fun _ => false) (calls_none p) fun _ => calls_call _ (Nat.le_refl 0)
theorem leaves_via {γ : Type} {P : γ → Prop} {p : Prog Q R γ} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
theorem same_length (x : Tries.Call ℓ) (s : Tries.State ℓ) (h : ∀ r mu pick off, x ≠ .bind r mu pick off) :
    Leaves (·.2.bound.length = s.bound.length) (Tries.answer W x s) := by
  cases x <;> simp only [Tries.answer]
  case f => exact leaves_map _ fun _ => rfl
  case tries => split; exacts [leaves_map _ fun _ => rfl, rfl]
  case deal => split <;> rfl
  case load => split; split <;> rfl; rfl
  case bind => exact absurd rfl (h _ _ _ _)
  case sign =>
    split
    · split
      · rfl
      · exact fun _ _ => List.length_set ..
    · rfl
theorem twice_calls (P : Place) : Law.Calls (onBelow (Z := Bytes) fun _ : Unit => true)
    (twice (R := Common.Two (fun _ : Unit => Strings) fun _ : Bytes => Out) (ℓ := ℓ) (Sess.above ()) P) (ℓ.K * 2) :=
  Law.calls_map.2 (calls_each fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun x => by
    cases gaussianSample (32 * P.V, 1) (P.V, 1) x
    exacts [Law.calls_map.2 (calls_one _), trivial])
theorem steer_side (A t h mu w) : Law.Calls (onBelow (Q' := Unit) fun _ => true)
    (steer (R := Common.Two (fun _ : Unit => Strings) fun _ : Bytes => Out) (fun y => call (Sum.inr y)) A t h mu w) 0 := by
  have := none_side (steer call A t h mu w)
  rw [via_steer] at this
  exact this
theorem last_side (weak a) (s : Tries.State ℓ × Bool) : Law.Calls (onBelow (Q' := Unit) fun _ => true)
    (boxLast (R := Common.Two (fun _ : Unit => Strings) fun _ : Bytes => Out) (fun y => call (Sum.inr y)) weak a s) 0 := by
  have := none_side (boxLast call weak a s)
  rw [via_boxLast] at this
  exact this
theorem cut_free (weak : Bool) : Free (toStreamsCut ℓ W weak) Tries.Call.isOra (onBelow fun _ => true) (2 * ℓ.K * W.qS) := by
  refine ⟨fun _ => True, fun s => if s.2 then 0 else 2 * ℓ.K * (W.qS - s.1.bound.length), fun _ _ _ => ⟨trivial, by simp⟩,
    fun x s m hx _ => ?_, fun a s _ => ?_⟩
  · obtain ⟨s, won⟩ := s
    by_cases b : ∃ r mu pick off, x = .bind r mu pick off
    · obtain ⟨r, mu, pick, off, rfl⟩ := b
      cases won
      swap
      · exact ⟨trivial, le_rfl⟩
      show Law.Spends _ (boxAnswer W _ _ (.bind r mu pick off) (s, false)) _ _
      simp only [boxAnswer]
      split
      · split
        · rename_i l
          obtain ⟨d, e⟩ := Nat.exists_eq_add_of_lt l
          have e' : W.qS - s.bound.length = d + 1 := by omega
          refine Law.spends_bind.2 (Law.spends_of_calls (twice_calls _) (by simp only [e', Bool.false_eq_true, if_false]; nlinarith)
            fun o j lj => ?_)
          simp only [e', Bool.false_eq_true, if_false] at lj
          cases o
          · exact ⟨trivial, by simp only [if_true]; rw [Nat.mul_add] at lj; omega⟩
          · refine Law.spends_bind.2 (Law.spends_of_calls (k := ℓ.K * 0) (calls_each fun k => ?_) (by omega) fun _ j' lj' => ⟨trivial, ?_⟩)
            · exact steer_side ..
            · have : W.qS - (s.bound.length + 1) = d := by omega
              simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton, this]
              rw [Nat.mul_add] at lj; omega
        · exact ⟨trivial, le_rfl⟩
      · exact ⟨trivial, le_rfl⟩
    · have e : (toStreamsCut ℓ W weak).host x (s, won) = (fun r => (r.1, r.2, won)) <$> (Tries.answer W x s).via fun y => call (Sum.inr y) := by
        cases x <;> first | exact absurd ⟨_, _, _, _, rfl⟩ b | (cases won <;> rfl)
      rw [e]
      refine Law.spends_map.2 ?_
      exact Pass.spends_up (spends_of (none_side _) (leaves_via (same_length W x s fun _ _ _ _ h => b ⟨_, _, _, _, h⟩) _))
        (Nat.zero_le _) fun y _ _ u v => ⟨trivial, by dsimp only at u v ⊢; rw [u]; omega⟩
  · exact Law.calls_mono (last_side weak a s) (Nat.zero_le _)
theorem streamsCut : Streams := fun ℓ W weak => ⟨fun B => (congrArg₂ (fun x y => |x - y|) (odds_cut W weak B _ _) (odds_cut W weak B (unif Strings) id)).trans
    (congrArg₂ (fun x y => |x - y|) (odds_streams W weak B _ _) (odds_streams W weak B (unif Strings) id)).symm,
  fun A => Pass.sends_layer (o' := fun _ => false) (c := fun _ => 1) (fun x s h => by
    cases x
    case f y => exact ⟨call (Sum.inr y), by obtain ⟨s, _ | _⟩ := s <;> rfl, fun _ => weigh_side _ le_rfl⟩
    all_goals cases h) ((cut_free W weak).own A)⟩
end Rime.Costs
