import Rime.BoundSessions.Proof.KeyGeneration.OpenClimb
import Rime.Proof.KeyGeneration.OpenTop
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit Twin Twin.ask Twin.lazy Twin.map TwinO twinO_discard twinO_pure)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Opening
export Rime.Keygen.Opening (avg_plus calls_none climb init unif_small unit unit_ne_top unit_real unmade unmade_init)
end Rime.BoundSessions.Keygen.Opening
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Keygen
namespace Opening
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {α β : Type} {k : Low' T → Bool}
theorem refuse_le {lv : ℕ} {x : Op T} {s : Box' T} {P : Box' T → Prop} (U : Tab (Below T)) (won : s.won = false)
    (tw : TwinO k (fun r r' => r = r' ∧ P r.2) (act C' ld lv s x) (act C' ld lv s x)) {F F' : Option x.Value × Held' T → ℝ≥0∞} {c : ℝ≥0∞}
    (dead : ∀ r, Dead r.2 → F r = 0) (next : ∀ y s' U', P s' → (∀ z, k z → U' z = U z) → F (y, s', U') ≤ F' (y, s', U') + c) :
    avg ((lazyT (ν T) (refuse C' ld lv s x) U).map fun r => (r.1.1, r.1.2, r.2)) F ≤
      avg ((lazyT (ν T) (refuse C' ld lv s x) U).map fun r => (r.1.1, r.1.2, r.2)) F' + c := by
  rw [avg_map, avg_map, ← avg_const (lazyT (ν T) (refuse C' ld lv s x) U) c, ← avg_plus, refuse]
  split_ifs with d
  · rw [lazyT_pure, avg_pure]; exact (dead _ ⟨by simpa [won] using d, won⟩).le.trans zero_le
  refine Twin.lazy _ (Twin.map (Rl' := fun a b => Dead (a.2, U) ∨ a = b ∧ P a.2) tw fun a b r => ?_) U fun a b U' r e => ?_
  · cases r with
    | none => exact .inl ⟨rfl, won⟩
    | some r => exact .inr ⟨by rw [r.1], r.2⟩
  · rcases r with r | ⟨rfl, r⟩
    · exact (dead (a.1, a.2, U') r).le.trans zero_le
    · exact next _ _ _ r e
def Rare (o : Act T α) (U : Tab (Below T)) : Prop := avg (lazyT (ν T) o.run U) (fun r => indB r.1.isSome) ≤ unit
theorem rare_fail (U) : Rare (failure : Act T α) U := (avg_pure (none, U) _).le.trans zero_le
theorem rare_bind {o : Act T α} {f : α → Act T β} {U} (tw : TwinO k Eq o o)
    (h : ∀ a U', (∀ z, k z → U' z = U z) → Rare (f a) U') : Rare (o >>= f) U := by
  refine ((congrArg (avg · _) (lazyT_bind o.run _ U)).trans (avg_bind ..)).le.trans ?_
  refine (Twin.lazy _ tw.run U (F' := fun _ => unit) fun a _ U' _ e => ?_).trans (avg_const ..).le
  cases a with
  | none => exact rare_fail U'
  | some a => exact h a U' e
theorem rare_must {b : Prop} {f : Unit → Act T β} {U} (h : b → Rare (f ()) U) : Rare (must b >>= f) U := by
  unfold must; split_ifs with e
  · simpa using h e
  · exact rare_fail U
theorem rare_read {c : Cell G} {U : Tab (Below T)} (new : U (.inr c) = none) (d : c.Ans) (small : c.law d ≤ unit) (f : Unit → Act T β) :
    Rare (up (cell c) >>= fun y => must (y = d) >>= f) U := by
  refine ((congrArg (avg · _) (lazyT_ask_none _ new)).trans (avg_bind ..)).le.trans ?_
  refine (avg_le_avg (F' := fun y => if y = d then 1 else 0) fun y _ => ?_).trans ?_
  · by_cases e : y = d
    · rw [if_pos e]; exact (avg_le_avg fun r _ => by unfold indB; split_ifs <;> simp).trans (avg_const _ 1).le
    · rw [if_neg e]
      show avg (lazyT _ (must (y = d) >>= f).run _) _ ≤ 0
      rw [must, if_neg e]; exact (avg_pure (none, _) _).le
  · simpa [avg, laws] using small
theorem rare_le {lv : ℕ} {x : Op T} {s : Box' T} {U : Tab (Below T)} (won : s.won = false) (h : Rare (act C' ld lv s x) U)
    {F : Option x.Value × Held' T → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (dead : ∀ r, Dead r.2 → F r = 0) :
    avg ((lazyT (ν T) (refuse C' ld lv s x) U).map fun r => (r.1.1, r.1.2, r.2)) F ≤ unit := by
  rw [avg_map, refuse]
  split_ifs with d
  · rw [lazyT_pure, avg_pure]; exact (dead _ ⟨by simpa [won] using d, won⟩).le.trans zero_le
  rw [lazyT_map, avg_map]
  refine (avg_le_avg fun r _ => ?_).trans h
  rcases r with ⟨_ | r, U'⟩
  · exact (dead _ ⟨rfl, won⟩).le
  · exact one _
def Inv (M : ℕ) (s : Held' T) (n : ℕ) : Prop := Fresh' s ∧ s.1.won = false ∧ s.1.watched.length + n ≤ M ∧
  (s.1.si = none → s.2 (.inr .si) = none) ∧ ∀ a ∉ s.1.kidded, ∀ c lab, s.2 (.inr (.own a (.id c lab))) = none
theorem rare_kid {M n} {s : Held' T} (i : Inv M s n) (a d) : Rare (act C' ld 12 s.1 (.guessKid a d)) s.2 := by
  simp only [act, kidOf, ownF, Nat.reduceLeDiff, if_true, LawfulMonad.bind_assoc]
  refine rare_must fun h => rare_bind (k := guarded none true) (twinO_got' _) fun _ U₁ e₁ =>
    rare_bind (k := guarded none true) (twinO_up (Twin.ask _ rfl fun _ => .ret rfl)) fun lab U₂ e₂ =>
    rare_bind (k := guarded none true) (twinO_discard ?_) fun _ U₃ e₃ =>
    rare_read (c := .own a (.id _ lab)) ?_ d (unif_small 64 (by norm_num) d) _
  · exact (twin_must _).then fun _ => (twinO_got' _).then fun _ => (twinO_discard (twinO_got' _)).then fun _ => twinO_pure rfl
  · rw [e₃ _ rfl, e₂ _ rfl, e₁ _ rfl]; exact i.2.2.2.2 a h.1 ..
theorem rare_si {M n} {s : Held' T} (i : Inv M s n) (d) : Rare (act C' ld 12 s.1 (.guessSi d)) s.2 := by
  simp only [act, siOf, Nat.reduceLeDiff, if_true, LawfulMonad.bind_assoc]
  refine rare_bind (k := guarded none true) (twinO_got' _) fun _ U₁ e₁ => rare_must fun h =>
    rare_bind (k := guarded none true) ?_ fun _ U₃ e₃ => rare_read (c := .si) ?_ d (unif_small 48 (by norm_num) d) _
  · exact (twin_must _).then fun _ => (twinO_got' _).then fun _ => (twinO_discard (twinO_got' _)).then fun _ => twinO_pure rfl
  · rw [e₃ _ rfl, e₁ _ rfl]; exact i.2.2.2.1 h.1
theorem inv_frame {M n} {s : Held' T} (i : Inv M s n) (l : 1 ≤ n) {x : Op T} {s' U'} (f : Frame x s.1 s')
    (e : ∀ z, guarded (Op.kidOf x) (Op.hides x) z → U' z = s.2 z) : Inv M (s', U') (n - 1) := by
  obtain ⟨a, b, c, d, g⟩ := f
  refine ⟨fun m V h => (e _ rfl).trans (i.1 m V (a ▸ h)), c.trans i.2.1, by have := i.2.2.1; dsimp only; omega,
    fun h => (e (.inr .si) (d h).2).trans (i.2.2.2.1 (d h).1), fun j h c lab => (e _ ?_).trans (i.2.2.2.2 j (g j h).1 ..)⟩
  simpa [guarded] using (g j h).2
theorem guess_step {w M : ℕ} (fit : Fit T C' ld w) (x : Op T) (s : Held' T) (n) (F F' : x.Reply × Held' T → ℝ≥0∞) (i : Inv M s n)
    (l : (!x.isOra).toNat ≤ n) (one : ∀ r, F r ≤ 1) (dead : ∀ r, Dead r.2 → F r = 0)
    (next : ∀ r, Inv M r.2 (n - (!x.isOra).toNat) → F r ≤ F' r + (unmade r.2.1 * (M * unit) + unit)) :
    avg (host C' ld 12 x s) F ≤ avg (host C' ld 13 x s) F' + (unmade s.1 * (M * unit) + unit) := by
  have plain (x : Op T) (h : Op.Plain x) (l : 1 ≤ n) (F F' : Option x.Value × Held' T → ℝ≥0∞) (dead : ∀ r, Dead r.2 → F r = 0)
      (next : ∀ r, Inv M r.2 (n - 1) → F r ≤ F' r + (unmade r.2.1 * (M * unit) + unit)) :
      avg ((lazyT (ν T) (refuse C' ld 12 s.1 x) s.2).map fun r => (r.1.1, r.1.2, r.2)) F ≤
      avg ((lazyT (ν T) (refuse C' ld 13 s.1 x) s.2).map fun r => (r.1.1, r.1.2, r.2)) F' + (unmade s.1 * (M * unit) + unit) := by
    rw [show refuse C' ld 13 s.1 x = refuse C' ld 12 s.1 x by rw [refuse, refuse, act_top C' ld _ x h]]
    exact refuse_le _ i.2.1 (twin_act C' ld s.1 fit x h) dead fun y s' U' f e =>
      (next (y, s', U') (inv_frame i l f e)).trans (by simp only [unmade, f.1, le_refl])
  replace plain := plain x
  cases x with
  | pub z =>
    simp only [host, answer, ask_top, avg_map]
    rw [← avg_const (lazyT _ _ _) (_ + unit), ← avg_plus]
    refine Twin.lazy _ ((twin_ask C' ld s.1 none true z).map (Rl' := fun a b => a = b ∧ a.2 = s.1) fun _ _ e => ⟨by rw [e], rfl⟩) _ ?_
    rintro ⟨y, s'⟩ _ U' ⟨rfl, rfl⟩ e
    exact next (y, s.1, U') ⟨fun m V h => (e _ rfl).trans (i.1 m V h), i.2.1, i.2.2.1, fun h => (e _ rfl).trans (i.2.2.2.1 h),
      fun j h c lab => (e _ rfl).trans (i.2.2.2.2 j h ..)⟩
  | make m j pid mine =>
    refine make_step C' ld (by norm_num) (by norm_num) unit m j pid mine s i.1 (le_of_add_le_left i.2.2.1) i.2.1 F F' one dead
      fun r ⟨a, b, c, d, e⟩ => next r ?_
    simp only [Prod.mk.injEq] at d
    have l : 1 ≤ n := l
    exact ⟨a, b, by have := i.2.2.1; show _ + (n - 1) ≤ M; omega, fun h => (e _ (by simp)).trans (i.2.2.2.1 (d.1 ▸ h)),
      fun j h c lab => (e _ (by simp)).trans (i.2.2.2.2 j (d.2.1 ▸ h) ..)⟩
  | guessKid a d => exact (rare_le i.2.1 (rare_kid i a d) one dead).trans (le_add_left le_add_self)
  | guessSi d => exact (rare_le i.2.1 (rare_si i d) one dead).trans (le_add_left le_add_self)
  | _ => exact plain trivial l F F' dead next
theorem avg_ne_top (lv c) (B : Caller T) :
    (avg (unif _) fun x => Hop.val (host C' ld lv) (final c) (B ()) (init x, fun _ => none)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ =>
    val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one ..) (fun _ _ => (avg_const ..).le) _ _).trans (avg_const ..).le)
theorem guess_hop {w M : ℕ} (fit : Fit T C' ld w) (c) (B : Caller T) (hM : Sends Op.isOra B M) :
    (boxed C' ld 12 T c).chance B ≤ (boxed C' ld 13 T c).chance B + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256 := by
  have e : ((G.W.qRun * M + 1 : ℕ) / 2 ^ 256 : ℝ) = (G.W.qRun * (M * unit) + unit : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_add (by finiteness [unit_ne_top]) unit_ne_top]
    simp only [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast]; push_cast; ring
  rw [boxed_val, boxed_val, e, ← ENNReal.toReal_add (avg_ne_top 13 c B) (by finiteness [unit_ne_top])]
  refine ENNReal.toReal_mono (by finiteness [unit_ne_top, avg_ne_top (C' := C') (ld := ld) 13 c B]) ?_
  rw [← avg_const (unif (Key × Dig × Mat)) (_ + unit), ← avg_plus]
  refine avg_le_avg fun x _ => ?_
  rw [← unmade_init (T := T) x]
  exact climb (bar := fun _ => false) (Inv M) Dead (fun s => unmade s.1 * (M * unit) + unit) (fun _ _ => PMF.coe_le_one ..)
    (dead_final c) (dead_stay C' ld 12) (fun _ _ _ _ => le_self_add) (fun x s n F F' _ => guess_step fit x s n F F') (B ()) M _ (hM ())
    (calls_none _) ⟨fun _ _ _ => rfl, rfl, (zero_add _).le, fun _ => rfl, fun _ _ _ _ => rfl⟩
end Opening
theorem opens (tl : Tools) : Opens := fun _ _ c C' ld _ B _ _ fit hv hM =>
  ⟨Opening.factor_hop C' ld c B tl fit hv hM, Opening.guess_hop fit c B hM⟩
end Keygen
end
end BoundSessions
end Rime
