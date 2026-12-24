import Flurry.Proof.Base
import Common.Prog
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.MLDSA
import Common.Basic
import Common.Laws
/-! # Guards: the histories that stay tidy, the runs that are bad, and acts that leave both alone -/
noncomputable section
open Common
namespace Flurry.Guard
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}

/-! ## Two programs that agree until the left one is bad -/
/-- For each value that is 0 on bad results, the left mean is at most the right one at each fixed oracle. -/
def Dom (B : α → Prop) (p p' : Prog Z V α) : Prop :=
  ∀ g (F : α → ℝ≥0∞), (∀ r, B r → F r = 0) → mean (Common.fixed g p) F ≤ mean (Common.fixed g p') F
theorem Dom.refl (B : α → Prop) (p : Prog Z V α) : Dom B p p := fun _ _ _ => le_rfl
theorem Dom.of_eq {B : α → Prop} {p p' : Prog Z V α} (h : p = p') : Dom B p p' := h ▸ Dom.refl B p
theorem Dom.bad {B : α → Prop} {p : Prog Z V α} (h : Leaves B p) (p' : Prog Z V α) : Dom B p p' := fun g _ hF =>
  (mean_le _ fun r hr => (hF r (fx_leaves g h r hr)).le).trans (zero_le)
theorem Dom.bind {B : β → Prop} {P : α → Prop} {p : Prog Z V α} {f f' : α → Prog Z V β} (hp : Leaves P p)
    (h : ∀ a, P a → Dom B (f a) (f' a)) : Dom B (p >>= f) (p >>= f') := fun g F hF => by
  rw [fx_bind, fx_bind, mean_bind, mean_bind]
  exact mean_mono _ fun a ha => h a (fx_leaves g hp a ha) g F hF
/-- Two games that agree on tidy states until the left one is bad. -/
theorem worth_le_until {h h' : Kernel R σ} {fin fin' : α → σ → ℝ≥0∞} (J B : σ → Prop)
    (stay : ∀ x s, B s → ∀ r ∈ (h x s).support, B r.2) (keep : ∀ x s, J s → ∀ r ∈ (h x s).support, J r.2 ∨ B r.2)
    (step : ∀ x s (F : R x × σ → ℝ≥0∞), J s → ¬ B s → (∀ r, B r.2 → F r = 0) → mean (h x s) F ≤ mean (h' x s) F)
    (zero : ∀ a s, B s → fin a s = 0) (last : ∀ a s, fin a s ≤ fin' a s) (p : Prog Q R α) :
    ∀ s, (B s → worth h fin p s = 0) ∧ (J s → worth h fin p s ≤ worth h' fin' p s) := by
  induction p with
  | ret a => intro s; simpa using ⟨zero a s, fun _ => last a s⟩
  | draw q k ih =>
    intro s
    simp only [worth_draw]
    exact ⟨fun b => le_zero_iff.1 (mean_le _ fun a _ => ((ih a s).1 b).le), fun j => mean_mono _ fun a _ => (ih a s).2 j⟩
  | ask x k ih =>
    intro s
    simp only [worth_ask]
    have bad (b : B s) : mean (h x s) (fun r => worth h fin (k r.1) r.2) = 0 :=
      le_zero_iff.1 (mean_le _ fun r hr => ((ih r.1 r.2).1 (stay x s b r hr)).le)
    refine ⟨bad, fun j => ?_⟩
    by_cases b : B s
    · rw [bad b]; exact zero_le
    calc _ ≤ mean (h x s) fun r => if J r.2 ∧ ¬ B r.2 then worth h fin (k r.1) r.2 else 0 := mean_mono _ fun r hr => by
          split_ifs with c
          · exact le_rfl
          · exact ((ih r.1 r.2).1 (by have := keep x s j r hr; tauto)).le
      _ ≤ _ := step x s _ j b fun r hr => if_neg fun c => c.2 hr
      _ ≤ _ := mean_mono _ fun r _ => by
          split_ifs with c
          · exact (ih r.1 r.2).2 c.1
          · exact zero_le

/-! ## Tidy and bad states -/
/-- The log clashes, or a digest or an invitation repeats. -/
def Bad (s : Mem G × Mid G) : Prop := ¬ s.2.toKept.Apart ∨ ¬ s.2.fresh.Nodup ∨ ¬ s.1.invited.Nodup
/-- What the guards read. Kept inputs were finished, each opened key id is logged, and the digests of offers and tokens are
in fresh and differ. -/
structure Tidy (m : Mem G) (K : Mid G) : Prop where
  kept : ∀ i grp r ds b, (i, grp, r, ds, b) ∈ K.kept → (i, grp, r, ds) ∈ m.finished
  keys : ∀ e ∈ m.opened, (Sum.inl (GIn.key e.2.2), e.2.1) ∈ K.log
  offer : ∀ o a, m.offers o = some a → a.sent.1 ∈ K.fresh ∧ (∀ e ∈ m.opened, e.2.2.ds e.1 ≠ a.sent.1) ∧
    ∀ o' a', m.offers o' = some a' → a'.sent.1 = a.sent.1 → o' = o
  opened : ∀ e ∈ m.opened, e.2.2.ds e.1 ∈ K.fresh
  token : ∀ τ a, m.tokens τ = some a → a.bound = none → a.cm ∈ K.fresh ∧ (∀ e ∈ m.revealed, e.2.2.2.L e.1 ≠ a.cm) ∧
    ∀ τ' a', m.tokens τ' = some a' → a'.bound = none → a'.cm = a.cm → τ' = τ
  revealed : ∀ e ∈ m.revealed, e.2.2.2.L e.1 ∈ K.fresh
/-- The log has grown, with l put before fresh and l' before kept. -/
def Grew (l : List Dig) (l' : List (Party G × Bytes × Vouch G × (Party G → Dig) × Share)) (K K' : Mid G) : Prop :=
  K.log ⊆ K'.log ∧ K'.fresh = l ++ K.fresh ∧ K'.kept = l' ++ K.kept
abbrev Same (K K' : Mid G) : Prop := Grew [] [] K K'
theorem Same.refl (K : Mid G) : Same K K := ⟨fun _ h => h, rfl, rfl⟩
theorem Grew.same {l l'} {K K' K'' : Mid G} (h : Grew l l' K K') (h' : Same K' K'') : Grew l l' K K'' :=
  ⟨fun _ x => h'.1 (h.1 x), h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem Same.grew {l l'} {K K' K'' : Mid G} (h : Same K K') (h' : Grew l l' K' K'') : Grew l l' K K'' :=
  ⟨fun _ x => h'.1 (h.1 x), by rw [h'.2.1, h.2.1]; rfl, by rw [h'.2.2, h.2.2]; rfl⟩
theorem Bad.grew {l l'} {m m' : Mem G} {K K' : Mid G} (b : Bad (m, K)) (h : Grew l l' K K')
    (hm : m.invited.Sublist m'.invited) : Bad (m', K') := by
  rcases b with b | b | b
  · exact .inl fun a => b fun x hx y hy => a x (h.1 hx) y (h.1 hy)
  · exact .inr (.inl fun a => b (by have : K'.fresh.Nodup := a; rw [h.2.1] at this; exact this.of_append_right))
  · exact .inr (.inr fun a => b (List.Nodup.sublist hm a))
theorem Grew.mem {l l'} {K K' : Mid G} (h : Grew l l' K K') {d} (hd : d ∈ K.fresh) : d ∈ K'.fresh :=
  h.2.1 ▸ List.mem_append_right _ hd
theorem Tidy.same {l} {m : Mem G} {K K' : Mid G} (j : Tidy m K) (h : Grew l [] K K') : Tidy m K' :=
  ⟨fun _ _ _ _ _ x => j.kept _ _ _ _ _ (by rwa [h.2.2] at x), fun e he => h.1 (j.keys e he),
    fun o a x => ⟨h.mem (j.offer o a x).1, (j.offer o a x).2⟩, fun e x => h.mem (j.opened e x),
    fun o a x y => ⟨h.mem (j.token o a x y).1, (j.token o a x y).2⟩, fun e x => h.mem (j.revealed e x)⟩
/-- The step from s to s' keeps a bad state bad, and a tidy state tidy or makes it bad. -/
def Next (s s' : Mem G × Mid G) : Prop := (Bad s → Bad s') ∧ (Tidy s.1 s.2 → Tidy s'.1 s'.2 ∨ Bad s')
theorem Next.same {l} {m : Mem G} {K K' : Mid G} (h : Grew l [] K K') : Next (m, K) (m, K') :=
  ⟨fun b => b.grew h (.refl _), fun j => .inl (j.same h)⟩

/-! ## Acts that only add to the log -/
def Quiet (p : MidAct G α) : Prop := ∀ K, Leaves (fun r => Same K r.2) (p.run K)
theorem Quiet.bind {p : MidAct G α} {f : α → MidAct G β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  intro K
  rw [act_run_bind]
  refine leaves_bind' (hp K) ?_
  rintro ⟨_ | a, K'⟩ h
  · exact h
  · exact leaves_mono (hf a K') fun _ h' => Grew.same h h'
theorem Quiet.pure (a : α) : Quiet (G := G) (pure a) := fun K => Same.refl K
theorem Quiet.test (p : Prop) : Quiet (G := G) (test p) := fun K => Same.refl K
theorem Quiet.get : Quiet (G := G) get := fun K => Same.refl K
theorem Quiet.up (p : Prog _ (Plain G) α) : Quiet (G := G) (up p) := fun K => leaves_map' p fun _ => Same.refl K
theorem Quiet.map {p : MidAct G α} (hp : Quiet p) (f : α → β) : Quiet (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem Quiet.ite (c : Prop) [Decidable c] {p p' : MidAct G α} (h : Quiet p) (h' : Quiet p') :
    Quiet (if c then p else p') := by split_ifs <;> assumption
theorem Quiet.each {n : ℕ} {f : Fin n → MidAct G α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem quiet_byPair (m : Mem G) (i j x) : Quiet (byPair m i j x) := .up _
theorem quiet_baseOf (m : Mem G) (k g sum) : Quiet (baseOf m k g sum) :=
  Quiet.bind (.each fun _ => .ite _ (quiet_byPair _ _ _ _) (.pure _)) fun _ => .pure _
variable (A : Mat)
abbrev code : MidCode G := based A True
theorem quiet_H (x : GIn G) : Quiet ((code A).callG x) := fun K => leaves_map' _ fun v => by
  show Same K ((mark x v).elim K fun d => (code A).note (.inl x) d K)
  cases mark x v with
  | none => exact Same.refl K
  | some d => exact ⟨fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩
/-- A computation on the hash alone that only adds to the log. -/
def Still (p : StateT (Mid G) (Prog _ (Plain G)) α) : Prop := ∀ K, Leaves (fun r => Same K r.2) (p K)
theorem Still.bind {p : StateT (Mid G) (Prog _ (Plain G)) α} {f : α → StateT (Mid G) (Prog _ (Plain G)) β}
    (hp : Still p) (hf : ∀ a, Still (f a)) : Still (p >>= f) := fun K =>
  leaves_bind' (hp K) fun r h => leaves_mono (hf r.1 r.2) fun _ h' => Grew.same h h'
theorem Still.pure (a : α) : Still (G := G) (pure a) := fun K => Same.refl K
theorem still_fips (y : Bytes) : Still ((code (G := G) A).callH y) := fun _ =>
  leaves_map' _ fun _ => ⟨fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩
theorem Still.lift {p : StateT (Mid G) (Prog _ (Plain G)) α} (h : Still p) : Quiet (liftM p : MidAct G α) := fun K => by
  rw [lift_run]; exact leaves_bind' (h K) fun _ h => h
theorem still_muOf (pk msg : Bytes) : Still (muOf (code (G := G) A).callH pk msg) :=
  (still_fips A _).bind fun _ => (still_fips A _).bind fun _ => .pure _
theorem still_recompute (k msg s) : Still (recompute (code (G := G) A).callH k msg s) :=
  Still.bind ((still_fips A _).bind fun _ => (still_fips A _).bind fun _ => .pure _) fun _ =>
    (still_fips A _).bind fun _ => .pure _
theorem quiet_pads (S st sd d) : Quiet ((code (G := G) A).pads S st sd d) :=
  .each fun _ => .ite _ ((quiet_H A _).bind fun _ => (Quiet.test _).bind fun _ => .pure _) (.pure _)
theorem quiet_turns (k) : Quiet ((code (G := G) A).turns k) := (quiet_H A _).map _
theorem quiet_spins (ct) : Quiet ((code (G := G) A).spins ct) := (quiet_H A _).map _
theorem quiet_open (m o k) : Quiet ((code (G := G) A).open m o k) := Quiet.get.bind fun _ => .pure _
theorem quiet_reveal (m τ k a ct) : Quiet ((code (G := G) A).reveal m τ k a ct) := Quiet.get.bind fun _ => .pure _
theorem quiet_give (m k j x) : Quiet ((code (G := G) A).give m k j x) := quiet_byPair _ _ _ _
theorem quiet_take (m k j x tag) : Quiet ((code (G := G) A).take m k j x tag) :=
  (quiet_byPair _ _ _ _).bind fun _ => .pure _
theorem quiet_enter (m κ k r g sum v) : Quiet ((code (G := G) A).enter m κ k r g sum v) :=
  (quiet_baseOf _ _ _ _).bind fun _ => Quiet.get.bind fun _ => (quiet_byPair _ _ _ _).bind fun _ => (Quiet.test _).bind fun _ =>
    Quiet.bind (fun K => Same.refl K) fun _ => .up _
theorem quiet_answer (m τ k a ct g c β) : Quiet ((code (G := G) A).answer m τ k a ct g c β) :=
  Quiet.bind (.each fun _ => .ite _ (quiet_byPair _ _ _ _) (.pure _)) fun _ => ((Quiet.up _).map _).bind fun _ =>
    Quiet.bind (.each fun _ => .ite _ (quiet_byPair _ _ _ _) (.pure _)) fun _ => Quiet.get.bind fun _ => .pure _
end Flurry.Guard
