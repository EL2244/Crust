import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.MarksSteps
/-! # Two runs of code on names under one host, where the left run makes more calls -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β α' β' : Type}
abbrev Written (slots : Bool) (Γ : Setting) := Tab (Ogive.Ora.Ans (f := .pairs slots) (Γ := Γ))
abbrev Host (slots : Bool) (Γ : Setting) := (x : Op slots Γ) → Written slots Γ → PMF (x.Reply × Written slots Γ)
abbrev Gain (slots : Bool) (Γ : Setting) (α : Type) := α → Shadow (.pairs slots) Γ → Trace slots Γ → Written slots Γ → ℝ≥0∞
variable (K : Host slots Γ)
def traced (x : Op slots Γ) (σ : Trace slots Γ × Written slots Γ) : PMF (x.Reply × Trace slots Γ × Written slots Γ) :=
  (K x σ.2).map fun r => (r.1, x :: σ.1, r.2)
/-- The mean of F at the end of the code. -/
def ex (p : Code slots Γ α) (t : Shadow (.pairs slots) Γ) (ℓ : Trace slots Γ) (T : Written slots Γ) (F : Gain slots Γ α) : ℝ≥0∞ :=
  val (traced K) (fun r σ => F r.1 r.2 σ.1 σ.2) (p t) (ℓ, T)
theorem val_bind' {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (F : β → σ → ℝ≥0∞) (s : σ) :
    val h F (p >>= f) s = val h (fun a s => val h F (f a) s) p s := by
  unfold val; rw [bind_eq, lawWith_bind, avg_bind]; rfl
variable {t t' : Shadow (.pairs slots) Γ} {ℓ ℓ' : Trace slots Γ} {T : Written slots Γ}
theorem ex_pure (a : α) (F : Gain slots Γ α) : ex K (pure a) t ℓ T F = F a t ℓ T := val_ret ..
theorem ex_bind (p : Code slots Γ α) (f : α → Code slots Γ β) (F : Gain slots Γ β) :
    ex K (p >>= f) t ℓ T F = ex K p t ℓ T fun a t ℓ T => ex K (f a) t ℓ T F := val_bind' ..
theorem ex_map (p : Code slots Γ α) (f : α → β) (F : Gain slots Γ β) : ex K (f <$> p) t ℓ T F = ex K p t ℓ T fun a => F (f a) := by
  rw [map_eq_pure_bind, ex_bind]; simp only [ex_pure]
theorem ex_op (x : Op slots Γ) (F : Gain slots Γ x.Reply) : ex K (op x) t ℓ T F = mean (K x T) fun r => F r.1 t (x :: ℓ) r.2 := by
  refine (val_ask (traced K) _ x _ _).trans ?_
  refine (mean_map ..).trans (congrArg _ (funext fun r => val_ret ..))
theorem ex_sample (μ : PMF α) (F : Gain slots Γ α) : ex K (sample μ : Below slots Γ α) t ℓ T F = mean μ fun a => F a t ℓ T :=
  (val_draw ..).trans (congrArg _ (funext fun _ => val_ret ..))
theorem ex_get (F : Gain slots Γ _) : ex K get t ℓ T F = F t t ℓ T := val_ret ..
theorem ex_modify (j : Shadow (.pairs slots) Γ → Shadow (.pairs slots) Γ) (F : Gain slots Γ _) : ex K (modify j) t ℓ T F = F () (j t) ℓ T := val_ret ..
theorem ex_mono (p : Code slots Γ α) {F F' : Gain slots Γ α} (h : ∀ a t ℓ T, F a t ℓ T ≤ F' a t ℓ T) : ex K p t ℓ T F ≤ ex K p t ℓ T F' :=
  mean_mono _ fun _ _ => h ..
theorem ex_comm (p : Code slots Γ α) (μ : PMF β) (F : β → Gain slots Γ α) :
    (mean μ fun b => ex K p t ℓ T (F b)) = ex K p t ℓ T fun a t ℓ T => mean μ fun b => F b a t ℓ T := mean_comm ..
/-- The gain is zero on unsound traces. -/
def Zero (F : Gain slots Γ α) : Prop := ∀ a t ℓ T, ¬ Sound ℓ → F a t ℓ T = 0
theorem val_zero {F : α → Trace slots Γ × Written slots Γ → ℝ≥0∞} (z : ∀ a σ, ¬ Sound σ.1 → F a σ = 0) (p : Below slots Γ α) :
    ∀ σ, ¬ Sound σ.1 → val (traced K) F p σ = 0 := by
  induction p with
  | ret a => exact fun σ h => (val_ret ..).trans (z a σ h)
  | draw q k ih => exact fun σ h => (val_draw ..).trans (le_antisymm (mean_le _ fun b _ => (ih b σ h).le) zero_le)
  | ask x k ih =>
    refine fun σ h => (val_ask ..).trans (le_antisymm (mean_le _ fun r hr => (ih _ _ fun c => ?_).le) zero_le)
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h c.2
theorem Zero.ex {F : Gain slots Γ β} (z : Zero F) (f : α → Code slots Γ β) : Zero fun a t ℓ T => ex K (f a) t ℓ T F :=
  fun _ _ ℓ T h => val_zero K (fun _ _ c => z _ _ _ _ c) _ (ℓ, T) h

/-! ## Relations on shadows and traces -/
/-- The shadows differ only in entries of the table that are no commitments. -/
def Near (t t' : Shadow (.pairs slots) Γ) : Prop :=
  ∃ X, t' = { t with table := X } ∧ ∀ pid a K i sd, X (.inl (.commit pid a K i sd)) = t.table (.inl (.commit pid a K i sd))
theorem Near.refl (t : Shadow (.pairs slots) Γ) : Near t t := ⟨_, rfl, fun _ _ _ _ _ => rfl⟩
theorem Near.symm (h : Near t t') : Near t' t := by obtain ⟨X, rfl, e⟩ := h; exact ⟨t.table, rfl, fun _ _ _ _ _ => (e ..).symm⟩
theorem Near.trans {t''} (h : Near t t') (h' : Near t' t'') : Near t t'' := by
  obtain ⟨X, rfl, e⟩ := h; obtain ⟨X', rfl, e'⟩ := h'; exact ⟨X', rfl, fun _ _ _ _ _ => (e' ..).trans (e ..)⟩
/-- The calls that a later rule asks for. -/
def Needed : Op slots Γ → Prop
  | .mark (.seat ..) | .mark (.summed ..) | .mark (.placed ..) => True | .make h => h.late | _ => False
structure Covers (ℓ ℓ' : Trace slots Γ) : Prop where
  sound : Sound ℓ → Sound ℓ'
  sub : ∀ x ∈ ℓ', x ∈ ℓ
  needed : ∀ x ∈ ℓ, Needed x → x ∈ ℓ'
theorem Covers.fine (c : Covers ℓ ℓ') {x : Op slots Γ} (h : Fine ℓ x) : Fine ℓ' x := by
  have n {y} (h : y ∉ ℓ) : y ∉ ℓ' := fun m => h (c.sub y m)
  cases x with
  | make y => exact fun l => n (h l)
  | once y => exact ⟨h.1, n h.2⟩
  | unlock l => exact ⟨h.1, fun y m => ⟨(h.2 y m).1, c.needed _ (h.2 y m).2.1 (h.2 y m).1, fun l' m' => (h.2 y m).2.2 l' (c.sub _ m')⟩⟩
  | mark e =>
    cases e with
    | seat => exact ⟨h.1, fun _ m => h.2 _ (c.sub _ m)⟩
    | home => exact ⟨c.needed _ h.1 trivial, fun _ _ m => h.2 _ _ (c.sub _ m)⟩
    | token => exact fun _ _ _ m => h _ _ _ (c.sub _ m)
    | took => exact fun _ m => h _ (c.sub _ m)
    | opens => exact ⟨fun _ _ => n (h.1 _ _), fun _ _ _ _ => n (h.2 _ _ _ _)⟩
    | side => exact n h
    | bit => exact n h
    | link => exact fun _ _ m => h _ _ (c.sub _ m)
    | step => exact fun _ m => h _ (c.sub _ m)
    | known => exact fun _ m => h _ (c.sub _ m)
    | summed => exact fun _ => n (h _)
    | placed => exact ⟨c.needed _ h.1 trivial, fun _ _ _ _ => n (h.2 _ _ _ _)⟩
    | frees => exact let ⟨w, mu, m⟩ := h; ⟨w, mu, c.needed _ m trivial⟩
    | fresh => exact fun _ _ _ _ _ => n (h _ _ _ _ _)
    | _ => trivial
  | _ => exact h
theorem Covers.both (c : Covers ℓ ℓ') (x : Op slots Γ) : Covers (x :: ℓ) (x :: ℓ') :=
  ⟨fun h => ⟨c.fine h.1, c.sound h.2⟩, fun y m => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (c.sub y m),
    fun y m n => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (c.needed y m n)⟩
theorem Covers.left (c : Covers ℓ ℓ') {x : Op slots Γ} (h : ¬ Needed x) : Covers (x :: ℓ) ℓ' :=
  ⟨fun s => c.sound s.2, fun y m => List.mem_cons_of_mem _ (c.sub y m), fun y m n => (List.mem_cons.1 m).elim (fun e => (h (e ▸ n)).elim) fun m => c.needed y m n⟩

/-! ## The logic -/
def Sim (p : Code slots Γ α) (q : Code slots Γ β) (R : α → β → Prop) : Prop :=
  ∀ t t' ℓ ℓ' T (F : Gain slots Γ α) (F' : Gain slots Γ β), Near t t' → Covers ℓ ℓ' → Zero F →
    (∀ a b t t' ℓ ℓ' T, R a b → Near t t' → Covers ℓ ℓ' → F a t ℓ T ≤ F' b t' ℓ' T) → ex K p t ℓ T F ≤ ex K q t' ℓ' T F'
namespace Sim
variable {K} {p : Code slots Γ α} {q : Code slots Γ β} {R R' : α → β → Prop} {P : α' → β' → Prop}
theorem mono (h : Sim K p q R) (i : ∀ a b, R a b → R' a b) : Sim K p q R' :=
  fun t t' ℓ ℓ' T F F' n c z e => h t t' ℓ ℓ' T F F' n c z fun a b _ _ _ _ _ r => e a b _ _ _ _ _ (i a b r)
protected theorem pure {a : α} {b : β} (h : R a b) : Sim K (pure a) (pure b) R :=
  fun _ _ _ _ _ _ _ n c _ e => by rw [ex_pure, ex_pure]; exact e _ _ _ _ _ _ _ h n c
theorem bind {f : α → Code slots Γ α'} {j : β → Code slots Γ β'} (h : Sim K p q R) (h' : ∀ a b, R a b → Sim K (f a) (j b) P) :
    Sim K (p >>= f) (q >>= j) P := fun t t' ℓ ℓ' T F F' n c z e => by
  rw [ex_bind, ex_bind]
  exact h _ _ _ _ _ _ _ n c (z.ex K f) fun a b _ _ _ _ _ r n c => h' a b r _ _ _ _ _ _ _ n c z e
theorem same {p q : Code slots Γ α} {f : α → Code slots Γ α'} {j : α → Code slots Γ β'} (h : Sim K p q Eq) (h' : ∀ a, Sim K (f a) (j a) P) :
    Sim K (p >>= f) (q >>= j) P := h.bind fun a _ e => e ▸ h' a
theorem map {f : α → α'} {j : β → β'} (h : Sim K p q fun a b => P (f a) (j b)) : Sim K (f <$> p) (j <$> q) P :=
  fun t t' ℓ ℓ' T F F' n c z e => by
    rw [ex_map, ex_map]; exact h _ _ _ _ _ _ _ n c (fun _ => z _) fun a b _ _ _ _ _ r => e _ _ _ _ _ _ _ r
theorem map_right {j : β → β'} {P : α → β' → Prop} (h : Sim K p q fun a b => P a (j b)) : Sim K p (j <$> q) P := by
  have := map (f := id) (P := P) h; rwa [id_map] at this
theorem op (x : Op slots Γ) : Sim K (op x) (op x) Eq := fun t t' ℓ ℓ' T F F' n c _ e => by
  rw [ex_op, ex_op]; exact mean_mono _ fun r _ => e _ _ _ _ _ _ _ rfl n (c.both x)
theorem mark (e : Event slots Γ) : Sim K (mark e) (mark e) Eq := op _
theorem check (x : Prop) : Sim K (check x : Code slots Γ Unit) (check x) fun _ _ => x := fun t t' ℓ ℓ' T F F' n c z e => by
  unfold Sym.check; rw [ex_op, ex_op]
  refine mean_mono _ fun r _ => ?_
  by_cases h : x
  · exact e _ _ _ _ _ _ _ h n (c.both _)
  · exact (z _ _ (.check x :: ℓ) _ fun s => h s.1).trans_le zero_le
theorem check' (x : Prop) : Sim K (Sym.check x : Code slots Γ Unit) (Sym.check x) Eq := op _
theorem sample (μ : PMF α) : Sim K (sample μ : Below slots Γ α) (sample μ : Below slots Γ α) Eq := fun t t' ℓ ℓ' T F F' n c _ e => by
  rw [ex_sample, ex_sample]; exact mean_mono _ fun r _ => e _ _ _ _ _ _ _ rfl n c
protected theorem get : Sim K (get : Code slots Γ _) get Near := fun t t' ℓ ℓ' T F F' n c _ e => by
  rw [ex_get, ex_get]; exact e _ _ _ _ _ _ _ n n c
protected theorem modify {j j' : Shadow (.pairs slots) Γ → Shadow (.pairs slots) Γ} (h : ∀ t t', Near t t' → Near (j t) (j' t')) :
    Sim K (modify j : Code slots Γ _) (modify j') Eq := fun t t' ℓ ℓ' T F F' n c _ e => by
  rw [ex_modify, ex_modify]; exact e _ _ _ _ _ _ _ rfl (h _ _ n) c
protected theorem ite {x : Prop} [Decidable x] {p p' : Code slots Γ α} {q q' : Code slots Γ β} (h : x → Sim K p q R) (h' : ¬ x → Sim K p' q' R) :
    Sim K (if x then p else p') (if x then q else q') R := by split_ifs with c; exacts [h c, h' c]
theorem elim {γ : Type} {o : Option γ} {p' : γ → Code slots Γ α} {q' : γ → Code slots Γ β} (h : Sim K p q R) (h' : ∀ a, o = some a → Sim K (p' a) (q' a) R) :
    Sim K (o.elim p p') (o.elim q q') R := by cases o; exacts [h, h' _ rfl]
protected theorem each {n : ℕ} {f j : Fin n → Code slots Γ α} (h : ∀ i, Sim K (f i) (j i) Eq) : Sim K (each n f) (each n j) Eq := by
  induction n with
  | zero => exact .pure rfl
  | succ n ih => exact (h 0).same fun _ => (ih fun i => h i.succ).same fun _ => .pure rfl
theorem forM {ι : Type} {l : List ι} {f j : ι → Code slots Γ Unit} (h : ∀ i, Sim K (f i) (j i) Eq) : Sim K (l.forM f) (l.forM j) Eq := by
  induction l with
  | nil => exact .pure rfl
  | cons i l ih => exact (h i).same fun _ => ih
theorem look (z : Ora slots Γ) : Sim K (look z) (look z) Eq := by
  rcases z with y | z
  · exact op _
  · refine (op _).same fun v => (Sim.modify fun t t' ⟨X, e, h⟩ => ⟨update X z (some v), by rw [e], fun pid a K i sd => ?_⟩).same fun _ => .pure rfl
    by_cases c : z = .inl (.commit pid a K i sd)
    · subst c; simp only [update_self]
    · simp only [update_of_ne (Ne.symm c), h]
theorem run_ask (z : Ora slots Γ) (k : z.Ans → Pairs.Code slots Γ α) : run (.ask z k) = Sym.look z >>= fun r => run (k r) := rfl
theorem run' {p : Pairs.Code slots Γ α} {P : α → Prop} (h : Leaves P p) : Sim K (run p) (run p) fun a b => a = b ∧ P a := by
  induction p with
  | ret a => exact .pure ⟨rfl, h⟩
  | draw μ k ih => exact (sample μ).same (f := fun b => run (k b)) fun b => ih b (h b)
  | ask z k ih => rw [run_ask]; exact (look z).same fun r => ih r (h r)
theorem run (p : Pairs.Code slots Γ α) : Sim K (run p) (run p) Eq := (run' (Post.prog.top p)).mono fun _ _ h => h.1
theorem run_map (p : Pairs.Code slots Γ α) (j : α → β) : Sym.run (j <$> p) = j <$> Sym.run p := by
  funext t; unfold Sym.run; simp only [map_eq_pure_bind]; exact Law.serve_bind ..

/-! ### Steps that may refuse -/
variable {x : OptionT (Code slots Γ) α} {y : OptionT (Code slots Γ) β}
/-- Both refuse, or both pass with related results. -/
abbrev Opt (K : Host slots Γ) (x : OptionT (Code slots Γ) α) (y : OptionT (Code slots Γ) β) (R : α → β → Prop) : Prop := Sim K x.run y.run (Option.Rel R)
theorem obind {f : α → OptionT (Code slots Γ) α'} {j : β → OptionT (Code slots Γ) β'} (h : Opt K x y R) (h' : ∀ a b, R a b → Opt K (f a) (j b) P) :
    Opt K (x >>= f) (y >>= j) P := by
  unfold Opt; rw [OptionT.run_bind, OptionT.run_bind]; unfold Option.elimM
  exact Sim.bind h fun _ _ r => by cases r; exacts [h' _ _ ‹_›, .pure .none]
theorem osame {x y : OptionT (Code slots Γ) α} {f : α → OptionT (Code slots Γ) α'} {j : α → OptionT (Code slots Γ) β'} (h : Opt K x y Eq)
    (h' : ∀ a, Opt K (f a) (j a) P) : Opt K (x >>= f) (y >>= j) P := obind h fun a _ e => e ▸ h' a
theorem opure {a : α} {b : β} (h : R a b) : Opt K (pure a) (pure b) R := .pure (.some h)
theorem ofail : Opt K (failure : OptionT (Code slots Γ) α) (failure : OptionT (Code slots Γ) β) R := .pure .none
theorem olift (h : Sim K p q R) : Opt K (OptionT.lift p) (OptionT.lift q) R := h.bind fun _ _ r => .pure (.some r)
theorem oneed {o : Option α} {o' : Option β} (h : Option.Rel R o o') : Opt K (need o) (need o') R := .pure h
theorem oneed' (o : Option α) : Opt K (need o) (need o) fun a b => a = b ∧ o = some a := by cases o; exacts [.pure .none, .pure (.some ⟨rfl, rfl⟩)]
theorem otest (c : Prop) : Opt K (test c) (test c) fun _ _ => c := by
  refine oneed ?_; split_ifs with h; exacts [.some h, .none]
theorem orElse {σ σ' : Type} {s : σ} {s' : σ'} {x : OptionT (Code slots Γ) (α × σ)} {y : OptionT (Code slots Γ) (α × σ')} {S : σ → σ' → Prop}
    (h₀ : S s s') (h : Opt K x y fun a b => a.1 = b.1 ∧ S a.2 b.2) : Sim K (orElse s x) (orElse s' y) fun a b => a.1 = b.1 ∧ S a.2 b.2 :=
  map (h.mono fun _ _ r => by cases r; exacts [⟨congrArg some ‹_ ∧ _›.1, ‹_ ∧ _›.2⟩, ⟨rfl, h₀⟩])
theorem le (h : Sim K p q R) {t t' ℓ ℓ' T} {F : Gain slots Γ α} {F' : Gain slots Γ β} (n : Near t t') (c : Covers ℓ ℓ') (z : Zero F)
    (e : ∀ a b t t' ℓ ℓ' T, R a b → Near t t' → Covers ℓ ℓ' → F a t ℓ T ≤ F' b t' ℓ' T) : ex K p t ℓ T F ≤ ex K q t' ℓ' T F' := h _ _ _ _ _ _ _ n c z e
theorem of (h : ∀ t t' ℓ ℓ' T (F : Gain slots Γ α) (F' : Gain slots Γ β), Near t t' → Covers ℓ ℓ' → Zero F →
    (∀ a b t t' ℓ ℓ' T, R a b → Near t t' → Covers ℓ ℓ' → F a t ℓ T ≤ F' b t' ℓ' T) → ex K p t ℓ T F ≤ ex K q t' ℓ' T F') : Sim K p q R := h
end Sim
attribute [irreducible] Sim
end Ogive.Pairs.Sym.Flat
