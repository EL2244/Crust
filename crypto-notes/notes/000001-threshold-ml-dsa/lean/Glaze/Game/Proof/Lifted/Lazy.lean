import Glaze.Game.Proof.Lifted.Hear
import Glaze.Game.Proof.Lifted.Relay
/-! # The controls over the argument: tosses under new seeds, and the work of the cheaters -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β γ : Type}

/-! ## Two programs on one table -/
section Near
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {ε δ : ℝ≥0∞} {T : (z : Z) → Option (V z)}
/-- Each event is at most `ε` more likely under `p` than under `q`. -/
def Near (ε : ℝ≥0∞) (p q : Prog Z V α) (T : (z : Z) → Option (V z)) : Prop := Coupled Eq 1 ε (lazy ν p T) (lazy ν q T)
theorem lazy_seq (p : Prog Z V α) (f : α → Prog Z V β) : lazy ν (p >>= f) T = (lawWith (ro ν) p T).bind fun r => lazy ν (f r.1) r.2 := by
  simp only [lazy_eq_lawWith]
  exact (congrArg _ (lawWith_seq ..)).trans (PMF.map_bind ..)
variable {ν}
theorem cpl_mostly {E : α → Prop} {l : PMF α} {f f' : α → PMF β} (h : Run.Mostly E δ l) (c : ∀ a ∈ l.support, E a → Coupled Eq 1 ε (f a) (f' a)) :
    Coupled Eq 1 (δ + ε) (l.bind f) (l.bind f') := fun F F' one le => by
  rw [mean_bind, mean_bind, one_mul, add_comm δ, ← add_assoc, ← mean_add_const]
  exact (mean_le_add_bad (B := (¬ E ·)) _ (fun _ => mean_le_one _ one) fun a ha e => by simpa using c a ha (not_not.1 e) F F' one le).trans (add_le_add le_rfl h)
theorem near_mostly {p : Prog Z V α} {f f' : α → Prog Z V β} {E : α × _ → Prop} (h : Run.Mostly E δ (lawWith (ro ν) p T))
    (c : ∀ r ∈ (lawWith (ro ν) p T).support, E r → Near ν ε (f r.1) (f' r.1) r.2) : Near ν (δ + ε) (p >>= f) (p >>= f') T := by
  rw [Near, lazy_seq, lazy_seq]; exact cpl_mostly h c
variable {ok : Z → Prop} {I : ((z : Z) → Option (V z)) → Prop} (keep : ∀ T z v, ok z → I T → I (update T z (some v)))
include keep
theorem ro_keeps {p : Prog Z V α} (hp : Only ok p) (h : I T) : ∀ r ∈ (lawWith (ro ν) p T).support, I r.2 :=
  lawWith_only (fun z T o h r hr => by
    cases c : T z with
    | some a => rw [ro_some ν c] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | none => rw [ro_none ν c] at hr; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact keep _ _ _ o h) hp h
theorem near_after {p : Prog Z V α} {f f' : α → Prog Z V β} (hp : Only ok p) (h : I T) (c : ∀ a T, I T → Near ν ε (f a) (f' a) T) :
    Near ν ε (p >>= f) (p >>= f') T :=
  zero_add ε ▸ near_mostly (Mostly.of_all (ro_keeps keep hp h)) fun _ _ e => c _ _ e
/-- Calls at distinct empty points are draws, for a program that does not read these points. -/
theorem near_fresh {n : ℕ} {z : Fin n → Z} (inj : Injective z) (φ : ∀ i, V (z i) → α) {q : PMF α} (law : ∀ i, (ν (z i)).map (φ i) = q) (mem : ∀ i, ok (z i))
    {X : Z → Prop} (hX : ∀ i, X (z i)) {f f' : (Fin n → α) → Prog Z V β} (hf : ∀ v, Only (¬ X ·) (f v)) (hT : ∀ i, T (z i) = none) (h : I T)
    (c : ∀ a T, I T → Near ν ε (f a) (f' a) T) : Near ν ε (sample (each n fun _ => q) >>= f) ((each n fun i => φ i <$> call (z i)) >>= f') T := by
  induction n generalizing T with
  | zero => exact Eq.mp (congrArg (Coupled _ _ _ · _) (PMF.pure_bind _ fun b => lazy ν (f b) T).symm) (c _ _ h)
  | succ n ih =>
    have e : lazy ν ((each (n + 1) fun i => φ i <$> call (z i)) >>= f') T = (ν (z 0)).bind fun v =>
        lazy ν ((each n fun i => φ i.succ <$> call (z i.succ)) >>= fun w => f' (Fin.cons (φ 0 v) w)) (update T (z 0) (some v)) := by
      rw [each_succ, LawfulMonad.bind_assoc]
      change lazy ν (.ask (z 0) fun v => (each n (fun i => φ i.succ <$> call (z i.succ)) >>= fun w => pure (Fin.cons (φ 0 v) w)) >>= f') T = _
      simp only [lazy, hT 0, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rw [Near, e, show lazy ν (sample (each (n + 1) fun _ => q) >>= f) T = PMF.bind (each (n + 1) fun _ => q) fun v => lazy ν (f v) T from rfl]
    rw [each_succ_pmf, PMF.bind_bind]
    conv => enter [4, 1]; rw [← law 0]
    rw [PMF.bind_map, ← zero_add ε]
    refine cpl_mostly (Mostly.of_all (P := fun _ => True) fun _ _ => trivial) fun v _ _ => ?_
    have := ih (z := fun i => z i.succ) (inj.comp (Fin.succ_injective n)) (fun i => φ i.succ) (fun _ => law _) (fun _ => mem _) (fun _ => hX _)
      (f := fun w => f (Fin.cons (φ 0 v) w)) (f' := fun w => f' (Fin.cons (φ 0 v) w)) (fun _ => hf _) (T := update T (z 0) (some v))
      (fun i => (update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..).trans (hT _)) (keep _ _ _ (mem 0) h) fun _ _ => c _ _
    rw [Function.comp, PMF.bind_map]
    refine Eq.mp (congrArg (Coupled _ _ _ · _) (congrArg (PMF.bind _) (funext fun w => ?_))) this
    exact lazy_agree ν (hf _) fun y hy => update_of_ne (fun e : y = z 0 => hy (e ▸ hX 0)) ..
omit keep
theorem near_draw {l : PMF α} {f f' : α → Prog Z V β} (c : ∀ a, Near ν ε (f a) (f' a) T) : Near ν ε (sample l >>= f) (sample l >>= f') T :=
  near_after (ok := fun _ => False) (I := (· = T)) nofun only_sample rfl fun a _ e => e ▸ c a
theorem Near.mono {p q : Prog Z V α} (h : Near ν ε p q T) (e : ε ≤ δ) : Near ν δ p q T := Coupled.mono h (fun _ _ => id) le_rfl e
theorem Near.of_eq {p q : Prog Z V α} (e : p = q) : Near ν ε p q T := e ▸ Near.mono (Coupled.refl _) zero_le
theorem mostly_each {σ : Type} {h : (z : Z) → σ → PMF (V z × σ)} {n : ℕ} (f : Fin n → Prog Z V α) (J : ℕ → σ → Prop) (E : α → Prop)
    (step : ∀ (i : Fin n) s, J i s → Run.Mostly (fun r => E r.1 ∧ J (i + 1) r.2) δ (lawWith h (f i) s)) {s} (hs : J 0 s) :
    Run.Mostly (fun r => ∀ i, E (r.1 i)) (n * δ) (lawWith h (each n f) s) := by
  induction n generalizing J s with
  | zero => exact (Mostly.of_all fun _ _ i => i.elim0).mono (fun _ _ => id) zero_le
  | succ n ih =>
    rw [each_succ, lawWith_seq, Nat.cast_succ, add_mul, one_mul, add_comm _ δ]
    refine (step 0 s hs).bind fun r _ a => ?_
    rw [lawWith_seq, ← add_zero (_ * _)]
    refine (ih _ (fun k => J (k + 1)) (fun i => step i.succ) a.2).bind fun v _ b => Mostly.of_all fun w hw => ?_
    cases (PMF.mem_support_pure_iff ..).1 hw
    exact Fin.cases a.1 b
end Near

/-! ## The work on a statement -/
/-- A call that reads bits of the work does so for a transcript in `N`. -/
def Working (N : Game.Start Γ → Prop) : Ora₃ Γ → Prop | .finish t .. => N t | _ => True
theorem working_prove {N : Game.Start Γ → Prop} (m : Made) (id i) (s : FullClaim Γ) (r) (h : ∀ t, t.1 = (id, i, s.n / Γ.ρ.K) → t.2.1 = s.shown → N t) :
    Only (Working N) (m.prove id i s r) := by
  have work (t) (h : N t) (q v k n) : Only (Working N) (work t q v k n) := by
    induction k generalizing n with
    | zero => trivial
    | succ k ih => exact ⟨h, fun w => by change Only _ (ite ..); split_ifs; exacts [trivial, ih _]⟩
  unfold Made.prove
  dsimp only
  split_ifs
  · cases m.block _ with
    | none => trivial
    | some z =>
      refine only_bind (only_bind (only_call (x := Ora₃.mix _) trivial) fun _ => only_bind (only_call (x := Ora₃.points ..) trivial) fun _ => only_bind only_sample fun _ =>
        only_bind (work _ ?_ _ _ _ _) fun _ => only_pure) fun _ => only_pure
      exact h _ rfl rfl
  · trivial
theorem prove_shown (m : Made) (id i) (s : FullClaim Γ) (r) {T : Table₃ Γ}
    (fresh : ∀ t q v n, t.1 = (id, i, s.n / Γ.ρ.K) → t.2.1 = s.shown → T (.finish t q v n) = none) :
    Run.Mostly (fun o => ∀ o' ∈ o, ¬ Bare o') tiny (lazy Ora₃.law (m.prove id i s r) T) := by
  have no : Run.Mostly (fun o : Option Opening => ∀ o' ∈ o, ¬ Bare o') tiny (.pure none) :=
    (Mostly.of_all fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).mono (fun _ _ => _root_.id) zero_le
  unfold Made.prove
  dsimp only
  split_ifs
  swap; · exact no
  cases m.block _ with
  | none => exact no
  | some z =>
    simp only [Option.elim_some, Sealed.prove, LawfulMonad.bind_assoc, lazy_eq_lawWith]
    refine Mostly.map ?_
    erw [lawWith_call_seq]
    refine Mostly.seq fun γ hγ => ?_
    erw [lawWith_call_seq]
    refine Mostly.seq fun e he => ?_
    erw [lawWith_sample_seq]
    refine Mostly.seq fun n _ => ?_
    erw [lawWith_seq]
    rw [← add_zero tiny]
    refine Mostly.bind (work_mostly _ _ _ _ fun k => (ro_other he (by nofun)).trans ((ro_other (z := .finish ..) hγ (by nofun)).trans (fresh _ _ _ k (by rfl) (by rfl))))
      fun y _ hy => Mostly.of_all fun r hr => ?_
    cases (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hy
    rintro _ ⟨⟩ blank
    simpa [hp] using blank p

/-! ## Empty points -/
abbrev Point (Γ : Setting) := Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ
variable (P : Probe Γ) (l : List B32) (N : Game.Start Γ → Prop)
/-- The twists of the honest member. -/
def Twisting : Point Γ → Prop | .inr (.inl (.inr (.tossOut _ i _))) => i = P.i | _ => False
/-- The seeds of the pools in `l`, the work on transcripts in `N`, and the twists under seeds outside `D`. -/
def Saved (D : Finset Dig) : Point Γ → Prop
  | .inr (.inl (.inr (.toss _ id _))) => id ∈ l
  | .inr (.inl (.inr (.tossOut s i _))) => i = P.i ∧ s ∉ D
  | .inr (.inr (.finish t ..)) => N t
  | _ => False
def Clear (D : Finset Dig) (T : (y : Point Γ) → Option (Hashes₃ Γ y)) : Prop := ∀ y, Saved P l N D y → T y = none
variable {P l N} {D : Finset Dig}
theorem Clear.keep {_ : DecidableEq (Point Γ)} (T y v) (h : ¬ Saved P l N D y) (c : Clear P l N D T) : Clear P l N D (update T y (some v)) :=
  fun z hz => (update_of_ne (fun e : z = y => h (e ▸ hz)) ..).trans (c z hz)
theorem Clear.keeps {T} (c : Clear P l N D T) {p : Run.Code₄ Γ α} (hp : Only (¬ Saved P l N D ·) p) : ∀ r ∈ (lawWith (ro laws₃) p T).support, Clear P l N D r.2 :=
  ro_keeps Clear.keep hp c
theorem Clear.after {T ε} (c : Clear P l N D T) {p : Run.Code₄ Γ α} {f f' : α → Run.Code₄ Γ β} (hp : Only (¬ Saved P l N D ·) p)
    (h : ∀ a T, Clear P l N D T → Near laws₃ ε (f a) (f' a) T) : Near laws₃ ε (p >>= f) (p >>= f') T := near_after Clear.keep hp c h
theorem Clear.mono {l' N' D' T} (c : Clear P l N D T) (a : l' ⊆ l) (b : ∀ t, N' t → N t) (e : D ⊆ D') : Clear P l' N' D' T := fun y hy => c y <| by
  rcases y with _ | (_ | y) | y
  any_goals cases y
  any_goals exact hy
  exacts [a hy, ⟨hy.1, mt (@e _) hy.2⟩, b _ hy]
/-- Code over the oracles of sessions. -/
def lowered (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Run.Code₄ Γ α := raised (lifted p)
theorem fixed_lowered (G : Table₄ Γ) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : fixed G (lowered p) = fixed G.two.low p := (fixed_raised ..).trans (fixed_lifted ..)
theorem only_lowered {X : Point Γ → Prop} (h : ∀ y, X (into₃ (into y))) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Only X (lowered p) :=
  only_via (P := fun y => X (into₃ y)) (only_via (Run.only_all p) fun y _ => only_map (only_call (h y))) fun _ h => only_map (only_call h)
theorem only_argued {X : Point Γ → Prop} {Y : Ora₃ Γ → Prop} (h : ∀ y, Y y → X (.inr (.inr y))) {p : Code₃ Γ α} (hp : Only Y p) : Only X (argued p) :=
  only_via hp fun y e => only_map (only_call (h y e))
theorem only_commit (id i B e) : Only (¬ Saved P l N D ·) (argued (commitPool id i B e)) :=
  only_argued (fun y h => by cases y <;> first | exact _root_.id | exact h.elim) (named_commit (N := fun _ => False) ..)
theorem only_shown {X : Point Γ → Prop} {id made seed ct c} (a : ∀ j ∈ P.C, X (.inr (.inl (.inr (.tossOut seed j (number 0 P.n))))))
    (b : X (.inr (.inl (.inr (.link seed))))) (e : ∀ y, Working (fun t => t.1.1 = id ∧ t.2.1.2.2.1 = c) y → X (.inr (.inr y))) :
    Only X (shownCode P id made seed ct c) := only_every fun j => by
  split_ifs with h
  exacts [only_elim trivial fun m => only_bind (only_call (a j h)) fun _ => only_bind (only_call b) fun _ =>
    only_argued e (working_prove _ _ _ _ _ fun _ e e' => ⟨congrArg (·.1) e, congrArg (·.2.2.1) e'⟩), trivial]
theorem lazy_argued (p : Code₃ Γ α) (T) : lazy laws₃ (argued p) T = lazy Ora₃.law p fun z => T (.inr (.inr z)) :=
  (lazy_renamed (ν' := laws₃) Ora₃.law (e := fun z => .inr (.inr z)) (Sum.inr_injective.comp Sum.inr_injective) _ (fun _ => (PMF.map_id _).symm) p T).trans
    (congrArg _ (funext fun _ => Option.map_id'))
/-- The work of the cheaters rarely runs out. -/
theorem shown_mostly {id made seed ct c T} (h : Clear P [] (fun t => t.1.1 = id ∧ t.2.1.2.2.1 = c) D T) :
    Run.Mostly (fun r => ∀ j, ∀ x ∈ r.1 j, ¬ Bare x) (Γ.ρ.N * tiny) (lawWith (ro laws₃) (shownCode P id made seed ct c) T) := by
  refine mostly_each _ (fun k => Clear P [] (fun t => (t.1.1 = id ∧ t.2.1.2.2.1 = c) ∧ k ≤ t.1.2.1.val) D) (fun o => ∀ x ∈ o, ¬ Bare x) (fun j T h => ?_) (h.mono (by simp) (fun _ => And.left) subset_rfl)
  have next {k : ℕ} {T} (h : Clear P [] (fun t => (t.1.1 = id ∧ t.2.1.2.2.1 = c) ∧ k ≤ t.1.2.1.val) D T) :
      Clear P [] (fun t => (t.1.1 = id ∧ t.2.1.2.2.1 = c) ∧ k + 1 ≤ t.1.2.1.val) D T := h.mono (by simp) (fun _ e => ⟨e.1, by omega⟩) subset_rfl
  have no : Run.Mostly (fun r => (∀ x ∈ r.1, ¬ Bare x) ∧ Clear P [] (fun t => (t.1.1 = id ∧ t.2.1.2.2.1 = c) ∧ j.val + 1 ≤ t.1.2.1.val) D r.2) tiny
      (lawWith (ro laws₃) (pure none : Run.Code₄ Γ (Option Opening)) T) :=
    (Mostly.of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨nofun, next h⟩).mono (fun _ _ => _root_.id) zero_le
  split_ifs with hj; swap; · exact no
  beta_reduce
  cases made j with
  | none => exact no
  | some m =>
    rw [Option.elim_some, lawWith_seq]
    refine Mostly.seq fun w hw => ?_
    replace h := h.keeps (only_call (x := .inr (.inl (.inr (.tossOut ..)))) (by exact fun e => (mem_C.1 hj).1 e.1)) w hw
    rw [lawWith_seq]
    refine Mostly.seq fun lam hl => ?_
    replace h := h.keeps (only_call (x := .inr (.inl (.inr (.link _)))) (by exact _root_.id)) lam hl
    have zero : number 0 P.n / Γ.ρ.K = 0 := Nat.div_eq_of_lt (by simp [number])
    have a := prove_shown m id j ⟨number 0 P.n, ct, c, w.1, lam.1, -Γ.ρ.half, 0⟩ (lowEnd (shell w.1.shift w.1.shift')) (T := fun z => lam.2 (.inr (.inr z)))
      fun t q v n e e' => h (.inr (.inr (.finish t q v n))) ⟨⟨congrArg (·.1) e, congrArg (·.2.2.1) e'⟩, by rw [e]⟩
    rw [← lazy_argued, lazy_eq_lawWith, Run.Mostly, mean_map] at a
    refine Mostly.mono (P := fun r : Option Opening × _ => ∀ x ∈ r.1, ¬ Bare x) a (fun r hr e => ⟨e, ?_⟩) le_rfl
    refine (next h).keeps (only_argued (fun y e => ?_) (working_prove (N := fun t => t.1.2.1 = j) _ _ _ _ _ fun _ e _ => by rw [e])) r hr
    cases y <;> first | exact _root_.id | skip
    exact fun s => by have := s.2; rw [show _ = j from e] at this; omega

end Glaze.Game.Untested.Proof.Lift
