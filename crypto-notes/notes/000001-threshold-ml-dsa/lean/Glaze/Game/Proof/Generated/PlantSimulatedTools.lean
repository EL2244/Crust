import Glaze.Game.Proof.Generated.PlantWrites
import Glaze.Game.Proof.Generated.PlantSimulatedSteps
import Glaze.Game.Proof.Generated.PlantSimulatedSums
/-! # Two programs side by side, and the simulator under the caller -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing

section Side
variable {Q Q' α β α' β' σ τ : Type} {A : Q → Type} {A' : Q' → Type}
/-- Under each host, a test of `p` lies below each test of `p'` that dominates it along `P` at equal states of the host. -/
def Side (P : α → β → Prop) (p : Prog Q A α) (p' : Prog Q A β) : Prop :=
  ∀ (σ : Type) (H : (x : Q) → σ → PMF (A x × σ)) (h : σ) (F : α × σ → ℝ≥0∞) (F' : β × σ → ℝ≥0∞),
    (∀ a b h, P a b → F (a, h) ≤ F' (b, h)) → mean (lawWith H p h) F ≤ mean (lawWith H p' h) F'
namespace Side
variable {P : α → β → Prop} {P' : α' → β' → Prop} {p : Prog Q A α} {p' : Prog Q A β}
theorem ret {a b} (h : P a b) : Side P (pure a : Prog Q A α) (pure b) := fun _ _ s _ _ le => by
  simp only [mean_lawWith_pure]; exact le a b s h
theorem bind {f : α → Prog Q A α'} {f' : β → Prog Q A β'} (h : Side P p p') (h' : ∀ a b, P a b → Side P' (f a) (f' b)) :
    Side P' (p >>= f) (p' >>= f') := fun σ H s F F' le => by
  simp only [mean_lawWith_seq]; exact h σ H s _ _ fun a b s r => h' a b r σ H s F F' le
theorem map {f : α → α'} {f' : β → β'} (h : Side P p p') (h' : ∀ a b, P a b → P' (f a) (f' b)) : Side P' (f <$> p) (f' <$> p') :=
  h.bind (f := fun a => pure (f a)) (f' := fun b => pure (f' b)) fun a b r => ret (h' a b r)
theorem mono {P' : α → β → Prop} (h : Side P p p') (h' : ∀ a b, P a b → P' a b) : Side P' p p' := fun σ H s F F' le =>
  h σ H s F F' fun a b s r => le a b s (h' a b r)
theorem same {L : α → Prop} (h : Leaves L p) : Side (fun a b => a = b ∧ L a) p p := fun _ _ s _ _ le =>
  mean_mono _ fun r hr => le r.1 r.1 r.2 ⟨rfl, lawWith_leaves h s r hr⟩
/-- One program, read in two ways. -/
theorem maps {L : α → Prop} {f : α → α'} {f' : α → β'} (h : Leaves L p) (h' : ∀ a, L a → P' (f a) (f' a)) : Side P' (f <$> p) (f' <$> p) :=
  (same h).map fun a _ r => r.1 ▸ h' a r.2
theorem both {γ : Type} (l : PMF γ) {f : γ → Prog Q A α} {f' : γ → Prog Q A β} (h : ∀ c ∈ l.support, Side P (f c) (f' c)) :
    Side P (sample l >>= f) (sample l >>= f') := fun σ H s F F' le => by
  simp only [mean_lawWith_sample_seq]; exact mean_mono _ fun c hc => h c hc σ H s F F' le
theorem left {γ : Type} (l : PMF γ) {f : γ → Prog Q A α} (h : ∀ c, Side P (f c) p') : Side P (sample l >>= f) p' := fun σ H s F F' le => by
  rw [mean_lawWith_sample_seq]; exact mean_le _ fun c _ => h c σ H s F F' le
theorem right {γ : Type} (l : PMF γ) {f : γ → Prog Q A β} (h : ∀ c, Side P p (f c)) : Side P p (sample l >>= f) := fun σ H s F F' le => by
  rw [mean_lawWith_sample_seq]; exact le_mean _ fun c _ => h c σ H s F F' le
/-- Two hosts for one program, which makes no call that `o` marks. -/
theorem serve {o : Q → Bool} {k : (x : Q) → σ → Prog Q' A' (A x × σ)} {k' : (x : Q) → τ → Prog Q' A' (A x × τ)} {I : σ → τ → Prop}
    (h : ∀ x s t, ¬ o x → I s t → Side (fun a b => a.1 = b.1 ∧ I a.2 b.2) (k x s) (k' x t)) (hp : p.Calls o 0) {s t} (i : I s t) :
    Side (fun a b => a.1 = b.1 ∧ I a.2 b.2) (p.serve k s) (p.serve k' t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact ret ⟨rfl, i⟩
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact both l fun c _ => ih c (hp c) i
  | hc x f ih =>
    simp only [serve_seq, serve_call]
    refine (h x s t (fun e => by simpa [e] using hp.1) i).bind fun a b r => ?_
    rw [← r.1]; exact ih a.1 ((hp.2 a.1).mono (Nat.sub_le ..)) r.2
theorem le (h : Side P p p') (H : (x : Q) → σ → PMF (A x × σ)) (s : σ) {F : α × σ → ℝ≥0∞} {F' : β × σ → ℝ≥0∞}
    (le : ∀ a b s, P a b → F (a, s) ≤ F' (b, s)) : mean (lawWith H p s) F ≤ mean (lawWith H p' s) F' := h σ H s F F' le
theorem ask (x : Q) {k : A x → Prog Q A α} {k' : A x → Prog Q A β} (h : ∀ r, Side P (k r) (k' r)) : Side P (.ask x k) (.ask x k') :=
  (same (p := call x) (L := fun _ => True) fun _ => trivial).bind fun a _ r => r.1 ▸ h a
end Side
attribute [irreducible] Side
end Side

variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
/-- The state after an opening is written into the table. -/
def wrote (m : Mach Γ R) (i : Party Γ.ρ) (t : Trail Γ.ρ) (x : Part × B32) : Mach Γ R :=
  { m with table := update m.table (.commit i (t.take 4) x.1 x.2) (some (t.step 5 i).digest) }
theorem answer_open (X i run t) (m : Mach Γ R) : answer test C 5 X (.act i run (.open t)) m =
    (m.number (t.step 1)).elim (pure ((m.secrets (i, run)).part, m)) (fun r => (fun y => (y.1 i, y.2)) <$>
      (m.parts (t.step 1)).elim (drawParts C (X r) (t.step 1) m) fun p => pure (p, m)) >>= fun y =>
    sample (Common.unif B32) >>= fun fresh => pure ((y.1, fresh), wrote y.2 i t (y.1, fresh)) := by
  simp only [answer, le_refl, if_true]
  cases m.number (t.step 1) <;> rfl
/-! ## The flag stays -/
theorem answer_stop (X y) {m : Mach Γ R} (h : m.stop) : Leaves (fun r => r.2.stop) (answer test C 5 X y m) := by
  have map {β γ : Type} (p : OnHash Γ β) (f : β → γ × Mach Γ R) (e : ∀ b, (f b).2.stop) : Leaves (fun r => r.2.stop) (f <$> p) :=
    leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun b _ => e b
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact map _ _ fun _ => h
  · exact Stays.read h _
  · exact map _ _ fun _ => h
  cases x with
  | ora z => exact Stays.read h _
  | coin v =>
    rw [answer_coin test C (by decide)]
    intro c
    show Leaves _ ((c, ·) <$> numbering C 5 X v (Writing.tossed m i run v c))
    unfold numbering; split
    · exact fun _ _ => .inl h
    · exact h
  | commit t salt A =>
    refine leaves_bind (Stays.read h _) fun r a => leaves_bind (Stays.read a _) fun r' b => ?_
    dsimp only; split
    · exact Stays.byCode (by exact Or.inl b) 5 i run (t.step 1) (.commit t salt A)
    · exact fun _ => .inl b
  | «open» t =>
    rw [answer_open]
    refine leaves_bind (P := fun r : Part × Mach Γ R => r.2.stop) ?_ fun r b _ => b
    cases m.number (t.step 1)
    · exact h
    · cases m.parts (t.step 1)
      · exact leaves_map (P := fun r : _ × Mach Γ R => r.2.stop) (leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ _ => by exact h) fun _ r => r
      · exact h
  | sign x => exact Stays.byCode h 5 i run _ (.sign x)
  | check l x => exact Stays.byCode h 5 i run _ (.check l x)
  | toss => exact Stays.byCode h 5 i run _ .toss
  | deal v => exact Stays.byCode h 5 i run _ (.deal v)
  | digests v => exact Stays.byCode h 5 i run _ (.digests v)
  | test x => exact Stays.byCode h 5 i run _ (.test x)
  | load x => exact Stays.byCode h 5 i run _ (.load x)
  | session x y => exact Stays.byCode h 5 i run _ (.session x y)
theorem machine_stop (X y) (m : Mach Γ R) (h : m.stop ∨ ¬ m.Allows C n Qr R₀ y) :
    Leaves (fun r => r.2.stop) (machine test C n Qr R₀ 5 X y m) := by
  have before : ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y).stop := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact h
    cases x <;> exact h
  refine leaves_map (answer_stop X y before) fun r s => ?_
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact s
  cases x with
  | digests => simp only [Mach.after]; split <;> exact s
  | test => simp only [Mach.after]; split <;> exact s
  | session => obtain ⟨_ | a, m⟩ := r <;> exact s
  | _ => exact s
theorem run_stop {α : Type} (X) (D : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (h : m.stop) :
    Leaves (fun r => r.2.stop) (D.serve (machine test C n Qr R₀ 5 X) m) :=
  leaves_mono (leaves_serve (I := fun m : Mach Γ R => m.stop) (fun y m s => machine_stop X y m (.inl s))
    (leaves_all (P := fun _ => True) _ fun _ => trivial) h) fun _ r => r.2

/-! ## The simulator under the caller -/
abbrev Desk (Γ : Setting) (R : ℕ) := (Party Γ.ρ × ℕ → Secrets Γ.ρ) × Lab Γ R
variable (test C) in
def feign (E : Fin R → Early Γ.ρ) : (y : Inner Γ) → Desk Γ R → OnOffer Γ R (y.Ans × Desk Γ R)
  | .hash z, g => (fun r => (r.1, g.1, r.2)) <$> below₅ C none False (.inl (.inl z)) g.2
  | .ora z, g => (fun r => (r.1, g.1, r.2)) <$> below₅ C none False (.inl (.inr z)) g.2
  | .ask c x, g => (fun r => (r.1, g.1, r.2)) <$> below₅ C c False (.inr x) g.2
  | .act i run x, g => (fun r => (r.1, update g.1 (i, run) r.2.1, r.2.2)) <$> pretend₅ test C E i run x (g.1 (i, run), g.2)
theorem planting_eq (A : Adversary (scheme₅ Γ test) (Result Γ)) (E : Fin R → Early Γ.ρ) : planting test C n Qr R₀ R A E =
    (fun r => (r.2.2.number r.1.1.first, ⟨holding r.1.1.k, r.1.2.1, r.1.2.2⟩)) <$>
      (caller test C n Qr R₀ A).serve (feign test C E) (fun _ => {}, {}) := by
  have e (x) (u : Top Γ test × Desk Γ R) : (fun a => (a.1, a.2.1.1, (fun i run => (a.2.1.2 i run, a.2.2.1 (i, run))), a.2.2.2)) <$>
      ((fun a => (a.1.1, a.1.2, a.2)) <$> (ruling test C n Qr R₀ x u.1).serve (feign test C E) u.2) =
      planter test C n Qr R₀ E x (u.1.1, (fun i run => (u.1.2 i run, u.2.1 (i, run))), u.2.2) := by
    obtain ⟨⟨w, st⟩, sec, g⟩ := u
    rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · simp only [ruling, serve_map, serve_call, feign, Functor.map_map, planter]
    · simp only [ruling, serve_map, serve_call, feign, Functor.map_map, planter]
    · simp only [ruling, planter]; split
      · have := serve_abs (fun u : Secrets Γ.ρ × Lab Γ R => ((update sec (i, run) u.1, u.2) : Desk Γ R)) (h := pretend₅ test C E i run)
          (h' := fun o s => feign test C E (.act i run o) s) (fun o s => by simp only [feign, update_self, update_idem])
          (control₅ True i x (st i run)) (sec (i, run), g)
        simp only [update_eq_self] at this
        simp only [serve_seq, serve_via, serve_call, ← this, serve_pure, _root_.map_bind, _root_.bind_map_left, map_pure]
        refine congrArg _ (funext fun r => congrArg Prog.ret ?_)
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun l => funext fun k => ?_) rfl))
        by_cases a : l = i
        · subst a; by_cases b : k = run
          · subst b; simp
          · simp [b]
        · simp [a]
      · rfl
    · rfl
    · simp only [ruling, planter]; split
      · simp only [serve_map, serve_call, feign, Functor.map_map]
      · rfl
  have := Pick.serve_joined (fun a : Top Γ test × Desk Γ R => (a.1.1, (fun i run => (a.1.2 i run, a.2.1 (i, run))), a.2.2)) e
    (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none)) (⟨(), C.toList.map .corrupt⟩, fun _ _ => none) (fun _ => {}, {})
    fun a => pure (a.2.2.2.number a.1.1.first, (⟨holding a.1.1.k, a.1.2.1, a.1.2.2⟩ : Forgery (types Γ)))
  rw [caller, serve_map, Functor.map_map, ← bind_pure_comp]
  exact this

end Glaze.Game.Generated.Plant.Simulating
