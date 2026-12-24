import Common.Tools.Law
import ExactSeeds.Statement.Keys
/-! # The online forger starts one attempt for each attempt of a batch that goes on

The host of the parties counts the attempts of batches that go on, and refuses a batch that would pass the cap. Only this step
starts attempts of the online game. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Function Common Protocol
namespace ManyKeys

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {P : α → Prop} {P' : β → Prop}
theorem leaves_any (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_then (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_seq (leaves_any (P := fun _ => True) p fun _ => trivial) fun a _ => hf a
theorem leaves_mono {P₁ : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P₁ a) : Leaves P₁ p := by
  simpa using leaves_seq (f := pure) (P' := P₁) hp h
/-- A property of states that each answer keeps holds at the end. -/
theorem leaves_serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → Prop}
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q' R' α) {s : σ} (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_seq (hh x s hs) fun r hr => ih r.1 hr
theorem calls_seq {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hl : Leaves P p)
    (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o n) :
    (p >>= f).Calls o n := hp.bind_le hf (by omega)
theorem calls_each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 :=
  Prog.Calls.each hf
theorem calls_fold {f : σ → α → Prog Q R σ} {k : ℕ} (hf : ∀ s a, (f s a).Calls o k) (l : List α) (s : σ) :
    (l.foldlM f s).Calls o (l.length * k) := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (hf s a).bind_le (fun s => ih s) (by simp [Nat.add_mul, Nat.add_comm])
theorem leaves_fold {f : σ → α → Prog Q R σ} {I : σ → Prop} (hf : ∀ s a, I s → Leaves I (f s a)) (l : List α) {s : σ}
    (hs : I s) : Leaves I (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih => rw [List.foldlM_cons]; exact leaves_seq (hf s a hs) fun s hs => ih hs

/-- The program makes at most `n` marked calls, and each of its results meets `P`. -/
def Costs (o : Q → Bool) (n : ℕ) (P : α → Prop) (p : Prog Q R α) : Prop := p.Calls o n ∧ Leaves P p
namespace Costs
variable {n : ℕ}
theorem pure {a : α} (h : P a) : Costs o n P (Pure.pure a : Prog Q R α) := ⟨trivial, h⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o n) (hf : ∀ x, Costs o 0 P' (f x)) :
    Costs o n P' (p >>= f) := ⟨hp.bind fun x => (hf x).1, leaves_then p fun x => (hf x).2⟩
theorem map {p : Prog Q R α} {f : α → β} (hp : Costs o n (fun a => P' (f a)) p) : Costs o n P' (f <$> p) :=
  ⟨hp.1.map, leaves_seq hp.2 fun _ h => h⟩
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Costs o n P p) (h' : Costs o n P p') :
    Costs o n P (if c then p else p') := by split <;> assumption
theorem mono {P₁ : α → Prop} {p : Prog Q R α} (hp : Costs o n P p) (h : ∀ a, P a → P₁ a) : Costs o n P₁ p :=
  ⟨hp.1, leaves_mono hp.2 h⟩
end Costs
/-- A host whose marked calls are paid from a budget `μ` of its state makes at most that many, whatever it serves. -/
theorem calls_budget {h : (x : Q') → σ → Prog Q R (R' x × σ)} (μ : σ → ℕ)
    (hh : ∀ x s, ∃ k ≤ μ s, Costs o k (fun r => k + μ r.2 ≤ μ s) (h x s)) (p : Prog Q' R' α) (s : σ) :
    (p.serve h s).Calls o (μ s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih =>
    obtain ⟨m, e, c, l⟩ := hh x s
    exact (calls_seq (b := μ s - m) c l fun r hr => (ih r.1 r.2).mono (by omega)).mono (by omega)

theorem calls_several {n : ℕ} (p : PMF α) (d : α) : (several n p d : Prog Q R _).Calls o 0 :=
  (calls_each fun _ => .sample _ _).map
theorem calls_uniformSlots (σ : Slots) (S : Part → Prop) : (uniformSlots σ S : Prog Q R _).Calls o 0 :=
  calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ => trivial
theorem calls_masks {N : ℕ} (σ : Slots) (r : BatchReq N) : (masks σ r : Prog Q R _).Calls o 0 :=
  (calls_each fun _ => calls_uniformSlots _ _).map
end General

section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)}
  {cap : ℕ} {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
/-- The values make one marked call at most for each attempt of a batch that goes on, and none at other steps. -/
structure Quiet (o : Q → Bool) {N : ℕ} (val : Values Q R N ρ τ) : Prop where
  go : ∀ b r z named x, (val.go b r z named x).Calls o r.attempts.length
  spoil : ∀ b r x, (val.spoil b r x).Calls o 0
  settle : ∀ a m x, (val.settle a m x).Calls o 0
  shift : ∀ a side c δ x, (val.shift a side c δ x).Calls o 0
  mark : ∀ a side w c v x, (val.mark a side w c v x).Calls o 0
  low : ∀ a g w c x, (val.low a g w c x).Calls o 0
  release : ∀ a c x, (val.release a c x).Calls o 0
theorem calls_challenges (hh : ∀ x, (hash x).Calls o 0) (r : RunReq Γ.N) (v : List Reply) :
    (challenges Γ hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact calls_then (.digest hh _ _) fun _ => (calls_each fun _ => .challengeOf hh _ _).map
  · trivial
theorem costs_settle (hv : Quiet o val) (r : RunReq Γ.N) (st : State Γ.N τ) {c : ℕ} (h : st.count = c) :
    Costs o 0 (fun s => s.count = c) (settle Γ ρ val r st) := by
  refine ⟨calls_fold (k := 0) (fun s a => ?_) _ _, leaves_fold (fun s a hs => ?_) _ h⟩
  · exact .ite (calls_then (hv.settle _ _ _) fun _ => trivial) trivial
  · split
    · exact leaves_then _ fun _ => hs
    · exact hs
/-- Each answer pays its marked calls from the attempts that may still go on. -/
theorem costs_host (hup : ∀ y, (up y).Calls o 0) (hh : ∀ x, (hash x).Calls o 0) (hv : Quiet o val) (x) (st : State Γ.N τ) :
    ∃ k ≤ cap - st.count, Costs o k (fun r => k + (cap - r.2.count) ≤ cap - st.count) (host Γ ρ C cap up hash pk val x st) := by
  have same {x} (h : Costs o 0 (fun r => r.2.count = st.count) (host Γ ρ C cap up hash pk val x st)) :
      ∃ k ≤ cap - st.count, Costs o k (fun r => k + (cap - r.2.count) ≤ cap - st.count)
        (host Γ ρ C cap up hash pk val x st) := ⟨0, Nat.zero_le _, h.mono fun r e => by simp [e]⟩
  rcases x with y | a
  · exact same (.map ⟨hup y, leaves_any _ fun _ => rfl⟩)
  cases a
  case go b z named =>
    unfold host; dsimp only
    split
    · split
      · rename_i B _ h
        have := h.2.2.2.1
        exact ⟨B.req.attempts.length, by omega, .bind (hv.go ..) fun _ => .pure (by dsimp only; omega)⟩
      · exact ⟨0, Nat.zero_le _, .pure (by simp)⟩
    · exact ⟨0, Nat.zero_le _, .pure (by simp)⟩
  all_goals
    refine same ?_
    unfold host; dsimp only
    repeat' first
      | exact Costs.pure rfl
      | exact Costs.map (costs_settle hv _ _ rfl)
      | refine Costs.ite ?_ ?_
      | refine Costs.bind (calls_challenges hh _ _) fun _ => ?_
      | refine Costs.bind (hv.spoil ..) fun _ => ?_
      | refine Costs.bind (hv.shift ..) fun _ => ?_
      | refine Costs.bind (hv.mark ..) fun _ => ?_
      | refine Costs.bind (hv.low ..) fun _ => ?_
      | refine Costs.bind (hv.release ..) fun _ => ?_
      | split
end Host

/-- The simulated values start one attempt of the online game for each attempt of a batch that goes on. -/
theorem quiet_sim (W : World) (N : ℕ) (ρ : Rule) (σ : Slots) :
    Quiet (Sum.elim (fun _ => false) Online.Ask.isAttempt) (simValues W N ρ σ) := by
  have zero {x : Online.Ask} (h : x.isAttempt = false) :
      (ask W x).Calls (Sum.elim (fun _ => false) Online.Ask.isAttempt) 0 :=
    Prog.Calls.call_zero (R := Two W.R Online.Ask.Reply) (x := .inr x) h _
  refine ⟨fun b r z named x => ?_, fun b r x => ?_, fun a m x => ?_, fun a side c δ x => ?_, fun a side w c v x => ?_,
    fun a g w c x => ?_, fun a c x => ?_⟩ <;> unfold simValues <;> dsimp only
  · refine (calls_fold (k := 1) (fun s a => ?_) _ _).mono (by simp)
    exact (Prog.Calls.call_one _).bind (b := 0) fun _ => trivial
  · split
    · trivial
    · exact calls_then (calls_each fun _ => zero rfl) fun _ => calls_then (calls_several _ _) fun _ =>
        calls_then (calls_several _ _) fun _ => calls_then (calls_several _ _) fun _ => .sample_bind fun _ =>
          calls_then (calls_masks _ _) fun _ => trivial
  · exact calls_then (zero rfl) fun _ => trivial
  · split
    · trivial
    · exact calls_then (calls_uniformSlots _ _) fun _ => trivial
  · split
    · trivial
    · trivial
    · exact .ite (calls_then (zero rfl).map fun _ => trivial) (calls_then (zero rfl).map fun _ => trivial)
  · split
    · trivial
    · exact calls_then (zero rfl) fun _ => trivial
  · split
    · trivial
    · exact calls_then (zero rfl) fun _ => trivial
end ManyKeys
open ManyKeys

/-- The online forger starts one attempt for each attempt of a batch that goes on. -/
theorem bounded : Protocol.Bounded := fun W Γ ρ C cap B pk => by
  have up (y : W.Q) : (call (R := Two W.R Online.Ask.Reply) (Sum.inl y)).Calls
      (Sum.elim (fun _ => false) Online.Ask.isAttempt) 0 := .call_zero rfl _
  refine (calls_budget (fun st : State Γ.N (Sim ρ) => cap - st.count) (costs_host up (fun x => ?_)
    (quiet_sim W _ ρ _)) (B pk) _).map
  exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) up (.none _ 0)
end ExactSeeds.Proof
