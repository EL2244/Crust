import SeedEngine.Specified.Statement.Work
import Common.Tools.Calls
/-! Rules for programs that read a table at few entries, and for counts of draws. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical
variable {Q Q' L α β : Type} {R : Q → Type} {R' : Q' → Type} {V : L → Type} {m n : ℕ}

theorem left_answering (p : Prog Q R α) (t : (l : L) → V l) :
    (p.via fun x => call (R := Two R V) (.inl x)).via (Keyed.answering t) = p := by
  rw [via_via]
  simp only [via_call, Keyed.answering]
  exact via_self p

theorem left_calls (p : Prog Q R α) : (p.via fun x => call (R := Two R V) (.inl x)).Calls Sum.isRight 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none p 0)

/-- A program that ignores the table reads no entry. -/
theorem reads_const (p : Prog Q R α) : Reads (V := V) n fun _ => p :=
  ⟨_, (left_calls p).mono n.zero_le, fun t => (left_answering p t).symm⟩

theorem reads_mono {p : ((l : L) → V l) → Prog Q R α} (h : Reads m p) (l : m ≤ n) : Reads n p :=
  let ⟨a, c, e⟩ := h
  ⟨a, c.mono l, e⟩

theorem reads_congr {p p' : ((l : L) → V l) → Prog Q R α} (h : Reads n p) (e : ∀ t, p' t = p t) : Reads n p' :=
  (funext e : p' = p) ▸ h

theorem reads_bind {p : ((l : L) → V l) → Prog Q R α} {f : α → ((l : L) → V l) → Prog Q R β} (h : Reads m p)
    (k : ∀ a, Reads n (f a)) : Reads (m + n) fun t => p t >>= fun a => f a t := by
  obtain ⟨a, c, e⟩ := h
  choose g cg eg using k
  exact ⟨a >>= g, c.bind cg, fun t => by simp only [via_bind, e, eg]⟩

/-- A first part that ignores the table. -/
theorem reads_seq (p : Prog Q R α) {f : α → ((l : L) → V l) → Prog Q R β} (k : ∀ a, Reads n (f a)) :
    Reads n fun t => p >>= fun a => f a t := reads_mono (reads_bind (m := 0) (reads_const p) k) (zero_add n).le

theorem reads_map {p : ((l : L) → V l) → Prog Q R α} (h : Reads n p) (f : α → β) : Reads n fun t => f <$> p t :=
  let ⟨a, c, e⟩ := h
  ⟨f <$> a, c.map, fun t => by simp only [via_map, e]⟩

theorem reads_ite {c : Prop} [Decidable c] {p p' : ((l : L) → V l) → Prog Q R α} (h : Reads n p) (h' : Reads n p') :
    Reads n fun t => if c then p t else p' t := by split <;> assumption

/-- One entry, and then the reads of what follows. -/
theorem reads_entry (l : L) {f : V l → ((l : L) → V l) → Prog Q R α} (k : ∀ v, Reads n (f v)) :
    Reads (1 + n) fun t => f (t l) t := by
  choose g cg eg using k
  exact ⟨call (R := Two R V) (.inr l) >>= g, (Prog.Calls.call_one _).bind cg, fun t => by
    simp only [via_bind, via_call, Keyed.answering, pure_bind, eg]⟩

/-- A program that depends on the table through one entry. -/
theorem reads_one (l : L) (f : V l → Prog Q R α) : Reads (V := V) 1 fun t => f (t l) :=
  reads_entry (n := 0) l (f := fun v _ => f v) fun v => reads_const (f v)

/-- A host with no state that ignores the table adds no read. -/
theorem reads_via {p : ((l : L) → V l) → Prog Q R α} (h : Reads n p) (g : (x : Q) → Prog Q' R' (R x)) :
    Reads n fun t => (p t).via g := by
  obtain ⟨a, c, e⟩ := h
  let g' : (x : Q ⊕ L) → Prog (Q' ⊕ L) (Two R' V) (Two R V x)
    | .inl x => (g x).via fun y => call (R := Two R' V) (.inl y)
    | .inr l => call (R := Two R' V) (.inr l)
  refine ⟨a.via g', (Prog.Calls.via (k := 1) (fun x => ?_) c).mono (one_mul n).le, fun t => ?_⟩
  · cases x with
    | inl x => exact left_calls _
    | inr l => exact .call_one _
  · show (p t).via g = _
    rw [e, via_via, via_via]
    congr 1
    funext x
    cases x with
    | inl x => simp only [g', left_answering, Keyed.answering, via_call]
    | inr l => rfl

/-! ## Draws -/

theorem draws_mono {p : Prog Q R α} (h : Draws p m) (l : m ≤ n) : Draws p n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1.trans l, fun b => ih b (h.2 b) (Nat.sub_le_sub_right l _)⟩
  | ask x k ih => exact fun r => ih r (h r) l

theorem draws_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Draws p m) (k : ∀ a, Draws (f a) n) : Draws (p >>= f) (m + n) := by
  induction p generalizing m with
  | ret a => exact draws_mono (k a) (Nat.le_add_left _ _)
  | draw q g ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun b => ?_⟩
    have := ih b (h.2 b)
    rwa [show m + n - 1 = m - 1 + n by have := h.1; omega]
  | ask x g ih => exact fun r => ih r (h r)

theorem draws_seq {p : Prog Q R α} {f : α → Prog Q R β} (h : Draws p 0) (k : ∀ a, Draws (f a) n) : Draws (p >>= f) n :=
  draws_mono (draws_bind h k) (zero_add n).le

theorem draws_map {p : Prog Q R α} (h : Draws p n) (f : α → β) : Draws (f <$> p) n :=
  draws_bind (f := fun a => pure (f a)) (n := 0) h fun _ => trivial

theorem draws_pure (a : α) : Draws (pure a : Prog Q R α) n := trivial

theorem draws_call (x : Q) : Draws (call x : Prog Q R (R x)) n := fun _ => trivial

theorem draws_sample (p : PMF α) : Draws (sample p : Prog Q R α) 1 := ⟨le_rfl, fun _ => trivial⟩

theorem draws_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Draws p n) (h' : ¬ c → Draws p' n) :
    Draws (if c then p else p') n := by
  split
  exacts [h ‹_›, h' ‹_›]

theorem draws_via {p : Prog Q R α} (h : Draws p n) {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Draws (g x) 0) :
    Draws (p.via g) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact draws_seq (hg x) fun r => ih r (h r)

end SeedEngine.Specified.Proof
