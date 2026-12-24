import ExactSeeds.SlotRuns.Proof.TopCalls
import ExactSeeds.Proof.KeysCalls
/-! What one ask costs in the order of acts, while all open runs are on short requests. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open Protocol (challenges)
open Approvals (long)
open ExactSeeds.Proof.ManyKeys (calls_seq leaves_any leaves_then)

section General
variable {Q Q₁ α β σ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {o : Q → Bool} {P : β → Prop} {a b n : ℕ}
/-- The program makes at most `n` marked calls, and each of its results meets `P`. -/
def Pays (o : Q → Bool) (n : ℕ) (P : β → Prop) (p : Prog Q R β) : Prop := p.Calls o n ∧ Leaves P p
theorem Pays.pure {x : β} (h : P x) : Pays o n P (pure x : Prog Q R β) := ⟨trivial, h⟩
theorem Pays.mono {p : Prog Q R β} (h : Pays o a P p) (l : a ≤ n) : Pays o n P p := ⟨h.1.mono l, h.2⟩
theorem Pays.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o a) (hf : ∀ x, Pays o b P (f x)) :
    Pays o (a + b) P (p >>= f) := ⟨hp.bind fun x => (hf x).1, leaves_then p fun x => (hf x).2⟩
theorem Pays.free {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ x, Pays o n P (f x)) :
    Pays o n P (p >>= f) := (Pays.bind hp hf).mono (Nat.zero_add n).le
theorem Pays.map {p : Prog Q R α} {f : α → β} (hp : p.Calls o n) (h : ∀ x, P (f x)) : Pays o n P (f <$> p) :=
  ⟨hp.map, leaves_then p h⟩
theorem Pays.ite {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : Pays o n P p) (h' : Pays o n P p') :
    Pays o n P (if c then p else p') := by split <;> assumption
/-- A host pays `a` marked calls for a call of one class and `b` for a call of another, on the states of an invariant and off the
barred calls. -/
theorem serve_pays {h : (x : Q₁) → σ → Prog Q R (R₁ x × σ)} {I : σ → Prop} {c c' bar : Q₁ → Bool}
    (hh : ∀ x s, bar x = false → I s → Pays o (a * (c x).toNat + b * (c' x).toNat) (fun r => I r.2) (h x s))
    {p : Prog Q₁ R₁ α} {m m' : ℕ} (hp : p.Calls c m) (hp' : p.Calls c' m') (hb : p.Calls bar 0) {s : σ} (hs : I s) :
    (p.serve h s).Calls o (a * m + b * m') := by
  induction p generalizing m m' s with
  | ret => trivial
  | draw l k ih => exact fun x => ih x (hp x) (hp' x) (hb x) hs
  | ask x k ih =>
    have e : bar x = false := by simpa using hb.1
    refine (calls_seq (hh x s e hs).1 (hh x s e hs).2 fun r i =>
      ih r.1 (hp.2 _) (hp'.2 _) (by simpa using hb.2 r.1) i).mono (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' hp.1, Nat.add_sub_cancel' hp'.1]
/-- A loop that pays only at positions below `k`. -/
theorem each_below {k : ℕ} {f : Fin n → Prog Q R β} (h : ∀ i, (f i).Calls o a) (h' : ∀ i : Fin n, k ≤ i.val → (f i).Calls o 0) :
    (each n f).Calls o (k * a) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    cases k with
    | zero => exact (quiet_each fun i => h' i (Nat.zero_le _)).mono (Nat.zero_le _)
    | succ k =>
      exact (h 0).bind_le (fun _ => (ih (k := k) (fun i => h i.succ) fun i l => h' i.succ (Nat.succ_le_succ l)).bind (b := 0)
        fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem fold_calls {f : β → α → Prog Q R β} (h : ∀ s x, (f s x).Calls o a) (l : List α) (s : β) :
    (l.foldlM f s).Calls o (l.length * a) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih => exact (h s x).bind_le ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem aside_calls {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (h : p.Calls (Sum.elim o fun _ => false) n) : (aside ν p).Calls o n := by
  refine ((Prog.Calls.serve (o' := o) (k := 1) (h := keeps ν) (fun x T => ?_) h fun _ => none).mono (Nat.one_mul n).le).map
  rcases x with x | x
  · exact ((Prog.Calls.call x).mono (Nat.one_mul _).ge).map
  · unfold keeps; dsimp only
    split
    exacts [trivial, fun _ => trivial]
end General

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {k a w : ℕ}
theorem challenges_calls {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o w) (pk : Online.Key) {r : RunReq Γ.N}
    (l : r.attempts.length ≤ k) (v : List Reply) : (challenges Γ hash pk r v).Calls o ((2 + 2 * k) * w) := by
  unfold challenges
  split
  · refine Prog.Calls.bind_le (.digest hh _ _) (fun _ => (Prog.Calls.each fun _ => .challengeOf hh _ _).map) ?_
    have := Nat.mul_le_mul_right (2 * w) l
    calc _ ≤ 2 * w + k * (2 * w) := by omega
      _ = _ := by ring
  · trivial
theorem replies_length (t : Vec 6 Fq) (u : G.Sight) (e : G.Msg) (ch : ℕ → Bytes × Chal) : (u.replies t e ch).length ≤ 2 := by
  have : ((u.took t e ch).skips t).length ≤ 1 := by
    unfold Sight.skips
    split
    · split <;> simp
    · simp
    · simp
  unfold Sight.replies
  rw [List.length_append]
  split <;> simp <;> omega

/-- All open runs are on requests with at most `k` attempts. -/
def Brief (k : ℕ) (m : G.Mem ρ) : Prop := ∀ i b u, some (b, u) ∈ m.runs i → u.req.attempts.length ≤ k
theorem Brief.runs {m : G.Mem ρ} (h : Brief k m) (i : G.H) {l : List (Option (Bool × G.Sight))}
    (hl : ∀ b u, some (b, u) ∈ l → u.req.attempts.length ≤ k) : Brief k { m with runs := update m.runs i l } := fun j => by
  dsimp only
  by_cases e : j = i
  · rwa [e, update_self]
  · rw [update_of_ne e]; exact h j
theorem Brief.put {m : G.Mem ρ} (h : Brief k m) (i : G.H) (n : ℕ) {x : Option (Bool × G.Sight)}
    (hx : ∀ b u, some (b, u) = x → u.req.attempts.length ≤ k) : Brief k (m.put i n x) :=
  h.runs i fun b u hu => (List.mem_or_eq_of_mem_set hu).elim (h i b u) (hx b u)
theorem Brief.shut {m : G.Mem ρ} (h : Brief k m) (i : G.H) (n : ℕ) : Brief k (m.put i n none) := h.put i n fun _ _ e => nomatch e

variable (o k a) in
/-- The rules cost `a` marked calls on an ask that names no long request, and a message costs `a` for each attempt. -/
structure Cheap (side : G.Side ρ Q R τ) : Prop where
  rules : ∀ y x, long k y = false → (side.rules y x).Calls o a
  macs : ∀ m i u x, (side.macs m i u x).Calls o 0
  admits : ∀ m i u y x, (side.admits m i u y x).Calls o 0
  passes : ∀ m i u y x, (side.passes m i u y x).Calls o 0
  sends : ∀ m i u l x, u.req.attempts.length ≤ k → (side.sends m i u l x).Calls o (k * a)

theorem front_pays {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
    {pk : Online.Key} {side : G.Side ρ Q R τ} (ho : ∀ z, (oracle z).Calls o 0) (hh : ∀ x, (hash x).Calls o w)
    (hs : Cheap o k a side) (x : G.Ask ρ) (hx : ∀ i r pl, x = .start i r pl → r.attempts.length ≤ k) {m : G.Mem ρ} (hm : Brief k m) (s : τ) :
    Pays o ((2 + 2 * k) * w + (2 * a + k * a)) (fun y => Brief k y.2.1) (front up oracle hash pk side (.inr x) (m, s)) := by
  have closes' (i n x) : Pays o a (fun y => Brief k y.2.1) (closes side m i n x) :=
    .map (hs.rules _ _ rfl) fun _ => hm.shut _ _
  have speaks' {m : G.Mem ρ} (hm : Brief k m) (i n) {u : G.Sight} (hu : u.req.attempts.length ≤ k) (l x) :
      Pays o (k * a) (fun y => Brief k y.2.1) (speaks pk side m i n u l x) :=
    .map (hs.sends _ _ _ _ _ hu) fun _ => hm.put _ _ fun _ _ e => by
      split at e
      · cases e; exact hu
      · cases e
  cases x
  case fix => exact .ite (.pure hm) (.pure hm)
  case plain x =>
    refine Pays.mono (a := a) ?_ (by omega)
    cases x
    case closeRun => exact .map (hs.rules _ _ rfl) fun _ => hm.shut _ _
    case restart => exact .map (hs.rules _ _ rfl) fun _ => hm.runs _ fun _ _ e => by simp at e
    all_goals first | exact .map (hs.rules _ _ rfl) fun _ => hm | exact .pure hm
  case offer => exact .ite (.pure hm) (.map (fun _ => trivial) fun _ => hm)
  case go =>
    unfold front; dsimp only
    split
    · exact (Pays.bind (b := 0) (hs.rules _ _ rfl) fun _ => by split <;> exact .pure hm).mono (by omega)
    · exact .pure hm
  case verdict =>
    refine (Pays.bind (b := 0) (hs.rules _ _ rfl) fun _ => ?_).mono (by omega)
    split
    · refine .pure ?_
      dsimp only
      split <;> exact hm
    · exact .pure hm
  case start i r pl =>
    have l := hx i r pl rfl
    refine .ite ((Pays.bind (b := k * a) (hs.rules _ _ (by simpa [long] using l)) fun _ => ?_).mono (by omega)) (.pure hm)
    split
    · refine .free (ho _) fun g => ?_
      have h : Brief k { m with runs := update m.runs i (m.runs i ++ [some (false, m.first r pl g)]) } := hm.runs i fun b u e =>
        (List.mem_append.1 e).elim (hm i b u) fun e => by cases List.mem_singleton.1 e; exact l
      exact .ite (.map ((hs.macs ..).mono (Nat.zero_le _)) fun _ => h) (speaks' h _ _ l _ _)
    · exact .pure hm
  case approved =>
    unfold front; dsimp only
    split
    · rename_i e
      have l := hm _ _ _ (List.mem_of_getElem? e)
      exact .free (hs.admits ..) fun _ => .ite
        ((Pays.bind (hs.rules _ _ rfl) fun _ => speaks' hm _ _ l _ _).mono (by omega)) ((closes' ..).mono (by omega))
    · exact .pure hm
  case reply i n e y =>
    unfold front; dsimp only
    split
    · rename_i u q
      have l := hm _ _ _ (List.mem_of_getElem? q)
      split
      all_goals
        refine .free (by first | trivial | (cases y; exacts [trivial, hs.passes ..])) fun _ => ?_
        refine .ite ((closes' ..).mono (by omega)) (.free (ho _) fun _ => .ite ((closes' ..).mono (by omega)) ?_)
        exact .bind (challenges_calls hh pk l _) fun _ => .bind ((fold_calls (fun _ _ => hs.rules _ _ rfl) _ _).mono
          (Nat.mul_le_mul_right _ (replies_length ..))) fun _ => .ite (.pure (hm.shut _ _)) (speaks' hm _ _ (by exact l) _ _)
    · exact .pure hm

theorem cheap_simulator {C : Finset G.H} {A : Mat} {t : Vec 6 Fq} {ask : Protocol.Ask Γ.N ρ → Prog Q R (Protocol.Answer ρ)}
    (h : ∀ y, long k y = false → (ask y).Calls o a) : Cheap o k a (simulator C A t ask) where
  rules y _ e := (h y e).map
  macs _ _ _ _ _ := trivial
  admits _ _ _ _ _ := trivial
  passes _ _ _ _ _ := trivial
  sends m j u l x hu := by
    have e (v b δ) : long k (.look u.req v b δ : Protocol.Ask Γ.N ρ) = false := by simpa [long] using hu
    refine Prog.Calls.bind (b := 0) (each_below (fun b => ?_) fun b hb => ?_) fun _ _ _ _ _ => trivial
    · unfold shows; dsimp only
      split
      exacts [.ite (h _ rfl) trivial, .ite (h _ (e ..)) trivial, .ite (h _ (e ..)) trivial, trivial]
    · have off : ¬ u.Active b := fun q => absurd (q.1.trans_le (hu.trans hb)) (lt_irrefl _)
      unfold shows; dsimp only
      split
      · rw [if_neg off]; trivial
      · rw [if_neg fun q => off q.1.1]; trivial
      · rw [if_neg fun q => off q.1]; trivial
      · trivial
end ExactSeeds.SlotRuns.Proof
