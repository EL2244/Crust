import Gyre.Band.Engine.Statement
import Gyre.Party.Statement.Claim
/-! # Counters in Gyre's programs

The sets of a batch, the folds of the check, circuits side by side and the count of frames are recursions on a counter. At the
values that the statements give, no counter ends its loop early. -/
noncomputable section
namespace Gyre.Counters
open Common Gyre.Circuit Gyre.Engine Classical
variable {S α β : Type} [CommRing S] [Algebra Fq S]

/-- Each counter of twice the number of attempts or more gives the same program of sets. -/
theorem spend_same (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w : ℕ) :
    ∀ (n n' : ℕ) (m : Option Bytes) (rs : List (Γ.Ready S)),
      2 * rs.length ≤ n + (if m.isSome then 1 else 0) → 2 * rs.length ≤ n' + (if m.isSome then 1 else 0) →
      spend Γ H pk t s1 w n m rs = spend Γ H pk t s1 w n' m rs := by
  intro n
  induction n with
  | zero =>
    intro n' m rs h _
    obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero (by split at h <;> omega)
    cases n' <;> cases m <;> rfl
  | succ n ih =>
    intro n' m rs h h'
    cases rs with
    | nil => cases n' <;> cases m <;> rfl
    | cons r rs =>
      cases n' with
      | zero => exfalso; simp only [List.length_cons] at h'; split at h' <;> omega
      | succ n' =>
        have l : ((r :: rs).drop (w + 1)).length ≤ rs.length := by simp
        cases m with
        | none =>
          simp only [spend]
          congr 1; funext m; congr 1
          exact ih _ _ _ (by simp at h ⊢; omega) (by simp at h' ⊢; omega)
        | some m =>
          simp only [spend]
          simp only [Option.isSome_some, if_true, List.length_cons] at h h'
          rw [ih n' none _ (by simp only [Option.isSome_none]; simp at l ⊢; omega) (by simp only [Option.isSome_none]; simp at l ⊢; omega),
            ih n' (some m) _ (by simp at l ⊢; omega) (by simp at l ⊢; omega)]

/-- The folds of the check, with any program `other` where the count ends while two or more terms are left. -/
def foldsOr (other : Plan S) (τ : ℕ → S) (k : Plan S) : ℕ → ℕ → (ℕ → Ext Fq) → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan S
  | i + 1, m + 2, w, X, Y, Z => fold 16 ((m + 17) / 16) w (fun u => .read τ (16 * (30 * (5 - i) + u))) X Y Z
      fun _ => foldsOr other τ k i ((m + 17) / 16) fun _ => .of 1
  | 0, _ + 2, _, _, _, _ => other
  | i, m, w, X, Y, Z => folds τ k i m w X Y Z
/-- On at most `16^i` terms, `i` folds never reach that place. -/
theorem folds_same (other : Plan S) (τ : ℕ → S) (k : Plan S) : ∀ i m w X Y Z, m ≤ 16 ^ i →
    folds τ k i m w X Y Z = foldsOr other τ k i m w X Y Z
  | 0, 0, _, _, _, _, _ | 0, 1, _, _, _, _, _ | _ + 1, 0, _, _, _, _, _ | _ + 1, 1, _, _, _, _, _ => rfl
  | 0, _ + 2, _, _, _, _, h => by simp at h
  | i + 1, m + 2, w, X, Y, Z, h => by
    rw [folds, foldsOr]
    congr 1; funext _ X Y Z
    exact folds_same other τ k i _ _ X Y Z (by rw [pow_succ] at h; omega)

/-- At most `d` rounds, whatever values are opened. -/
def Within : Circ S α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ k, d => 0 < d ∧ ∀ o, Within (k o) (d - 1)
omit [CommRing S] [Algebra Fq S] in
theorem Within.mono {c : Circ S α} {d d'} (h : Within c d) (l : d ≤ d') : Within c d' := by
  induction c generalizing d d' with
  | ret => trivial
  | ask _ k ih => exact ⟨by have := h.1; omega, fun o => ih o (h.2 o) (by omega)⟩
omit [CommRing S] [Algebra Fq S] in
theorem Within.bind {c : Circ S α} {f : α → Circ S β} {d d'} (h : Within c d) (hf : ∀ a, Within (f a) d') :
    Within (c >>= f) (d + d') := by
  induction c generalizing d with
  | ret a => exact (hf a).mono (by omega)
  | ask _ k ih => exact ⟨by have := h.1; omega, fun o => (ih o (h.2 o)).mono (by have := h.1; omega)⟩
omit [Algebra Fq S] in
theorem within_opens (a b : ℕ) (g v) : Within (opens (S := S) a g b v) 1 := ⟨by omega, fun _ => trivial⟩
theorem within_products (l g₀ a xy b v) : Within (products (S := S) l g₀ a xy b v) 1 := ⟨by omega, fun _ => trivial⟩
omit [Algebra Fq S] in
theorem within_step {γ : Type} (a g) {x : (ℕ → Fq) → Option α} {k : (ℕ → Fq) → α → Circ S (Option γ)} {d}
    (h : ∀ o y, Within (k o y) d) : Within (opens a g >>= fun o => orVoid (x o) (k o)) (1 + d) :=
  (within_opens _ _ _ _).bind fun o => by cases x o; exacts [trivial, h _ _]
theorem within_rounding (l x u b) : Within (rounding (S := S) l x u b) 7 := by
  unfold rounding
  refine (within_products _ _ _ _ _ _).bind (d' := 6) fun ⟨_, _⟩ => ?_
  refine (within_products _ _ _ _ _ _).bind (d' := 5) fun ⟨_, _⟩ => ?_
  refine (within_products _ _ _ _ _ _).bind (d' := 4) fun ⟨_, _⟩ => ?_
  refine (within_products _ _ _ _ _ _).bind (d' := 3) fun ⟨_, _⟩ => ?_
  refine (within_products _ _ _ _ _ _).bind (d' := 2) fun ⟨_, _⟩ => ?_
  refine (within_products _ _ _ _ _ _).bind (d' := 1) fun ⟨_, _⟩ => ?_
  exact (within_products _ _ _ _ _ _).bind (d' := 0) fun ⟨_, _⟩ => trivial
/-- Both preparations take at most their suite's rounds, whatever values are opened. -/
theorem within_gyre (A τ) : Within (gyre.prepare (S := S) A τ) gyre.rounds := by
  show Within (prepare A τ) 10
  unfold prepare
  dsimp only
  refine within_step (d := 9) _ _ fun _ _ => ?_
  refine within_step (d := 8) _ _ fun _ _ => ?_
  refine within_step (d := 7) _ _ fun _ _ => ?_
  exact (within_rounding _ _ _ _).bind (d' := 0) fun _ => trivial
theorem within_band (A τ) : Within (Gyre.Band.Engine.band.prepare (S := S) A τ) Gyre.Band.Engine.band.rounds := by
  show Within (Gyre.Band.Circuit.prepare A τ) 10
  unfold Gyre.Band.Circuit.prepare
  dsimp only
  refine within_step (d := 9) _ _ fun _ _ => ?_
  refine (within_opens _ _ _ _).bind (d' := 8) fun _ => ?_
  refine within_step (d := 7) _ _ fun _ _ => ?_
  exact (within_rounding _ _ _ _).bind (d' := 0) fun _ => trivial
omit [Algebra Fq S] in
/-- For circuits of at most `n` rounds that run side by side, each count of `n` rounds or more gives the same program. -/
theorem together_same (g : Bool) : ∀ (n n' : ℕ) (cs : List (Circ S α)), (∀ c ∈ cs, Within c n) → n ≤ n' →
    together g n cs = together g n' cs := by
  intro n
  induction n with
  | zero =>
    intro n' cs h _
    cases n' with
    | zero => rfl
    | succ n' =>
      rw [together, together, if_pos]
      intro c hc
      cases c with
      | ret => rfl
      | ask => exact absurd (h _ hc).1 (by omega)
  | succ n ih =>
    intro n' cs h l
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [together, together]
    split
    · rfl
    · congr 1; funext o
      refine ih _ _ (fun c hc => ?_) (by omega)
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hc
      have := h _ (List.getElem_mem hi)
      generalize cs[i] = x at this ⊢
      cases x with
      | ret => trivial
      | ask => exact this.2 _

omit [CommRing S] [Algebra Fq S] in
/-- What is left of circuits side by side has one entry for each circuit, so programs that agree on such lists agree after them. -/
theorem bySums_together [CommRing S] [Algebra Fq S] (g : Bool) (B : ℕ) (k k' : List (Circ S α) → List (Claim S) → Plan S)
    (h : ∀ left, left.length = B → k left = k' left) :
    ∀ (n : ℕ) (cs : List (Circ S α)) cl, cs.length = B → bySums k (together g n cs) cl = bySums k' (together g n cs) cl := by
  intro n
  induction n with
  | zero => intro cs cl e; simp only [together, bySums, h cs e]
  | succ n ih =>
    intro cs cl e
    rw [together]
    split
    · simp only [bySums, h cs e]
    · simp only [bySums]
      congr 1; funext o
      exact ih _ _ (by rw [List.length_mapIdx, e])
/-- **Signing.** With any larger count of rounds and of steps, the program of a batch is the same. -/
theorem sign_same (Γ : Suite) (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (w B : ℕ) (τ : ℕ → S)
    (hΓ : ∀ σ, Within (Γ.prepare (S := S) a.2 σ) Γ.rounds) (r n : ℕ) (hr : Γ.rounds ≤ r) (hn : 2 * B ≤ n) :
    sign Γ H a t s1 w B τ = bySums (fun left cs => check τ cs <| spend Γ H (.of a t) t s1 w n none
        (left.filterMap fun | .ret r => r | _ => none))
      (together true r ((List.range B).map fun b => Γ.prepare a.2 fun i => τ (2944 + Γ.len * b + i))) [] := by
  rw [← together_same true Γ.rounds r _ (fun c hc => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc; exact hΓ _) hr]
  refine bySums_together true B _ _ (fun left e => ?_) _ _ _ (by simp)
  funext cs
  have l (f : Circ S (Option (Γ.Ready S)) → Option (Γ.Ready S)) (m : ℕ) (hm : 2 * B ≤ m) :
      2 * (left.filterMap f).length ≤ m + (if (none : Option Bytes).isSome then 1 else 0) := by
    have := (List.length_filterMap_le f left).trans e.le
    omega
  exact congrArg (check τ cs) (spend_same Γ H _ t s1 w _ _ none _ (l _ _ le_rfl) (l _ _ hn))
/-- **The check.** At its count of six, the folds never end on two or more terms. -/
theorem check_same (other : Plan S) (τ : ℕ → S) (cs : List (Claim S)) (k : Plan S) :
    check τ cs k = if 16 ^ 6 < cs.length then .stop else .coin fun γ =>
      foldsOr other τ k 6 cs.length γ.pow (fun s => (γ.pow (16 * (s / 16))).act (.of (cs.getD s 0).1)) (fun s => .of (cs.getD s 0).2.1)
        (∑ s ∈ Finset.range cs.length, (γ.pow s).act (.of (cs.getD s 0).2.2)) := by
  unfold check
  split
  · rfl
  · congr 1; funext γ; exact folds_same other τ k 6 _ _ _ _ _ (by omega)

open Gyre.Party Gyre.Party.Bridge in
/-- Each counter of the length in bytes or more counts the same frames. -/
theorem parsed_same : ∀ (n n' : ℕ) (b : Bytes), b.length ≤ n → b.length ≤ n' → parsed n b = parsed n' b := by
  intro n
  induction n with
  | zero => intro n' b h _; obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega); cases n' <;> rfl
  | succ n ih =>
    intro n' b h h'
    cases b with
    | nil => cases n' <;> rfl
    | cons a t =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by simp at h'; omega⟩
      simp only [parsed]
      split
      · rfl
      · rw [ih n' _ (by simp at h ⊢; omega) (by simp at h' ⊢; omega)]
end Gyre.Counters
