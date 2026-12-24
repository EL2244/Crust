import Gyre.Engine.Proof.Change
import Gyre.Engine.Proof.Run
/-! # A share is stored only by key generation, and only after its lock -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {S α : Type}

/-- Each opening that is followed by a store meets `ok` on the mark of the lock. -/
def Plan.Safe (ok : Bool → Prop) : Plan S → Bool → Prop
  | .sum _ k, l => ∀ o, (k o).Safe ok l
  | .coin k, l => ∀ r, (k r).Safe ok l
  | .echo k, l => k.Safe ok l
  | .show _ _ k, l => ∀ o, ((∃ rho t s1, k o = .store rho t s1) → ok l) ∧ (k o).Safe ok l
  | .tell _ k, l => k.Safe ok l
  | .lock k, _ => k.Safe ok true
  | .ask k, l => ∀ m, (k m).Safe ok l
  | .store .., _ => _root_.True
  | .stop, _ => _root_.True
theorem Plan.Safe.settle {ok} {c : Plan S} {l : Bool} (h : c.Safe ok l) :
    (match c with | .lock k => (k, true) | c' => (c', false)).1.Safe ok
      (l || (match c with | .lock k => (k, true) | c' => (c', false)).2) := by
  cases c <;> first | (simp only [Bool.or_true]; exact h) | (simp only [Bool.or_false]; exact h)
theorem Plan.Safe.after {ok} {c : Plan S} {l : Bool} (h : c.Safe ok l) (e : Event p) :
    (c.after e).1.Safe ok (l || (c.after e).2) := by
  unfold Plan.after
  refine Plan.Safe.settle ?_
  split
  · exact h _
  · exact h _
  · exact h
  · exact (h _).2
  · exact h
  · exact h _
  · trivial
theorem Plan.Safe.run {ok} {c : Plan S} (h : c.Safe ok false) (V : View p) : (c.run V).1.Safe ok (c.run V).2 := by
  unfold Plan.run
  generalize false = l at h ⊢
  induction V generalizing c l with
  | nil => exact h
  | cons e V ih => exact ih _ (h.after e)

variable [CommRing S] [Algebra Fq S] {ok : Bool → Prop}
theorem safe_bySums {k : α → List (Claim S) → Plan S} {l} (hk : ∀ a cs, (k a cs).Safe ok l) (c : Circ S α) (cs) :
    (bySums k c cs).Safe ok l := by
  induction c generalizing cs with
  | ret a => exact hk _ _
  | ask r c ih => exact fun o => ih _ _
omit [CommRing S] [Algebra Fq S] in
theorem safe_byShows {k : α → Plan S} {l} (hk : ∀ a, (k a).Safe ok l) (hs : (∃ a rho t s1, k a = .store rho t s1) → ok l)
    (c : Circ S α) (note) : (byShows k c note).Safe ok l := by
  induction c generalizing note with
  | ret a => exact hk _
  | ask r c ih =>
    refine fun o => ⟨?_, ih _ _⟩
    rintro ⟨rho, t, s1, h⟩
    dsimp only at h
    rcases hc : c o with a | ⟨r', c'⟩
    · rw [hc] at h; exact hs ⟨a, rho, t, s1, h⟩
    · rw [hc] at h; cases h
omit [CommRing S] [Algebra Fq S] in
theorem safe_byShows' {k : α → Plan S} {l} {c : Circ S α} {note}
    (hk : ∀ a, (k a).Safe ok l ∧ ∀ rho t s, k a ≠ .store rho t s) :
    (byShows k c note).Safe ok l ∧ ∀ rho t s, byShows k c note ≠ .store rho t s := by
  refine ⟨safe_byShows (fun a => (hk a).1) (fun ⟨a, _, _, _, h⟩ => absurd h ((hk a).2 _ _ _)) _ _, ?_⟩
  cases c with
  | ret a => exact (hk a).2
  | ask r c => simp [byShows]
theorem safe_folds {τ : ℕ → S} {k : Plan S} {l} (hk : k.Safe ok true) (i m w X Y Z) : (folds τ k i m w X Y Z).Safe ok l := by
  have last : ∀ i m w X Y Z, (i = 0 ∨ m ≤ 1) → (folds τ k i m w X Y Z).Safe ok l := by
    intro i m w X Y Z h
    rw [folds_last τ k i m h]
    intro o r
    unfold ends
    dsimp only
    split
    · trivial
    · intro o
      unfold lockIf
      split
      · exact ⟨fun ⟨_, _, _, h⟩ => (by cases h), hk⟩
      · exact ⟨fun ⟨_, _, _, h⟩ => (by cases h), trivial⟩
  induction i generalizing m w X Y Z with
  | zero => exact last _ _ _ _ _ _ (.inl rfl)
  | succ i ih =>
    rcases m with _ | _ | m
    · exact last _ _ _ _ _ _ (.inr (by omega))
    · exact last _ _ _ _ _ _ (.inr (by omega))
    · rw [folds_succ]; exact fun o r => ih _ _ _ _ _
theorem safe_check {τ : ℕ → S} {k : Plan S} {l} (hk : k.Safe ok true) (cs) : (check τ cs k).Safe ok l := by
  unfold check
  split
  · trivial
  · exact fun γ => safe_folds hk ..
theorem safe_spend (Γ : Suite) (H pk t) (s1 : Vec 5 S) (w n m rs l) :
    (spend Γ H pk t s1 w n m rs).Safe ok l ∧ ∀ rho t' s, spend Γ H pk t s1 w n m rs ≠ .store rho t' s := by
  induction n generalizing m rs with
  | zero => unfold spend; exact ⟨trivial, by simp⟩
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · cases m <;> exact ⟨trivial, by simp [spend]⟩
    rcases m with _ | m
    · unfold spend; exact ⟨fun m => (ih _ _).1, by simp⟩
    · unfold spend
      refine safe_byShows' fun left => ?_
      split
      · exact ⟨(ih _ _).1, by simp⟩
      · exact ih _ _
theorem safe_keygen (E) (τ : ℕ → S) : (keygen E τ).Safe (· = true) false := by
  refine safe_bySums (fun a cs => safe_check ?_ _) _ _
  cases a with
  | none => trivial
  | some k => exact safe_byShows (ok := (· = true)) (l := true) (fun _ => by trivial) (fun _ => rfl) _ _
theorem safe_sign (Γ : Suite) (H a t) (s1 : Vec 5 S) (w B τ) : (sign Γ H a t s1 w B τ).Safe (fun _ => False) false :=
  safe_bySums (fun _ _ => safe_check (safe_spend ..).1 _) _ _

/-- A member stores only in key generation, after its lock. -/
theorem store_locked (Γ : Suite) (H E) (ω : Coins p) (s : State p) (sid j V) {v note k o rho t s1}
    (h : (node Γ H E ω s sid j V).1 = .show v note k) (hs : k o = .store rho t s1) :
    sid.1 = .keygen ∧ (node Γ H E ω s sid j V).2 = true := by
  unfold node at h ⊢
  split at h
  · rename_i D hd V
    rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩
    · refine ⟨rfl, ?_⟩
      have : (program Γ H E (size (.keygen, M) D) 0 (tape D fun i => pointsOf ω M hd i j) (.keygen : Task p)).Safe (· = true) false := by
        unfold program; dsimp only; split
        · exact safe_keygen (S := Fq) _ _
        · trivial
      have := this.run V
      dsimp only at h
      rw [h] at this
      exact (this o).1 ⟨_, _, _, hs⟩
    · have : (program Γ H E (size (.sign name w B, M) D) ((s.stored j name).getD 0) (tape D fun i => pointsOf ω M hd i j)
          (.sign name w B : Task p)).Safe (fun _ => False) false := by
        unfold program; dsimp only; split
        · exact safe_sign (S := Fq) _ _ _ _ _ _ _ _
        · trivial
      have := this.run V
      dsimp only at h
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
end Gyre.Engine
