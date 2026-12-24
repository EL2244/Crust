import NunatakCores.Wire.Statement
import NunatakCores.Wire.Proof.Tools
import NunatakCores.Proof.Reader.Top
/-! # Pads go: a message is uniform, or completes the sum of the terms -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ}

variable (p Γ) in
abbrev Base := Book p Γ × Seen p × Vault p
variable (p R) in
/-- Who has sent, the sum of the messages less their terms, and the entries that were kept. -/
structure Gaps where
  who : Label p → Finset Γ.Party := fun _ => ∅
  gap : (l : Label p) → l.Msg R := 0
  kept : Kept R := 0
def Gaps.send (W : Gaps p R) (H : Finset Γ.Party) (j : Γ.Party) (l : Label p) (t : l.Msg R) : PMF (Option (Message p R) × Gaps p R) :=
  if j ∈ H \ W.who l then (unif (l.Msg R)).map fun u =>
    let y := if H.erase j ⊆ W.who l then t - W.gap l else u
    (some ⟨l, l.shown j y⟩, ⟨update W.who l (insert j (W.who l)), update W.gap l (W.gap l + y - t), l.keep j W.kept y⟩)
  else .pure (none, W)

section Moves
variable {Λ : Type} (send : Λ → Finset Γ.Party → Γ.Party → (l : Label p) → l.Msg R → PMF (Option (Message p R) × Λ)) (kept : Λ → Kept R)
variable (C' : Finset Γ.Party) (Q : ℕ) (g : Bytes → Out) (key : Key) (k : Γ.Party → R.Keys)
/-- The values of an attempt. -/
def values (θ : Γ.Party → Tag R) (s : Base p Γ) (a : Name) : Shared R :=
  shared key.2 k θ (bitsOf p (roundOf s.1 a).J ((s.2.2.draw s.2.1 a).top (s.2.1.tries a).setting (roundOf s.1 a))) (s.2.2.draw s.2.1 a)
def postOn (N : Named R) (s : Base p Γ) (W : Λ) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Λ) :=
  s.1.requests[l.attempt.1]?.elim (.pure (none, W)) fun r =>
    send W (Γ.honest r.crew) j l (term C' r.crew j N (values key k N.theta s l.attempt) l)
/-- A call under the key. -/
def base (x : Call p Γ) (s : Base p Γ) : PMF (x.Reply × Base p Γ) := fixed (V := fun _ => Out) g (whole Q key x s)
def ended (B : Book p Γ) (a : Name) (j : Γ.Party) : Book p Γ := { B.close j a with sent := update B.sent a (insert j (B.sent a)) }
def finishOn (n i : ℕ) (j : Γ.Party) (ψ : Vec 5 Fq) (N : Named R) (s : Base p Γ) (W : Λ) :
    PMF ((Option (Option (Vec 5 ℤ)) × Option (Message p R)) × Base p Γ × Λ) := match waits s.1 (n, i) j with
  | some v => if N.reply + kept W (n, i) v j = R.tag (k j) (told s.1 (n, i) v.top v.low ψ) then
      if Passes p ψ then (postOn send C' key k N (ended s.1 (n, i) j, s.2) W j (.release (n, i) v ψ)).map
        fun o => ((some none, o.1), (ended s.1 (n, i) j, s.2), o.2)
      else .pure ((some none, none), (s.1.close j (n, i), s.2), W)
    else .pure ((none, none), s, W)
  | none => .pure ((none, none), s, W)
def otherOn (x : Call p Γ) (N : Named R) (s : Base p Γ) (W : Λ) : PMF ((x.Reply × Option (Message p R)) × Base p Γ × Λ) :=
  (base Q g key x s).bind fun o => ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => postOn send C' key k N o.2 W z.1 z.2).map
    fun m => ((o.1, m.1), o.2, m.2)
/-- A move under a fixed function for the hash, on any form of the links. -/
def moveOn : (x : Bytes ⊕ Move p R) → Base p Γ × Λ → PMF (Two (fun _ => Out) Move.Reply x × Base p Γ × Λ)
  | .inl x, s => .pure (g x, s)
  | .inr (.act n (.finish i j ψ), N), s => finishOn send kept C' key k n i j ψ N s.1 s.2
  | .inr (x, N), s => otherOn send C' Q g key k x N s.1 s.2
end Moves

/-- The host that also shows the book. -/
def shown {σ : Type} (book : σ → Book p Γ) (h : (x : Bytes ⊕ Move p R) → σ → PMF (Two (fun _ => Out) Move.Reply x × σ)) :
    (x : Bytes ⊕ Move p R) → σ → PMF (Two (fun _ => Out) Move.Shows x × σ)
  | .inl x, s => h (.inl x) s
  | .inr x, s => (h (.inr x) s).map fun o => ((o.1, book o.2), o.2)

/-- The host that also keeps the tag keys of corrupt signers. -/
def banded {σ : Type} (book : σ → Book p Γ) (h : (Γ.Party → R.Keys) → (x : Bytes ⊕ Move p R) → σ → PMF (Two (fun _ => Out) Move.Shows x × σ)) :
    (x : Bytes ⊕ Move p R) → σ × (Γ.Party → R.Keys) → PMF (Two (fun _ => Out) Move.Shows x × σ × (Γ.Party → R.Keys))
  | x, s => (h s.2 x s.1).map fun o => (o.1, o.2, x.elim (fun _ => s.2) (named (book s.1) s.2))

/-- Each call is the last act of a signer, or another call. -/
def Finishes : Call p Γ → Prop | .act _ (.finish ..) => True | _ => False
theorem call_cases (x : Call p Γ) : (∃ n i j ψ, x = .act n (.finish i j ψ)) ∨ ¬ Finishes x := by
  cases x with
  | act n y => cases y <;> first | exact .inr id | exact .inl ⟨_, _, _, _, rfl⟩
  | _ => exact .inr id
variable {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {k : Γ.Party → R.Keys}
theorem moveOn_other {Λ : Type} {send} {kept : Λ → Kept R} {x : Call p Γ} (h : ¬ Finishes x) (N s) :
    moveOn send kept C' Q g key k (.inr (x, N)) s = otherOn send C' Q g key k x N s.1 s.2 := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (h trivial).elim
  | _ => rfl
theorem fixed_move (x : Move p R) (s : State p R) :
    fixed (V := fun _ => Out) g (move C' Q key k x s) = moveOn Links.send Links.kept C' Q g key k (.inr x) s := by
  obtain ⟨x, N⟩ := x; obtain ⟨⟨B, s⟩, W⟩ := s
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
  · simp only [move, moveOn, finishOn]
    cases waits B (n, i) j with
    | none => rfl
    | some v => simp only []; split_ifs; exacts [(fixed_fmap g _ _).trans (by rw [fixed_draw]; rfl), rfl, rfl]
  · rw [moveOn_other h]
    have : move C' Q key k (x, N) ((B, s), W) = whole Q key x (B, s) >>= fun o => (fun m => ((o.1, m.1), o.2, m.2)) <$>
        sample ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => post C' key k N (o.2, W) z.1 z.2) := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (h trivial).elim
      | _ => rfl
    rw [this, fixed_seq]
    simp only [fixed_fmap, fixed_draw]; rfl

/-! ## Requests stay -/
set_option maxRecDepth 8000 in
theorem requests_step (x : Call p Γ) (B : Book p Γ) : Leaves (fun o => ∀ n r, B.At n r → o.2.At n r) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split <;> assumption
  have r : ∀ n r, B.At n r → B.At n r := fun _ _ => id
  cases x with
  | key => exact fun _ => r
  | propose r₀ => exact fun n r e => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
  | restart j => exact r
  | drop => simp only [Book.step]; split <;> exact r
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | close => exact r
      | join | fail | pass | spoil | round => exact ite r r
      | nonce | block | enter | showNonce | showBlock | showAttempt => exact ite (fun o => by cases o <;> exact r) r
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => r, r]
      | tell => simp only [Book.act]; split; exacts [ite (by show ∀ n r, _ → Book.At _ n r; split_ifs <;> exact r) r, r]
      | top => simp only [Book.act]; split; exacts [ite (fun o => by cases o <;> exact r) r, r]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [ite (ite (fun o => by cases o <;> exact r) r) r, r]
      | finish => simp only [Book.act]; split; exacts [ite (ite (ite (fun o => by cases o <;> exact r) r) r) r, r]
    · exact r
theorem mem_base {x : Call p Γ} {s : Base p Γ} {o} (h : o ∈ (base Q g key x s).support) :
    ((o.1, o.2.1), o.2.2) ∈ (fixed (V := fun _ => Out) g ((Book.step Q x s.1).serve (keeper key) s.2)).support := by
  rw [base, whole, fixed_fmap] at h
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact hr
theorem base_requests {x : Call p Γ} {s : Base p Γ} {o} (h : o ∈ (base Q g key x s).support) (n r) : s.1.At n r → o.2.1.At n r :=
  leaves_fixed (leaves_serve (requests_step x s.1) _ _) _ _ (mem_base h) n r

/-! ## The step -/
/-- The honest signers under a label. -/
def crowd (B : Book p Γ) (l : Label p) : Finset Γ.Party := B.requests[l.attempt.1]?.elim ∅ fun r => Γ.honest r.crew
theorem crowd_at {B : Book p Γ} {l : Label p} {r} (h : B.At l.attempt.1 r) : crowd B l = Γ.honest r.crew := by
  rw [crowd, show B.requests[l.attempt.1]? = some r from h]; rfl
theorem crowd_stays {B B' : Book p Γ} (h : ∀ n r, B.At n r → B'.At n r) {l : Label p} {i} (hi : i ∈ crowd B l) : crowd B' l = crowd B l := by
  rcases e : B.requests[l.attempt.1]? with _ | r
  · simp [crowd, e] at hi
  · rw [crowd_at e, crowd_at (h _ _ e)]
/-- The gap is the sum of the pads toward those who have not sent. -/
def Open (B : Label p → Finset Γ.Party) (W : Links p R) (G : Gaps p R) : Prop := W.who = G.who ∧ W.kept = G.kept ∧
  ∀ l, W.who l ⊆ B l ∧ G.gap l = ∑ i ∈ W.who l, ∑ m ∈ B l \ W.who l, W.pads l i m
theorem Open.stays {B B' : Label p → Finset Γ.Party} {W : Links p R} {G} (o : Open B W G) (h : ∀ l i, i ∈ B l → B' l = B l) : Open B' W G := by
  refine ⟨o.1, o.2.1, fun l => ?_⟩
  rcases (W.who l).eq_empty_or_nonempty with e | ⟨i, hi⟩
  · have := (o.2.2 l).2; rw [e] at this ⊢; exact ⟨empty_subset _, this⟩
  · rw [h l i ((o.2.2 l).1 hi)]; exact o.2.2 l

theorem Open.send {B : Label p → Finset Γ.Party} {W : Links p R} {G} (o : Open B W G) (j : Γ.Party) (l : Label p) (t : l.Msg R) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Open B r.2 r'.2) 1 0 (W.send (B l) j l t) (G.send (B l) j l t) := by
  obtain ⟨who, pads, kept⟩ := W; obtain ⟨_, gap, _⟩ := G
  obtain ⟨rfl, rfl, o⟩ := o
  simp only [Links.send, Gaps.send] at o ⊢
  set H := B l with hH
  split_ifs with hj last
  rotate_left 2
  · exact .pure ⟨rfl, rfl, rfl, o⟩
  all_goals
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    obtain ⟨sub, eq⟩ := o l
    have split (u : Γ.Party → l.Msg R) : ∑ i ∈ H.erase j, (if i ∈ who l then -pads l i j else u i) =
        -∑ i ∈ who l, pads l i j + ∑ i ∈ (H \ who l).erase j, u i := by
      rw [sum_ite, ← sum_neg_distrib]
      congr 1 <;> refine sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl <;> simp only [mem_filter, mem_erase, mem_sdiff]
      exacts [⟨And.right, fun h => ⟨⟨fun e => h2 (e ▸ h), sub h⟩, h⟩⟩, by tauto]
    have next (u : Γ.Party → l.Msg R) (y) (hy : y = t + ∑ i ∈ H.erase j, (if i ∈ who l then -pads l i j else u i)) :
        Open B ⟨update who l (insert j (who l)), update pads l (update (pads l) j u), l.keep j kept y⟩
          ⟨update who l (insert j (who l)), update gap l (gap l + y - t), l.keep j kept y⟩ := by
      refine ⟨rfl, rfl, fun l' => ?_⟩
      by_cases e : l' = l
      · subst e
        simp only [update_self]
        refine ⟨insert_subset h1 sub, ?_⟩
        have old (S : Finset Γ.Party) : ∑ i ∈ who l', ∑ m ∈ S, update (pads l') j u i m = ∑ i ∈ who l', ∑ m ∈ S, pads l' i m :=
          sum_congr rfl fun i hi => by rw [update_of_ne (a := i) (a' := j) fun e => h2 (e ▸ hi)]
        rw [sum_insert h2, update_self, old, hy, split, eq,
          ← hH, sdiff_insert, sum_congr rfl fun i _ => (add_sum_erase _ (pads l' i) hj).symm, sum_add_distrib]
        abel
      · simp only [update_of_ne e]; exact o l'
  · have none : (H \ who l).erase j = ∅ := eq_empty_of_forall_notMem fun i hi => by
      simp only [mem_erase, mem_sdiff] at hi; exact hi.2.2 (last (mem_erase.2 ⟨hi.1, hi.2.1⟩))
    have one : H \ who l = {j} := by rw [← insert_erase hj, none]; rfl
    have val (u : Γ.Party → l.Msg R) : t + ∑ i ∈ H.erase j, (if i ∈ who l then -pads l i j else u i) = t - gap l := by
      rw [split, none, eq, ← hH, one]; simp [sub_eq_add_neg]
    intro F F' _ hF
    rw [mean_map, mean_map, mean_const, one_mul, add_zero]
    exact mean_le _ fun u _ => hF _ _ ⟨by rw [val], by rw [← val u]; exact next u _ rfl⟩
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 last
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, ← mean_sum_pads (t - ∑ i ∈ who l, pads l i j) (S := (H \ who l).erase j) (i := i)
      (by simp only [mem_erase, mem_sdiff] at hi ⊢; exact ⟨hi.1, hi.2, hi'⟩)]
    refine mean_mono _ fun u _ => ?_
    have val : t - ∑ i ∈ who l, pads l i j + ∑ i ∈ (H \ who l).erase j, u i =
        t + ∑ i ∈ H.erase j, (if i ∈ who l then -pads l i j else u i) := by rw [split]; abel
    rw [val]; exact hF _ _ ⟨rfl, next u _ rfl⟩

theorem Open.post {s : Base p Γ} {W : Links p R} {G} (o : Open (crowd s.1) W G) (N j) (l : Label p) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Open (crowd s.1) r.2 r'.2) 1 0 (postOn Links.send C' key k N s W j l) (postOn Gaps.send C' key k N s G j l) := by
  unfold postOn
  rcases e : s.1.requests[l.attempt.1]? with _ | r
  · exact .pure ⟨rfl, o⟩
  · simp only [Option.elim, ← crowd_at e]; exact o.send j l _

theorem pads_step (x) (s : Base p Γ × Links p R) (t : Base p Γ × Gaps p R) (h : s.1 = t.1 ∧ Open (crowd s.1.1) s.2 t.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Open (crowd r.2.1.1) r.2.2 r'.2.2) 1 0
      (moveOn Links.send Links.kept C' Q g key k x s) (moveOn Gaps.send Gaps.kept C' Q g key k x t) := by
  obtain ⟨s, W⟩ := s; obtain ⟨_, G⟩ := t; obtain ⟨rfl, o⟩ := h
  rcases x with x | ⟨x, N⟩
  · exact .pure ⟨rfl, rfl, o⟩
  rcases call_cases x with ⟨n, i, j, ψ, rfl⟩ | h
  · simp only [moveOn, finishOn, show W.kept = G.kept from o.2.1]
    cases waits s.1 (n, i) j with
    | none => exact .pure ⟨rfl, rfl, o⟩
    | some v =>
      simp only []; split_ifs
      · exact .map ((Open.post (s := (ended s.1 (n, i) j, s.2)) o N j _).mono (fun r r' e => ⟨by rw [e.1], rfl, e.2⟩) le_rfl le_rfl)
      all_goals exact .pure ⟨rfl, rfl, o⟩
  · rw [moveOn_other h, moveOn_other h]
    intro F F' h1 hF
    simp only [otherOn, mean_bind, one_mul, add_zero]
    refine mean_mono _ fun b hb => ?_
    have o' : Open (crowd b.2.1) W G := o.stays fun _ _ => crowd_stays (base_requests hb)
    rcases sends b.2.1 x b.1 with _ | z
    · simp only [Option.elim, PMF.pure_map, mean_pure]; exact hF _ _ ⟨rfl, rfl, o'⟩
    · simpa only [one_mul, add_zero, Option.elim] using Coupled.map ((o'.post N z.1 z.2).mono
        (fun r r' e => ⟨by rw [e.1], rfl, e.2⟩) le_rfl le_rfl) F F' h1 hF
end NunatakCores.Wire
