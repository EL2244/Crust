import Refine.MoulinMajorityFull.Proof.ClaimSourcedBase
import Refine.MoulinMajorityFull.Proof.ClaimSourcedServe
import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
import MoulinMajority.Witness.OnBytes.MachTableSpot
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {Q : Type} {R : Q → Type} {α β : Type}

theorem popFeed_bind {T : Type} [Fintype T] [Nonempty T] (p : Prog Q R α) (f : α → Prog Q R β) :
    ∀ l : List T, popFeed T (p.bind f) l = (popFeed T p l).bind fun r => popFeed T (f r.1) r.2 := by
  induction p with
  | ret a => intro l; rfl
  | ask x k ih => intro l; exact congrArg (Prog.ask x) (funext fun r => ih r l)
  | @draw γ d k ih =>
    intro l
    by_cases h : ∃ _ : γ = T, HEq d (PMF.uniformOfFintype T)
    · cases l with
      | nil => rw [Prog.bind, popFeed_empty h, popFeed_empty h]; exact congrArg (Prog.draw d) (funext fun b => ih b [])
      | cons a l => rw [Prog.bind, popFeed_pop h, popFeed_pop h]; exact ih _ l
    · rw [Prog.bind, popFeed_plain h, popFeed_plain h]; exact congrArg (Prog.draw d) (funext fun b => ih b l)
theorem popFeed_map {T : Type} [Fintype T] [Nonempty T] (p : Prog Q R α) (f : α → β) (l : List T) :
    popFeed T (f <$> p) l = (fun r => (f r.1, r.2)) <$> popFeed T p l :=
  (popFeed_bind p _ l).trans rfl

def cS : KemCall G ⊕ Fun → Bool | .inr f => isSource (.inr f) | .inl _ => false
def bS (S : List Point) : KemCall G ⊕ Fun → Bool | .inr f => isSource (.inr f) && !decide ((.inr f : Point) ∈ S) | .inl _ => false
def srcOf (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) : List Point :=
  (List.finRange 3).flatMap fun i => H.flatMap fun hc => (List.range 3).map fun j => srcPt (u i) (hc.1, hc.2 + j)
def Isafe (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (s : Safe G × List Sixty) : Prop :=
  ∃ j ≤ 3, s.2 = (List.ofFn u).drop j ∧ ∃ hc ∈ H, ∃ i ≤ j, s.1.hedge = (hc.1, hc.2 + i)
def SecOk (H : List (Bytes × ℕ)) (x : SecretCall G) : Prop := (∀ f, x = .ask f → isSource (.inr f) = false) ∧ ∀ y n, x = .hedge y n → (y, n) ∈ H

theorem good_unmarked {S : List Point} {q : KemCall G ⊕ Fun} (hq : cS q = false) {k : _ → Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) α}
    {n : ℕ} {P : α → ℕ → Prop} (h : ∀ r, GoodThen cS (bS S) (k r) n P) : GoodThen cS (bS S) (Prog.ask q k) n P := by
  refine .inr ⟨?_, fun r => by simpa [hq] using h r⟩
  rcases q with q | f
  · rfl
  · simp only [cS] at hq; simp [bS, hq]

theorem source_eq (s : Safe G) : s.source true = Prog.draw (PMF.uniformOfFintype Sixty) fun v =>
    Prog.ask (Sum.inr (Fun.g (label "source") (encode [List.ofFn v, s.hedge.1, le 8 s.hedge.2]))) fun w =>
      Prog.ret { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w, pos := 0 } := rfl
theorem hT : ∃ _ : Sixty = Sixty, HEq (PMF.uniformOfFintype Sixty) (PMF.uniformOfFintype Sixty) := ⟨rfl, HEq.rfl⟩
theorem srcPt_mem (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (j : Fin 3) (hc : Bytes × ℕ) (hcH : hc ∈ H) (i : ℕ) (hi : i < 3) :
    srcPt (u j) (hc.1, hc.2 + i) ∈ srcOf u H := by
  simp only [srcOf, List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_range, true_and]
  exact ⟨j, hc, hcH, i, hi, rfl⟩
theorem drop_ofFn_cons {u : Fin 3 → Sixty} {j : ℕ} {a : Sixty} {l : List Sixty} (h : a :: l = (List.ofFn u).drop j) :
    ∃ hj : j < 3, a = u ⟨j, hj⟩ ∧ l = (List.ofFn u).drop (j + 1) := by
  have hj : j < 3 := by
    by_contra hj
    have : (List.ofFn u).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this] at h; cases h
  refine ⟨hj, ?_, ?_⟩
  · have := congrArg (·.head?) h
    simp only [List.head?_cons, List.head?_drop] at this
    rw [List.getElem?_ofFn] at this
    simpa [hj] using this
  · have := congrArg List.tail h
    simpa [List.tail_drop] using this
theorem source_good (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (s : Safe G) (l : List Sixty)
    (hI : Isafe u H (s, l)) :
    GoodThen cS (bS (srcOf u H)) (popFeed Sixty (s.source true) l) l.length fun r m => Isafe u H r ∧ r.2.length = m := by
  obtain ⟨j, hj, hl, hc, hcH, i, hi, hh⟩ := hI
  simp only at hl hh
  rw [source_eq]
  cases l with
  | nil =>
    rw [popFeed_empty hT]
    exact fun v _ => .inl ⟨by simp [cS, isSource], rfl⟩
  | cons a l' =>
    rw [popFeed_pop hT]
    simp only [cast_eq]
    obtain ⟨hj3, ha, hl'⟩ := drop_ofFn_cons hl
    refine .inr ⟨?_, fun w => ?_⟩
    · have hm : (Sum.inr (Fun.g (label "source") (encode [List.ofFn a, s.hedge.1, le 8 s.hedge.2])) : Point) ∈ srcOf u H := by
        rw [hh, ha]; exact srcPt_mem u H ⟨j, hj3⟩ hc hcH i (by omega)
      simp only [bS, decide_eq_true hm, Bool.not_true, Bool.and_false]
    · refine ⟨⟨j + 1, by omega, hl', hc, hcH, i + 1, by omega, by simp [hh]; ring⟩, ?_⟩
      simp [cS, isSource]

def SQuiet {γ : Type} (P : γ → Prop) : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ → Prop
  | .ret a => P a
  | .draw .. => False
  | .ask q k => cS q = false ∧ ∀ r, SQuiet P (k r)
theorem squiet_mono {γ : Type} {P P' : γ → Prop} {p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ} (h : SQuiet P p)
    (u : ∀ a, P a → P' a) : SQuiet P' p := by
  induction p with
  | ret a => exact u a h
  | draw d k ih => exact h
  | ask q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem squiet_bind {γ δ : Type} {P : δ → Prop} {p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ}
    {f : γ → Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) δ} (h : SQuiet (fun a => SQuiet P (f a)) p) : SQuiet P (p.bind f) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact h
  | ask q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem squiet_map {γ δ : Type} {P : δ → Prop} (f : γ → δ) {p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ}
    (h : SQuiet (fun a => P (f a)) p) : SQuiet P (f <$> p) := squiet_bind (squiet_mono h fun _ e => e)
theorem squiet_ask {γ : Type} {P : γ → Prop} {q : KemCall G ⊕ Fun} (hq : cS q = false) {k : Two KemCall.Reply Fun.Ans q → Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ}
    (h : ∀ r, SQuiet P (k r)) : SQuiet P (Prog.ask q k) := ⟨hq, h⟩
theorem squiet_each {γ : Type} (n : ℕ) {f : Fin n → Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ}
    (h : ∀ i, SQuiet (fun _ => True) (f i)) : SQuiet (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact squiet_bind (squiet_mono (h 0) fun _ _ => squiet_bind (squiet_mono (ih fun i => h i.succ) fun _ _ => trivial))
theorem popFeed_quiet {γ : Type} {P : γ → Prop} {p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) γ} (h : SQuiet P p)
    (l : List Sixty) (S : List Point) (n : ℕ) : GoodThen cS (bS S) (popFeed Sixty p l) n fun r m => P r.1 ∧ r.2 = l ∧ m = n := by
  induction p with
  | ret a => exact ⟨h, rfl, rfl⟩
  | draw d k ih => exact h.elim
  | ask q k ih => exact good_unmarked h.1 fun r => ih r (h.2 r)
theorem cS_g {w : String} (hw : label w ≠ label "source") (y : Bytes) : cS (G := G) (.inr (.g (label w) y)) = false := by
  simp [cS, isSource, hw]

theorem isafe_hedge {u : Fin 3 → Sixty} {H : List (Bytes × ℕ)} {s s' : Safe G} {l : List Sixty} (h : Isafe u H (s, l))
    (e : s'.hedge = s.hedge) : Isafe u H (s', l) := by
  obtain ⟨j, hj, hl, hc, hcH, i, hi, hh⟩ := h
  exact ⟨j, hj, hl, hc, hcH, i, hi, e.trans hh⟩
theorem next_good (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (s : Safe G) (l : List Sixty) (n : ℕ) (hI : Isafe u H (s, l)) :
    GoodThen cS (bS (srcOf u H)) (popFeed Sixty (s.next true n) l) l.length fun r m => Isafe u H (r.1.2, r.2) ∧ r.2.length = m := by
  simp only [Safe.next, if_true]
  rw [popFeed_map]
  refine good_map _ ?_
  split_ifs
  · exact good_mono (source_good u H s l hI) fun r m ⟨h, e⟩ => ⟨isafe_hedge h rfl, e⟩
  · exact ⟨isafe_hedge hI rfl, rfl⟩
theorem answer_good (k : Kit G) (u : Fin 3 → Sixty) (H : List (Bytes × ℕ)) (x : SecretCall G) (hx : SecOk H x) (s : Safe G)
    (l : List Sixty) (hI : Isafe u H (s, l)) :
    GoodThen cS (bS (srcOf u H)) (popFeed Sixty (s.answer k true x) l) l.length
      fun r m => Isafe u H (r.1.2, r.2) ∧ r.2.length = m := by
  have plain : ∀ {γ : Type} (p : Prog (KemCall G ⊕ Fun) (Two KemCall.Reply Fun.Ans) (γ × Safe G)),
      SQuiet (fun r => r.2.hedge = s.hedge) p →
      GoodThen cS (bS (srcOf u H)) (popFeed Sixty p l) l.length fun r m => Isafe u H (r.1.2, r.2) ∧ r.2.length = m :=
    fun p hp => good_mono (popFeed_quiet hp l _ _) fun r m ⟨h, e, e'⟩ => ⟨by rw [e]; exact isafe_hedge hI h, by rw [e, e']⟩
  cases x with
  | ask f => exact plain _ (squiet_ask (show cS (G := G) (.inr f) = false from hx.1 f rfl) fun _ => rfl)
  | hash y => exact plain _ (squiet_ask rfl fun _ => rfl)
  | hedge y n =>
    obtain ⟨j, hj, hl, _, _, _, _, _⟩ := hI
    exact ⟨⟨j, hj, hl, (y, n), hx.2 y n rfl, 0, Nat.zero_le _, rfl⟩, rfl⟩
  | source =>
    show GoodThen _ _ (popFeed Sixty (((), ·) <$> s.source true) l) _ _
    rw [popFeed_map]
    exact good_map _ (source_good u H s l hI)
  | nonce => exact next_good u H s l 64 hI
  | seed =>
    show GoodThen _ _ (popFeed Sixty (_ <$> s.next true 64) l) _ _
    rw [popFeed_map]
    exact good_map _ (good_mono (next_good u H s l 64 hI) fun r m ⟨h, e⟩ => ⟨isafe_hedge h rfl, e⟩)
  | enc h =>
    show GoodThen _ _ (popFeed Sixty ((s.next true 32).bind _) l) _ _
    rw [popFeed_bind]
    refine good_bind (good_mono (next_good u H s l 32 hI) fun r m ⟨hr, e⟩ => ?_)
    obtain ⟨⟨c, s'⟩, l'⟩ := r
    subst e
    refine good_mono (popFeed_quiet (P := fun r => r.2.hedge = s'.hedge) ?_ l' _ _) fun r m ⟨h1, h2, h3⟩ =>
      ⟨by rw [h2]; exact isafe_hedge hr h1, by rw [h2, h3]⟩
    rcases h with h | key
    · exact ⟨rfl, fun y => by cases y <;> exact rfl⟩
    · exact rfl
  | pair h ct n x y => exact plain _ ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
  | outside h ct y => exact plain _ ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | run n y => exact plain _ (squiet_map _ (squiet_ask rfl fun _ => rfl))
  | tag n y => exact plain _ (squiet_map _ (squiet_ask rfl fun _ => rfl))
  | check n y τ => exact plain _ (squiet_map _ (squiet_ask rfl fun _ => rfl))
  | commitHash n key y =>
    refine plain _ (squiet_map _ (squiet_ask (cS_g ?_ _) fun _ => rfl))
    split_ifs <;> decide +kernel
  | onlinePad n y h => exact plain _ (squiet_map _ (squiet_ask rfl fun _ => rfl))
  | draws n x =>
    show GoodThen _ _ (popFeed Sixty (x.input.elim _ _) l) _ _
    cases hx' : x.input with
    | none => exact plain _ rfl
    | some y => exact plain _ (squiet_map _ (squiet_ask (cS_g (ByteMove.Run.input_labels hx').2.1 _) fun _ => rfl))
  | dither n y r =>
    refine plain _ (squiet_map _ (squiet_mono (squiet_each 8 fun j => squiet_ask (cS_g (by decide +kernel) _) fun _ => trivial) fun _ _ => rfl))
  | wideMask =>
    show GoodThen _ _ (popFeed Sixty ((s.source true).bind _) l) _ _
    rw [popFeed_bind]
    refine good_bind (good_mono (source_good u H s l hI) fun r m ⟨hr, e⟩ => ?_)
    subst e
    show GoodThen _ _ (popFeed Sixty ((r.1.next true 64).bind _) r.2) _ _
    rw [popFeed_bind]
    refine good_bind (good_mono (next_good u H r.1 r.2 64 hr) fun r' m ⟨hr', e'⟩ => ?_)
    subst e'
    obtain ⟨⟨key, s2⟩, l2⟩ := r'
    refine good_mono (popFeed_quiet (P := fun r => r.2.hedge = s2.hedge) ?_ l2 _ _) fun r m ⟨h1, h2, h3⟩ =>
      ⟨by rw [h2]; exact isafe_hedge hr' h1, by rw [h2, h3]⟩
    exact squiet_map _ (squiet_mono (squiet_each 4 fun j => squiet_ask (cS_g (by decide +kernel) _) fun _ => trivial) fun _ _ => rfl)
  | disclose n st => exact plain _ rfl
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · show GoodThen _ _ (popFeed Sixty (x.input.elim _ _) l) _ _
      cases hx' : x.input with
      | none => exact plain _ rfl
      | some y => exact plain _ (squiet_map _ (squiet_ask (cS_g (ByteMove.Run.input_labels hx').2.1 _) fun _ => rfl))
    · exact plain _ (squiet_map _ (squiet_ask rfl fun _ => rfl))
end Refine.MoulinMajorityFull
