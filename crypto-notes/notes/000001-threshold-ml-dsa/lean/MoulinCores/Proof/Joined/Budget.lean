import MoulinCores.Statement.Joined
import MoulinCores.Proof.Sampled.Game

/-! # Ratios between programs, and the number of entries that a book still allows -/
noncomputable section
namespace MoulinCores.Joined
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal

section Programs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {k k' : ℝ≥0∞}
/-- Beside each host, the first program's masses are at most `k` times the second's. -/
def Below (k : ℝ≥0∞) (c c' : Prog Q R α) : Prop :=
  ∀ (τ : Type) (h : (x : Q) → τ → PMF (R x × τ)) t φ, mean (lawWith h c t) φ ≤ k * mean (lawWith h c' t) φ
theorem Below.of_same {c c' : Prog Q R α} (e : c.Same c') : Below 1 c c' := fun τ h t φ => by rw [e τ h t, one_mul]
theorem Below.trans {c c' c'' : Prog Q R α} (a : Below k c c') (b : Below k' c' c'') : Below (k * k') c c'' := fun τ h t φ =>
  (a τ h t φ).trans (by rw [mul_assoc]; exact mul_le_mul_right (b τ h t φ) _)
theorem Below.same {c c' c'' : Prog Q R α} (a : Below k c c') (b : c'.Same c'') : Below k c c'' := mul_one k ▸ a.trans (.of_same b)
theorem Below.left {c c' : Prog Q R α} (a : Below k c c') (f : α → Prog Q R β) : Below k (c >>= f) (c' >>= f) := fun τ h t φ => by
  rw [mean_lawWith_seq, mean_lawWith_seq]; exact a τ h t _
theorem Below.map {c c' : Prog Q R α} (a : Below k c c') (f : α → β) : Below k (f <$> c) (f <$> c') := a.left fun x => pure (f x)
theorem Below.right (l : PMF α) {f f' : α → Prog Q R β} (a : ∀ x ∈ l.support, Below k (f x) (f' x)) :
    Below k (sample l >>= f) (sample l >>= f') := fun τ h t φ => by
  rw [lawWith_sample_seq, lawWith_sample_seq, mean_bind, mean_bind, ← mean_mul]
  exact mean_mono _ fun x hx => a x hx τ h t φ
theorem Below.sample {l l' : PMF α} (a : RatioLe k l l') : Below k (sample l : Prog Q R α) (sample l') := fun τ h t φ => by
  rw [lawWith_sample, lawWith_sample, mean_map, mean_map]; exact a.mean_le _
theorem Below.serve {c c' : Prog Q R α} (a : Below k c c') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Below k (c.serve g s) (c'.serve g s) := fun τ h t φ => by
  rw [mean_lawWith_serve, mean_lawWith_serve]; exact a _ _ _ _
theorem Below.pr {c c' : P Prop} {F : ℝ} (hF : 0 ≤ F) (a : Below (.ofReal F) c c') : Pr c ≤ F * Pr c' := by
  have e (c : P Prop) : law c (fun _ => none) True = mean (lawWith (Env.random fun _ => unif Out).answer c fun _ => none) fun r => ind r.1 := by
    rw [← mean_ind_true, law_eq_lazy, lazy_eq_lawWith, mean_map]
  have := a _ (Env.random fun _ => unif Out).answer (fun _ => none) fun r => ind r.1
  rw [← e, ← e] at this
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF] at this

/-- All results meet `P`, under all draws and replies. -/
def Leaves (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ f => ∀ b, Leaves P (f b)
  | .ask _ f => ∀ r, Leaves P (f r)
namespace Leaves
variable {P : α → Prop} {P' : β → Prop}
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem all (c : Prog Q R α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem map {c : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) c) : Leaves P' (f <$> c) :=
  h.bind (f := fun a => pure (f a)) fun _ h => h
theorem ite {t : Prop} {_ : Decidable t} {c c' : Prog Q R α} (h : t → Leaves P c) (h' : Leaves P c') : Leaves P (if t then c else c') := by
  split
  · exact h ‹_›
  · exact h'
theorem after (c : Prog Q R β) {f : β → Prog Q R α} (h : ∀ b, Leaves P (f b)) : Leaves P (c >>= f) := (all c fun _ => trivial).bind fun b _ => h b
theorem serve {c : Prog Q R α} (h : Leaves P c) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun o => P o.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact after _ fun r => ih r.1 (h r.1) r.2
theorem mem {c : Prog Q R α} (h : Leaves P c) (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ r ∈ (lawWith g c s).support, P r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) s r hr
  | ask x k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b.1 (h b.1) b.2 r hr
end Leaves

/-- **A potential pays the factors,** for hosts that are programs. -/
theorem below_serve {g g' : (x : Q) → σ → Prog Q' R' (R x × σ)} (k1 : 1 ≤ k) (Inv : σ → Prop) (left : σ → ℕ)
    (step : ∀ x s, Inv s → g x s = g' x s ∧ Leaves (fun r => Inv r.2 ∧ left r.2 ≤ left s) (g x s) ∨
      Below k (g x s) (g' x s) ∧ Leaves (fun r => Inv r.2 ∧ left r.2 < left s) (g x s) ∨
      (g x s).Same (g' x s) ∧ Leaves (fun r => Inv r.2 ∧ left r.2 ≤ left s) (g x s)) (A : Prog Q R α) (s : σ) (hs : Inv s) :
    Below (k ^ left s) (A.serve g s) (A.serve g' s) := fun τ h t φ => by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  refine ratioLe_left k1 (fun u : σ × τ => Inv u.1) (fun u => left u.1) (fun x u hu => ?_) A _ (s, t) hs
  have sup {P : R x × σ → Prop} (l : Leaves P (g x u.1)) (r) (hr : r ∈ (under h g x u).support) : P (r.1, r.2.1) := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact l.mem h u.2 y hy
  rcases step x u.1 hu with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩
  · exact ⟨fun r hr => (sup l r hr).1, .inl ⟨by simp only [under, e], fun r hr => (sup l r hr).2⟩⟩
  · refine ⟨fun r hr => (sup l r hr).1, .inr ⟨fun y => ?_, fun r hr => (sup l r hr).2⟩⟩
    rw [← mean_ind_eq, ← mean_ind_eq (under h g' x u), under, under, mean_map, mean_map]
    exact e _ _ _ _
  · exact ⟨fun r hr => (sup l r hr).1, .inl ⟨by simp only [under, e τ h u.2], fun r hr => (sup l r hr).2⟩⟩
end Programs

/-! ## The book -/
variable {p : Profile} (C : Finset p.Party) (N : Counts)
def Member (B : Book p) (n : ℕ) (j : p.Party) : Prop := ∃ r, B.requests[n]? = some r ∧ j ∈ p.signers r.crew
structure Tidy (B : Book p) : Prop where
  few : B.started.Finite
  named : ∀ a ∈ B.started, a.1 < B.requests.length
  member : ∀ j n, B.status j n ≠ .idle → Member B n j
/-- The entries that may still come on attempts that have started. -/
def missing (B : Book p) : Set (Name × p.Party) := {z | z.1 ∈ B.started ∧ z.2 ∉ B.entered z.1 ∧ Member B z.1.1 z.2}
def left (B : Book p) : ℕ := (N.tries - B.tries) * p.T + (missing B).ncard
variable {C N}
theorem Tidy.finite {B : Book p} (h : Tidy B) : (missing B).Finite :=
  (h.few.prod Set.finite_univ).subset fun _ hz => ⟨hz.1, trivial⟩
theorem Tidy.first : Tidy ({} : Book p) := ⟨Set.finite_empty, nofun, fun _ _ h => absurd rfl h⟩
theorem left_first : left N ({} : Book p) = N.tries * p.T := by
  have : missing ({} : Book p) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
  simp [left, this]
/-- The book after a call. -/
def Next (N : Counts) (B B' : Book p) : Prop := Tidy B' ∧ left N B' ≤ left N B
theorem Tidy.frame {B B' : Book p} (h : Tidy B) (e₁ : B'.started = B.started) (e₂ : B'.entered = B.entered) (e₃ : B'.tries = B.tries)
    (e₄ : B'.requests = B.requests) (e₅ : ∀ j n, B'.status j n ≠ .idle → B.status j n ≠ .idle ∨ Member B n j) : Next N B B' := by
  refine ⟨⟨e₁ ▸ h.few, e₁ ▸ e₄ ▸ h.named, fun j n e => ?_⟩, le_of_eq ?_⟩
  · have := (e₅ j n e).elim (h.member j n) id
    rwa [Member, ← e₄] at this
  · simp only [left, missing, Member, e₁, e₂, e₃, e₄]
theorem Tidy.still {B B' : Book p} (h : Tidy B) (e₁ : B'.started = B.started) (e₂ : B'.entered = B.entered) (e₃ : B'.tries = B.tries)
    (e₄ : B'.requests = B.requests) (e₅ : B'.status = B.status) : Next N B B' := h.frame e₁ e₂ e₃ e₄ fun _ _ e => .inl (e₅ ▸ e)
theorem status_set {B : Book p} {j l : p.Party} {n m : ℕ} {t : Status} (e : update B.status j (update (B.status j) n t) l m ≠ .idle) :
    B.status l m ≠ .idle ∨ l = j ∧ m = n := by
  by_cases a : l = j
  · subst a
    by_cases b : m = n
    · exact .inr ⟨rfl, b⟩
    · exact .inl (by simpa [b] using e)
  · exact .inl (by simpa [a] using e)
theorem Tidy.enter {B : Book p} (h : Tidy B) {a : Name} {j : p.Party} (hs : B.status j a.1 ≠ .idle) (ha : a ∈ B.started) (hj : j ∉ B.entered a) :
    let B' : Book p := { B with entered := update B.entered a (insert j (B.entered a)) }
    Tidy B' ∧ left N B' < left N B := by
  refine ⟨⟨h.few, h.named, h.member⟩, Nat.add_lt_add_left ?_ _⟩
  refine (Set.ncard_le_ncard (t := missing B \ {(a, j)}) ?_ h.finite.diff).trans_lt
    (Set.ncard_diff_singleton_lt_of_mem ⟨ha, hj, h.member j _ hs⟩ h.finite)
  rintro ⟨b, l⟩ ⟨x, y, z⟩
  by_cases e : b = a
  · subst e
    have : l ≠ j ∧ l ∉ B.entered b := by simpa [not_or] using y
    exact ⟨⟨x, this.2, z⟩, fun e => this.1 (congrArg Prod.snd e)⟩
  · exact ⟨⟨x, by simpa [e] using y, z⟩, fun e' => e (congrArg Prod.fst e')⟩
theorem Tidy.start (ok : p.Ok) {B : Book p} (h : Tidy B) {a : Name} {r : Request p} (hr : B.requests[a.1]? = some r) (ht : B.tries < N.tries) :
    Next N B { B with started := insert a B.started, tries := B.tries + 1 } := by
  refine ⟨⟨h.few.insert a, fun b hb => hb.elim (fun e => e ▸ (List.getElem?_eq_some_iff.1 hr).1) (h.named b), h.member⟩, ?_⟩
  have sub : missing { B with started := insert a B.started, tries := B.tries + 1 } ⊆ ((p.signers r.crew).image (a, ·) : Set _) ∪ missing B := by
    rintro ⟨b, l⟩ ⟨x | x, y, r', z, w⟩
    · obtain rfl : b = a := x
      obtain rfl : r' = r := Option.some.inj (z.symm.trans hr)
      exact .inl (by simpa using w)
    · exact .inr ⟨x, y, r', z, w⟩
  have := (Set.ncard_le_ncard sub ((Finset.finite_toSet _).union h.finite)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at this
  have c : #((p.signers r.crew).image (a, ·)) ≤ p.T := card_image_le.trans (ok.sizes.2.2 _).le
  obtain ⟨n, hn⟩ : ∃ n, N.tries = B.tries + 1 + n := Nat.exists_eq_add_of_le ht
  simp only [left]
  rw [hn, show B.tries + 1 + n - (B.tries + 1) = n by omega, show B.tries + 1 + n - B.tries = n + 1 by omega, add_mul]
  omega
theorem Tidy.propose {B : Book p} (h : Tidy B) (r : Request p) : Next N B { B with requests := B.requests ++ [r] } := by
  refine ⟨⟨h.few, fun a ha => by have := h.named a ha; simp; omega, fun j n e => ?_⟩, Nat.add_le_add_left (Set.ncard_le_ncard ?_ h.finite) _⟩
  · obtain ⟨r', a, b⟩ := h.member j n e
    exact ⟨r', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, b⟩
  · rintro ⟨b, l⟩ ⟨x, y, r', z, w⟩
    exact ⟨x, y, r', (List.getElem?_append_left (h.named b x)).symm.trans z, w⟩

theorem leaves_act (ok : p.Ok) {B : Book p} (h : Tidy B) (pk : PK) {n : ℕ} {r : Request p} (hr : B.requests[n]? = some r) (x : Act p) :
    Leaves (fun o => Next N B o.2) (B.act C N pk n r x) := by
  have same : Next N B B := ⟨h, le_rfl⟩
  have one {β : Type} (c : Code p β) {B' : Book p} (e : Next N B B') :
      Leaves (fun o : Option β × Book p => Next N B o.2) ((fun o : β × Book p => (some o.1, o.2)) <$> (·, B') <$> c) :=
    .map (.map (.all _ fun _ => e))
  cases x with
  | join j => exact .ite (fun g => h.frame rfl rfl rfl rfl fun l m e => (status_set e).imp_right fun ⟨a, b⟩ =>
      ⟨r, b ▸ hr, a ▸ (mem_sdiff.1 g.1).1⟩) same
  | fail j => exact .ite (fun g => h.frame rfl rfl rfl rfl fun l m e => .inl ((status_set e).elim id fun ⟨a, b⟩ => by simp [a, b, g])) same
  | pass j y => exact .ite (fun g => h.frame rfl rfl rfl rfl fun l m e => .inl ((status_set e).elim id fun ⟨a, b⟩ => by simp [a, b, g.1])) same
  | spoil => exact .ite (fun _ => h.still rfl rfl rfl rfl rfl) same
  | close i l => exact h.still rfl rfl rfl rfl rfl
  | start i => exact .ite (fun g => one _ (h.start ok (a := (n, i)) hr g.2.2.2.2.1)) same
  | enter i j E δ => exact .ite (fun g => one _ ((h.enter (a := (n, i)) g.1 g.2.1 g.2.2).imp_right le_of_lt)) same
  | nonce | kit | block | round | showBlock | showDither => exact .ite (fun _ => one _ (h.still rfl rfl rfl rfl rfl)) same
  | top i l msg => exact .ite (fun _ => .map (.ite (fun _ => .map (.all _ fun _ => h.still rfl rfl rfl rfl rfl))
      (.map (.all _ fun _ => h.still rfl rfl rfl rfl rfl)))) same
  | hear i l w =>
    simp only [Book.act]
    split
    · refine .after _ fun _ => .after _ fun _ => ?_
      show Next N B (if _ then _ else _)
      split_ifs <;> exact h.still rfl rfl rfl rfl rfl
    · exact same
  | «open» i l kit =>
    simp only [Book.act]
    split
    · exact .ite (fun _ => .map (.after _ fun _ => .ite (fun _ => .after _ fun _ => .after _ fun _ => h.still rfl rfl rfl rfl rfl)
        (h.still rfl rfl rfl rfl rfl))) same
    · exact same
  | tell i l ψ D =>
    simp only [Book.act]
    split
    · simp only [pure, Leaves]
      by_cases c : ∀ l, p.stage (p.slot l) = ‹ℕ› → p.Inside l (ψ l)
      · rw [if_pos c]; exact h.still rfl rfl rfl rfl rfl
      · rw [if_neg c]; exact h.still rfl rfl rfl rfl rfl
    · exact same
  | release i l =>
    simp only [Book.act]
    split
    · refine .ite (fun _ => .map (.ite (fun _ => .after _ fun t => ?_) (h.still rfl rfl rfl rfl rfl))) same
      show Next N B (if _ then _ else _)
      split_ifs <;> exact h.still rfl rfl rfl rfl rfl
    · exact same
  | ask i =>
    simp only [Book.act]
    split
    · exact .ite (fun _ => one _ (h.still rfl rfl rfl rfl rfl)) same
    · exact same
theorem leaves_step (ok : p.Ok) {B : Book p} (h : Tidy B) (x : Call p) : Leaves (fun o => Next N B o.2) (Book.step C N x B) := by
  cases x with
  | key => exact .ite (fun _ => ⟨h, le_rfl⟩) (.map (.all _ fun _ => h.still rfl rfl rfl rfl rfl))
  | propose r => exact h.propose r
  | act n x =>
    simp only [Book.step]
    split
    · next k r _ hr => exact leaves_act ok h _ hr x
    · exact ⟨h, le_rfl⟩
  | drop j y =>
    show Next N B _
    split <;> exact h.still rfl rfl rfl rfl rfl
  | restart j =>
    refine h.frame rfl rfl rfl rfl fun l m e => .inl fun z => e ?_
    by_cases a : l = j
    · subst a; simp [z]
    · simpa [a] using z

/-! ## An entry -/
section Entry
variable {Q : Type} {Y : Q → Type} (hash : Bytes → Prog Q Y Out) (key : Key) (n i : ℕ) (j : p.Party) (E : Vec 6 Fq)
/-- The tests of an entry. -/
def Enters (B : Book p) : Prop := B.key ≠ none ∧ B.requests[n]? ≠ none ∧ B.status j n ≠ .idle ∧ (n, i) ∈ B.started ∧ j ∉ B.entered (n, i)
theorem step_enter (δ) (B : Book p) : Book.step C N (.act n (.enter i j E δ)) B = if Enters n i j B then
    (fun d => (some d, { B with entered := update B.entered (n, i) (insert j (B.entered (n, i))) })) <$> vault (.enter (n, i) j E δ)
    else pure (none, B) := by
  simp only [Book.step, Enters]
  split
  · next k r hk hr => simp only [Book.act, hk, hr, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Functor.map_map]
  · next no =>
    refine (if_neg ?_).symm
    rintro ⟨a, b, -⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 b
    exact no k r hk hr
/-- The entry beside a host that answers it by `ans`. -/
theorem serve_enter (δ) (B : Book p) (V : Vault p) {g : (x : Bytes ⊕ Ask p) → Vault p → Prog Q Y (Two (fun _ => Out) Ask.Reply x × Vault p)}
    {ans : PMF (Vec 6 Fq × Vault p)} (e : g (.inr (.enter (n, i) j E δ)) V = sample ans) :
    (Book.step C N (.act n (.enter i j E δ)) B).serve g V = if Enters n i j B then
      (fun o => ((some o.1, { B with entered := update B.entered (n, i) (insert j (B.entered (n, i))) }), o.2)) <$> sample ans
    else pure ((none, B), V) := by
  rw [step_enter]
  split_ifs
  · simp only [serve_map, vault, serve_call, e]
  · rfl
end Entry

end MoulinCores.Joined
