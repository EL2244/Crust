import ExactSeeds.Proof.GameStockLift
/-! # The last game meets the stock games

The reduction's run above the stock signer keeps two logs: the log of the attempts and the log of the signer. Each message
in the signer's log was taken by an attempt, and each signature in it is held by the attempt that asked for it. -/
noncomputable section
namespace ExactSeeds.Proof.Last
open Classical Finset Common ExactSeeds.Online
open LowerBounds.Exact (law fixedHash Plain)
open scoped ENNReal

section Keeps
variable {δ : Type}
/-- The log grows, and an attempt that has left its first stage keeps its data and its message. -/
def Keeps (st st' : State δ) : Prop := (∀ x ∈ st.log, x ∈ st'.log) ∧ ∀ (i : ℕ) (r : Rec δ), st.attempts[i]? = some r →
  r.stage ≠ .ready → ∃ r' : Rec δ, st'.attempts[i]? = some r' ∧ r'.hidden = r.hidden ∧ r'.msg = r.msg ∧ r'.stage ≠ .ready
theorem Keeps.refl (st : State δ) : Keeps st st := ⟨fun _ h => h, fun _ r h n => ⟨r, h, rfl, rfl, n⟩⟩
theorem keeps_put {st : State δ} {i : ℕ} {r r' : Rec δ} (more : Log) (h : st.attempts[i]? = some r)
    (e : r.stage ≠ .ready → r'.hidden = r.hidden ∧ r'.msg = r.msg ∧ r'.stage ≠ .ready) : Keeps st (st.put i r' more) := by
  refine ⟨fun x hx => List.mem_append_right _ hx, fun j y hy n => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain rfl : r = y := Option.some.inj (h.symm.trans hy)
    exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, e n⟩
  · exact ⟨y, (List.getElem?_set_ne hij).trans hy, rfl, rfl, n⟩
theorem Keeps.more {st st' : State δ} (h : Keeps st st') (l : List (Rec δ)) : Keeps st ⟨st'.attempts ++ l, st'.log⟩ := by
  refine ⟨h.1, fun j y hy n => ?_⟩
  obtain ⟨r', e, rest⟩ := h.2 j y hy n
  exact ⟨r', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rest⟩

attribute [local irreducible] Common.Leaves in
theorem host_keeps {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (S : Setting) (up : (y : Q₀) → Prog Q R (R₀ y))
    (c : Core Q R δ) (x : Q₀ ⊕ Ask) (st : State δ) : Leaves (fun r => Keeps st r.2) (host S up c x st) := by
  rcases x with y | (o | i | ⟨i, msg⟩ | ⟨i, lie⟩ | ⟨i, lie⟩ | ⟨i, named⟩ | i)
  · exact leaves_map_all _ fun _ => .refl st
  · cases o with
    | none => exact leaves_seq _ fun _ => leaves_pure ((Keeps.refl st).more _)
    | some i =>
      simp only [host]
      split
      · rename_i r h
        split
        · exact leaves_seq _ fun _ => leaves_pure ((keeps_put (r' := { r with stage := .closed }) [] h
            fun _ => ⟨rfl, rfl, nofun⟩).more _)
        · exact leaves_pure (.refl st)
      · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h; exact leaves_seq _ fun _ => leaves_pure (keeps_put _ h fun n => absurd rfl n)
    · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h; exact leaves_seq _ fun _ => leaves_pure (keeps_put _ h fun n => absurd rfl n)
    · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h; exact leaves_seq _ fun _ => leaves_pure (keeps_put _ h fun _ => ⟨rfl, rfl, nofun⟩)
    · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h; exact leaves_seq _ fun _ => leaves_pure (keeps_put _ h fun _ => ⟨rfl, rfl, nofun⟩)
    · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h
      rcases Classical.em (∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) with hc | hc
      · rw [if_pos hc]; exact leaves_seq _ fun _ => leaves_pure (keeps_put _ h fun _ => ⟨rfl, rfl, nofun⟩)
      · rw [if_neg hc]; exact leaves_pure (.refl st)
    · exact leaves_pure (.refl st)
  · simp only [host]
    split
    · rename_i h; exact leaves_pure (keeps_put _ h fun _ => ⟨rfl, rfl, nofun⟩)
    · exact leaves_pure (.refl st)
end Keeps

/-- The two logs agree: the signer saw only messages that attempts took, and its signatures are held by these attempts. -/
def Agree (st : State Plan) (log : Log) : Prop := (∀ x ∈ log, x.1 ∈ st.log.map Prod.fst) ∧
  ∀ m σ, (m, some σ) ∈ log → ∃ (i : ℕ) (r : Rec Plan),
    st.attempts[i]? = some r ∧ r.hidden.sig = some σ ∧ r.msg = m ∧ r.stage ≠ .ready
theorem Agree.keeps {st st' : State Plan} {log : Log} (h : Agree st log) (k : Keeps st st') : Agree st' log := by
  refine ⟨fun x hx => ?_, fun m σ hm => ?_⟩
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (h.1 x hx)
    exact List.mem_map.2 ⟨y, k.1 y hy, e⟩
  · obtain ⟨i, r, e, h1, h2, h3⟩ := h.2 m σ hm
    obtain ⟨r', e', k1, k2, k3⟩ := k.2 i r e h3
    exact ⟨i, r', e', k1 ▸ h1, k2 ▸ h2, k3⟩

variable (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair)
/-- The host of the reduction above the signer, as one host on both states. -/
def joint (x : Empty ⊕ Ask) (u : State Plan × Log) : Plain (Two (fun _ => Unit) Ask.Reply x × State Plan × Log) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (above H S L a s x u.1).serve (LowerBounds.Exact.stockOracle H e L a s) u.2

theorem joint_other (x : Ask) (hx : ∀ i m, x ≠ .top i m) (u : State Plan × Log) :
    joint H e S L a s (.inr x) u = (fun r => (r.1, r.2, u.2)) <$> inline H S L a s (.inr x) u.1 := by
  rw [joint, above_eq H S L a s x hx, raise_serve, Functor.map_map]
theorem joint_ready {i : ℕ} (m : Bytes) {u : State Plan × Log} {p : Plan} {m' : Bytes}
    (h : u.1.attempts[i]? = some ⟨p, .ready, m'⟩) : joint H e S L a s (.inr (.top i m)) u =
      (fun r => (some r.1.1, u.1.put i ⟨r.1.2, .topped, m⟩ [(m, none)], r.2)) <$> topLogged H S L a s m u.2 := by
  simp only [joint, above, host, h, bind_pure_comp, serve_map, top_served, Functor.map_map]
theorem joint_late {i : ℕ} (m : Bytes) {u : State Plan × Log} (h : ∀ p m', u.1.attempts[i]? ≠ some ⟨p, .ready, m'⟩) :
    joint H e S L a s (.inr (.top i m)) u = pure (none, u) := by
  simp only [joint, above, host]
  rfl

theorem joint_fst (x : Empty ⊕ Ask) (u : State Plan × Log) :
    (fun r => (r.1, r.2.1)) <$> joint H e S L a s x u = inline H S L a s x u.1 := by
  rcases x with y | x; · exact y.elim
  by_cases hx : ∀ i m, x ≠ .top i m
  · rw [joint_other H e S L a s x hx, Functor.map_map]; exact id_map _
  push Not at hx
  obtain ⟨i, m, rfl⟩ := hx
  by_cases h : ∀ p m', u.1.attempts[i]? ≠ some ⟨p, .ready, m'⟩
  · rw [joint_late H e S L a s m h]
    simp only [inline, host]
    rfl
  · push Not at h
    obtain ⟨p, m', h⟩ := h
    rw [joint_ready H e S L a s m h]
    simp only [inline, host, h, ← topLogged_fst H S L a s p m u.2, bind_pure_comp, Functor.map_map]

theorem joint_agree (x : Empty ⊕ Ask) (u : State Plan × Log) (hu : Agree u.1 u.2) :
    Leaves (fun r => Agree r.2.1 r.2.2) (joint H e S L a s x u) := by
  rcases x with y | x; · exact y.elim
  by_cases hx : ∀ i m, x ≠ .top i m
  · rw [joint_other H e S L a s x hx]
    exact factor_leaves_map (factor_leaves_mono (host_keeps S _ _ (.inr x) u.1) fun r k => hu.keeps k)
  push Not at hx
  obtain ⟨i, m, rfl⟩ := hx
  by_cases h : ∀ p m', u.1.attempts[i]? ≠ some ⟨p, .ready, m'⟩
  · rw [joint_late H e S L a s m h]; exact leaves_pure hu
  push Not at h
  obtain ⟨p, m', h⟩ := h
  rw [joint_ready H e S L a s m h]
  refine factor_leaves_map (factor_leaves_mono (topLogged_leaves H S L a s m u.2) fun r hr => ?_)
  have old : Agree (u.1.put i ⟨r.1.2, .topped, m⟩ [(m, none)]) u.2 := hu.keeps (keeps_put _ h fun n => absurd rfl n)
  have new : m ∈ (u.1.put i ⟨r.1.2, .topped, m⟩ [(m, none)]).log.map Prod.fst := by simp [State.put]
  show Agree (u.1.put i ⟨r.1.2, .topped, m⟩ [(m, none)]) r.2
  rcases hr with hr | hr | ⟨σ, hr, hσ⟩ <;> rw [hr]
  · exact old
  · refine ⟨fun x hx => ?_, fun m₁ σ₁ hm => old.2 m₁ σ₁ (by simpa using hm)⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [new, old.1 x hx]
  · refine ⟨fun x hx => ?_, fun m₁ σ₁ hm => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [new, old.1 x hx]
    · rcases List.mem_cons.1 hm with hm | hm
      · obtain ⟨rfl, h2⟩ := Prod.mk.inj hm
        exact ⟨i, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h2 ▸ hσ, rfl, nofun⟩
      · exact old.2 m₁ σ₁ hm

variable {α : Type} (P : Driver α)
/-- The result of the reduction's run above the stock signer, with the signer's log. -/
def stockRun : PMF (α × Log) :=
  law ((Prod.fst <$> P.serve (above H S L a s) ⟨[], []⟩).serve (LowerBounds.Exact.stockOracle H e L a s) [])

/-- A test on the result and the log of the attempts, against a test on the result and the log of the signer. -/
theorem value_le_stock (g g' : α → Log → ℝ≥0∞) (b : α × State Plan → ℝ≥0∞)
    (hg : ∀ x st log, Agree st log → g x st.log ≤ g' x log + b (x, st)) :
    value S (signed H S L a s) P g ≤
      mean (stockRun H e S L a s P) (fun r => g' r.1 r.2) + mean (run S (signed H S L a s) P) b := by
  have e1 : run S (signed H S L a s) P =
      (law (P.serve (joint H e S L a s) (⟨[], []⟩, []))).map fun r => (r.1, r.2.1) := by
    rw [← LowerBounds.Exact.law_map, serve_abs Prod.fst (joint_fst H e S L a s)]; rfl
  have e2 : stockRun H e S L a s P = (law (P.serve (joint H e S L a s) (⟨[], []⟩, []))).map fun r => (r.1, r.2.2) := by
    rw [← LowerBounds.Exact.law_map, stockRun, serve_map, serve_serve_pair, Functor.map_map]; rfl
  rw [value, e1, e2, mean_map, mean_map, mean_map, ← mean_add]
  refine mean_mono _ fun r hr => hg _ _ _ ?_
  exact leaves_support (serve_leaves (Inv := fun u => Agree u.1 u.2) (joint_agree H e S L a s) P
    (s := (⟨[], []⟩, [])) ⟨nofun, nofun⟩) r hr

/-- The ordinary game: a message that no attempt took was not sent to the signer. -/
theorem value_le_euf (P : Driver (Bytes × Sig)) (v : Bytes × Sig → PMF Prop) :
    value S (signed H S L a s) P (fun x l => mean (v x) fun b => ind (b ∧ x.1 ∉ l.map Prod.fst)) ≤
      mean (stockRun H e S L a s P) fun r => mean (v r.1) fun b => ind (b ∧ r.1.1 ∉ r.2.map Prod.fst) := by
  have := value_le_stock H e S L a s P (fun x l => mean (v x) fun b => ind (b ∧ x.1 ∉ l.map Prod.fst))
    (fun x l => mean (v x) fun b => ind (b ∧ x.1 ∉ l.map Prod.fst)) (fun _ => 0) fun x st log h => ?_
  · simpa only [mean_const, add_zero] using this
  rw [add_zero]
  refine mean_mono _ fun b _ => ind_mono fun hb => ⟨hb.1, fun hm => hb.2 ?_⟩
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hm
  exact ey ▸ h.1 y hy

/-- The strong game: a pair that no release gave was not given by the signer, unless it is a guess of an answer. -/
theorem value_le_suf (P : Driver (Bytes × Sig)) (v : Bytes × Sig → PMF Prop) :
    value S (signed H S L a s) P (fun x l => mean (v x) fun b => ind (b ∧ (x.1, some x.2) ∉ l)) ≤
      mean (stockRun H e S L a s P) (fun r => mean (v r.1) fun b => ind (b ∧ (r.1.1, some r.1.2) ∉ r.2)) +
        (run S (signed H S L a s) P).toOuterMeasure {r | Guessed r} := by
  rw [← mean_ind]
  refine value_le_stock H e S L a s P _ (fun x l => mean (v x) fun b => ind (b ∧ (x.1, some x.2) ∉ l)) _
    fun x st log h => ?_
  by_cases hG : Guessed (x, st)
  · rw [ind_pos hG]; exact (mean_ind_le_one _ _).trans le_add_self
  refine le_add_right (mean_mono _ fun b _ => ind_mono fun hb => ⟨hb.1, fun hm => hG ⟨?_, hb.2⟩⟩)
  obtain ⟨i, r, er, h1, h2, -⟩ := h.2 _ _ hm
  exact ⟨r, List.mem_of_getElem? er, h1, h2⟩
end ExactSeeds.Proof.Last
