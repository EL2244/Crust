import Consensus.Proof.Keys
/-! Honest parties in front of the store of keys. Each call that passes its rule shows signatures to the store, makes at
most one further call of the store, and enters the log. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

structure Front (C : Type) where
  allowed : List (C × Option Bytes) → C → Prop
  shows : C → List KeyCall
  act : C → Option KeyCall
  shown : ∀ c, ∀ k ∈ shows c, ∃ pk m sig, k = .shown pk m sig
namespace Front
variable {C α : Type} (F : Front C) (S : Suite) (n : ℕ)

def ask : Option KeyCall → Keyed (Option Bytes)
  | some k => call k
  | none => pure none
def answer (c : C) (log : List (C × Option Bytes)) : Keyed (Option Bytes × List (C × Option Bytes)) :=
  if F.allowed log c then do
    (F.shows c).forM fun k => (fun _ => ()) <$> call k
    let r ← ask (F.act c)
    pure (r, (c, r) :: log)
  else pure (none, log)
def keys (log : List (C × Option Bytes)) : List Bytes :=
  (log.filterMap fun x => if F.act x.1 = some .draw then x.2 else none).reverse
/-- A call in the log made this call of the store. -/
def Acted (log : List (C × Option Bytes)) (k : KeyCall) : Prop := ∃ x ∈ log, F.act x.1 = some k
/-- Each request to sign or leak in the trace comes from a call in the log. -/
def Mirrors (log : List (C × Option Bytes)) (tr : List KeyCall) : Prop :=
  ∀ k ∈ tr, (∃ pk m sig, k = .shown pk m sig) ∨ F.Acted log k

structure Inv (log : List (C × Option Bytes)) (st : Store) : Prop where
  sound : ∀ c r early, (c, r) :: early <:+ log → F.allowed early c
  keys : F.keys log = st.1.map (·.1)
  cap : st.1.length ≤ n
  mirrors : F.Mirrors log st.2
  past : ∀ c r early, (c, r) :: early <:+ log → ∀ k ∈ F.shows c, ∃ before, k :: before <:+ st.2 ∧ F.Mirrors early before

theorem serve_shows (l : List KeyCall) (hl : ∀ k ∈ l, ∃ pk m sig, k = .shown pk m sig) (ks tr) :
    (l.forM fun k => (fun _ => ()) <$> (call k : Keyed _)).serve (store S n) (ks, tr) =
      .ret ((), ks, l.reverse ++ tr) := by
  induction l generalizing tr with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨pk, m, sig, rfl⟩ := hl k List.mem_cons_self
    have := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) (.shown pk m sig :: tr)
    rw [List.reverse_cons, List.append_assoc]
    exact this

theorem serve_act (a : Option KeyCall) (ks tr) :
    Leaves (fun r => (r.2.2 = tr ∨ ∃ k, a = some k ∧ r.2.2 = k :: tr) ∧
        (a = some .draw ∧ ks.length < n ∧ (∃ k, r.1 = some k.1 ∧ r.2.1 = ks ++ [k]) ∨
          (a = some .draw → r.1 = none) ∧ r.2.1 = ks))
      ((ask a).serve (store S n) (ks, tr)) := by
  cases a with
  | none => simp [ask, Leaves]
  | some k =>
    cases k with
    | draw =>
      simp only [ask, call_eq, serve_ask, store]
      split
      · exact fun k => ⟨.inr ⟨_, rfl, rfl⟩, .inl ⟨trivial, ‹_›, k, rfl, rfl⟩⟩
      · exact ⟨.inl rfl, .inr ⟨fun _ => rfl, rfl⟩⟩
    | sign j m =>
      simp only [ask, call_eq, serve_ask, store]
      split
      · exact fun k => ⟨.inr ⟨_, rfl, rfl⟩, .inr ⟨by simp, rfl⟩⟩
      · exact ⟨.inl rfl, .inr ⟨by simp, rfl⟩⟩
    | leak j =>
      simp only [ask, call_eq, serve_ask, store]
      split
      · exact ⟨.inr ⟨_, rfl, rfl⟩, .inr ⟨by simp, rfl⟩⟩
      · exact ⟨.inl rfl, .inr ⟨by simp, rfl⟩⟩
    | shown pk m sig => exact ⟨.inr ⟨_, rfl, rfl⟩, .inr ⟨by simp, rfl⟩⟩

variable {F} in
theorem Mirrors.more {log tr} (h : F.Mirrors log tr) (x) : F.Mirrors (x :: log) tr := fun k hk =>
  (h k hk).imp_right fun ⟨y, hy, e⟩ => ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem inv_step (c : C) (log) (st : Store) (h : F.Inv n log st) :
    Leaves (fun r => F.Inv n r.1.2 r.2) ((F.answer c log).serve (store S n) st) := by
  obtain ⟨ks, tr⟩ := st
  unfold answer
  split
  swap
  · exact h
  rename_i ok
  rw [bind_eq, serve_bind, serve_shows S n _ (F.shown c), ret_bind, bind_eq, serve_bind]
  refine leaves_bind (serve_act S n (F.act c) ks _) ?_
  rintro ⟨r, ks', tr'⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have m1 : ∀ t, t <:+ (F.shows c).reverse ++ tr → F.Mirrors log t := fun t ht k hk => by
    rcases List.mem_append.1 (ht.subset hk) with hk | hk
    · exact .inl (F.shown c k (List.mem_reverse.1 hk))
    · exact h.mirrors k hk
  have sub : (F.shows c).reverse ++ tr <:+ tr' := by
    rcases h1 with rfl | ⟨k, _, rfl⟩
    · exact List.suffix_rfl
    · exact List.suffix_cons _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c' r' early he
    rcases List.suffix_cons_iff.1 he with e | e
    · cases e; exact ok
    · exact h.sound _ _ _ e
  · have hk := h.keys
    simp only [keys] at hk ⊢
    rcases h2 with ⟨a1, _, k, rfl, rfl⟩ | ⟨a1, rfl⟩
    · simp [a1, hk]
    · by_cases a : F.act c = some .draw
      · simp [a1 a, hk]
      · simp [a, hk]
  · have := h.cap
    rcases h2 with ⟨_, a2, k, _, rfl⟩ | ⟨_, rfl⟩
    · simp; omega
    · exact this
  · rcases h1 with rfl | ⟨k, a, rfl⟩
    · exact (m1 _ List.suffix_rfl).more _
    · intro k' hk'
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact .inr ⟨_, List.mem_cons_self, a⟩
      · exact (m1 _ List.suffix_rfl).more _ k' hk'
  · intro c' r' early he k hk
    rcases List.suffix_cons_iff.1 he with e | e
    · cases e
      obtain ⟨l1, l2, e⟩ := List.append_of_mem (List.mem_reverse.2 hk)
      have s1 : k :: (l2 ++ tr) <:+ (F.shows c).reverse ++ tr := ⟨l1, by rw [e]; simp⟩
      exact ⟨l2 ++ tr, s1.trans sub, m1 _ ((List.suffix_cons _ _).trans s1)⟩
    · obtain ⟨before, b1, b2⟩ := h.past _ _ _ e k hk
      exact ⟨before, b1.trans ((List.suffix_append _ _).trans sub), b2⟩

theorem inv_nil : F.Inv n [] ([], []) :=
  ⟨by simp, rfl, Nat.zero_le _, by simp [Mirrors], by simp⟩
theorem inv_run (A : Prog C (fun _ => Option Bytes) α) :
    Leaves (fun r => F.Inv n r.1.2 r.2) ((A.serve F.answer []).serve (store S n) ([], [])) :=
  leaves_serve₂ (I := F.Inv n) (F.inv_step S n) A _ _ (F.inv_nil n)

variable {F S n} in
/-- With no forgery, a signature that is shown and verifies under an honest key was asked of it before, or the key had
leaked. -/
theorem Inv.clean {log st} (h : F.Inv n log st) (hf : ∀ i < n, ¬ Forged S i st) {c r early}
    (he : (c, r) :: early <:+ log) {pk m sig} (hs : .shown pk m sig ∈ F.shows c) (hv : S.verify pk m sig) {i}
    (hi : (F.keys log)[i]? = some pk) : F.Acted early (.sign i m) ∨ F.Acted early (.leak i) := by
  obtain ⟨before, b1, b2⟩ := h.past _ _ _ he _ hs
  rw [h.keys, List.getElem?_map] at hi
  obtain ⟨⟨pk', sk⟩, e, rfl⟩ := Option.map_eq_some_iff.1 hi
  have lt : i < n := (List.getElem?_eq_some_iff.1 e).1.trans_le h.cap
  by_contra hn
  refine hf i lt ⟨_, sk, m, sig, before, e, b1, hv, fun a => ?_, fun a => ?_⟩
  · rcases b2 _ a with ⟨_, _, _, e⟩ | a
    · cases e
    · exact hn (.inl a)
  · rcases b2 _ a with ⟨_, _, _, e⟩ | a
    · cases e
    · exact hn (.inr a)

end Front

/-- The union bound over the keys: an event that needs a forgery or a second event. -/
theorem union_bound {α : Type} (S : Suite) (n : ℕ) (p : Keyed α) (E B : α → Prop)
    (h : Leaves (fun r => E r.1 → (∃ i < n, Forged S i r.2) ∨ B r.1) (p.serve (store S n) ([], []))) :
    ex (p.serve (store S n) ([], [])) (fun r => ind (E r.1)) ≤
      ∑ i ∈ Finset.range n, wins S (forger S n i p) + ex (p.serve (store S n) ([], [])) fun r => ind (B r.1) := by
  calc _ ≤ ex (p.serve (store S n) ([], []))
        (fun r => ∑ i ∈ Finset.range n, ind (Forged S i r.2) + ind (B r.1)) := by
        refine ex_le_of_leaves h fun r hr => ?_
        by_cases e : E r.1
        · rcases hr e with ⟨i, hi, hf⟩ | hb
          · refine (ind_le_one _).trans (le_add_right ?_)
            rw [← ind_true hf]
            exact Finset.single_le_sum (f := fun i => ind (Forged S i r.2)) (fun _ _ => by simp)
              (Finset.mem_range.2 hi)
          · exact (ind_le_one _).trans (le_add_left (ind_true hb).ge)
        · exact (ind_false e).le.trans (by simp)
    _ ≤ _ := by
        rw [ex_add, ex_sum]
        gcongr
        exact forged_le S n _ p

end Consensus
