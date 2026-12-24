import Pingo.Game.Inner.Base

/-! # Pingo: a host on each kind of call

A guarded host on a call of the hash, on a refused call and on an allowed call, for any host below the rules and for the stages. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Coin Relation
open scoped ENNReal
variable {Γ : Family}

section Any
variable {Q σ τ : Type} {R : Q → Type} {g : (y : Q) → τ → PMF (R y × τ)} {C : Finset (Party Γ)} {hash : Bytes → Common.Prog Q R Out}
  {look : σ → Tapes Γ × (Dig → Serial → Serial → Option Challenge)} {host : Ledger Γ → (x : Inner Γ) → σ → Common.Prog Q R (x.Ans × σ)}
  {l : Ledger Γ} {f : Prop} {s : σ} {t : τ} {x : Inner Γ}
theorem guarded_hash (y : Bytes) (u : Ledger Γ × Prop × σ) :
    under g (guarded C hash look host) (.inl y) (u, t) = (lawWith g (hash y) t).map fun r => (r.1, u, r.2) := by
  simp only [under, guarded, lawWith_map, PMF.map_comp]; rfl
theorem guarded_refused (h : ¬ l.Allows C (look s).1 (look s).2 x) :
    under g (guarded C hash look host) (.inr x) ((l, f, s), t) = .pure (Classical.arbitrary _, (l, True, s), t) := by
  simp only [under, guarded, if_neg h, lawWith_pure, PMF.pure_map]
theorem guarded_allowed (h : l.Allows C (look s).1 (look s).2 x) :
    under g (guarded C hash look host) (.inr x) ((l, f, s), t) =
      (lawWith g (host l x s) t).map fun r => (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2), r.2) := by
  simp only [under, guarded, if_pos h, lawWith_map, PMF.map_comp]; rfl
/-- The three ways in which a guarded host moves. -/
theorem guarded_cases {z : Bytes ⊕ Inner Γ} {w : (Ledger Γ × Prop × σ) × τ} {r} (hr : r ∈ (under g (guarded C hash look host) z w).support) :
    (r.2.1.1 = w.1.1 ∧ r.2.1.2.2 = w.1.2.2) ∨ ∃ (x : Inner Γ) (a : x.Ans), z = .inr x ∧ HEq r.1 a ∧
      w.1.1.Allows C (look w.1.2.2).1 (look w.1.2.2).2 x ∧ r.2.1.1 = ⟨x, a⟩ :: w.1.1 ∧
      ((a, r.2.1.2.2), r.2.2) ∈ (lawWith g (host w.1.1 x w.1.2.2) w.2).support := by
  obtain ⟨⟨l, f, s⟩, t⟩ := w
  rcases z with y | x
  · rw [guarded_hash, PMF.mem_support_map_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr; exact .inl ⟨rfl, rfl⟩
  by_cases h : l.Allows C (look s).1 (look s).2 x
  · rw [guarded_allowed h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, hv, rfl⟩ := hr; exact .inr ⟨x, v.1.1, rfl, HEq.rfl, h, rfl, hv⟩
  · rw [guarded_refused h, PMF.mem_support_pure_iff] at hr
    subst hr; exact .inl ⟨rfl, rfl⟩
/-- A property of the ledger and the state that each allowed call keeps is kept by the guarded host. -/
theorem guarded_keeps {I : Ledger Γ → σ → Prop} (k : ∀ l s t x, I l s → l.Allows C (look s).1 (look s).2 x →
      ∀ r ∈ (lawWith g (host l x s) t).support, I (⟨x, r.1.1⟩ :: l) r.1.2) (z : Bytes ⊕ Inner Γ) (w : (Ledger Γ × Prop × σ) × τ)
    (hw : I w.1.1 w.1.2.2) : ∀ r ∈ (under g (guarded C hash look host) z w).support, I r.2.1.1 r.2.1.2.2 := fun r hr => by
  rcases guarded_cases hr with ⟨e, e'⟩ | ⟨x, a, -, -, h, e, m⟩
  · rwa [e, e']
  · rw [e]; exact k _ _ _ x hw h _ m
end Any

/-- The random oracle of FIPS 204's hash. -/
abbrev fipsRo := ro fun _ : Bytes => unif Out
section Stage
variable {n : ℕ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {f : Prop} {s : St Γ} {t : Fips}
  {x : Inner Γ}
theorem hostAt_hash (y : Bytes) (w : Whole Γ) : hostAt n C key part (.inl y) w = (fipsRo y w.2).map fun r => (r.1, w.1, r.2) := by
  rw [hostAt, guarded_hash, lawWith_call]
theorem hostAt_refused (h : ¬ l.Allows C s.tapes s.pick x) :
    hostAt n C key part (.inr x) ((l, f, s), t) = .pure (Classical.arbitrary _, (l, True, s), t) := guarded_refused h
theorem hostAt_allowed (h : l.Allows C s.tapes s.pick x) : hostAt n C key part (.inr x) ((l, f, s), t) =
    (lawWith fipsRo (stage C key part n l x s) t).map fun r => (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2), r.2) := guarded_allowed h
theorem mean_hostAt_hash (y : Bytes) (w : Whole Γ) (φ) :
    mean (hostAt n C key part (.inl y) w) φ = mean (fipsRo y w.2) fun r => φ (r.1, w.1, r.2) := by rw [hostAt_hash, mean_map]
theorem mean_hostAt_refused (h : ¬ l.Allows C s.tapes s.pick x) (φ) :
    mean (hostAt n C key part (.inr x) ((l, f, s), t)) φ = φ (Classical.arbitrary _, (l, True, s), t) := by
  rw [hostAt_refused h, mean_pure]
theorem mean_hostAt_allowed (h : l.Allows C s.tapes s.pick x) (φ) : mean (hostAt n C key part (.inr x) ((l, f, s), t)) φ =
    mean (lawWith fipsRo (stage C key part n l x s) t) fun r => φ (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2), r.2) := by
  rw [hostAt_allowed h, mean_map]
theorem hostAt_keeps {I : Ledger Γ → St Γ → Prop} (k : ∀ l s t x, I l s → l.Allows C s.tapes s.pick x →
      ∀ r ∈ (lawWith fipsRo (stage C key part n l x s) t).support, I (⟨x, r.1.1⟩ :: l) r.1.2) (z : Bytes ⊕ Inner Γ) (w : Whole Γ)
    (hw : I w.1.1 w.1.2.2) : ∀ r ∈ (hostAt n C key part z w).support, I r.2.1.1 r.2.1.2.2 := by
  unfold hostAt
  exact guarded_keeps (I := I) (look := fun s : St Γ => (s.tapes, s.pick)) (host := stage C key part n) (g := fipsRo) (hash := call) k z w hw
end Stage

/-! ## What all results of a program meet -/
section Ends
variable {Q α β τ : Type} {R : Q → Type}
/-- Each result of the program that has a chance meets `P`, under all answers. -/
def Ends (P : α → Prop) : Common.Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Ends P (k b)
  | .ask _ k => ∀ v, Ends P (k v)
namespace Ends
variable {P P' : α → Prop} {S : β → Prop}
theorem law {g : (y : Q) → τ → PMF (R y × τ)} {p : Common.Prog Q R α} (h : Ends P p) (t : τ) : ∀ r ∈ (lawWith g p t).support, P r.1 := by
  induction p generalizing t with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, m, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b m) t r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (h _) _ r hb
theorem all (h : ∀ a, P a) (p : Common.Prog Q R α) : Ends P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem pure {a : α} (h : P a) : Ends P (pure a : Common.Prog Q R α) := h
theorem sample {p : PMF α} (h : ∀ a ∈ p.support, P a) : Ends P (sample p : Common.Prog Q R α) := h
theorem bind {p : Common.Prog Q R α} {k : α → Common.Prog Q R β} (h : Ends P p) (hk : ∀ a, P a → Ends S (k a)) : Ends S (p >>= k) := by
  induction p with
  | ret a => exact hk a h
  | draw l _ ih => exact fun b m => ih b (h b m)
  | ask x _ ih => exact fun v => ih v (h v)
theorem seq (p : Common.Prog Q R α) {k : α → Common.Prog Q R β} (hk : ∀ a, Ends S (k a)) : Ends S (p >>= k) :=
  (all (P := fun _ => True) (fun _ => trivial) p).bind fun a _ => hk a
theorem map {p : Common.Prog Q R α} {j : α → β} (h : Ends (fun a => S (j a)) p) : Ends S (j <$> p) := h.bind fun _ h => h
theorem map_all (p : Common.Prog Q R α) {j : α → β} (h : ∀ a, S (j a)) : Ends S (j <$> p) := (all h p).map
theorem mono {p : Common.Prog Q R α} (h : Ends P p) (i : ∀ a, P a → P' a) : Ends P' p := by
  simpa using h.bind (k := Pure.pure) (S := P') i
theorem ite {c : Prop} [Decidable c] {p p' : Common.Prog Q R α} (h : c → Ends P p) (h' : ¬ c → Ends P p') : Ends P (if c then p else p') := by
  split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {p : Common.Prog Q R α} {k : β → Common.Prog Q R α} (h : o = none → Ends P p)
    (h' : ∀ b, o = some b → Ends P (k b)) : Ends P (o.elim p k) := by
  cases o; exacts [h rfl, h' _ rfl]
theorem foldlM {k : α → β → Common.Prog Q R α} (h : ∀ a b, P a → Ends P (k a b)) (l : List β) {a : α} (ha : P a) :
    Ends P (l.foldlM k a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b ha).bind fun _ => ih
end Ends
end Ends
end Pingo.Game
