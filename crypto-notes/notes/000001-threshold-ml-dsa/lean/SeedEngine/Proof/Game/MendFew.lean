import SeedEngine.Statement.Simulator
/-! Programs whose calls name few distinct values. -/
noncomputable section
namespace SeedEngine.Setting.Few
open Common Finset Function Classical
variable {Q α β σ : Type} {R : Q → Type} {f : (c : Q) → R c → Option β} {m : ℕ}

theorem mono {p : Prog Q R α} {S T : Finset β} {n : ℕ} (h : Few f m p S) (hT : T ⊆ S) (hn : m ≤ n) : Few f n p T := by
  induction p generalizing S T with
  | ret a => exact ((card_le_card hT).trans h).trans hn
  | draw l k ih => exact fun b => ih b (h b) hT
  | ask c k ih => exact fun r => ih r (h r) (union_subset_union_left hT)

/-- A bound on the calls that name a value bounds the number of values. -/
theorem of_calls {o : Q → Bool} (ho : ∀ c r, (f c r).isSome → o c) {p : Prog Q R α} (hp : p.Calls o m) (S : Finset β) :
    Few f (#S + m) p S := by
  induction p generalizing S m with
  | ret a => exact Nat.le_add_right _ _
  | draw l k ih => exact fun b => ih b (hp b) S
  | ask c k ih =>
    refine fun r => (ih r (hp.2 r) _).mono Subset.rfl ?_
    have := hp.1
    cases e : f c r with
    | none => simp
    | some x =>
      have t : o c = true := ho c r (by simp [e])
      have := card_union_le S {x}
      simp only [t, Bool.toNat_true, Option.toFinset_some, card_singleton] at *
      omega

/-- An invariant that reads the values so far holds at the end, for few values. -/
theorem run {h : (c : Q) → σ → PMF (R c × σ)} {Inv : Finset β → σ → Prop}
    (hh : ∀ c s S, Inv S s → ∀ r ∈ (h c s).support, Inv (S ∪ (f c r.1).toFinset) r.2) {p : Prog Q R α} {S : Finset β}
    (hp : Few f m p S) {s : σ} (hs : Inv S s) : ∀ r ∈ (lawWith h p s).support, ∃ T, #T ≤ m ∧ Inv T r.2 := by
  induction p generalizing S s with
  | ret a => intro r hr; exact ⟨S, hp, by rwa [mem_lawWith_pure.1 hr]⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask c k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hp _) (hh c s S hs y hy) r hb

/-- A first part with no call that names a value adds none. -/
theorem bind {γ : Type} {o : Q → Bool} (ho : ∀ c r, (f c r).isSome → o c) {p : Prog Q R γ} (hp : p.Calls o 0) {k : γ → Prog Q R α}
    {S : Finset β} (hk : ∀ a, Few f m (k a) S) : Few f m (p >>= k) S := by
  induction p with
  | ret a => exact hk a
  | draw l g ih => exact fun b => ih b (hp b)
  | ask c g ih =>
    refine fun r => (ih r ((hp.2 r).mono (Nat.sub_le _ _))).mono ?_ le_rfl
    cases e : f c r with
    | none => simp
    | some x => simpa [ho c r (by simp [e])] using hp.1

/-- A program that names no value but `x` names one. -/
theorem only {x : β} {o : Q → Bool} (ho : ∀ c r y, f c r = some y → y ≠ x → o c) {p : Prog Q R α} (hp : p.Calls o 0) :
    Few f 1 p {x} := by
  induction p with
  | ret a => exact (card_singleton x).le
  | draw l g ih => exact fun b => ih b (hp b)
  | ask c g ih =>
    refine fun r => (ih r ((hp.2 r).mono (Nat.sub_le _ _))).mono ?_ le_rfl
    cases e : f c r with
    | none => simp
    | some y =>
      by_cases h : y = x
      · simp [h]
      · simpa [ho c r y e h] using hp.1

/-- At most `m` starts take at most `m` inputs. Other calls take none. -/
theorem taken {G : Setting} {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls (fun | .start .. => true | _ => false) m) :
    Few Call.taken m p ∅ := by
  simpa using of_calls (f := Call.taken) (fun c r h => by cases c <;> first | rfl | exact absurd h (by simp [Call.taken])) hp ∅

end SeedEngine.Setting.Few
