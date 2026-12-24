import MoulinCores.Witness.Wire.Coordinator
import Common.Tools.Coupled

/-! # Two runs of one program beside two hosts, as one joint draw -/
noncomputable section
namespace MoulinCores.Wire.Witness.Run
open Common Common.KeyOnly Finset Function Classical
variable {α β γ δ σ τ : Type}

/-- A joint draw with the two marginals, on pairs that meet `Rel`. -/
def Joint (Rel : α → β → Prop) (l : PMF α) (l' : PMF β) : Prop :=
  ∃ μ : PMF (α × β), μ.map Prod.fst = l ∧ μ.map Prod.snd = l' ∧ ∀ x ∈ μ.support, Rel x.1 x.2
namespace Joint
variable {Rel : α → β → Prop} {l : PMF α} {l' : PMF β}
theorem mono {Rel' : α → β → Prop} (h : Joint Rel l l') (i : ∀ a b, Rel a b → Rel' a b) : Joint Rel' l l' :=
  let ⟨μ, a, b, c⟩ := h; ⟨μ, a, b, fun x hx => i _ _ (c x hx)⟩
theorem of_map (φ : α → β) (h : ∀ a ∈ l.support, Rel a (φ a)) : Joint Rel l (l.map φ) :=
  ⟨l.map fun a => (a, φ a), by rw [PMF.map_comp]; exact PMF.map_id l, by rw [PMF.map_comp]; rfl, fun x hx => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact h a ha⟩
theorem pure {a : α} {b : β} (h : Rel a b) : Joint Rel (.pure a) (.pure b) :=
  PMF.pure_map (fun _ => b) a ▸ of_map (fun _ => b) fun _ ha => (PMF.mem_support_pure_iff ..).1 ha ▸ h
theorem bind {S : γ → δ → Prop} {f : α → PMF γ} {f' : β → PMF δ} (h : Joint Rel l l') (h' : ∀ a b, Rel a b → Joint S (f a) (f' b)) :
    Joint S (l.bind f) (l'.bind f') := by
  obtain ⟨μ, rfl, rfl, c⟩ := h
  let ν (x : α × β) : PMF (γ × δ) := if e : Rel x.1 x.2 then (h' _ _ e).choose else (f x.1).bind fun a => (f' x.2).map (a, ·)
  have n (x) : (ν x).map Prod.fst = f x.1 ∧ (ν x).map Prod.snd = f' x.2 := by
    simp only [ν]; split_ifs with e
    · exact ⟨(h' _ _ e).choose_spec.1, (h' _ _ e).choose_spec.2.1⟩
    · simp only [PMF.map_bind, PMF.map_comp]
      exact ⟨(congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _), (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const ..)⟩
  refine ⟨μ.bind ν, by simp only [PMF.map_bind, PMF.bind_map, n]; rfl, by simp only [PMF.map_bind, PMF.bind_map, n]; rfl, fun y hy => ?_⟩
  obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  simp only [ν, dif_pos (c x hx)] at hy
  exact (h' _ _ (c x hx)).choose_spec.2.2 y hy
theorem diag {Rel : α → α → Prop} (h : ∀ a ∈ l.support, Rel a a) : Joint Rel l l := by
  have := of_map (Rel := Rel) (l := l) id h
  rwa [PMF.map_id] at this
theorem same (l : PMF α) : Joint Eq l l := diag fun _ _ => rfl
theorem indep (h : ∀ a ∈ l.support, ∀ b ∈ l'.support, Rel a b) : Joint Rel l l' :=
  ⟨l.bind fun a => l'.map (a, ·), by
    simp only [PMF.map_bind, PMF.map_comp]; exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _), by
    simp only [PMF.map_bind, PMF.map_comp]; exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const ..), fun x hx => by
    obtain ⟨a, ha, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact h a ha b hb⟩
theorem right (h : Joint Rel l l') {b} (hb : b ∈ l'.support) : ∃ a ∈ l.support, Rel a b := by
  obtain ⟨μ, rfl, rfl, c⟩ := h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact ⟨x.1, (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩, c x hx⟩
theorem event (h : Joint Rel l l') {E : α → Prop} {E' : β → Prop} (i : ∀ a b, Rel a b → E a → E' b) :
    l.toOuterMeasure {a | E a} ≤ l'.toOuterMeasure {b | E' b} := by
  obtain ⟨μ, rfl, rfl, c⟩ := h
  rw [← mean_ind, ← mean_ind, mean_map, mean_map]
  exact mean_mono _ fun x hx => ind_mono (i _ _ (c x hx))
theorem map {S : γ → δ → Prop} (f : α → γ) (f' : β → δ) (h : Joint (fun a b => S (f a) (f' b)) l l') : Joint S (l.map f) (l'.map f') :=
  h.bind fun _ _ => pure
end Joint

/-! ## Programs whose calls the clerk can serve -/
variable {p : Profile} (c : p.Crew) (a₀ : Name)
/-- The reply with the parts left empty that the clerk does not read. -/
def blur : (x : Call p) → x.Reply → x.Reply
  | .act _ (.open ..), some (ψ, some (D, _)) => some (ψ, some (D, False, none))
  | .act _ (.release ..), some _ => some none
  | _, r => r
def Asks : Call p → Prop | .act _ (.ask _) => True | _ => False
def Passed : (x : Call p) → x.Reply → Prop | .act _ (.ask _), some (some _) => True | _, _ => False
/-- All requests name the crew `c`, and only the attempt `a₀` is released. -/
def Permits : Call p → Prop | .propose r => r.crew = c | .act n (.release i _) => (n, i) = a₀ | .act _ (.ask _) => False | _ => True
/-- The program calls the hash alone. -/
def Hashes : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Hashes (k b) | .ask (.inl _) k => ∀ r, Hashes (k r) | .ask (.inr _) _ => False
/-- The program asks for no verdict, and reads no part of a reply that is left empty. -/
def Calm : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Calm (k b) | .ask (.inl _) k => ∀ r, Calm (k r)
  | .ask (.inr x) k => Permits c a₀ x ∧ ∀ r, k r = k (blur x r) ∧ Calm (k r)
/-- Such a program may end with one call for a verdict. Then it calls the hash alone, and has no good result without a pass. -/
def Fine (Good : α → Prop) : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Fine Good (k b) | .ask (.inl _) k => ∀ r, Fine Good (k r)
  | .ask (.inr x) k => (Permits c a₀ x ∧ ∀ r, k r = k (blur x r) ∧ Fine Good (k r)) ∨
      (Asks x ∧ (∀ r, Hashes (k r)) ∧ ∀ r, ¬ Passed x r → ∃ a, k r = .ret a ∧ ¬ Good a)

variable {c a₀}
theorem Calm.bind {m : Adversary p α} {f : α → Adversary p β} (h : Calm c a₀ m) (h' : ∀ a, Calm c a₀ (f a)) : Calm c a₀ (m >>= f) := by
  induction m with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ⟨congrArg (· >>= f) (h.2 r).1, ih r (h.2 r).2⟩⟩
theorem Calm.fine {Good : β → Prop} {m : Adversary p α} {f : α → Adversary p β} (h : Calm c a₀ m) (h' : ∀ a, Fine c a₀ Good (f a)) :
    Fine c a₀ Good (m >>= f) := by
  induction m with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact .inl ⟨h.1, fun r => ⟨congrArg (· >>= f) (h.2 r).1, ih r (h.2 r).2⟩⟩
theorem Calm.call {x : Call p} (hx : Permits c a₀ x) {f : x.Reply → α} (hf : ∀ r, f r = f (blur x r)) :
    Calm c a₀ (f <$> call (R := Two (fun _ => Out) Call.Reply) (.inr x)) := ⟨hx, fun r => ⟨congrArg Prog.ret (hf r), trivial⟩⟩
theorem Calm.forM {ι : Type} {f : ι → Adversary p Unit} (h : ∀ j, Calm c a₀ (f j)) (l : List ι) : Calm c a₀ (l.forM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j).bind fun _ => ih
theorem Calm.mapM {ι : Type} {f : ι → Adversary p α} (h : ∀ j, Calm c a₀ (f j)) (l : List ι) : Calm c a₀ (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => trivial

section Mirror
variable {I : (x : Bytes ⊕ Call p) → σ → PMF (Two (fun _ => Out) Call.Reply x × σ)}
  {K : (x : Bytes ⊕ Call p) → τ → PMF (Two (fun _ => Out) Call.Reply x × τ)} {H : Bytes → Out}
theorem Hashes.joint (hI : ∀ z s, I (.inl z) s = .pure (H z, s)) (hK : ∀ z t, K (.inl z) t = .pure (H z, t)) {A : Adversary p α} (h : Hashes A)
    (s : σ) (t : τ) : Joint (fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) (lawWith I A s) (lawWith K A t) := by
  induction A with
  | ret a => exact .pure ⟨rfl, rfl, rfl⟩
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _)
    · exact h.elim
/-- Step by step, the two runs keep `Rel`. At the call for a verdict they keep `Last`, and agree on a pass. -/
theorem mirror {Rel Last : σ → τ → Prop} {Good : α → Prop} (hI : ∀ z s, I (.inl z) s = .pure (H z, s)) (hK : ∀ z t, K (.inl z) t = .pure (H z, t))
    (last : ∀ s t, Rel s t → Last s t)
    (step : ∀ x s t, Permits c a₀ x → Rel s t → Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    (ask : ∀ x s t, Asks x → Rel s t → Joint (fun r r' => (Passed x r.1 → r'.1 = r.1) ∧ Last r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {A : Adversary p α} (h : Fine c a₀ Good A) {s : σ} {t : τ} (i : Rel s t) :
    Joint (fun r r' => (Good r.1 → r'.1 = r.1) ∧ Last r.2 r'.2) (lawWith I A s) (lawWith K A t) := by
  induction A generalizing s t with
  | ret a => exact .pure ⟨fun _ => rfl, last _ _ i⟩
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b) i
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _) i
    · rcases h with ⟨hx, h⟩ | ⟨hx, h, h'⟩
      · refine (step x s t hx i).bind fun r r' ⟨e, i'⟩ => ?_
        have := ih r.1 (h r.1).2 i'
        rw [e, ← (h r.1).1]; exact this
      · refine (ask x s t hx i).bind fun r r' ⟨e, i'⟩ => ?_
        by_cases b : Passed x r.1
        · rw [e b]
          exact ((h r.1).joint hI hK r.2 r'.2).mono fun _ _ ⟨e₁, e₂, e₃⟩ => ⟨fun _ => e₁.symm, e₂ ▸ e₃ ▸ i'⟩
        · obtain ⟨a, ea, na⟩ := h' r.1 b
          refine .indep fun u hu u' hu' => ?_
          rw [ea] at hu
          obtain rfl := mem_lawWith_pure.1 hu
          obtain ⟨-, -, -, -, e₃⟩ := ((h r'.1).joint hI hK r.2 r'.2).right hu'
          exact ⟨fun g => (na g).elim, e₃ ▸ i'⟩
end Mirror

end MoulinCores.Wire.Witness.Run
