import SeedEngine.Specified.Proof.RealCountsLayer
import SeedEngine.Specified.Proof.RealFitCalls
import SeedEngine.Keyed.Proof.EachKey
/-! The calls of the solvers for the engine as specified. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed.Proof
set_option linter.unusedSectionVars false

section Tools
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem realVia_add {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {k₁ k₂ m₁ m₂ : ℕ}
    (hg : ∀ x, (g x).Calls o' (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) {p : Prog Q R α} (h₁ : p.Calls o₁ m₁) (h₂ : p.Calls o₂ m₂) :
    (p.via g).Calls o' (k₁ * m₁ + k₂ * m₂) := by
  have := Prog.Calls.serve_sum (o' := o') (univ : Finset (Fin 2)) ![o₁, o₂] ![k₁, k₂] (h := fun x (s : Unit) => (·, s) <$> g x)
    (fun x _ => by simpa only [Fin.sum_univ_two, Matrix.cons_val] using (hg x).map) (p := p) (m := ![m₁, m₂])
    (fun i _ => by fin_cases i; exacts [h₁, h₂]) ()
  rw [serve_still] at this
  simpa only [Fin.sum_univ_two, Matrix.cons_val] using this.of_map

theorem realFold_zero {o : Q → Bool} {f : σ → α → Prog Q R σ} (h : ∀ s a, (f s a).Calls o 0) :
    ∀ (l : List α) (s : σ), (l.foldlM f s).Calls o 0
  | [], _ => trivial
  | a :: l, s => .bind (a := 0) (b := 0) (h s a) fun t => realFold_zero h l t

theorem realFold_keeps {J : σ → Prop} {f : σ → α → Prog Q R σ} (h : ∀ s a, J s → Common.Leaves J (f s a)) :
    ∀ (l : List α) (s : σ), J s → Common.Leaves J (l.foldlM f s)
  | [], _, hs => hs
  | a :: l, s, hs => Ends.bind (h s a hs) fun t ht => realFold_keeps h l t ht
end Tools

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {C : Finset G.Sets}
  {F : S.short.Fn} {α : Type}

section Taking
variable {J : G.Real → Prop} (keep : ∀ c s, J s → Common.Leaves (fun r => J r.2) (asks X c s))
include keep

theorem realTaking_keeps (c : G.Call) {s : G.Real} (hs : J s) : Common.Leaves (fun r => J r.2) (taking X I c s) := by
  have base := keep c s hs
  cases c with
  | reply i n e y =>
    simp only [taking]
    split
    · next L _ =>
      exact Ends.bind (realFold_keeps (fun s _ hs => Ends.map' (keep _ s hs) fun _ => id) _ s hs) fun t ht =>
        keep (.reply i n (I.fill L.req.prog i (L.view.len + 1) L.sent e) y) t ht
    · exact base
  | _ => exact base

/-- Private replies make no call, so a step makes the calls of one step in query form. -/
theorem realTaking_calls {o : G.Ask → Bool} {n : G.Call → ℕ} (hr : ∀ i k e e' y, n (.reply i k e y) = n (.reply i k e' y))
    (h : ∀ c s, J s → (asks X c s).Calls o (n c)) (c : G.Call) {s : G.Real} (hs : J s) : (taking X I c s).Calls o (n c) := by
  have base := h c s hs
  cases c with
  | reply i k e y =>
    simp only [taking]
    split
    · refine (Ends.calls (a := 0) (realFold_keeps (fun s _ hs => Ends.map' (keep _ s hs) fun _ => id) _ s hs)
        (realFold_zero (fun s y => .map ?_) _ s) fun t ht => h (.reply ..) t ht).mono (by rw [zero_add, hr])
      simp only [asks, engine]
      split <;> trivial
    · exact base
  | _ => exact base
end Taking

/-- Reading a stream makes one call for each page. -/
theorem realLengthen_calls (l : S.short.Label) (a : S.short.Ans l) {b : ℕ} (hb : ∀ l, ∑ k, (S.reach l).count k ≤ b) :
    (S.lengthen l a).Calls (fun _ => true) b := by
  rcases l with u | y
  all_goals exact .map ((realPages_calls (a := 1) (fun _ _ => le_rfl) _ _).mono ((mul_one _).trans_le (hb _)))

theorem realLengthen_zero {u : G.Use} (hu : hopsSeeds (.inr u) = false) (a : S.short.Ans (.inl u)) :
    (S.lengthen (.inl u) a).Calls (fun _ => true) 0 := by
  refine .map ((realPages_calls (a := 1) (fun _ _ => le_rfl) _ _).mono (le_of_eq ?_))
  have e : (S.reach (.inl u)).keys = 0 := by_contra fun c => by
    obtain ⟨n, U, rfl⟩ := S.seeds u c
    cases hu
  rw [mul_one]
  exact sum_eq_zero fun k _ => (e ▸ k : Fin 0).elim0

theorem realExpand_calls (z : G.Hash) {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) : (Y.expand z).Calls (fun _ => true) (1 + b) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  · exact (Prog.Calls.call_one _).mono (Nat.le_add_right ..)
  · exact .map ((Prog.Calls.call_one _).mono (Nat.le_add_right ..))
  · exact .bind (.call_one _) fun κ => .map ((realPages_calls (a := 1) (fun _ _ => le_rfl) _ _).mono ((mul_one _).trans_le hb))
  · exact .map ((Prog.Calls.call_one _).mono (Nat.le_add_right ..))
  · exact (Prog.Calls.call_one _).mono (Nat.le_add_right ..)

variable (S) in
/-- A call of the hash by a solver. -/
abbrev realCountHash (z : Y.Raw) : S.Solving (Y.Ans z) := call (R := Two Y.Ans S.short.Ans) (.inl z)

variable (C F) in
/-- The answer of the keyed function under a label. -/
abbrev realCountUnder (o : Option S.short.Named) (l : S.short.Label) : S.Solving (S.short.Ans l) :=
  if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l)
  else pure ((o.getD (Classical.arbitrary _)).at F l)

/-- A call of the engine does nothing, or it is a step. -/
theorem realOpened_run (c : G.Call) (s : G.Real × Option S.short.Named) : (∃ a, opened X I C F (.run c) s = pure (a, s)) ∨
    opened X I C F (.run c) s = (fun o => (o.1, o.2, s.2)) <$> step X I S (realCountHash S) (fun _ => realCountUnder C F s.2) c s.1 := by
  cases c <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩

theorem realVia_hash {β : Type} {o : Y.Raw ⊕ S.short.Label → Bool} (h : ∀ z, o (.inl z) = false) (p : Y.Code β) :
    (p.via (realCountHash S)).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => .call_zero (h z) _) (.none p 0)

theorem realVia_left {β : Type} {p : Y.Code β} {n : ℕ} (h : p.Calls (fun _ => true) n) : (p.via (realCountHash S)).Calls Sum.isLeft n :=
  calls_via_one (fun _ => .call_one _) h

theorem realUnder_calls (o' : Y.Raw ⊕ S.short.Label → Bool) (o : Option S.short.Named) (l : S.short.Label) :
    (realCountUnder C F o l).Calls o' (o' (.inr l)).toNat := .ite (.call _) trivial

theorem realOpened_reads (a : G.KeyName) (c : S.Act) (s : G.Real × Option S.short.Named) :
    (opened X I C F c s).Calls (Sum.elim (fun _ => false) fun l => S.short.keyOf l = a) (perKey a * c.reads.toNat) := by
  cases c with
  | run c =>
    rcases realOpened_run (X := X) (I := I) (C := C) (F := F) c s with ⟨_, e⟩ | e <;> rw [e]
    · trivial
    refine (calls_via_one (fun x => ?_) (realTaking_calls (J := fun _ => True) (fun _ _ _ => Ends.triv _)
      (n := fun c => if c.reads then perKey a else 0) (fun _ _ _ _ _ => rfl) (fun c s _ => stepReads G X c s a) c trivial)).map.mono ?_
    · rcases x with z | ⟨j, P, u⟩
      · exact realVia_hash (fun _ => rfl) _
      · exact .map (.bind (b := 0) (realUnder_calls ..) fun _ => realVia_hash (fun _ => rfl) _)
    · simp only [Act.reads]
      cases c.reads <;> simp
  | draw i z => exact .map (.ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) trivial)
  | fix k => trivial
  | read b x =>
    refine .map (.bind_le (b := 0) (realUnder_calls ..) (fun _ => realVia_hash (fun _ => rfl) _) ((Bool.toNat_le _).trans ?_))
    rcases a with _ | _ | _ <;> simp [Act.reads, perKey]
  | hash z => exact .map (.call_zero rfl _)
  | clock i n u =>
    refine .map (clocked_calls (.bind_le (b := 0) (realUnder_calls ..) (fun _ => realVia_hash (fun _ => rfl) _) ((Bool.toNat_le _).trans ?_)))
    rcases a with _ | _ | _ <;> simp [Act.reads, perKey]

theorem realOpened_inv (c : S.Act) (s : G.Real × Option S.short.Named) (hs : Inv X s.1) :
    Common.Leaves (fun r => Inv X r.2.1) (opened X I C F c s) := by
  cases c with
  | run c =>
    rcases realOpened_run (X := X) (I := I) (C := C) (F := F) c s with ⟨_, e⟩ | e <;> rw [e]
    · exact hs
    · exact Ends.map' (Ends.via (realTaking_keeps (J := Inv X) (fun c _ h => inv_asks h c) c hs) _) fun _ => id
  | draw i z =>
    have k := inv_engine hs (.draw i)
    refine Ends.map' (P := fun r => Inv X r.2) ?_ fun _ => id
    simp only [engine] at k
    unfold salted
    split_ifs at k ⊢
    exacts [fun _ a => k a, hs]
  | fix k => exact hs.dressed s.1.hid fun _ => rfl
  | read b x => exact Ends.map _ fun _ => hs
  | hash z => exact Ends.map _ fun _ => hs
  | clock i n u => exact Ends.map _ fun _ => hs

/-- Calls of the hash, steps of honest parties, and salts. -/
abbrev realHashes : G.Call → Bool := fun | .hash _ => true | _ => false
@[inherit_doc realHashes] abbrev realSteps : G.Call → Bool := fun | .start .. | .join .. | .reply .. => true | _ => false
@[inherit_doc realHashes] abbrev realDraws : G.Call → Bool := fun | .draw _ => true | _ => false

theorem realExposed_hashes (hX : X.Shaped) {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) (hl : ∀ l, ∑ k, (S.reach l).count k ≤ b)
    {A : S.Holder α} {N : Counts} {p m : ℕ} (hN : Keeps A N p m) :
    (exposed X I C F A).Calls Sum.isLeft ((1 + b) * N.calls G + b * Fintype.card G.Sets * m + N.salts + p) := by
  let w := 2 + (Fintype.card G.H + 1) * parts G.deep
  have := calls_serve_inv (o' := Sum.isLeft) (univ : Finset (Fin 5))
    ![Act.mark realHashes, Act.mark realSteps, Act.reads, Act.mark realDraws, Act.hashes]
    ![1 + b, (1 + b) * w, b * Fintype.card G.Sets, 1, 1] (I := fun s => Inv X s.1) (h := opened X I C F) (fun c s hs => ?_)
    realOpened_inv (p := A) (m := ![N.hashes, N.steps, m, N.salts, p])
    (fun i _ => by fin_cases i; exacts [hN.1.1, hN.1.2.1, hN.2.2, hN.1.2.2.1, hN.2.1])
    (s := (.first (Classical.arbitrary _), none)) (Inv.first _)
  · refine this.map.mono (le_of_eq ?_)
    simp only [Fin.sum_univ_five, Matrix.cons_val, Counts.calls, w]
    ring
  simp only [Fin.sum_univ_five, Matrix.cons_val]
  cases c with
  | run c =>
    rcases realOpened_run (X := X) (I := I) (C := C) (F := F) c s with ⟨_, e⟩ | e <;> rw [e]
    · trivial
    refine (realVia_add (k₁ := 1 + b) (k₂ := b) (fun x => ?_)
      (realTaking_calls (J := Inv X) (fun c _ h => inv_asks h c) (n := fun c => (realHashes c).toNat + w * (realSteps c).toNat)
        (fun _ _ _ _ _ => rfl) (fun c _ h => asks_hashes' hX h c) c hs)
      (realTaking_calls (J := Inv X) (fun c _ h => inv_asks h c) (n := fun c => Fintype.card G.Sets * c.reads.toNat)
        (fun _ _ _ _ _ => rfl) (fun c s _ => realAsks_seeds c s) c hs)).map.mono ?_
    · rcases x with z | ⟨j, P, u⟩
      · exact (realVia_left (realExpand_calls z hb)).mono (by simp)
      · refine .map (.bind_le (a := 0) (b := b * (hopsSeeds (.inr u)).toNat) (realUnder_calls ..) (fun a => realVia_left ?_) (by simp))
        cases e : hopsSeeds (.inr u)
        · exact realLengthen_zero e a
        · exact (realLengthen_calls _ a hl).mono (mul_one _).ge
    · simp only [Act.mark, Act.reads, mul_add, ← mul_assoc]
      omega
  | draw i z => exact .map (.ite (fun _ => ⟨by simp [Act.mark, Act.reads, Act.hashes], fun _ => trivial⟩) trivial)
  | fix k => trivial
  | read a x =>
    refine .map (.bind_le (a := 0) (b := b) (realUnder_calls ..) (fun a => realVia_left (realLengthen_calls _ a hl)) ?_)
    have : b ≤ b * Fintype.card G.Sets := Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.2 ⟨G.plus⟩)
    simp only [Act.reads, Bool.toNat_true, mul_one]
    omega
  | hash z => exact .map ((Prog.Calls.call_one _).mono (by simp [Act.hashes]))
  | clock i n u =>
    refine .map (clocked_calls (.bind_le (a := 0) (b := b) (realUnder_calls ..) (fun a => realVia_left (realLengthen_calls _ a hl)) ?_))
    have : b ≤ b * Fintype.card G.Sets := Nat.le_mul_of_pos_right _ (Fintype.card_pos_iff.2 ⟨G.plus⟩)
    simp only [Act.reads, Bool.toNat_true, mul_one]
    omega

theorem queries : Queries := fun G _ Y S X I C F T a A N p m hN => by
  have kc := keyCalls _ _ _ _ _ _ F S.short.keyOf T (hiddenKeys C) a (exposed X I C F A)
  refine ⟨(kc 0).1.of_le fun x => by cases x <;> simp, (kc _).2.1 (Prog.Calls.of_le (fun x => by cases x <;> simp)
    (Prog.Calls.serve (realOpened_reads a) hN.2.2 _).map), fun hX b hb hl => (kc _).2.2 (realExposed_hashes hX hb hl hN)⟩

end SeedEngine.Specified.Proof
