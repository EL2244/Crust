import GyreHelped.Proof.Blame.SimDefs
import GyreHelped.Proof.Layer.Abs
/-! # Public blame, simulation: the game against parties that accept only opened sums

With `oEngine` an honest signer also asks that a sum equal the opened row. The parties then act as in the game, step by step,
until a sum whose tags pass is not the opened one. There the signer drops the batch with a statement whose tag passes its
own test (`BadO`), and that statement stays. So an event of the game is at most as likely as the same event with
`oEngine`, plus the chance of `BadO`. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section UntilBad
variable {Q α σ τ : Type} {R : Q → Type}

/-- **Identical until bad, through a map of states.** At each call the second host either answers as the first, read through
`abs`, or leads to a bad state, and under it a bad state stays bad. Then a test of the end under the first host is at most
the same test under the second plus the chance that the second ends bad. -/
theorem mean_lawWith_abs_until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : τ → σ)
    {Bad : τ → Prop}
    (agree : ∀ x u, h x (abs u) = (h' x u).map (fun v => (v.1, abs v.2)) ∨ ∀ v ∈ (h' x u).support, Bad v.2)
    (stays : ∀ x u, Bad u → ∀ v ∈ (h' x u).support, Bad v.2) (p : Prog Q R α) (u : τ) {F : α × σ → ℝ≥0∞}
    (h1 : ∀ v, F v ≤ 1) :
    mean (lawWith h p (abs u)) F ≤
      mean (lawWith h' p u) (fun v => F (v.1, abs v.2)) + mean (lawWith h' p u) fun v => ind (Bad v.2) := by
  rw [← mean_add]
  have bad_end : ∀ (p : Prog Q R α) u, Bad u → 1 ≤ mean (lawWith h' p u) (fun v => F (v.1, abs v.2) + ind (Bad v.2)) :=
    fun p u hu => le_mean _ fun v hv => (ind_pos (lawWith_inv (Inv := Bad) stays p hu v hv)).symm.le.trans le_add_self
  induction p generalizing u with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b u
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases agree x u with e | hb
    · rw [e, mean_map]
      exact mean_mono _ fun v _ => ih v.1 v.2
    · exact (mean_le_one _ fun v => mean_le_one _ h1).trans (le_mean _ fun v hv => bad_end _ v.2 (hb v hv))
end UntilBad

section Keeps
/-- A signer's certificate is a sum statement whose tag passes that signer's test. -/
def Passed (st : State N r) : Prop := ∃ b a B t i row c M tag, find st b a = some (B, t) ∧
  B.cert (some i) = some (.sum b a row c i M tag) ∧ tag = sumTag B t i row c M

/-- An honest signer of a batch dropped it with a sum statement whose tag passes its own test. -/
def BadO (Γ : Setting N) (st : State N r) : Prop := ∃ b a B t i row c M tag, find st b a = some (B, t) ∧ i ∈ B.S \ Γ.C ∧
  B.cert (some i) = some (.sum b a row c i M tag) ∧ tag = sumTag B t i row c M

/-- The batch `B'` keeps the signers, coins, public values and certificates of `B`, and those of each of its attempts. -/
def BKeeps (B B' : Batch N r) : Prop := B'.S = B.S ∧ B'.sg = B.sg ∧ B'.pub = B.pub ∧
  (∀ v x, B.cert v = some x → B'.cert v = some x) ∧
  ∀ (a : ℕ) t, B.attempts[a]? = some t → ∃ t', B'.attempts[a]? = some t' ∧ t'.sg = t.sg ∧ t'.pub = t.pub

/-- Each batch of `st` is kept in `st'`. -/
def Keeps (st st' : State N r) : Prop := ∀ (b : ℕ) B, st[b]? = some B → ∃ B', st'[b]? = some B' ∧ BKeeps B B'

theorem BKeeps.refl (B : Batch N r) : BKeeps B B := ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ t h => ⟨t, h, rfl, rfl⟩⟩
theorem Keeps.refl (st : State N r) : Keeps st st := fun _ B h => ⟨B, h, .refl B⟩

theorem keeps_set {st : State N r} {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (h : BKeeps B B') :
    Keeps st (st.set b B') := by
  intro b₀ B₀ h₀
  by_cases e : b = b₀
  · subst e; rw [hb] at h₀; cases h₀
    exact ⟨B', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1, h⟩
  · exact ⟨B₀, by rw [List.getElem?_set_ne e]; exact h₀, .refl B₀⟩

theorem keeps_append (st : State N r) (B : Batch N r) : Keeps st (st ++ [B]) := fun _ B₀ h₀ =>
  ⟨B₀, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₀).1]; exact h₀, .refl B₀⟩

theorem bkeeps_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) (hsg : t'.sg = t.sg)
    (hpub : t'.pub = t.pub) : BKeeps B (B.put a t') := by
  refine ⟨rfl, rfl, rfl, fun _ _ h => h, fun a₀ t₀ h₀ => ?_⟩
  rw [put_get ha]
  by_cases e : a = a₀
  · subst e; rw [ha] at h₀; cases h₀; exact ⟨t', if_pos rfl, hsg, hpub⟩
  · exact ⟨t₀, by rw [if_neg e]; exact h₀, rfl, rfl⟩

theorem bkeeps_cert {B : Batch N r} {v : Party N} (hv : B.cert v = none) (x : Stmt N r) :
    BKeeps B { B with cert := update B.cert v (some x) } := by
  refine ⟨rfl, rfl, rfl, fun w y h => ?_, fun _ t h => ⟨t, h, rfl, rfl⟩⟩
  have e : w ≠ v := by rintro rfl; rw [hv] at h; cases h
  show update B.cert v (some x) w = some y
  rw [update_of_ne e]; exact h

theorem bkeeps_append (B : Batch N r) (t : Attempt N r) : BKeeps B { B with attempts := B.attempts ++ [t] } :=
  ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ t₀ h =>
    ⟨t₀, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, rfl, rfl⟩⟩

theorem Passed.keeps {st st' : State N r} (h : Passed st) (hk : Keeps st st') : Passed st' := by
  obtain ⟨b, a, B, t, i, row, c, M, tag, hf, hc, ht⟩ := h
  obtain ⟨hb, ha⟩ := find_some hf
  obtain ⟨B', hb', hS, hsg, hpub, hcert, hatt⟩ := hk b B hb
  obtain ⟨t', ha', hsg', hpub'⟩ := hatt a t ha
  refine ⟨b, a, B', t', i, row, c, M, tag, find_of hb' ha', hcert _ _ hc, ?_⟩
  rw [ht]; unfold sumTag; rw [hS, hsg, hpub, hsg', hpub']

theorem BadO.keeps {Γ : Setting N} {st st' : State N r} (h : BadO Γ st) (hk : Keeps st st') : BadO Γ st' := by
  obtain ⟨b, a, B, t, i, row, c, M, tag, hf, hi, hc, ht⟩ := h
  obtain ⟨hb, ha⟩ := find_some hf
  obtain ⟨B', hb', hS, hsg, hpub, hcert, hatt⟩ := hk b B hb
  obtain ⟨t', ha', hsg', hpub'⟩ := hatt a t ha
  refine ⟨b, a, B', t', i, row, c, M, tag, find_of hb' ha', by rw [hS]; exact hi, hcert _ _ hc, ?_⟩
  rw [ht]; unfold sumTag; rw [hS, hsg, hpub, hsg', hpub']

variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
  (E : Engine Q R N r σ)

/-- **Under any engine, each step keeps the batches**, their coins, public values and certificates. -/
theorem parties_keeps (x : Q₀ ⊕ Ask N r) (z : State N r × σ) : Leaves (fun v => Keeps z.1 v.2.1) (parties up Γ E x z) := by
  obtain ⟨st, e⟩ := z
  have k0 : Keeps st st := .refl st
  rcases x with y | x
  · exact leaves_map_all _ _ fun _ => k0
  cases x with
  | batch S honest sg co =>
    simp only [parties]
    split
    · exact k0
    · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      exact keeps_append _ _
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        exact keeps_set hb (bkeeps_append _ _)
      · exact k0
    · exact k0
  | request b β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact keeps_set hb (BKeeps.refl B)
      · exact k0
    · exact k0
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact keeps_set hb (BKeeps.refl B)
      · exact k0
    · exact k0
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · exact keeps_set hb (bkeeps_put ha rfl rfl)
      · exact k0
    · exact k0
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · rename_i β hβ
        split
        · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun me _ => ?_
          exact keeps_set hb (bkeeps_put (t' := { t.send j .digits me.1 with under := update t.under j (some β) }) ha rfl rfl)
        · exact k0
      · exact k0
    · exact k0
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · split
        · rename_i hc
          split
          · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
            refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
            exact keeps_set hb (bkeeps_put ha rfl rfl)
          · exact keeps_set hb (bkeeps_cert hc.1 _)
        · exact k0
      · exact k0
    · exact k0
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · split
        · rename_i hc
          split
          · split
            · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
              exact keeps_set hb (bkeeps_put ha rfl rfl)
            · exact keeps_set hb (bkeeps_put ha rfl rfl)
          · exact keeps_set hb (bkeeps_cert hc.1 _)
        · exact k0
      · exact k0
    · exact k0
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · split
        · rename_i hc
          split
          · exact keeps_set hb (bkeeps_put ha rfl rfl)
          · exact keeps_set hb (bkeeps_cert hc.1 _)
        · exact k0
      · exact k0
    · exact k0
  | deliver b a row j m =>
    simp only [parties]
    split
    · rename_i B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      split
      · split
        · rename_i hc
          split
          · exact keeps_set hb (bkeeps_put ha rfl rfl)
          · exact keeps_set hb (bkeeps_cert hc.2.1 _)
        · exact k0
      · exact k0
    · exact k0
end Keeps

section Part
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N) (A : Mat)
  (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- A state of the parties with `oEngine`, with its opened rows forgotten. -/
def forgetO (z : State N r × (Hidden × Opened)) : State N r × Hidden := (z.1, z.2.1)

theorem passed_drop {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    {i : Fin N} {row : Row} {c : Fin 256 → ℤ} {M : Vec 6 Fq} {tag : Tag r} (h : tag = sumTag B t i row c M) :
    Passed (drop st b B i (.sum b a row c i M tag)).2 := by
  obtain ⟨hb, ha⟩ := find_some hf
  refine ⟨b, a, { B with cert := update B.cert (some i) (some (.sum b a row c i M tag)) }, t, i, row, c, M, tag,
    find_of (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1) ha, by simp, h⟩

theorem sumTag_rounding (B : Batch N r) (t : Attempt N r) (i : Fin N) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag B t i .rounding c M = sumTag B t i .rounding 0 M := rfl

theorem ite_map_pos {α β : Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {f : β → α} {a b : Prog Q R α}
    {a' b' : Prog Q R β} (h : c) (h' : c') (e : a = f <$> a') : (if c then a else b) = f <$> if c' then a' else b' := by
  rw [if_pos h, if_pos h', e]
theorem ite_map_neg {α β : Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {f : β → α} {a b : Prog Q R α}
    {a' b' : Prog Q R β} (h : ¬ c) (h' : ¬ c') (e : b = f <$> b') : (if c then a else b) = f <$> if c' then a' else b' := by
  rw [if_neg h, if_neg h', e]

/-- **Each step answers as the game does, or the signer drops with a statement whose tag passes.** -/
theorem parties_part (x : Q₀ ⊕ Ask N r) (z : State N r × (Hidden × Opened)) :
    parties up Γ (trueEngine A sh) x (forgetO z) =
        (fun v => (v.1, forgetO v.2)) <$> parties up Γ (oEngine Γ A sh s₁) x z ∨
      Leaves (fun v => Passed v.2.1) (parties up Γ (oEngine Γ A sh s₁) x z) := by
  obtain ⟨st, X, o⟩ := z
  rcases x with y | x
  · left
    simp only [parties, forgetO, Functor.map_map]
  cases x with
  | batch S honest sg co =>
    left
    simp only [parties, forgetO]
    split <;> rfl
  | prepare b d sg co =>
    left
    cases hb : st[b]? with
    | none => simp only [parties, forgetO, hb]; rfl
    | some B =>
      simp only [parties, forgetO, hb]
      split <;> rfl
  | request b β =>
    left
    cases hb : st[b]? with
    | none => simp only [parties, forgetO, hb]; rfl
    | some B =>
      simp only [parties, forgetO, hb]
      split <;> rfl
  | bind b j β =>
    left
    cases hb : st[b]? with
    | none => simp only [parties, forgetO, hb]; rfl
    | some B =>
      simp only [parties, forgetO, hb]
      split <;> rfl
  | start b a β =>
    left
    cases hf : find st b a with
    | none => simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      simp only [parties, forgetO, hf]
      split <;> rfl
  | first b a j =>
    left
    cases hf : find st b a with
    | none => simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      cases hβ : (B.bindings j).head? with
      | none => simp only [parties, forgetO, hf, hβ]; rfl
      | some β =>
        simp only [parties, forgetO, hf, hβ]
        split <;> rfl
  | deliver b a row j m =>
    left
    cases hf : find st b a with
    | none => simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      simp only [parties, forgetO, hf]
      split
      · split
        · split <;> rfl
        · rfl
      · rfl
  | second b a i s =>
    cases hf : find st b a with
    | none => left; simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      cases hu : t.under i with
      | none => left; simp only [parties, forgetO, hf, hu]; rfl
      | some β =>
        cases hr : received B t .digits i s with
        | none => left; simp only [parties, forgetO, hf, hu, hr]; rfl
        | some s' =>
          simp only [parties, forgetO, hf, hu, hr]
          by_cases hc : B.cert (some i) = none ∧ t.took i .digits = none
          · rw [if_pos hc, if_pos hc]
            by_cases hp : s'.2 = sumTag B t i .digits 0 s'.1
            · by_cases ho : (oEngine (r := r) (Q := Q) (R := R) Γ A sh s₁).accepts (b, a) .digits s'.1 (X, o)
              · exact .inl (ite_map_pos ⟨hp, trivial⟩ ⟨hp, ho⟩ rfl)
              · right; rw [if_neg fun h => ho h.2]; exact passed_drop hf hp
            · exact .inl (ite_map_neg (fun h => hp h.1) (fun h => hp h.1) rfl)
          · left; rw [if_neg hc, if_neg hc]; rfl
  | third b a i s₂ s₃ =>
    cases hf : find st b a with
    | none => left; simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      cases hu : t.under i with
      | none => left; simp only [parties, forgetO, hf, hu]; rfl
      | some β =>
        cases hE : t.took i .digits with
        | none => left; simp only [parties, forgetO, hf, hu, hE]; rfl
        | some E₁ =>
          cases hr₂ : received B t .nonce i s₂ with
          | none => left; simp only [parties, forgetO, hf, hu, hE, hr₂]; rfl
          | some s₂' =>
            cases hr₃ : received B t .rounding i s₃ with
            | none => left; simp only [parties, forgetO, hf, hu, hE, hr₂, hr₃]; rfl
            | some s₃' =>
              simp only [parties, forgetO, hf, hu, hE, hr₂, hr₃]
              by_cases hc : B.cert (some i) = none ∧ t.took i .nonce = none
              · rw [if_pos hc, if_pos hc]
                by_cases hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧
                    s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1
                · by_cases ho : (oEngine (r := r) (Q := Q) (R := R) Γ A sh s₁).accepts (b, a) .nonce s₂'.1 (X, o) ∧
                      (oEngine (r := r) (Q := Q) (R := R) Γ A sh s₁).accepts (b, a) .rounding s₃'.1 (X, o)
                  · refine .inl (ite_map_pos ⟨hp.1, hp.2, trivial, trivial⟩ ⟨hp.1, hp.2, ho⟩ ?_)
                    split <;> rfl
                  · right
                    rw [if_neg fun h => ho h.2.2, if_pos hp.1]
                    exact passed_drop hf hp.2
                · exact .inl (ite_map_neg (fun h => hp ⟨h.1, h.2.1⟩) (fun h => hp ⟨h.1, h.2.1⟩) rfl)
              · left; rw [if_neg hc, if_neg hc]; rfl
  | fourth b a i s₄ =>
    cases hf : find st b a with
    | none => left; simp only [parties, forgetO, hf]; rfl
    | some p =>
      obtain ⟨B, t⟩ := p
      cases hu : t.under i with
      | none => left; simp only [parties, forgetO, hf, hu]; rfl
      | some β =>
        cases hm : t.sent i .mask with
        | none => left; simp only [parties, forgetO, hf, hu, hm]; rfl
        | some m₀ =>
          cases hv : t.viewOf Γ i with
          | none => left; simp only [parties, forgetO, hf, hu, hm, hv]; rfl
          | some v =>
            cases hr : received B t .mask i s₄ with
            | none => left; simp only [parties, forgetO, hf, hu, hm, hv, hr]; rfl
            | some s' =>
              simp only [parties, forgetO, hf, hu, hm, hv, hr]
              by_cases hc : B.cert (some i) = none ∧ t.took i .mask = none
              · rw [if_pos hc, if_pos hc]
                by_cases hp : s'.2 = sumTag B t i .mask 0 s'.1
                · by_cases ho : (oEngine (r := r) (Q := Q) (R := R) Γ A sh s₁).accepts (b, a) .mask s'.1 (X, o)
                  · exact .inl (ite_map_pos ⟨hp, trivial⟩ ⟨hp, ho⟩ rfl)
                  · right; rw [if_neg fun h => ho h.2]; exact passed_drop hf hp
                · exact .inl (ite_map_neg (fun h => hp h.1) (fun h => hp h.1) rfl)
              · left; rw [if_neg hc, if_neg hc]; rfl
end Part

section Honest
variable (Γ : Setting N)

/-- Only honest signers of a batch run its attempts and drop it. -/
def HonB (B : Batch N r) : Prop := (∀ t ∈ B.attempts, ∀ i, (t.under i).isSome → i ∈ B.S \ Γ.C) ∧
  ∀ i, (B.cert (some i)).isSome → i ∈ B.S \ Γ.C
/-- Each batch is run and dropped by its honest signers only. -/
def Hon (st : State N r) : Prop := ∀ B ∈ st, HonB Γ B

variable {Γ}
theorem hon_set {st : State N r} (h : Hon Γ st) (b : ℕ) {B' : Batch N r} (hB : HonB Γ B') : Hon Γ (st.set b B') :=
  fun B hm => (List.mem_or_eq_of_mem_set hm).elim (h B) fun e => e ▸ hB

theorem honB_put {B : Batch N r} (h : HonB Γ B) (a : ℕ) {t' : Attempt N r}
    (ht : ∀ i, (t'.under i).isSome → i ∈ B.S \ Γ.C) : HonB Γ (B.put a t') :=
  ⟨fun t hm => (List.mem_or_eq_of_mem_set hm).elim (h.1 t) fun e => e ▸ ht, h.2⟩

theorem honB_drop {B : Batch N r} (h : HonB Γ B) {i : Fin N} (hi : i ∈ B.S \ Γ.C) (x : Stmt N r) :
    HonB Γ { B with cert := update B.cert (some i) (some x) } := by
  refine ⟨h.1, fun j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ hi
  · refine h.2 j ?_
    have e' : (some j : Party N) ≠ some i := by simpa using e
    simpa [update_of_ne e'] using hj

theorem honB_close {B : Batch N r} (h : HonB Γ B) (x : Stmt N r) :
    HonB Γ { B with cert := update B.cert none (some x) } := by
  refine ⟨h.1, fun j hj => h.2 j ?_⟩
  have e' : (some j : Party N) ≠ none := by simp
  simpa [update_of_ne e'] using hj

theorem Passed.badO {st : State N r} (h : Passed st) (hh : Hon Γ st) : BadO Γ st := by
  obtain ⟨b, a, B, t, i, row, c, M, tag, hf, hc, ht⟩ := h
  exact ⟨b, a, B, t, i, row, c, M, tag, hf, (hh B (List.mem_of_getElem? (find_some hf).1)).2 i (by simp [hc]), hc, ht⟩

variable (Γ) {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (E : Engine Q R N r σ)

/-- **Under any engine, only honest signers run attempts and drop batches.** -/
theorem parties_hon (x : Q₀ ⊕ Ask N r) (z : State N r × σ) (hz : Hon Γ z.1) :
    Leaves (fun v => Hon Γ v.2.1) (parties up Γ E x z) := by
  obtain ⟨st, e⟩ := z
  have hat : ∀ {b a B t}, find st b a = some (B, t) → HonB Γ B ∧ ∀ i, (t.under i).isSome → i ∈ B.S \ Γ.C := fun hf =>
    have hB := hz _ (List.mem_of_getElem? (find_some hf).1)
    ⟨hB, hB.1 _ (List.mem_of_getElem? (find_some hf).2)⟩
  rcases x with y | x
  · exact leaves_map_all _ _ fun _ => hz
  cases x with
  | batch S honest sg co =>
    simp only [parties]
    split
    · exact hz
    · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
      intro B hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hz B hm
      · rw [List.mem_singleton.1 hm]; exact ⟨fun t ht => by simp at ht, fun i hi => by simp at hi⟩
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hb
      have hB := hz B (List.mem_of_getElem? hb)
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
        refine hon_set hz b ⟨fun t hm => ?_, hB.2⟩
        rcases List.mem_append.1 hm with hm | hm
        · exact hB.1 t hm
        · rw [List.mem_singleton.1 hm]; exact fun i hi => by simp at hi
      · exact hz
    · exact hz
  | request b β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact hon_set hz b (hz B (List.mem_of_getElem? hb))
      · exact hz
    · exact hz
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact hon_set hz b (hz B (List.mem_of_getElem? hb))
      · exact hz
    · exact hz
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
      · exact hz
    · exact hz
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β hβ
        split
        · rename_i hc
          refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun me _ => ?_
          refine hon_set hz b (honB_put (t' := { t.send j .digits me.1 with under := update t.under j (some β) })
            (hat hf).1 a fun i hi => ?_)
          by_cases e : i = j
          · exact e ▸ hc.1
          · exact (hat hf).2 i (by simpa [update_of_ne e] using hi)
        · exact hz
      · exact hz
    · exact hz
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β s' hu hr
        split
        · split
          · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
            refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
            exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
          · exact hon_set hz b (honB_drop (hat hf).1 ((hat hf).2 i (by simp [hu])) _)
        · exact hz
      · exact hz
    · exact hz
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β E₁ s₂' s₃' hu hE hr₂ hr₃
        split
        · split
          · split
            · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ?_
              exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
            · exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
          · exact hon_set hz b (honB_drop (hat hf).1 ((hat hf).2 i (by simp [hu])) _)
        · exact hz
      · exact hz
    · exact hz
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β m₀ v s' hu hm hv hr
        split
        · split
          · exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
          · exact hon_set hz b (honB_drop (hat hf).1 ((hat hf).2 i (by simp [hu])) _)
        · exact hz
      · exact hz
    · exact hz
  | deliver b a row j m =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · split
        · split
          · exact hon_set hz b (honB_put (hat hf).1 a (hat hf).2)
          · exact hon_set hz b (honB_close (hat hf).1 _)
        · exact hz
      · exact hz
    · exact hz
end Honest

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {α : Type}

/-- The run of a program against the game's parties. -/
def runTrue (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    (W H expandA).Prog (α × (State N r × Hidden)) :=
  p.serve (parties (fun y => call y) Γ (trueEngine Γ.a.2 sh)) ([], 0)
/-- The run of a program against the parties that accept only opened sums. -/
def runOpen (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    (W H expandA).Prog (α × (State N r × (Hidden × Opened))) :=
  p.serve (parties (fun y => call y) Γ (oEngine Γ Γ.a.2 sh s₁)) ([], (0, fun _ _ => none))

/-- The host of `runOpen`, as a law. -/
def hostO (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) :
    PMF (Two (W H expandA).R Ask.Reply x × (State N r × (Hidden × Opened))) :=
  law (parties (fun y => call y) Γ (oEngine Γ Γ.a.2 sh s₁) x z)

theorem law_runTrue (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    law (runTrue H expandA Γ sh p) = lawWith (hostL H expandA Γ sh) p ([], 0) :=
  Layer.law_serve (parties (fun y => call y) Γ (trueEngine Γ.a.2 sh)) p ([], 0)
theorem law_runOpen (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) :
    law (runOpen H expandA Γ sh s₁ p) = lawWith (hostO H expandA Γ sh s₁) p ([], (0, fun _ _ => none)) :=
  Layer.law_serve (parties (fun y => call y) Γ (oEngine Γ Γ.a.2 sh s₁)) p ([], (0, fun _ _ => none))

/-- **The game against the parties that accept only opened sums.** A test of the result, the state and the hidden rows is
at most the same test with `oEngine` plus the chance that an honest signer drops a batch with a statement whose tag passes. -/
theorem mean_true_le_open (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α)
    {F : α × (State N r × Hidden) → ℝ≥0∞} (h1 : ∀ v, F v ≤ 1) :
    mean (law (runTrue H expandA Γ sh p)) F ≤ mean (law (runOpen H expandA Γ sh s₁ p)) (fun v => F (v.1, forgetO v.2)) +
      mean (law (runOpen H expandA Γ sh s₁ p)) (fun v => ind (BadO Γ v.2.1)) := by
  rw [law_runTrue, law_runOpen]
  refine (mean_lawWith_abs_until_bad (h := hostL H expandA Γ sh) (h' := hostO H expandA Γ sh s₁) forgetO
    (Bad := fun z => Passed z.1) (fun x u => ?_) (fun x u hu v hv => ?_) p ([], (0, fun _ _ => none)) h1).trans
    (add_le_add le_rfl (mean_mono _ fun v hv => ind_mono fun h => h.badO ?_))
  · rcases parties_part (R₀ := (W H expandA).R) (R := (W H expandA).R) (fun y => call y) Γ Γ.a.2 sh s₁ x u with e | e
    · exact .inl ((congrArg LowerBounds.Exact.law e).trans (LowerBounds.Exact.law_map _ _))
    · exact .inr (leaves_law' e)
  · exact hu.keeps (leaves_law' (parties_keeps _ Γ _ x u) v hv)
  · exact lawWith_inv (Inv := fun z => Hon Γ z.1) (fun x u hu => leaves_law' (parties_hon Γ _ _ x u hu)) p
      (fun B h => by simp at h) v hv

/-- **H0 ≤ H1 + Bad**, for an event of the result and the state. -/
theorem true_le_open (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) α) (P : α → State N r → Prop) :
    mean (law (runTrue H expandA Γ sh p)) (fun v => ind (P v.1 v.2.1)) ≤
      mean (law (runOpen H expandA Γ sh s₁ p)) (fun v => ind (P v.1 v.2.1)) +
        mean (law (runOpen H expandA Γ sh s₁ p)) (fun v => ind (BadO Γ v.2.1)) :=
  mean_true_le_open H expandA Γ sh s₁ p fun _ => ind_le_one _
end Top

end GyreHelped.Blame
