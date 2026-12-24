import Sylvanite.Proof.Math.Quantum.PrfGuessAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
/-! What the server keeps true about the symbols of an uncorrupted key. -/
open ENNReal
namespace Sylvanite

/-- Every call meets `C` in the ghost state `τ`, which calls change by `N`, and results meet `P`. -/
def Comp.Hoare {X α τ : Type} {RX : X → Type} (N : ∀ x, τ → RX x → τ → Prop) (C : X → τ → Prop) :
    Comp X RX α → τ → (α → τ → Prop) → Prop
  | .pure a, t, P => P a t
  | .query x k, t, P => C x t ∧ ∀ r t', N x t r t' → Hoare N C (k r) t' P
  | .sample _ k, t, P => ∀ b, Hoare N C (k b) t P

namespace Comp.Hoare
variable {X α β τ : Type} {RX : X → Type} {N : ∀ x, τ → RX x → τ → Prop} {C C' : X → τ → Prop}

theorem bind {c : Comp X RX α} {k : α → Comp X RX β} {t} {P : α → τ → Prop} {P' : β → τ → Prop}
    (h : Hoare N C c t P) (hk : ∀ a t, P a t → Hoare N C (k a) t P') : Hoare N C (c >>= k) t P' := by
  induction c generalizing t with
  | pure a => exact hk _ _ h
  | query x f ih => exact ⟨h.1, fun r t' e => ih r (h.2 r t' e)⟩
  | sample p f ih => exact fun b => ih b (h b)

theorem mono {c : Comp X RX α} {t} {P P' : α → τ → Prop} (h : Hoare N C c t P)
    (hc : ∀ x t, C x t → C' x t) (hp : ∀ a t, P a t → P' a t) : Hoare N C' c t P' := by
  induction c generalizing t with
  | pure a => exact hp _ _ h
  | query x f ih => exact ⟨hc _ _ h.1, fun r t' e => ih r (h.2 r t' e)⟩
  | sample p f ih => exact fun b => ih b (h b)

theorem map {c : Comp X RX α} {f : α → β} {t} {P : β → τ → Prop}
    (h : Hoare N C c t fun a => P (f a)) : Hoare N C (f <$> c) t P := h.bind fun _ _ h => h

theorem ask {x : X} {t} {P : RX x → τ → Prop} (hc : C x t) (h : ∀ r t', N x t r t' → P r t') :
    Hoare N C (Comp.ask x) t P := ⟨hc, h⟩

end Comp.Hoare

namespace Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} (i : Fin u) (η : Grp S u → S.H.RT)

/-- How a call changes the table of asked symbols. -/
def Next : ∀ q : IQ S u, Asked S → IR S u q → Asked S → Prop
  | .ht g, ρ, r, ρ' => r = η g ∧ ρ' = ρ
  | .sym j q, ρ, r, ρ' => if j = i then
      ∃ m : S.P.Mu, r = m ∧ (m, ρ') ∈ (ro (unif fun _ => S.P.Mu) q ρ).support else ρ' = ρ
  | _, ρ, _, ρ' => ρ' = ρ

structure Held (n : ℕ) (s : St S u) (ρ : Asked S) : Prop where
  cor : i ∉ s.cor
  tracks : Tracks i η s ρ
  len : s.rev.length ≤ n
  hash : ∀ x ∈ s.hid, S.H.toH (η (x.i, x.tag)) = some x.h

/-- What holds at the calls that read or hide a check input. -/
def AtCall (n : ℕ) : IQ S u → Asked S → Prop
  | .hc s .., ρ => Held i η n s ρ
  | .hide s x, ρ => Held i η n s ρ ∧ S.H.toH (η (x.i, x.tag)) = some x.h
  | _, _ => True

variable {i η} {n : ℕ} {s : St S u} {ρ : Asked S}

theorem Held.mono (h : Held i η n s ρ) {m} (hm : n ≤ m) : Held i η m s ρ :=
  { h with len := h.len.trans hm }
theorem held_init : Held i η 0 ({} : St S u) [] :=
  ⟨by simp, ⟨by simp [Log.get], by simp⟩, le_rfl, by simp⟩

abbrev Ho (i : Fin u) (η : Grp S u → S.H.RT) (n : ℕ) {α} (c : IM S u α) :=
  Hoare (Next i η) (AtCall i η n) c

theorem ho_forFin {α m} {c : Fin m → IM S u α} (h : ∀ j, Ho i η n (c j) ρ fun _ ρ' => ρ' = ρ) :
    Ho i η n (forFin c) ρ fun _ ρ' => ρ' = ρ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine (h 0).bind ?_
    rintro a _ rfl
    refine (ih fun j => h j.succ).bind ?_
    rintro _ _ rfl; rfl

theorem ho_chunks (hc : i ∉ s.cor) (x : Sess S u) :
    Ho i η n (chunks s x) ρ fun _ ρ' => ρ' = ρ := by
  unfold chunks
  split_ifs with h
  swap; · rfl
  refine Hoare.map (ho_forFin fun j => ?_)
  unfold symM
  split_ifs
  · rfl
  · refine Hoare.map (Hoare.ask trivial fun r t' e => ?_)
    rwa [Next, if_neg fun e : x.i = i => hc (e ▸ h)] at e

theorem ho_settle (h : Held i η n s ρ) {m} : Ho i η m (settle s) ρ fun s' ρ' =>
    ρ' = ρ ∧ Held i η n s' ρ := by
  classical
  have : ∀ l : List (Sess S u), Ho i η m (l.forM fun x => do call (.unveil x (← chunks s x))) ρ
      fun _ ρ' => ρ' = ρ := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      refine Hoare.bind (P := fun _ ρ' => ρ' = ρ) ((ho_chunks h.cor x).bind ?_) ?_
      · rintro c _ rfl; exact Hoare.ask trivial fun _ _ e => e
      · rintro _ _ rfl; exact ih
  refine (this _).bind ?_
  rintro _ _ rfl
  exact ⟨rfl, h.cor, ⟨h.tracks.asked, h.tracks.val⟩, h.len,
    fun x hx => h.hash x (List.mem_filter.1 hx).1⟩

theorem Held.reveal (h : Held i η n s ρ) {g : Grp S u} {hh a} {v : S.P.F} {ρ'} (e : S.H.toH (η g) = some hh)
    (hn : Next i η (.sym g.1 (hh, a)) ρ v ρ') :
    Held i η (n + 1) { s with rev := ((g, a), v) :: s.rev } ρ' := by
  refine { h with len := by simpa using h.len, tracks := ?_ }
  obtain ⟨j, t⟩ := g
  have keep : ∀ k, s.rev.lookup k ≠ none → ((((j, t), a), v) :: s.rev).lookup k ≠ none := by
    intro k hk; rw [List.lookup_cons]; split <;> simp_all
  by_cases hj : j = i
  · subst hj
    rw [Next, if_pos rfl] at hn
    obtain ⟨m, rfl, hm⟩ := hn
    have g1 : ρ'.get (hh, a) = some m ∧ (∀ q m', ρ.get q = some m' → ρ'.get q = some m') ∧
        ∀ q, ρ'.get q ≠ none → q = (hh, a) ∨ ρ.get q ≠ none := by
      cases e' : ρ.get (hh, a) with
      | some r =>
        rw [ro_of_some _ e'] at hm
        cases (PMF.mem_support_pure_iff _ _).1 hm
        exact ⟨e', fun _ _ h => h, fun _ h => .inr h⟩
      | none =>
        rw [ro_of_none _ e', PMF.support_map] at hm
        obtain ⟨r, -, hr⟩ := hm
        cases hr
        refine ⟨Log.get_cons_self .., fun q m' h => ?_, fun q h => ?_⟩
        · rwa [Log.get_cons_ne fun e : q = (hh, a) => by rw [e, e'] at h; cases h]
        · by_cases e : q = (hh, a)
          · exact .inl e
          · exact .inr (by rwa [Log.get_cons_ne e] at h)
    refine ⟨fun h' a' e' => ?_, fun t' a' v' e' => ?_⟩
    · rcases g1.2.2 _ e' with e' | e'
      · cases e'; exact ⟨t, e, by simp⟩
      · obtain ⟨t', h1, h2⟩ := h.tracks.asked _ _ e'
        exact ⟨t', h1, keep _ h2⟩
    · by_cases k : ((j, t'), a') = ((j, t), a)
      · cases k
        simp only [List.lookup_cons_self, Option.some.injEq] at e'
        exact ⟨hh, m, e, g1.1, e'.symm⟩
      · rw [List.lookup_cons, show ((((j, t'), a') : Grp S u × S.P.F) == ((j, t), a)) = false by
          simpa using k] at e'
        obtain ⟨h', m', h1, h2, h3⟩ := h.tracks.val _ _ _ e'
        exact ⟨h', m', h1, g1.2.1 _ _ h2, h3⟩
  · rw [Next, if_neg hj] at hn
    subst hn
    refine ⟨fun h' a' e' => ?_, fun t' a' v' e' => ?_⟩
    · obtain ⟨t', h1, h2⟩ := h.tracks.asked _ _ e'
      exact ⟨t', h1, keep _ h2⟩
    · rw [List.lookup_cons, show ((((i, t'), a') : Grp S u × S.P.F) == ((j, t), a)) = false by
        simp [Ne.symm hj]] at e'
      exact h.tracks.val _ _ _ e'

theorem ho_reveals {g : Grp S u} {hh} (e : S.H.toH (η g) = some hh) (μ γ) (l) {m}
    (h : Held i η n s ρ) : Ho i η m (reveals g hh μ γ l s) ρ (Held i η (n + l.length)) := by
  induction l generalizing n s ρ with
  | nil => exact h
  | cons j l ih =>
    unfold reveals
    split_ifs with h0 hc
    · exact (ih h).mono (fun _ _ h => h) fun _ _ h => h.mono (by simp)
    all_goals refine ⟨trivial, fun v ρ' hn => ?_⟩
    · exact (ih (h.reveal e hn)).mono (fun _ _ h => h) fun _ _ h => h.mono (by simp; omega)
    · refine And.intro trivial ?_
      rintro _ _ rfl
      exact (ih (h.reveal e hn)).mono (fun _ _ h => h) fun _ _ h => h.mono (by simp; omega)

theorem ho_server (K : Keys S u) {q : PQ S u} (hq : q ≠ .corrupt i) (h : Held i η n s ρ) :
    Ho i η (n + PQ.wE q * S.P.nMain) (server K q s) ρ
      fun o => Held i η (n + PQ.wE q * S.P.nMain) o.2 := by
  classical
  rcases q with ⟨j, t, ct, w⟩ | ⟨j, t, x⟩ | j
  · have h' := h.mono (Nat.le_add_right n (1 * S.P.nMain))
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    show Hoare _ _ (match S.H.toH (η (j, t)) with | some h => _ | _ => _) _ _
    split
    swap; · exact h'
    rename_i hh e
    split_ifs with hs h0
    rotate_left 2
    · exact h'
    all_goals
      split
      · exact h'
      refine (ho_reveals e _ _ _ h).bind fun s₁ ρ₁ h₁ => (ho_settle h₁).bind fun s₂ ρ₂ h₂ => ?_
      obtain ⟨e₂, h₂⟩ := h₂
      subst ρ₂
      rw [List.length_finRange, ← one_mul S.P.nMain] at h₂
      have fin : ∀ r, Held i η (n + 1 * S.P.nMain) { s₂ with seen := r } ρ₁ :=
        fun r => { h₂ with tracks := ⟨h₂.tracks.asked, h₂.tracks.val⟩ }
    · exact fin _
    dsimp only
    split_ifs with hp
    · refine ⟨⟨h₂, e⟩, ?_⟩
      rintro d _ rfl
      exact ⟨h₂.cor, ⟨h₂.tracks.asked, h₂.tracks.val⟩, h₂.len, List.forall_mem_cons.2 ⟨e, h₂.hash⟩⟩
    · refine (ho_chunks h₂.cor _).bind ?_
      rintro c _ rfl
      refine And.intro h₂ ?_
      rintro _ _ rfl
      exact fin _
  · have h' := h.mono (Nat.le_add_right n (0 * S.P.nMain))
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    show Hoare _ _ (match S.H.toH (η (j, t)) with | some _ => _ | _ => _) _ _
    split
    · exact ⟨trivial, by rintro _ _ rfl; exact h'⟩
    · exact h'
  · have : Held i η n { s with cor := j :: s.cor } ρ :=
      { h with cor := by simpa [h.cor] using fun e : i = j => hq (e ▸ rfl)
               tracks := ⟨h.tracks.asked, h.tracks.val⟩ }
    refine Hoare.map ((ho_settle this).mono (fun _ _ h => h) ?_)
    rintro _ _ ⟨rfl, h⟩
    exact h.mono (Nat.le_add_right ..)

end Suite.QPrf
end Sylvanite
