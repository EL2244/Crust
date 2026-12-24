import Sylvanite.Proof.Math.Quantum.PrfFine
import Sylvanite.Proof.Math.Quantum.PrfGuessRun
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! The steps of the R4 simulator stay within their tickets. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {α β : Type} (ht : Grp S u → S.H.RT) (g : Grp S u)

/-- With tag hashes `ht`, the program reveals at most `n` points, all of group `g`, reads no
output, and ends in `Φ` with the number left. -/
def Tix : IM S u α → ℕ → (α → ℕ → Prop) → Prop
  | .pure a, n, Φ => Φ a n
  | .sample _ k, n, Φ => ∀ x, Tix (k x) n Φ
  | .query (.ht g') k, n, Φ => Tix (k (ht g')) n Φ
  | .query (.reveal g' _) k, n, Φ => g' = g ∧ ∃ m, n = m + 1 ∧ Tix (k ()) m Φ
  | .query (.out _) _, _, _ => False
  | .query (.sym ..) k, n, Φ => ∀ r, Tix (k r) n Φ
  | .query (.hc ..) k, n, Φ => ∀ r, Tix (k r) n Φ
  | .query (.hide ..) k, n, Φ => ∀ r, Tix (k r) n Φ
  | .query (.unveil ..) k, n, Φ => ∀ r, Tix (k r) n Φ

variable {ht g}

theorem Tix.bind {c : IM S u α} {k : α → IM S u β} {n Φ}
    (h : Tix ht g c n fun a m => Tix ht g (k a) m Φ) : Tix ht g (c >>= k) n Φ := by
  induction c generalizing n with
  | pure a => exact h
  | sample p k ih => exact fun x => ih x (h x)
  | query x k ih =>
    cases x with
    | ht => exact ih _ h
    | reveal => exact ⟨h.1, h.2.imp fun _ h => ⟨h.1, ih _ h.2⟩⟩
    | out => exact h
    | _ => exact fun r => ih r (h r)

def IQ.loud : IQ S u → ℕ | .reveal .. => 1 | .out _ => 1 | _ => 0

theorem Tix.quiet {c : IM S u α} (h : c.Cost IQ.loud 0) {P} (hP : c.Ends P) {n} {Φ : α → ℕ → Prop}
    (hΦ : ∀ a, P a → Φ a n) : Tix ht g c n Φ := by
  induction hP with
  | pure a ha => exact hΦ a ha
  | sample p k _ ih => exact fun x => ih x (h.of_sample x)
  | query x k _ ih =>
    have := h.of_query
    cases x with
    | ht => exact ih _ (by simpa using this.2 _)
    | reveal => simp [IQ.loud] at this
    | out => simp [IQ.loud] at this
    | _ => exact fun r => ih r (by simpa using this.2 r)

theorem tix_settle (s : St S u) {n} {Φ : St S u → ℕ → Prop}
    (h : ∀ l, Φ { s with hid := l } n) : Tix ht g (settle s) n Φ :=
  .quiet (cost_settle' (fun _ _ => rfl) (fun _ _ => rfl) s)
    (P := fun s' => ∃ l, s' = { s with hid := l }) (Ends.bind' _ fun _ => .pure _ ⟨_, rfl⟩)
    (by rintro _ ⟨l, rfl⟩; exact h l)

theorem tix_reveals (h μ γ) (l : List (Fin S.P.nMain)) (s : St S u) {n} (hn : l.length ≤ n)
    {Φ : St S u → ℕ → Prop} (hΦ : ∀ r m, Φ { s with rev := r } m) :
    Tix ht g (reveals g h μ γ l s) n Φ := by
  induction l generalizing s n with
  | nil => exact hΦ _ _
  | cons j l ih =>
    simp only [List.length_cons] at hn
    unfold reveals
    split_ifs
    · exact ih _ (by omega) hΦ
    · exact fun _ => ih _ (by omega) hΦ
    · exact fun _ => ⟨rfl, n - 1, by omega, ih _ (by omega) hΦ⟩

/-- A request with a short witness is answered, and a new one is recorded. -/
theorem tix_eval (K : Keys S u) {i t ct w h} (hh : S.H.toH (ht (i, t)) = some h)
    (hw : w.Short (K.full i) h ct) (s : St S u) {n}
    (hn : s.seen.lookup ((i, t), ct) = none → S.P.nMain ≤ n) :
    Tix ht (i, t) (server K (.eval i t ct w) s) n fun o _ => o.1.isSome ∧ o.2.cor = s.cor ∧
      (o.2.seen.lookup ((i, t), ct)).isSome ∧
      ∀ x, (s.seen.lookup x).isSome → (o.2.seen.lookup x).isSome := by
  refine Tix.bind (c := call (.ht (i, t))) ?_
  show Tix _ _ (match S.H.toH (ht (i, t)) with | some h => _ | _ => _) _ _
  rw [hh]
  dsimp only
  rw [if_neg (not_not.2 hw)]
  cases e : s.seen.lookup ((i, t), ct) with
  | some r => exact ⟨rfl, rfl, by simp [e], fun _ h => h⟩
  | none =>
    have fin : ∀ (r : S.Response) (l : List _), l = s.seen →
        (List.lookup ((i, t), ct) ((((i, t), ct), r) :: l)).isSome ∧
        ∀ x, (s.seen.lookup x).isSome → (List.lookup x ((((i, t), ct), r) :: l)).isSome := by
      rintro r _ rfl
      refine ⟨by simp, fun x hx => ?_⟩
      rw [List.lookup_cons]; split <;> simp [hx]
    refine Tix.bind (tix_reveals _ _ _ _ _ (by simpa using hn e) fun r m => ?_)
    refine Tix.bind (tix_settle _ fun l => ?_)
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl, fin _ _ rfl⟩
    · exact fun _ => ⟨rfl, rfl, fin _ _ rfl⟩
    · exact Tix.bind (.quiet (cost_chunks' (fun _ _ => rfl) _ _) (Ends.triv _)
        fun _ _ _ => ⟨rfl, rfl, fin _ _ rfl⟩)

theorem tix_corrupt (K : Keys S u) (i) (s : St S u) :
    Tix ht g (server K (.corrupt i) s) 0 fun o _ => o.2.cor = i :: s.cor ∧ o.2.seen = s.seen :=
  Tix.bind (tix_settle _ fun _ => ⟨rfl, rfl⟩)

end Sylvanite.Suite.QPrf
