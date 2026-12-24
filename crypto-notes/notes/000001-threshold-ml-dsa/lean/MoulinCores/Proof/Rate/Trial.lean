import MoulinCores.Proof.Rate.Plan
import MoulinCores.Proof.Honest.Prepare

/-! # One attempt as a caller of the vault, and the record after its batch -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {α β σ : Type} {N : Counts}

/-- A vault `g` with the record and the rules around it. -/
def recorded (N : Counts) (g : (x : Ask p) → Seen p → σ → PMF (x.Reply × σ)) (x : Ask p) (s : Seen p × σ) : PMF (x.Reply × Seen p × σ) :=
  if s.1.Allows N x then (fun r => (r.1, s.1.note x r.1, r.2)) <$> g x s.1 s.2 else pure (x.refuse, s)
/-- The answers of the blind vault. -/
def blindAnswer (k : Public) (x : Ask p) (s : Seen p) (arc : Name → High) : PMF (x.Reply × (Name → High)) := do
  let arc ← match x with | .round a .. => update arc a <$> unif High | _ => pure arc
  let r ← s.reply k arc (fun a v => (modq ·.1) <$> given ((s.plan a).response (s.moves a)) (image k.1.2 · = s.coset k.2 a v)) x
  pure (r, arc)
theorem ruled_eq (key : Key) : ruled (p := p) N key = recorded N fun x _ V => Vault.answer key x V := rfl
theorem blind_eq (k : Public) : blind (p := p) N k = recorded N (blindAnswer k) := by
  funext x s
  unfold blind recorded blindAnswer
  split_ifs
  · cases x <;> simp only [map_bind, map_pure]
  · rfl

/-- From the record `s` on, all calls meet `Q` and are allowed, and the result meets `P` with the last record. -/
def Allowed (N : Counts) (Q : Ask p → Prop) : OnVault p α → Seen p → (α → Seen p → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw _ k, s, P => ∀ b, Allowed N Q (k b) s P
  | .ask x k, s, P => Q x ∧ s.Allows N x ∧ ∀ r, Allowed N Q (k r) (s.note x r) P
variable {Q : Ask p → Prop}
theorem Allowed.bind {c : OnVault p α} {f : α → OnVault p β} {s : Seen p} {P : α → Seen p → Prop} {P' : β → Seen p → Prop}
    (h : Allowed N Q c s P) (h' : ∀ a s, P a s → Allowed N Q (f a) s P') : Allowed N Q (c >>= f) s P' := by
  induction c generalizing s with
  | ret a => exact h' a s h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem Allowed.call {x : Ask p} {s : Seen p} {P : x.Reply → Seen p → Prop} (q : Q x) (a : s.Allows N x) (h : ∀ r, P r (s.note x r)) :
    Allowed N Q (call x) s P := ⟨q, a, h⟩
theorem Allowed.forM {ι : Type} {f : ι → OnVault p Unit} {I : List ι → Seen p → Prop} (l : List ι)
    (h : ∀ j rest s, (j :: rest) <:+ l → I (j :: rest) s → Allowed N Q (f j) s fun _ s => I rest s) {s : Seen p} (h0 : I l s) :
    Allowed N Q (l.forM f) s fun _ s => I [] s := by
  suffices ∀ m, m <:+ l → ∀ s, I m s → Allowed N Q (m.forM f) s fun _ s => I [] s from this l (List.suffix_refl l) s h0
  intro m
  induction m with
  | nil => exact fun _ s h => h
  | cons j m ih =>
    intro hm s i
    exact (h j m s hm i).bind fun _ s i => ih ((List.suffix_cons j m).trans hm) s i
theorem Allowed.mapM {ι : Type} {f : ι → OnVault p α} {I : List ι → List α → Seen p → Prop} (l : List ι)
    (h : ∀ j rest d s, (j :: rest) <:+ l → I (j :: rest) d s → Allowed N Q (f j) s fun a s => I rest (d ++ [a]) s) {s : Seen p}
    (h0 : I l [] s) : Allowed N Q (l.mapM f) s fun d s => I [] d s := by
  suffices ∀ m, m <:+ l → ∀ d s, I m d s → Allowed N Q (m.mapM f) s fun e s => I [] (d ++ e) s by
    simpa using this l (List.suffix_refl l) [] s h0
  intro m
  induction m with
  | nil => exact fun _ d s h => by simpa [Allowed, Pure.pure] using h
  | cons j m ih =>
    intro hm d s i
    rw [List.mapM_cons]
    refine (h j m d s hm i).bind fun a s i => (ih ((List.suffix_cons j m).trans hm) _ s i).bind fun e s i => ?_
    simpa [Allowed, Pure.pure] using i

/-- Along allowed calls the record plays no part, and it ends as stated. -/
theorem Allowed.le_mean {g : (x : Ask p) → Seen p → σ → PMF (x.Reply × σ)} {g₀ : (x : Ask p) → σ → PMF (x.Reply × σ)}
    (hg : ∀ x, Q x → ∀ s t, g x s t = g₀ x t) {c : OnVault p α} {s : Seen p} {P : α → Seen p → Prop} (h : Allowed N Q c s P) (t : σ)
    {φ : α × Seen p × σ → ℝ≥0∞} {ψ : α × σ → ℝ≥0∞} (e : ∀ a s t, P a s → ψ (a, t) ≤ φ (a, s, t)) :
    mean (lawWith g₀ c t) ψ ≤ mean (lawWith (recorded N g) c (s, t)) φ := by
  induction c generalizing s t with
  | ret a => exact (mean_pure _ _).trans_le ((e a s t h).trans_eq (mean_pure _ _).symm)
  | draw l k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b (h b) t).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    refine (mean_bind ..).trans_le (le_of_le_of_eq ?_ (mean_bind ..).symm)
    rw [recorded, if_pos h.2.1, mean_map', hg x h.1]
    exact mean_mono _ fun r _ => ih r.1 (h.2.2 r.1) r.2

variable (v : Choices p)
/-- The record after the batch, for the terms `d` and the sum `u` of the moves. -/
structure Laid (d : List (Vec 6 Fq)) (u : Vec 5 ℝ) (s : Seen p) : Prop where
  pool : s.pools (0, 0) ≠ none
  plan : s.plans (2, 0) = some (plan v)
  turn : s.turn (2, 0) = some 0
  error : s.error (2, 0) = d.sum - p.moved (p.total d)
  moves : s.moves (2, 0) = u
  still : s.bared = ∅ ∧ s.settled = ∅ ∧ s.tops = (fun _ => ∅) ∧ s.reader = (fun _ => none) ∧ s.masks = (fun _ => none) ∧
    s.spentKits = ∅ ∧ s.tested = ∅ ∧ s.tests = 0
/-- The calls before the message. -/
def Early : Ask p → Prop | .kit .. | .nonce .. | .block .. | .start .. | .enter .. | .round .. => True | _ => False

theorem allowed_prepare (ok : p.Ok) (hN : 1 ≤ N.tries) (hu : ∑ j ∈ crew v, v.points.unit j = 1) :
    Allowed N Early (prepare v) {} (Laid v · 0) := by
  let Z (s : Seen p) : Prop := s.bared = ∅ ∧ s.settled = ∅ ∧ s.tops = (fun _ => ∅) ∧ s.reader = (fun _ => none) ∧
    s.masks = (fun _ => none) ∧ s.spentKits = ∅ ∧ s.tested = ∅ ∧ s.tests = 0
  let U (s : Seen p) : Prop := Z s ∧ s.pools (0, 0) ≠ none ∧ s.turn (2, 0) = none ∧ s.moves (2, 0) = 0
  let W (s : Seen p) : Prop := U s ∧ s.plans = (fun _ => none) ∧ s.tries = 0 ∧ s.entered = (fun _ => ∅) ∧ s.error = fun _ => 0
  have card : #(crew v) = p.T := ok.sizes.2.2 _
  unfold prepare
  refine Allowed.bind (P := fun _ s => W s ∧ s.covers (1, 0) = none ∧ s.births = fun _ => none) ?_ fun _ s h => ?_
  · refine Allowed.call ?_ ?_ fun _ => ?_
    exacts [trivial, rfl, ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [Seen.note], rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩]
  refine Allowed.bind (P := fun _ s => W s ∧ s.covers (1, 0) ≠ none ∧ s.births = fun _ => none) ?_ fun _ s h => ?_
  · refine Allowed.call ?_ ?_ fun _ => ?_
    exacts [trivial, h.2.1, ⟨h.1, by simp [Seen.note], h.2.2⟩]
  refine Allowed.bind (Allowed.forM (I := fun rest s => W s ∧ s.covers (1, 0) ≠ none ∧ ∀ b, s.births ((2, 0), b) = none ↔ b ∈ rest)
    (List.finRange p.slots) (fun j rest s suf i => ?_) ⟨h.1, h.2.1, fun b => by simp [h.2.2]⟩) fun _ s h => ?_
  · have nd := (List.nodup_finRange p.slots).sublist suf.sublist
    refine Allowed.call ?_ ?_ fun _ => ?_
    · trivial
    · exact (i.2.2 j).2 (by simp)
    refine ⟨i.1, i.2.1, fun b => ?_⟩
    by_cases e : b = j
    · subst e; simpa [Seen.note] using (List.nodup_cons.1 nd).1
    · simpa [Seen.note, update_of_ne, e] using i.2.2 b
  refine Allowed.bind (P := fun _ s => U s ∧ s.plans (2, 0) = some (plan v) ∧ s.entered = (fun _ => ∅) ∧ s.error = fun _ => 0) ?_
    fun _ s h => ?_
  · refine Allowed.call ?_ ?_ fun _ => ?_
    · trivial
    · refine ⟨by rw [h.1.2.1], by rw [h.1.2.2.1]; omega, h.2.1, fun b => by simpa [plan] using (h.2.2 b).not, ?_, ?_, hu⟩
      · have := ok.sizes.1; simp only [plan, card, Profile.sure]; omega
      · simpa only [plan, card] using ok.sizes.2.1
    · exact ⟨h.1.1, by simp [Seen.note], h.1.2.2.2⟩
  refine Allowed.bind (Allowed.mapM (I := fun rest d s => U s ∧ s.plans (2, 0) = some (plan v) ∧
      (∀ j, j ∈ s.entered (2, 0) ↔ j ∈ crew v ∧ j ∉ rest) ∧ s.error (2, 0) = d.sum) (crew v).toList
    (fun j rest d s suf i => ?_) ⟨h.1, h.2.1, fun j => by simp [h.2.2.1], by simp [h.2.2.2]⟩) fun d s h => ?_
  · have nd := (nodup_toList (crew v)).sublist suf.sublist
    have mem : j ∈ crew v := mem_toList.1 (suf.subset (by simp))
    refine Allowed.call ?_ ?_ fun r => ?_
    · trivial
    · exact ⟨by simpa [Seen.plan, i.2.1, plan] using mem, by simp [i.2.2.1]⟩
    refine ⟨⟨i.1.1, i.1.2.1, i.1.2.2.1, by simp [Seen.note, i.1.2.2.2]⟩, i.2.1, fun l => ?_, by simp [Seen.note, i.2.2.2]⟩
    by_cases e : l = j
    · subst e; simpa [Seen.note, mem] using (List.nodup_cons.1 nd).1
    · simp [Seen.note, i.2.2.1, e]
  refine Allowed.bind (P := fun _ s => Laid v d 0 s) ?_ fun _ _ h => h
  refine Allowed.call ?_ ?_ fun _ => ?_
  · trivial
  · refine ⟨by simp [h.2.1], ?_, h.1.2.2.1, (cells p d).1⟩
    ext j; simp [h.2.2.1, Seen.plan, h.2.1, plan]
  · exact ⟨h.1.2.1, h.2.1, by simp [Seen.note], by simp [Seen.note, h.2.2.2], h.1.2.2.2, h.1.1⟩

end MoulinCores.Rate
