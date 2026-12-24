import KeyMoves.Bytes.Witness.Short
import KeyMoves.Bytes.Proof.HopsHost

/-! # Code on fixed oracles

* `Fixed.run_some`: a run on fixed oracles can occur with random oracles.
* `Fixed.run_all`: what holds on all fixed tables holds at each result with random oracles. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common Classical
open GyreHelped.Links.Kem (Ask)
variable {T : Sorts} {F : Frame T} {α σ Q : Type} {R : Q → Type}

/-- A program that draws nothing, where `ans` hands the answer to a call and the next state on. -/
def runWith (ans : (c : Q) → σ → (R c → σ → Option (α × σ)) → Option (α × σ)) : Prog Q R α → σ → Option (α × σ)
  | .ret a, s => some (a, s)
  | .draw .., _ => none
  | .ask c k, s => ans c s fun v s => runWith ans (k v) s
section
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {t : (z : Z) → V z} {G : Common.Tab V} {z : Z}
/-- The function agrees with what was drawn. -/
def Agrees (t : (z : Z) → V z) (G : Common.Tab V) : Prop := ∀ z v, G z = some v → t z = v
theorem Agrees.ro (h : Agrees t G) (m : t z ∈ (ν z).support) : ∃ G', Agrees t G' ∧ (t z, G') ∈ (ro ν z G).support := by
  rcases e : G z with _ | v
  · refine ⟨_, fun y v g => ?_, by rw [ro_none _ e, PMF.mem_support_map_iff]; exact ⟨_, m, rfl⟩⟩
    by_cases a : y = z
    · subst a; rw [update_self] at g; exact Option.some.inj g
    · rw [update_of_ne a] at g; exact h y v g
  · exact ⟨G, h, by rw [ro_some _ e, h z v e]; simp⟩
theorem Agrees.back {y} (m : y ∈ (Common.ro ν z G).support) (f : Agrees t y.2) : Agrees t G ∧ t z = y.1 := by
  obtain ⟨e, e'⟩ := mem_ro _ m
  refine ⟨fun x u g => f x u ?_, f z _ (by rw [e, update_self])⟩
  rw [e]; by_cases n : x = z
  · subst n; rw [update_self, e' u g]
  · rwa [update_of_ne n]
end
/-- One answer for each call. -/
structure Fixed (F : Frame T) where
  table : (z : @Table T) → Table.Val F z
  kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply
  opens : F.Slot → Option F.suite.Coins
  sign : Place → ℕ → ℕ
namespace Fixed
variable (ω : Fixed F) (P : Public) (strict : Bool)
/-- The answers of `serve`. -/
def answer : (c : Call F) → Sigs → c.Ans × Sigs
  | .val z, s => (ω.table (.inl z), s) | .str o, s => (ω.table (.inr (.inl o)), s) | .coins p K j n, s => (ω.table (.inr (.inr (p, K, j, n))), s)
  | .kem a, s => (ω.kem a, s) | .opens x, s => (ω.opens x, s) | .sign p d, s => (ω.sign p d, (p, d) :: s.1, s.2)
  | .check vk d x, s => (F.suite.verify vk (F.suite.message d) x && (!strict || (forged F P s vk d x).isEmpty), s.1, s.2 ++ forged F P s vk d x)
def run : Prog (Call F) Call.Ans α → Sigs → Option (α × Sigs) := runWith fun c s k => k (ω.answer P strict c s).1 (ω.answer P strict c s).2
/-- The same answers with random oracles and the signers `sg`. -/
abbrev host (sg : Place → ℕ → PMF ℕ) : (c : Call F) → Sigs × Tbl F × Unit → PMF (c.Ans × Sigs × Tbl F × Unit) :=
  answers P strict ω.opens (fun a t => .pure (ω.kem a, t)) fun _ p d t => (sg p d).map (·, t)
abbrev Fits (G : Tbl F) : Prop := Agrees ω.table G
theorem run_bind {β} (p : Prog (Call F) Call.Ans α) (f : α → Prog (Call F) Call.Ans β) (s) :
    ω.run P strict (p >>= f) s = (ω.run P strict p s).bind fun r => ω.run P strict (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => rfl
  | ask c k ih => exact ih ..
theorem run_map {β} (f : α → β) (p : Prog (Call F) Call.Ans α) (s) : ω.run P strict (f <$> p) s = (ω.run P strict p s).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, run_bind]; cases ω.run P strict p s <;> rfl
variable {ω P strict} {sg : Place → ℕ → PMF ℕ}
theorem run_some (hs : ∀ p d, ω.sign p d ∈ (sg p d).support) {p : Prog (Call F) Call.Ans α} {s r} (e : ω.run P strict p s = some r) {G} (h : ω.Fits G) :
    ∃ G', (r.1, r.2, G', ()) ∈ (lawWith (ω.host P strict sg) p (s, G, ())).support := by
  induction p generalizing s G with
  | ret a => cases e; exact ⟨G, by simp [lawWith]⟩
  | draw l k ih => cases e
  | ask c k ih =>
    have : ∃ G', ω.Fits G' ∧ ((ω.answer P strict c s).1, (ω.answer P strict c s).2, G', ()) ∈ (ω.host P strict sg c (s, G, ())).support := by
      cases c <;> simp only [host, answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
      case kem | opens | check => exact ⟨G, h, by simp [answer]⟩
      case sign p d => exact ⟨G, h, _, ⟨_, hs p d, rfl⟩, rfl⟩
      all_goals exact let ⟨G', a, b⟩ := h.ro (ν := Table.law F) (PMF.mem_support_uniformOfFintype _); ⟨G', a, _, b, rfl⟩
    obtain ⟨G', a, b⟩ := this
    obtain ⟨G'', c⟩ := ih _ e a
    exact ⟨G'', (PMF.mem_support_bind_iff ..).2 ⟨_, b, c⟩⟩
theorem run_all (hs : ∀ p d, sg p d = .pure (ω.sign p d)) {p : Prog (Call F) Call.Ans α} {W : α × Sigs → Prop} {s G}
    (h : ∀ t, ({ ω with table := t } : Fixed F).Fits G → ∃ r ∈ ({ ω with table := t } : Fixed F).run P strict p s, W r) :
    ∀ r ∈ (lawWith (ω.host P strict sg) p (s, G, ())).support, W (r.1, r.2.1) := by
  have one (G : Tbl F) : ∃ t, ({ ω with table := t } : Fixed F).Fits G := ⟨fun z => (G z).getD (ω.table z), fun z v e => by simp [e]⟩
  induction p generalizing s G with
  | ret a => obtain ⟨t, ht⟩ := one G; obtain ⟨r, e, w⟩ := h t ht; cases e; simpa [lawWith] using w
  | draw l k ih => obtain ⟨t, ht⟩ := one G; obtain ⟨r, e, -⟩ := h t ht; cases e
  | ask c k ih =>
    intro r hr
    obtain ⟨⟨v, s', G', ⟨⟩⟩, a, b⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih v (fun t ht => ?_) r b
    have : ({ ω with table := t } : Fixed F).Fits G ∧ ({ ω with table := t } : Fixed F).answer P strict c s = (v, s') := by
      cases c <;> simp only [host, answers, hs, PMF.mem_support_map_iff] at a
      case kem | opens | check => simp only [PMF.mem_support_pure_iff, exists_eq_left] at a; cases a; exact ⟨ht, rfl⟩
      case sign => simp only [PMF.mem_support_pure_iff] at a; obtain ⟨_, ⟨_, rfl, rfl⟩, a⟩ := a; cases a; exact ⟨ht, rfl⟩
      all_goals obtain ⟨y, m, e⟩ := a; cases e; exact ⟨(Agrees.back m ht).1, Prod.ext (Agrees.back m ht).2 rfl⟩
    have e := h t this.1
    simp only [run, runWith, this.2] at e
    exact e
end Fixed

end KeyMoves.Bytes.Witness
