import LargeTables.Proof.Join.Blank.Entries
import LargeTables.Proof.Join.Blank.Forms

/-! # A result of key generation is collected -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over

section Homes
variable {p : Profile} {F : Frame p} {h h' : F.Home} {j : p.Party} {x x' : F.Stage}
theorem Homes.at (e : Homes h h') (hx : bare x = bare x') : Homes (h.at j x) (h'.at j x') :=
  ⟨e.salts, e.runs, e.seeded, e.split, e.book, e.desk, fun i => by
    by_cases hi : i = j
    · subst hi; simpa [Home.at] using hx
    · simpa [Home.at, update_of_ne hi] using e.stage i⟩
theorem idle_at (hx : x ≠ .idle) (i) (hi : (h.at j x).stage i = .idle) : h.stage i = .idle := by
  by_cases e : i = j
  · subst e; exact absurd (by simpa [Home.at] using hi) hx
  · simpa [Home.at, update_of_ne e] using hi
theorem Early.at (e : Early h) (h₁ : ∀ l o₁ o₂ y, x = .listed l o₁ o₂ y → l.second = none) (h₂ : ∀ k, x ≠ .stored (some k)) : Early (h.at j x) :=
  ⟨e.1, fun i => by
    by_cases hi : i = j
    · subst hi; simpa [Home.at] using ⟨h₁, h₂⟩
    · simpa [Home.at, update_of_ne hi] using e.2 i⟩
end Homes

namespace Case
variable {c : Case} {μ b : Sums} {u v : Right c.F} (h : c.Pair' μ b u v)
include h
theorem Pair'.ends {β : Type} {a a' : β} {s s' : c.F.Home} {w w'} (ea : a = a') (es : Homes s s') (ew : w = w') (idle : ∀ i, s.stage i = .idle → u.1.1.stage i = .idle) :
    c.Ends μ b u (a, (s, u.1.2), w) (a', (s', v.1.2), w') :=
  ⟨ea, ⟨es, h.alike.funcs, h.alike.masks, h.alike.firsts, h.alike.seconds, h.alike.items⟩, ew, idle⟩
theorem Pair'.made (hj : c.S.dealt = none) : (∀ rid B g o x, u.1.2.records rid = some B → B.x = .inl (.second g o, x) → o = trueOpened u.1.2 g) ∧
    (u.1.1.seeded → ∀ g o g₂, Passed u.1.2 (.second g o) g₂ → ∀ e, c.F.toQ (slotsAt u.1.2 g₂ .res (.copy e) c.F.base) = coefficient c.key.2 e) := by
  rcases h.live with d | s
  · simp [Over.star, d] at hj
  · exact ⟨s.1, fun e => (s.2.1 e).2⟩
theorem Pair'.gathered {j n} (no : ∀ k, u.1.1.stage j ≠ .stored k) (t : c.Opens (.collect j n) u → Tied c.key.2 c.W μ b u.1.2) :
    (c.gathered j n u.1).1 = (c.gathered j n v.1).1 ∧ Homes (c.gathered j n u.1).2 (c.gathered j n v.1).2 ∧
    (∀ i, (c.gathered j n u.1).2.stage i = .idle → u.1.1.stage i = .idle) ∧ (¬ c.Opens (.collect j n) u → Early u.1.1 → Early (c.gathered j n u.1).2) := by
  have same : (none : Option c.F.Sent) = none ∧ Homes u.1.1 v.1.1 ∧ (∀ i, u.1.1.stage i = .idle → u.1.1.stage i = .idle) ∧
      (¬ c.Opens (.collect j n) u → Early u.1.1 → Early u.1.1) := ⟨rfl, h.alike.homes, fun _ e => e, fun _ e => e⟩
  have st := h.alike.homes.stage j
  have ku := h.left.2.stage j
  have kv := h.right.2.stage j
  unfold Case.gathered
  rw [← h.alike.homes.runs, ← h.alike.funcs.passed]
  rcases hr : u.1.1.runs j n with _ | o
  · exact same
  rcases hp : u.1.2.passed j n with _ | d
  · exact same
  have ord := h.left.2.runs j n o hr
  have pass : Passed u.1.2 o d := Holds.passed h.left.1 ⟨n, ord, hp⟩
  cases hu : u.1.1.stage j <;> cases hv : v.1.1.stage j <;> simp only [hu, hv, bare, reduceCtorEq, Stage.listed.injEq, Stage.opened.injEq, Stage.second.injEq] at st ku kv
  all_goals try exact absurd hu (no _)
  all_goals cases o <;> try exact same
  · have e := (h.alike.firsts d pass).1.first j
    refine ⟨by simp only [listing, e], h.alike.homes.at (by simp only [bare, e]), idle_at (by simp), fun _ y => y.at ?_ (by simp)⟩
    rintro l _ _ _ ⟨⟩; rfl
  · rename_i l o₁ l' o₁' g o
    obtain ⟨rfl, -⟩ := st
    obtain ⟨dl, p₁, rfl, -, -, ⟨y, -, n', hn'⟩, -⟩ := ku
    obtain ⟨-, -, rfl, -⟩ := kv
    obtain rfl := h.left.2.seconds j n n' _ _ _ _ ord hn'
    obtain ⟨rfl, -⟩ : g = l.first ∧ o = opened y := by simpa using ord.symm.trans hn'
    have op : c.Opens (.collect j n) u := ⟨j, n, _, o, l, _, d, rfl, hr, hu, hp⟩
    obtain ⟨rid, B, x, a, ex, -⟩ := id pass
    have e := h.second (p₁.passed h.left.1) pass ((h.made dl).1 _ _ _ _ _ a ex) (t op) j
    exact ⟨by simp only [listing, e], h.alike.homes.at (by simp only [bare, e]), idle_at (by simp), fun no => absurd op no⟩
end Case

end LargeTables.Run.Blank
