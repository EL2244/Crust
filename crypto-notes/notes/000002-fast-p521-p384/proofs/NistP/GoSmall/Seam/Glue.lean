import NistP.GoSmall.Seam.Targets
import NistP.GoSmall.Seam.Tidy
/-! # From runs on memory to the contracts -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Classical
variable {F : Forms} {C : Curve} (h : Pair C F) (lanes : Bool) (T : Target)

variable {h lanes} in
/-- `Behaves`, at one state. -/
def BehavesAt (Φ : Call → St (impl h lanes) → Option (St (impl h lanes))) (k : Call) (P : Link.Plan) (s : St (impl h lanes)) : Prop :=
  Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) → ∃ (t : St (impl h lanes)) (res : List (List W)), Φ k s = some t ∧
    Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map (β := W) t.mem) ++ res) ∧
    (∀ a, a ∉ P.junk → a ∉ P.cells.flatten → t.mem a = s.mem a) ∧
    res.length = k.count ∧ (∀ j (h : j < res.length), res[j].length = (if j = 0 then P.width else 1) ∧ t.env (k.first + j) = P.rel.data res[j]) ∧
    ∀ i, i < k.first ∨ k.count = 0 → t.env i = s.env i

/-- There is a function for the call: it can be laid out and run, and where the contract applies, a run does what the plan says. -/
def Crosses (k : Call) (P : Link.Plan) : Prop := ∃ E : (ℕ → Data) → Entry,
  (∀ s : St (impl h lanes), ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o → Executes T Φ k s (E s.env)) ∧
  ∀ R Q sh known a ι ν (s : St (impl h lanes)) Φ, (impl h lanes).act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → Executes T Φ k s (E s.env) → BehavesAt Φ k P s

/-- For the relations `r`. -/
def Part (r : Rel → Prop) : Prop := ∀ k P, plan C.toParams F lanes sizes k = some P → fine C.toParams F lanes k → tidy T.arm k → r P.rel → Crosses h lanes T k P

theorem onMemory {files : Ssa.Source} (tot : Total F.vec C.p) (c : ∀ k, files.good k → fine C.toParams F lanes k ∧ tidy T.arm k) (all : Part h lanes T fun _ => True) : OnMemory h lanes T files := by
  rintro main keep out inputs ι P Q sh ⟨t, e, g⟩
  have f (k) (hk : k ∈ t.calls) : fine C.toParams F lanes k := (c k (List.all_eq_true.1 e.2 k hk)).1
  obtain ⟨Φ0, H0⟩ := met (h := h) (lanes := lanes) tot ((2 ^ (64 * F.words) : ℕ) : C.S) Q sh
  have pick (k : Call) : ∃ E : (ℕ → Data) → Entry, (∀ s : St (impl h lanes), ∃ o, ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), Φ k s = o → Executes T Φ k s (E s.env)) ∧
      ∀ P, plan C.toParams F lanes sizes k = some P → fine C.toParams F lanes k → tidy T.arm k →
        ∀ R Q sh known a ι ν (s : St (impl h lanes)) Φ, (impl h lanes).act known k = some a → Before (impl h lanes) (ideal C R Q sh) k a ι ν s → Executes T Φ k s (E s.env) → BehavesAt Φ k P s := by
    by_cases x : ∃ P, plan C.toParams F lanes sizes k = some P ∧ fine C.toParams F lanes k ∧ tidy T.arm k
    · obtain ⟨P, p, q, v⟩ := x
      obtain ⟨E, a, b⟩ := all k P p q v trivial
      exact ⟨E, a, fun P' p' _ _ => Option.some.inj (p.symm.trans p') ▸ b⟩
    · exact ⟨fun _ => ⟨⟨[], []⟩, ⟨"", [], [], [], false, .none⟩, none, [], [], default⟩, fun _ => ⟨none, fun _ _ _ m => nomatch m⟩, fun P p q v => absurd ⟨P, p, q, v⟩ x⟩
  choose E w b using pick
  choose o ho using w
  have parts (k) (hk : k ∈ t.calls) : covered C.toParams F lanes sizes k ∧ sound C.toParams F lanes k := by
    have := f k hk
    simp only [fine, Bool.and_eq_true] at this
    exact this.1
  refine ⟨t, E, e, ⟨fun k s => if isPlain F lanes k ∨ isAssumed k then Φ0 k s else o k s, fun k hk => ?_⟩, fun Φ d => g (impl h lanes) rfl Φ fun k hk => ?_⟩
  · have D := H0 k (parts k hk).2
    unfold Really
    split_ifs with p a
    · intro s d x; simp only [p, true_or, if_true]; exact D.2.1 p s d x
    · intro known x ι ν s y z; simp only [a, or_true, if_true]; exact meets (R := ((2 ^ (64 * F.words) : ℕ) : C.S)) (by push_cast; rfl) (parts k hk).1 D known x ι ν s y z
    · exact fun s => ho k s _ (by simp only [p, a, Bool.false_eq_true, or_self, if_false])
  · have r := d k hk
    have cov := (parts k hk).1
    unfold Really at r
    split_ifs at r with p a
    · exact meets_isPlain p r
    · exact r
    simp only [covered, Bool.or_eq_true, Option.isSome_iff_exists] at cov
    rcases cov with ((x | x) | x) | ⟨P, x⟩
    · exact meets_builtIn x
    · exact absurd x a
    · exact absurd x p
    intro known act ι ν s y z
    have B : Behaves (fun k' s' => if s' = s then Φ k' s' else Φ0 k' s') k P := fun s' pre => by
      by_cases q : s' = s
      · subst q; simpa only [if_true] using b k P x (f k hk) (c k (List.all_eq_true.1 e.2 k hk)).2 _ _ _ _ _ _ _ s' Φ y z (r s') pre
      · simpa only [q, if_false] using (H0 k (parts k hk).2).1 P x s' pre
    simpa only [if_true] using meets_plan (R := ((2 ^ (64 * F.words) : ℕ) : C.S)) (by push_cast; rfl) x B known act ι ν s y z

end NistP.GoSmall.Seam
