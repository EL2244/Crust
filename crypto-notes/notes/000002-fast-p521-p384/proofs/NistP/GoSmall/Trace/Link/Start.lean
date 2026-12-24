import NistP.GoSmall.Trace.Link.Fine
import NistP.GoSmall.Trace.Main
/-! # The premises on tables can be met, on words -/
namespace NistP.GoSmall.Trace.Link
open Ssa
set_option exponentiation.threshold 600
variable {F : Forms} {C : Curve} {lanes : Bool} {h : Pair C F} {files : Ssa.Source} {U : Use}

theorem held {s : St (impl h lanes)} {a : Arg} {x y : ℕ} {l : List ℕ} (e : s.Has a (x :: y :: l)) : ∃ d, is F C.p lanes d (x :: y :: l) := by
  cases a <;> first | exact ⟨_, e⟩ | cases e

/-- What `newComb` returns is a comb of P in memory. -/
theorem comb_held {main secret} (m : MakesTables C (2 ^ (64 * F.words)) files F U main secret false) (w : OnWords h lanes files)
    (z : ∀ x ∈ U.both, x.cells.length = F.layout.limbs x.cls) {P : C.Point} (p : P ≠ 0) (l : (C.encodeU P).length < 2 ^ 63) (one : 1 < C.p) :
    ∃ out, IsComb C U secret 1 P out ∧ (∃ d, is F C.p lanes d (out.getD 1 [])) ∧ ∀ m < U.shape.count, ∃ d, is F C.p lanes d (out.getD (3 + m) []) := by
  let ι : ℕ → List ℕ := fun k => if k = 6 then bytes (C.encodeU P) else if k = 7 then [1] else []
  obtain ⟨t, -, ⟨Φ, d⟩, g⟩ := w _ _ _ _ ι _ _ _ (m.2 P p 1 ι one_pos one rfl rfl rfl)
  obtain ⟨vs, s', r, -, -, f, c⟩ := g Φ d ⟨fun _ => (impl h lanes).zero, fun k => if k = 6 then .bytes (C.encodeU P) else .num 1⟩
    (fun x hx => by simpa [List.map_const', z x hx] using (impl h lanes).rep_zero x.cls)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨rfl, l⟩, ⟨rfl, Nat.one_lt_two_pow (by decide)⟩, trivial, nofun⟩)
  have each (i) (hi : i < r.length) {x y l} (e : r.getD i [] = x :: y :: l) : ∃ d, is F C.p lanes d (r.getD i []) := by
    have := List.Forall₂.get f (f.length_eq ▸ hi) hi
    rw [List.getD_eq_getElem _ _ hi] at e ⊢
    rw [List.get_eq_getElem, List.get_eq_getElem, e] at this
    exact e ▸ held this
  obtain ⟨a, b, n, ⟨x, x1, x2⟩, ⟨y, y1, y2⟩⟩ := c
  exact ⟨r, ⟨a, b, n, ⟨x, x1, x2⟩, ⟨y, y1, y2⟩⟩, each 1 (by omega) x2, fun m hm => each (3 + m) (by omega) (y2 m hm)⟩

/-- STATUS: inputs that hold the comb of G (`HasBase`) exist in a memory of words whose workspaces are zero. -/
theorem base_held {main secret} (o : U.first + U.shape.count ≤ U.head) (m : MakesTables C (2 ^ (64 * F.words)) files F U main secret false) (w : OnWords h lanes files)
    (z : ∀ x ∈ U.both, x.cells.length = F.layout.limbs x.cls) (l : (C.encodeU C.G).length < 2 ^ 63) (one : 1 < C.p) :
    ∃ (ι : ℕ → List ℕ) (s : St (impl h lanes)), HasBase C U ι secret ∧ (∀ k, s.mem k = (impl h lanes).zero) ∧ s.Kept U.both ∧ (∀ k ∈ U.base, is F C.p lanes (s.env k) (ι k)) := by
  obtain ⟨out, ⟨-, -, -, ⟨x, x1, x2⟩, ⟨y, y1, y2⟩⟩, ⟨d, hd⟩, t⟩ := comb_held m w z C.G_ne_zero l one
  haveI : Nonempty Data := ⟨d⟩
  choose! e he using t
  refine ⟨fun i => if i = U.head then out.getD 1 [] else out.getD (3 + (i - U.first)) [], ⟨fun _ => (impl h lanes).zero, fun i => if i = U.head then d else e (i - U.first)⟩,
    ⟨⟨y, y1, fun m hm => ?_⟩, ⟨x, x1, by simpa using x2⟩⟩, fun _ => rfl, fun x hx => by simpa [List.map_const', z x hx] using (impl h lanes).rep_zero x.cls, fun i hi => ?_⟩
  · simp only [if_neg (show U.first + m ≠ U.head by omega), Nat.add_sub_cancel_left]; exact y2 m hm
  · rcases List.mem_cons.1 hi with rfl | hi
    · simpa using hd
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
      have := List.mem_range.1 hm
      simp only [if_neg (show U.first + m ≠ U.head by omega), Nat.add_sub_cancel_left]
      exact he m this

end NistP.GoSmall.Trace.Link
