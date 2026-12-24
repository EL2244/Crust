import Rep3.Spec.Circuit
import Rep3.Basic.Fields
/-! Bad listings are not valid, for any program. -/
namespace Faest.Rep3.BadListings

def key (j : Nat) : Lin := (·.val (.input 0 j))
def ρ (n : Nat) : Lin := (·.val (.mask [n]))
def z (n : Nat) : Lin := (·.val (.result [n]))
def one : Lin := fun _ => 1
def nil : Lin := fun _ => 0
def pubd (n : Nat) (x y a : Lin) : Product := ⟨[n], .F2, x, y, a, true⟩
def prod (n : Nat) (x y : Lin) : Product := ⟨[n], .F2, x, y, nil, false⟩
def zero : State := ⟨fun _ => 0, fun _ => 0⟩
def wrap (l : List Instr) : List Instr := [.mask [0] .F2, .mask [1] .F2] ++ l ++ [.check, .opening []]
def Bad (l : List Instr) : Prop := ∀ P, ¬ (Listing.seq l .done).Valid P

theorem branch : ∀ l, (Listing.seq l .done).Branch l
  | [] => .done
  | i :: l => .step (List.replicate i.opens.length false) (by simp) (branch l)

theorem usesX {p : Product} {w} (s : State) (h : p.x (s.set w 1) ≠ p.x s) : p.Uses w := ⟨p.x, by simp [Product.operands], s, 1, h⟩
theorem usesA {p : Product} {w} (s : State) (h : p.a (s.set w 1) ≠ p.a s) : p.Uses w := ⟨p.a, by simp [Product.operands], s, 1, h⟩

/-- Only (L1) is used. -/
theorem byL1 {l} (before p after n w) (e : products l = before ++ p :: after) (m : p.masked = true) (path : Path (products l) n w)
    (u : p.Uses w) (no : n ∉ before.map (·.name)) : Bad l := fun _ v =>
  have ⟨q, hq, e, _⟩ := (v.wellFormed _ (branch l)).masks before p after e m n w path u
  no (List.mem_map.2 ⟨q, hq, e⟩)

theorem sameMaskTwice : Bad (wrap [.layer [pubd 0 (key 0) one nil, pubd 0 (key 1) one nil]]) :=
  fun _ v => absurd (v.wellFormed _ (branch _)).names (by decide +kernel)

/-- The second product cancels its own mask and so publishes under the first. -/
theorem reuseByAddend : Bad (wrap [.layer [pubd 0 (key 0) one nil], .layer [pubd 1 (key 1) one fun s => ρ 0 s + ρ 1 s]]) :=
  byL1 [pubd 0 (key 0) one nil] (pubd 1 (key 1) one fun s => ρ 0 s + ρ 1 s) [] [1] _ rfl rfl .start (usesA zero (by decide +kernel)) (by decide +kernel)

theorem ownProduct : Bad (wrap [.layer [prod 2 (ρ 0) (key 0)], .layer [prod 3 (z 2) one], .layer [pubd 0 (z 3) one nil]]) :=
  byL1 [prod 2 (ρ 0) (key 0), prod 3 (z 2) one] (pubd 0 (z 3) one nil) [] [0] (.result [3]) rfl rfl
    (.through (p := prod 3 (z 2) one) (.through (p := prod 2 (ρ 0) (key 0)) .start (.head _) rfl (usesX zero (by decide +kernel)))
      (.tail _ (.head _)) rfl (usesX zero (by decide +kernel))) (usesX zero (by decide +kernel)) (by decide +kernel)

theorem wrongOrder : Bad (wrap [.layer [pubd 1 (ρ 0) (key 1) nil, pubd 0 (key 0) one nil]]) :=
  byL1 [] (pubd 1 (ρ 0) (key 1) nil) [pubd 0 (key 0) one nil] [0] _ rfl rfl .start (usesX zero (by decide +kernel)) (by decide +kernel)

/-- The coefficient of its own mask is a published value. -/
theorem publishedCoefficient : Bad (wrap [.layer [pubd 0 (key 0) one nil], .layer [pubd 1 (key 1) one fun s => s.pub [0] * ρ 1 s]]) :=
  byL1 [pubd 0 (key 0) one nil] (pubd 1 (key 1) one fun s => s.pub [0] * ρ 1 s) [] [1] _ rfl rfl .start
    (usesA (zero.publish [0] 1) (by decide +kernel)) (by decide +kernel)

theorem shortMask : Bad [.mask [0] .F2, .layer [⟨[0], .F16, key 0, one, nil, true⟩], .check, .opening []] := fun _ v => by
  have := ((v.wellFormed _ (branch _)).allowed [.mask [0] .F2] _ _ rfl _ (.head _)).2 rfl
  simp at this

theorem noCheck : Bad [.layer [prod 0 (key 0) (key 1)], .opening [z 0]] := fun _ v => by
  have := ((v.wellFormed _ (branch _)).allowed [.layer [prod 0 (key 0) (key 1)]] _ _ rfl).1
  simp [unchecked, Instr.products] at this

theorem freeProduct : Bad [.opening [fun s => key 0 s * key 1 s]] := fun _ v =>
  absurd ((((v.wellFormed _ (branch _)).allowed [] _ _ rfl).2 _ (.head _)).1 (fun _ => 0) (zero.set (.input 0 0) 1).val (zero.set (.input 0 1) 1).val)
    (by decide +kernel)

theorem opensMask : Bad [.mask [0] .F2, .layer [pubd 0 (key 0) one nil], .check, .opening [ρ 0]] := fun _ v => by
  have := congrArg Output.opened ((v.computes (fun _ => 0) 0 fun _ => 0).trans (v.computes (fun _ => 0) 0 fun _ => 1).symm)
  simp [Listing.seq, Listing.run, readBits, Instr.opens, Instr.run, pubd, ρ, State.set, State.publish] at this

/-- Control: the layer of `wrongOrder`, reversed, satisfies (L1). -/
theorem rightOrder : let ps := [pubd 0 (key 0) one nil, pubd 1 (ρ 0) (key 1) nil]
    ∀ before p after, ps = before ++ p :: after → ∀ n w, Path ps n w → p.Uses w → Publishes before n := by
  intro ps before p after e n w path u
  cases path with
  | through _ m k _ => simp [ps] at m; rcases m with rfl | rfl <;> simp [pubd] at k
  | start =>
    obtain ⟨l, hl, s, v, h⟩ := u
    match before, e with
    | [], e => simp only [ps, List.nil_append] at e; cases e; simp [Product.operands, pubd] at hl; rcases hl with rfl | rfl | rfl <;> simp [key, one, nil, State.set] at h
    | [_], e =>
      simp only [ps, List.cons_append, List.nil_append] at e; cases e; simp [Product.operands, pubd] at hl; rcases hl with rfl | rfl | rfl <;> simp [key, ρ, nil, State.set] at h
      exact ⟨_, .head _, h.1, rfl⟩
    | _ :: _ :: _, e => simp [ps] at e

theorem all : True := have := sameMaskTwice; have := reuseByAddend; have := ownProduct; have := wrongOrder; have := publishedCoefficient
  have := shortMask; have := noCheck; have := freeProduct; have := opensMask; have := rightOrder; trivial
#print axioms all
end Faest.Rep3.BadListings
