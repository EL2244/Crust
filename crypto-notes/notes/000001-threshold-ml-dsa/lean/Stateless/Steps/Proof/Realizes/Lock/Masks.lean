import Stateless.Steps.Proof.Realizes.Lock.Truth
/-! # Two runs in step: the masks of the top bits at step 5

The halves of `η` of an honest evaluator are the same in both games if the other evaluator is honest. If it is `J`, they differ by
the simulator's shift. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B64)
open Stateless.Sessions (Pieces Book label)

variable {P : Setup} {s : Sess} {y : Place}
/-- Halves of `η` that are 0 outside the session's coordinates. -/
def Tight (s : Sess) (η : Tops) : Prop := ∀ k i (t : Fin 4), ¬ (s.Uses k i ∧ (t : ℕ) < s.C.κ) → η k i t = 0
theorem tight_topsOf (h : Fin 64 → Fin 1536 → List Bit) : Tight s (topsOf s h) := fun _ _ _ c => if_neg c
theorem Tight.shape {η : Tops} (h : Tight s η) (hy : y ≠ 0) (t : P.F.E) :
    shape s (s.C.E + 3) y (across y) (planesOf η, 0, 0, 0, 0, t, 0) = (planesOf η, 0, 0, 0, 0, t, 0) := by
  refine Prod.ext ?_ (by simp [Steps.shape, funext_iff])
  rw [shape_bits _ _ _ hy (across_ne_zero y)]
  funext k i w
  refine ite_eq_left_iff.2 fun c => ?_
  simp only [planesOf]
  split_ifs with hw
  · exact (h k i _ fun u => c ⟨u.1, .inr ⟨rfl, u.2⟩⟩).symm
  · rfl
theorem topsIn_planesOf (η : Tops) : topsIn (planesOf η) = η := by
  funext k i t
  rw [topsIn, planesOf, dif_pos (show ((Fin.castLE _ t : Fin 256) : ℕ) < 4 from t.isLt)]
  rfl

namespace Fix
variable {X : Fix P} {mu : Bytes} {views : ℕ → B64} {slots : ℕ → Slots} {n : ℕ} {l : Dig} {S S' : B64 → Option Planes} {F F' : Pieces}
/-- The output of a run that follows the steps. -/
theorem canon_output (k i r) : let h := X.canon F S s l views n
    s.C.output r (s.C.opened (h 1 k i) (h 2 k i) r (s.C.E + 1)) (s.C.eta (h 1 k i)) (s.C.eta (h 2 k i)) =
      (pieceIndex X.A s l F s.S.E₂ k i + pieceIndex X.A s l F s.S.E₁ k i + r) / 2 ^ s.C.b % 2 ^ s.C.κ :=
  computes s.kind s.plan _ _ r (fun m => (upTo n (X.strm S s.S.E₂ views) m).at k i) fun m => (upTo n (X.strm S s.S.E₁ views) m).at k i
/-- The masks of an evaluator read the stream that it shares with the dealer. -/
theorem canon_eta (hy : y ≠ 0) (h : s.party (across y) ≠ X.J) (k i t) :
    s.C.eta (X.canon F S s l views n y k i) t = s.C.eta (X.canon F' S' s l views n y k i) t := by
  rcases place_cases hy with rfl | rfl
  · simp only [canon, if_true, strm_held (j := s.S.E₂) h]; exact eta_half₁ ..
  · simp only [canon, strm_held (j := s.S.E₁) h]; exact eta_dealt₂ ..
/-- **The simulator's shift.** If both games opened the same values, the masks of the honest evaluator differ by the shift. -/
theorem tops_shift (hX : X.Ok) (hv : s.Valid) (hy : y ≠ 0) (me : s.party y ≠ X.J) (hO : s.party (across y) = X.J) :
    let h := X.canon X.F S s (label mu) views n
    let h' := X.canon (blank X.J X.n) S' s (label mu) views n
    (∀ k i, s.Uses k i → ∀ j < s.C.opens.length, s.C.opened (h 1 k i) (h 2 k i) (X.r X.F s (label mu) k i) (s.C.E + 1) j =
      s.C.opened (h' 1 k i) (h' 2 k i) (X.r (blank X.J X.n) s (label mu) k i) (s.C.E + 1) j) →
    topsOf s (h y) = topsOf s (h' y) + shiftTo X.A X.J X.n ⟨y, s, label mu, X.g (label mu), 0⟩ (X.shown s mu).1 := by
  intro h h' e
  funext k i t
  simp only [Pi.add_apply, topsOf, shiftTo]
  split_ifs with c
  swap
  · exact (add_zero _).symm
  have er : X.r (blank X.J X.n) s (label mu) = X.r X.F s (label mu) :=
    (offJ_two hX).r (by rcases place_cases hy with rfl | rfl; exacts [.inr hO, .inl hO])
  have a := bit_lessTop (v := (X.shown s mu).1 (s.item k) i) s.order.κ_le _ c.2 ((canon_output (X := X) (F := X.F) (S := S)
    (l := label mu) (views := views) (n := n) k i (X.r X.F s (label mu) k i)).trans (by rw [shown_at hv mu c.1, Nat.mod_mod]))
  have b := bit_lessTop s.order.κ_le _ c.2 (canon_output (X := X) (F := blank X.J X.n) (S := S') (l := label mu) (views := views)
    (n := n) k i (X.r (blank X.J X.n) s (label mu) k i))
  conv_lhs at a => rw [← er]
  have o : s.C.eta (h (across y) k i) t = s.C.eta (h' (across y) k i) t :=
    canon_eta (across_ne_zero y) (by rwa [across_across hy]) ..
  refine Eq.trans ?_ (congrArg₂ (fun u v => s.C.eta (h' y k i) t + (u + v)) b a).symm
  rw [← e k i c.1 _ (topAt_lt c.2)]
  have key : ∀ e a b a' b' : Bit, b = b' → a = a' + (e + a' + b' + (e + a + b)) ∧ a = a' + (e + b' + a' + (e + b + a)) := by decide
  rcases place_cases hy with rfl | rfl
  exacts [(key _ _ _ _ _ o).1, (key _ _ _ _ _ o).2]

variable {a b : St P} {z : Run P Unit} {z' : Run P Shown} {msg msg' : Msgs P}
/-- Between two honest evaluators, the masks are the same in both games. -/
theorem Placed.tops_eq (A : X.Placed X.one a s mu views slots y n z msg) (B : X.Placed X.two b s mu views slots y n z' msg')
    (hy : y ≠ 0) (h : s.party (across y) ≠ X.J) :
    topsOf s (halfE X.one.F X.A s (label mu) y z) = topsOf s (halfE X.two.F X.A s (label mu) y z') := by
  refine topsOf_congr fun k i _ t => ?_
  rcases place_cases hy with rfl | rfl
  · rw [A.half_one, B.half_one]; exact canon_eta hy h ..
  · simp only [halfE, A.stB (by decide), B.stB (by decide), strm_held (j := s.S.E₁) h]; exact eta_half₂ ..
/-- Beside a corrupt evaluator, both games opened the same values. -/
theorem Placed.seen_eq (A : X.Placed X.one a s mu views slots y (s.C.E + 2) z msg)
    (B : X.Placed X.two b s mu views slots y (s.C.E + 2) z' msg') (R : X.Rel s y (s.C.E + 2) z z' msg msg') (hy : y ≠ 0)
    (hO : s.party (across y) = X.J) : z.mine + z.theirs = z'.mine + z'.theirs := by
  rw [A.mine hy, A.theirs hy, B.mine hy, B.theirs hy]
  congr 1 <;> refine sum_congr rfl fun m hm => congrArg Prod.fst ?_ <;> have := (mem_Icc.1 hm).2
  · exact (R.gave m (by omega) _ (due_shares hy hm).1).held (holds_iff.2 (.inr hO))
  · exact (R.took m (by omega) _ (due_shares hy hm).2).held (holds_iff.2 (.inl hO))

/-! ## Records on a history -/
variable {D : Recs P} {zs : Notes} {c : St P × Book} {ρ : Rec P} {x : Place}
/-- The record of an honest party at a view of a history. -/
theorem Inv.placed (h : X.Inv D zs a c) (e : D (s.party x, views n) = some ρ) (bl : s.blank = s) (hl : mu.length = 64)
    (H : Hist a.T s (label mu) views slots n) (hn : s.C.E + 1 ≤ n) : X.Placed X.one a s mu views slots x n ρ.one.z ρ.one.msg ∧
      X.Placed X.two c.1 s mu views slots x n ρ.two.z ρ.two.msg ∧ X.Rel s x n ρ.one.z ρ.two.z ρ.one.msg ρ.two.msg ∧
      X.Started zs c.2 s mu x := by
  have r := h.recs _ _ e
  obtain ⟨rfl, rfl, rfl, rfl, ev, es⟩ := h.at_place e bl hl H
  exact ⟨r.baseA.placed r.ownA r.started.honest hn ev es, r.baseB.placed r.ownB r.started.honest hn (r.views_eq ▸ ev) es, r.rel,
    r.started⟩
/-- A message that was due is of steps 1 to 5 in both games, or in neither. -/
theorem Heard.sealed_or {V sent d inbox inbox'} (h : X.Heard D a s mu y n V sent d inbox inbox') (due : s.Due n x y) :
    ((∀ m, inbox x ≠ some (.sealed m)) ∧ ∀ m, inbox' x ≠ some (.sealed m)) ∨ ∃ m m', inbox x = some (.sealed m) ∧
      inbox' x = some (.sealed m') ∧ if s.party x = X.J then m = m' else
        ∃ ρ, D (s.party x, V) = some ρ ∧ m = ρ.one.msg n x y ∧ m' = ρ.two.msg n x y := by
  obtain ⟨⟨m, t⟩, e⟩ := Option.isSome_iff_exists.1 ((h.due x).2.2 due)
  by_cases k : ∃ c, m = .sealed c
  · obtain ⟨c, rfl⟩ := k
    have := h.sealed x c t e
    split_ifs at this ⊢
    · exact .inr ⟨_, _, this.1, this.2.trans this.1, rfl⟩
    · obtain ⟨ρ, e, -, -, -, -, u, u'⟩ := this
      exact .inr ⟨_, _, u, u', ρ, e, rfl, rfl⟩
  · obtain ⟨u, u', -⟩ := h.clear x m t e (not_exists.1 k)
    exact .inl ⟨fun c v => k ⟨c, Option.some.inj (u.symm.trans v)⟩, fun c v => k ⟨c, Option.some.inj (u'.symm.trans v)⟩⟩
/-- One call of a hook in both games. -/
theorem Both.hook {x : Ext P Unit} {x' : Ext P Shown} {Q : Ext.Reply P x → Ext.Reply P x' → St P → St P × Book → Prop}
    (h : Q (X.real x) (X.sim x' c.2).1 a (c.1, (X.sim x' c.2).2)) : X.Both a c (ext x) (ext x') Q := by
  unfold Both ext
  rw [lawWith_call, lawWith_call]
  simp only [world, realHost, simHost, PMF.pure_map]
  exact Coupled.pure (.inr h)
end Fix
theorem bodyFrom_of {Q : Type} {R : Q → Type} {inbox : Place → Option (Payload P)} {x : Place} {m : Body P}
    (e : inbox x = some (.sealed m)) : bodyFrom (Q := Q) (R := R) inbox x = pure m := by rw [bodyFrom, e]
theorem bodyFrom_not {Q : Type} {R : Q → Type} {inbox : Place → Option (Payload P)} {x : Place}
    (e : ∀ m, inbox x ≠ some (.sealed m)) : bodyFrom (Q := Q) (R := R) inbox x = failure := by
  unfold bodyFrom; split
  · exact absurd ‹_› (e _)
  · rfl
end Stateless.Steps.Ops
