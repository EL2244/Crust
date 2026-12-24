import Sylvanite.Spec.Math.Quantum.PrfGateDefs
/-! `σHit`, `σRest` and `σGate` meet `Reads`. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)

variable {M : Reg (Q S QR)}

theorem on_keeps (q : Query (R S RR) M) (p H w) : q.at' (q.onPart p H w) = q.at' w := by
  simp only [Query.onPart, Equiv.coe_fn_mk]; split_ifs <;> simp [q.keeps]

theorem on_congr (q : Query (R S RR) M) {p p' H H'} (w) (hp : p (q.at' w) ↔ p' (q.at' w))
    (hH : p (q.at' w) → ∀ c, q.at' w = some c → H c = H' c) : q.onPart p H w = q.onPart p' H' w := by
  simp only [Query.onPart, Equiv.coe_fn_mk]
  by_cases h : p (q.at' w)
  · rw [if_pos h, if_pos (hp.1 h)]; exact q.reads _ _ _ (hH h)
  · rw [if_neg h, if_neg (mt hp.2 h)]

theorem hit_congr {cor η η' a} {c : Option (Q S QR)}
    (h : ∀ p, (c.bind K.tri).map (·.1) = some p → η p = η' p) :
    GateHit K G cor η a c ↔ GateHit K G cor η' a c :=
  exists₂_congr fun p v => and_congr_right fun e => by rw [h p (by simp [e])]

theorem reads_hit (q : Query (R S RR) M) (cor z H₀) : Reads K q (σHit K G q cor z H₀) where
  reads _ _ w h := Prod.ext (on_congr q w.1 (hit_congr K G h) fun _ _ _ => rfl) rfl
  keeps _ w := on_keeps q _ _ w.1

theorem reads_rest (q : Query (R S RR) M) (cor H) : Reads K q (σRest K G q cor H) where
  reads η η' w h := Prod.ext (on_congr q w.1 (by rw [hit_congr K G h]) fun _ c e => by
    rcases c with (_ | _ | ⟨kid, t, x⟩ | _ | _ | _) | _ <;> try rfl
    cases ei : K.idx kid with
    | none => simp [Keys.join, ei]
    | some i => simpa [Keys.join, ei] using h (i, t, x) (by simp [e, Keys.tri, ei])) rfl
  keeps _ w := on_keeps q _ _ w.1

theorem reads_gate (q : Query (R S RR) M) (s z H) : Reads K q (σGate K q s z H) where
  reads η η' w h := Prod.ext (on_congr q w.1 Iff.rfl fun _ c e => by
    rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
    cases ei : K.idx kid with
    | none => simp [Keys.over, ei]
    | some i => simp [Keys.over, ei, gated, h (i, t, x) (by simp [e, Keys.tri, ei])]) rfl
  keeps _ w := on_keeps q _ _ w.1

end Sylvanite.Suite.QPrf
