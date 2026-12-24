import Sponge.Real
import Small.BinKit
/-! The checks on the place of keccak_f, and the statements for a binary as it is written down. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

def apartFrom (k span : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | a, p :: l => (k ≤ a || a + p.1 ≤ k + span) && apartFrom k span (a + p.1) l
theorem apartFrom_at {k span : Nat} : ∀ {l : List (Nat × Nat)} {a j n v : Nat}, apartFrom k span a l = true → l[j]? = some (n, v) →
    k ≤ a + ((l.take j).map (·.1)).sum ∨ a + ((l.take j).map (·.1)).sum + n ≤ k + span
  | p :: l, a, 0, n, v, h, e => by
    cases e
    simp only [apartFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | p :: l, a, j + 1, n, v, h, e => by
    simp only [apartFrom, Bool.and_eq_true] at h
    have := apartFrom_at (j := j) h.2 e
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega
def Data.permOk (D : Data) (S : Source) (k : Nat) : Bool :=
  (S.E.lookup kf).isNone && (S.L.lookup kf).isNone &&
  (D.tbl kf).any (fun i => i.at_ == k && 16 ≤ i.room && 1 ≤ i.cost && k < (D.parts.map (·.1)).sum) &&
  D.info.all (fun x => x.1 == kf || x.2.at_ != k) && D.gates.all (fun g => D.off g.2.part != k) && apartFrom k D.T.span 0 D.parts
theorem Data.permOk_of {D : Data} {S : Source} {k : Nat} (look : S.H.lookup kf = some Kp.keccak_f) (h : D.permOk S k = true) :
    D.PermOk S k := by
  simp only [Data.permOk, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, i, hi, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨look, ⟨h1, h2⟩, ⟨i, hi, h3.1.1.1, h3.1.1.2, h3.1.2, (length_unpack D.parts).symm ▸ h3.2⟩, fun f i e n => ?_, h5, fun j n v e => ?_⟩
  · exact (h4 _ (mem_of_lookup e)).resolve_left n
  · have := apartFrom_at h6 e
    simpa only [Nat.zero_add, Data.off] using this

theorem carried_on {ε : Type} {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source} {entries : List (String × Nat × Nat)}
    {code : ε → Proc} {k : Nat} (hL : Lowers (D.cfg vec)) (hS : S.Ok) (hD : D.Ok vec S) (hK : D.PermOk S k)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.gate x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (he : ∀ e, code e ∈ S.E.map (·.2)) {T : Target} (hT : D.T = T) :
    let B := written T D.parts D.stack D.hooks entries code
    Sponged k B code (D.spongeOn S k) ∧ Permutes k B code (D.keccak S k) := by
  subst hT
  have m : ∀ e, (key (code e).head.name, code e) ∈ S.E := fun e => by
    obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
    rw [← k, ← hS.keys x (by simp [hx])]; exact hx
  have b : Built D vec S code := ⟨hL, walks, hS, hD, m⟩
  have e : written D.T D.parts D.stack D.hooks entries code = D.binary code := by
    unfold written Data.binary
    congr 1; funext e
    rw [beq_iff_eq.1 (List.all_eq_true.1 places _ (m e))]
  exact ⟨e ▸ b.sponged hK, e ▸ b.permutes hK⟩
end Small
