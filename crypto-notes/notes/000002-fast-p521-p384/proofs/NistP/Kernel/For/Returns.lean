import NistP.Kernel.For.Small
/-! # Calls with many results: they stand first in the contract, in their order -/
namespace NistP.Kernel.Small
open Isa.Kernel
open NistP.Small Isa Isa.Core Isa.X86 Isa.Sym

def lined : List Place → Nat → List (Place × Val) → Bool
  | [], _, _ => true
  | _, _, [] => false
  | a :: r, k, e :: s => e == (a, .out k) && r.head?.all (a.key < ·.key) && lined r (k + 1) s

theorem lined_sound : ∀ {l k s}, lined l k s → (∀ a ∈ l.head?, ∀ b ∈ l, a.key ≤ b.key) ∧ ∀ e ∈ l.zipIdx k, s.lookup e.1 = some (.out e.2)
  | [], _, _, _ => by simp
  | a :: r, k, e :: s, h => by
    simp only [lined, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, n⟩, h⟩ := h
    obtain ⟨m, t⟩ := lined_sound h
    have lt : ∀ b ∈ r, a.key < b.key := fun b hb => by
      obtain _ | ⟨c, r⟩ := r
      · cases hb
      · exact Nat.lt_of_lt_of_le (by simpa using n) (m c rfl b hb)
    refine ⟨fun _ e b hb => by cases e; rcases List.mem_cons.1 hb with rfl | hb; exacts [Nat.le_refl _, Nat.le_of_lt (lt b hb)], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · simp [List.lookup]
    · have : (e.1 == a) = false := beq_false_of_ne fun q => Nat.lt_irrefl _ (q ▸ lt e.1 (List.fst_mem_of_mem_zipIdx he))
      simp only [List.lookup, this, t e he]

/-- Call.returns but for the results -/
def returnsBut (g : Call) (A : Abi) (nD : Nat) (c : Contract) : Bool :=
  (g.secret || let t := placeTrie (let was := g.known; c.post.filterMap fun | (.cell b k, v) => if (was.get k).getD (.inp (g.atControl + 1 + k)) == v then none else some (.cell b k) | _ => none); (g.keeps ++ g.consts.map (·.1)).all fun k => (t.get (Place.cell (nD + 2) k).key).isNone) &&
  c.exit == .inp g.nArg && c.post.lookup (.reg A.sp) == some (.ptr nD (.ofNat 64 (g.stack + Call.above A))) &&
  A.saved.zipIdx.all (fun e => c.post.lookup (.reg e.1) == some (.inp (g.nArg + 1 + e.2))) &&
  A.control.all (fun l => [some (.inp g.atControl), some (.low g.atControl 0)].contains (c.post.lookup (.reg l)))

@[kernel_rule] theorem returns_rule {g : Call} {A nD c} (a : returnsBut g A nD c = true)
    (b : (lined (g.outs A nD) 0 c.post || (g.outs A nD).zipIdx.all fun e => c.post.lookup e.1 == some (.out e.2)) = true) : g.returns A nD c = true :=
  Bool.and_eq_true_iff.2 ⟨a, (Bool.or_eq_true_iff.1 b).elim (fun b => List.all_eq_true.2 fun e he => beq_iff_eq.2 ((lined_sound b).2 e he)) id⟩

end NistP.Kernel.Small
