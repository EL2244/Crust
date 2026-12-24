import QuantumJoin.CompiledWallet
/-! The history digest: a chain of oracle calls, one place for each link, and its reading. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin
open QueryEngine
abbrev Hist (Bl : Type) (N : ℕ) := {l : List Bl // l.length ≤ N}
instance {Bl : Type} [Finite Bl] {N} : Fintype (Hist Bl N) := @Fintype.ofFinite _ (List.finite_length_le _ _).to_subtype
def fit {Bl Fo : Type} {N : ℕ} (l : List Bl) (f : Fo) : Option (Hist Bl N × Fo) := if h : l.length ≤ N then some (⟨l, h⟩, f) else none
/-- Link a of the chain hashes the digest below and entry a. Other calls of the oracle (those of block proofs) are free. -/
structure ZidChain {X Pl : Type} (pl : X → Pl) (Y Bl : Type) (N : ℕ) where
  call : Fin N → Y → Bl → X
  read : X → Y × Bl
  read_call : ∀ a y b, read (call a y b) = (y, b)
  place : ℕ → Pl
  place_inj : Function.Injective place
  pl_call : ∀ a y b, pl (call a y b) = place a
namespace ZidChain
variable {X Pl Y Bl : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y] {pl : X → Pl} {N : ℕ} (C : ZidChain pl Y Bl N)
/-- Follow a digest down a links. -/
def walk : ℕ → Y → Tr Pl X Y (Option (List Bl))
  | 0, _ => .ret (some [])
  | a + 1, y => .ask (C.place a) y fun c => Option.elim c (.ret none) fun x =>
      (walk a (C.read x).1).bind fun o => .ret (o.map (· ++ [(C.read x).2]))
theorem walk_count (f : Pl → Y → WithTop X) (π) : ∀ a y, (C.walk a y).count f π ≤ if ∃ j < a, C.place j = π then 1 else 0
  | 0, _ => Nat.zero_le _
  | a + 1, y => by
    have i : (Option.elim (f (C.place a) y) (Tr.ret none) fun x => (C.walk a (C.read x).1).bind
        fun o => .ret (o.map (· ++ [(C.read x).2]))).count f π ≤ if ∃ j < a, C.place j = π then 1 else 0 := by
      rcases f (C.place a) y with _ | x
      exacts [Nat.zero_le _, (Tr.count_bind _ _ _ _).trans_le (walk_count f π a _)]
    rw [walk, Tr.count]
    by_cases e : C.place a = π
    · rw [if_neg fun ⟨j, hj, c⟩ => hj.ne (C.place_inj (c.trans e.symm))] at i
      rw [if_pos e, if_pos ⟨a, by omega, e⟩]; omega
    · rw [if_neg e, zero_add]
      refine i.trans ?_
      split_ifs with b c
      exacts [le_rfl, absurd (b.imp fun j hj => ⟨by omega, hj.2⟩) c, Nat.zero_le _, le_rfl]
theorem walk_len (f : Pl → Y → WithTop X) : ∀ a y l, (C.walk a y).eval f = some l → l.length = a
  | 0, _, _, h => by cases h; rfl
  | a + 1, y, l, h => by
    rw [walk, Tr.eval] at h
    generalize f (C.place a) y = c at h
    rcases c with _ | x
    · cases h
    · obtain ⟨l, k, rfl⟩ := Option.map_eq_some_iff.1 ((Tr.eval_bind _ _ _).symm.trans h)
      rw [List.length_append, walk_len f a _ _ k]; rfl
/-- The log holds the chain over the entries bs, with digests zs. -/
def Logged (log : DB X Y) (bs : List Bl) (zs : ℕ → Y) : Prop :=
  ∀ (j : Fin N) b, bs[j.1]? = some b → log (C.call j (zs j) b) = some (zs (j + 1))
variable {C}
theorem walk_log {log D bs zs} (n : bs.length ≤ N) (a : C.Logged log bs zs) (c : Cons pl log D) : ∀ k ≤ bs.length,
    (C.walk k (zs k)).eval (lk pl D) = some (bs.take k)
  | 0, _ => rfl
  | k + 1, hk => by
    have := c _ _ (a ⟨k, hk.trans n⟩ _ (List.getElem?_eq_getElem hk))
    rw [C.pl_call] at this
    rw [walk, Tr.eval, this]
    show ((C.walk k (C.read _).1).bind _).eval _ = _
    rw [C.read_call, Tr.eval_bind, walk_log n a c k (by omega), Tr.eval, List.take_succ, List.getElem?_eq_getElem hk]; rfl
end ZidChain
end LedgerJoin
