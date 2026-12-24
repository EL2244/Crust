import ExactSeeds.Shares.Witness.FurtherMacsRun
import ExactSeeds.Shares.Witness.Engine
/-! # Control in the game: the test of MACs is left out

After a round of approval, panels of more than `f` parties send Top, and an approver need not be among them. Only the test of MACs keeps them
from sending on a message that an honest approver has not approved. If this test is left out, holder 2 sends Top on any sum. Its message and
that of the corrupt holder give the bits of `w₁` at each place whose panel they fill. The ideal engine shows no bit, since the attempt has
not settled. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State)

section General
variable {Γ : Profile} {G : Engine Γ} (ρ : Rule) {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out)
  (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The parties, but that each sum of MACs passes. -/
def untested : G.Side ρ Q R (State Γ.N (Held ρ)) := { parties ρ C cap hash a s hid with admits := fun _ _ _ _ st => pure (True, st) }
variable {ρ C} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {b : Fin G.most} {k : Fin (6 * 256)} {i : Fin 4}
/-- At Top the honest code of a corrupt holder reads only its named points and known pads. -/
theorem top_corrupt (V : G.Valid) (c : C ⊆ G.plus.1) {l : G.H} (h : l ∈ C) : (speech A t₀ d (hid.mix C t) u l).1 b (.plain .two (.top k i)) =
    (message A t₀ (d.named l) t u l).1 b (.plain .two (.top k i)) := by
  have e : d.at (some l) = d.named l := funext fun _ => funext fun _ => SeedEngine.Points.fill_mem (V.zero _) _ _ (c h)
  simp only [speech, e, message, padding, Streams.mix]
  rw [sum_congr rfl fun _ _ => by rw [if_neg fun n => n l (Sym2.mem_mk_left ..) h]]; rfl
/-- The messages of a panel at a place of Top sum to the value of its wire. -/
theorem top_heard (V : G.Valid) (l : Γ.f < #(u.senders t₀ b (.plain .two (.top k i)))) :
    heard A t₀ d t u b (.plain .two (.top k i)) = d.val .two (.top (u.seen b).name k i) := by
  have p : Lies (Spot.pts (G := G) (.plain .two (.top k i))) Γ.f (termAt A d t u b (.plain .two (.top k i))) := by
    simp only [Lies, termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero]
    exact lies_wire V d t _ .two _
  rw [heard_eq p l]; simp only [termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero]
  exact V.bits _
/-- The ideal engine refuses Top on an attempt that has not settled. -/
theorem ideal_hides_top {Q₀ τ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (pk) (val : Values Q R Γ.N ρ τ) {st : State Γ.N τ}
    {y : Name} (h : st.settled y = none) : Protocol.host Γ ρ C cap up hash pk val (.inr (.top y)) st = pure (.refused, st) := by
  simp only [Protocol.host, h, ne_eq, not_true, if_false]
end General

namespace Picks
variable {σ : Slots} {G : Engine (voted σ)} {ρ : Rule} (x : Picks G ρ) (W : World)
/-- The sum of an answer and of the message that the honest code gives holder 0, at the places of Top. -/
def adds (pk : Online.Key) (b : Fin G.most) (g g₀ : G.Dg) : G.Answer ρ → Option (Fin (6 * 256) → Fin 4 → ZMod 2)
  | .sent y => some fun k i => y.1 b (.plain .two (.top k i)) +
      (message pk.1.2 pk.2 ((x.passed g).named 0) (x.passed g).streams (x.view g g₀) 0).1 b (.plain .two (.top k i))
  | _ => none
/-- The program. It gives holder 2 the sum `F` of what it has seen, and adds the messages of Top if holder 2 sends one. -/
def unapproved (F : G.Dg × G.Dg × G.Answer ρ → G.Mac) (b : Fin G.most) (pk : Online.Key) :
    G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.opening W >>= fun y => asks W (.approved 2 0 (F y)) >>= fun o => pure (x.adds pk b y.1 y.2.1 o)
/-- It calls `H'` once, starts one run, makes one offer and asks for one test of approvals. -/
theorem unapproved_counts (F b pk) : Counts.Bound (G := G) ⟨1, 1, 1, 0, 1⟩ (x.unapproved W F b pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [unapproved, opening, asks, call, bind, Prog.bind, pure, Prog.Calls]

variable {W} {cap : ℕ} {a : Rho × Mat} {s : Pair} {side : Parties G ρ W}
/-- Parties that let the sum pass send on the first view. -/
theorem acts_admitted (pk) (k : Orderly cap a s side) (y g g₀ h) (ok : side.admits (x.waiting g g₀) 2 (x.view g g₀) y (x.started h) =
    pure (True, x.started h)) : actsOver W pk side (.inr (.approved 2 0 y)) (x.waiting g g₀, x.started h) =
      speaks pk side (x.waiting g g₀) 2 0 (x.view g g₀) .done (x.admitted h) := by
  have r : ((x.waiting g g₀).runs 2)[0]? = some (some (false, x.view g g₀)) := by simp [waiting]
  simp only [actsOver, front, r, ok, pure_bind, if_true, x.rules_approved k]
variable (W a s)
/-- **Control.** Leave out the test of MACs. Whatever the streams, the draws, the oracle and the sum are, holder 2 sends Top. The program gets
the bits of `w₁` at each place whose panel does not hold holder 1. No holder has approved a message, holder 1 has started no run, no attempt
has settled and no message is signed. -/
theorem untested_top (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) (hid : G.Streams) (F) :
    Leaves (fun y => (∃ w, y.1 = some w ∧ ∀ k, 1 ∉ G.tops univ {0, 1} k →
          ∀ i, w k i = bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        (∀ j, (y.2.2.party j).approves = []) ∧ (y.2.2.party 1).runs = [] ∧ (∀ z, y.2.2.settled z = none) ∧ y.2.2.signed = [])
      (endsOver W (a, image a.2 s) (untested ρ {0} cap (hashIn G W) a s hid) (x.unapproved W F ⟨0, l⟩ (a, image a.2 s))) := by
  have k : Orderly cap a s (untested ρ {0} cap (hashIn G W) a s hid) := ⟨rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩
  refine leaves_bind (k := fun r => pure r.1) (x.opening_waits _ k l cp (fun g g₀ o h T => ?_) _) fun _ h => h
  refine .plain ((x.acts_admitted _ k _ g g₀ h rfl).trans rfl) ⟨⟨_, rfl, fun p n i => ?_⟩, x.admitted_unsigned h⟩
  have e : (x.view g g₀).senders (image a.2 s) 0 (.plain .two (.top p i)) = G.tops univ {0, 1} p := by
    rw [Sight.senders, if_pos ⟨rfl, Nat.one_pos, fun _ h => by simp [view, Mem.first] at h⟩]; rfl
  have big := (V.tops univ {0, 1} p (subset_univ _) (by simp) (by simp)).1.2
  have two : G.tops univ {0, 1} p = {0, 2} := eq_of_subset_of_card_le (fun j hj => by fin_cases j <;> simp_all) (by simpa using Nat.succ_le_of_lt big)
  have := top_heard (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams)
    (u := x.view g g₀) (b := ⟨0, l⟩) V (e ▸ big)
  rw [heard, e, two, sum_pair (by simp), top_corrupt hid V c (mem_singleton_self _), add_comm] at this
  exact this
end Picks

/-- In the engine with panels that follow each other, holders 2 and 0 send each third place of Top. -/
theorem third_panel {k : ℕ} (h : k % 3 = 1) : (1 : Fin 3) ∉ panel 2 univ k := by
  have e : (univ : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by simp [Fin.sort_univ, List.finRange_succ]
  rw [panel, e, ← List.rotate_mod, show k * 2 % [(0 : Fin 3), 1, 2].length = 2 by simp only [List.length]; omega]
  decide
/-- **The premises of the control can be met.** Among three holders with a round of approval there is an engine at the sizes of the design that
meets all premises of the claims, in which holder 1 sends no place of Top. There is also one with panels that follow each other, in which it
sends no place `k` with `k ≡ 1` modulo 3. -/
theorem untested_met : (∃ G : Engine (voted design), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ 0 < G.most ∧ ∀ k, 1 ∉ G.tops univ {0, 1} k) ∧
    ∃ G : Engine (voted design), G.Fits {0} (q ^ 11) ∧ Shaped G ∧ 0 < G.most ∧ ∀ k, k.val % 3 = 1 → 1 ∉ G.tops univ {0, 1} k := by
  have h := by_pairs (voted_valid design) ⟨{0}, rfl⟩ rfl rfl
  refine ⟨⟨{ panelled (voted_valid design) ⟨{0}, rfl⟩ (byPairs _) with tops := fun _ _ _ => {0, 2} },
    ⟨voted_valid _, ⟨h.valid.bits, fun c => ?_, h.valid.nodes, fun z k c => ?_, h.valid.joined, h.valid.folds, fun O S k _ o _ => ?_,
      h.valid.lows, h.valid.bands, h.valid.releases⟩, subset_rfl, by norm_num, least_K⟩,
    ⟨h.sized.two, h.sized.short, h.sized.long, h.sized.digest, h.sized.mac, h.sized.most⟩, Nat.two_pow_pos 16,
    fun _ => show (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) by decide⟩,
    _, ⟨voted_valid _, h.valid, subset_rfl, by norm_num, least_K⟩, h, Nat.two_pow_pos 16, fun _ => third_panel⟩
  · cases c; exacts [h.valid.zero .two, h.valid.zero .short, h.valid.zero .long]
  · cases c; exacts [h.valid.weights z k .two, h.valid.weights z k .short, h.valid.weights z k .long]
  · exact ⟨⟨(eq_univ_of_card O o).symm ▸ subset_univ _, show 1 < #({0, 2} : Finset (Fin 3)) by decide⟩, fun n => nomatch n⟩
end ExactSeeds.Shares.Witness
