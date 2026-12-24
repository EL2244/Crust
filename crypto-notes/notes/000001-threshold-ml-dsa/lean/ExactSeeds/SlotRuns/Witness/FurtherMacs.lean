import ExactSeeds.SlotRuns.Witness.FurtherMacsRun
import ExactSeeds.SlotRuns.Proof.Premises
import ExactSeeds.Shares.Witness.FurtherMacs
/-! # Control in the game: the test of MACs is left out

After a round of approval, panels of more than `f` parties send the places of Top that are not packed, and an approver need not be among them.
Only the test of MACs keeps them from sending on a message that an honest approver has not approved. If this test is left out, holder 2 sends
Top on any sum. Its message and that of the corrupt holder give the bits of `w₁` at each place whose panel they fill. The ideal engine shows
no bit, since the attempt has not settled. `FurtherMacsPacked` treats a packed Top. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open Shares.Witness (leaves_bind Goes voted voted_valid panel card_panel third_panel)

section General
variable {Γ : Profile} {G : Engine Γ} (ρ : Rule) {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out)
  (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The parties, but that each sum of MACs passes. -/
def untested : G.Side ρ Q R (State Γ.N (Held ρ)) := { parties ρ C cap hash a s hid with admits := fun _ _ _ _ st => pure (True, st) }
variable {ρ C} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {b : Fin G.most} {k : Fin (6 * 256)} {i : Fin 4}
/-- At places under pads the honest code of a corrupt holder reads only its named points and the known streams. -/
theorem round_known (c : C ⊆ G.plus.1) {l : G.H} (h : l ∈ C) :
    (speech A t₀ d (hid.mix C t) u l).1 = (message A t₀ (d.named l) t u l).1 := by
  funext b y
  simp only [speech, at_known (c h), message, weighted, hand_known (c h), padding]
  refine ite_congr rfl (fun _ => congrArg _ (sum_congr rfl fun _ _ => ?_)) fun _ => rfl
  simp only [Streams.mix]
  rw [if_neg fun n => n l (Sym2.mem_mk_left ..) h]
/-- The messages of a panel at a place of Top that is not packed sum to the value of its wire. -/
theorem top_heard (V : G.Valid) (p : ¬ G.packs .two (.top k i)) (l : Γ.f < #(u.senders t₀ b (.plain .two (.top k i)))) :
    heard A t₀ d t u b (.plain .two (.top k i)) = d.val .two (.top (u.seen b).name k i) := by
  rw [heard_eq (x := .plain .two (.top k i)) p (fun n => lies_top (laid d t _ n) A _ k i) l]
  refine (congrArg G.prE (Proof.sum_part A _ (d.flat t _) .two _)).trans ?_
  simp only [Proof.formOn, Seen.cross, Seen.line, Seen.known, Hand.masked, zero_add, add_zero, sub_zero]
  exact V.bits _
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
/-- **Control.** Leave out the test of MACs. Whatever the slots, the streams, the draws, the oracle and the sum are, holder 2 sends Top. The
program gets the bits of `w₁` at each place that is not packed and whose panel does not hold holder 1. No holder has approved a message,
holder 1 has started no run, no attempt has settled and no message is signed. -/
theorem untested_top (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) (hid : G.Streams) (F) :
    Leaves (fun y => (∃ w, y.1 = some w ∧ ∀ k, 1 ∉ G.tops univ {0, 1} k →
          ∀ i, ¬ G.packs .two (.top k i) → w k i = bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        (∀ j, (y.2.2.party j).approves = []) ∧ (y.2.2.party 1).runs = [] ∧ (∀ z, y.2.2.settled z = none) ∧ y.2.2.signed = [])
      (endsOver W (a, image a.2 s) (untested ρ {0} cap (hashIn G W) a s hid) (x.unapproved W F ⟨0, l⟩ (a, image a.2 s))) := by
  have k : Orderly cap a s (untested ρ {0} cap (hashIn G W) a s hid) := ⟨rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩
  refine leaves_bind (k := fun r => pure r.1) (x.opening_waits _ k l cp (fun g g₀ o h T => ?_) _) fun _ h => h
  refine .plain ((x.acts_admitted _ k _ g g₀ h rfl).trans rfl) ⟨⟨_, rfl, fun p n i free => ?_⟩, x.admitted_unsigned h⟩
  have e : (x.view g g₀).senders (image a.2 s) 0 (.plain .two (.top p i)) = G.tops univ {0, 1} p := by
    rw [Sight.senders, if_pos ⟨rfl, Nat.one_pos, fun _ h => by simp [view, Mem.first] at h⟩]; exact if_neg free
  have big := (V.tops univ {0, 1} p (subset_univ _) (by simp) (by simp)).1.2
  have two : G.tops univ {0, 1} p = {0, 2} := eq_of_subset_of_card_le (fun j hj => by fin_cases j <;> simp_all) (by simpa using Nat.succ_le_of_lt big)
  have := top_heard (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := hid.mix {0} (x.passed g).streams)
    (u := x.view g g₀) (b := ⟨0, l⟩) V free (e ▸ big)
  rw [heard, e, two, sum_pair (by simp), round_known hid c (mem_singleton_self _), add_comm] at this
  exact this
end Picks

/-- After a round of approval, any panels of two or more holders may send Top. -/
theorem retop_fits {σ : Slots} {G : Engine (voted σ)} {C : Finset G.H} {k : ℕ} (F : G.Fits C k) (τ) (h : ∀ S n, 1 < #(τ univ S n)) :
    ({ G with tops := τ } : Engine (voted σ)).Fits C k :=
  have V := F.engine
  ⟨F.profile, ⟨V.bits, V.nodes, V.cut, V.weights, V.joined, V.folds,
    fun O S n _ o _ => (eq_univ_of_card O o).symm ▸ ⟨⟨subset_univ _, h S n⟩, nofun⟩, V.lows, V.bands, V.releases,
    fun c x p => ⟨let e := (V.packs c x p).1; ⟨e.all, e.room, e.few, e.keys, e.anchors⟩, (V.packs c x p).2⟩, V.coords, V.pos⟩,
    F.corrupt, F.size⟩
/-- **The premises of the control can be met.** Among three holders with a round of approval, on any number of slots up to 253, there is an engine
at the sizes of the design that meets all premises of the claims, admits all layouts, packs no place and has short verdicts if `brief` is set,
in which holder 1 sends no place of Top. There is also one whose panels of Top follow each other, in which it sends no place `k` with `k ≡ 1`
modulo 3. -/
theorem untested_met (κ : ℕ) (pos : 1 ≤ κ) (few : κ ≤ 253) (brief : Bool) :
    let Met (G : Engine (voted design)) := G.Fits {0} (least brief) ∧ G.Sized ∧ G.kappa = κ ∧ 0 < G.most ∧ (∀ L, G.admits L) ∧
      (brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7) ∧ ∀ c x, ¬ G.packs c x
    (∃ G, Met G ∧ ∀ k, 1 ∉ G.tops univ {0, 1} k) ∧
      ∃ G, Met G ∧ (∀ O S k, G.tops O S k = panel 2 O k) ∧ ∀ k, k.val % 3 = 1 → 1 ∉ G.tops univ {0, 1} k := by
  obtain ⟨G, z, most, -, -, two, -, -, -, all, -, packs, -, cut, fits⟩ := Proof.premisesMet (voted design) κ false false false brief
    (voted_valid _) rfl pos (by change 3 + κ ≤ 256; omega) nofun nofun
  obtain ⟨U, fits⟩ := fits {0} (by simp)
  have met (τ) (h : ∀ S n, 1 < #(τ univ S n)) := And.intro (retop_fits fits τ h) (And.intro
    (show ({ G with plus := U, tops := τ } : Engine (voted design)).Sized from ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩)
    (And.intro two (And.intro (most ▸ Nat.two_pow_pos 16 : 0 < G.most) (And.intro all (And.intro cut
      fun c x p => Bool.false_ne_true ((packs c x).1 p).1)))))
  exact ⟨⟨_, met (fun _ _ _ => {0, 2}) fun _ _ => by decide, fun _ => show (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) by decide⟩,
    _, met (fun O _ k => panel 2 O k) fun _ _ => (card_panel (by simp) _).ge, fun _ _ _ => rfl, fun _ => third_panel⟩
end ExactSeeds.SlotRuns.Witness
