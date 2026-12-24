import MoulinMajority.Counted.Proof.Forgery.KeyEnds
import MoulinMajority.Counted.Proof.Programs.KeyStub
open Common Cost
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Forgery.Lattice
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Key Cost.Val
open MoulinMajority.Reduction (Ask)
open Cost.Data (code)
variable {G : Setup} (k : Kit G)
theorem state_since (a : Val) : (fun (j _ : ℕ) x t => state (kept (num 0) j) x t ∧ Since (2 ^ 13) a (cells t)) =
    fun j _ => state (kept a j) := by
  funext j _ x t
  exact propext ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.1, h.1.2.1.1.2.2.2⟩, h.2⟩, h.1.2.2⟩⟩
theorem hands_sis {E δ B B' f} (h : B ≤ B') : Hands E δ (atop E (hashTo B' f)) (fun y => call (Sum.inl y)) (.comp .ask .snd) B (f + 80) :=
  fun _ _ l => ⟨.ask ⟨rfl, l.trans h⟩ fun o _ h => .ret ⟨⟨h.1, (congrArg Val.size h.1).trans_le (Small.out (α := Out) o)⟩, by
    simp only [atop, ontoPort, hashTo, Val.snd]; omega⟩⟩
abbrev prices : Prices4 := ⟨⟨2 ^ 43 + 2 ^ 26, 2980, 0, 0, 0, 18⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨5 * 2 ^ 28 + 2 ^ 15, 40, 0, 0, 0, 1⟩⟩
abbrev keyLast : Price := ⟨2 ^ 38 + 2 ^ 19, 2 ^ 18 + 2 ^ 10 + 12, 0, 0, 0, 6⟩
abbrev sisLast : Price := ⟨2 ^ 36 + 2 ^ 17, 262, 0, 0, 0, 3⟩
theorem keyCert : KeyCert k (2 ^ 22) prices keyLast := by
  refine ⟨⟨first_key.code, viaCode ansCode (.num 0) keepCode, viaCode (host_key G.caps).code (.num 0) keepCode,
    viaCode ending_key.code (.num 0) keepCode⟩, ?_, fun E β π L δ g φ N u hN T => ⟨fun j _ => state (kept (num 0) j), ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := g rfl; have := capped k E; have := L.large
  intro C
  suffices H : ∀ a, C (fun j _ => state (kept a j)) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ h => h.1.2.1, fun a => state_since a ▸ H a⟩
    exact e ▸ (Ex.pure (h := first_key.spec E i)).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [Price.at]; omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j hj x v s t _ hx hc hs => ?_, fun j hj x v s t _ hx hc hs => ?_, fun j hj o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, hc, -⟩ := hc
    cases x with
    | hashCall y => exact (Key.through (hands_key (B := big β) fun y l => T y (by omega)) (ans_key (j := ⟨a, j, hj.trans_lt hN⟩) hc.2 hs)).out.mono fun y z g ⟨h, l⟩ =>
               ⟨h.1, h.2, by simp only [askPort, port, Ask.isOra, if_true, Prices4.at, Price.at, big] at *; omega⟩
    | _ => cases hx
  · exact (Key.through (hands_key (B := β + 2 ^ 14) fun y l => T y (by unfold big; omega)) ((host_key G.caps).spec E δ β π _ ⟨a, j, hj.trans hN⟩ _ x s v t hx hc hs)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [askPort, port, if_neg hx, Prices4.at, Price.at, most] at *; omega⟩
  · exact (Key.through (hands_key (B := β + 2 ^ 14) fun y l => T y (by unfold big; omega)) (ending_key.spec E δ β _ ⟨a, j, hj.trans_lt hN⟩ o s w t ha hs)).out.mono fun y z g ⟨h, l⟩ =>
      ⟨h, by simp only [Price.at]; omega⟩
theorem sisCert : SisCert k (2 ^ 22) prices sisLast := by
  refine ⟨⟨first_key.code, viaCode ansCode (.num 0) (.comp .ask .snd), viaCode (host_key G.caps).code (.num 0) (.comp .ask .snd),
    viaCode (solution_key (0, 0)).code (.num 0) (.comp .ask .snd)⟩, ?_, fun E β π L δ g φ N u hN => ⟨fun j _ => state (kept (num 0) j), ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := g rfl; have := capped k E; have := L.large
  intro C
  suffices H : ∀ a, C (fun j _ => state (kept a j)) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ h => h.1.2.1, fun a => state_since a ▸ H a⟩
    exact e ▸ (Ex.pure (h := first_key.spec E i)).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [Price.at]; omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j hj x v s t _ hx hc hs => ?_, fun j hj x v s t _ hx hc hs => ?_, fun j hj o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, hc, -⟩ := hc
    cases x with
    | hashCall y => exact (Key.through (hands_sis (B := big β) (by omega)) (ans_key (j := ⟨a, j, hj.trans_lt hN⟩) hc.2 hs)).out.mono fun y z g ⟨h, l⟩ =>
               ⟨h.1, h.2, by simp only [askPort, port, Ask.isOra, if_true, Prices4.at, Price.at, big] at *; omega⟩
    | _ => cases hx
  · exact (Key.through (hands_sis (B := β + 2 ^ 14) (by unfold big; omega)) ((host_key G.caps).spec E δ β π _ ⟨a, j, hj.trans hN⟩ _ x s v t hx hc hs)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [askPort, port, if_neg hx, Prices4.at, Price.at, most] at *; omega⟩
  · rw [last_sis]
    exact (Key.through (hands_sis (B := β + 2 ^ 14) (by unfold big; omega)) ((solution_key (0, 0)).spec E δ β _ ⟨a, j, hj.trans_lt hN⟩ o s w t ha hs)).out.mono fun y z g ⟨h, l⟩ =>
      ⟨h, by simp only [Price.at]; omega⟩
end MoulinMajority.Counted.Forgery.Lattice
