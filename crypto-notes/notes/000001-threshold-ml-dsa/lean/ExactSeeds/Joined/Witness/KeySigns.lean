import ExactSeeds.Joined.Witness.KeySignsAfter
import ExactSeeds.Joined.Witness.KeySignsRate
/-! # A key is made among nine holders, and a signature comes out under it -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite

namespace Signing
theorem keeps_mono {Γ : Profile} {G : Shares.Engine Γ} {S : Suite Γ G} {α : Type} {B : S.Caller α} {b n b' n' : ℕ}
    (h : Suite.Keeps B ⟨b, b, b, b, 1⟩ ⟨⟨n, n, n, n, 1⟩, n, n, n, n⟩) (hb : b ≤ b') (hn : n ≤ n') :
    Suite.Keeps B ⟨b', b', b', b', 1⟩ ⟨⟨n', n', n', n', 1⟩, n', n', n', n'⟩ :=
  ⟨h.1.mono hb, h.2.mono hb, h.3.mono hb, h.4.mono hb, h.5, h.6.mono hn, h.7.mono hn, h.8.mono hn, h.9.mono hn, h.10, h.11.mono hn,
    h.12.mono hn, h.13.mono hn, h.14.mono hn⟩
variable (e : Rho → Mat) (H : Bytes → Out) (msg : Bytes) {C : Finset (Fin 9)} {U : SeedEngine.Sets (Fin 9) 4} (lead : Fin 9)
variable (C U) in
/-- The coordinator: key generation, and the session on the known streams `κ`. -/
def leads (κ : (kid : ((calm e).under C U).Kid) → kid.J.E.Table × (toward (runs true ∅ four (empty_subset _)) U).Streams)
    (k : ((calm e).under C U).Kid × (Fin 9 → (toward (runs true ∅ four (empty_subset _)) U).Wires) → Fin 9 →
      (toward (runs true ∅ four (empty_subset _)) U).Wires) : ((calm e).under C U).Forger :=
  maker e C U lead >>= second (S := (calm e).under C U) C (sessions e C U msg) lead (partRun H _ 32 32) κ k
theorem rest_calls (within : C ⊆ U.1) (a) :
    (rest (S := (calm e).under C U) C (sessions e C U msg) lead (partRun H _ 32 32) a).Calls (fun _ => true) (2 ^ 23) := by
  have all := signPartBeside_calls (G := toward (runs true ∅ four (empty_subset _)) U) H C a.1.pk
    { sessions e C U msg (e a.1.2.1) with key := a.2 } 32 32 lead (fun _ => Classical.arbitrary _) (l := 4)
    (fun one => levels_le true ∅ four (empty_subset _) one) (L := 151) fun ν z h => shapes within _ _ z h
  rw [← signWith_part, sign_eq] at all
  exact (all.2 .done).mono ((Nat.sub_le ..).trans (count msg (e a.1.2.1)))
theorem both_keeps (within : C ⊆ U.1) (κ k) : Suite.Keeps (leads e H msg C U lead κ k) fewKeys fewUnder :=
  keeps_mono (both_keep (maker_keeps e lead within) (maker_apart e lead) (fun _ _ => rfl) (rest_calls e H msg lead within))
    (by norm_num) (by norm_num)
variable {H msg lead} in
theorem rated_ge (within : C ⊆ U.1) (rid rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Suite.Odd (S := (calm e).under C U) H (rid, rho, image (e rho) s) msg) :
    0.132 ≤ rated H C { sessions e C U msg (e rho) with table := t, streams := u, key := y } lead (fun _ => Classical.arbitrary _)
      (partRun H _ 32 32) (rho, e rho) s := by
  have r : (sessions e C U msg (e rho)).y.r = Prep.Witness.Full.request false := rfl
  rw [rated_all H C { sessions e C U msg (e rho) with table := t, streams := u, key := y } lead _ (na := 32) (ng := 32)
    ⟨(congrArg (·.attempts.length) r).trans (by decide), congrArg (·.gates) r⟩]
  exact delivers e msg within H rid rho t u y h₁ h₂ even lead _
/-- Among honest holders the chances hold on all known streams. -/
theorem leads_any (none : C = ∅) (κ₀ κ) :
    1 - 1 / 2 ^ 60 ≤ keysChance H ∅ (onKnown κ₀ κ (leads e H msg C U 0 (fun _ => Classical.arbitrary _) fun _ => 0))
      (Stored (S := (calm e).under C U) ∅) ∧
    1 / 8 ≤ keysChance H ∅ (onKnown κ₀ κ (leads e H msg C U 0 (fun _ => Classical.arbitrary _) fun _ => 0))
      (Served (S := (calm e).under C U) H ∅ msg) := by
  subst none
  rw [leads, onKnown_eq (maker_apart e 0) fun _ _ => rfl]
  exact (after_first (notMem_empty _) (maker_any e 0 rfl H κ₀) (by norm_num) (fun _ => rfl) (fun _ c => (notMem_empty _ c).elim)
    (rated_ge e (empty_subset _))).imp_right (le_trans (by norm_num))
end Signing
open Signing

theorem keySigns : KeySigns := by
  refine ⟨nine true, ⟨rfl, rfl, rfl, rfl⟩, fun e => ⟨_, calm e, calm_full e, fun H msg C U within => ?_⟩⟩
  have few : #C < #(univ : Finset (Fin 9)) := ((card_le_card within).trans_eq U.2).trans_lt (by decide : 4 < #(univ : Finset (Fin 9)))
  obtain ⟨lead, -, out⟩ := exists_mem_notMem_of_card_lt_card few
  exact ⟨leads e H msg C U lead _ fun a => a.2, both_keeps e H msg lead within _ _,
    (after_first (S := (calm e).under C U) (x := sessions e C U msg) out (maker_fails (C := C) (U := U) e lead within H) (by norm_num)
      (fun _ => rfl) (fun _ _ _ => rfl) (rated_ge e within)).imp_right (le_trans (by norm_num))⟩
end ExactSeeds.Joined.Witness
