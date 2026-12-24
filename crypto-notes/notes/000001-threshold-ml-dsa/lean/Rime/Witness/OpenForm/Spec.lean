import Rime.Proof.OpenForm.Spec
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
def Clean (τ : (z : Point ℓ W) → Answer ℓ W z) (s : State ℓ W) : Prop := ¬ Clash τ s ∧ ¬ Twice s ∧ ¬ Twin τ s
def Some (correct : Prop) (P : ∀ (ℓ : Line) (W : World ℓ.n), ((z : Point ℓ W) → Answer ℓ W z) → Attacker ℓ W → Prop) : Prop :=
  ∃ ℓ ∈ lines, ∃ W : World ℓ.n, (Correct W.identity ↔ correct) ∧ (∃ vk c m s, W.identity.verify vk c m s = false) ∧ ∃ τ A, P ℓ W τ A
def Lives : Prop := Some True fun _ _ τ A => Law.Calls (· matches .close _) (A ()) 0 ∧ ∃ s, Ends none id τ A s ∧
  s.guilty = false ∧ Clean τ s ∧ ∃ l ∈ s.links, l.opened = none ∧
  (∃ x u salt S pick cms sealed ctx M sd sig, l.out.map (·.1) = [.offer, .commit u salt S, .reveal u pick cms sealed ctx M,
    .sign u sd sig] ∧ l.out.head? = some (.offer, x)) ∧
  ∃ u c r v, l.back.map (·.2) = [.offer u, .commit c, .reveal r, .sign v] ∧ (∃ m z, v m = .answer z) ∧ ∃ m cs, v m = .excuse cs
def Tests : Prop := ∀ r ∈ [Rule.handle, .cm, .range, .sig, .seed, .nonce, .idle, .short, .opens, .floor, .sum],
  Some True fun ℓ W τ A => ∃ lie : Lie ℓ W, (∃ s, Ends none lie τ A s ∧ s.guilty ∧ Clean τ s) ∧
    ∀ s, Ends (some r) lie τ A s → s.guilty = false
def Needs : Prop := ∀ r ∈ [Rule.echo, .gid, .load], Some True fun _ _ τ A =>
  (∃ s, Ends (some r) id τ A s ∧ s.guilty ∧ Clean τ s) ∧ ∀ s, Ends none id τ A s → s.guilty = false
def Faulty : Prop := Some False fun _ _ τ A => ∃ s, Ends none id τ A s ∧ s.guilty ∧ Clean τ s
def Twinned : Prop := Some True fun _ _ τ A => ∃ s, Ends none id τ A s ∧ s.guilty ∧ ¬ Clash τ s ∧ ¬ Twice s ∧ Twin τ s
end Rime.OpenForm.Blame
