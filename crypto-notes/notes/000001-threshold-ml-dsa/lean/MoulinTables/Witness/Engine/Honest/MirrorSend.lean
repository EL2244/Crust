import MoulinTables.Witness.Engine.Honest.MirrorBook

/-! # A message on own points is the message of `Wire/Game` -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Clerk
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {key : Key} {V : Vault p} {g : (z : Wire.Table R) → z.Val} {j : p.Party} {m : Mine R}

/-- The label names 0 alone. -/
def ZeroLabel : Label p → Prop | .commit a => a = 0 | .list l => ZeroList l | .step v => ZeroList v.list
theorem position_zero {v : View p} (h : ZeroList v.list) (i : ℕ) : (position v i).attempt = 0 ∧ (position v i).kit = 0 := by
  unfold position
  rw [List.getD_eq_getElem?_getD]
  cases e : v.list.positions[i]? with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact h.2 x (List.mem_of_getElem? e)
theorem secrets_zero {v : View p} (z : ZeroList v.list) : secretsAt g (.step v) = (g (.coinKeys 0), fun _ => g (.kitKeys 0)) := by
  have a (n : Name) (e : n = 0) : (g (.coinKeys n) : CoinKeys R) = g (.coinKeys 0) := by subst e; rfl
  have b (n : Name) (e : n = 0) : (g (.kitKeys n) : KitKeys R) = g (.kitKeys 0) := by subst e; rfl
  exact Prod.ext (a _ z.1) (funext fun i => b _ (position_zero z i).2)
/-- The public values, with zero points. -/
def bare (A : Mat) (chals : List Chal) : Wire.Setting R := ⟨A, {}, fun _ => {}, chals⟩
variable (h : Holds C' key V g j m) (A : Mat) (chals : List Chal)
include h
theorem masked_eq {v : View p} (z : ZeroList v.list) (i : ℕ) : m.masked chals v i = (bare A chals).masked C' v (values key V) i j := by
  simp only [Mine.masked, Setting.masked, Wire.masked, (position_zero z i).1, (position_zero z i).2, h.test.1, h.test.2.1, h.key'.2, bare,
    Setting.attempt, Setting.kit]
  rfl
theorem response_eq {v : View p} (z : ZeroList v.list) (i : ℕ) : m.response j chals v i = (bare (R := R) A chals).response C' v (values key V) i j := by
  funext t
  simp only [Mine.response, Setting.response, Wire.response, (position_zero z i).1, h.key'.1, bare, Setting.attempt]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l hl => ?_)
  rw [h.mask.2 l s (mem_filter.1 hl).2.2]
  rfl
theorem accept_eq {v : View p} (z : ZeroList v.list) (i : Fin 16) :
    m.accept (position v i).kit = ((bare A chals).kit v i).accept C' ((secretsAt g (.step v)).2 i) j := by
  simp only [Mine.accept, (position_zero z i).2, h.seeds.2.2.1, secrets_zero z]
  rfl
theorem chain_eq {v : View p} (z : ZeroList v.list) (i : Fin 16) : m.chain j v i = (bare A chals).chain C' v (secretsAt g (.step v)) i j := by
  simp only [Mine.chain, Setting.chain, fun n => (position_zero z n).2, h.seeds.2.2.1, h.seeds.2.2.2, h.coin.2.2, secrets_zero z, z.1]
  rfl
theorem term_eq (y : Pair) {l : Label p} (z : ZeroLabel l) (O : Finset p.Party) :
    m.term j chals A y l O = Wire.term C' (bare A chals) (values key V) y (secretsAt g l) j l O := by
  cases l with
  | commit a => obtain rfl : a = 0 := z; simp only [Mine.term, Wire.term, h.mask.1]; rfl
  | list l => simp only [Mine.term, Wire.term, z.1, h.coin.1]; rfl
  | step v =>
    simp only [Mine.term, Wire.term, masked_eq h A chals z, fun n => (position_zero z n).2, z.1, h.coin.1, h.coin.2.1, h.seeds.1, h.seeds.2.1, h.test.2.2,
      h.slots.2, secrets_zero z]
    rfl
theorem noise_eq : m.noise j 0 = ({} : Named R).noise C' 0 (V.nonces 0).x j := by
  simp only [Mine.noise, Named.noise, Named.share₁, Named.share₂, h.slots.1, h.nonce.1, h.nonce.2, Pi.zero_apply, add_zero]
/-- Under code that answers the oracles by `g`, the message is a value. -/
theorem via_send {X Q : Type} {Y : X → Type} {B : Q → Type} {f : (x : X ⊕ Wire.Table R) → Prog Q B (Two Y Table.Val x)} (hf : ∀ z, f (.inr z) = pure (g z))
    (y : Pair) {l : Label p} (z : ZeroLabel l) (n : Toss) :
    (m.send (Y := Y) C j chals A y l).via f = pure (sentAt g C C' ⟨bare A chals, values key V, n, fun _ => y⟩ j l) := by
  have all {β : Type} {k : ℕ} {c : Fin k → With R X Y β} {a : Fin k → β} (hc : ∀ i, (c i).via f = pure (a i)) : (each k c).via f = pure a := by
    induction k with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ k ih => rw [each_succ, via_bind, hc, pure_bind, via_bind, ih fun i => hc i.succ, pure_bind, via_pure]; exact congrArg pure (Fin.cons_self_tail a)
  have one (x : Wire.Table R) : (look (A := Y) x).via f = pure (g x) := (via_call ..).trans (hf x)
  rw [Mine.send, via_bind, one, pure_bind, via_bind]
  simp only [term_eq h A chals y z]
  cases l with
  | commit a => rfl
  | list l => rfl
  | step v =>
    rw [Mine.covers, via_bind, all (a := lockedAt g C' ⟨bare A chals, values key V, n, fun _ => y⟩ j (.step v)) fun i => by
      simp only [lockedAt, ← response_eq h A chals z, ← accept_eq h A chals z]
      split_ifs
      exacts [(via_map ..).trans (congrArg _ (one _)), rfl], pure_bind, via_bind,
      all (a := streamAt g C' ⟨bare A chals, values key V, n, fun _ => y⟩ v j) fun i => by
        simp only [streamAt, ← chain_eq h A chals z]
        split_ifs
        exacts [one _, rfl], pure_bind, via_pure, pure_bind, via_pure]
    simp only [sentAt, streamsAt, Pads.plain, Prod.mk_add_mk, zero_add]

end MoulinTables.Run.Honest
