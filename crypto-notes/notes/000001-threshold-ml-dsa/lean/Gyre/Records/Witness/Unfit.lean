import Gyre.Records.Witness.Ten
/-! # Control: a move to a committee over its bound gives the key away -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Suite)
open Gyre.Reshare (Committee Short)
open Gyre.Reshare.Witness (honest)
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- What newcomer `j` reads with the secret key `dk` and the table from the parcels of giver `i`. -/
def unwrap (g : (x : In p π) → x.Out) (dk : π.kem.DK) (sid : Batch p π) (V : Script p π) (i j : Party p) (a : Parcels p π) : Vec 5 Fq :=
  (a j).elim 0 fun x k => x.2 k - nth (g (.give (π.opens dk x.1) x.1 sid V i j)) k
/-- Control, for any good circuit. The first committee holds a key and runs a resharing to a record that passes its check, but has two corrupt
members and the bound 1. These list keys of their own. Whatever the table `g` gives as streams of gifts, what they read from the replies to
two releases gives the key's secret, and the game no longer counts the key as protected. -/
theorem unfit_gives (G : Γ.Good) {z : Seeds ten.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (own : Party ten → π.kem.EK × π.kem.DK)
    (apart : (own 8).1 ≠ (own 9).1) (new : ∀ j a, (z.kem a).1 ≠ (own j).1)
    (sound : ∀ j, π.opens (own j).2 (π.wrap (own j).1 0).1 = (π.wrap (own j).1 0).2) (ideal : Prop) (enc H E) :
    ∃ d₁ d₂, ∀ g, ∃ l o s root R r M V, ∃ (key : Pair) (a : Party ten → Parcels ten π), Occurs Γ H E ideal enc z (table g d₁ d₂) l o s ∧
      root.record.com = first ∧ root.root = root ∧ root.bare.Fit ∧ R.com = unfit ∧ ¬ unfit.Fit ∧ ¬ s.Protects root ∧ Short key ∧
      root.bare.key.2 = image (E root.bare.key.1) key ∧ (∀ i ∈ ({0, 1} : Finset (Party ten)), ∃ y ∈ o, y.parcels = a i) ∧
      ∀ k, ∑ j ∈ {8, 9}, unfit.weight {8, 9} j * ∑ i ∈ {0, 1}, first.weight {0, 1} i *
        unwrap g (own j).2 (.reshare root R r, M) V i j (a i) k = modq key.1 k := by
  have b : Both π first unfit 4830 := both_ten hs (by decide) (by omega) (by decide)
  have bad : ¬ unfit.Fit := show ¬ #_ ≤ _ by decide
  have two : ten.C ∩ unfit.members = {8, 9} := by decide
  obtain ⟨τ₁, o, hκ, ho⟩ := key_tape
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) b.ok₁ b.ok₂ τ₁ 0
  refine ⟨d₁, d₂, fun g => ?_⟩
  obtain ⟨w, rfl, rfl, rfl, hg, t₁, -⟩ := h ideal enc g
  obtain ⟨c₀, h₀, -, e₀⟩ := enrols (w := w) (Γ := Γ) (H := H) (E := E) {8, 9} (by decide)
  obtain ⟨c, root, K, R, -, hold, com, hr, fit, key, zero, -, n₁, hR, lst, hk, -⟩ := armed G b t₁ hκ ho c₀ h₀ (fun j => (own j).1)
    (by rw [two]; simp [Set.InjOn, apart, apart.symm]) (fun j _ a e => (new j a e).elim) fun l hl => by rw [e₀, if_pos (two ▸ hl)]
  obtain ⟨c', V, τ, -, -, -, -, deg, q⟩ := hold.gives G R 4830 (com ▸ b.quorum) lst (com ▸ hR ▸ b.move) (by rw [n₁, com]; decide)
  have hon : ∀ i ∈ ({0, 1} : Finset (Party ten)), i ∈ honest root.record.com := by rw [com]; decide
  let M := listing root.record.com c.s.procs.length ∅
  refine ⟨c'.log.map (·.1), c'.log.map (·.2), c'.s, root, R, 4830, M, V, plainKey.key, fun i => w.parcels c.s.seeds (.reshare root R 4830, M) V R i
    fun l k => (gifted K τ R.com l k).eval (root.record.com.point i), by rw [← hg]; exact ⟨_, c'.occurs⟩, com, hr, fit, hR, bad, fun x => ?_, size_key _, by rw [key],
    fun i hi => ?_, fun k => ?_⟩
  · obtain ⟨-, ⟨_, m⟩, -⟩ := q 0 (hon 0 (by decide))
    exact bad (hR ▸ x.2 _ m _ _ _ rfl hr fit)
  · obtain ⟨-, -, n, y, h1, h2⟩ := q i (hon i hi)
    exact ⟨y, List.mem_map.2 ⟨_, h1, rfl⟩, h2⟩
  refine Eq.trans ?_ ((renewed_spec K τ R.com k).2.1.trans (congrFun zero k))
  rw [← Committee.sum_weight_eval (c := unfit) b.ok₂ (G := {8, 9}) (by decide)
    ((renewed_spec K τ R.com k).1.trans_lt (by rw [hR]; decide))]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have hm : j ∈ R.com.members := hR ▸ (mem_inter.1 (two ▸ hj)).2
  rw [show unfit.point j = R.com.point j by rw [hR], (renewed_spec K τ R.com k).2.2, ← Committee.sum_weight_eval (c := first) b.ok₁ (G := {0, 1}) (by decide)
    ((deg j k).trans_lt (by rw [com]; decide))]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  have e : w.toward c.s.seeds i (Job.reshare root R 4830).purpose (R.keys j) = π.wrap (own j).1 0 := by
    rw [hk j (mem_inter.1 (two ▸ hj)).1]; exact hold.seeded.wraps _ _ (new j)
  simp only [unwrap, Scene.parcels, if_pos hm, Option.elim, hg, table, com]
  rw [e, sound, add_sub_cancel_right]
/-- The toy primitives meet the premises on the keys of the corrupt members. -/
theorem toy_own : ∃ own : Party ten → toy.kem.EK × toy.kem.DK, (own 8).1 ≠ (own 9).1 ∧ (∀ j a, ((toySeeds ten.N).kem a).1 ≠ (own j).1) ∧
    ∀ j, toy.opens (own j).2 (toy.wrap (own j).1 0).1 = (toy.wrap (own j).1 0).2 :=
  ⟨fun j => (unit (100 + j), unit (100 + j)), fun e => absurd (unit_inj (by decide) e) (by decide),
    fun j a e => by have := unit_inj (a.2.trans (by decide)) e; have : a.val < 9 := a.2; omega, fun _ => rfl⟩
end Gyre.Records.Witness
