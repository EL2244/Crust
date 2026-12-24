import Gyre.Party.Proof.HonestMove
import Gyre.Party.Witness.Honest
/-! # Witness: four honest parties hand a key on to a new record, under new link seeds -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)

def newLink (i : ℕ) : Bytes := List.replicate 64 (byte (i + 8))
theorem newLink_seed (τ i) : (world τ).linkKemSeed (newLink i) = newLink i := by
  simp only [newLink, oracles, Table.at, List.length_replicate, Nat.reducePow, Nat.reduceLT, dif_pos, table]
  exact List.ext_getElem (by simp) fun k h1 h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
theorem later_inj {i j : ℕ} (hi : i ∈ upTo 4) (hj : j ∈ upTo 4) (e : byte (i + 8) = byte (j + 8)) : i = j := by
  have := congrArg Fin.val e
  rw [val_byte (by have := (mem_upTo.1 hi).2; omega), val_byte (by have := (mem_upTo.1 hj).2; omega)] at this
  omega
/-- The same identity keys with new link keys. -/
def later (parent : Bytes) : Committee := ⟨1, 3, zeros 32, zeros 64, parent, committee.keys,
  (upTo 4).map fun i => newLink i ++ zeros 1504 ++ zeros sigBytes⟩
theorem later_key (p) {i : ℕ} (h : i ∈ upTo 4) : (later p).linkKey i = newLink i ++ zeros 1504 := by
  rw [Committee.linkKey, later, getD_upTo _ h, List.take_left' (by simp only [zeros, newLink, List.length_append, List.length_replicate])]
theorem later_valid (p) : (later p).Valid (world 0) := by
  obtain ⟨a, b, c, d, -, f, -, h⟩ := valid 0
  refine ⟨a, b, c, d, rfl, f, (List.nodup_range' ..).map_on fun i hi j hj e => later_inj hi hj ?_,
    fun i hi => ⟨(h i hi).1, ?_, trivial, (h i hi).2.2.2.1, trivial⟩⟩
  · rw [later_key _ hi, later_key _ hj] at e
    exact (List.cons.inj (show byte (i + 8) :: (List.replicate 63 _ ++ _) = byte (j + 8) :: (List.replicate 63 _ ++ _) from e)).1
  · rw [later, getD_upTo _ (n := 4) hi]; simp only [zeros, newLink, List.length_append, List.length_replicate]
/-- Under oracles of the game that meet all premises, a resharing at 3 of 4 ends in gifts, each newcomer receives a share, and the
old shares may go. -/
theorem moves : ∃ κ g x me link fresh dec, ∃ old : ℕ → Share, let O := oracles κ g
    Sound O ∧ Committed O x me link fresh ∧ x.kind = .reshare ∧ x.who.T = 3 ∧
    ∃ c xs, start O x me link fresh (some <| old ·) = some (c, xs) ∧ let r := drive O H E Ends dec assemble me 4 c xs
      r.1 = .gifts ∧ (∀ j ∈ [1, 2, 3, 4], ∃ b z, (j, b) ∈ r.2.1.parcels ∧ Receives O (me j) x j (newLink j) none b (.ok z) ∧ z.1.party = j) ∧
      ∃ receipts, ∀ i, MayErase O (old i) x (r.2.1.erasure receipts) := by
  let s : Sharing := ⟨0, 0, zeros 64⟩
  let next := later (committee.name (world 0))
  let x : Task := ⟨.reshare, committee, some s, 0, 0, false, some next⟩
  have v : x.Valid (world 0) := ⟨valid 0, by simp [x], by rintro _ ⟨⟩; exact ⟨later_valid _, rfl⟩, by simp [x], by rintro _ ⟨⟩ _ ⟨⟩; rfl, nofun, nofun⟩
  have hC := committed 0 (x := x) rfl v
  obtain ⟨c, xs, st, -, h⟩ := reshares (O := world 0) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) x me link fresh _ s next
    (fun _ => X) (sound _) rfl rfl rfl hC (fun _ => natDegree_X_le) fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩
  obtain ⟨h1, -, h2, ⟨Q, -, h3⟩, h4⟩ := h (headed _ _ _) fun i _ => works _ i _ (by decide) _
  refine ⟨_, _, x, me, link, fresh, decoder, _, sound _, hC, rfl, rfl, c, xs, st, h1, fun j hj => ?_,
    _, h4 (fun _ => zeros sigBytes) fun _ _ => ⟨⟨by decide, trivial⟩, List.length_replicate⟩⟩
  have hj' : j ∈ next.all := hj
  rw [← h2] at hj'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj'
  have key : committee.keys.getD (a.1 - 1) [] = (me a.1).vk := (hC.keys a.1 hj).1
  exact ⟨a.2, _, ha, (h3 a ha (me a.1) (newLink a.1) key (by rw [newLink_seed, later_key _ hj]; rfl) (by rintro _ _ _ ⟨⟩; rfl) _).2 rfl, rfl⟩
end Gyre.Party.Witness
