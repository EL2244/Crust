import MoulinMajority.Proof.CallWalkShow
import MoulinMajority.Proof.LinkFindPlan
import MoulinMajority.Proof.Packed.CallFindTrue
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding
variable {G : Setup} {g : Fix'} {z z' : St G} {l : Link G} {h : RoundLog G} {i j : Party G}

theorem pieces_long : ∀ (n : ℕ) (d : Bytes), d.length = 64 * n → (pieces (.replicate n 64) d).length = n ∧ ∀ x ∈ pieces (.replicate n 64) d, x.length = 64
  | 0, _, _ => ⟨rfl, nofun⟩
  | n + 1, d, e => by
    obtain ⟨a, b⟩ := pieces_long n (d.drop 64) (by rw [List.length_drop]; omega)
    exact ⟨congrArg (· + 1) a, List.forall_mem_cons.2 ⟨List.length_take_of_le (by omega), b⟩⟩
variable (g) in
structure Cleaned (l : Link G) (H : RoundLog G) (L : Party G → Link G) (z : St G) (s : HiddenStore G) (o : Party G → PartyState G) : Prop where
  replay : Replayed l.task H o
  hand : ∀ i, (o i).received = handedAt l.task H i
  keys : ∃ ky : Party G → Party G → Bytes, ∀ i ∈ l.task.parties, ∀ j ∈ l.task.partners i, (ky i j).length = 64 ∧ ky i j = ky j i ∧
    (seen g s "key" (ky i j :: Finding.keyAt l i j)).read 0 192 = keyHash' l H i j ∧
    (o i).streams j = (Road.arcAt g s l (ky i j) i j, Road.arcAt g s l (ky i j) j i)
  seeds : ∀ i ∈ l.task.rounders, ∀ c < l.task.candidates, ∃ x : Bytes, x.length = 64 ∧
    (seen g s "seed" (x :: seedAt l H i c)).read 0 192 = (H.octets 0 i).getD c [] ∧ (o i).dither c = dithAt g s l i (x, c)
  has : ∀ j ∈ l.task.parties \ G.corrupt, ∀ a ∈ (wd z.2).runs[(L j).first]?, Has l.task j 2 a.own (o j)
theorem Cleaned.swap {H L s o} (b : Batch l.task) (c : Cleaned g l H L z s o) (hi : i ∈ l.task.parties) (sh : l.task.SharesKeys i j) :
    (o i).streams j = ((o j).streams i).swap := by
  obtain ⟨ky, hk⟩ := c.keys
  have hj : j ∈ l.task.partners i := by
    obtain ⟨ne, hj⟩ := mem_erase.1 sh.1
    unfold Task.partners; rw [b.news, List.append_nil]
    split_ifs with q
    exacts [(List.mem_erase_of_ne ne).2 (mem_olds.2 hj),
      (List.mem_erase_of_ne ne).2 ((sh.2.resolve_left fun u => q (.inl u)).resolve_right fun u => q (.inr u))]
  rw [(hk i hi j hj).2.2.2, (hk j (mem_of_mem_erase sh.1) i (partners_symm b hi hj)).2.2.2, (hk i hi j hj).2.1]; rfl
theorem Cleaned.agree {H L s o} (b : Batch l.task) (hk : l.task.slots = 0) (fm : Formed' g l.task H) (two : 2 ≤ H.length) (c : Cleaned g l H L z s o) :
    Find.Agree l.task o :=
  ⟨fun _ hi _ sh => c.swap b hi sh, fun d i hi j _ => by rw [c.hand, handed_true b fm c.replay hk two d hi]⟩
theorem Cleaned.true {H L s o} (F : Facts) (ok : Packed.Ok l.task) (b : Batch l.task) (fm : Formed' g l.task H) (two : 2 ≤ H.length) (c : Cleaned g l H L z s o) :
    TrueUpTo l.task (replyAt H) o H.length :=
  trueUpTo F ok b fm c.replay (fun _ hi _ hj e => c.swap b hi ⟨mem_erase.2 ⟨e.symm, hj⟩, .inr (.inr ok.packed)⟩) c.hand two
end MoulinMajority.ByteBlame.Road.Empty
