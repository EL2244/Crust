import Refine.RimeStamped.Statement.Game
import Refine.RimeStamped.Proof.GroupBytes
import Refine.Rime87.Proof.Unique
import Rime.Mldsa87.Proof.HashBytes.OnceCode
/-! # The game's readings are unique -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Function Common Rime.Mldsa87.Encoding
open MaskedForm.Tie (map_same row_same)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

theorem reply_unique {i n b} {y y' : Reply (G φ κ)} (a : ReadsReply i n b y) (a' : ReadsReply i n b y') : y = y' := by
  have e : (parties _).map (Reply.listed y) ++ Reply.parcels i y = (parties _).map (Reply.listed y') ++ Reply.parcels i y' := by
    rw [← cuts_flatten (_ ++ Reply.parcels i y), ← cuts_flatten (_ ++ Reply.parcels i y'), reply_lengths a.1.1, reply_lengths a'.1.1,
      ← reply_flatten, ← reply_flatten, a.1.2, a'.1.2]
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have l (j) := map_same e1 (List.mem_finRange j)
  obtain ⟨⟨f, -⟩, z⟩ := a
  obtain ⟨⟨f', -⟩, z'⟩ := a'
  cases y <;> cases y' <;> simp only [Fits] at f f' <;> try omega
  · exact congrArg _ (funext fun j => one_inj (φ := φ) (κ := κ) (l j))
  · exact congrArg _ (funext fun j => signed_inj (l j))
  · refine congrArg₂ _ (funext fun j => three_inj (f.2.1 j) (f'.2.1 j) (l j)) (funext fun j => ?_)
    by_cases c : j ∈ below (G := G φ κ) i
    · obtain ⟨p1, p2⟩ := List.append_inj (map_same e2 c) (by simp)
      exact Prod.ext (inj_B.1 p1) (by rw [← keys_flat (Prod.snd _), p2, keys_flat])
    · exact (z _ _ rfl j c).trans (z' _ _ rfl j c).symm
  · exact congrArg _ (funext fun j => four_inj (f.2 j) (f'.2 j) (l j))
theorem public_unique {P P' : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) (h' : ∀ j, Listed j (P'.ids j).2.1 (P'.ids j).2.2)
    (e : publicBytes (wire φ κ) P = publicBytes (wire φ κ) P') : P = P' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := public_parts h rfl
  obtain ⟨-, b1, b2, b3, b4⟩ := public_parts h' e
  obtain ⟨rho, sid, ids, img⟩ := P
  obtain ⟨rho', sid', ids', img'⟩ := P'
  congr
  · exact inj_B.1 (a1.symm.trans b1)
  · exact inj_B.1 (a2.symm.trans b2)
  · funext j
    obtain ⟨p1, p2⟩ := List.append_inj (map_same (a3.symm.trans b3) (List.mem_finRange j)) (by simp)
    refine Prod.ext (inj_B.1 p1) (Prod.ext ?_ ((listed_iff.1 (h j)).2.trans (listed_iff.1 (h' j)).2.symm))
    exact (chunks_flatMap (by decide) _).symm.trans ((congrArg (chunks 64) p2).trans (chunks_flatMap (by decide) _))
  · funext C i
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_pieceSets C)
    exact ZMod.val_injective _ ((a4 m hm i).symm.trans (b4 m hm i))
theorem record_unique {p : Description (G φ κ)} {b y y'} (a : IsRecord p b y) (a' : IsRecord p b y') : y = y' := by
  obtain ⟨c, e, -, a1, a2, a3⟩ := a.parts
  obtain ⟨c', e', -, b1, b2, b3⟩ := a'.parts
  obtain rfl : c = c' := List.append_cancel_left (e.symm.trans e')
  obtain ⟨v, P, s⟩ := y
  obtain ⟨v', P', s'⟩ := y'
  congr
  · exact inj_B.1 (a1.symm.trans b1)
  · exact public_unique (fun j => (a.1 j).1) (fun j => (a'.1 j).1) (a2.symm.trans b2)
  · funext j
    obtain ⟨p1, p2⟩ := List.append_inj' (map_same (a3.symm.trans b3) (List.mem_finRange j)) (by simp)
    obtain ⟨p3, p4⟩ := List.append_inj' p1 (by simp)
    exact Prod.ext (Prod.ext p3 (inj_B.1 p4)) (inj_B.1 p2)
theorem commit_unique (hρ : ρ ∈ served) {hd i b} {y y'} (a : ReadsCommit (φ := φ) (κ := κ) hd i b y) (a' : ReadsCommit hd i b y') : y = y' := by
  have e := a.1.symm.trans a'.1
  simp only [commitRequestBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj (List.append_cancel_left e) (by rw [length_B, length_B])
  have n : ρ.n ≤ 5 := (sizes ρ hρ).2.2.1
  have l (T : Finset (Fin ρ.n)) : setNo T < 256 := (setNo_lt T).trans_le ((Nat.pow_le_pow_right two_pos n).trans (by decide))
  have := congrArg Fin.val (List.cons.inj e2).1
  have := l y.2.1; have := l y'.2.1
  exact Prod.ext (inj_B.1 e1) (Subtype.ext (setNo_injective (by simp only [Fin.val_ofNat] at *; omega)))
theorem bind_unique (hρ : ρ ∈ served) {hd} {S : SignerSet (G φ κ)} {b y y'} (a : ReadsBind hd S b y) (a' : ReadsBind hd S b y') : y = y' := by
  have e := List.append_cancel_left (a.1.symm.trans a'.1)
  obtain ⟨cms, t1, t2⟩ := y
  obtain ⟨cms', t1', t2'⟩ := y'
  simp only [listedBytes, totalBytes] at e
  rw [members_eq, members_eq] at e
  obtain ⟨e3, e⟩ := List.append_inj e (by rw [row_length, row_length])
  obtain ⟨e4, e5⟩ := List.append_inj e (by rw [Joined.tops_len, Joined.tops_len])
  rw [Joined.tops_inj (by decide) e4, Joined.tops_inj (by rw [(sizes ρ hρ).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide) e5, show cms = cms' from funext fun j =>
    if c : j ∈ S.1 then row_same e3 ((mem_listOf ..).2 c) else (a.2 j c).trans (a'.2 j c).symm]
theorem ask_unique {hd} {S : SignerSet (G φ κ)} {b y y'} (a : ReadsAsk hd S b y) (a' : ReadsAsk hd S b y') : y = y' := by
  have e := List.append_cancel_left (a.1.2.symm.trans a'.1.2)
  obtain ⟨sd, ctr, ctx, msg⟩ := y
  obtain ⟨sd', ctr', ctx', msg'⟩ := y'
  simp only [askedBytes, List.append_assoc, List.cons_append] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by rw [row_length, row_length])
  obtain ⟨e2, e⟩ := List.append_inj e (by rw [length_B, length_B])
  obtain ⟨e5, e⟩ := List.cons.inj e
  have l : ctx.length = ctx'.length := by
    have := congrArg Fin.val e5; have : ctx.length ≤ 189 := a.1.1; have : ctx'.length ≤ 189 := a'.1.1; simp only [Fin.val_ofNat] at *; omega
  obtain ⟨rfl, rfl⟩ := List.append_inj e l
  rw [inj_B.1 e2, show sd = sd' from funext fun j => if c : j ∈ S.1 then row_same e1 ((mem_listOf ..).2 c) else (a.2 j c).trans (a'.2 j c).symm]
theorem unique : Unique := fun _ _ hρ _ _ => ⟨fun _ _ _ a _ a' => reply_unique a a', fun _ _ a _ a' => record_unique a a',
  fun _ _ _ => ⟨fun _ a _ a' => commit_unique hρ a a', fun _ a _ a' => bind_unique hρ a a', fun _ a _ a' => ask_unique a a'⟩⟩
end Rime.Mldsa87.StampedTie
