import Refine.RimeSeeded.Statement.Game
import Refine.RimeSeeded.Proof.GroupBytes
import Refine.RimeSeeded.Proof.SessionRead
import Refine.Rime.Proof.Unique
/-! # The game's readings are unique -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Function Common Signing
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}

theorem reply_unique {i n b} {y y' : Reply (G φ κ)} (a : ReadsReply i n b y) (a' : ReadsReply i n b y') : y = y' := by
  have e : (parties _).map (listedOf y) ++ parcelsOf i y = (parties _).map (listedOf y') ++ parcelsOf i y' := by
    rw [← cuts_flatten (_ ++ parcelsOf i y), ← cuts_flatten (_ ++ parcelsOf i y'), reply_lengths a.1.1, reply_lengths a'.1.1,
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
theorem public_unique {P P' : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j)) (h' : ∀ j, Listed j (P'.ids j))
    (e : publicBytes P = publicBytes P') : P = P' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := public_parts h rfl
  obtain ⟨-, b1, b2, b3, b4⟩ := public_parts h' e
  obtain ⟨rho, sid, ids, img⟩ := P
  obtain ⟨rho', sid', ids', img'⟩ := P'
  congr
  · exact inj_B.1 (a1.symm.trans b1)
  · exact inj_B.1 (a2.symm.trans b2)
  · funext j
    have p2 := map_same (a3.symm.trans b3) (List.mem_finRange j)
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
theorem setNo_same (hρ : ρ ∈ Estimates.rows) {S S' : Finset (Fin ρ.n)} (h : le16 (setNo S) = le16 (setNo S')) : S = S' := by
  have n := (sizes ρ hρ).2.2.1
  have l (T : Finset (Fin ρ.n)) : setNo T < 2 ^ 10 := (setNo_lt T).trans_le (Nat.pow_le_pow_right two_pos n)
  have h1 := congrArg Fin.val (List.cons.inj h).1
  have h2 := congrArg Fin.val (List.cons.inj (List.cons.inj h).2).1
  have := l S; have := l S'
  exact setNo_injective (by simp only [Fin.val_ofNat] at *; omega)
theorem reveal_unique (hρ : ρ ∈ Estimates.rows) {i b} {y y' : Estimates.Masked.Req ρ (world φ κ)} (a : ReadsReveal i b y) (a' : ReadsReveal i b y') : y = y' := by
  obtain ⟨a, z⟩ := a
  obtain ⟨a', z'⟩ := a'
  cases y <;> try exact a.elim
  cases y' <;> try exact a'.elim
  rename_i hd S cms sum ctx msg hd' S' cms' sum' ctx' msg'
  have e := a.2.2.symm.trans a'.2.2
  simp only [revealBytes, List.append_assoc, List.cons_append] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e rfl
  obtain rfl : S = S' := Subtype.ext (setNo_same hρ e2)
  rw [members_eq, members_eq] at e
  obtain ⟨e3, e⟩ := List.append_inj e (by rw [row_length, row_length])
  obtain ⟨e4, e⟩ := List.append_inj e (by simp)
  obtain ⟨e5, e⟩ := List.cons.inj e
  have l : ctx.length = ctx'.length := by
    have := congrArg Fin.val e5; have := a.2.1; have := a'.2.1; simp only [Fin.val_ofNat] at *; omega
  obtain ⟨rfl, rfl⟩ := List.append_inj e l
  rw [inj_B.1 e1, wraps_inj e4, show cms = cms' from funext fun j => if c : j ∈ S.1 then row_same e3 ((mem_listOf ..).2 c) else
    (z _ _ _ _ _ _ rfl j c).trans (z' _ _ _ _ _ _ rfl j c).symm]
theorem confirmed_unique {p : Description (G φ κ)} {b y y'} (a : ReadsConfirmed p b y) (a' : ReadsConfirmed p b y') : y = y' := by
  obtain ⟨d, r, -, e, i, l⟩ := a
  obtain ⟨d', r', -, e', i', l'⟩ := a'
  have := e.symm.trans e'
  simp only [confirmedBytes, List.flatten_cons, List.flatten_nil, List.append_nil] at this
  obtain ⟨x, -⟩ := List.append_inj' this (l.trans l'.symm)
  obtain ⟨-, rfl⟩ := List.append_inj x (by simp [Rust.le_length])
  exact record_unique i i'
theorem sign_unique {hd S b} {y y'} (a : ReadsSign (φ := φ) (κ := κ) hd S b y) (a' : ReadsSign hd S b y') : y = y' :=
  funext fun j => if c : j ∈ S.1 then row_same (List.append_cancel_left (a.1.symm.trans a'.1)) ((mem_listOf ..).2 c)
    else (a.2 j c).trans (a'.2 j c).symm
theorem unique : Unique := fun _ _ hρ _ _ => ⟨fun _ _ _ a _ a' => reply_unique a a',
  fun _ => ⟨fun _ a _ a' => record_unique a a', fun _ a _ a' => confirmed_unique a a'⟩,
  fun _ _ a _ a' => reveal_unique hρ a a', fun _ _ _ a _ a' => sign_unique a a', fun _ _ => flagBytes_inj⟩
end Rime.Tie.Seeded
