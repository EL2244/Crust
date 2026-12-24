import Refine.RimeSeeded.Witness.Outside
import Refine.RimeSeeded.Witness.Run
import Refine.RimeSeeded.Proof.GroupBytes
import Refine.RimeSeeded.Proof.ReplySound
import Refine.Rime.Witness.Whole
/-! # Whole honest runs on the translated code, from key generation and a repair to a signature -/
noncomputable section
namespace Rime.Tie.Seeded.Witness
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Finset Rime.Tie.Seeded.Signing
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Values)
open Rime.Estimates.Repair (Plain.step)
open Rime.Tie.Witness (gives some_slice)
open Rime.Tie.Witness.Whole (Text Signed Round Made Responds Usual Paired Opens slice_of entry_of texts_of)
export Rime.Tie.Seeded.Signing (step_commit step_reveal step_sign step_answer answersBy)
export Rime.Tie.Witness.Whole (Step)
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
set_option linter.unusedSectionVars false

/-- All parties x acknowledge the key. A new device with the seed s shows its key for the place of q, each other party sends
its parcel, and the device boxes the seeds and loads them as the signer z. -/
def Repaired [rime.Ext] {n : ℕ} (d : Slice U8) (data : Text) (x : Fin n → session.Signer) (s : Array U8 32#usize) (q : Fin n)
    (z : session.Signer) : Prop := ∃ f j, ∃ a m : Fin n → Text, ∃ v confirmed gid ek u box, j.val = q.val + 1 ∧
  (∀ i, confirm.Signer.acknowledge (x i) f = ok (.Ok (a i))) ∧ v.val = .ofFn a ∧ confirm.confirm d data.deref v = ok (.Ok confirmed) ∧
  repair.repair_key s d confirmed.deref j = ok (.Ok (gid, ek)) ∧
  (∀ i ≠ q, repair.Signer.repair_parcel (x i) gid j ek.deref = ok (.Ok (m i))) ∧ u.val = ((List.finRange n).filter (· ≠ q)).map m ∧
  repair.Signer.take_parcels s d data.deref gid j u = ok (.Ok box) ∧ repair.Signer.recover_repaired s d data.deref j box.deref = ok (.Ok z)
/-- Each signer set of the parties x signs, and two signers also do so in their own order. -/
def AllSign [rime.Ext] {φ : Fns} {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (y : group.Group) (x : Fin ρ.n → session.Signer) : Prop :=
  ∀ S : SignerSet (G φ κ), ∃ m : Fin ρ.t → Fin ρ.n, listOf S.1 = .ofFn m ∧
    Opens y (x ∘ m) (Usual y (x ∘ m)) ∧ (ρ.t = 2 → Opens y (x ∘ m) (Paired y (x ∘ m)))
/-- At the row ρ, and at functions and a description that meet the premises of the claims, all parties make a key, recover
their shares and sign. The place of each party is repaired, and the signer sets sign with the new device in it. -/
def Runs (ρ : Estimates.Row) : Prop := ρ ∈ Estimates.rows ∧ ∃ (X : rime.Ext) (φ : Fns) (κ : Tie.Caps ρ.n) (O : Oracles (ρ := ρ.toRow) φ κ)
  (p : Description (G φ κ)) (d : Slice U8), Computes φ O ∧ Lengths ∧ Sound φ ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧
    ∃ (s : Fin ρ.n → _) (data : Text) (y : group.Group) (x : Fin ρ.n → _), Made d s data ∧ group.group d data.deref = ok (.Ok y) ∧
      (∀ j, session.Signer.recover (s j) d data.deref = ok (.Ok (x j))) ∧ AllSign (φ := φ) κ y x ∧
      ∀ q s', ∃ z, Repaired d data x s' q z ∧ AllSign (φ := φ) κ y (Function.update x q z)

/-! ## Lists of messages -/
section
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} (S : SignerSet (G φ κ))
/-- The members of S in order. -/
def mem (k : Fin ρ.t) : Fin ρ.n := (listOf S.1)[k.val]'(by rw [listOf_length]; exact k.isLt.trans_eq S.2.symm)
theorem list_mem : listOf S.1 = .ofFn (mem S) := List.ext_getElem (by rw [listOf_length, List.length_ofFn]; exact S.2) fun _ _ _ => by simp [mem]
theorem mem_mem (k) : mem S k ∈ S.1 := (mem_listOf ..).1 (List.getElem_mem _)
theorem onto {P : Fin ρ.n → Prop} (h : ∀ k, P (mem S k)) : ∀ j ∈ S.1, P j := fun j hj => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ (mem_listOf ..).2 hj); exact h k
theorem mem_inj : Function.Injective (mem S) := List.nodup_ofFn.1 (list_mem S ▸ listOf_nodup S.1)
theorem entry_mem (m : Fin ρ.t → Text) (k) : entry (.ofFn m) (listOf S.1) (mem S k) = bytes (m k).val := by
  rw [entry, mem, (listOf_nodup _).idxOf_getElem]; simp [owned, List.getD_eq_getElem?_getD]
theorem texts_mem {v : List Text} {f : Fin ρ.n → Bytes} (h : owned v = (listOf S.1).map f) :
    ∃ q : Fin ρ.t → Text, v = .ofFn q ∧ ∀ k, bytes (q k).val = f (mem S k) :=
  texts_of (f := f ∘ mem S) (by rw [h, list_mem, List.ofFn_eq_map, List.map_map])
theorem none_named {P : Fin ρ.n → Prop} {v} (h : ∀ k, ¬ P (mem S k)) : judging (φ := φ) (κ := κ) (listOf S.1) v P = none :=
  congrArg (Option.map _) (naming_none.2 fun j hj => onto S (P := (¬ P ·)) h j ((mem_listOf ..).1 hj))
theorem sign_same (hd) {sd sd' : Fin ρ.n → Seed} (h : ∀ k, sd (mem S k) = sd' (mem S k)) : signBytes hd S sd = signBytes hd S sd' := by
  unfold signBytes; rw [List.flatMap_congr fun j hj => congrArg B.bytes (onto S (P := fun j => sd j = sd' j) h j ((mem_listOf ..).1 hj))]
include S in
theorem few (h : ρ.n ≤ 5) : ρ.t ≤ 5 := S.2.symm.le.trans ((card_le_univ _).trans (by simpa using h))
end

/-! ## Key generation -/
section
variable [rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {p d} {R : KeyLinks φ κ}
  (K : Keys O p d R) (Y : Relays O p d R) (sound : Sound φ)
include K Y sound
theorem round_step (small : ρ.n ≤ 5) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {out : Fin ρ.n → _}
    (ho : ∀ j, run O () (Plain.step p (s j) j (a' j) (h.reply j)) = some (out j)) :
    ∃ y' next, Round y y' m a next ∧ R.relay y' t' ∧ ∀ j, match next j, out j with
      | .Round b c, (e, some b') => bytes c.val = messageBytes e ∧ R.run j (s j) b b'
      | .Certified c, (e, none) => bytes c.val = messageBytes e
      | _, _ => False := by
  obtain ⟨v, hv, l⟩ := slice_of small m
  obtain ⟨⟨r, y'⟩, e, h₁⟩ := spec_imp_exists (Y.round y t v hy)
  have tk (j) : t.Takes j h (entry v.val (parties (G φ κ)) j) := by rw [hv]; erw [entry_of]; exact hm j
  simp only [uncurry'] at h₁
  rw [if_neg (by cases t <;> first | (simp [l]; done) | (cases h <;> cases hc))] at h₁
  have h₂ := h₁.2 h tk
  rw [hc] at h₂
  obtain ⟨⟨w, rfl, hw⟩, hy'⟩ := h₂
  obtain ⟨q, eq, hq⟩ := texts_of hw
  have := fun j => spec_imp_exists (K.reply_sound sound j (s j) (a j) (a' j) (q j).deref (ha j))
  choose r er hr using this
  have := fun j => gives ((hr j).2 (h.reply j) ⟨hf j, by rw [deref_val, hq]⟩) (ho j)
  choose next en hn using this
  exact ⟨y', next, ⟨q, ⟨v, w, hv, e, eq⟩, fun j => en j ▸ er j⟩, hy', hn⟩
theorem round_on (small : ρ.n ≤ 5) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {e : Fin ρ.n → _} {b' : Fin ρ.n → _}
    (ho : ∀ j, run O () (Plain.step p (s j) j (a' j) (h.reply j)) = some (e j, some (b' j))) :
    ∃ y', ∃ (b : Fin ρ.n → _) (c : Fin ρ.n → Text), Round y y' m a (fun j => .Round (b j) (c j)) ∧ R.relay y' t' ∧ (∀ j, bytes (c j).val = messageBytes (e j)) ∧
      ∀ j, R.run j (s j) (b j) (b' j) := by
  obtain ⟨y', next, h₁, h₂, h₃⟩ := round_step K Y sound small h hy ha hm hc hf ho
  have (j : Fin ρ.n) : ∃ b c, next j = .Round b c ∧ bytes c.val = messageBytes (e j) ∧ R.run j (s j) b (b' j) := by
    have := h₃ j; revert this; cases next j
    exacts [fun h => ⟨_, _, rfl, h⟩, False.elim]
  choose b c en hc hb using this
  exact ⟨y', b, c, funext en ▸ h₁, h₂, hc, hb⟩
end
theorem made [rime.Ext] {ρ : Estimates.Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ Estimates.rows) {d R} (K : Keys (oracles toy) (description toy) d R)
    (Y : Relays (oracles toy) (description toy) d R) : ∃ fresh data, Made d (fun j : Fin ρ.n => arr 32#usize (seedOf j)) data ∧
      bytes data.val = recordBytes (description toy) (record toy fresh) := by
  let f := arr 32#usize (0 : Key)
  have ks (k : Key) : key (arr 32#usize k) = k := fixed_arr 32#usize k
  have := fun j => spec_imp_exists (K.start j (arr 32#usize (seedOf j)) f (by rw [ks]; exact lists toy j))
  choose r e₀ h₀ using this
  have := fun j => gives (h₀ j) (by rw [ks, ks]; exact run_round1 ..)
  choose z ez h₀ using this
  simp only [ks] at h₀
  obtain ⟨r', ey, y₀, rfl, hy₀⟩ := spec_imp_exists Y.new
  obtain ⟨y₁, a₂, m₂, s₁, hy₁, hm₂, ha₂⟩ := round_on K Y (fun _ _ _ _ _ _ => rfl) toy.small (m := fun j => (z j).2) (.one (e₁ toy 0)) hy₀ (fun j => (h₀ j).2)
    (fun j => ⟨shaped₁ toy 0 j, (h₀ j).1.symm⟩) (by rw [Board.close, blame₁]; rfl) (fun _ => ⟨rfl, shaped₁ toy 0⟩) (step₁ toy 0)
  obtain ⟨y₂, a₃, m₃, s₂, hy₂, hm₃, ha₃⟩ := round_on K Y (fun _ _ _ _ _ _ => rfl) toy.small (.two fun j => (e₂ toy 0 j, 0)) hy₁ ha₂ (fun j => (hm₂ j).symm)
    (by rw [Board.close]; erw [blame₂]; rfl) (fun _ => rfl) (step₂ toy 0 hρ)
  obtain ⟨y₃, a₄, m₄, s₃, hy₃, hm₄, ha₄⟩ := round_on K Y (fun _ _ _ _ _ _ => rfl) toy.small (.three (e₃ toy 0) (parcel toy 0)) hy₂ ha₃
    (fun j => ⟨shaped₃ toy 0 j, fun l _ => parcel_length toy 0 j l, (hm₃ j).symm⟩) rfl (fits₃ toy 0) (step₃ toy 0)
  obtain ⟨y₄, next, s₄, hy₄, hn⟩ := round_step K Y (fun _ _ _ _ _ _ => rfl) toy.small (t' := .five (vw₄ toy 0) (publics toy 0)) (.four (e₄ toy 0)) hy₃ ha₄
    (fun j => ⟨shaped₄ toy 0 j, (hm₄ j).symm⟩) (by rw [Board.close]; erw [blame₄ toy 0 hρ]; rfl) (fun _ => ⟨rfl, shaped₄ toy 0⟩) (step₄ toy 0 hρ)
  have (j : Fin ρ.n) : ∃ c, next j = .Certified c ∧ bytes c.val = certBytes ((record toy 0).certifications j) := by
    have := hn j; revert this; cases next j
    exacts [False.elim, fun h => ⟨_, rfl, h⟩]
  choose c en hc using this
  obtain ⟨u, hu, l⟩ := slice_of toy.small c
  obtain ⟨r, e₅, h₅⟩ := spec_imp_exists (Y.finish y₄ _ u hy₄)
  dsimp only at h₅
  rw [if_neg (not_not.2 l)] at h₅
  obtain ⟨data, rfl, hd⟩ := h₅.2 (record toy 0).certifications fun j => by
    rw [hu]; erw [entry_of]; exact ⟨box_length toy 0 j, (hc j).symm, rfl⟩
  exact ⟨0, data, ⟨f, _, a₂, a₃, a₄, _, m₂, m₃, m₄, c, y₀, y₁, y₂, y₃, y₄, u, fun j => (e₀ j).trans (by rw [ez]), ey, s₁, s₂, s₃,
    funext en ▸ s₄, hu, e₅⟩, hd⟩

/-! ## A session -/
section
variable [rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {R : Links φ κ} {x g a}
  (Sg : Signs O R x g a)
include Sg
theorem commit_step {o hd} (ho : R.offer g a o hd) (q : alloc.vec.Vec U8) (salt : Key) (hq : bytes q.val = hd.bytes ++ salt.bytes) (f)
    (n : ∀ k, ((valuesAt O g a hd salt).nonce k).isSome) :
    ∃ k o' c, session.Signer.commit x o q.deref f = ok (.Ok (k, o', c)) ∧ R.committed g a k (hd, salt) ∧
      bytes c.val = commitBytes ((valuesAt O g a hd salt).commit, paddedAt g (valuesAt O g a hd salt), hs O (.handle (seed f))) := by
  obtain ⟨r, e, -, h⟩ := spec_imp_exists (Sg.commit o hd q.deref f ho)
  have h := h hd salt (by rw [deref_val, hq])
  have c := step_commit O g a (seed f) hd salt
  dsimp only at c
  rw [if_pos n] at c
  rw [if_neg (not_not.2 rfl)] at h
  obtain ⟨⟨k, o', m⟩, rfl, h1, -, h2⟩ := gives h c
  exact ⟨k, o', m, e, h2, h1⟩
omit Sg in
theorem revealing {hd salt cms sum} {S : SignerSet (G φ κ)} (mem : a.i ∈ S.1) (own : cms a.i = (valuesAt O g a hd salt).commit) :
    let r := step O g a () (.reveal hd S cms sum [] []) ⟨none, some ((hd, salt), .committed)⟩
    r.1 = some (valuesAt O g a hd salt).sd ∧ r.2.1.other = some ((hd, salt), .revealed (sessionAt O g S cms sum [] [])) :=
  (if_pos own).mp (step_reveal O g a () hd salt S cms sum [] [] mem (by decide))
theorem reveal_step {k hd salt cms sum} {S : SignerSet (G φ κ)} (mem : a.i ∈ S.1) {n : U16} (named : n.val = setNo S.1)
    (hk : R.committed g a k (hd, salt)) (own : cms a.i = (valuesAt O g a hd salt).commit) (r : alloc.vec.Vec U8)
    (hr : bytes r.val = revealBytes hd S cms sum [] []) {nil : Slice U8} (hn : bytes nil.val = []) {w} (hw : dig w = g.gid) :
    ∃ q z e, session.Signer.read_reveal x k r.deref = ok (.Ok q) ∧ session.Signer.reveal x q w n nil nil = ok (.Ok (z, e)) ∧
      bytes e.val = (valuesAt O g a hd salt).sd.bytes ∧ R.revealed g a z (hd, salt) (sessionAt O g S cms sum [] []) := by
  have c := revealing (sum := sum) mem own
  obtain ⟨r', e₁, -, h₁⟩ := spec_imp_exists (Sg.read k _ r.deref hk)
  have h₁ := h₁ hd S cms sum [] [] ⟨mem, by decide, by rw [deref_val, hr]⟩
  rw [if_neg (not_not.2 rfl)] at h₁
  obtain ⟨q, rfl, hq⟩ := gives h₁ c.1
  obtain ⟨r', e₂, h₂⟩ := spec_imp_exists (Sg.reveal q salt hd S cms sum [] [] w n nil nil hq)
  rw [if_neg (not_or.2 ⟨not_not.2 hw, not_not.2 ⟨named, hn, hn⟩⟩)] at h₂
  obtain ⟨sd, h3, z, hz, ⟨y, m⟩, rfl, h4, hy⟩ := h₂
  obtain rfl : _ = sd := Option.some.inj (c.1.symm.trans h3)
  cases c.2.symm.trans hz
  exact ⟨q, y, m, e₁, e₂, h4, hy⟩
end
section
variable [rime.Ext] {ρ : Estimates.Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ Estimates.rows) {fresh : Key} {R : Links (fns ρ) (caps toy)} {y}
  (Co : Coordinates (oracles toy) R y (group toy fresh)) {x : Fin ρ.n → _} {s : Fin ρ.n → Held (G (fns ρ) (caps toy))}
  (Sg : ∀ j, Signs (oracles toy) R (x j) (group toy fresh) (s j)) (hi : ∀ j, (s j).i = j) (hz : ∀ j, Quiet toy (s j))
/-- The number of the party j, as the code holds it. -/
def no (j : Fin ρ.n) : U16 := ⟨.ofNatLT (j.val + 1) (by have := j.isLt.trans_le toy.small; show _ < 2 ^ 16; omega)⟩
variable (S : SignerSet (G (fns ρ) (caps toy)))
/-- The response of party j. -/
abbrev resp (j : Fin ρ.n) : Vec 5 Fq := (modq fun _ => a) + spread S.1 j
/-- The coordinator's desk after its Reveal requests, for the handles hd and the values u of the parties. -/
def desk (g : Group (G (fns ρ) (caps toy))) (hd : Fin ρ.n → Dig) (u : Fin ρ.n → Values ρ) : Desk (fns ρ) (caps toy) :=
  ⟨2, S, hd, fun j => (u j).commit, fun j => paddedAt g (u j), [], [], 0, 0, 0, fun _ => true⟩
/-- The values of the parties under the handles hd and the salt zero. -/
abbrev vals (g : Group (G (fns ρ) (caps toy))) (s : Fin ρ.n → Held (G (fns ρ) (caps toy))) (hd : Fin ρ.n → Dig) (j : Fin ρ.n) : Values ρ := valuesAt (oracles toy) g (s j) (hd j) 0
/-- What the run knows of the values of the parties. -/
def Drawn (g : Group (G (fns ρ) (caps toy))) (u : Fin ρ.n → Values ρ) : Prop := (∀ j k, (u j).nonce k = some (fun _ => a, fun _ => b)) ∧
  ∀ j, hs (oracles toy) (.commit g.gid j (u j).sd) = ((u j).commit, (u j).pad)
include Co Sg hi in
theorem opens_of {P} (h : ∀ k t r n nil hd u, u = vals toy (group toy fresh) s hd → Drawn toy (group toy fresh) u →
    (∀ j, R.committed (group toy fresh) (s (mem S j)) (k j) (hd (mem S j), 0)) →
    R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u) → n.val = setNo S.1 → bytes nil.val = [] →
    (∀ j, bytes (r j).val = revealBytes (hd (mem S j)) S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt (group toy fresh) (u j)) [] []) →
    P k t r n nil nil) : Opens y (x ∘ mem S) P := by
  let f := Array.repeat 48#usize 0#u8
  have small := few S toy.small
  have := fun j => spec_imp_exists ((Sg (mem S j)).offer f)
  choose z eo hd₀ _ hm ho using this
  obtain ⟨v₁, hv₁, l₁⟩ := slice_of small fun j => (z j).2
  obtain ⟨salts, hsalt, l₀⟩ := slice_of small fun _ : Fin ρ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ρ.n ≤ 16 by have := toy.small; omega))
  obtain ⟨r, eb, -, hb⟩ := spec_imp_exists (Co.begin ⟨.ofNatLT _ lt⟩ v₁ salts)
  have hb := hb S rfl
  rw [if_neg (by simp [l₁, l₀]), none_named S fun j => by rw [hv₁, entry_mem, hm]; simp] at hb
  obtain ⟨⟨t₀, w₁⟩, rfl, hw₁, ht₀⟩ := hb
  generalize hh : (fun j => fix 64 (entry v₁.val (listOf S.1) j)) = hd at ht₀
  obtain rfl : hd₀ = fun j => hd (mem S j) := funext fun j => by rw [← hh, hv₁]; dsimp only; rw [entry_mem, hm, fix_B]
  obtain ⟨q, eq, hq⟩ := texts_of (f := fun j => B.bytes (hd (mem S j)) ++ B.bytes (0 : Key)) (hw₁.trans (by
    rw [hv₁, hsalt]; exact List.ext_getElem (by simp) fun i _ _ => by simp [hm]; exact bytes_arr 32#usize 0))
  have := fun j => commit_step (Sg (mem S j)) (ho j) (q j) 0 (hq j) f fun k => by rw [values_nonce]; rfl
  choose k o' c ec hk hc using this
  have dr : Drawn toy (group toy fresh) fun j => valuesAt (oracles toy) (group toy fresh) (s j) (hd j) 0 :=
    ⟨fun j k => values_nonce .., fun j => by dsimp only; have := hi j; generalize s j = z at this ⊢; subst this; rfl⟩
  generalize hu : (fun j => valuesAt (oracles toy) (group toy fresh) (s j) (hd j) 0) = u at dr
  simp only [show ∀ j, valuesAt (oracles toy) (group toy fresh) (s j) (hd j) 0 = u j from congrFun hu] at hc
  obtain ⟨v₂, hv₂, l₂⟩ := slice_of small c
  obtain ⟨⟨r, t₁⟩, e₂, h₂⟩ := spec_imp_exists (Co.committed t₀ _ v₂ ht₀)
  simp only [AtStage, uncurry', hv₂] at h₂
  rw [if_neg (by simp [l₂]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (hc j)⟩] at h₂
  obtain ⟨⟨w₂, rfl, hw₂⟩, ht₁⟩ := h₂ (fun j => ((u j).commit, paddedAt (group toy fresh) (u j), hs (oracles toy) (.handle (seed f))))
    (onto S fun j => (entry_mem ..).trans (hc j))
  obtain ⟨h', eh, -⟩ := texts_mem S hw₂
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  have ln : nil.length = 0 := by simpa using congrArg List.length hn
  obtain ⟨⟨r, t₂⟩, e₃, h₃⟩ := spec_imp_exists (Co.reveal t₁ _ nil nil ht₁ (by rw [Room, ln]; scalar_tac))
  simp only [uncurry', hn] at h₃
  rw [if_neg (by simp [ln])] at h₃
  obtain ⟨⟨w₃, rfl, hw₃⟩, ht₂⟩ := h₃
  obtain ⟨r, er, hr⟩ := texts_mem S hw₃
  exact ⟨f, _, salts, nil, nil, _, o', k, _, v₁, t₀, w₁, q, c, h', t₁, w₃, t₂, r, eo, hv₁, eb, eq, ec, ⟨v₂, w₂, hv₂, e₂, eh⟩, e₃, er,
    h k t₂ r _ nil hd u hu.symm dr hk ht₂ rfl hn hr⟩
variable {hd : Fin ρ.n → Dig} {u : Fin ρ.n → Values ρ} (dr : Drawn toy (group toy fresh) u)
/-- The session that the parties name. -/
abbrev named (g : Group (G (fns ρ) (caps toy))) (u : Fin ρ.n → Values ρ) :=
  sessionAt (oracles toy) g S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt g (u j)) [] []
/-- The state after Sign accepts each attempt. -/
def Accepts (e : Estimates.Masked.Flagged ρ (world (fns ρ) (caps toy))) : Prop := e.S = S ∧ ∀ k, (e.c k).isSome
include dr hi hz hρ in
theorem on_seeds (j) {sd} (e : ∀ k, sd (mem S k) = (u (mem S k)).sd) {head r}
    (h : OnSeeds (oracles toy) R (group toy fresh) (s j) (hd j, 0) (named toy S (group toy fresh) u) sd head r) :
    ∃ c m f, r = .Ok (c, m) ∧ bytes m.val = head ++ flagBytes (fun _ : Fin ρ.K => true) ∧ R.flagged (group toy fresh) (s j) c (hd j, 0) f ∧ Accepts toy S f := by
  have op (l) : (opensAt (oracles toy) (group toy fresh) (named toy S (group toy fresh) u) sd l).1 = (u l).commit := by
    unfold opensAt; split
    · rename_i hl; rw [onto S (P := fun j => sd j = (u j).sd) e l hl, dr.2]
    · rfl
  have K := (sizes ρ hρ).2.2.2.1
  obtain ⟨c₁, c₂⟩ := step_sign (oracles toy) (group toy fresh) (s j) () (named toy S (group toy fresh) u) (hd j, 0) sd
  rw [signAt, if_pos ⟨op, ⟨0, by omega⟩, picked toy _ _ _⟩] at c₁ c₂
  generalize hp : picksAt (oracles toy) (group toy fresh) (named toy S (group toy fresh) u) _ = p at c₁ c₂
  have pk (k) : (p k).isSome := hp ▸ picked toy _ _ _
  have all (lb y) : flagsBy (oracles toy) (group toy fresh) (s j) S lb y p = fun _ => true := funext fun k => by
    obtain ⟨z, hz'⟩ := Option.isSome_iff_exists.1 (pk k)
    rw [flagsBy, hz', Option.elim_some, accepted toy (hz j)]
  obtain ⟨⟨c, m⟩, rfl, h₁, f, h₂, h₃⟩ := gives h c₁
  cases (c₂ p rfl).symm.trans h₂
  beta_reduce at h₁ h₃
  erw [all] at h₁ h₃
  exact ⟨c, m, _, rfl, h₁, h₃, rfl, fun k => by simpa [keptBy] using pk k⟩
/-- The desk after the Reveal values. -/
def deskAt (g : Group (G (fns ρ) (caps toy))) (hd : Fin ρ.n → Dig) (u : Fin ρ.n → Values ρ) : Desk (fns ρ) (caps toy) :=
  { desk toy S g hd u with stage := 3, pad := ∑ j ∈ S.1, (u j).pad, made := ρ.K }
theorem desk_picked (g) (d : Desk (fns ρ) (caps toy)) (k) : (d.pick (oracles toy) g k).isSome := picked toy g (d.mu (oracles toy) g) (d.opened k)
include dr in
/-- The Reveal values open the commitments, and give the pads. -/
theorem opened_all {e : Fin ρ.t → Text} (he : ∀ j, bytes (e j).val = (u (mem S j)).sd.bytes) {v : List Text} (hv : v = .ofFn e) :
    (∀ k, fix 48 (entry v (listOf S.1) (mem S k)) = (u (mem S k)).sd) ∧ (∀ k, (entry v (listOf S.1) (mem S k)).length = 48 ∧
      (hs (oracles toy) (.commit (group toy fresh).gid (mem S k) (fix 48 (entry v (listOf S.1) (mem S k))))).1 = (u (mem S k)).commit) ∧
    ∑ j ∈ S.1, (hs (oracles toy) (.commit (group toy fresh).gid j (fix 48 (entry v (listOf S.1) j)))).2 = ∑ j ∈ S.1, (u j).pad := by
  have sd (k) : fix 48 (entry v (listOf S.1) (mem S k)) = (u (mem S k)).sd := by rw [hv, entry_mem, he, fix_B]
  exact ⟨sd, fun k => ⟨by rw [hv, entry_mem, he, length_B], by rw [sd, dr.2]⟩, sum_congr rfl (onto S fun k => by rw [sd, dr.2])⟩
include Co dr hρ in
theorem revealed_step {t} (ht : R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u)) {e : Fin ρ.t → Text}
    (he : ∀ j, bytes (e j).val = (u (mem S j)).sd.bytes) : ∃ g t', Step (coordinator.Session.revealed t y) e g t' ∧
      (∀ j, bytes (g j).val = signBytes (hd (mem S j)) S fun l => (u l).sd) ∧ R.desk (group toy fresh) t' (deskAt toy S (group toy fresh) hd u) := by
  have K := (sizes ρ hρ).2.2.2.1
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of (few S toy.small) e
  obtain ⟨⟨r, t'⟩, e₄, h₄⟩ := spec_imp_exists (Co.revealed t _ v₃ ht)
  obtain ⟨o₁, o₂, o₃⟩ := opened_all toy S dr he hv₃
  simp only [AtStage, uncurry', desk, o₃, desk_picked, filter_true, card_univ, Fintype.card_fin] at h₄
  rw [if_neg (by simp [l₃]), none_named S fun j c => c (o₂ j), Option.elim_none,
    if_neg fun c => Option.isSome_iff_ne_none.1 (desk_picked toy _ _ ⟨0, by omega⟩) (c _)] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, ht'⟩ := h₄
  obtain ⟨g, eg, hg⟩ := texts_mem S hw₄
  exact ⟨g, t', ⟨v₃, w₄, hv₃, e₄, eg⟩, fun j => (hg j).trans (sign_same S (sd' := fun l => (u l).sd) _ o₁), ht'⟩
include dr in
theorem desk_opened (k) : (deskAt toy S (group toy fresh) hd u).opened k = fun _ => (w : Fq) := opens toy (matrix_zero toy _) S u dr.1 k
include Co Sg dr hi hz hρ in
theorem responds_step (hu : u = vals toy (group toy fresh) s hd) {t} (ht : R.desk (group toy fresh) t (deskAt toy S (group toy fresh) hd u)) {c : Fin ρ.t → _}
    (hc : ∀ j, ∃ f, R.flagged (group toy fresh) (s (mem S j)) (c j) (hd (mem S j), 0) f ∧ Accepts toy S f) {m : Fin ρ.t → Text}
    (hm : ∀ j, bytes (m j).val = flagBytes fun _ : Fin ρ.K => true) : Responds y (x ∘ mem S) c t m := by
  have K := (sizes ρ hρ).2.2.2.1
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of (few S toy.small) m
  obtain ⟨⟨r, t'⟩, e₅, h₅⟩ := spec_imp_exists (Co.flagged t _ v₄ ht)
  simp only [AtStage, uncurry', show (deskAt toy S (group toy fresh) hd u).S = S from rfl, hv₄] at h₅
  rw [if_neg (by simp [l₄, deskAt]),
    none_named S fun j c => c ⟨_, (entry_mem ..).trans (hm j), fun k _ => desk_picked ..⟩] at h₅
  obtain ⟨⟨out, rfl, ho⟩, ht'⟩ := h₅ (fun _ _ => true) (onto S fun j => (entry_mem ..).trans (hm j))
  rw [if_neg fun c => c ⟨0, by omega⟩ fun _ _ => rfl] at ho
  obtain ⟨w₅, rfl, ho'⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨q, eq, hq⟩ := texts_mem S ho'
  clear ho ho'
  generalize hw : (firstFour fun _ : Fin ρ.K => ∀ j ∈ S.1, true = true) = want at hq ht'
  have low (k : Fin ρ.K) : want k = decide (k.val < 4) := by simp [← hw, firstFour, Fin.card_Iio, filter_gt_eq_Iio]
  have four : ¬ 4 < (univ.filter (want ·)).card := not_lt.2 (by
    simpa using card_le_card_of_injOn (t := range 4) Fin.val (fun k h => by simpa [low] using h) Fin.val_injective.injOn)
  have (j : Fin ρ.t) : ∃ m, session.Signer.respond_to (x (mem S j)) (c j) (q j).deref = ok (.Ok m) ∧
      bytes m.val = responsesBytes (cut want fun _ => some (resp toy S (mem S j))) := by
    obtain ⟨f, hf, rfl, ok'⟩ := hc j
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem f.S j)).respond (c j) _ _ (q j).deref hf)
    obtain ⟨m, rfl, hm⟩ := gives (h (hd (mem f.S j)) want (by rw [deref_val, hq]; rfl))
      ((step_answer _ _ _ () _ _ _ _).trans (if_pos ⟨rfl, not_lt.1 four⟩))
    refine ⟨m, e, hm.trans (congrArg responsesBytes (funext fun k => ?_))⟩
    obtain ⟨z, hz'⟩ := Option.isSome_iff_exists.1 (ok' k)
    rw [answersBy, hz', cut, values_nonce, Option.getD_some]
    cases want k
    · rfl
    · exact congrArg some ((response toy (hz _) ..).trans (by rw [hi]))
  choose z ez hz using this
  obtain ⟨v₆, hv₆, l₆⟩ := slice_of (few S toy.small) z
  obtain ⟨⟨r, t''⟩, e₆, h₆⟩ := spec_imp_exists (Co.responded t' _ v₆ ht')
  have is (z : Vec 5 Fq) (k) : (cut want (fun _ => some z) k).isSome = want k := by unfold cut; cases want k <;> rfl
  simp only [AtStage, uncurry', show (deskAt toy S (group toy fresh) hd u).S = S from rfl, hv₆] at h₆
  rw [if_neg (by simp [l₆]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (hz j), is _⟩] at h₆
  obtain ⟨⟨out, rfl, ho⟩, -⟩ := h₆ (fun j => cut want fun _ => some (resp toy S j)) (onto S fun j => ⟨(entry_mem ..).trans (hz j), is _⟩)
  have : (out.map (bytes ·.val)).isSome := by
    rw [ho]; exact signs toy hρ _ rfl ⟨0, by omega⟩ (desk_opened toy S (hd := hd) dr _) _ fun _ => if_pos (by rw [low]; rfl)
  obtain ⟨sig, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
  exact ⟨v₄, w₅, q, t', z, hv₄, e₅, eq, ez, v₆, sig, t'', hv₆, e₆⟩
include Co Sg hi hz hρ in
theorem usual (hy : dig y.gid = (group toy fresh).gid) : Opens y (x ∘ mem S) (Usual y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u hu dr hk ht hn he hr => by
  have := fun j => reveal_step (Sg (mem S j)) (by rw [hi]; exact mem_mem S j) hn (hk j) (by rw [hi, hu]) (r j) (hr j) he hy
  choose p z e ep ez he' hv using this
  obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr ht (e := e) (hu ▸ he')
  have := fun j => spec_imp_exists ((Sg (mem S j)).flag (z j) _ _ (g j).deref (hv j))
  choose o eo _ ho using this
  have := fun j => on_seeds toy hρ hi hz S dr (mem S j) (sd := fun l => (u l).sd) (fun _ => rfl)
    ((if_neg (not_not.2 rfl)).mp (ho j _ _ (by rw [deref_val, hg]; rfl)))
  choose c m f e' hm hf using this
  exact ⟨p, z, e, fun j => ⟨ep j, ez j⟩, g, t', c, m, sg, fun j => e' j ▸ eo j, responds_step toy hρ Co Sg hi hz S dr hu ht' (fun j => ⟨_, hf j⟩) hm⟩
include Co Sg hi hz hρ in
theorem paired (hy : dig y.gid = (group toy fresh).gid) (two : ρ.t = 2) : Opens y (x ∘ mem S) (Paired y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u hu dr hk ht hn he hr => by
  let i : Fin ρ.t := ⟨0, by omega⟩; let j : Fin ρ.t := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  have each {P : Fin ρ.t → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  obtain ⟨p, z, e, ep, ez, he', hv⟩ := reveal_step (Sg (mem S i)) (by rw [hi]; exact mem_mem S i) hn (hk i) (by rw [hi, hu]) (r i) (hr i) he hy
  replace he' : bytes e.val = (u (mem S i)).sd.bytes := hu ▸ he'
  have le : e.val.length = 48 := by simpa using congrArg List.length he'
  have K := (sizes ρ hρ).2.2.2.2.1
  have lr : (r j).val.length < 2 ^ 21 := by
    have := congrArg List.length (members_eq S.1 fun l => (u l).commit)
    have l := congrArg List.length (hr j)
    rw [row_length, listOf_length, S.2] at this
    simp only [revealBytes, this, wraps_length, le16, List.length_append, List.length_cons, List.length_nil, length_B, Rust.bytes_length] at l
    change _ = _ + _ + 64 * ρ.t + _ + _ + _ at l
    omega
  obtain ⟨_, eb, hb⟩ := spec_imp_exists (Co.pair t _ (no toy (mem S i)) (r j).deref e.deref ht (by simp only [Room, Slice.length, deref_val]; scalar_tac))
  rw [if_neg (by rintro (c | c | c); exacts [c two, c rfl, c _ (mem_mem S i) rfl])] at hb
  have hb := hb (mem S i) rfl
  rw [if_pos ⟨by simp [Slice.length, deref_val, le], by rw [fixed, deref_val, he', fix_B, dr.2]; rfl⟩] at hb
  obtain ⟨c, rfl, hc⟩ := hb
  rw [deref_val, deref_val] at hc
  have lc : c.deref.length - 48 = (bytes (r j).val).length := by simp [Slice.length, deref_val, hc, le]
  obtain ⟨_, eq, hq⟩ := spec_imp_exists ((Sg (mem S j)).readPair (k j) _ c.deref (hk j))
  rw [if_neg (by simp [two, Slice.length, deref_val, hc, le]), lc, deref_val, hc, bytes_append, List.take_left, List.drop_left] at hq
  have hq := hq.2 (hd (mem S j)) S _ _ [] [] ⟨by rw [hi]; exact mem_mem S j, by decide, hr j⟩
  have rv := revealing (O := oracles toy) (g := group toy fresh) (a := s (mem S j)) (hd := hd (mem S j)) (salt := 0) (cms := fun l => (u l).commit)
    (sum := ∑ l ∈ S.1, paddedAt (group toy fresh) (u l)) (S := S) (by rw [hi]; exact mem_mem S j) (by rw [hi, hu])
  rw [if_neg (not_not.2 rfl)] at hq
  obtain ⟨⟨q, o⟩, rfl, hq, ho⟩ := gives hq rv.1
  have lo : o.deref.length = 48 := by simpa [Slice.length, deref_val, le] using congrArg List.length ho
  have cut {reply : Text} {rest} (h : bytes reply.val = (u (mem S j)).sd.bytes ++ rest) : ∃ e' m', pair.Session.split_reply t 2#u16 reply.deref = ok (.Ok (e', m')) ∧
      bytes e'.val = (u (mem S j)).sd.bytes ∧ bytes m'.val = rest := by
    obtain ⟨_, es, h₁⟩ := spec_imp_exists (Co.split t _ 2#u16 reply.deref ht)
    rw [if_neg (by have := congrArg List.length h; simp [Slice.length, deref_val] at this ⊢; omega)] at h₁
    obtain ⟨⟨e', m'⟩, rfl, h₂, h₃⟩ := h₁
    exact ⟨e', m', es, by rw [h₂, deref_val, bytes_take, h, List.take_left' (length_B _)], by rw [h₃, deref_val, bytes_drop, h, List.drop_left' (length_B _)]⟩
  obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j)).flagPair q 0 _ _ _ _ _ _ y.gid n nil nil o.deref hq)
  rw [if_neg (by rw [lo]; simp [two]), if_neg (by simp [Approves, hn, he, hy])] at hf
  obtain ⟨own, h₀, z', hz', hf⟩ := hf
  obtain rfl : (u (mem S j)).sd = own := hu ▸ Option.some.inj (rv.1.symm.trans h₀)
  cases rv.2.symm.trans hz'
  obtain ⟨c', reply, f', rfl, h₁, h₂⟩ := on_seeds toy hρ hi hz S dr (mem S j) (each (by
    rw [hi, if_neg fun e => ne (mem_inj S e), fixed, deref_val, ho, he', fix_B]) (by rw [hi, if_pos rfl])) hf
  obtain ⟨e', m', es, h₃, h₄⟩ := cut h₁
  obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he') (by simpa using h₃))
  obtain ⟨_, eo, -, h₅⟩ := spec_imp_exists ((Sg (mem S i)).flag z _ _ (g i).deref hv)
  obtain ⟨c₀, m₀, f₀, rfl, h₆, h₇⟩ := on_seeds toy hρ hi hz S dr (mem S i) (sd := fun l => (u l).sd) (fun _ => rfl)
    ((if_neg (not_not.2 rfl)).mp (h₅ _ _ (by rw [deref_val, hg]; rfl)))
  exact ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb, eq,
    by simpa using es, sg, (if_pos rfl).mpr ⟨Function.update (fun _ => c₀) j c', by simpa using ef, by simpa [ne] using eo,
    responds_step toy hρ Co Sg hi hz S dr hu ht' (each ⟨f₀, by simpa [ne] using h₇⟩ ⟨f', by simpa using h₂⟩)
      (each (by simpa [ne] using h₆) (by simpa using h₄))⟩⟩
include Co Sg hi hz hρ in
theorem all_sign (hy : dig y.gid = (group toy fresh).gid) : AllSign (φ := fns ρ) (caps toy) y x := fun S =>
  ⟨mem S, list_mem S, usual toy hρ Co Sg hi hz S hy, paired toy hρ Co Sg hi hz S hy⟩
end

/-! ## A repair -/
theorem repaired [rime.Ext] (hL : Lengths) {ρ : Estimates.Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ Estimates.rows) {fresh d R}
    (K : Keys (oracles toy) (description toy) d R) {data : Text} (hd : bytes data.val = recordBytes (description toy) (record toy fresh))
    (short : data.val.length < 2 ^ 32) {x : Fin ρ.n → _} {s : Fin ρ.n → Held (G (fns ρ) (caps toy))} (hi : ∀ j, (s j).i = j)
    (hx : ∀ j, R.signer (x j) (group toy fresh) (s j) ∧ R.seeded (x j) (seedOf j)) (q s') :
    ∃ z y, Repaired d data x s' q z ∧ R.signer z (group toy fresh) y ∧ y.i = q ∧ Quiet toy y := by
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hd]; exact isRecord toy fresh
  have nq (q' : Fin ρ.n) : (no toy q).val = number (G := G (fns ρ) (caps toy)) q' ↔ q' = q := ⟨fun e => Fin.ext (Nat.succ.inj e).symm, fun e => e ▸ rfl⟩
  have := fun j => spec_imp_exists (K.acknowledge (x j) _ _ _ (arr 32#usize (0 : Key)) (hx j).1 (hx j).2)
  choose r ea ha using this
  have := fun j => gives (y := (0 : B 4627)) (ha j) rfl
  choose ak ek hk' using this
  obtain ⟨u, hu, lu⟩ := slice_of toy.small ak
  obtain ⟨_, ec, -, -, hc⟩ := spec_imp_exists (K.joins data.deref u)
  have hc := hc _ rec'
  beta_reduce at hc
  have len (j) : (entry u.val (parties (G (fns ρ) (caps toy))) j).length = 4627 := by rw [hu]; erw [entry_of]; rw [hk', length_B]
  rw [checks, Option.elim_some, if_neg (not_not.2 lu), unnamed_none.2 fun j _ c => c (len j), unnamed_none.2 fun j _ c => c ⟨len j, rfl⟩] at hc
  obtain ⟨cf, rfl, hcf⟩ := hc
  have lf : (owned u.val).flatten.length = 4627 * ρ.n := by
    rw [hu, List.length_flatten, owned, List.map_map, List.map_ofFn, List.sum_ofFn]; simp [hk', mul_comm]
  obtain ⟨r₀, e₀, -, h₀⟩ := spec_imp_exists (K.confirmed cf.deref)
  have h₀ := (h₀ (bytes data.deref.val) (owned u.val).flatten (by simpa [deref_val] using short) (by rw [deref_val, hcf]; simp [confirmedBytes])).2.2 _ rec'
  beta_reduce at h₀
  rw [checks, Option.elim_some, if_neg (not_not.2 lf), unnamed_none.2 fun j _ c => c ⟨by
    have : j.val < ρ.n := j.isLt
    rw [List.length_take, List.length_drop, lf]; omega, rfl⟩] at h₀
  obtain ⟨y₀, rfl, hy₀⟩ := h₀
  have := K.request s' cf.deref (no toy q)
  rw [e₀, spec_ok] at this
  obtain ⟨_, er, -, hr⟩ := spec_imp_exists this
  obtain ⟨⟨gid, key'⟩, rfl, hg, hek⟩ := gives ((hr y₀ _ rfl hy₀).2 q rfl) rfl
  have lk : key'.deref.length = 1568 := by simpa [Slice.length, deref_val] using congrArg List.length hek
  have (j : Fin ρ.n) : ∃ m : Text, j ≠ q → repair.Signer.repair_parcel (x j) gid (no toy q) key'.deref = ok (.Ok m) ∧
      (bytes m.val).take 2 = le16 (number (G := G (fns ρ) (caps toy)) j) ∧ (bytes m.val).length = 1570 + 32 * (common (G := G (fns ρ) (caps toy)) j q).length := by
    by_cases c : j = q; · exact ⟨data, fun n => absurd c n⟩
    obtain ⟨_, e, h⟩ := spec_imp_exists (K.give (x j) _ _ _ gid (no toy q) key'.deref (.inl hL) (hx j).1 (hx j).2)
    rw [if_neg (by rintro (n | n | n | n); exacts [n q rfl, n hg, n lk, c ((nq j).1 (hi j ▸ n))])] at h
    obtain ⟨m, rfl, hm⟩ := gives (h q rfl) (by
      simp only [Estimates.Repair.Plain.give, Estimates.Repair.stream, run_bind, run_H, run_test, run_pure, Option.bind_some]
      rw [if_pos (by rfl)]; rfl)
    have := common_le toy j q
    refine ⟨m, fun _ => ⟨e, by rw [hm, hi]; rfl, ?_⟩⟩
    rw [hm, hi]
    simp only [parcelBytes, le16, flat_length, hide, List.length_append, List.length_cons, List.length_nil, length_B, List.length_zipWith,
      List.length_map]
    erw [List.length_ofFn, Nat.min_eq_left this]; omega
  choose m hm using this
  have few : (((List.finRange ρ.n).filter (· ≠ q)).map m).length ≤ ρ.n := by simpa using List.length_filter_le _ (List.finRange ρ.n)
  let v' : Slice Text := .from (((List.finRange ρ.n).filter (· ≠ q)).map m) (by have := toy.small; scalar_tac)
  have hv : v'.val = _ := Slice.from_val ..
  obtain ⟨_, et, -, -, ht⟩ := spec_imp_exists (K.take s' data.deref gid (no toy q) v')
  have ht := ht _ rec'
  beta_reduce at ht
  rw [checks, Option.elim_some, if_neg (by rintro (n | n | n); exacts [n q rfl, n hg, by rw [Slice.length, hv] at n; omega])] at ht
  obtain ⟨z, ez, lz⟩ := restores toy fresh hρ (key s') q (owned v'.val) fun j c =>
    ⟨_, List.mem_map_of_mem (hv ▸ List.mem_map_of_mem (by simpa using c)), (hm j c).2⟩
  obtain ⟨bx, e₁, l₁, e₂⟩ := reboxes toy fresh hρ (key s') q z lz
  have ht := ht q rfl
  erw [ez] at ht
  obtain ⟨box, rfl, hb⟩ := gives ht e₁
  have lb : box.deref.length = 32 * secretLength (G := G (fns ρ) (caps toy)) q + 64 := by
    simpa [Slice.length, deref_val, boxBytes, l₁] using congrArg List.length hb
  obtain ⟨_, el, -, -, hl⟩ := spec_imp_exists (K.reload s' data.deref (no toy q) box.deref)
  have hl := hl _ rec'
  beta_reduce at hl
  rw [checks, Option.elim_some, if_neg fun n => n q rfl] at hl
  have hl := hl q rfl
  rw [if_neg (not_not.2 lb), deref_val, hb, show boxOf (boxBytes bx) = bx by
    simp only [boxOf, boxBytes, List.length_append, length_B, Nat.add_sub_cancel, List.take_left, List.drop_left, fix_B], e₂] at hl
  obtain ⟨y, ey, hy⟩ := loads toy hρ (publics_ids toy fresh) (publics_img toy fresh hρ) q (keys (flat z))
  obtain ⟨z', rfl, hz', -⟩ := gives hl ey
  exact ⟨z', y, ⟨_, no toy q, ak, m, u, cf, gid, key', v', box, rfl, fun j => (ea j).trans (by rw [ek]), hu, ec, er, fun j c => (hm j c).1, hv, et, el⟩,
    hz', hy⟩

theorem record_short {ρ : Estimates.Row} {a b w v} (toy : Toy ρ a b w v) (fresh) (hρ : ρ ∈ Estimates.rows) {data : Text}
    (h : bytes data.val = recordBytes (description toy) (record toy fresh)) : data.val.length < 2 ^ 32 := by
  have := toy.small
  have p := (public_parts (fun j => ((isRecord toy fresh).1 j).1) rfl).1.trans_le (publicLen_le hρ)
  have c : ((parties (G (fns ρ) (caps toy))).flatMap fun j => certBytes ((record toy fresh).certifications j)).length ≤ 5 * 8000 := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 8000 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have := held_le (φ := fns ρ) (κ := caps toy) hρ j
    simp only [certBytes, boxBytes, List.length_append, box_length, length_B, Estimates.Repair.secretLength]; omega
  rw [← Rust.bytes_length, h, recordBytes, headBytes]
  simp only [List.length_append, le_length, params_length, length_B, show (description toy).name.length = 0 from rfl]; omega
theorem runs_at (h : Refines) {ρ : Estimates.Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ Estimates.rows) : Runs ρ := by
  let X := strict (Tie.Witness.outside (fns ρ) (oracles toy))
  have hX : Computes (fns ρ) (oracles toy) := strict_computes (Tie.Witness.outside_computes ..)
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (by
    have := toy.small
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, K, R, hK, Y, Sg, Co⟩ := (h _ ρ hρ _ _ hX).2.2.2 _ d (names toy) hd
  obtain ⟨fresh, data, mk, hdata⟩ := made toy hρ hK Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (hK.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := gives (hy _ rec') (checks toy fresh)
  have (j : Fin ρ.n) : ∃ x s, session.Signer.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      Quiet toy s ∧ K.signer x (group toy fresh) s ∧ K.seeded x (seedOf j) := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (hK.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy fresh hρ j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx⟩ := gives h hs
    exact ⟨x, s, e, hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have named : dig y.gid = (group toy fresh).gid := (spec_ok (p := fun a => dig a = _) y.gid).1 (hK.shows y _ hy').2.1
  refine ⟨hρ, X, _, _, _, _, d, hX, strict_lengths _, fun _ _ _ _ _ _ => rfl, names toy, hd, _, data, y, x, mk, ey, ex,
    all_sign toy hρ (Co y _ hy') (fun j => Sg _ _ _ (hx j).1) hi hs named, fun q s' => ?_⟩
  obtain ⟨z, a', h₁, h₂, h₃, h₄⟩ := repaired (strict_lengths _) toy hρ hK hdata (record_short toy fresh hρ hdata) hi hx q s'
  have up {P : Fin ρ.n → session.Signer → Held (G (fns ρ) (caps toy)) → Prop} (a : ∀ j, P j (x j) (s j)) (b : P q z a') (j) :
      P j (Function.update x q z j) (Function.update s q a' j) := by
    by_cases c : j = q
    · subst c; simpa using b
    · simpa [c] using a j
  exact ⟨z, h₁, all_sign toy hρ (Co y _ hy') (s := Function.update s q a') (up (P := fun _ x s => Signs _ R x _ s) (fun j => Sg _ _ _ (hx j).1) (Sg _ _ _ h₂))
    (up (P := fun j _ s => s.i = j) hi h₃) (up (P := fun _ _ s => Quiet toy s) hs h₄) named⟩
/-- The runs: suite 11 at 2 of 3, and suite 7 at 3 of 5 and at 4 of 5. -/
def Whole : Prop := Runs rowStock ∧ Runs rowPairs ∧ Runs rowOwn
theorem whole (h : Refines) : Whole := ⟨runs_at h toyStock (List.mem_append_right _ (.head _)),
  runs_at h toyPairs (List.mem_append_left _ (.head _)), runs_at h toyOwn (List.mem_append_left _ (.tail _ (.head _)))⟩
end Rime.Tie.Seeded.Witness
