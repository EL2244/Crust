import Refine.Rime87.Witness
import Refine.Rime87.Witness.Run
import Refine.Rime87.Proof.Params
import Refine.Rime87.Proof.SessionBytes
/-! # Whole honest runs on the translated code, from key generation to a signature -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Masked Finset
open Common hiding fixed
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
variable [Form]
set_option linter.unusedSectionVars false

/-! ## The runs. Each message passes as it was sent, and each call returns its value. -/
abbrev Text := alloc.vec.Vec U8
section
variable [rime.Ext] {n : ℕ} {σ : Type}
/-- The coordinator's call on the messages m gives the replies q and the state t. -/
def Step (call : Slice Text → Result (Res (alloc.vec.Vec Text) × σ)) (m q : Fin n → Text) (t : σ) : Prop :=
  ∃ v w, v.val = .ofFn m ∧ call v = ok (.Ok w, t) ∧ w.val = .ofFn q
/-- The coordinator's call on the messages m gives a signature. -/
def Signed (call : Slice Text → Result (Res (Option Text) × σ)) (m : Fin n → Text) : Prop :=
  ∃ v sig t, v.val = .ofFn m ∧ call v = ok (.Ok (some sig), t)
/-- One round of key generation. -/
def Round (y y' : keygen.Relay) (m : Fin n → Text) (a : Fin n → keygen.KeyGen) (next : Fin n → keygen.Next) : Prop :=
  ∃ q, Step (keygen.Relay.round y) m q y' ∧ ∀ j, keygen.KeyGen.reply (a j) (q j).deref = ok (.Ok (next j))
/-- Key generation on the description d, by the parties with the seeds s, ends with the recovery data. -/
def Made (d : Slice U8) (s : Fin n → Array U8 32#usize) (data : Text) : Prop := ∃ f a₁ a₂ a₃ a₄ m₁ m₂ m₃ m₄ c y₀ y₁ y₂ y₃ y₄ v,
  (∀ j, keygen.KeyGen.start (s j) d f = ok (.Ok (a₁ j, m₁ j))) ∧ keygen.Relay.new d = ok (.Ok y₀) ∧
  Round y₀ y₁ m₁ a₁ (fun j => .Round (a₂ j) (m₂ j)) ∧ Round y₁ y₂ m₂ a₂ (fun j => .Round (a₃ j) (m₃ j)) ∧
  Round y₂ y₃ m₃ a₃ (fun j => .Round (a₄ j) (m₄ j)) ∧ Round y₃ y₄ m₄ a₄ (fun j => .Certified (c j)) ∧
  v.val = .ofFn c ∧ keygen.Relay.finish y₄ v = ok (.Ok data)
variable (y : group.Group) (x : Fin n → session.Signer)
/-- From the accept bits b to a signature. -/
def Responds (z : Fin n → session.Flagged) (t : coordinator.Session) (b : Fin n → Text) : Prop := ∃ v w u t' a,
  v.val = .ofFn b ∧ coordinator.Session.flagged t y v = ok (.Ok (some w), t') ∧ w.val = .ofFn u ∧
  (∀ j, session.Signer.respond_to (x j) (z j) (u j).deref = ok (.Ok (a j))) ∧ Signed (coordinator.Session.responded t' y) a
/-- From the Reveal values e to a signature, by the steps of the mode. -/
def Ends (z : Fin n → session.Revealed) (t : coordinator.Session) (e : Fin n → Text) : Prop := match Form.mode with
  | .plain => ∃ g t' a, Step (coordinator.Session.revealed t y) e g t' ∧ (∀ j, session.Signer.sign (x j) (z j) (g j).deref = ok (.Ok (a j))) ∧
      Signed (coordinator.Session.signed t' y) a
  | .flags => ∃ g t' c b, Step (coordinator.Session.revealed t y) e g t' ∧
      (∀ j, session.Signer.flag (x j) (z j) (g j).deref = ok (.Ok (c j, b j))) ∧ Responds y x c t' b
  | .wanted => ∃ i near v, ∃ (g a : Fin n → Text) (c : Fin n → _), ∃ t' w t'', v.val = .ofFn e ∧ coordinator.Session.revealed_first t y v near = ok (.Ok (g i), t') ∧
      (∀ j, wanted.Signer.sign_wanted (x j) (z j) (g j).deref = ok (.Ok (a j, c j))) ∧
      coordinator.Session.follow t' y (a i).deref (c i) = ok (.Ok (some w), t'') ∧ w.val = ((List.finRange n).filter (· ≠ i)).map g ∧
      Signed (coordinator.Session.signed t'' y) a
/-- Each party reads its request r, reveals on the values approved under the key of y, and takes the steps of the mode. -/
def Usual (k : Fin n → session.Committed) (t : coordinator.Session) (r : Fin n → Text) (S : U16) (ctx msg : Slice U8) : Prop :=
  ∃ (p : Fin n → _) (z : Fin n → _) (e : Fin n → _), (∀ j, session.Signer.read_reveal (x j) (k j) (r j).deref = ok (.Ok (p j)) ∧
    session.Signer.reveal (x j) (p j) y.gid S ctx msg = ok (.Ok (z j, e j))) ∧ Ends y x z t e
/-- The order for two signers: i reveals first, and the peer j answers Reveal and Sign at once. -/
def Paired (k : Fin n → session.Committed) (t : coordinator.Session) (r : Fin n → Text) (S : U16) (ctx msg : Slice U8) : Prop :=
  ∃ i j own peer p z, ∃ e g m : Fin n → Text, ∃ b q o t' reply, i ≠ j ∧
  session.Signer.read_reveal (x i) (k i) (r i).deref = ok (.Ok p) ∧ session.Signer.reveal (x i) p y.gid S ctx msg = ok (.Ok (z, e i)) ∧
  pair.Session.pair_request t y own (r j).deref (e i).deref = ok (.Ok b) ∧ pair.Signer.read_pair (x j) (k j) b.deref = ok (.Ok (q, o)) ∧
  pair.Session.split_reply t peer reply.deref = ok (.Ok (e j, m j)) ∧ Step (coordinator.Session.revealed t y) e g t' ∧
  if Form.mode = .flags then ∃ c : Fin n → _, pair.Signer.reveal_and_flag (x j) q y.gid S ctx msg o.deref = ok (.Ok (c j, reply)) ∧
    session.Signer.flag (x i) z (g i).deref = ok (.Ok (c i, m i)) ∧ Responds y x c t' m
  else pair.Signer.reveal_and_sign (x j) q y.gid S ctx msg o.deref = ok (.Ok reply) ∧ session.Signer.sign (x i) z (g i).deref = ok (.Ok (m i)) ∧
    Signed (coordinator.Session.signed t' y) m
/-- Offer, Commit and the Reveal requests, after which P holds. -/
def Opens (P : (Fin n → session.Committed) → coordinator.Session → (Fin n → Text) → U16 → Slice U8 → Slice U8 → Prop) : Prop :=
  ∃ f S salts ctx msg, ∃ (o o' : Fin n → _) (k : Fin n → _), ∃ m v t₀ w q c h t₁ w' t₂ r,
  (∀ j, session.Signer.offer (x j) f = ok (o j, m j)) ∧ v.val = .ofFn m ∧ coordinator.Session.begin y S v salts = ok (.Ok (t₀, w)) ∧
  w.val = .ofFn q ∧ (∀ j, session.Signer.commit (x j) (o j) (q j).deref f = ok (.Ok (k j, o' j, c j))) ∧
  Step (coordinator.Session.committed t₀ y) c h t₁ ∧ coordinator.Session.reveal t₁ ctx msg = ok (.Ok w', t₂) ∧ w'.val = .ofFn r ∧
  P k t₂ r S ctx msg
end
/-- At the row ρ, and at functions and a description that meet the premises of the claims, all parties make a key and recover
their shares, each signer set signs, and two signers also do so in their own order. -/
def Signs (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (X : rime.Ext) (φ : Fns) (κ : Caps ρ.n) (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8),
  Computes φ O ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧ ∃ (s : Fin ρ.n → _) (data : Text) (y : group.Group) (x : Fin ρ.n → _),
    Made d s data ∧ group.group d data.deref = ok (.Ok y) ∧ (∀ j, session.Signer.recover (s j) d data.deref = ok (.Ok (x j))) ∧
      ∀ S : SignerSet (G φ κ), ∃ m : Fin ρ.t → Fin ρ.n, listOf S.1 = .ofFn m ∧
        Opens y (x ∘ m) (Usual y (x ∘ m)) ∧ (ρ.t = 2 → Opens y (x ∘ m) (Paired y (x ∘ m)))

/-! ## Lists of messages -/
theorem slice_of {n : ℕ} {α : Type} (h : n ≤ 8) (m : Fin n → α) : ∃ v : Slice α, v.val = .ofFn m ∧ v.length = n :=
  ⟨.from (.ofFn m) (by simp; scalar_tac), Slice.from_val .., by simp [Slice.length]⟩
theorem entry_of {n : ℕ} (m : Fin n → Text) (j : Fin n) : entry (.ofFn m) (List.finRange n) j = bytes (m j).val := by
  simp [entry, owned, List.getD_eq_getElem?_getD]
theorem texts_of {n : ℕ} {v : List Text} {f : Fin n → Bytes} (h : owned v = (List.finRange n).map f) :
    ∃ q, v = .ofFn q ∧ ∀ j, bytes (q j).val = f j := by
  have l : v.length = n := by simpa [owned] using congrArg List.length h
  subst l
  exact ⟨v.get, (List.ofFn_get v).symm, fun j => by simpa [owned] using congrArg (·[j.val]?) h⟩
section
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (S : SignerSet (G φ κ))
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
theorem few (h : ρ.n ≤ 8) : ρ.t ≤ 8 := S.2.symm.le.trans ((card_le_univ _).trans (by simpa using h))
end

/-! ## Key generation -/
section
variable [rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p d} {R : Links φ κ} (K : Keys O p d R) (Y : Relays O p d R)
include K Y
theorem round_step (small : ρ.n ≤ 8) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {out : Fin ρ.n → _}
    (ho : ∀ j, run O () (Model.round tests p (s j) j (a' j) (h.reply j)) = some (out j)) :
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
  have := fun j => spec_imp_exists (K.reply j (s j) (a j) (a' j) (q j).deref (ha j))
  choose r er hr using this
  have := fun j => gives ((hr j).2 (h.reply j) ⟨hf j, by rw [deref_val, hq]⟩) (ho j)
  choose next en hn using this
  exact ⟨y', next, ⟨q, ⟨v, w, hv, e, eq⟩, fun j => en j ▸ er j⟩, hy', hn⟩
theorem round_on (small : ρ.n ≤ 8) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {e : Fin ρ.n → _} {b' : Fin ρ.n → _}
    (ho : ∀ j, run O () (Model.round tests p (s j) j (a' j) (h.reply j)) = some (e j, some (b' j))) :
    ∃ y', ∃ (b : Fin ρ.n → _) (c : Fin ρ.n → Text), Round y y' m a (fun j => .Round (b j) (c j)) ∧ R.relay y' t' ∧ (∀ j, bytes (c j).val = messageBytes (e j)) ∧
      ∀ j, R.run j (s j) (b j) (b' j) := by
  obtain ⟨y', next, h₁, h₂, h₃⟩ := round_step K Y small h hy ha hm hc hf ho
  have (j : Fin ρ.n) : ∃ b c, next j = .Round b c ∧ bytes c.val = messageBytes (e j) ∧ R.run j (s j) b (b' j) := by
    have := h₃ j; revert this; cases next j
    exacts [fun h => ⟨_, _, rfl, h⟩, False.elim]
  choose b c en hc hb using this
  exact ⟨y', b, c, funext en ▸ h₁, h₂, hc, hb⟩
end
theorem made [rime.Ext] {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) {d R} (K : Keys (oracles toy) (description toy) d R)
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
  obtain ⟨y₁, a₂, m₂, s₁, hy₁, hm₂, ha₂⟩ := round_on K Y toy.small (m := fun j => (z j).2) (.one (e₁ toy 0)) hy₀ (fun j => (h₀ j).2)
    (fun j => ⟨shaped₁ toy 0 j, (h₀ j).1.symm⟩) (by rw [Board.close, blame₁]; rfl) (fun _ => ⟨rfl, shaped₁ toy 0⟩) (step₁ toy 0)
  obtain ⟨y₂, a₃, m₃, s₂, hy₂, hm₃, ha₃⟩ := round_on K Y toy.small (.two fun j => (e₂ toy 0 j, 0)) hy₁ ha₂ (fun j => (hm₂ j).symm)
    (by rw [Board.close]; erw [blame₂]; rfl) (fun _ => rfl) (step₂ toy 0)
  obtain ⟨y₃, a₄, m₄, s₃, hy₃, hm₄, ha₄⟩ := round_on K Y toy.small (.three (e₃ toy 0) (parcel toy 0)) hy₂ ha₃
    (fun j => ⟨shaped₃ toy 0 j, fun l _ => parcel_length toy 0 j l, (hm₃ j).symm⟩) rfl (fits₃ toy 0) (step₃ toy 0)
  obtain ⟨y₄, next, s₄, hy₄, hn⟩ := round_step K Y toy.small (t' := .five (vw₄ toy 0) (publics toy 0)) (.four (e₄ toy 0)) hy₃ ha₄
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
variable [rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {R : Links φ κ} {x g a} (Sg : ∀ st, Tie.Signs O R x g a st)
include Sg
theorem commit_step {o hd} (ho : R.offer g a o hd) (q : alloc.vec.Vec U8) (salt : Key) (hq : bytes q.val = hd.bytes ++ salt.bytes) (f)
    (n : ∀ k, ((valuesAt O g a hd salt).nonce k).isSome) :
    ∃ k o' c, session.Signer.commit x o q.deref f = ok (.Ok (k, o', c)) ∧ R.committed g a k hd (valuesAt O g a hd salt) ∧
      bytes c.val = commitBytes ((valuesAt O g a hd salt).commit, paddedAt g (valuesAt O g a hd salt),
        hs O (.handle (seed f))) := by
  let st : Model.Store ρ (φ.world87 κ) := ⟨fun _ => true, fun _ => none, fun _ => none⟩
  obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg st).commit o hd q.deref f ho rfl)
  have h := h hd salt (by rw [deref_val, hq])
  have c := session_commit O g a st (seed f) hd salt rfl
  dsimp only at c
  rw [if_pos n] at c
  rw [if_neg (not_not.2 rfl)] at h
  obtain ⟨⟨k, o', m⟩, rfl, h1, -, v, hv, h2⟩ := gives h c.1
  obtain rfl : _ = v := Option.some.inj (c.2.symm.trans hv)
  exact ⟨k, o', m, e, h2, h1⟩
theorem reveal_step {k hd v cms sum} {S : SignerSet (G φ κ)} (mem : a.i ∈ S.1) {n : U16} (named : n.val = setNo S.1) (hk : R.committed g a k hd v) (own : cms a.i = v.commit) (r : alloc.vec.Vec U8)
    (hr : bytes r.val = revealBytes hd S cms sum [] []) {nil : Slice U8} (hn : bytes nil.val = []) {w} (hw : dig w = g.gid) :
    ∃ q z e, session.Signer.read_reveal x k r.deref = ok (.Ok q) ∧ session.Signer.reveal x q w n nil nil = ok (.Ok (z, e)) ∧
      bytes e.val = v.sd.bytes ∧ R.revealed g a z hd (v, sessionAt O g S cms sum [] []) := by
  let st : Model.Store ρ (φ.world87 κ) := ⟨fun _ => true, fun _ => some v, fun _ => none⟩
  obtain ⟨r', e₁, -, h₁⟩ := spec_imp_exists ((Sg st).read k hd v r.deref hk)
  have h₁ := h₁ hd S cms sum [] [] ⟨mem, by decide, by rw [deref_val, hr]⟩
  rw [if_neg (not_not.2 rfl), if_neg (not_not.2 own)] at h₁
  obtain ⟨q, rfl, hq⟩ := h₁
  obtain ⟨r', e₂, h₂⟩ := spec_imp_exists ((Sg st).reveal q v hd S cms sum [] [] w n nil nil hq rfl)
  rw [if_neg (not_not.2 ⟨hw, named, hn, hn⟩)] at h₂
  have c := session_reveal O g a () st hd S cms sum [] [] v rfl (mem) (by decide) own
  obtain ⟨sd, h3, z, hz, ⟨y, m⟩, rfl, h4, hy⟩ := h₂
  obtain rfl : _ = z := Option.some.inj (c.2.symm.trans hz)
  obtain rfl : _ = sd := Option.some.inj (c.1.symm.trans h3)
  exact ⟨q, y, m, e₁, e₂, h4, hy⟩
omit Sg in
theorem on_sign {α : Type} {r : Res α} {P hd v c sd z} (hz : signAt O g a c v sd = some z)
    (e : OnSign O g a ⟨fun _ => true, fun _ => none, fun _ => some (v, c)⟩ hd c (signBytes hd c.S sd) r P) : Gives r (P sd · z) := by
  have := e.2 hd sd rfl
  rw [if_neg (not_not.2 rfl)] at this
  exact gives this ((session_sign O g a () _ _ hd v sd rfl).trans hz)
end
section
variable [rime.Ext] {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) {fresh : Key} {R : Links (fns ρ) (caps toy)} {y}
  (Co : Coordinates (oracles toy) R y (group toy fresh)) {x : Fin ρ.n → _} {s : Fin ρ.n → Held (G (fns ρ) (caps toy))}
  (Sg : ∀ j st, Tie.Signs (oracles toy) R (x j) (group toy fresh) (s j) st) (hi : ∀ j, (s j).i = j) (hz : ∀ j S, shareOf (s j).E (s j).i S = 0)
/-- The number of the party j, as the code holds it. -/
def no (j : Fin ρ.n) : U16 := ⟨.ofNatLT (j.val + 1) (by have := j.isLt.trans_le toy.small; show _ < 2 ^ 16; omega)⟩
variable (S : SignerSet (G (fns ρ) (caps toy)))
/-- The response of party j. -/
abbrev resp (j : Fin ρ.n) : Vec 7 Fq := (modq fun _ => a) + spread S.1 j
/-- The coordinator's desk after its Reveal requests, for the handles hd and the values u of the parties. -/
def desk (g : Group (G (fns ρ) (caps toy))) (hd : Fin ρ.n → Dig) (u : Fin ρ.n → Values ρ) : Desk (fns ρ) (caps toy) :=
  ⟨2, S, hd, fun j => (u j).commit, fun j => paddedAt g (u j), [], [], 0, 0, 0, fun _ => true, 0, 0⟩
/-- What the run knows of the values of the parties. -/
def Drawn (g : Group (G (fns ρ) (caps toy))) (u : Fin ρ.n → Values ρ) : Prop := (∀ j k, (u j).nonce k = some (fun _ => a, fun _ => b)) ∧
  ∀ j, hs (oracles toy) (.commit g.gid j (u j).sd) = ((u j).commit, (u j).pad)
include Co Sg hi in
theorem opens_of {P} (h : ∀ k t r n nil hd u, Drawn toy (group toy fresh) u →
    (∀ j, R.committed (group toy fresh) (s (mem S j)) (k j) (hd (mem S j)) (u (mem S j))) →
    R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u) → n.val = setNo S.1 → bytes nil.val = [] →
    (∀ j, bytes (r j).val = revealBytes (hd (mem S j)) S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt (group toy fresh) (u j)) [] []) →
    P k t r n nil nil) : Opens y (x ∘ mem S) P := by
  let f := Array.repeat 48#usize 0#u8
  have small := few S toy.small
  have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => none⟩).offer f)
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
  simp only [show ∀ j, valuesAt (oracles toy) (group toy fresh) (s j) (hd j) 0 = u j from congrFun hu] at hk hc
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
    h k t₂ r _ nil hd u dr hk ht₂ rfl hn hr⟩
variable {hd : Fin ρ.n → Dig} {u : Fin ρ.n → Values ρ} (dr : Drawn toy (group toy fresh) u)
/-- The session that the parties name. -/
abbrev named (g : Group (G (fns ρ) (caps toy))) (u : Fin ρ.n → Values ρ) :=
  sessionAt (oracles toy) g S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt g (u j)) [] []
include dr hi hz hρ in
theorem sign_all (j) {sd} (e : ∀ k, sd (mem S k) = (u (mem S k)).sd) :
    signAt (oracles toy) (group toy fresh) (s j) (named toy S (group toy fresh) u) (u j) sd = some fun _ => some (resp toy S j) := by
  have op (l) : (opensAt (oracles toy) (group toy fresh) (named toy S (group toy fresh) u) sd l).1 = (u l).commit := by
    unfold opensAt; split
    · rename_i hl; rw [onto S (P := fun j => sd j = (u j).sd) e l hl, dr.2]
    · rfl
  have pk (pad k) := Option.isSome_iff_exists.1 (show (picksAt (oracles toy) (group toy fresh) (named toy S (group toy fresh) u) pad k).isSome from
    picked toy _ _ _)
  have K := (masked_facts ρ hρ).2.1
  rw [signAt, if_pos ⟨op, ⟨0, by omega⟩, picked toy _ _ _⟩]
  refine congrArg some (funext fun k => ?_)
  obtain ⟨p, hp⟩ := pk (∑ l, (opensAt (oracles toy) (group toy fresh) (named toy S (group toy fresh) u) sd l).2) k
  rw [answersAt, hp, Option.bind_some, answered toy (hz j), dr.1, Option.getD_some, hi]; rfl
/-- The desk after the Reveal values. -/
def deskAt (g : Group (G (fns ρ) (caps toy))) (hd : Fin ρ.n → Dig) (u : Fin ρ.n → Values ρ) (sd : Fin ρ.n → Seed := 0) (near : ℕ := 0) :
    Desk (fns ρ) (caps toy) := { desk toy S g hd u with stage := 3, pad := ∑ j ∈ S.1, (u j).pad, made := ρ.K, sd := sd, near := near }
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
theorem revealed_step (md : Form.mode ≠ .wanted) {t} (ht : R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u)) {e : Fin ρ.t → Text}
    (he : ∀ j, bytes (e j).val = (u (mem S j)).sd.bytes) : ∃ g t', Step (coordinator.Session.revealed t y) e g t' ∧
      (∀ j, bytes (g j).val = signBytes (hd (mem S j)) S fun l => (u l).sd) ∧ R.desk (group toy fresh) t' (deskAt toy S (group toy fresh) hd u) := by
  have K := (masked_facts ρ hρ).2.1
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of (few S toy.small) e
  obtain ⟨⟨r, t'⟩, e₄, h₄⟩ := spec_imp_exists (Co.revealed t _ v₃ ht)
  obtain ⟨o₁, o₂, o₃⟩ := opened_all toy S dr he hv₃
  simp only [AtStage, uncurry', desk, o₃, desk_picked, filter_true, card_univ, Fintype.card_fin] at h₄
  rw [if_neg md, if_neg (by simp [l₃]), none_named S fun j c => c (o₂ j), Option.elim_none,
    if_neg fun c => Option.isSome_iff_ne_none.1 (desk_picked toy _ _ ⟨0, by omega⟩) (c _)] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, ht'⟩ := h₄
  obtain ⟨g, eg, hg⟩ := texts_mem S hw₄
  exact ⟨g, t', ⟨v₃, w₄, hv₃, e₄, eg⟩, fun j => (hg j).trans (sign_same S (sd' := fun l => (u l).sd) _ o₁), ht'⟩
include dr in
theorem desk_opened (k) : (deskAt toy S (group toy fresh) hd u).opened k = fun _ => (w : Fq) := opens toy (matrix_zero toy _) S u dr.1 k
include Co dr hρ in
theorem signed_step (md : Form.mode ≠ .flags) {t sd near} (ht : R.desk (group toy fresh) t (deskAt toy S (group toy fresh) hd u sd near)) {m : Fin ρ.t → Text}
    (hm : ∀ j, bytes (m j).val = answerBytes fun _ : Fin ρ.K => some (resp toy S (mem S j))) : Signed (coordinator.Session.signed t y) m := by
  have K := (masked_facts ρ hρ).2.1
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of (few S toy.small) m
  obtain ⟨⟨r, t'⟩, e₅, h₅⟩ := spec_imp_exists (Co.signed t _ v₄ ht)
  simp only [AtStage, uncurry', show (deskAt toy S (group toy fresh) hd u sd near).S = S from rfl, hv₄] at h₅
  rw [if_neg md, if_neg (by simp [l₄, deskAt]),
    none_named S fun j c => c ⟨_, (entry_mem ..).trans (hm j), fun k _ => ⟨rfl, desk_picked ..⟩⟩] at h₅
  obtain ⟨⟨out, rfl, ho⟩, -⟩ := h₅ (fun j _ => some (resp toy S j)) (onto S fun j => (entry_mem ..).trans (hm j))
  have : (out.map (bytes ·.val)).isSome := by rw [ho]; exact signs toy hρ _ rfl ⟨0, by omega⟩ (desk_opened toy S (hd := hd) dr _) _ fun _ => rfl
  obtain ⟨sig, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
  exact ⟨v₄, sig, t', hv₄, e₅⟩
include Co Sg dr hρ in
theorem responds_step (md : Form.mode = .flags) {t} (ht : R.desk (group toy fresh) t (deskAt toy S (group toy fresh) hd u)) {c : Fin ρ.t → _}
    (hc : ∀ j, R.flagged (group toy fresh) (s (mem S j)) (c j) (hd (mem S j)) fun _ => some (resp toy S (mem S j))) {m : Fin ρ.t → Text}
    (hm : ∀ j, bytes (m j).val = flagBytes fun _ : Fin ρ.K => true) : Responds y (x ∘ mem S) c t m := by
  have K := (masked_facts ρ hρ).2.1
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of (few S toy.small) m
  obtain ⟨⟨r, t'⟩, e₅, h₅⟩ := spec_imp_exists (Co.flagged t _ v₄ ht)
  simp only [AtStage, uncurry', show (deskAt toy S (group toy fresh) hd u).S = S from rfl, hv₄] at h₅
  rw [if_neg (not_not.2 md), if_neg (by simp [l₄, deskAt]),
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
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => none⟩).respond (c j) _ _ (q j).deref (hc j))
    have h := h (hd (mem S j)) want (by rw [deref_val, hq]; rfl)
    rw [if_neg (by simpa using four)] at h
    obtain ⟨m, rfl, hm⟩ := h
    exact ⟨m, e, hm⟩
  choose z ez hz using this
  obtain ⟨v₆, hv₆, l₆⟩ := slice_of (few S toy.small) z
  obtain ⟨⟨r, t''⟩, e₆, h₆⟩ := spec_imp_exists (Co.responded t' _ v₆ ht')
  have is (z : Vec 7 Fq) (k) : (cut want (fun _ => some z) k).isSome = want k := by unfold cut; cases want k <;> rfl
  simp only [AtStage, uncurry', show (deskAt toy S (group toy fresh) hd u).S = S from rfl, hv₆] at h₆
  rw [if_neg (by simp [l₆]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (hz j), is _⟩] at h₆
  obtain ⟨⟨out, rfl, ho⟩, -⟩ := h₆ (fun j => cut want fun _ => some (resp toy S j)) (onto S fun j => ⟨(entry_mem ..).trans (hz j), is _⟩)
  have : (out.map (bytes ·.val)).isSome := by
    rw [ho]; exact signs toy hρ _ rfl ⟨0, by omega⟩ (desk_opened toy S (hd := hd) dr _) _ fun _ => if_pos (by rw [low]; rfl)
  obtain ⟨sig, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
  exact ⟨v₄, w₅, q, t', z, hv₄, e₅, eq, ez, v₆, sig, t'', hv₆, e₆⟩
theorem mu_same (g) (d : Desk (fns ρ) (caps toy)) : muAt (oracles toy) g d.ctx d.msg = d.mu (oracles toy) g := by
  simp only [muAt, Desk.mu, digest, value_bind, value_pure, value_hf]
attribute [local irreducible] muAt Desk.mu members
include Sg hi hz dr hρ in
theorem ask_step (m : Form.mode = .wanted) {z : Fin ρ.t → _}
    (hv : ∀ j, R.revealed (group toy fresh) (s (mem S j)) (z j) (hd (mem S j)) (u (mem S j), named toy S (group toy fresh) u)) (j) (g : Text)
    (hg : bytes g.val = signBytes (hd (mem S j)) S (fun l => (u l).sd) ++ flagBytes fun _ : Fin ρ.K => true) :
      ∃ o, wanted.Signer.sign_wanted (x (mem S j)) (z j) g.deref = ok (.Ok o) ∧
        bytes o.1.val = answerBytes (fun _ : Fin ρ.K => some (resp toy S (mem S j))) ∧
        IsPicked (oracles toy) (group toy fresh) o.2 (named toy S (group toy fresh) u) (∑ l ∈ S.1, (u l).pad) fun _ => true := by
  obtain ⟨_, eo, h⟩ := spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).wants (z j) _ _ g.deref (hv j) rfl)
  rw [if_neg (not_not.2 m)] at h
  obtain ⟨o, rfl, h₁, h₂⟩ := on_sign (sign_all toy hρ hi hz S dr _ fun _ => rfl) (h.2 _ (fun _ => true) (by rw [deref_val, hg]; rfl))
  exact ⟨o, eo, h₁, by simp only [dr.2] at h₂; exact h₂⟩
include Co Sg hi hz dr hρ in
theorem wanted_step (m : Form.mode = .wanted) {t} (ht : R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u)) {z : Fin ρ.t → _}
    (hv : ∀ j, R.revealed (group toy fresh) (s (mem S j)) (z j) (hd (mem S j)) (u (mem S j), named toy S (group toy fresh) u)) {e : Fin ρ.t → Text}
    (he' : ∀ j, bytes (e j).val = (u (mem S j)).sd.bytes) : Ends y (x ∘ mem S) z t e := by
  unfold Ends; rw [m]; dsimp only
  have K := (masked_facts ρ hρ).2.1
  let i : Fin ρ.t := ⟨0, by have := (masked_sizes hρ).1; omega⟩
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of (few S toy.small) e
  obtain ⟨⟨_, t'⟩, e₄, h₄⟩ := spec_imp_exists (Co.first t _ v₃ (no toy (mem S i)) ht)
  obtain ⟨o₁, o₂, o₃⟩ := opened_all toy S dr he' hv₃
  simp only [AtStage, uncurry', desk, o₃] at h₄
  rw [if_neg (by rintro (c | c); exacts [c m, c _ (mem_mem S i) rfl]), if_neg (by simp [l₃]), none_named S fun j c => c (o₂ j)] at h₄
  obtain ⟨⟨g₀, rfl, hg₀⟩, ht'⟩ := h₄ (mem S i) rfl
  rw [sign_same S (sd' := fun l => (u l).sd) _ o₁] at hg₀
  have ask := ask_step toy hρ Sg hi hz S dr m hv
  obtain ⟨o₀, eo₀, ha₀, hp₀⟩ := ask i g₀ hg₀
  obtain ⟨⟨_, t''⟩, e₅, h₅⟩ := spec_imp_exists (Co.follow t' _ o₀.1.deref o₀.2 _ _ _ ht' fun _ => hp₀)
  simp only [uncurry'] at h₅
  rw [if_neg (by rintro (c | c); exacts [c rfl, c hp₀.1])] at h₅
  replace h₅ := h₅.right
  replace h₅ := h₅ (fun _ => true) (responsesBytes fun _ : Fin ρ.K => some (resp toy S (mem S i))) (by
    rw [deref_val, ha₀, answerBytes, responsesBytes]; simp only [Option.isSome_some])
  have cu {α : Type} (f : Fin ρ.K → Option α) : cut (fun _ => true) f = f := rfl
  rw [if_pos ⟨by rw [← mu_same]; rfl, rfl, rfl, fun k _ => by rw [cu]; exact desk_picked toy _ _ k⟩, if_neg fun c => c ⟨0, by omega⟩ rfl, if_neg fun c => c ⟨0, by omega⟩ rfl] at h₅
  simp only [cu, desk_picked, filter_true, card_univ, Fintype.card_fin] at h₅
  obtain ⟨⟨out, rfl, ho⟩, ht''⟩ := h₅
  obtain ⟨w₅, rfl, ho'⟩ := Option.map_eq_some_iff.1 ho
  have fl : (listOf S.1).filter (fun j => decide (j.val + 1 ≠ (no toy (mem S i)).val)) = ((List.finRange ρ.t).filter (· ≠ i)).map (mem S) := by
    rw [list_mem, List.ofFn_eq_map, List.filter_map]
    exact congrArg _ (List.filter_congr fun j _ => decide_eq_decide.2 (not_congr
      ⟨fun e => mem_inj S (Fin.ext (Nat.succ.inj e)), fun e => e ▸ rfl⟩))
  rw [fl, List.map_map] at ho'
  generalize hl : (List.finRange ρ.t).filter (· ≠ i) = l at ho'
  have nd : l.Nodup := hl ▸ (List.nodup_finRange _).filter _
  have len : w₅.val.length = l.length := by simpa [owned] using congrArg List.length ho'
  let g (j : Fin ρ.t) : Text := if j = i then g₀ else w₅.val.getD (l.idxOf j) g₀
  have hg (j) : bytes (g j).val = signBytes (hd (mem S j)) S (fun l => (u l).sd) ++ flagBytes fun _ : Fin ρ.K => true := by
    by_cases c : j = i
    · rw [c]; simpa [g] using hg₀
    · have k : l.idxOf j < l.length := List.idxOf_lt_length_of_mem (by simp [← hl, c])
      have := congrArg (·[l.idxOf j]?) ho'
      rw [← sign_same S (sd := fun l => fix 48 (entry v₃.val (listOf S.1) l)) (sd' := fun l => (u l).sd) _ o₁]
      simpa [g, c, owned, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k, List.getElem?_eq_getElem (len ▸ k)] using this
  have := fun j => ask j (g j) (hg j)
  choose o eo ha _ using this
  obtain rfl : o₀ = o i := by have := eo i; rw [show g i = g₀ from if_pos rfl, eo₀] at this; cases Result.ok_injective this; rfl
  refine ⟨i, _, v₃, g, fun j => (o j).1, fun j => (o j).2, t', w₅, t'', hv₃, by rw [e₄]; simp [g], eo, e₅, ?_,
    signed_step toy hρ Co S dr (by simp [m]) ht'' ha⟩
  rw [hl]
  exact List.ext_getElem (by simp [len]) fun k _ hk => by
    have hk : k < l.length := by simpa using hk
    have : l[k] ≠ i := (show ∀ j ∈ l, j ≠ i by simp [← hl]) _ (List.getElem_mem hk)
    simp [g, this, nd.idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hk)]
include Co Sg hi hz hρ in
theorem usual (hy : dig y.gid = (group toy fresh).gid) : Opens y (x ∘ mem S) (Usual y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u dr hk ht hn he hr => by
  have := fun j => reveal_step (Sg (mem S j)) (by rw [hi]; exact mem_mem S j) hn (hk j) (by rw [hi]) (r j) (hr j) he hy
  choose p z e ep ez he' hv using this
  refine ⟨p, z, e, fun j => ⟨ep j, ez j⟩, ?_⟩
  unfold Ends
  cases m : Form.mode <;> dsimp only
  · obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr (by simp [m]) ht he'
    have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).sign (z j) _ _ (g j).deref (hv j) rfl)
    choose o eo ho using this
    have := fun j => on_sign (sign_all toy hρ hi hz S dr (mem S j) fun _ => rfl) (by have := ho j; rwa [if_neg (not_not.2 m), deref_val, hg] at this)
    choose o' e' ho' using this
    exact ⟨g, t', o', sg, fun j => e' j ▸ eo j, signed_step toy hρ Co S dr (by simp [m]) ht' ho'⟩
  · obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr (by simp [m]) ht he'
    have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).flag (z j) _ _ (g j).deref (hv j) rfl)
    choose o eo ho using this
    have := fun j => on_sign (sign_all toy hρ hi hz S dr (mem S j) fun _ => rfl) (by have := ho j; rwa [if_neg (not_not.2 m), deref_val, hg] at this)
    choose o' e' ho' hf using this
    exact ⟨g, t', fun j => (o' j).1, fun j => (o' j).2, sg, fun j => e' j ▸ eo j, responds_step toy hρ Co Sg S dr m ht' hf ho'⟩
  · have := wanted_step toy hρ Co Sg hi hz S dr m ht hv he'
    unfold Ends at this; rwa [m] at this
include Co Sg hi hz hρ in
theorem paired (hy : dig y.gid = (group toy fresh).gid) (two : ρ.t = 2) : Opens y (x ∘ mem S) (Paired y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u dr hk ht hn he hr => by
  have md : Form.mode ≠ .wanted := fun m => by
    obtain ⟨a, -⟩ | ⟨-, -, a⟩ := served_cases hρ
    exacts [absurd (m.symm.trans a) nofun, absurd (a m) (by omega)]
  let i : Fin ρ.t := ⟨0, by omega⟩; let j : Fin ρ.t := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  have each {P : Fin ρ.t → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  obtain ⟨p, z, e, ep, ez, he', hv⟩ := reveal_step (Sg (mem S i)) (by rw [hi]; exact mem_mem S i) hn (hk i) (by rw [hi]) (r i) (hr i) he hy
  have le : e.val.length = 48 := by simpa using congrArg List.length he'
  have K := (masked_facts ρ hρ).1
  have lr : (r j).val.length < 2 ^ 20 := by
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
  let st : Model.Store ρ ((fns ρ).world87 (caps toy)) := ⟨fun _ => true, fun _ => some (u (mem S j)), fun _ => none⟩
  obtain ⟨_, eq, hq⟩ := spec_imp_exists ((Sg (mem S j) st).readPair (k j) (hd (mem S j)) (u (mem S j)) c.deref (hk j))
  rw [if_neg (by simp [two, Slice.length, deref_val, hc, le]), lc, deref_val, hc, bytes_append, List.take_left, List.drop_left] at hq
  have hq := hq.2 (hd (mem S j)) S _ _ [] [] ⟨by rw [hi]; exact mem_mem S j, by decide, hr j⟩
  rw [if_neg (not_not.2 rfl), if_neg (not_not.2 (by rw [hi]))] at hq
  obtain ⟨⟨q, o⟩, rfl, hq, ho⟩ := hq
  have lo : o.deref.length = 48 := by simpa [Slice.length, deref_val, le] using congrArg List.length ho
  have on {α : Type} {μ r P} (m : Form.mode = μ) (h : OnPair (α := α) (oracles toy) μ (group toy fresh) (s (mem S j)) st (u (mem S j))
      (dig y.gid = (group toy fresh).gid ∧ Approves n nil nil S [] [])
      (.reveal (hd (mem S j)) S (fun l => (u l).commit) (∑ l ∈ S.1, paddedAt (group toy fresh) (u l)) [] []) (hd (mem S j)) o.deref r P) :
      Gives r (P · fun _ => some (resp toy S (mem S j))) := by
    rw [OnPair, if_neg (by rw [lo]; simp [two]), if_neg (by simp [m, Approves, hn, he, hy])] at h
    obtain ⟨z, h₁, h₂⟩ := h
    have c := (session_reveal (oracles toy) (group toy fresh) (s (mem S j)) () st (hd (mem S j)) S (fun l => (u l).commit)
      (∑ l ∈ S.1, paddedAt (group toy fresh) (u l)) [] [] (u (mem S j)) rfl (by rw [hi]; exact mem_mem S j) (by decide) (by rw [hi])).2
    obtain rfl : _ = z := Option.some.inj (c.symm.trans h₁)
    refine gives h₂ ((session_sign _ _ _ () _ _ _ _ _ c).trans (sign_all toy hρ hi hz S dr (mem S j) (each ?_ ?_)))
    · rw [hi, if_neg fun e => ne (mem_inj S e), fixed, deref_val, ho, he', fix_B]
    · rw [hi, if_pos rfl]
  have cut {reply : Text} {rest} (h : bytes reply.val = (u (mem S j)).sd.bytes ++ rest) : ∃ e' m', pair.Session.split_reply t 2#u16 reply.deref = ok (.Ok (e', m')) ∧
      bytes e'.val = (u (mem S j)).sd.bytes ∧ bytes m'.val = rest := by
    obtain ⟨_, es, h₁⟩ := spec_imp_exists (Co.split t _ 2#u16 reply.deref ht)
    rw [if_neg (by have := congrArg List.length h; simp [Slice.length, deref_val] at this ⊢; omega)] at h₁
    obtain ⟨⟨e', m'⟩, rfl, h₂, h₃⟩ := h₁
    exact ⟨e', m', es, by rw [h₂, deref_val, bytes_take, h, List.take_left' (length_B _)], by rw [h₃, deref_val, bytes_drop, h, List.drop_left' (length_B _)]⟩
  by_cases m : Form.mode = .flags
  · obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j) st).flagPair q (u (mem S j)) _ _ _ _ _ _ y.gid n nil nil o.deref hq rfl)
    obtain ⟨⟨c', reply⟩, rfl, h₁, h₂⟩ := on m hf
    obtain ⟨e', m', es, h₃, h₄⟩ := cut h₁
    obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr md ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he') (by simpa using h₃))
    obtain ⟨_, eo, h₅⟩ := spec_imp_exists ((Sg (mem S i) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).flag z (hd (mem S i)) _ (g i).deref hv rfl)
    rw [if_neg (not_not.2 m), deref_val, hg] at h₅
    obtain ⟨⟨c₀, m₀⟩, rfl, h₆, h₇⟩ := on_sign (sign_all toy hρ hi hz S dr (mem S i) fun _ => rfl) h₅
    refine ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb, eq,
      by simpa using es, sg, ?_⟩
    rw [if_pos m]
    exact ⟨Function.update (fun _ => c₀) j c', by simpa using ef, by simpa [ne] using eo, responds_step toy hρ Co Sg S dr m ht'
      (each (by simpa [ne] using h₇) (by simpa using h₂)) (each (by simpa [ne] using h₆) (by simpa using h₄))⟩
  · have pl : Form.mode = .plain := by revert m md; cases Form.mode <;> simp
    obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j) st).signPair q (u (mem S j)) _ _ _ _ _ _ y.gid n nil nil o.deref hq rfl)
    obtain ⟨reply, rfl, h₁⟩ := on pl hf
    obtain ⟨e', m', es, h₃, h₄⟩ := cut h₁
    obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr md ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he') (by simpa using h₃))
    obtain ⟨_, eo, h₅⟩ := spec_imp_exists ((Sg (mem S i) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).sign z (hd (mem S i)) _ (g i).deref hv rfl)
    rw [if_neg (not_not.2 pl), deref_val, hg] at h₅
    obtain ⟨m₀, rfl, h₆⟩ := on_sign (sign_all toy hρ hi hz S dr (mem S i) fun _ => rfl) h₅
    refine ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb, eq,
      by simpa using es, sg, ?_⟩
    rw [if_neg m]
    exact ⟨ef, by simpa [ne] using eo, signed_step toy hρ Co S dr m ht' (each (by simpa [ne] using h₆) (by simpa using h₄))⟩
end
theorem signs_at (h : Refines) {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) : Signs ρ := by
  let X := outside (fns ρ) (oracles toy)
  have hX : Computes (fns ρ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (by
    have := toy.small
    have a : ((attempts ρ).elim [] le16).length ≤ 2 := by rw [attempt_length]; split <;> omega
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, R, K, Y, Sg, Co⟩ := (h _ ρ hρ _ _ hX).2.2.2 _ d (names toy) hd
  obtain ⟨fresh, data, mk, hdata⟩ := made toy hρ K Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := gives (hy _ rec') (checks toy fresh)
  have (j : Fin ρ.n) : ∃ x s, session.Signer.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      (∀ S, shareOf s.E s.i S = 0) ∧ R.signer x (group toy fresh) s := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy fresh hρ j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := gives h hs
    exact ⟨x, s, e, hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have named : dig y.gid = (group toy fresh).gid := (spec_ok y.gid).1 (K.shows y _ hy').2.1
  exact ⟨hρ, X, _, _, _, _, d, hX, names toy, hd, _, data, y, x, mk, ey, ex, fun S => ⟨mem S, list_mem S,
    usual toy hρ (Co y _ hy') (fun j st => Sg _ _ _ st (hx j)) hi hs S named,
    paired toy hρ (Co y _ hy') (fun j st => Sg _ _ _ st (hx j)) hi hs S named⟩⟩
omit [Form] in
abbrev plainFew : Form := { mode := .plain, fewer := true }
omit [Form] in
abbrev flagsFew : Form := { mode := .flags, fewer := true }
omit [Form] in
/-- The runs: suite 3 at 2 of 2 and 2 of 3, suite 6 at 2 of 2 and 4 of 8, suite 4 at 2 of 3, wanted attempts at 3 of 4 and 4 of 8, and
under fewer attempts K = 3 at 2 of 3 in the suites 3 and 4 and at 2 of 2 in suite 6, K = 4 under wanted attempts, and the row's own K. -/
def Runs : Prop := @Signs { mode := .plain } (rowAt 9) ∧ @Signs { mode := .plain } (rowFew 10) ∧ @Signs { mode := .plain } rowGauss ∧ @Signs { mode := .flags } (rowFew 5) ∧
  @Signs { mode := .wanted } rowThree ∧ @Signs { mode := .plain, fewer := true } (rowFew 3) ∧ @Signs { mode := .flags, fewer := true } (rowFew 3) ∧
  @Signs { mode := .wanted, fewer := true } { rowThree with K := 4 } ∧ @Signs plainFew { rowGauss with K := 3 } ∧
  @Signs plainFew (rowAt 9) ∧ @Signs flagsFew (rowFew 5) ∧ @Signs { mode := .plain } rowEight ∧ @Signs { mode := .wanted } rowEight
omit [Form] in
theorem eight (h : ∀ [Form], Refines) : @Signs { mode := .plain } rowEight ∧ @Signs { mode := .wanted } rowEight :=
  have m : rowEight ∈ gaussRows := List.mem_iff_getElem.2 ⟨17, by decide, rfl⟩
  ⟨@signs_at { mode := .plain } (@h { mode := .plain }) _ _ _ _ _ toyEight (List.mem_append_right _ m),
    @signs_at { mode := .wanted } (@h { mode := .wanted }) _ _ _ _ _ toyEight (List.mem_filter.2 ⟨List.mem_append_right _ m, rfl⟩)⟩
omit [Form] in
theorem runs (h : ∀ [Form], Refines) : Runs :=
  ⟨@signs_at { mode := .plain } (@h { mode := .plain }) _ _ _ _ _ (toyAt 9) (List.mem_append_left _ (.head _)),
    @signs_at { mode := .plain } (@h { mode := .plain }) _ _ _ _ _ (toyFew 10) (List.mem_append_left _ (.tail _ (.head _))),
    @signs_at { mode := .plain } (@h { mode := .plain }) _ _ _ _ _ toyGauss (List.mem_append_right _ (.head _)),
    @signs_at { mode := .flags } (@h { mode := .flags }) _ _ _ _ _ (toyFew 5) (.tail _ (.head _)), @signs_at { mode := .wanted } (@h { mode := .wanted }) _ _ _ _ _ toyThree
      (List.mem_filter.2 ⟨List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), rfl⟩),
    @signs_at { mode := .plain, fewer := true } (@h { mode := .plain, fewer := true }) _ _ _ _ _ (toyFew 3) (@lower_served { mode := .plain, fewer := true } (rowFew 10)
      (List.mem_append_left _ (.tail _ (.head _))) 3 (by decide) (by decide) nofun),
    @signs_at { mode := .flags, fewer := true } (@h { mode := .flags, fewer := true }) _ _ _ _ _ (toyFew 3) (@lower_served { mode := .flags, fewer := true } (rowFew 5) (.tail _ (.head _)) 3 (by decide) (by decide) nofun),
    @signs_at { mode := .wanted, fewer := true } (@h { mode := .wanted, fewer := true }) _ _ _ _ _ (toyThreeAt 4) (@lower_served { mode := .wanted, fewer := true } rowThree
      (List.mem_filter.2 ⟨List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), rfl⟩) 4 (by decide) (by decide) nofun),
    @signs_at plainFew (@h plainFew) _ _ _ _ _ (toyGaussAt 3)
      (@lower_served plainFew rowGauss (List.mem_append_right _ (.head _)) 3 (by decide) (by decide) nofun),
    @signs_at plainFew (@h plainFew) _ _ _ _ _ (toyAt 9) (@listed_served plainFew _ (List.mem_append_left _ (.head _))),
    @signs_at flagsFew (@h flagsFew) _ _ _ _ _ (toyFew 5) (@listed_served flagsFew _ (.tail _ (.head _))), eight h⟩
end Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
