import Refine.RimeOpen.Statement
import Refine.Rime.Proof.Host
import Refine.RimeOpen.Witness.Session
import Refine.RimeOpen.Witness.Lines
import Refine.RimeOpen.Proof.Wraps
import Refine.RimeOpen.Proof.JudgeBytes
import Refine.Rime.Witness.Whole
/-! # Whole runs of the open form on the translated code: to a signature, with a silent signer, and with one that cheats -/
noncomputable section
namespace Rime.Tie.OpenTie.Witness
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Finset
open Common hiding fixed
open Rime.Tie.Witness (outside outside_computes some_slice)
open Rime.Tie.Witness.Whole (Text Round Made slice_of entry_of texts_of)
open rime.judge (OpenSession)
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt floorOn

/-! ## The run. Each message passes as it was sent, and each call returns its value. -/
section
variable [rime.Ext] {n : ℕ} (y : group.Group) (x : Fin n → session.Signer)
section
variable (no : Fin n → ℕ) (seat : Fin n → OpenSession → Owes → Prop) (k : Fin n → open.OpenCommitted) (t : OpenSession) (r : Fin n → Text) (S : U16)
  (ctx msg : Slice U8)
/-- Each party reads its request r, and reveals e on the name of the group y and the approved values. -/
def Shows (z : Fin n → open.OpenRevealed) (e : Fin n → Text) : Prop := ∀ j, ∃ p, open.Signer.read_open_reveal (x j) (k j) (r j).deref = ok (.Ok p) ∧
  open.Signer.open_reveal (x j) p y.gid S ctx msg = ok (.Ok (z j, e j)) ∧ seat j t (.reveal (z j) (bytes (e j).val))
/-- All reveal and sign, and the coordinator gives a signature. If instead the party i sends the value lie, the coordinator
convicts it. Here no j is the number of party j, and seat j says where j stands in the session. -/
def Usual (lie : Bytes) : Prop := ∃ z, ∃ e g a : Fin n → Text, ∃ t', Shows y x seat k t r S ctx msg z e ∧ Witness.Whole.Step (OpenSession.revealed t y) e g t' ∧
  (∀ j, open.Signer.open_sign (x j) (z j) (g j).deref = ok (.Ok (a j)) ∧ seat j t' (.sign (bytes (a j).val))) ∧
  Witness.Whole.Signed (OpenSession.signed t' y) a ∧ ∀ i, ∃ (b : Text) (v : Slice Text) (l : U16), bytes b.val = lie ∧
    v.val = .ofFn (Function.update a i b) ∧ l.val = no i ∧ ∃ t'', OpenSession.signed t' y v = ok (.Err (.Party l), t'')
/-- The party i is named silent after the Reveal requests, and any string b stands in its place. The coordinator convicts nobody,
and suspects i. It does the same with no call of silent if b is empty. Here mute i says that the session meets the premise of Fair's clause on silence for i. -/
def Quiet (mute : Fin n → OpenSession → Prop) : Prop := ∃ z e, Shows y x seat k t r S ctx msg z e ∧ ∀ i (b : Text), ∃ (q : U16) (v : Slice Text), ∃ t₁ t₂, q.val = 2 ^ (no i - 1) ∧
  OpenSession.silent t q = ok t₁ ∧ mute i t₁ ∧ (∀ j, seat j t₁ (.reveal (z j) (bytes (e j).val))) ∧ v.val = .ofFn (Function.update e i b) ∧
  OpenSession.revealed t₁ y v = ok (.Err .Nobody, t₂) ∧ OpenSession.suspects t₂ = ok q ∧
  (b.val = [] → ∃ t₃, OpenSession.revealed t y v = ok (.Err .Nobody, t₃) ∧ OpenSession.suspects t₃ = ok q)
/-- The order for two signers: i reveals first, and the peer j answers Reveal and Sign at once. -/
def Paired : Prop := ∃ i j own peer p z, ∃ e g a : Fin n → Text, ∃ b q o t' reply, i ≠ j ∧
  open.Signer.read_open_reveal (x i) (k i) (r i).deref = ok (.Ok p) ∧ open.Signer.open_reveal (x i) p y.gid S ctx msg = ok (.Ok (z, e i)) ∧
  OpenSession.pair_request t y own (r j).deref (e i).deref = ok (.Ok b) ∧
  host.OpenSession.request_pair t y own (r j).deref (e i).deref = ok (.Ok b, t) ∧ open.Signer.read_open_pair (x j) (k j) b.deref = ok (.Ok (q, o)) ∧
  open.Signer.open_reveal_and_sign (x j) q y.gid S ctx msg o.deref = ok (.Ok reply) ∧ OpenSession.split_reply peer reply.deref = ok (.Ok (e j, a j)) ∧
  Witness.Whole.Step (OpenSession.revealed t y) e g t' ∧ open.Signer.open_sign (x i) z (g i).deref = ok (.Ok (a i)) ∧
  Witness.Whole.Signed (OpenSession.signed t' y) a ∧ seat i t (.reveal z (bytes (e i).val)) ∧
  seat j t (.both (bytes (e i).val) (bytes (e j).val) (bytes (a j).val)) ∧ seat i t' (.sign (bytes (a i).val)) ∧ seat j t' (.sign (bytes (a j).val))
end
/-- Offer, Commit and the Reveal requests, after which P holds. -/
def Opens (P : (Fin n → open.OpenCommitted) → OpenSession → (Fin n → Text) → U16 → Slice U8 → Slice U8 → Prop) : Prop :=
  ∃ f S salts ctx msg aud, ∃ (o o' : Fin n → _) (k : Fin n → _), ∃ m v t₀ w q c h t₁ w' t₂ r,
  (∀ j, open.Signer.open_offer (x j) f = ok (.Ok (o j, m j))) ∧ v.val = .ofFn m ∧ OpenSession.begin y S v salts = ok (.Ok (t₀, w)) ∧
  w.val = .ofFn q ∧ (∀ j, open.Signer.open_commit (x j) (o j) (q j).deref f = ok (.Ok (k j, o' j, c j))) ∧
  Witness.Whole.Step (OpenSession.committed t₀ y) c h t₁ ∧ OpenSession.reveal t₁ y ctx msg aud = ok (.Ok w', t₂) ∧ w'.val = .ofFn r ∧ P k t₂ r S ctx msg
end
/-- At functions and a description that meet the premises of the claims, all parties make a key and recover their shares. Each
signer set then signs, has a signer convicted that claims no pick at any attempt, and bears a silent one, and two signers also sign in their own
order. In these runs the signers are seated as Fair asks. -/
def Runs (ℓ : Line) : Prop := ∃ (X : rime.Ext) (φ : Fns) (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8),
  Computes φ O ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧ (∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) ∧
    ∃ (s : Fin ℓ.n → _) (data : Text) (y : group.Group) (x : Fin ℓ.n → _),
      Made d s data ∧ group.group d data.deref = ok (.Ok y) ∧ (∀ j, session.Signer.recover (s j) d data.deref = ok (.Ok (x j))) ∧
        ∀ S : SignerSet (G φ κ), ∃ m : Fin ℓ.t → Fin ℓ.n, listOf S.1 = .ofFn m ∧
          let no (j : Fin ℓ.t) := (m j).val + 1; let seat (j : Fin ℓ.t) := Seated (x (m j)) y (m j) S
          (Opens y (x ∘ m) fun k t r n ctx msg => Usual y (x ∘ m) no seat k t r n ctx msg (signBytes (ℓ := ℓ) fun _ => .idle)) ∧
          (Opens y (x ∘ m) fun k t r n ctx msg => Quiet y (x ∘ m) no seat k t r n ctx msg fun i z => Begun y (m i) S z true) ∧
          (ℓ.t = 2 → Opens y (x ∘ m) (Paired y (x ∘ m) seat))

/-! ## Lists of messages -/
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (S : SignerSet (G φ κ))
/-- The members of S in order. -/
def mem (k : Fin ℓ.t) : Fin ℓ.n := (listOf S.1)[k.val]'(by rw [listOf_length]; exact k.isLt.trans_eq S.2.symm)
theorem list_mem : listOf S.1 = .ofFn (mem S) := List.ext_getElem (by rw [listOf_length, List.length_ofFn]; exact S.2) fun _ _ _ => by simp [mem]
theorem mem_mem (k) : mem S k ∈ S.1 := (mem_listOf ..).1 (List.getElem_mem _)
theorem onto {P : Fin ℓ.n → Prop} (h : ∀ k, P (mem S k)) : ∀ j ∈ S.1, P j := fun j hj => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ (mem_listOf ..).2 hj); exact h k
theorem mem_inj : Function.Injective (mem S) := List.nodup_ofFn.1 (list_mem S ▸ listOf_nodup S.1)
theorem entry_mem (m : Fin ℓ.t → Text) (k) : entry (.ofFn m) (listOf S.1) (mem S k) = bytes (m k).val := by
  rw [entry, mem, (listOf_nodup _).idxOf_getElem]; simp [owned, List.getD_eq_getElem?_getD]
theorem texts_mem {v : List Text} {f : Fin ℓ.n → Bytes} (h : owned v = (listOf S.1).map f) :
    ∃ q : Fin ℓ.t → Text, v = .ofFn q ∧ ∀ k, bytes (q k).val = f (mem S k) :=
  texts_of (f := f ∘ mem S) (by rw [h, list_mem, List.ofFn_eq_map, List.map_map])
include S in
theorem few (h : ℓ.n ≤ 5) : ℓ.t ≤ 5 := S.2.symm.le.trans ((card_le_univ _).trans (by simpa using h))
variable {O : Oracles φ κ} {g : Group (G φ κ)} {t : Record φ κ}
theorem value_ne (hK : 0 < ℓ.K) (w : OpenForm.Blame.Value ℓ (φ.world κ)) : valueBytes w ≠ [] := fun e => by
  have := congrArg List.length e
  cases w <;> simp [valueBytes, commitBytes, revealBytes, signBytes, codesBytes] at this
  omega
theorem heard_of {v : Slice Text} {q} (h : ∀ j ∈ t.S.1, j ∈ q ↔ j ∈ t.quiet ∨ entry v.val (listOf t.S.1) j = []) (s : t.quiet ⊆ t.S.1) (s' : q ⊆ t.S.1) :
    t.heard v = { t with quiet := q } := by
  rw [Record.heard]; congr 1; ext j
  rw [mem_union, mem_filter]
  exact ⟨fun a => a.elim (fun a => (h j (s a)).2 (.inl a)) fun a => (h j a.1).2 (.inr a.2),
    fun a => ((h j (s' a)).1 a).imp_right fun b => ⟨s' a, b⟩⟩
/-- Where no signer is silent and the judge passes the values w, a call of the coordinator goes on. -/
theorem goes_on {α : Type} {J k} {m : Fin ℓ.t → Text} {v : Slice Text} {r : Res α} {x' kind next} (h : AtStep O g t J k v r x' kind next)
    (hK : 0 < ℓ.K) (hk : t.step = k) (hq : t.quiet = ∅) (hv : v.val = .ofFn m ∧ v.length = ℓ.t) (w : Fin ℓ.n → OpenForm.Blame.Value ℓ (φ.world κ))
    (hw : ∀ j, kind (w j)) (hm : ∀ j, bytes (m j).val = valueBytes (w (mem t.S j)))
    (ok : ∀ j ∈ t.S.1, Judged O g t j (t.request j) (w j)) : next ∧ t.Took O g v w := by
  have took : t.Took O g v w := onto t.S fun j => ⟨by rw [hv.1, entry_mem, hm], ok _ (mem_mem ..)⟩
  have same : t.heard v = t := heard_of (fun j hj => ⟨.inl, fun a => a.resolve_right fun e => value_ne hK _ ((took j hj).1.trans e)⟩)
    (hq ▸ empty_subset _) (hq ▸ empty_subset _)
  rw [AtStep, if_neg (by simp [hk, hv.2]), same, Record.verdict, if_pos hq, List.find?_eq_none.2 fun j hj c =>
    (of_decide_eq_true c).2 ⟨w j, hw j, took j ((mem_listOf ..).1 hj)⟩] at h
  exact ⟨h, took⟩
theorem find_one {α : Type} {l : List α} {P : α → Bool} {a} (h : a ∈ l) (e : ∀ b ∈ l, P b = true ↔ b = a) : l.find? P = some a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, h, (e a h).2 rfl⟩)
  rw [hb, (e b (List.mem_of_find?_eq_some hb)).1 (List.find?_some hb)]
theorem idle_bytes (z : Fin ℓ.K → Outcome) (e : signBytes z = signBytes (ℓ := ℓ) fun _ => .idle) (m) : z m = .idle := by
  have lt (y : Outcome) : codeOf y < 4 := by cases y <;> simp [codeOf]
  have e' := (List.append_inj e (by simp [codesBytes])).1
  have := (codes_number fun k => lt (z k)).2 m
  rw [e', (codes_number fun _ => lt .idle).2 m] at this
  revert this; cases z m <;> simp [codeOf]
theorem asked_eq {c} (two : 0 < ℓ.t) (h : ∀ j, (t.batch j).asked = some c) : t.asked = some c := by
  have l : (listOf t.S.1).length = ℓ.t := (listOf_length _).trans t.S.2
  rw [Record.asked]; generalize listOf t.S.1 = u at l ⊢
  cases u with
  | nil => exact absurd l two.ne
  | cons j _ => exact h j
end

/-! ## Key generation -/
section
variable [rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {p d} {R : KeyLinks φ κ} (K : Keys O p d R) (Y : Relays O p d R)
include K Y
theorem round_step (small : ℓ.n ≤ 5) {s : Fin ℓ.n → Key} {y t t'} {a : Fin ℓ.n → _} {a' : Fin ℓ.n → _} {m : Fin ℓ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hs : ∀ j, SessionMade O (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {out : Fin ℓ.n → _}
    (ho : ∀ j, run O () (roundZ (T := T φ κ) p (s j) j false (a' j) (h.reply j)) = some (out j)) :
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
  have := fun j => spec_imp_exists (K.reply j (s j) (a j) (a' j) (q j).deref (ha j) (hs j))
  choose r er hr using this
  have := fun j => Tie.Witness.gives ((hr j).2 (h.reply j) ⟨hf j, by rw [deref_val, hq]⟩) (ho j)
  choose next en hn using this
  exact ⟨y', next, ⟨q, ⟨v, w, hv, e, eq⟩, fun j => en j ▸ er j⟩, hy', hn⟩
theorem round_on (small : ℓ.n ≤ 5) {s : Fin ℓ.n → Key} {y t t'} {a : Fin ℓ.n → _} {a' : Fin ℓ.n → _} {m : Fin ℓ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hs : ∀ j, SessionMade O (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {e : Fin ℓ.n → _} {b' : Fin ℓ.n → _}
    (ho : ∀ j, run O () (roundZ (T := T φ κ) p (s j) j false (a' j) (h.reply j)) = some (e j, some (b' j))) :
    ∃ y', ∃ (b : Fin ℓ.n → _) (c : Fin ℓ.n → Text), Round y y' m a (fun j => .Round (b j) (c j)) ∧ R.relay y' t' ∧ (∀ j, bytes (c j).val = messageBytes (e j)) ∧
      ∀ j, R.run j (s j) (b j) (b' j) := by
  obtain ⟨y', next, h₁, h₂, h₃⟩ := round_step K Y small h hy ha hs hm hc hf ho
  have (j : Fin ℓ.n) : ∃ b c, next j = .Round b c ∧ bytes c.val = messageBytes (e j) ∧ R.run j (s j) b (b' j) := by
    have := h₃ j; revert this; cases next j
    exacts [fun h => ⟨_, _, rfl, h⟩, False.elim]
  choose b c en hc hb using this
  exact ⟨y', b, c, funext en ▸ h₁, h₂, hc, hb⟩
end
theorem made [rime.Ext] {ℓ a b r x h w v} (toy : Toy ℓ a b r x h w v) {d R} (K : Keys (oracles toy) (description toy) d R)
    (Y : Relays (oracles toy) (description toy) d R) : ∃ fresh data, Made d (fun j : Fin ℓ.n => arr 32#usize (seedOf j)) data ∧
      bytes data.val = recordBytes (description toy) (record toy fresh) := by
  let f := arr 32#usize (0 : Key)
  have ks (k : Key) : key (arr 32#usize k) = k := fixed_arr 32#usize k
  have := fun j => spec_imp_exists (K.start j (arr 32#usize (seedOf j)) f (by rw [ks]; exact lists toy j))
  choose r e₀ h₀ using this
  have := fun j => Tie.Witness.gives (h₀ j) (by rw [ks, ks]; exact run_round1 ..)
  choose z ez h₀ using this
  simp only [ks] at h₀
  obtain ⟨r', ey, y₀, rfl, hy₀⟩ := spec_imp_exists Y.new
  obtain ⟨y₁, a₂, m₂, s₁, hy₁, hm₂, ha₂⟩ := round_on K Y toy.small.2 (m := fun j => (z j).2) (.one (e₁ toy 0)) hy₀ (fun j => (h₀ j).2) (fun _ => trivial)
    (fun j => ⟨shaped₁ toy 0 j, (h₀ j).1.symm⟩) (by rw [Board.close, blame₁]; rfl) (fun _ => ⟨rfl, shaped₁ toy 0⟩) (step₁ toy 0)
  obtain ⟨y₂, a₃, m₃, s₂, hy₂, hm₃, ha₃⟩ := round_on K Y toy.small.2 (.two fun j => (e₂ toy 0 j, 0)) hy₁ ha₂ (fun _ => rfl) (fun j => (hm₂ j).symm)
    (by rw [Board.close]; erw [blame₂]; rfl) (fun _ => rfl) (step₂ toy 0)
  obtain ⟨y₃, a₄, m₄, s₃, hy₃, hm₄, ha₄⟩ := round_on K Y toy.small.2 (.three (e₃ toy 0) (parcel toy 0)) hy₂ ha₃ (fun _ => trivial)
    (fun j => ⟨shaped₃ toy 0 j, fun l _ => parcel_length toy 0 j l, (hm₃ j).symm⟩) rfl (fits₃ toy 0) (step₃ toy 0)
  obtain ⟨y₄, next, s₄, hy₄, hn⟩ := round_step K Y toy.small.2 (t' := .five (vw₄ toy 0) (publics toy 0)) (.four (e₄ toy 0)) hy₃ ha₄ (fun _ => trivial)
    (fun j => ⟨shaped₄ toy 0 j, (hm₄ j).symm⟩) (by rw [Board.close]; erw [blame₄ toy 0]; rfl) (fun _ => ⟨rfl, shaped₄ toy 0⟩) (step₄ toy 0)
  have (j : Fin ℓ.n) : ∃ c, next j = .Certified c ∧ bytes c.val = certBytes ((record toy 0).certifications j) := by
    have := hn j; revert this; cases next j
    exacts [False.elim, fun h => ⟨_, rfl, h⟩]
  choose c en hc using this
  obtain ⟨u, hu, l⟩ := slice_of toy.small.2 c
  obtain ⟨r, e₅, h₅⟩ := spec_imp_exists (Y.finish y₄ _ u hy₄)
  dsimp only at h₅
  rw [if_neg (not_not.2 l)] at h₅
  obtain ⟨data, rfl, hd⟩ := h₅.2 (record toy 0).certifications fun j => by
    rw [hu]; erw [entry_of]; exact ⟨box_length toy 0 j, (hc j).symm, rfl⟩
  exact ⟨0, data, ⟨f, _, a₂, a₃, a₄, _, m₂, m₃, m₄, c, y₀, y₁, y₂, y₃, y₄, u, fun j => (e₀ j).trans (by rw [ez]), ey, s₁, s₂, s₃,
    funext en ▸ s₄, hu, e₅⟩, hd⟩

/-! ## A session -/
section
variable [rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {R : Links φ κ} {x g a} (Sg : Signs O R x g a)
include Sg
theorem read_ask {α : Type} {k : Token ℓ (φ.world κ)} {r : Res α} {Q cms sum} (own : cms a.i = (valuesAt O g a k).cm)
    (e : OnAsk O g a k (revealRequestBytes k.u 0 k.S cms sum [] []) r Q) : Gives r (Q · (.reveal k.u 0 cms sum [] [])) := by
  have := e.2 k.u 0 cms sum [] [] ⟨by decide, rfl⟩
  rwa [if_neg (not_not.2 rfl), runAs_eq, at_values, if_neg (not_not.2 own)] at this
theorem reveal_step {k : Token ℓ (φ.world κ)} {c cms sum} {n : U16} (named : n.val = setNo k.S.1) (hk : R.committed g a c k)
    (own : cms a.i = (valuesAt O g a k).cm) (r : Text) (hr : bytes r.val = revealRequestBytes k.u 0 k.S cms sum [] []) {nil : Slice U8}
    (hn : bytes nil.val = []) (sg : ∀ k c m r, φ.sign k c m r = some 0) {id} (gy : dig id = g.gid) :
    ∃ q z e, open.Signer.read_open_reveal x c r.deref = ok (.Ok q) ∧ open.Signer.open_reveal x q id n nil nil = ok (.Ok (z, e)) ∧
      bytes e.val = revealBytes ((valuesAt O g a k).sd, (audited ℓ.K 0).map fun j => ((valuesAt O g a k).seed j).1, 0) ∧
      R.revealed g a z k (contentAt O g k.S 0 cms sum [] []) := by
  obtain ⟨r', e₁, h₁⟩ := spec_imp_exists (Sg.read c k r.deref hk)
  rw [deref_val, hr] at h₁
  obtain ⟨q, rfl, hq⟩ := read_ask Sg own h₁
  obtain ⟨r', e₂, h₂⟩ := spec_imp_exists (Sg.reveal q k _ _ _ _ _ _ id n nil nil hq)
  rw [if_neg (not_not.2 ⟨gy, named, hn, hn⟩)] at h₂
  have s := step_reveal O g a () k 0 cms sum [] [] (by decide) own
  simp only [sg, Option.map_some, Option.isSome_some, forall_const] at s
  obtain ⟨⟨y, m⟩, rfl, h3, cn, h4, h5⟩ := Tie.Witness.gives h₂ s.1
  rw [s.2] at h4; cases h4
  exact ⟨q, y, m, e₁, e₂, h3, h5⟩
theorem sign_step {z k c sd sig out} (hz : R.revealed g a z k c) (b : Text) (hb : bytes b.val = signRequestBytes k.u k.S a.i sd sig)
    (e : (step O g a () (.sign k.u sd sig) (ofToken k (some c))).1 = some out) :
    ∃ m, open.Signer.open_sign x z b.deref = ok (.Ok m) ∧ bytes m.val = signBytes out := by
  obtain ⟨r, e₁, -, h₁⟩ := spec_imp_exists (Sg.sign z k c b.deref hz)
  have h₁ := h₁ k.u sd sig (by rw [deref_val, hb])
  rw [if_neg (not_not.2 rfl)] at h₁
  obtain ⟨m, rfl, hm⟩ := Tie.Witness.gives h₁ e
  exact ⟨m, e₁, hm⟩
end
section
variable [rime.Ext] {ℓ a b r x' h w v} (toy : Toy ℓ a b r x' h w v) {fresh : Key} {R : Links (fns ℓ) (caps toy)} {J y}
  (Ju : Judges (oracles toy) (group toy fresh) J y) {x : Fin ℓ.n → _} {s : Fin ℓ.n → Held (G (fns ℓ) (caps toy))}
  (Sg : ∀ j, Signs (oracles toy) R (x j) (group toy fresh) (s j)) (hi : ∀ j, (s j).i = j) (hz : ∀ j S, shareOf (s j).E (s j).i S = 0)
  (S : SignerSet (G (fns ℓ) (caps toy))) (f : Seed) (hd : Fin ℓ.n → Dig)
theorem group_zero : (group toy fresh).A = 0 ∧ (group toy fresh).img = 0 := ⟨matrix_zero toy _, publics_img toy fresh⟩
section
variable (fresh s)
/-- The token and the values of party j, the request of Reveal, and the coordinator's records after Reveal and before Sign. -/
abbrev token (j : Fin ℓ.n) : Token ℓ ((fns ℓ).world (caps toy)) := ⟨f, hd j, 0, S⟩
abbrev vals (j : Fin ℓ.n) : Values ℓ := valuesAt (oracles toy) (group toy fresh) (s j) (token toy S f hd j)
abbrev sent (j : Fin ℓ.n) := padded toy (group toy fresh) (s j) (token toy S f hd j)
def ask : OpenForm.Blame.Asked ℓ := ⟨0, fun j => if j ∈ S.1 then (vals toy fresh s S f hd j).cm else 0,
  fun m => ∑ j ∈ S.1, sent toy fresh s S f hd j (live ℓ.K 0 m), [], []⟩
def desk (n : ℕ) (sd : Fin ℓ.n → Option Seed) : Record (fns ℓ) (caps toy) := ⟨n, S, fun j => ⟨hd j, 0, S, some ((vals toy fresh s S f hd j).cm,
  sent toy fresh s S f hd j, digests (vals toy fresh s S f hd j).cell), some (ask toy fresh s S f hd), sd j⟩, ∅, fun _ _ => .idle⟩
abbrev named : Content ℓ := contentAt (oracles toy) (group toy fresh) S 0 (ask toy fresh s S f hd).cms (ask toy fresh s S f hd).sealed [] []
abbrev shown (j : Fin ℓ.n) : Seed × List Seed × B 4627 :=
  ((vals toy fresh s S f hd j).sd, (audited ℓ.K 0).map fun k => ((vals toy fresh s S f hd j).seed k).1, 0)
abbrev outs (j : Fin ℓ.n) := outAt toy (group toy fresh) (s j) (token toy S f hd j) (named toy fresh s S f hd)
end
omit f hd in
include Ju Sg hi in
theorem opens_of {Q} (H : ∀ f hd k t q n nil, (∀ j, R.committed (group toy fresh) (s (mem S j)) (k j) (token toy S f hd (mem S j))) →
    J t (desk toy fresh s S f hd 2 fun _ => none) → n.val = setNo S.1 → bytes nil.val = [] →
    (∀ j, bytes (q j).val = revealRequestBytes (hd (mem S j)) 0 S (ask toy fresh s S f hd).cms (ask toy fresh s S f hd).sealed [] []) →
    (∀ j, ∃ z, Seated (x (mem S j)) y (mem S j) S z (.idle (k j)) ∧ Asks y (mem S j) S z t (q j).deref) → (∀ i, Begun y i S t false) →
    Q k t q n nil nil) : Opens y (x ∘ mem S) Q := by
  let f := Array.repeat 48#usize 0#u8
  have small := few S toy.small.2
  have (j : Fin ℓ.t) : ∃ o m, open.Signer.open_offer (x (mem S j)) f = ok (.Ok (o, m)) ∧
      bytes m.val = (handleAt (oracles toy) (group toy fresh) (s (mem S j)) (seed f)).bytes ∧
      R.offer (group toy fresh) (s (mem S j)) o (seed f, handleAt (oracles toy) (group toy fresh) (s (mem S j)) (seed f)) := by
    obtain ⟨r, e, h⟩ := spec_imp_exists ((Sg (mem S j)).offer f)
    simp only [step_offer, Option.mem_def, Option.some.injEq, exists_eq_left'] at h
    obtain ⟨⟨o, m⟩, rfl, h1, h2⟩ := h
    exact ⟨o, m, e, h1, h2⟩
  choose o m eo hm ho using this
  obtain ⟨v₁, hv₁, l₁⟩ := slice_of small m
  obtain ⟨salts, hsalt, l₀⟩ := slice_of small fun _ : Fin ℓ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ℓ.n ≤ 16 by have := toy.small; omega))
  have room : ∀ z ∈ v₁.val, Room z.val.length := fun z hz => by
    rw [hv₁] at hz; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
    have := congrArg List.length (hm j); rw [Rust.bytes_length, length_B] at this
    rw [Room, this]; scalar_tac
  obtain ⟨r, eb, -, hb⟩ := spec_imp_exists (Ju.begin ⟨.ofNatLT _ lt⟩ v₁ salts room)
  have hb := hb S rfl
  have salt (j) : (salts.val.map key).getD j 0 = 0 := by
    rw [hsalt, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split
    exacts [fixed_arr 32#usize 0, rfl]
  simp only [salt] at hb
  rw [if_neg (by simp [l₁, l₀]), List.find?_eq_none.2 fun j hj => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ hj); rw [hv₁, entry_mem, hm]; simp, Option.elim_none,
    if_neg fun ⟨j, hj, e⟩ => onto S (P := fun j => entry v₁.val (listOf S.1) j ≠ []) (fun j e => by
      rw [hv₁, entry_mem, hm] at e; simpa using congrArg List.length e) j hj e] at hb
  obtain ⟨⟨t₀, w₁⟩, rfl, hw₁, ht₀⟩ := hb
  have hh (j) : fix 64 (entry v₁.val (listOf S.1) (mem S j)) = handleAt (oracles toy) (group toy fresh) (s (mem S j)) (seed f) := by
    rw [hv₁, entry_mem, hm, fix_B]
  generalize he : (fun j => fix 64 (entry v₁.val (listOf S.1) j)) = hd at ht₀
  simp only [show ∀ j, fix 64 (entry v₁.val (listOf S.1) j) = hd j from congrFun he] at hh ht₀ hw₁
  obtain ⟨q, eq, hq⟩ := texts_mem S hw₁
  have (j : Fin ℓ.t) : ∃ k o' c, open.Signer.open_commit (x (mem S j)) (o j) (q j).deref f = ok (.Ok (k, o', c)) ∧
      R.committed (group toy fresh) (s (mem S j)) k (token toy S (seed f) hd (mem S j)) ∧ bytes c.val = commitBytes
        ((vals toy fresh s S (seed f) hd (mem S j)).cm, sent toy fresh s S (seed f) hd (mem S j), digests (vals toy fresh s S (seed f) hd (mem S j)).cell,
          handleAt (oracles toy) (group toy fresh) (s (mem S j)) (seed f)) := by
    have ho := ho j; rw [← hh] at ho
    have m : (s (mem S j)).i ∈ S.1 := by rw [hi]; exact mem_mem S j
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem S j)).commit _ _ (q j).deref f ho)
    have h := h _ 0 S (by rw [deref_val, hq])
    have c := step_commit (oracles toy) (group toy fresh) (s (mem S j)) (seed f) (seed f) (hd (mem S j)) 0 S m
    dsimp only at c
    rw [if_pos ⟨fun k => by rw [drawn]; rfl, by obtain ⟨_, e, -⟩ := blurred toy (s (mem S j)) (token toy S (seed f) hd (mem S j)); rw [e]; rfl⟩] at c
    rw [if_neg (not_not.2 m), if_neg (not_not.2 rfl)] at h
    obtain ⟨⟨k, o', z⟩, rfl, h1, ⟨_, h2, h3⟩, -⟩ := Tie.Witness.gives h c.1
    rw [c.2] at h2; cases h2
    exact ⟨k, o', z, e, h3, h1⟩
  choose k o' c ec hk hc using this
  obtain ⟨v₂, hv₂⟩ := slice_of small c
  obtain ⟨⟨r, t₁⟩, e₂, h₂⟩ := spec_imp_exists (Ju.committed t₀ _ v₂ ht₀)
  obtain ⟨h₂, took⟩ := goes_on h₂ toy.few.1 rfl rfl hv₂ (fun j => .commit ((vals toy fresh s S (seed f) hd j).cm, sent toy fresh s S (seed f) hd j,
    digests (vals toy fresh s S (seed f) hd j).cell, handleAt (oracles toy) (group toy fresh) (s j) (seed f))) (fun _ => rfl) hc
    (onto S fun j => (judge_commit ..).2 (hh j).symm)
  obtain ⟨⟨w₂, rfl, hw₂⟩, ht₁⟩ := h₂ _ took
  obtain ⟨h', eh, -⟩ := texts_mem S hw₂
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  have ln : nil.length = 0 := by simpa using congrArg List.length hn
  have room' : Room nil.length := by rw [Room, ln]; scalar_tac
  obtain ⟨⟨r, t₂⟩, e₃, h₃⟩ := spec_imp_exists (Ju.reveal t₁ _ nil nil (arr 32#usize (0 : Key)) ht₁ room')
  simp only [uncurry', hn, show key (arr 32#usize (0 : Key)) = 0 from fixed_arr 32#usize 0] at h₃
  rw [if_neg (by simp [ln])] at h₃
  obtain ⟨⟨w₃, rfl, hw₃⟩, ht₂⟩ := h₃
  obtain ⟨r, er, hr⟩ := texts_mem S hw₃
  exact ⟨f, _, salts, nil, nil, _, o, o', k, m, v₁, t₀, w₁, q, c, h', t₁, w₃, t₂, r, eo, hv₁, eb, eq, ec, ⟨v₂, w₂, hv₂.1, e₂, eh⟩, e₃, er,
    H _ hd k t₂ r _ nil hk ht₂ rfl hn hr (fun j => ⟨t₁, .committed (.begin (.first (eo j)) ⟨_, salts, rfl, room, eb⟩
      (by rw [deref_val, eq]; exact (entry_mem ..).symm) (ec j)) (by rw [hv₂.1]; exact entry_mem ..) e₂,
      nil, nil, _, w₃, room', e₃, by rw [deref_val, er]; exact (entry_mem ..).symm⟩)
      fun _ => .reveal (.committed (.begin ⟨_, salts, rfl, room, eb⟩) e₂) room' e₃⟩
variable {f hd}
include hi in
theorem own_cm (j) : (ask toy fresh s S f hd).cms (s (mem S j)).i = (vals toy fresh s S f hd (mem S j)).cm := by rw [hi]; exact if_pos (mem_mem S j)
include hi in
theorem shown_ok (sd j) : Judged (oracles toy) (group toy fresh) (desk toy fresh s S f hd 2 sd) j ((desk toy fresh s S f hd 2 sd).request j)
    (.reveal (shown toy fresh s S f hd j)) := (judge_reveal ..).2 (by
  have := reveal_ok toy (group_zero toy (fresh := fresh)).1 (s j) (token toy S f hd j) (hs (oracles toy) (.tau (group toy fresh).gid j (hd j) 0 S))
    (named toy fresh s S f hd).ct rfl toy.four
  rwa [hi] at this)
include hi in
theorem pad_eq (j) : hs (oracles toy) (.cm (group toy fresh).gid j S (vals toy fresh s S f hd j).sd) =
    ((vals toy fresh s S f hd j).cm, (vals toy fresh s S f hd j).pad) := by
  rw [val_cm, val_pad, hi]
theorem picks_eq (n sd) : (desk toy fresh s S f hd n sd).picks (oracles toy) (group toy fresh) (ask toy fresh s S f hd) =
    pickAt (oracles toy) (group toy fresh) S (named toy fresh s S f hd) fun j => (sd j).getD 0 := by
  rw [Record.picks, Record.content, value_content]; exact value_picks ..
include Ju hi in
theorem revealed_step {t} (ht : J t (desk toy fresh s S f hd 2 fun _ => none)) {e : Fin ℓ.t → Text}
    (he : ∀ j, bytes (e j).val = revealBytes (shown toy fresh s S f hd (mem S j))) : ∃ g t', Witness.Whole.Step (OpenSession.revealed t y) e g t' ∧
      (∀ j, bytes (g j).val = signRequestBytes (hd (mem S j)) S (mem S j) (fun l => (vals toy fresh s S f hd l).sd) fun _ => 0) ∧
      J t' (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd) := by
  have two := (line_bounds_keys ℓ toy.mem).1
  obtain ⟨v₃, hv₃⟩ := slice_of (few S toy.small.2) e
  obtain ⟨⟨r, t'⟩, e₄, h₄⟩ := spec_imp_exists (Ju.revealed t _ v₃ ht)
  obtain ⟨h₄, took⟩ := goes_on h₄ toy.few.1 rfl rfl hv₃ (fun j => .reveal (shown toy fresh s S f hd j)) (fun _ => rfl) he fun j _ => shown_ok toy hi S _ j
  have h₄ := h₄ _ took
  dsimp only at h₄
  rw [if_neg fun c => by
    obtain ⟨p, e, -⟩ := picked toy (g := group toy fresh) S (named toy fresh s S f hd) (fun j => (vals toy fresh s S f hd j).sd) ⟨0, toy.few.1⟩
    have := c _ (asked_eq (by omega) fun _ => rfl) ⟨0, toy.few.1⟩
    exact nomatch e.symm.trans ((congrFun (picks_eq toy S 3 fun j => some (vals toy fresh s S f hd j).sd) _).symm.trans this)] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, ht'⟩ := h₄
  obtain ⟨g, eg, hg⟩ := texts_mem S hw₄
  exact ⟨g, t', ⟨v₃, w₄, hv₃.1, e₄, eg⟩, hg, ht'⟩
include hi hz in
theorem signs_all (j) {sd sig} (e : ∀ l ∈ S.1, sd l = (vals toy fresh s S f hd l).sd) : (step (oracles toy) (group toy fresh) (s j) ()
    (.sign (hd j) sd sig) (ofToken (token toy S f hd j) (some (named toy fresh s S f hd)))).1 = some (outs toy fresh s S f hd j) :=
  signs toy (group_zero toy (fresh := fresh)).1 (group_zero toy (fresh := fresh)).2 (s j) (token toy S f hd j) (hz j) _ rfl sd sig
    (fun l hl => by rw [e l hl]; exact (congrArg Prod.fst (pad_eq toy hi S l)).trans (if_pos hl).symm) fun _ => rfl
include hi in
theorem outs_ok {j} (hj : j ∈ S.1) : let t := desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd
    Judged (oracles toy) (group toy fresh) t j (t.request j) (.sign (outs toy fresh s S f hd j)) := (judge_sign _ _ _ _ hj ..).2 (by
  have := sign_ok toy (group_zero toy (fresh := fresh)).1 (group_zero toy (fresh := fresh)).2 (s j) (token toy S f hd j) (named toy fresh s S f hd)
    (picked toy (g := group toy fresh) S (named toy fresh s S f hd) fun j => (vals toy fresh s S f hd j).sd)
  rwa [hi] at this)
include Ju hi in
theorem convicted {t} (ht : J t (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd)) {m : Fin ℓ.t → Text}
    (hm : ∀ j, bytes (m j).val = signBytes (outs toy fresh s S f hd (mem S j))) (i) : ∃ (b : Text) (v : Slice Text) (l : U16),
      bytes b.val = signBytes (ℓ := ℓ) (fun _ => .idle) ∧ v.val = .ofFn (Function.update m i b) ∧ l.val = (mem S i).val + 1 ∧
        ∃ t', OpenSession.signed t y v = ok (.Err (.Party l), t') := by
  obtain ⟨b', hb⟩ := some_slice (signBytes (ℓ := ℓ) fun _ => .idle) (by
    have := toy.few; simp [signBytes, codesBytes, outcomeBytes]; omega)
  let b : Text := .from b'.val b'.property
  replace hb : bytes b.val = signBytes (ℓ := ℓ) fun _ => .idle := by simpa [b] using hb
  obtain ⟨v, hv, lv⟩ := slice_of (few S toy.small.2) (Function.update m i b)
  obtain ⟨⟨r, t'⟩, e, h⟩ := spec_imp_exists (Ju.signed t _ v ht)
  simp only [uncurry'] at h
  have same : (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd).heard v = _ := heard_of (q := ∅) (onto S fun j =>
    ⟨.inl, fun a => a.resolve_right fun e => by
      erw [hv, entry_mem] at e
      by_cases c : j = i
      · rw [c, Function.update_self, hb] at e; exact value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 (.sign _) e
      · rw [Function.update_of_ne c, hm] at e; exact value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 (.sign _) e⟩) (empty_subset _) (empty_subset _)
  rw [AtStep, if_neg (by simp [desk, lv]), show Record.heard _ v = desk toy fresh s S f hd 3 _ from same, Record.verdict,
    find_one (l := listOf (desk toy fresh s S f hd 3 _).S.1) (a := mem S i) ((mem_listOf ..).2 (mem_mem S i)) fun j hj => ?_] at h
  · obtain ⟨⟨w, rfl, hw⟩, -⟩ := h
    obtain ⟨l, rfl, hl⟩ : ∃ l, w = .Party l ∧ l.val = (mem S i).val + 1 := by cases w <;> simp_all [why]
    exact ⟨b, v, l, hb, hv, hl, t', e⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ hj)
  rw [decide_eq_true_eq, show (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd).S = S from rfl, hv, entry_mem,
    (mem_inj S).eq_iff]
  refine ⟨fun c => by_contra fun ne => c.2 ⟨.sign _, rfl, by rw [Function.update_of_ne ne, hm]; rfl, outs_ok toy hi S (mem_mem S j)⟩, ?_⟩
  rintro rfl
  refine ⟨notMem_empty _, fun ⟨w, k, ew, ok⟩ => ?_⟩
  cases w <;> try cases k
  rw [Function.update_self, hb] at ew
  have := ((judge_sign _ _ _ _ (mem_mem S j) ..).1 ok).1 ⟨0, toy.few.1⟩
  obtain ⟨p, ep, -⟩ := picked toy (g := group toy fresh) S (named toy fresh s S f hd) (fun j => (vals toy fresh s S f hd j).sd) ⟨0, toy.few.1⟩
  erw [ep, idle_bytes _ ew] at this
  exact this
include Ju hi in
theorem signed_step {t} (ht : J t (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd)) {m : Fin ℓ.t → Text}
    (hm : ∀ j, bytes (m j).val = signBytes (outs toy fresh s S f hd (mem S j))) : Witness.Whole.Signed (OpenSession.signed t y) m := by
  have two := (line_bounds_keys ℓ toy.mem).1
  obtain ⟨hA, hI⟩ := group_zero toy (fresh := fresh)
  obtain ⟨v₄, hv₄⟩ := slice_of (few S toy.small.2) m
  obtain ⟨⟨r, t'⟩, e₅, h₅⟩ := spec_imp_exists (Ju.signed t _ v₄ ht)
  obtain ⟨h₅, took⟩ := goes_on h₅ toy.few.1 rfl rfl hv₄ (fun j => .sign (outs toy fresh s S f hd j)) (fun _ => rfl) hm fun j hj =>
    outs_ok toy hi S hj
  obtain ⟨⟨out, rfl, ho⟩, -⟩ := h₅ _ took
  have : (out.map (bytes ·.val)).isSome := by
    rw [ho, Record.first, asked_eq (by omega) fun _ => rfl, Option.bind_some]
    refine List.findSome?_isSome_iff.2 ⟨⟨0, toy.few.1⟩, List.mem_finRange _, ?_⟩
    obtain ⟨p, e, -⟩ := picked toy (g := group toy fresh) S (named toy fresh s S f hd) (fun j => (vals toy fresh s S f hd j).sd) ⟨0, toy.few.1⟩
    have op : sumAt (oracles toy) (group toy fresh) S (named toy fresh s S f hd) (fun j => (vals toy fresh s S f hd j).sd) ⟨0, toy.few.1⟩ =
        fun _ => (w : Fq) := by
      simp only [sumAt, pad_eq toy hi, Finset.sum_apply]; exact opened toy hA S s (token toy S f hd) _
    have op' : (desk toy fresh s S f hd 3 fun j => some (vals toy fresh s S f hd j).sd).opened (oracles toy) (group toy fresh)
        (ask toy fresh s S f hd) ⟨0, toy.few.1⟩ = fun _ => (w : Fq) := by
      rw [← op]; simp only [Record.opened, Record.pad, Record.sd, sumAt, desk, contentAt, Option.getD_some, ask]
    rw [if_pos (show Record.Every _ _ _ from fun j _ => rfl)]
    erw [picks_eq, e]
    rw [Option.bind_some, Record.content, value_content, op']
    obtain ⟨z, hz, ez⟩ := summed toy S.1 (fun j => (s j).i) S.1
    simp only [desk, contentAt, outs, outAt, if_true, responseOf, ask]
    erw [ez]
    exact signature toy hA hI (by rw [← op]; exact e) z hz
  obtain ⟨sig, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
  exact ⟨v₄, sig, t', hv₄.1, e₅⟩
include Sg hi in
theorem shows (gy : dig y.gid = (group toy fresh).gid) {k t q n nil} (hk : ∀ j, R.committed (group toy fresh) (s (mem S j)) (k j) (token toy S f hd (mem S j))) (hn : n.val = setNo S.1)
    (nl : bytes nil.val = []) (hq : ∀ j, bytes (q j).val = revealRequestBytes (hd (mem S j)) 0 S (ask toy fresh s S f hd).cms
      (ask toy fresh s S f hd).sealed [] []) (seat : ∀ j, ∃ z, Seated (x (mem S j)) y (mem S j) S z (.idle (k j)) ∧ Asks y (mem S j) S z t (q j).deref) :
    ∃ z e, Shows y (x ∘ mem S) (fun j => Seated (x (mem S j)) y (mem S j) S) k t q n nil nil z e ∧
      (∀ j, bytes (e j).val = revealBytes (shown toy fresh s S f hd (mem S j))) ∧
      ∀ j, R.revealed (group toy fresh) (s (mem S j)) (z j) (token toy S f hd (mem S j)) (named toy fresh s S f hd) := by
  have := fun j => reveal_step (Sg (mem S j)) (k := token toy S f hd (mem S j)) hn (hk j) (own_cm toy hi S j) (q j) (hq j) nl (fun _ _ _ _ => rfl) gy
  choose p z e e₁ e₂ he hr using this
  exact ⟨z, e, fun j => ⟨p j, e₁ j, e₂ j, let ⟨_, s₁, s₂⟩ := seat j; .reveal s₁ s₂ (e₁ j) (e₂ j)⟩, he, hr⟩
include Ju Sg hi hz in
theorem usual (gy : dig y.gid = (group toy fresh).gid) : Opens y (x ∘ mem S) fun k t r n ctx msg => Usual y (x ∘ mem S) (fun j => (mem S j).val + 1)
    (fun j => Seated (x (mem S j)) y (mem S j) S) k t r n ctx msg (signBytes (ℓ := ℓ) fun _ => .idle) :=
    opens_of toy Ju Sg hi S fun f hd k t q n nil hk ht hn nl hq seat _ => by
  obtain ⟨z, e, sh, he, hr⟩ := shows toy Sg hi S gy hk hn nl hq seat
  obtain ⟨g, t', st, hg, ht'⟩ := revealed_step toy Ju hi S ht he
  have := fun j => sign_step (Sg (mem S j)) (hr j) (g j) (by rw [hi]; exact hg j) (signs_all toy hi hz S (mem S j) fun _ _ => rfl)
  choose m e₃ hm using this
  refine ⟨z, e, g, m, t', sh, st, fun j => ⟨e₃ j, ?_⟩, signed_step toy Ju hi S ht' hm, convicted toy Ju hi S ht' hm⟩
  obtain ⟨v, req, hv, e₄, hq⟩ := st
  obtain ⟨_, -, -, this⟩ := sh j
  exact .revealed this (by rw [hv]; exact entry_mem ..) e₄ (by rw [deref_val, hq]; exact (entry_mem ..).symm) (e₃ j)
include Ju Sg hi in
theorem quiet (gy : dig y.gid = (group toy fresh).gid) : Opens y (x ∘ mem S) fun k t r n ctx msg => Quiet y (x ∘ mem S) (fun j => (mem S j).val + 1)
    (fun j => Seated (x (mem S j)) y (mem S j) S) k t r n ctx msg fun i z => Begun y (mem S i) S z true :=
    opens_of toy Ju Sg hi S fun f hd k t q n nil hk ht hn nl hq seat begun => by
  obtain ⟨z, e, sh, he, -⟩ := shows toy Sg hi S gy hk hn nl hq seat
  refine ⟨z, e, sh, fun i c => ?_⟩
  have lt : 2 ^ (mem S i).val < 2 ^ 16 := Nat.pow_lt_pow_right one_lt_two (by have := (mem S i).isLt.trans_le toy.small.2; omega)
  let u : U16 := ⟨.ofNatLT _ lt⟩
  obtain ⟨t₁, e₁, h₁⟩ := spec_imp_exists (Ju.silent t _ u ht)
  have one : (∅ ∪ S.1.filter fun j => u.val.testBit j.val) = {mem S i} := by
    ext j; simp only [empty_union, mem_filter, mem_singleton, show u.val = 2 ^ (mem S i).val from rfl, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun h => (Fin.ext h.2).symm, fun h => by subst h; exact ⟨mem_mem S i, rfl⟩⟩
  erw [one] at h₁
  obtain ⟨v, hv, lv⟩ := slice_of (few S toy.small.2) (Function.update e i c)
  have full (j) (ne : j ≠ i) : entry v.val (listOf S.1) (mem S j) = revealBytes (shown toy fresh s S f hd (mem S j)) := by
    rw [hv, entry_mem, Function.update_of_ne ne, he]
  have ends {t₁ q} (h₁ : J t₁ { desk toy fresh s S f hd 2 fun _ => none with quiet := q }) (sub : q ⊆ {mem S i})
      (hq : mem S i ∈ q ∨ c.val = []) : ∃ t₂, OpenSession.revealed t₁ y v = ok (.Err .Nobody, t₂) ∧ OpenSession.suspects t₂ = ok u := by
    have one' : {mem S i} ⊆ S.1 := singleton_subset_iff.2 (mem_mem S i)
    have here : mem S i ∈ q ∨ entry v.val (listOf S.1) (mem S i) = [] :=
      hq.imp_right fun z => by rw [hv, entry_mem, Function.update_self, z]; rfl
    obtain ⟨⟨r, t₂⟩, e₂, h₂⟩ := spec_imp_exists (Ju.revealed t₁ _ v h₁)
    simp only [uncurry'] at h₂
    rw [AtStep, if_neg (by simp [desk, lv]), heard_of (q := {mem S i}) (onto S fun j => ⟨fun a => mem_inj S (mem_singleton.1 a) ▸ here,
        fun a => a.elim (sub ·) fun a =>
        mem_singleton.2 (congrArg _ (by_contra fun ne => value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 (.reveal _) ((full j ne).symm.trans a)))⟩)
      (sub.trans one') one', Record.verdict, if_neg (singleton_ne_empty _), List.find?_eq_none.2 fun j hj c => ?_] at h₂
    · obtain ⟨⟨w, rfl, hw⟩, h₂⟩ := h₂
      cases w <;> cases hw
      obtain ⟨u', e₃, h₃⟩ := spec_imp_exists (Ju.suspects t₂ _ h₂)
      rw [Record.suspects, if_pos (by exact singleton_ne_empty _)] at h₃
      obtain rfl : u = u' := Eq.symm <| UScalar.eq_of_val_eq (h₃.trans (sum_singleton ..))
      exact ⟨t₂, e₂, e₃⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ hj)
      obtain ⟨c₁, c₂⟩ := of_decide_eq_true c
      exact c₂ ⟨.reveal (shown toy fresh s S f hd (mem S j)), rfl, (full j fun e => c₁ (mem_singleton.2 (congrArg _ e))).symm,
        shown_ok toy (fresh := fresh) (f := f) (hd := hd) hi S (fun _ => none) (mem S j)⟩
  obtain ⟨t₂, e₂, e₃⟩ := ends h₁ subset_rfl (.inl (mem_singleton_self _))
  have mute := (begun (mem S i)).silent e₁
  rw [show u.val = 2 ^ (mem S i).val from rfl, Nat.testBit_two_pow_self] at mute
  exact ⟨_, v, t₁, t₂, rfl, e₁, mute, fun j => let ⟨_, _, _, a⟩ := sh j; .silent a e₁, hv, e₂, e₃, fun z => ends ht (empty_subset _) (.inr z)⟩
omit toy in
theorem public' {t y own b c v} (e : OpenSession.pair_request t y own b c = ok (.Ok v)) : host.OpenSession.request_pair t y own b c = ok (.Ok v, t) := by
  obtain ⟨⟨r, t'⟩, e', h₁, h₂⟩ := spec_imp_exists (@Host.notes { mode := .plain } _ t y own b c _ e)
  rw [if_neg (by simp)] at h₂
  exact e'.trans (by rw [show r = _ from h₁, show t' = t from h₂])
include Ju Sg hi hz in
theorem paired (gy : dig y.gid = (group toy fresh).gid) (two : ℓ.t = 2) :
    Opens y (x ∘ mem S) (Paired y (x ∘ mem S) fun j => Seated (x (mem S j)) y (mem S j) S) :=
    opens_of toy Ju Sg hi S fun f hd k t r n nil hk ht hn nl hr seat _ => by
  let i : Fin ℓ.t := ⟨0, by omega⟩; let j : Fin ℓ.t := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  have each {Q : Fin ℓ.t → Prop} (h₀ : Q i) (h₁ : Q j) (l) : Q l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  have len (l) : (revealBytes (shown toy fresh s S f hd l)).length = 4867 ∧ (revealBytes (shown toy fresh s S f hd l)).take 48 =
      (vals toy fresh s S f hd l).sd.bytes := by
    refine ⟨?_, by rw [revealBytes, List.append_assoc, List.take_left' (length_B _)]⟩
    simp only [revealBytes, List.length_append, length_B, flatMap_bytes_length, List.length_map, toy.four]
  obtain ⟨p, z, e, ep, ez, he, hv⟩ := reveal_step (Sg (mem S i)) (k := token toy S f hd (mem S i)) hn (hk i) (own_cm toy hi S i) (r i) (hr i) nl
    (fun _ _ _ _ => rfl) gy
  have le : e.val.length = 4867 := by rw [← Rust.bytes_length, he]; exact (len _).1
  have room : Room (r j).deref.length := by
    have := congrArg List.length (members_eq S.1 (ask toy fresh s S f hd).cms)
    have l := congrArg List.length (hr j)
    have K := toy.few.2
    rw [row_length, listOf_length, S.2] at this
    simp only [revealRequestBytes, this, wraps_len_t, List.length_append, List.length_cons, List.length_nil, length_B, Rust.bytes_length] at l
    change _ = _ + _ + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K + _ + _ at l
    rw [two, show bits 2 = 11 by decide] at l
    simp only [Room, Slice.length, deref_val]; scalar_tac
  let own : U16 := ⟨.ofNatLT ((mem S i).val + 1) (by have := (mem S i).isLt.trans_le toy.small.2; show _ < 2 ^ 16; omega)⟩
  obtain ⟨_, eb, hb⟩ := spec_imp_exists (Ju.pair t _ own (r j).deref e.deref ht room)
  rw [if_neg (by rintro (c | c | c); exacts [c two, c rfl, c _ (mem_mem S i) rfl]), if_neg (by
    rintro (c | c)
    · exact c rfl
    · rw [deref_val] at c; rw [c] at he; exact value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 (.reveal _) he.symm)] at hb
  have hb := hb (mem S i) (mem_mem S i) rfl
  split at hb
  · rename_i c; exact absurd ⟨.reveal (shown toy fresh s S f hd (mem S i)), rfl, by rw [deref_val, he]; rfl, shown_ok toy hi S _ _⟩ c
  obtain ⟨c, rfl, hc⟩ := hb
  rw [deref_val, deref_val, List.append_assoc] at hc
  have lc : c.deref.length - 4675 = (bytes (r j).val).length := by simp [Slice.length, deref_val, hc, le]
  obtain ⟨_, eq, hq⟩ := spec_imp_exists ((Sg (mem S j)).readPair (k j) _ c.deref (hk j))
  rw [if_neg (by simp [two, Slice.length, deref_val, hc, le]), lc, deref_val, hc, bytes_append, List.take_left, List.drop_left, hr] at hq
  obtain ⟨⟨q, o⟩, rfl, hq, ho⟩ := read_ask (Sg (mem S j)) (k := token toy S f hd (mem S j)) (own_cm toy hi S j) hq
  have lo : o.deref.length = 4675 := by simpa [Slice.length, deref_val, le] using congrArg List.length ho
  obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j)).signPair q _ _ _ _ _ _ _ y.gid n nil nil o.deref hq)
  have st := step_reveal (oracles toy) (group toy fresh) (s (mem S j)) () (token toy S f hd (mem S j)) 0 _ (ask toy fresh s S f hd).sealed [] []
    (by decide) (own_cm toy hi S j)
  simp only [show ∀ k c m r, (fns ℓ).sign k c m r = some 0 from fun _ _ _ _ => rfl, Option.map_some, Option.isSome_some, forall_const] at st
  rw [if_neg (not_not.2 lo), if_neg (not_not.2 ⟨gy, hn, nl, nl⟩)] at hf
  simp only [st.1, st.2, Option.elim_some] at hf
  rw [if_neg (not_not.2 two)] at hf
  obtain ⟨_, ⟨⟩, hf⟩ := hf
  obtain ⟨reply, rfl, h₁⟩ := Tie.Witness.gives hf (signs_all toy hi hz S (mem S j) (onto S (each (by
    rw [hi, if_neg fun e => ne (mem_inj S e), fixed, deref_val, ho, bytes_append, bytes_take, he, (len _).2, fix_append]) (by rw [hi, if_pos rfl]))))
  obtain ⟨_, es, h₂⟩ := spec_imp_exists (Ju.split 2#u16 reply.deref)
  rw [if_neg (by have := congrArg List.length h₁; rw [List.length_append, (len _).1] at this; simp [Slice.length, deref_val] at this ⊢; omega)] at h₂
  obtain ⟨⟨e', m'⟩, rfl, h₂, h₃⟩ := h₂
  replace h₂ : bytes e'.val = revealBytes (shown toy fresh s S f hd (mem S j)) := by rw [h₂, deref_val, bytes_take, h₁, List.take_left' (len _).1]
  replace h₃ : bytes m'.val = signBytes (outs toy fresh s S f hd (mem S j)) := by rw [h₃, deref_val, bytes_drop, h₁, List.drop_left' (len _).1]
  obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy Ju hi S ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he) (by simpa using h₂))
  obtain ⟨m₀, eo, h₄⟩ := sign_step (Sg (mem S i)) hv (g i) (by rw [hi]; exact hg i) (signs_all toy hi hz S (mem S i) fun _ _ => rfl)
  obtain ⟨_, s₁, s₂⟩ := seat j
  obtain ⟨_, s₃, s₄⟩ := seat i
  have pj := Seated.pair s₁ ⟨_, _, _, _, _, _, _, _, _, s₂, room, eb, eq, ef⟩ es
  have pi := Seated.reveal s₃ s₄ ep ez
  have ⟨v, req, hv, e₄, hreq⟩ := sg
  have qi := Seated.revealed pi (by rw [hv]; exact (entry_mem ..).trans (by simp [ne])) e₄ (by rw [deref_val, hreq]; exact (entry_mem ..).symm) eo
  have qj := Seated.paired pj (by rw [hv]; exact (entry_mem ..).trans (by simp))
    (onto S (each (fun _ => congrArg (List.take 48) (by rw [hv]; exact (entry_mem ..).trans (by simp [ne, deref_val]))) fun c => absurd rfl c)) e₄
  exact ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb,
    by simpa [ne] using public' eb, eq,
    ef, by simpa using es, sg, by simpa [ne] using eo, signed_step toy Ju hi S ht' (each (by simpa [ne] using h₄) (by simpa using h₃)),
    by simpa [ne] using pi, by simpa [ne, deref_val] using pj, by simpa [ne] using qi, by simpa using qj⟩
end
theorem runs_at (H : Refines) {ℓ a b r x h w v} (toy : Toy ℓ a b r x h w v) : Runs ℓ := by
  let X := outside (fns ℓ) (oracles toy)
  have hX : Computes (fns ℓ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ℓ) (caps toy)) (description toy)) (by
    have := toy.small
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, -, R, L, K, Y, Sg, Co⟩ := (H _ ℓ toy.mem _ _ hX).2 _ d (names toy) hd
  obtain ⟨fresh, data, mk, hdata⟩ := made toy K Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := Tie.Witness.gives (hy _ rec') (checks toy fresh)
  obtain ⟨J, Ju⟩ := Co y _ hy'
  have (j : Fin ℓ.n) : ∃ x s, session.Signer.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      (∀ S, shareOf s.E s.i S = 0) ∧ R.signer x (group toy fresh) s := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy fresh j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := Tie.Witness.gives h (by rw [hs]; rfl)
    exact ⟨x, s, e, hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have gy := (spec_ok _).1 (K.shows y _ hy').2.1
  exact ⟨X, _, _, _, _, d, hX, names toy, hd, fun _ _ _ _ _ _ => rfl, _, data, y, x, mk, ey, ex, fun S => ⟨mem S, list_mem S,
    usual toy Ju (fun j => Sg _ _ _ (hx j)) hi hs S gy, quiet toy Ju (fun j => Sg _ _ _ (hx j)) hi S gy,
    paired toy Ju (fun j => Sg _ _ _ (hx j)) hi hs S gy⟩⟩
theorem runs (H : Refines) : ∀ ℓ ∈ lines, Runs ℓ := fun _ h => runs_at H (toy h)
end Rime.Tie.OpenTie.Witness
