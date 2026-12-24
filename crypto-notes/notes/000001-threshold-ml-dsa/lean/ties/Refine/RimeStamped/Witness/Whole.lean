import Refine.RimeStamped.Witness.ToyFew
import Refine.RimeStamped.Witness.ToyThree
import Refine.RimeStamped.Witness.Run
import Refine.Rime87.Witness.Whole
import Fips204.Main
/-! # Whole honest runs on the translated code, from key generation to a stamped signature -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Mldsa87.Encoding Stamped Finset
open Common hiding fixed
export MaskedForm.Tie.Witness (outside outside_computes some_slice gives)
export MaskedForm.Tie.Witness.Whole (Text Round Made slice_of entry_of texts_of)
attribute [local irreducible] gaussianSample keyCheckOne cells Wide.intt narrow
set_option linter.unusedSectionVars false

/-- Each choice of functions and streams is computed by some instance of the outside calls. -/
def Met : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ), ∃ X : rime.Ext, Computes (X := X) φ O
theorem met : Met := fun φ _ _ O => ⟨outside φ O, outside_computes φ O⟩
/-- The signers x and the coordinator run a session on the group y. Each message passes as it was sent, each call returns its
value, and the last call gives a signature that verify_stamped accepts under the group's key. -/
def Session [rime.Ext] {n : ℕ} (y : group.Group) (x : Fin n → session.Signer) : Prop := ∃ f S salts ctx msg,
  ∃ (o o' : Fin n → _) (k : Fin n → _) (b : Fin n → _) (q : Fin n → _), ∃ m c e a r₁ r₂ r₃ : Fin n → Text, ∃ v₁ v₂ v₃ v₄ w₁ w₂ w₃ next t₁ t₂ t₃ t₄ sig pk,
  (∀ j, session.Signer.offer (x j) f = ok (o j, m j)) ∧ v₁.val = .ofFn m ∧ batch.Batch.begin y S v₁ salts = ok (.Ok (t₁, w₁)) ∧ w₁.val = .ofFn r₁ ∧
  (∀ j, once.Signer.commit_once (x j) (o j) (r₁ j).deref f = ok (.Ok (k j, o' j, c j))) ∧ v₂.val = .ofFn c ∧
  batch.Batch.committed t₁ y v₂ = ok (.Ok (t₂, next)) ∧ batch.Listed.bind t₂ = ok w₂ ∧ w₂.val = .ofFn r₂ ∧
  (∀ j, once.Signer.bind (x j) (k j) (r₂ j).deref = ok (.Ok (b j, e j))) ∧ v₃.val = .ofFn e ∧ batch.Listed.bound t₂ y v₃ = ok (.Ok t₃) ∧
  batch.Ready.sign t₃ y ctx msg = ok (.Ok (t₄, w₃)) ∧ w₃.val = .ofFn r₃ ∧
  (∀ j, once.Signer.ask (x j) (b j) (r₃ j).deref = ok (.Ok (q j)) ∧ once.Signer.sign_once (x j) (q j) y.gid S ctx msg = ok (.Ok (a j))) ∧
  v₄.val = .ofFn a ∧ batch.Signing.signed t₄ y v₄ = ok (.Ok (some sig)) ∧
  group.Group.public_key y = ok pk ∧ once.verify_stamped pk ctx msg sig.deref = ok true
/-- At the row ρ, and at functions and a description that meet the premises of the claims, all parties make a key and recover
their shares, and each signer set signs. -/
def Signs (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (X : rime.Ext) (φ : Fns) (κ : Caps ρ.n) (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8),
  Computes φ O ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧ ∃ (s : Fin ρ.n → _) (data : Text) (y : group.Group) (x : Fin ρ.n → _),
    Made d s data ∧ group.group d data.deref = ok (.Ok y) ∧ (∀ j, session.Signer.recover (s j) d data.deref = ok (.Ok (x j))) ∧
      ∀ S : SignerSet (G φ κ), ∃ m : Fin ρ.t → Fin ρ.n, listOf S.1 = .ofFn m ∧ Session y (x ∘ m)

/-! ## Lists of messages -/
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
include S in
theorem few (h : ρ.n ≤ 5) : ρ.t ≤ 5 := S.2.symm.le.trans ((card_le_univ _).trans (by simpa using h))
end

/-! ## Key generation -/
section
variable [rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p d} {R : Links φ κ} (K : Keys O p d R) (Y : Relays O p d R)
include K Y
theorem round_step (small : ρ.n ≤ 5) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
    (hy : R.relay y t) (ha : ∀ j, R.run j (s j) (a j) (a' j)) (hm : ∀ j, t.Takes j h (bytes (m j).val)) (hc : t.close O p h = .ok t')
    (hf : ∀ j, Fits j (roundOf (a' j)) (h.reply j)) {out : Fin ρ.n → _}
    (ho : ∀ j, run O () (Model.round tests p (s j) j (a' j) (h.reply j)) = some (out j)) :
    ∃ y' next, Round y y' m a next ∧ R.relay y' t' ∧ ∀ j, match next j, out j with
      | .Round b c, (e, some b') => bytes c.val = messageBytes e ∧ R.run j (s j) b b'
      | .Certified c, (e, none) => bytes c.val = messageBytes e
      | _, _ => False := by
  obtain ⟨v, hv, l⟩ := slice_of (small.trans (by decide)) m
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
theorem round_on (small : ρ.n ≤ 5) {s : Fin ρ.n → Key} {y t t'} {a : Fin ρ.n → _} {a' : Fin ρ.n → _} {m : Fin ρ.n → Text} (h : Heard φ κ)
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
theorem made [rime.Ext] {ρ : Row} {a b a' b'} (toy : Toy ρ a b a' b') (hρ : ρ ∈ served) {d R} (K : Keys (oracles toy) (description toy) d R)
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
  obtain ⟨y₁, a₂, m₂, s₁, hy₁, hm₂, ha₂⟩ := round_on K Y (small toy) (m := fun j => (z j).2) (.one (e₁ toy 0)) hy₀ (fun j => (h₀ j).2)
    (fun j => ⟨shaped₁ toy 0 j, (h₀ j).1.symm⟩) (by rw [Board.close, blame₁]; rfl) (fun _ => ⟨rfl, shaped₁ toy 0⟩) (step₁ toy 0)
  obtain ⟨y₂, a₃, m₃, s₂, hy₂, hm₃, ha₃⟩ := round_on K Y (small toy) (.two fun j => (e₂ toy 0 j, 0)) hy₁ ha₂ (fun j => (hm₂ j).symm)
    (by rw [Board.close]; erw [blame₂]; rfl) (fun _ => rfl) (step₂ toy 0)
  obtain ⟨y₃, a₄, m₄, s₃, hy₃, hm₄, ha₄⟩ := round_on K Y (small toy) (.three (e₃ toy 0) (parcel toy 0)) hy₂ ha₃
    (fun j => ⟨shaped₃ toy 0 j, fun l _ => parcel_length toy 0 j l, (hm₃ j).symm⟩) rfl (fits₃ toy 0) (step₃ toy 0)
  obtain ⟨y₄, next, s₄, hy₄, hn⟩ := round_step K Y (small toy) (t' := .five (vw₄ toy 0) (publics toy 0)) (.four (e₄ toy 0)) hy₃ ha₄
    (fun j => ⟨shaped₄ toy 0 j, (hm₄ j).symm⟩) (by rw [Board.close]; erw [blame₄ toy 0 hρ]; rfl) (fun _ => ⟨rfl, shaped₄ toy 0⟩) (step₄ toy 0 hρ)
  have (j : Fin ρ.n) : ∃ c, next j = .Certified c ∧ bytes c.val = certBytes ((record toy 0).certifications j) := by
    have := hn j; revert this; cases next j
    exacts [False.elim, fun h => ⟨_, rfl, h⟩]
  choose c en hc using this
  obtain ⟨u, hu, l⟩ := slice_of ((small toy).trans (by decide)) c
  obtain ⟨r, e₅, h₅⟩ := spec_imp_exists (Y.finish y₄ _ u hy₄)
  dsimp only at h₅
  rw [if_neg (not_not.2 l)] at h₅
  obtain ⟨data, rfl, hd⟩ := h₅.2 (record toy 0).certifications fun j => by
    rw [hu]; erw [entry_of]; exact ⟨box_length toy 0 j, (hc j).symm, rfl⟩
  exact ⟨0, data, ⟨f, _, a₂, a₃, a₄, _, m₂, m₃, m₄, c, y₀, y₁, y₂, y₃, y₄, u, fun j => (e₀ j).trans (by rw [ez]), ey, s₁, s₂, s₃,
    funext en ▸ s₄, hu, e₅⟩, hd⟩

/-! ## A session -/
section
variable [rime.Ext] {ρ : Row} {a b a' b'} (toy : Toy ρ a b a' b') {fresh : Key} {R : Links (fns ρ) (caps toy)} {y}
  (Co : Coordinates (oracles toy) R y (group toy fresh)) {x : Fin ρ.n → _} {s : Fin ρ.n → Held (G (fns ρ) (caps toy))}
  (Sg : ∀ j, StampedTie.Signs (oracles toy) R (x j) (group toy fresh) (s j)) (hi : ∀ j, (s j).i = j) (hz : ∀ j S, shareOf (s j).E (s j).i S = 0)
  (S : SignerSet (G (fns ρ) (caps toy)))
omit [rime.Ext] in
/-- An honest signer answers each attempt. -/
theorem step_signs {g x} (hx : ∀ S, shareOf x.E x.i S = 0) {k : Token ρ ((fns ρ).world87 (caps toy))} (hk : Drawn a b a' b' k.body) {c} {q : Asked ρ}
    (hq : q.ctx = [] ∧ q.msg = []) (ho : Opens (oracles toy) g c q k.S) {δ : Type} (v : δ) :
    step (oracles toy) g x v (q.req k.u) ⟨none, some (k, some c)⟩ =
      (some fun _ => some (resp toy k.S x.i), ⟨none, none⟩, notesAt (oracles toy) g x k c q) := by
  rw [step_sign _ _ _ _ _ _ _ (by rw [hq.1]; decide) (by rw [hq.2]; exact Nat.zero_le _), if_pos ⟨ho, passes toy⟩,
    if_neg (by rw [quits]; exact Bool.eq_false_iff.1 (stays toy _ _)), funext (answered toy hx hk)]
set_option maxRecDepth 20000 in
include Co Sg hi hz in
theorem session (hA : Assembles) (V : Verifies (oracles toy)) {pk} (ek : group.Group.public_key y = ok pk)
    (hpk : bytes pk.val = (group toy fresh).pk.encode) (named : dig y.gid = (group toy fresh).gid) : Session y (x ∘ mem S) := by
  let f := Array.repeat 48#usize 0#u8
  let O := oracles toy; let g := group toy fresh
  have few := few S (small toy)
  have := fun j => spec_imp_exists ((Sg (mem S j)).offer f)
  choose z eo hd₀ _ hm ho using this
  obtain ⟨v₁, hv₁, l₁⟩ := slice_of (few.trans (by decide)) fun j => (z j).2
  obtain ⟨salts, hsalt, l₀⟩ := slice_of (few.trans (by decide)) fun _ : Fin ρ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ρ.n ≤ 16 by have := small toy; omega))
  obtain ⟨r, eb, -, hb⟩ := spec_imp_exists (Co.begin ⟨.ofNatLT _ lt⟩ v₁ salts)
  have hb := hb S rfl
  rw [if_neg (by simp [l₀]), OnValues, if_neg (by simp [l₁]), none_named S fun j => by rw [hv₁, entry_mem, hm]; simp] at hb
  obtain ⟨⟨t₁, w₁⟩, rfl, hw₁, ht₁⟩ := hb
  generalize hh : (fun j => fix 64 (entry v₁.val (listOf S.1) j)) = hd at ht₁
  obtain rfl : hd₀ = fun j => hd (mem S j) := funext fun j => by rw [← hh, hv₁]; dsimp only; rw [entry_mem, hm, fix_B]
  obtain ⟨r₁, e₁, h₁⟩ := texts_of (f := fun j => commitRequestBytes (hd (mem S j)) 0 S) (hw₁.trans (by
    rw [hv₁, hsalt]; exact List.ext_getElem (by simp) fun i _ _ => by simp [hm, commitRequestBytes]; exact bytes_arr 32#usize 0))
  choose w ew hw using fun j => drawn toy (s j) (tauAt O g (s j) (hd j) 0 S)
  let tk (j) := tokenAt O g (s j) (hd j) 0 S (w j)
  have (j : Fin ρ.t) : ∃ k o' c, once.Signer.commit_once (x (mem S j)) (z j).1 (r₁ j).deref f = ok (.Ok (k, o', c)) ∧
      bytes c.val = commitBytes ((tk (mem S j)).cm, shown g.A (w (mem S j)), hs O (.handle (seed f))) ∧ R.drawn g (s (mem S j)) k (tk (mem S j)) := by
    have m : (s (mem S j)).i ∈ S.1 := by rw [hi]; exact mem_mem S j
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem S j)).commit _ _ (r₁ j).deref f (ho j))
    have h := h _ 0 S m (by rw [deref_val, h₁])
    rw [if_neg (not_not.2 rfl), step_commit _ _ _ _ _ _ _ m, ew] at h
    obtain ⟨⟨k, o', c⟩, rfl, h1, -, _, ⟨⟩, h2⟩ := h
    exact ⟨k, o', c, e, h1, h2⟩
  choose k o' c ec hc hk using this
  obtain ⟨v₂, hv₂, l₂⟩ := slice_of (few.trans (by decide)) c
  obtain ⟨r, e₂, h₂⟩ := spec_imp_exists (Co.committed t₁ S hd v₂ ht₁)
  rw [OnValues, if_neg (by simp [l₂]), hv₂, none_named S fun j n => n ⟨_, (entry_mem ..).trans (hc j)⟩] at h₂
  obtain ⟨⟨t₂, next⟩, rfl, -, ht₂⟩ := h₂ (fun j => ((tk j).cm, shown g.A (w j), hs O (.handle (seed f)))) (onto S fun j => (entry_mem ..).trans (hc j))
  generalize hcb : (⟨fun j => (tk j).cm, totalOf S fun j => shown g.A (w j)⟩ : Batch ρ) = cb at ht₂
  have cm (j) : cb.cms j = (tk j).cm := by rw [← hcb]
  obtain ⟨w₂, e₃, hw₂⟩ := spec_imp_exists (Co.bind t₂ S hd cb ht₂)
  obtain ⟨r₂, er₂, hr₂⟩ := texts_mem S hw₂
  have (j : Fin ρ.t) : ∃ b e, once.Signer.bind (x (mem S j)) (k j) (r₂ j).deref = ok (.Ok (b, e)) ∧ bytes e.val = (tk (mem S j)).sd.bytes ∧
      R.bound g (s (mem S j)) b (tk (mem S j)) cb := by
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem S j)).bind _ _ (r₂ j).deref (hk j))
    have h := h (tk (mem S j)).u cb (by rw [deref_val, hr₂]; rfl)
    rw [if_neg (not_not.2 rfl), step_bind, if_pos (by rw [hi, cm])] at h
    obtain ⟨⟨b, m⟩, rfl, h1, h2⟩ := h
    exact ⟨b, m, e, h1, h2⟩
  choose bd e ed he hbd using this
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of (few.trans (by decide)) e
  obtain ⟨r, e₄, h₄⟩ := spec_imp_exists (Co.bound t₂ S hd cb v₃ ht₂)
  generalize hsd : (fun j => fix 48 (entry v₃.val (listOf S.1) j)) = sd at h₄
  have op : ∀ j ∈ S.1, (hs O (.commit g.gid j (sd j))).1 = cb.cms j := onto S fun j => by
    rw [← hsd, hv₃]; dsimp only; rw [entry_mem, he, fix_B, cm]; conv_lhs => rw [← hi (mem S j)]
    rfl
  simp only [show ∀ j, fix 48 (entry v₃.val (listOf S.1) j) = sd j from congrFun hsd] at h₄
  rw [OnValues, if_neg (by simp [l₃]), none_named S fun j n => n (by rw [hv₃, entry_mem, he, length_B]), Option.elim_none, OnValues,
    if_neg (by simp [l₃]), none_named S fun j n => n (op _ (mem_mem S j))] at h₄
  obtain ⟨t₃, rfl, ht₃⟩ := h₄
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  have ln : nil.length = 0 := by simpa using congrArg List.length hn
  obtain ⟨r, e₅, h₅⟩ := spec_imp_exists (Co.sign t₃ S hd cb sd nil nil ht₃ (by rw [Room, ln]; scalar_tac))
  dsimp only at h₅
  rw [if_neg (by omega), hn, show List.range (2 ^ 16) = 0 :: (List.range (2 ^ 16)).tail from (List.cons_head_tail (by simp)).symm.trans (by simp),
    List.find?_cons_of_pos (by exact decide_eq_true (passes toy))] at h₅
  obtain ⟨⟨t₄, w₃⟩, rfl, hw₃, ht₄⟩ := h₅
  generalize hq : (⟨sd, counter 0, [], []⟩ : Asked ρ) = q at hw₃ ht₄
  have q0 : q.ctx = [] ∧ q.msg = [] := by rw [← hq]; exact ⟨rfl, rfl⟩
  obtain ⟨r₃, er₃, hr₃⟩ := texts_mem S hw₃
  have (j : Fin ρ.t) : ∃ u m, once.Signer.ask (x (mem S j)) (bd j) (r₃ j).deref = ok (.Ok u) ∧
      once.Signer.sign_once (x (mem S j)) u y.gid ⟨.ofNatLT _ lt⟩ nil nil = ok (.Ok m) ∧
      bytes m.val = answerBytes fun _ : Fin ρ.K => some (resp toy S (mem S j)) := by
    have st : step O g (s (mem S j)) () (q.req (tk (mem S j)).u) _ = _ :=
      step_signs toy (hz (mem S j)) (k := tk (mem S j)) (hw _) q0 (c := cb) (by rw [← hq]; exact op) ()
    obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg (mem S j)).ask _ _ _ (r₃ j).deref (hbd j))
    have h := h (tk (mem S j)).u q ⟨by rw [q0.1]; decide, by rw [deref_val, hr₃]; rfl⟩
    rw [if_neg (not_not.2 rfl), st] at h
    obtain ⟨u, rfl, hu⟩ := h
    obtain ⟨r, e', h⟩ := spec_imp_exists ((Sg (mem S j)).sign u _ _ _ y.gid ⟨.ofNatLT _ lt⟩ nil nil hu)
    rw [if_neg (not_not.2 ⟨named, rfl, hn.trans q0.1.symm, hn.trans q0.2.symm⟩), st] at h
    obtain ⟨_, ⟨⟩, m, rfl, hm⟩ := h
    exact ⟨u, m, e, e', by rw [hm, hi]; rfl⟩
  choose u an eu ea ha using this
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of (few.trans (by decide)) an
  obtain ⟨r, e₆, h₆⟩ := spec_imp_exists (Co.signed t₄ S cb q v₄ ht₄)
  rw [OnValues, if_neg (by simp [l₄]), hv₄, none_named S fun j n => n ⟨_, (entry_mem ..).trans (ha j),
    fun k _ => Option.isSome_iff_exists.2 (picked toy k)⟩] at h₆
  obtain ⟨out, rfl, ho'⟩ := h₆ (fun j _ => some (resp toy S j)) (onto S fun j => (entry_mem ..).trans (ha j))
  have : (out.map (bytes ·.val)).isSome := by
    have K := (sizes ρ toy.mem).2.2.2.1
    obtain ⟨p, σ, h1, -, h2⟩ := signs toy (y := q) hA w (fun j _ => hw j) (c := cb) (by rw [← hcb]) q0.1 ⟨0, by omega⟩
    rw [ho', Option.isSome_map]
    refine List.findSome?_isSome_iff.2 ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
    rw [if_pos fun _ _ => Option.isSome_some, h1, Option.bind_some]
    exact Option.isSome_of_eq_some h2
  obtain ⟨sig, rfl⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
  obtain ⟨σ, h1, h2⟩ := Option.map_eq_some_iff.1 ho'.symm
  replace h2 : (digestOf O g S cb q).bytes ++ q.ctr.bytes ++ σ = bytes sig.val := h2
  have acc : Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode q.msg σ (stamped O g S cb q) = some (some true) := by
    obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h1
    rw [if_pos fun _ _ => Option.isSome_some] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
  have lσ : σ.length = 4627 := by
    by_contra n
    have l87 : Fips204.ml87.sigLen = 4627 := congrArg (·.2.2) Fips204.Main.lengths.2.2
    unfold Fips204.verify Fips204.verifyInternal Fips204.verifyMu at acc
    split at acc
    · cases acc
    · rw [if_pos (.inr (by rw [l87]; exact n))] at acc; cases acc
  have l66 : ((digestOf O g S cb q).bytes ++ q.ctr.bytes).length = 66 := by rw [List.length_append, length_B, length_B]
  obtain ⟨r, e₇, h₇⟩ := spec_imp_exists (V pk nil nil sig.deref)
  obtain rfl : r = true := h₇.2 ⟨by
      have := congrArg List.length h2; rw [List.length_append, l66, lσ, Rust.bytes_length] at this; rw [Slice.length, deref_val, ← this],
    by omega, by rw [deref_val, ← h2, List.drop_left' l66, List.take_left' l66, hpk, hn]; rw [stamped, q0.1, q0.2] at acc; exact acc⟩
  exact ⟨f, _, salts, nil, nil, _, o', k, bd, u, _, c, e, an, r₁, r₂, r₃, v₁, v₂, v₃, v₄, w₁, w₂, w₃, next, t₁, t₂, t₃, t₄, sig, pk, eo, hv₁, eb, e₁, ec,
    hv₂, e₂, e₃, er₂, ed, hv₃, e₄, e₅, er₃, fun j => ⟨eu j, ea j⟩, hv₄, e₆, ek, e₇⟩
end
theorem signs_at (h : Refines) (hA : Assembles) {ρ : Row} {a b a' b'} (toy : Toy ρ a b a' b') : Signs ρ := by
  have hρ := toy.mem
  let X := outside (fns ρ) (oracles toy)
  have hX : Computes (fns ρ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (by
    have := small toy
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, R, K, Y, Sg, Co⟩ := (h _ ρ hρ _ _ hX).2.2.2.2 _ d (names toy) hd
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
  obtain ⟨pk, ek, hpk⟩ := spec_imp_exists (K.shows y _ hy').1
  exact ⟨hρ, X, _, _, _, _, d, hX, names toy, hd, _, data, y, x, mk, ey, ex, fun S => ⟨mem S, list_mem S,
    session toy (Co y _ hy') (fun j => Sg _ _ _ (hx j)) hi hs S hA (h _ ρ hρ _ _ hX).2.2.2.1 ek hpk
      ((spec_ok y.gid).1 (K.shows y _ hy').2.1)⟩⟩
/-- The runs: 2 of 2, 2 of 3 and 3 of 4. -/
def Runs : Prop := Signs rowTwo ∧ Signs rowFew ∧ Signs rowThree
theorem runs (h : Refines) (hA : Assembles) : Runs := ⟨signs_at h hA toyTwo, signs_at h hA toyFew, signs_at h hA toyThree⟩
end Rime.Mldsa87.StampedTie.Witness
