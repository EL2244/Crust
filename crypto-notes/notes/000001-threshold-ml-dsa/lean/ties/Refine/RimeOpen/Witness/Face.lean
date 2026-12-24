import Refine.RimeOpen.Witness.Whole
import Refine.RimeOpen.Statement.Face
import Refine.RimeOpen.Proof.Fair
/-! # Whole runs on the public calls of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie.Witness
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Finset
open Common hiding fixed
open Rime.Tie.Witness (outside outside_computes some_slice)
open Rime.Tie.Witness.Whole (Made slice_of)
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt floorOn

/-! ## The run. The list of the parties is order, the signers are x, and no j is the number of signer j. -/
section
variable [rime.Ext] {n : ℕ} (y : group.Group) (order : Slice U16) (x : Fin n → OpenSigner) (no : Fin n → ℕ)
abbrev silence : Text := alloc.vec.Vec.new U8
/-- In place of the reply m j stand bytes that are not empty, and that end with the first 64 or differ from m j there. The call refuses, and the
coordinator stays k. -/
def Unheard {α : Type} (call : Slice Text → Result (Res α × OpenCoordinator)) (m : Fin n → Text) (k : OpenCoordinator) : Prop :=
  ∀ j (b : Text) (v : Slice Text), b.val ≠ [] → b.val.length ≤ 64 ∨ b.val.take 64 ≠ (m j).val.take 64 → v.val = .ofFn (Function.update m j b) →
    call v = ok (.Err .Refused, k)
/-- A batch is open, so offer and begin refuse and change nothing. -/
def Busy (k : OpenCoordinator) : Prop := k.is_open = ok true ∧ (∀ names, k.offer y names = ok (.Err .Refused, k)) ∧
  ∀ (v : Slice Text) salts, (∀ b ∈ v.val, Room b.val.length) → k.begin y v salts = ok (.Err .Refused, k)
/-- No batch is open, the suspects are s, and the list is l. -/
def Left (k : OpenCoordinator) (s : ℕ) (l : List ℕ) : Prop :=
  k.is_open = ok false ∧ ∃ q o, k.suspects = ok q ∧ q.val = s ∧ k.order = ok o ∧ nats o.val = l
/-- The list with the party i at its end. -/
def last (i : ℕ) : List ℕ := (nats order.val).filter (· ≠ i) ++ [i]
/-- The replies a give a signature. The list stays. The next offer asks nobody, since the handles from Commit wait, and begin opens a batch on them. -/
def Done (k : OpenCoordinator) (a : Fin n → Text) : Prop := ∃ v sig k', v.val = .ofFn a ∧ k.signed y v = ok (.Ok (some sig), k') ∧
  Left k' 0 (nats order.val) ∧ ∃ names w k'', k'.offer y names = ok (.Ok w, k'') ∧ (w.val = .ofFn fun _ : Fin n => silence) ∧
    ∃ salts q k₃, k''.begin y w.deref salts = ok (.Ok q, k₃) ∧ k₃.is_open = ok true
/-- Between offer and begin a second offer is refused. If the host drops signer i there, begin refuses its reply m i, and on an empty reply it names i as the
suspect. -/
def Dropped (k : OpenCoordinator) (m : Fin n → Text) : Prop := (∀ names, k.offer y names = ok (.Err .Refused, k)) ∧
  ∀ i, ∃ (s : U16) (v₀ v : Slice Text), ∃ k' salts k'', s.val = 2 ^ (no i - 1) ∧ k.forget s = ok k' ∧ v₀.val = .ofFn m ∧
    k'.begin y v₀ salts = ok (.Err .Refused, k') ∧ v.val = .ofFn (Function.update m i silence) ∧ k'.begin y v salts = ok (.Err .Nobody, k'') ∧
    Left k'' (2 ^ (no i - 1)) (last order (no i))
section
variable (c : Fin n → open.OpenCommitted) (k : OpenCoordinator) (r : Fin n → Text) (S : U16) (ctx msg : Slice U8)
/-- All reveal and sign, and the coordinator gives a signature. An empty reply at Reveal ends the batch with its signer as the suspect. The value lie
behind the head of a reply at Sign convicts its signer. Both go to the end of the list. -/
def FaceUsual (lie : Bytes) : Prop := ∃ (z : Fin n → _) (e g a : Fin n → Text), ∃ k',
  (∀ j, ∃ p, (x j).read_reveal (c j) (r j).deref = ok (.Ok p) ∧ (x j).reveal p y.gid S ctx msg = ok (.Ok (z j, e j))) ∧
  Unheard (k.revealed y) e k ∧ Witness.Whole.Step (k.revealed y) e g k' ∧ (∀ j, (x j).sign (z j) (g j).deref = ok (.Ok (a j))) ∧
  Unheard (k'.signed y) a k' ∧ Done y order k' a ∧ ∀ i,
    (∃ v k₁, v.val = .ofFn (Function.update e i silence) ∧ k.revealed y v = ok (.Err .Nobody, k₁) ∧ Left k₁ (2 ^ (no i - 1)) (last order (no i))) ∧
    ∃ (b : Text) (v : Slice Text) (l : U16), ∃ k₂, bytes b.val = (bytes (a i).val).take 64 ++ lie ∧ v.val = .ofFn (Function.update a i b) ∧ l.val = no i ∧
      k'.signed y v = ok (.Err (.Party l), k₂) ∧ Left k₂ 0 (last order (no i))
/-- The order for two signers: i reveals first, the peer j answers Reveal and Sign at once and gets no Sign request, and i signs. -/
def FacePaired : Prop := ∃ i j, ∃ (own : U16), ∃ p z e b k₁ q reply, ∃ (g : Fin n → Text), ∃ k₂ a, i ≠ j ∧ own.val = no i ∧
  (x i).read_reveal (c i) (r i).deref = ok (.Ok p) ∧ (x i).reveal p y.gid S ctx msg = ok (.Ok (z, e)) ∧
  k.request_pair y own e.deref = ok (.Ok b, k₁) ∧ (x j).read_pair (c j) b.deref = ok (.Ok q) ∧
  (x j).reveal_and_sign q y.gid S ctx msg = ok (.Ok reply) ∧ Witness.Whole.Step (k₁.revealed y) (Function.update (fun _ => silence) j reply) g k₂ ∧
  g j = silence ∧ (x i).sign z (g i).deref = ok (.Ok a) ∧ Done y order k₂ (Function.update (fun _ => silence) i a)
end
/-- A new coordinator, Offer (at which Dropped holds), Commit and the Reveal requests, after which P holds. -/
def FaceOpens (P : (Fin n → open.OpenCommitted) → OpenCoordinator → (Fin n → Text) → U16 → Slice U8 → Slice U8 → Prop) : Prop :=
  ∃ f S names salts ctx msg aud, ∃ (o o' : Fin n → _) (c : Fin n → _) (q₀ m q e r : Fin n → Text), ∃ k₀ w₀ k₁ k₂ v k₃ w k₄,
  OpenCoordinator.new y order = ok (.Ok k₀) ∧ k₀.signers = ok S ∧ k₀.offer y names = ok (.Ok w₀, k₁) ∧ w₀.val = .ofFn q₀ ∧
  (∀ j, (x j).offer (q₀ j).deref f = ok (.Ok (o j, m j))) ∧ Dropped y order no k₁ m ∧ Witness.Whole.Step (k₁.begin y · salts) m q k₂ ∧ Busy y k₂ ∧
  (∀ j, (x j).commit (o j) (q j).deref f = ok (.Ok (c j, o' j, e j))) ∧ Unheard (k₂.committed y) e k₂ ∧ v.val = .ofFn e ∧
  k₂.committed y v = ok (.Ok (), k₃) ∧ k₃.reveal y ctx msg aud = ok (.Ok w, k₄) ∧ w.val = .ofFn r ∧ Busy y k₄ ∧ P c k₄ r S ctx msg
end
/-- At functions and a description that meet the premises of the claims, all parties make a key and recover as signers of the open form. On each list
of the parties, the first T then sign, also in the order for two signers. -/
def FaceRuns (ℓ : Line) : Prop := ∃ (X : rime.Ext) (φ : Fns) (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ) (p : Description (G φ κ)) (d : Slice U8),
  Computes φ O ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧ ∃ (s : Fin ℓ.n → _) (data : Text) (y : group.Group) (x : Fin ℓ.n → _),
    Made d s data ∧ group.group d data.deref = ok (.Ok y) ∧ (∀ j, OpenSigner.recover (s j) d data.deref = ok (.Ok (x j))) ∧
      ∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → ∃ (order : Slice U16) (m : Fin ℓ.t → Fin ℓ.n),
        nats order.val = l.map (·.val + 1) ∧ listOf (l.take ℓ.t).toFinset = .ofFn m ∧ let no (j : Fin ℓ.t) := (m j).val + 1
        (FaceOpens y order (x ∘ m) no fun c k r S ctx msg => FaceUsual y order (x ∘ m) no c k r S ctx msg (signBytes (ℓ := ℓ) fun _ => .idle)) ∧
        (ℓ.t = 2 → FaceOpens y order (x ∘ m) no (FacePaired y order (x ∘ m) no))

/-! ## Tables -/
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} {S : SignerSet (G φ κ)} {u : Table ℓ} {α β : Type}
theorem head_length (gid l step q) : (Host.head O gid l step q).length = 64 := Sess.first_length ..
theorem refused_eq {r : Res α} (h : Refuses r .refused) : r = .Err .Refused := by
  obtain ⟨e, rfl, h⟩ := h; cases e <;> simp_all [why]
theorem wrapped_ok {inner : Result (Res α)} {r : Res β} {P z} (h : Wrapped inner r P) (e : inner = ok (.Ok z)) : P z := by
  obtain ⟨r₀, e₀, h⟩ := h; obtain rfl := Result.ok_injective (e.symm.trans e₀); exact h
theorem inner_ok {F k} {inner : Result (Res α × OpenSession)} {r : Res β} {P z x} (h : Inner F k u inner r P) (e : inner = ok (.Ok z, x)) : P z x := by
  obtain ⟨r₀, x₀, e₀, h⟩ := h; cases Result.ok_injective (e.symm.trans e₀); exact h
theorem inner_err {F k} {inner : Result (Res α × OpenSession)} {r : Res β} {P a x} (h : Inner F k u inner r P) (e : inner = ok (.Err a, x)) :
    r = .Err a ∧ Failed F k u a x := by
  obtain ⟨r₀, x₀, e₀, h⟩ := h; cases Result.ok_injective (e.symm.trans e₀); exact h
/-- The reply M of party j carries the value m. -/
def Carries (O : Oracles φ κ) (g : Group (G φ κ)) (j : Fin ℓ.n) (M : Text) (m : Bytes) : Wait → Prop
  | .due step q => bytes M.val = Host.head O g.gid (j.val + 1) step q ++ m ∧ m ≠ [] ∨ M.val = [] ∧ m = []
  | .held z => M.val = [] ∧ m = z
theorem order_all (l : List (Fin ℓ.n)) : (l.filter (· ∉ (∅ ∪ ∅ : Finset (Fin ℓ.n))) ++ l.filter (· ∈ (∅ ∪ ∅ : Finset (Fin ℓ.n)))) = l := by simp
theorem order_last {l : List (Fin ℓ.n)} (h : l.Perm (List.finRange _)) {order : Slice U16} (ho : nats order.val = l.map (·.val + 1)) (i : Fin ℓ.n)
    {P : Finset (Fin ℓ.n)} (hP : P = {i}) : (l.filter (· ∉ P) ++ l.filter (· ∈ P)).map (·.val + 1) = last order (i.val + 1) := by
  subst hP
  have one : l.filter (· ∈ ({i} : Finset (Fin ℓ.n))) = [i] := by
    have := (h.nodup_iff.2 (List.nodup_finRange _))
    have m : i ∈ l := h.mem_iff.2 (List.mem_finRange i)
    rw [List.filter_congr (q := (· == i)) fun a _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_singleton, beq_iff_eq], List.filter_beq, List.count_eq_one_of_mem this m]; rfl
  rw [last, ho, one, List.map_append, List.filter_map]
  congr 2
  exact List.filter_congr fun a _ => by simp [Fin.ext_iff]
theorem parts_one {s : U16} {i : Fin ℓ.n} (h : s.val = 2 ^ i.val) : parts ℓ s = {i} := by
  ext j; simp only [parts, mem_filter, mem_univ, true_and, h, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
  exact ⟨fun e => (Fin.ext e).symm, fun e => by rw [e]⟩
variable (hS : u.signers = S.1)
include hS
theorem slot_mem (M : Fin ℓ.t → Text) (j) : u.slot (.ofFn M) (mem S j) = bytes (M j).val := by rw [Table.slot, hS]; exact entry_mem S M j
theorem hears {w} (hw : u.waits = some w) {M : Fin ℓ.t → Text} {m : Fin ℓ.t → Bytes} (h : ∀ j, Carries O g (mem S j) (M j) (m j) (w (mem S j))) :
    u.Fits O g (.ofFn M) ∧ ∀ j, u.value (.ofFn M) (mem S j) = m j := by
  refine ⟨⟨by simp [hw], hS ▸ onto S fun j => ?_⟩, fun j => ?_⟩
  · have h := h j
    rw [slot_mem hS]
    cases e : w (mem S j) with
    | held z => rw [e] at h; exact .inl (by rw [h.1]; rfl)
    | due step q =>
      rw [e] at h
      refine h.symm.imp (fun a => by rw [a.1]; rfl) fun a => ⟨hS ▸ mem_mem S j, w, hw, step, q, e, ?_, _, a.1.symm⟩
      rw [a.1, List.length_append, head_length]; have := List.length_pos_iff.2 a.2; omega
  · have h := h j
    rw [Table.value, hw, Option.elim_some, slot_mem hS]
    cases e : w (mem S j) with
    | held z => rw [e] at h; exact h.2.symm
    | due step q =>
      rw [e] at h
      rcases h with a | a
      · rw [a.1]; exact List.drop_left' (head_length ..)
      · rw [a.1, a.2]; rfl
theorem lists_eq {v : List Text} {f} (h : u.Lists v f) {m : Fin ℓ.t → Text} (e : ∀ j, f (mem S j) = bytes (m j).val) : v = .ofFn m := by
  rw [Table.Lists, hS] at h
  obtain ⟨q, rfl, hq⟩ := texts_mem S h
  exact congrArg _ (funext fun j => alloc.vec.Vec.ext _ _ (bytes_injective ((hq j).trans (e j))))
theorem holds_eq {z} (hw : u.waits = some z) {w v : Slice Text} {f} (h : u.Holds w f) {m : Fin ℓ.t → Text} (hv : v.val = .ofFn m)
    (e : ∀ j, f (mem S j) = bytes (m j).val) : w = v := by
  rw [Table.Holds, hw, if_pos (by rfl)] at h
  exact Slice.ext _ _ ((lists_eq hS h e).trans hv.symm)
theorem unheard [rime.Ext] {w} (hw : u.waits = some w) {M : Fin ℓ.t → Text} {step} {q m : Fin ℓ.t → Bytes} (e : ∀ j, w (mem S j) = .due step (q j))
    (hM : ∀ j, bytes (M j).val = Host.head O g.gid ((mem S j).val + 1) step (q j) ++ m j) {k} {call : Slice Text → Result (Res α × OpenCoordinator)}
    {P : _ → _ → _ → _} (hc : ∀ v, call v ⦃ r k' => Turn O g k u v r k' (P v r k') ⦄) : Unheard call M k := fun j b v h1 h2 hv => by
  obtain ⟨⟨r, k'⟩, ec, h⟩ := spec_imp_exists (hc v)
  simp only [uncurry', Turn] at h
  suffices f : ¬ u.Fits O g v.val by rw [if_pos (.inr f)] at h; rw [ec, refused_eq h.1, h.2]
  intro f
  have := f.2 _ (hS ▸ mem_mem S j)
  rw [hv, slot_mem hS, Function.update_self] at this
  rcases this with a | ⟨-, w', hw', step', q', e', l, t, a⟩
  · exact h1 (bytes_injective a)
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  cases (e j).symm.trans e'
  rw [Rust.bytes_length] at l
  refine h2.elim (by omega) fun c => c (bytes_injective ?_)
  rw [bytes_take, bytes_take, ← a, hM, List.take_left' (head_length ..), List.take_left' (head_length ..)]
end
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [rime.Ext] {J F y} (D : DeskFace O g J F y) {k} {u : Table ℓ}
  (h : F k u)
include D h
theorem busy {x} (hb : u.batch = some x) : Busy y k := by
  refine ⟨by rw [(D.shows k u h).2.2.1, hb]; rfl, fun names => ?_, fun v salts hv => ?_⟩
  · obtain ⟨⟨r, k'⟩, e, a⟩ := spec_imp_exists (D.offer k u names h)
    simp only [uncurry'] at a
    rw [if_pos (.inl (by rw [hb]; rfl))] at a
    rw [e, refused_eq a.1, a.2]
  · obtain ⟨⟨r, k'⟩, e, a⟩ := spec_imp_exists (D.begin k u v salts h hv)
    simp only [uncurry'] at a
    rw [if_pos (.inl (by rw [hb]; rfl))] at a
    rw [e, refused_eq a.1, a.2]
theorem left (hb : u.batch = none) {s l} (hs : setNo u.suspects = s) (hl : u.order.map (·.val + 1) = l) : Left k s l := by
  obtain ⟨a, -, b, c, -⟩ := D.shows k u h
  obtain ⟨o, eo, ho⟩ := spec_imp_exists a
  obtain ⟨q, eq, hq⟩ := spec_imp_exists c
  exact ⟨by rw [b, hb]; rfl, q, o, eq, hq.trans hs, eo, ho.trans hl⟩
end

/-! ## The signers -/
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [rime.Ext] {R : Links φ κ} {x : OpenSigner} {a}
  (SF : SignerFace O g R x a)
include SF
theorem offer_face {f o m} (e : open.Signer.open_offer x.x f = ok (.Ok (o, m))) (q : Text) (hq : q.val.length = 32) :
    ∃ M, x.offer q.deref f = ok (.Ok (o, M)) ∧ bytes M.val = Host.head O g.gid (number a.i) .Offer (bytes q.val) ++ bytes m.val := by
  obtain ⟨r, er, h⟩ := spec_imp_exists (SF.offer q.deref f)
  rw [if_neg (by simp [Slice.length, hq])] at h
  obtain ⟨⟨_, M⟩, rfl, rfl, h⟩ := wrapped_ok h e
  exact ⟨M, er, by simpa using h⟩
theorem commit_face {o o₀ f c o' m} (ho : R.offer g a o o₀) (q : Text) (e : open.Signer.open_commit x.x o q.deref f = ok (.Ok (c, o', m))) :
    ∃ M, x.commit o q.deref f = ok (.Ok (c, o', M)) ∧ bytes M.val = Host.head O g.gid (number a.i) .Commit (bytes q.val) ++ bytes m.val := by
  obtain ⟨r, er, h⟩ := spec_imp_exists (SF.commit o q.deref f (.inl ⟨_, ho⟩))
  obtain ⟨⟨_, _, M⟩, rfl, rfl, rfl, h⟩ := wrapped_ok h e
  exact ⟨M, er, by simpa using h⟩
theorem reveal_face {c k p u pick cms padded ctx M id s cx msg z m} (hc : R.committed g a c k) (q : Text) (hq : Room q.deref.length)
    (e₁ : open.Signer.read_open_reveal x.x c q.deref = ok (.Ok p)) (hp : R.request g a p k (.reveal u pick cms padded ctx M))
    (e₂ : open.Signer.open_reveal x.x p id s cx msg = ok (.Ok (z, m))) : ∃ p' E, x.read_reveal c q.deref = ok (.Ok p') ∧
      x.reveal p' id s cx msg = ok (.Ok (z, E)) ∧ bytes E.val = Host.head O g.gid (number a.i) .Reveal (bytes q.val) ++ bytes m.val := by
  obtain ⟨r, er, h⟩ := spec_imp_exists (SF.read c q.deref (.inl ⟨_, hc⟩) hq).1
  obtain ⟨p', rfl, rfl, h⟩ := wrapped_ok h e₁
  obtain ⟨r, er', h'⟩ := spec_imp_exists (SF.reveal p' id s cx msg (.inl ⟨_, _, _, _, _, _, _, hp⟩)).1
  obtain ⟨⟨_, E⟩, rfl, rfl, h'⟩ := wrapped_ok h' e₂
  exact ⟨p', E, er, er', by rw [h', bytes_append, h, deref_val]⟩
theorem pair_face {c k p other u pick cms padded ctx M id s cx msg m} (hc : R.committed g a c k) (q : Text) (hq : Room q.deref.length)
    (e₁ : open.Signer.read_open_pair x.x c q.deref = ok (.Ok (p, other))) (hp : R.request g a p k (.reveal u pick cms padded ctx M))
    (e₂ : open.Signer.open_reveal_and_sign x.x p id s cx msg other.deref = ok (.Ok m)) : ∃ p' E, x.read_pair c q.deref = ok (.Ok p') ∧
      x.reveal_and_sign p' id s cx msg = ok (.Ok E) ∧ bytes E.val = Host.head O g.gid (number a.i) .Pair (bytes q.val) ++ bytes m.val := by
  obtain ⟨r, er, h⟩ := spec_imp_exists (SF.read c q.deref (.inl ⟨_, hc⟩) hq).2
  obtain ⟨⟨p', o⟩, rfl, rfl, rfl, h⟩ := wrapped_ok h e₁
  obtain ⟨r, er', h'⟩ := spec_imp_exists ((SF.reveal p' id s cx msg (.inl ⟨_, _, _, _, _, _, _, hp⟩)).2 o)
  obtain ⟨E, rfl, hE⟩ := wrapped_ok h' e₂
  exact ⟨_, E, er, er', by rw [hE, bytes_append, h, deref_val]⟩
theorem sign_face {z k cn m} (hz : R.revealed g a z k cn) (q : Text) (e : open.Signer.open_sign x.x z q.deref = ok (.Ok m)) :
    ∃ A, x.sign z q.deref = ok (.Ok A) ∧ bytes A.val = Host.head O g.gid (number a.i) .Sign (bytes q.val) ++ bytes m.val := by
  obtain ⟨r, er, h⟩ := spec_imp_exists (SF.sign z q.deref (.inl ⟨_, _, hz⟩))
  obtain ⟨A, rfl, hA⟩ := wrapped_ok h e
  exact ⟨A, er, by simpa using hA⟩
end

/-! ## The coordinator's steps -/
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [rime.Ext] {J y} (Ju : Judges O g J y) (S : SignerSet (G φ κ))
include Ju
/-- The session begins on handles of 64 bytes, and names nobody if one is empty. -/
theorem inner_begin (small : ℓ.n ≤ 5) {m : Fin ℓ.t → Text} (hm : ∀ j, (m j).val = [] ∨ (m j).val.length = 64) : ∃ (n : U16) (v : Slice Text), ∃ salts r,
    n.val = setNo S.1 ∧ v.val = .ofFn m ∧ OpenSession.begin y n v salts = ok r ∧ if ∃ j, (m j).val = [] then r = .Err .Nobody else ∃ z, r = .Ok z := by
  have := usize_big
  obtain ⟨v, hv, lv⟩ := slice_of (few S small) m
  obtain ⟨salts, -, ls⟩ := slice_of (few S small) fun _ : Fin ℓ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ℓ.n ≤ 16 by omega))
  obtain ⟨r, e, -, a⟩ := spec_imp_exists (Ju.begin ⟨.ofNatLT _ lt⟩ v salts fun z hz => by
    rw [hv] at hz; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
    rcases hm j with c | c <;> simp only [Room, c, List.length_nil] <;> omega)
  replace a := a S rfl
  dsimp only at a
  rw [if_neg (by simp [lv, ls]), List.find?_eq_none.2 fun j hj => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ hj); rw [hv, entry_mem]; rcases hm j with c | c <;> simp [c, bytes], Option.elim_none] at a
  refine ⟨_, v, salts, r, rfl, hv, e, ?_⟩
  split
  · next c =>
    obtain ⟨j, c⟩ := c
    rw [if_pos ⟨_, mem_mem S j, by rw [hv, entry_mem, c]; rfl⟩] at a
    obtain ⟨b, rfl, d⟩ := a; cases b <;> simp_all [why]
  · next c =>
    rw [if_neg fun ⟨j, hj, d⟩ => onto S (P := fun j => entry v.val (listOf S.1) j ≠ []) (fun j d => by
      rw [hv, entry_mem] at d; exact c ⟨j, bytes_injective d⟩) j hj d] at a
    exact ⟨_, a.choose_spec.1⟩
end
section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [rime.Ext] {J F y} (D : DeskFace O g J F y)
  {S : SignerSet (G φ κ)} (small : ℓ.t ≤ 5) {k} {u : Table ℓ} (h : F k u) (hS : u.signers = S.1) {w} (hw : u.waits = some w) {t} (hb : u.batch = some t)
  {M m : Fin ℓ.t → Text} (hM : ∀ j, Carries O g (mem S j) (M j) (bytes (m j).val) (w (mem S j))) {v : Slice Text} (hv : v.val = .ofFn m)
include D small h hS hw hb hM hv
omit hw hb hM hv in
theorem offer_desk (hb : u.batch = none) (hw : u.waits = none) (hh : ∀ j, u.handle j = []) : ∃ names w₀ k', ∃ q : Fin ℓ.t → Text, ∃ w, k.offer y names = ok (.Ok w₀, k') ∧
    w₀.val = .ofFn q ∧ (∀ j, (q j).val.length = 32 ∧ w (mem S j) = .due .Offer (bytes (q j).val)) ∧ F k' { u with waits := some w, gone := ∅ } := by
  obtain ⟨names, -, l⟩ := slice_of small fun _ : Fin ℓ.t => arr 32#usize (0 : Key)
  obtain ⟨⟨r, k'⟩, e, a⟩ := spec_imp_exists (D.offer k u names h)
  simp only [uncurry', hh, if_true] at a
  rw [if_neg (by simp [hb, hw, l])] at a
  obtain ⟨⟨w₀, rfl, b⟩, c⟩ := a
  rw [Table.Lists, hS] at b
  obtain ⟨q, eq, hq⟩ := texts_mem S b
  exact ⟨names, w₀, k', q, _, e, eq, fun j => ⟨by rw [← Rust.bytes_length, hq]; exact length_B _, by rw [hq, hS]; rfl⟩, c⟩
omit hb in
theorem begin_face (hb : u.batch = none) (room : ∀ j, Room (M j).val.length) {n : U16} (hn : n.val = setNo S.1) {salts r}
    (e : OpenSession.begin y n v salts = ok r) {V : Slice Text} (hV : V.val = .ofFn M) : ∃ r' k', k.begin y V salts = ok (r', k') ∧
      (∀ t₀ out, r = .Ok (t₀, out) → r' = .Ok out ∧
        F k' { u.keep fun _ => [] with waits := some fun j => .due .Commit (u.slot out.val j), batch := some t₀ }) ∧
      (r = .Err .Nobody → r' = .Err .Nobody ∧ F k' ((u.keep (u.value V.val)).ended ∅ (u.signers.filter fun j => u.value V.val j = []))) := by
  obtain ⟨fits, vals⟩ := hears hS hw hM
  obtain ⟨⟨r', k'⟩, e', a⟩ := spec_imp_exists (D.begin k u V salts h fun z hz => by
    rw [hV] at hz; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; exact room j)
  simp only [uncurry'] at a
  rw [if_neg (by rw [hb, hV]; simp [fits])] at a
  obtain ⟨z, n', r₀, hz, hn', e₀, b⟩ := a
  obtain rfl := holds_eq hS hw hz hv (hV ▸ vals)
  obtain rfl : n' = n := UScalar.eq_of_val_eq (by rw [hn', hn, hS])
  obtain rfl := Result.ok_injective (e.symm.trans e₀)
  exact ⟨r', k', e', fun _ _ c => by subst c; exact b, fun c => by subst c; exact b⟩
theorem committed_face {out t'} (e : OpenSession.committed t y v = ok (.Ok out, t')) : ∃ V : Slice Text, ∃ k', V.val = .ofFn M ∧
    k.committed y V = ok (.Ok (), k') ∧ F k' { u.keep (u.slot out.val) with waits := none, batch := some t' } := by
  obtain ⟨V, hV, -⟩ := slice_of small M
  obtain ⟨fits, vals⟩ := hears hS hw hM
  obtain ⟨⟨r', k'⟩, e', a⟩ := spec_imp_exists (D.committed k u V h)
  simp only [uncurry', Turn] at a
  rw [if_neg (by rw [hb, hV]; simp [fits])] at a
  obtain ⟨z, hz, b⟩ := a t hb
  obtain rfl := holds_eq hS hw hz hv (hV ▸ vals)
  obtain ⟨rfl, c⟩ := inner_ok b e
  exact ⟨V, k', hV, e', c⟩
omit small hS hw hM hv in
theorem reveal_desk {nil : Slice U8} (hn : nil.length = 0) {aud out t'} (e : OpenSession.reveal t y nil nil aud = ok (.Ok out, t')) :
    ∃ k', k.reveal y nil nil aud = ok (.Ok out, k') ∧ F k' { u with waits := some fun j => .due .Reveal (u.slot out.val j), batch := some t' } := by
  have := usize_big
  obtain ⟨⟨r', k'⟩, e', a⟩ := spec_imp_exists (D.reveal k u nil nil aud h (by rw [Room, hn]; omega))
  simp only [uncurry'] at a
  rw [if_neg (by simp [hb])] at a
  obtain ⟨rfl, c⟩ := inner_ok (a t hb) e
  exact ⟨k', e', c⟩
theorem signed_face {r t'} (e : OpenSession.signed t y v = ok (r, t')) : ∃ V : Slice Text, ∃ k', V.val = .ofFn M ∧ k.signed y V = ok (r, k') ∧
    (∀ sig, r = .Ok (some sig) → Closed F k' (u.ended ∅ ∅) t') ∧ ∀ a, r = .Err a → Failed F k' u a t' := by
  obtain ⟨V, hV, -⟩ := slice_of small M
  obtain ⟨fits, vals⟩ := hears hS hw hM
  obtain ⟨⟨r', k'⟩, e', a⟩ := spec_imp_exists (D.signed k u V h)
  simp only [uncurry', Turn] at a
  rw [if_neg (by rw [hb, hV]; simp [fits])] at a
  obtain ⟨z, hz, a⟩ := a t hb
  obtain rfl := holds_eq hS hw hz hv (hV ▸ vals)
  cases r with
  | Ok sig => obtain ⟨rfl, s, -, c⟩ := inner_ok a e; exact ⟨V, k', hV, e', fun _ z => by cases z; exact c, fun _ z => nomatch z⟩
  | Err b => obtain ⟨rfl, c⟩ := inner_err a e; exact ⟨V, k', hV, e', fun _ z => (nomatch z), fun _ z => by cases z; exact c⟩
theorem revealed_face (hp : ∀ j, ¬ u.Peer j) {r t'} (e : OpenSession.revealed t y v = ok (r, t')) : ∃ V : Slice Text, ∃ k', V.val = .ofFn M ∧
    k.revealed y V = ok (r, k') ∧ (∀ out, r = .Ok out → F k' { u with waits := some fun j => .due .Sign (u.slot out.val j), batch := some t' }) ∧
      ∀ a, r = .Err a → Failed F k' u a t' := by
  obtain ⟨V, hV, -⟩ := slice_of small M
  obtain ⟨fits, vals⟩ := hears hS hw hM
  obtain ⟨⟨r', k'⟩, e', a⟩ := spec_imp_exists (D.revealed k u V h)
  simp only [uncurry', Turn] at a
  rw [if_neg (by rw [hb, hV]; simp [fits])] at a
  obtain ⟨z, hz, a⟩ := (a t hb).1 hp
  obtain rfl := holds_eq hS hw hz hv (hV ▸ vals)
  cases r with
  | Ok out =>
    obtain ⟨⟨o, rfl, ho⟩, c⟩ := inner_ok a e
    obtain rfl := alloc.vec.Vec.ext _ _ ho
    exact ⟨V, k', hV, e', fun _ z => by cases z; exact c, fun _ z => nomatch z⟩
  | Err b => obtain ⟨rfl, c⟩ := inner_err a e; exact ⟨V, k', hV, e', fun _ z => (nomatch z), fun _ z => by cases z; exact c⟩
omit hv in
theorem done_face (Ju : Judges O g J y) (few : ℓ.n ≤ 5) {order : Slice U16} (ho : nats order.val = u.order.map (·.val + 1))
    (hh : ∀ j, u.handle (mem S j) ≠ []) (e : Witness.Whole.Signed (OpenSession.signed t y) m) : Done y order k M := by
  have := usize_big
  obtain ⟨v, sig, t', hv, e⟩ := e
  obtain ⟨V, k', hV, e', a, -⟩ := signed_face D small h hS hw hb hM hv e
  obtain ⟨c, -, a⟩ := a _ rfl
  have same : (u.ended ∅ ∅).order = u.order := order_all _
  refine ⟨V, sig, k', hV, e', left D a rfl rfl (by rw [ho]; exact congrArg _ same), ?_⟩
  obtain ⟨u', a, s', w', b', n'⟩ : ∃ u', F k' u' ∧ u'.signers = S.1 ∧ u'.waits = none ∧ u'.batch = none ∧ u'.handle = u.handle :=
    ⟨_, a, by rw [← hS, Table.signers, Table.signers]; exact congrArg (List.toFinset <| List.take ℓ.t ·) same, rfl, rfl,
      funext fun j => by simp [Table.ended, Table.forget]⟩
  obtain ⟨names, -, l⟩ := slice_of small fun _ : Fin ℓ.t => arr 32#usize (0 : Key)
  obtain ⟨⟨r, k''⟩, e'', b⟩ := spec_imp_exists (D.offer k' _ names a)
  simp only [uncurry'] at b
  rw [if_neg (by simp [l, w', b'])] at b
  obtain ⟨⟨out, rfl, b⟩, a'⟩ := b
  have eo := lists_eq s' b (m := fun _ => silence) fun j => by rw [if_neg (n' ▸ hh j)]; rfl
  have whole (j) : (u'.handle (mem S j)).length = 64 := ((D.sound _ _ a).2.1 _).resolve_left (n' ▸ hh j)
  have (j : Fin ℓ.t) : ∃ z : Text, bytes z.val = u'.handle (mem S j) := by
    obtain ⟨z, hz⟩ := some_slice (u'.handle (mem S j)) (by rw [whole]; decide)
    exact ⟨.from z.val z.property, by simpa using hz⟩
  choose z hz using this
  have lz (j) : (z j).val.length = 64 := by rw [← Rust.bytes_length, hz, whole]
  obtain ⟨n, v', salts, r, hn, hv', eb, c'⟩ := inner_begin Ju S few fun j => .inr (lz j)
  rw [if_neg fun ⟨j, d⟩ => by have := lz j; rw [d] at this; cases this] at c'
  obtain ⟨⟨t₀, q⟩, rfl⟩ := c'
  obtain ⟨r', k₃, e₃, d, -⟩ := begin_face D (S := S) small a' s' rfl (M := fun _ => silence)
    (fun j => by rw [if_neg (n' ▸ hh j)]; exact ⟨rfl, hz j⟩) hv' b' (fun _ => by show 0 + _ ≤ _; omega) hn eb (V := out.deref) (by rw [deref_val, eo])
  obtain ⟨rfl, d'⟩ := d _ _ rfl
  exact ⟨names, out, k'', e'', eo, salts, q, k₃, e₃, (busy D d' rfl).1⟩
omit hw hb hM hv in
theorem dropped_face (Ju : Judges O g J y) (few : ℓ.n ≤ 5) {order : Slice U16} (ho : nats order.val = u.order.map (·.val + 1)) (hw : u.waits = some w)
    (hb : u.batch = none) {q : Fin ℓ.t → Bytes} (hq : ∀ j, w (mem S j) = .due .Offer (q j)) (lm : ∀ j, (m j).val.length = 64)
    (hM : ∀ j, bytes (M j).val = Host.head O g.gid ((mem S j).val + 1) .Offer (q j) ++ bytes (m j).val) :
    Dropped y order (fun j => (mem S j).val + 1) k M := by
  have := usize_big
  have lM (j) : (M j).val.length = 128 := by rw [← Rust.bytes_length, hM, List.length_append, head_length, Rust.bytes_length, lm]
  refine ⟨fun names => ?_, fun i => ?_⟩
  · obtain ⟨⟨r, k'⟩, e, a⟩ := spec_imp_exists (D.offer k u names h)
    simp only [uncurry'] at a
    rw [if_pos (.inr (.inl (by rw [hw]; rfl)))] at a
    rw [e, refused_eq a.1, a.2]
  let s : U16 := ⟨.ofNatLT (2 ^ (mem S i).val) (Nat.pow_lt_pow_right one_lt_two (by have := (mem S i).isLt; omega) : _ < 2 ^ 16)⟩
  obtain ⟨k', e, a⟩ := spec_imp_exists (D.forget k u s h)
  rw [parts_one (i := mem S i) rfl, hb, hw] at a
  obtain ⟨u', a, s', w', b', o'⟩ : ∃ u', F k' u' ∧ u'.signers = S.1 ∧
    u'.waits = some (fun j => if j ∈ ({mem S i} : Finset _) then .held [] else w j) ∧ u'.batch = none ∧ u'.order = u.order := ⟨_, a, hS, rfl, hb, rfl⟩
  have other {j} (c : j ≠ i) : mem S j ∉ ({mem S i} : Finset _) := fun d => c (mem_inj S (mem_singleton.1 d))
  obtain ⟨n, v', salts, r, hn, hv', eb, c'⟩ := inner_begin Ju S few (m := Function.update m i silence) fun j => by
    by_cases c : j = i
    · rw [c, Function.update_self]; exact .inl rfl
    · rw [Function.update_of_ne c]; exact .inr (lm j)
  rw [if_pos ⟨i, by rw [Function.update_self]; rfl⟩] at c'
  subst c'
  have hC (j) : Carries O g (mem S j) (Function.update M i silence j) (bytes (Function.update m i silence j).val)
      (if mem S j ∈ ({mem S i} : Finset _) then .held [] else w (mem S j)) := by
    by_cases c : j = i
    · rw [c, Function.update_self, Function.update_self, if_pos (mem_singleton_self _)]; exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne c, Function.update_of_ne c, if_neg (other c), hq]
      exact Or.inl ⟨hM j, List.length_pos_iff.1 (by rw [Rust.bytes_length, lm]; decide)⟩
  obtain ⟨V, hV, -⟩ := slice_of small (Function.update M i silence)
  obtain ⟨r', k'', e', -, d⟩ := begin_face D small a s' w' hC hv' b' (fun j => by
    by_cases c : j = i
    · rw [c, Function.update_self]; show 0 + _ ≤ _; omega
    · rw [Function.update_of_ne c, Room, lM]; omega) hn eb hV
  obtain ⟨rfl, d'⟩ := d rfl
  have one : (u'.signers.filter fun j => u'.value V.val j = []) = {mem S i} := by
    have vals := (hears s' w' hC).2
    ext l; rw [mem_filter, mem_singleton, s', hV]
    refine ⟨fun ⟨c, d⟩ => onto S (P := fun l => u'.value _ l = [] → l = mem S i) (fun j d => congrArg _ (by_contra fun c => ?_)) l c d, ?_⟩
    · rw [vals, Function.update_of_ne c] at d
      have := congrArg List.length d; rw [Rust.bytes_length, lm] at this; cases this
    · rintro rfl; exact ⟨mem_mem S i, by rw [vals, Function.update_self]; rfl⟩
  rw [one] at d'
  obtain ⟨V₀, hV₀, -⟩ := slice_of small M
  obtain ⟨⟨r₀, k₀⟩, e₀, a₀⟩ := spec_imp_exists (D.begin k' u' V₀ salts a fun z hz => by
    rw [hV₀] at hz; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; rw [Room, lM]; omega)
  simp only [uncurry'] at a₀
  rw [if_pos (.inr fun f => by
    have := f.2 _ (s' ▸ mem_mem S i)
    rw [hV₀, slot_mem s'] at this
    rcases this with c | ⟨-, _, c, _, _, d, -⟩
    · have := congrArg List.length c; rw [Rust.bytes_length, lM] at this; cases this
    · cases w'.symm.trans c; simp at d)] at a₀
  exact ⟨s, V₀, V, k', salts, k'', rfl, e, hV₀, by rw [e₀, refused_eq a₀.1, a₀.2], hV, e',
    left D d' b' (sum_singleton ..) (order_last (D.sound _ _ a).1 (o' ▸ ho) _ (empty_union _))⟩
omit small h hS hw hb hM hv
variable {order : Slice U16} (ho : nats order.val = u.order.map (·.val + 1)) (hp : u.order.Perm (List.finRange _)) {i : Fin ℓ.n}
include ho hp
theorem nobody_left {s} (f : Failed F k u .Nobody t) (es : OpenSession.suspects t = ok s) (hs : s.val = 2 ^ i.val) :
    Left k (2 ^ i.val) (last order (i.val + 1)) := by
  obtain ⟨s', es', c, -, a⟩ := (if_pos (.inr rfl)).mp f
  obtain rfl := Result.ok_injective (es.symm.trans es')
  rw [parts_one hs] at a
  exact left D a rfl (sum_singleton ..) (order_last hp ho i (empty_union _))
theorem party_left {l : U16} (f : Failed F k u (.Party l) t) (hl : l.val = i.val + 1) : Left k 0 (last order (i.val + 1)) := by
  obtain ⟨s, -, c, -, a⟩ := (if_pos (.inl rfl)).mp f
  exact left D a rfl rfl (order_last hp ho i (by ext j; simp [hl, Fin.ext_iff]))
end

/-! ## The runs -/
section
variable [rime.Ext] {ℓ a b r x' h w v} (toy : Toy ℓ a b r x' h w v) {fresh : Key} {R : Links (fns ℓ) (caps toy)} {J F y}
  (Ju : Judges (oracles toy) (group toy fresh) J y) (D : DeskFace (oracles toy) (group toy fresh) J F y) {x : Fin ℓ.n → OpenSigner}
  {s : Fin ℓ.n → Held (G (fns ℓ) (caps toy))} (Sg : ∀ j, Signs (oracles toy) R (x j).x (group toy fresh) (s j))
  (SF : ∀ j, SignerFace (oracles toy) (group toy fresh) R (x j) (s j)) (hi : ∀ j, (s j).i = j) (hz : ∀ j S, shareOf (s j).E (s j).i S = 0)
  {S : SignerSet (G (fns ℓ) (caps toy))} {order : Slice U16}
/-- The coordinator k waits for the replies to the Reveal requests q of the session t, and holds the next handles. -/
structure Ready (F : OpenCoordinator → Table ℓ → Prop) (S : SignerSet (G (fns ℓ) (caps toy))) (order : Slice U16) (k : OpenCoordinator) (u : Table ℓ)
    (t : OpenSession) (q : Fin ℓ.t → Text) : Prop where
  (held : F k u) (list : nats order.val = u.order.map (·.val + 1)) (signers : u.signers = S.1) (batch : u.batch = some t)
  (waits : u.waits = some fun j => .due .Reveal (u.slot (.ofFn q) j)) (handles : ∀ j, u.handle (mem S j) ≠ [])
include Ju D Sg SF hi in
theorem face_opens {l : List (Fin ℓ.n)} (hl : l.Perm (List.finRange _)) (hS : (l.take ℓ.t).toFinset = S.1) (ho : nats order.val = l.map (·.val + 1)) {P}
    (H : ∀ f hd c t q n nil k u, (∀ j, R.committed (group toy fresh) (s (mem S j)) (c j) (token toy S f hd (mem S j))) →
      J t (desk toy fresh s S f hd 2 fun _ => none) → n.val = setNo S.1 → bytes nil.val = [] →
      (∀ j, bytes (q j).val = revealRequestBytes (hd (mem S j)) 0 S (ask toy fresh s S f hd).cms (ask toy fresh s S f hd).sealed [] []) →
      Ready toy F S order k u t q → P c k q n nil nil) : FaceOpens y order (x ∘ mem S) (fun j => (mem S j).val + 1) P := by
  have small := few S toy.small.2
  have big := usize_big
  obtain ⟨f, n, salts, ctx, msg, aud, o, o', c, m, v₁, t₀, w₁, q, e, h', t₁, w₃, t₂, r, eo, hv₁, eb, eq, ec, ⟨v₂, w₂, hv₂, e₂, eh⟩, e₃, er, rfl, f', hd, hk, ht,
      hn, nl, hr⟩ := opens_of toy Ju (x := fun j => (x j).x) Sg hi S (Q := fun c t q n ctx msg => ctx = msg ∧ ∃ f hd,
      (∀ j, R.committed (group toy fresh) (s (mem S j)) (c j) (token toy S f hd (mem S j))) ∧ J t (desk toy fresh s S f hd 2 fun _ => none) ∧
      n.val = setNo S.1 ∧ bytes msg.val = [] ∧
      ∀ j, bytes (q j).val = revealRequestBytes (hd (mem S j)) 0 S (ask toy fresh s S f hd).cms (ask toy fresh s S f hd).sealed [] [])
    fun f hd _ _ _ _ _ hk ht hn nl hr _ _ => ⟨rfl, f, hd, hk, ht, hn, nl, hr⟩
  have no (j) : number (s j).i = j.val + 1 := by rw [hi]; rfl
  obtain ⟨r₀, e₀, -, a₀⟩ := spec_imp_exists (D.new order)
  obtain ⟨k₀, rfl, h₀⟩ := a₀ l hl ho
  obtain ⟨n', en, hn'⟩ := spec_imp_exists (D.shows _ _ h₀).2.1
  obtain rfl : n' = n := UScalar.eq_of_val_eq (hn'.trans ((congrArg setNo hS).trans hn.symm))
  obtain ⟨names, w₀, k₁, q₀, wt, e₁, eq₀, hq₀, h₁⟩ := offer_desk D (S := S) small h₀ hS rfl rfl fun _ => rfl
  have of (j) := offered (Sg (mem S j)) (.first (eo j))
  have := fun j => offer_face (SF (mem S j)) (eo j) (q₀ j) (hq₀ j).1
  choose M eM hM using this
  obtain ⟨V, hV, -⟩ := slice_of small M
  obtain ⟨_, k₂, eb', a₁, -⟩ := begin_face D (S := S) small h₁ hS rfl (M := M) (fun j => by
      rw [(hq₀ j).2]; exact .inl ⟨by rw [hM, no], List.length_pos_iff.1 (by rw [(of j).1]; decide)⟩) hv₁ rfl
    (fun j => by rw [Room, ← Rust.bytes_length, hM, List.length_append, head_length, (of j).1]; omega) hn eb hV
  obtain ⟨rfl, h₂⟩ := a₁ _ _ rfl
  obtain ⟨t, ht₀, hts⟩ := (D.sound _ _ h₂).2.2.1 t₀ rfl
  have ets : t.S = S := Subtype.ext (hts.trans hS)
  have a₂ := at_ok (Ju.committed t₀ t v₂ ht₀) e₂
  simp only [uncurry'] at a₂
  obtain ⟨next, each⟩ := took a₂
  obtain ⟨cs, tk⟩ := any_values .commit is_commit each (0, 0, fun _ => (0, 0), 0)
  have nx := gives_ok (next cs tk).1
  rw [ets] at nx
  have := fun j => commit_face (SF (mem S j)) (of j).2.choose_spec (q j) (ec j)
  choose E eE hE using this
  have ne (j) : bytes (e j).val ≠ [] := by
    have := (tk _ (ets ▸ mem_mem S j)).1
    rw [ets, hv₂, entry_mem] at this
    exact this ▸ value_ne toy.few.1 _
  generalize hu : ({ Table.keep _ _ with waits := _, batch := some t₀ } : Table ℓ) = u₂ at h₂
  have s₂ : u₂.signers = S.1 := hu ▸ hS
  have w₂' : u₂.waits = some fun j => .due .Commit (u₂.slot w₁.val j) := hu ▸ rfl
  have b₂ : u₂.batch = some t₀ := hu ▸ rfl
  have hE' (j) : bytes (E j).val = Host.head (oracles toy) (group toy fresh).gid ((mem S j).val + 1) .Commit (u₂.slot w₁.val (mem S j)) ++
      bytes (e j).val := by rw [hE, no, eq, slot_mem s₂]
  obtain ⟨V₂, k₃, hV₂, ec', h₃⟩ := committed_face D small h₂ s₂ w₂' b₂ (M := E) (fun j => Or.inl ⟨hE' j, ne j⟩) hv₂ e₂
  obtain ⟨k₄, e₄, h₄⟩ := reveal_desk D h₃ rfl (by simpa using congrArg List.length nl) e₃
  refine ⟨f, _, names, salts, ctx, ctx, aud, o, o', c, q₀, M, q, E, r, k₀, w₀, k₁, k₂, V₂, k₃, w₃, k₄, e₀, en, e₁, eq₀, eM,
    dropped_face D (S := S) small h₁ hS Ju toy.small.2 ho rfl rfl (fun j => (hq₀ j).2) (fun j => by rw [← Rust.bytes_length]; exact (of j).1)
      fun j => by rw [hM, no], ⟨V, w₁, hV, eb', eq⟩,
    busy D h₂ b₂, eE, unheard s₂ w₂' (fun _ => rfl) hE' fun v => D.committed _ _ v h₂, hV₂, ec', e₄, er, busy D h₄ rfl,
    H f' hd c t₂ r _ ctx k₄ _ hk ht hn nl hr ⟨h₄, hu ▸ ho, s₂, rfl, by rw [← er]; rfl, fun j => ?_⟩⟩
  have : (u₂.slot w₂.val (mem S j)).length = 64 := by
    rw [Table.slot, s₂]; exact (congrArg List.length (each_slot nx (mem_mem S j))).trans (length_B _)
  show (if mem S j ∈ u₂.signers then _ else _) ≠ []
  rw [if_pos (s₂ ▸ mem_mem S j), if_pos ⟨by rw [← hu]; exact notMem_empty _, this⟩]
  exact List.length_pos_iff.1 (by omega)
variable {f : Seed} {hd : Fin ℓ.n → Dig} {c : Fin ℓ.t → open.OpenCommitted} {t : OpenSession} {q : Fin ℓ.t → Text} {n : U16} {nil : Slice U8}
  {k : OpenCoordinator} {u : Table ℓ} (gy : dig y.gid = (group toy fresh).gid)
  (hk : ∀ j, R.committed (group toy fresh) (s (mem S j)) (c j) (token toy S f hd (mem S j))) (ht : J t (desk toy fresh s S f hd 2 fun _ => none))
  (hn : n.val = setNo S.1) (nl : bytes nil.val = [])
  (hq : ∀ j, bytes (q j).val = revealRequestBytes (hd (mem S j)) 0 S (ask toy fresh s S f hd).cms (ask toy fresh s S f hd).sealed [] [])
  (ry : Ready toy F S order k u t q)
include hq in
theorem ask_length (j) : (q j).val.length ≤ 2 ^ 19 := by
  have lm := congrArg List.length (members_eq S.1 (ask toy fresh s S f hd).cms)
  have l := congrArg List.length (hq j)
  have K := toy.few.2
  have small := few S toy.small.2
  have : bits ℓ.t ≤ 13 := by generalize ℓ.t = m at small; interval_cases m <;> decide
  have : 192 * bits ℓ.t * ℓ.K ≤ 192 * 13 * 125 := Nat.mul_le_mul (by omega) K
  rw [row_length, listOf_length, S.2] at lm
  simp only [revealRequestBytes, lm, wraps_len_t, List.length_append, List.length_cons, List.length_nil, length_B, Rust.bytes_length] at l
  change _ = _ + _ + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K + _ + _ at l
  omega
include Sg SF hi gy hk hn nl hq in
theorem face_shows (j) : ∃ p z e E, (x (mem S j)).read_reveal (c j) (q j).deref = ok (.Ok p) ∧ (x (mem S j)).reveal p y.gid n nil nil = ok (.Ok (z, E)) ∧
    bytes E.val = Host.head (oracles toy) (group toy fresh).gid ((mem S j).val + 1) .Reveal (bytes (q j).val) ++ bytes (e : Text).val ∧
    bytes e.val = revealBytes (shown toy fresh s S f hd (mem S j)) ∧
    R.revealed (group toy fresh) (s (mem S j)) z (token toy S f hd (mem S j)) (named toy fresh s S f hd) := by
  obtain ⟨p, z, e, e₁, e₂, he, hr⟩ := reveal_step (Sg (mem S j)) (k := token toy S f hd (mem S j)) hn (hk j) (own_cm toy hi S j) (q j) (hq j) nl
    (fun _ _ _ _ => rfl) gy
  have a := at_ok ((Sg (mem S j)).read _ _ (q j).deref (hk j)) e₁
  rw [deref_val, hq] at a
  have hp := gives_ok (read_ask (Sg (mem S j)) (k := token toy S f hd (mem S j)) (own_cm toy hi S j) a)
  obtain ⟨p', E, e₃, e₄, hE⟩ := reveal_face (SF (mem S j)) (hk j) (q j) (by
    have := ask_length toy hq j; have := usize_big; simp only [Room, Slice.length, deref_val]; omega) e₁ hp e₂
  exact ⟨p', z, e, E, e₃, e₄, by rw [hE, hi]; rfl, he, hr⟩
include Ju hi ht in
theorem mute {e : Fin ℓ.t → Text} (he : ∀ j, bytes (e j).val = revealBytes (shown toy fresh s S f hd (mem S j))) (i) {v : Slice Text}
    (hv : v.val = .ofFn (Function.update e i silence)) :
    ∃ t' z, OpenSession.revealed t y v = ok (.Err .Nobody, t') ∧ OpenSession.suspects t' = ok z ∧ z.val = 2 ^ (mem S i).val := by
  have lv : v.length = ℓ.t := by simp [Slice.length, hv]
  have full (j) (ne : j ≠ i) : entry v.val (listOf S.1) (mem S j) = revealBytes (shown toy fresh s S f hd (mem S j)) := by
    rw [hv, entry_mem, Function.update_of_ne ne, he]
  have here : entry v.val (listOf S.1) (mem S i) = [] := by rw [hv, entry_mem, Function.update_self]; rfl
  obtain ⟨⟨r, t₂⟩, e₂, h₂⟩ := spec_imp_exists (Ju.revealed t _ v ht)
  simp only [uncurry'] at h₂
  rw [AtStep, if_neg (by simp [desk, lv]), heard_of (q := {mem S i}) (onto S fun j => ⟨fun a => mem_inj S (mem_singleton.1 a) ▸ .inr here,
      fun a => a.elim (absurd · (notMem_empty _)) fun a =>
      mem_singleton.2 (congrArg _ (by_contra fun ne => value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 (.reveal _) ((full j ne).symm.trans a)))⟩)
    (empty_subset _) (singleton_subset_iff.2 (mem_mem S i)), Record.verdict, if_neg (singleton_ne_empty _), List.find?_eq_none.2 fun j hj c => ?_] at h₂
  · obtain ⟨⟨w, rfl, hw⟩, h₃⟩ := h₂
    cases w <;> cases hw
    obtain ⟨z, e₃, h₄⟩ := spec_imp_exists (Ju.suspects t₂ _ h₃)
    rw [Record.suspects, if_pos (by exact singleton_ne_empty _)] at h₄
    exact ⟨t₂, z, e₂, e₃, h₄.trans (sum_singleton ..)⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (list_mem S ▸ hj)
    obtain ⟨c₁, c₂⟩ := of_decide_eq_true c
    exact c₂ ⟨.reveal (shown toy fresh s S f hd (mem S j)), rfl, (full j fun e => c₁ (mem_singleton.2 (congrArg _ e))).symm,
      shown_ok toy (fresh := fresh) (f := f) (hd := hd) hi S (fun _ => none) (mem S j)⟩
include Ju D Sg SF hi hz gy hk ht hn nl hq ry in
theorem face_usual : FaceUsual y order (x ∘ mem S) (fun j => (mem S j).val + 1) c k q n nil nil (signBytes (ℓ := ℓ) fun _ => .idle) := by
  have small := few S toy.small.2
  have ne (w) := value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 w
  have perm := (D.sound _ _ ry.held).1
  have := face_shows toy Sg SF hi gy hk hn nl hq
  choose p z e E e₁ e₂ hE he hr using this
  have hE' (j) : bytes (E j).val = Host.head (oracles toy) (group toy fresh).gid ((mem S j).val + 1) .Reveal (u.slot (.ofFn q) (mem S j)) ++
    bytes (e j).val := by rw [hE, slot_mem ry.signers]
  have lone (j) : ¬ u.Peer j := fun ⟨_, _, hw, _, e⟩ => by cases ry.waits.symm.trans hw; cases e
  obtain ⟨g, t', ⟨v₃, w₄, hv₃, e₄, eg⟩, hg, ht'⟩ := revealed_step toy Ju hi S ht he
  obtain ⟨V, k', hV, e₅, h', -⟩ := revealed_face D small ry.held ry.signers ry.waits ry.batch (M := E)
    (fun j => Or.inl ⟨hE' j, by rw [he]; exact ne (.reveal _)⟩) hv₃ lone e₄
  obtain ⟨u', h', s', w', b', o', n'⟩ : ∃ u', F k' u' ∧ u'.signers = S.1 ∧ u'.waits = some (fun j => .due .Sign (u.slot w₄.val j)) ∧ u'.batch = some t' ∧
    u'.order = u.order ∧ u'.handle = u.handle := ⟨_, h' _ rfl, ry.signers, rfl, rfl, rfl, rfl⟩
  have := fun j => sign_step (Sg (mem S j)) (hr j) (g j) (by rw [hi]; exact hg j) (signs_all toy hi hz S (mem S j) fun _ _ => rfl)
  choose m e₆ hm using this
  have := fun j => sign_face (SF (mem S j)) (hr j) (g j) (e₆ j)
  choose A e₇ hA using this
  have hA' (j) : bytes (A j).val = Host.head (oracles toy) (group toy fresh).gid ((mem S j).val + 1) .Sign (u.slot w₄.val (mem S j)) ++ bytes (m j).val := by
    rw [hA, hi, eg, slot_mem ry.signers]; rfl
  refine ⟨z, E, g, A, k', fun j => ⟨p j, e₁ j, e₂ j⟩, unheard ry.signers ry.waits (fun _ => rfl) hE' fun v => D.revealed _ _ v ry.held,
    ⟨V, w₄, hV, e₅, eg⟩, e₇, unheard s' w' (fun _ => rfl) hA' fun v => D.signed _ _ v h',
    done_face D small h' s' w' b' (fun j => Or.inl ⟨hA' j, by rw [hm]; exact ne (.sign _)⟩) Ju toy.small.2 (o' ▸ ry.list) (n' ▸ ry.handles)
      (signed_step toy Ju hi S ht' hm), fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, -⟩ := slice_of small (Function.update e i silence)
    obtain ⟨t₂, z', e₈, e₉, hu⟩ := mute toy Ju hi ht he i hv
    obtain ⟨V', k₁, hV', e', -, a⟩ := revealed_face D small ry.held ry.signers ry.waits ry.batch (M := Function.update E i silence) (fun j => by
      by_cases c : j = i
      · rw [c, Function.update_self, Function.update_self]; exact Or.inr ⟨rfl, rfl⟩
      · rw [Function.update_of_ne c, Function.update_of_ne c]; exact Or.inl ⟨hE' j, by rw [he]; exact ne (.reveal _)⟩) hv lone e₈
    exact ⟨V', k₁, hV', e', nobody_left D ry.list perm (a _ rfl) e₉ hu⟩
  obtain ⟨b, v, l, hb, hv, hl, t₂, e₈⟩ := convicted toy Ju hi S ht' hm i
  obtain ⟨z', hb'⟩ := some_slice ((bytes (A i).val).take 64 ++ signBytes (ℓ := ℓ) fun _ => .idle) (by
    have := toy.few; simp [signBytes, codesBytes, outcomeBytes]; omega)
  let B : Text := .from z'.val z'.property
  have hB : bytes B.val = (bytes (A i).val).take 64 ++ signBytes (ℓ := ℓ) fun _ => .idle := by simpa [B] using hb'
  obtain ⟨V', k₂, hV', e', -, a⟩ := signed_face D small h' s' w' b' (M := Function.update A i B) (fun j => by
    by_cases c : j = i
    · rw [c, Function.update_self, Function.update_self]
      exact Or.inl ⟨by rw [hB, hb, hA', List.take_left' (head_length ..)], by rw [hb]; exact ne (.sign _)⟩
    · rw [Function.update_of_ne c, Function.update_of_ne c]; exact Or.inl ⟨hA' j, by rw [hm]; exact ne (.sign _)⟩) hv e₈
  exact ⟨B, V', l, k₂, hB, hV', hl, e', party_left D (o' ▸ ry.list) (o' ▸ perm) (a _ rfl) hl⟩
include Ju D Sg SF hi hz gy hk ht hn nl hq ry in
theorem face_paired (two : ℓ.t = 2) : FacePaired y order (x ∘ mem S) (fun j => (mem S j).val + 1) c k q n nil nil := by
  have small := few S toy.small.2
  have big := usize_big
  have ne' (w) := value_ne (φ := fns ℓ) (κ := caps toy) toy.few.1 w
  let i : Fin ℓ.t := ⟨0, by omega⟩; let j : Fin ℓ.t := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  have apart : mem S i ≠ mem S j := fun e => ne (mem_inj S e)
  have each {Q : Fin ℓ.t → Prop} (h₀ : Q i) (h₁ : Q j) (l) : Q l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  have both : u.signers = {mem S i, mem S j} := by
    rw [ry.signers]; ext l; rw [mem_insert, mem_singleton]
    exact ⟨onto S (P := fun l => l = mem S i ∨ l = mem S j) (each (.inl rfl) (.inr rfl)) l, fun a => a.elim (· ▸ mem_mem S i) (· ▸ mem_mem S j)⟩
  have len (l) : (revealBytes (shown toy fresh s S f hd l)).length = 4867 ∧ (revealBytes (shown toy fresh s S f hd l)).take 48 =
      (vals toy fresh s S f hd l).sd.bytes := by
    refine ⟨?_, by rw [revealBytes, List.append_assoc, List.take_left' (length_B _)]⟩
    simp only [revealBytes, List.length_append, length_B, flatMap_bytes_length, List.length_map, toy.four]
  obtain ⟨p, z, e, E, e₁, e₂, hE, he, hv⟩ := face_shows toy Sg SF hi gy hk hn nl hq i
  have le : e.val.length = 4867 := by rw [← Rust.bytes_length, he]; exact (len _).1
  have lq := ask_length toy hq j
  let own : U16 := ⟨.ofNatLT ((mem S i).val + 1) (by have := (mem S i).isLt.trans_le toy.small.2; show _ < 2 ^ 16; omega)⟩
  obtain ⟨_, eb, hb⟩ := spec_imp_exists (Ju.pair t _ own (q j).deref e.deref ht (by simp only [Room, Slice.length, deref_val]; omega))
  rw [if_neg (by rintro (c | c | c); exacts [c two, c rfl, c _ (mem_mem S i) rfl]), if_neg (by
    rintro (c | c)
    · exact c rfl
    · rw [deref_val] at c; rw [c] at le; cases le)] at hb
  replace hb := hb (mem S i) (mem_mem S i) rfl
  split at hb
  · rename_i c; exact absurd ⟨.reveal (shown toy fresh s S f hd (mem S i)), rfl, by rw [deref_val, he]; rfl, shown_ok toy hi S _ _⟩ c
  obtain ⟨d, rfl, hd'⟩ := hb
  rw [deref_val, deref_val, List.append_assoc] at hd'
  obtain ⟨⟨_, k₁⟩, e₃, -, a⟩ := spec_imp_exists (D.pair k u own E.deref ry.held)
  obtain ⟨q', c', hq', -, hc', a'⟩ := a (mem S i) (mem S j) _ ⟨by rw [ry.batch]; rfl, both, apart, rfl, ⟨_, ry.waits, ⟨_, rfl⟩, rfl⟩,
    .inr ⟨ry.signers ▸ mem_mem S i, _, ry.waits, _, _, rfl, by rw [deref_val, hE, List.length_append, head_length, Rust.bytes_length]; omega, _,
      by rw [deref_val, hE, slot_mem ry.signers]⟩⟩ t ry.batch
  obtain rfl : q' = (q j).deref := Slice.ext _ _ (bytes_injective (by rw [hq', slot_mem ry.signers, deref_val]))
  obtain rfl : c' = e.deref := Slice.ext _ _ (bytes_injective (by rw [hc', bytes_drop, deref_val, deref_val, hE, List.drop_left' (head_length ..)]))
  obtain ⟨rfl, h₁⟩ := inner_ok a' (public' eb)
  obtain ⟨u₁, h₁, s₁, w₁, b₁, o₁, n₁⟩ : ∃ u₁, F k₁ u₁ ∧ u₁.signers = S.1 ∧
    u₁.waits = some (fun l => if l = mem S i then .held (bytes e.deref.val) else .due .Pair (bytes d.val)) ∧ u₁.batch = some t ∧ u₁.order = u.order ∧
      u₁.handle = u.handle := ⟨_, h₁, ry.signers, rfl, rfl, rfl, rfl⟩
  have lc : d.deref.length - 4675 = (bytes (q j).val).length := by simp [Slice.length, deref_val, hd', le]
  obtain ⟨_, eq, hp⟩ := spec_imp_exists ((Sg (mem S j)).readPair (c j) _ d.deref (hk j))
  rw [if_neg (by simp [two, Slice.length, deref_val, hd', le]), lc, deref_val, hd', bytes_append, List.take_left, List.drop_left, hq] at hp
  obtain ⟨⟨p', o⟩, rfl, hp', ho⟩ := read_ask (Sg (mem S j)) (k := token toy S f hd (mem S j)) (own_cm toy hi S j) hp
  have lo : o.deref.length = 4675 := by simpa [Slice.length, deref_val, le] using congrArg List.length ho
  obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j)).signPair p' _ _ _ _ _ _ _ y.gid n nil nil o.deref hp')
  have st := step_reveal (oracles toy) (group toy fresh) (s (mem S j)) () (token toy S f hd (mem S j)) 0 _ (ask toy fresh s S f hd).sealed [] []
    (by decide) (own_cm toy hi S j)
  simp only [show ∀ k c m r, (fns ℓ).sign k c m r = some 0 from fun _ _ _ _ => rfl, Option.map_some, Option.isSome_some, forall_const] at st
  rw [if_neg (not_not.2 lo), if_neg (not_not.2 ⟨gy, hn, nl, nl⟩)] at hf
  simp only [st.1, st.2, Option.elim_some] at hf
  rw [if_neg (not_not.2 two)] at hf
  obtain ⟨_, ⟨⟩, hf'⟩ := hf
  obtain ⟨reply, rfl, hr⟩ := Tie.Witness.gives hf' (signs_all toy hi hz S (mem S j) (onto S (each (by
    rw [hi, if_neg apart, fixed, deref_val, ho, bytes_append, bytes_take, he, (len _).2, fix_append]) (by rw [hi, if_pos rfl]))))
  obtain ⟨pp, Y, e₄, e₅, hY⟩ := pair_face (SF (mem S j)) (hk j) d (by simp [Room, Slice.length, deref_val, hd', le]; omega) eq hp' ef
  obtain ⟨e', he'⟩ := some_slice (revealBytes (shown toy fresh s S f hd (mem S j))) (by rw [(len _).1]; decide)
  let e'' : Text := .from e'.val e'.property
  replace he' : bytes e''.val = revealBytes (shown toy fresh s S f hd (mem S j)) := by simpa [e''] using he'
  obtain ⟨g, t', ⟨v₃, w₄, hv₃, e₆, eg⟩, hg, ht'⟩ := revealed_step toy Ju hi S ht (e := Function.update (fun _ => e) j e'')
    (each (by simpa [ne] using he) (by simpa using he'))
  obtain ⟨V, hV, -⟩ := slice_of small (Function.update (fun _ => silence) j Y)
  obtain ⟨fits, vals⟩ := hears (O := oracles toy) (g := group toy fresh) s₁ w₁ (M := Function.update (fun _ => silence) j Y)
    (m := Function.update (fun _ => bytes e.val) j (bytes reply.val)) (each
      (by rw [if_pos rfl, Function.update_of_ne ne, Function.update_of_ne ne, deref_val]; exact ⟨rfl, rfl⟩)
      (by rw [if_neg apart.symm, Function.update_self, Function.update_self]
          exact Or.inl ⟨by rw [hY, hi]; rfl, fun z => by simpa [z, (len _).1] using congrArg List.length hr⟩))
  obtain ⟨⟨_, k₂⟩, e₇, a⟩ := spec_imp_exists (D.revealed k₁ u₁ V h₁)
  simp only [uncurry', Turn] at a
  rw [if_neg (by rw [b₁, hV]; simp [fits])] at a
  replace a := (a t b₁).2 (mem S j) ⟨s₁ ▸ mem_mem S j, _, w₁, _, if_neg apart.symm⟩
  rw [hV, vals, Function.update_self, hr, if_neg (by rw [List.length_append, (len _).1]; omega), List.take_left' (len _).1, List.drop_left' (len _).1] at a
  obtain ⟨zz, hz', a'⟩ := a
  obtain rfl := holds_eq s₁ w₁ hz' hv₃ (each (by rw [Function.update_of_ne apart, vals, Function.update_of_ne ne, Function.update_of_ne ne])
    (by rw [Function.update_self, Function.update_self, he']))
  obtain ⟨⟨out, rfl, hout⟩, h₂⟩ := inner_ok a' e₆
  obtain ⟨m₀, eo, h₄⟩ := sign_step (Sg (mem S i)) hv (g i) (by rw [hi]; exact hg i) (signs_all toy hi hz S (mem S i) fun _ _ => rfl)
  obtain ⟨A, e₈, hA⟩ := sign_face (SF (mem S i)) hv (g i) eo
  obtain ⟨m', hm'⟩ : ∃ m' : Text, bytes m'.val = signBytes (outs toy fresh s S f hd (mem S j)) :=
    ⟨.from (reply.val.drop 4867) ((List.length_drop ▸ Nat.sub_le ..).trans reply.property), by
      rw [show (alloc.vec.Vec.from (reply.val.drop 4867) _).val = reply.val.drop 4867 by simp, bytes_drop, hr, List.drop_left' (len _).1]⟩
  refine ⟨i, j, own, p, z, E, d, k₁, pp, Y, Function.update g j silence, k₂, A, ne, rfl, e₁, e₂, e₃, e₄, e₅, ⟨V, out, hV, e₇, lists_eq s₁ hout (each
    (by rw [Function.update_of_ne apart, Function.update_of_ne ne, eg, slot_mem s₁]) (by rw [Function.update_self, Function.update_self]; rfl))⟩,
    Function.update_self .., by rw [Function.update_of_ne ne]; exact e₈,
    done_face D (S := S) small h₂ s₁ rfl rfl (m := Function.update (fun _ => m₀) j m') (each ?_ ?_) Ju toy.small.2 (o₁ ▸ ry.list :) (n₁ ▸ ry.handles :)
      (signed_step toy Ju hi S ht' (each (by simpa [ne] using h₄) (by simpa using hm')))⟩
  · rw [if_neg apart, Function.update_self, Function.update_of_ne ne]
    exact Or.inl ⟨by rw [hA, hi, eg, slot_mem s₁]; rfl, by rw [h₄]; exact ne' (.sign _)⟩
  · rw [if_pos rfl, Function.update_of_ne ne.symm, Function.update_self]
    exact ⟨rfl, hm'⟩
end
theorem faceRuns_at (H : Refines) (HF : Faces) {ℓ a b r x h w v} (toy : Toy ℓ a b r x h w v) : FaceRuns ℓ := by
  let X := outside (fns ℓ) (oracles toy)
  have hX : Computes (fns ℓ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ℓ) (caps toy)) (description toy)) (by
    have := toy.small
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, -, R, L, K, Y, Sg, Co⟩ := (H _ ℓ toy.mem _ _ hX).2 _ d (names toy) hd
  obtain ⟨SF, DF⟩ := HF _ ℓ toy.mem _ _ hX _ d R K
  obtain ⟨fresh, data, mk, hdata⟩ := made toy K Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := Tie.Witness.gives (hy _ rec') (checks toy fresh)
  obtain ⟨J, Ju⟩ := Co y _ hy'
  obtain ⟨F, D, -⟩ := DF y _ J hy' Ju
  have (j : Fin ℓ.n) : ∃ x s, OpenSigner.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      (∀ S, shareOf s.E s.i S = 0) ∧ R.signer x.x (group toy fresh) s := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy fresh j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := Tie.Witness.gives h (by rw [hs]; rfl)
    obtain ⟨f, ef, rfl⟩ := spec_imp_exists (at_ok (K.sizes _ _ (at_ok (K.holds _ _ _ hx).1 rfl)) rfl).2.2.2.1
    obtain ⟨r', e', h'⟩ := spec_imp_exists (Host.expects.2.2.2.2.1 _ _ _ _ e)
    exact ⟨⟨x⟩, s, e'.trans (by rw [h']; exact congrArg ok (if_pos ef)), hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have gy := (spec_ok _).1 (K.shows y _ hy').2.1
  refine ⟨X, _, _, _, _, d, hX, names toy, hd, _, data, y, x, mk, ey, ex, fun l hl => ?_⟩
  have ll : l.length = ℓ.n := hl.length_eq.trans List.length_finRange
  have small := toy.small.2
  let S : SignerSet (G (fns ℓ) (caps toy)) := ⟨(l.take ℓ.t).toFinset, by
    rw [List.toFinset_card_of_nodup ((hl.nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)), List.length_take, ll]
    exact min_eq_left (line_bounds_keys ℓ toy.mem).2.1⟩
  let order : Slice U16 := .from (l.map fun j => ⟨.ofNatLT (j.val + 1) (by have := j.isLt; show _ < 2 ^ 16; omega)⟩) (by simp; scalar_tac)
  have ho : nats order.val = l.map (·.val + 1) := by rw [Slice.from_val, nats, List.map_map]; rfl
  have Sg' (j) := Sg _ _ _ (hx j)
  have SF' (j) := SF L _ _ _ (hx j) (Sg' j)
  exact ⟨order, mem S, ho, list_mem S,
    face_opens toy Ju D Sg' SF' hi hl rfl ho fun _ _ _ _ _ _ _ _ _ hk ht hn nl hq ry => face_usual toy Ju D Sg' SF' hi hs gy hk ht hn nl hq ry,
    fun two => face_opens toy Ju D Sg' SF' hi hl rfl ho fun _ _ _ _ _ _ _ _ _ hk ht hn nl hq ry => face_paired toy Ju D Sg' SF' hi hs gy hk ht hn nl hq ry two⟩
theorem faceRuns (H : Refines) (HF : Faces) : ∀ ℓ ∈ lines, FaceRuns ℓ := fun _ h => faceRuns_at H HF (toy h)
end Rime.Tie.OpenTie.Witness
