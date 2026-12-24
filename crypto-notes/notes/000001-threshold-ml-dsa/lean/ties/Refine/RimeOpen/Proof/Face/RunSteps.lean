import Refine.RimeOpen.Proof.Face.RunCode
import Refine.RimeOpen.Proof.Face.Top
/-! # What each public call leaves, from the claims on the face -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} {α β : Type} {i : Fin ℓ.n} {u : Table ℓ}

theorem text_slice (v : List Text) (l : List (Fin ℓ.n)) : ∃ c : Slice U8, bytes c.val = entry v l i := by
  rw [entry, List.getD_eq_getElem?_getD]
  cases e : (owned v)[l.idxOf i]? with
  | none => exact ⟨(alloc.vec.Vec.new U8).deref, rfl⟩
  | some b => obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e); exact ⟨t.deref, by rw [deref_val]; rfl⟩
theorem entry_length {v : List Text} {P : ℕ → Prop} (h0 : P 0) (hv : ∀ b ∈ v, P b.val.length) (l : List (Fin ℓ.n)) : P (entry v l i).length := by
  rw [entry, List.getD_eq_getElem?_getD]
  cases e : (owned v)[l.idxOf i]? with
  | none => exact h0
  | some b => obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e); simpa using hv t ht
theorem number_of (hℓ : ℓ ∈ lines) (i : Fin ℓ.n) : ∃ l : U16, l.val = i.val + 1 :=
  ⟨⟨.ofNatLT (i.val + 1) (by have := i.isLt; have := line_sizes hℓ; show _ < 2 ^ 16; omega)⟩, rfl⟩
theorem batch_same {z} (h : u.batch = some z) : { u with batch := some z } = u := by rw [← h]
theorem refused_is {r : Res α} (h : Refuses r .refused) : r = .Err .Refused := by
  obtain ⟨e, rfl, h⟩ := h; cases e <;> simp_all [why]
variable [X : rime.Ext] {J : OpenSession → Record φ κ → Prop} {F : OpenCoordinator → Table ℓ → Prop} {y : group.Group}
/-- A call that passes got no empty value from a signer, and came at its step. -/
theorem passed {t : Record φ κ} {k v} {z : α} {x' kind next} (h : AtStep O g t J k v (.Ok z) x' kind next) :
    t.step = k ∧ ∀ j ∈ t.S.1, slot t.S v.val j ≠ [] := by
  unfold AtStep at h
  split_ifs at h with c
  · exact (not_refuses h.1).elim
  refine ⟨not_not.1 (not_or.1 c).1, fun j hj e => ?_⟩
  have q : (t.heard v).quiet ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, e⟩))
  rw [Record.verdict, if_neg q] at h
  generalize List.find? _ _ = o at h
  cases o <;> exact not_refuses h.1
theorem off_step {t : Record φ κ} {k v} {r : Res α} {x' kind next} (h : AtStep O g t J k v r x' kind next) (c : t.step ≠ k) : Spared r i := by
  unfold AtStep at h
  rw [if_pos (.inl c)] at h
  exact refused_spared h.1
/-- What a refusal leaves. -/
def After (F : OpenCoordinator → Table ℓ → Prop) (u : Table ℓ) (e : rime.Abort) (k' : OpenCoordinator) : Prop :=
  (e = .Refused → F k' u) ∧ (e ≠ .Refused → ∃ u', F k' u' ∧ u'.batch = none)
omit X in
theorem after_same {k k' e} (hk : F k u) {r : Res α} (h : Refuses r .refused ∧ k' = k) (hr : r = .Err e) : After F u e k' := by
  obtain ⟨h, rfl⟩ := h
  cases (refused_is h).symm.trans hr
  exact ⟨fun _ => hk, fun c => (c rfl).elim⟩
theorem after_failed {k' e z z'} (hz : u.batch = some z) (h : Failed F k' u e z') (he : Ends e z z') : After F u e k' := by
  rcases he with ⟨rfl, rfl⟩ | ⟨j, rfl⟩ | rfl
  · exact ⟨fun _ => batch_same hz ▸ (if_neg (by simp)).mp h, fun c => (c rfl).elim⟩
  · obtain ⟨s, -, c, -, a⟩ := (if_pos (.inl rfl)).mp h
    exact ⟨nofun, fun _ => ⟨_, a, rfl⟩⟩
  · obtain ⟨s, -, c, -, a⟩ := (if_pos (.inr rfl)).mp h
    exact ⟨nofun, fun _ => ⟨_, a, rfl⟩⟩
theorem after_inner {k' e z} (hz : u.batch = some z) {call : Result (Res α × OpenSession)} {r : Res β} {P} (h : Inner F k' u call r P) (hr : r = .Err e)
    (hP : ∀ a x, P a x → ∃ b, r = .Ok b) (he : ∀ a z', call = ok (.Err a, z') → Ends a z z') : After F u e k' := by
  obtain ⟨r₀, x, c, p⟩ := h
  rcases r₀ with a | a
  · obtain ⟨b, eb⟩ := hP a x p; cases hr.symm.trans eb
  · cases hr.symm.trans p.1; exact after_failed hz p.2 (he _ _ c)
theorem inner_passed {k'} {call : Result (Res α × OpenSession)} {b : β} {P} (h : Inner F k' u call (.Ok b) P) : ∃ a x, call = ok (.Ok a, x) ∧ P a x := by
  obtain ⟨r₀, x, c, p⟩ := h
  rcases r₀ with a | a
  · exact ⟨a, x, c, p⟩
  · cases p.1
omit X in
theorem turn_cases {k k' v} {r : Res β} {P} (h : Turn O g k u v r k' P) :
    (Refuses r .refused ∧ k' = k) ∨ ∃ z, u.batch = some z ∧ u.Fits O g v.val ∧ P z := by
  unfold Turn at h
  split_ifs at h with c
  · exact .inl h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (not_or.1 c).1
  exact .inr ⟨z, hz, not_not.1 (not_or.1 c).2, h z hz⟩
section
variable (hJ : Judges O g J y) {z t} (hz : J z t) {l : U16} {q c : Slice U8} (hq : Room q.length)
include hJ hz hq
theorem pair_err {e z'} (h : host.OpenSession.request_pair z y l q c = ok (.Err e, z')) : Ends e z z' := by
  obtain ⟨r, er, p⟩ := spec_imp_exists (hJ.pair z t l q c hz hq)
  obtain ⟨rfl, n⟩ : (_ : Res _) = r ∧ _ := at_ok (P := fun r => _) (Host.notes z y l q c r er) h
  have kind (w) (a : Refuses (.Err e : Res Text) w) : why e = w := by obtain ⟨_, ⟨⟩, a⟩ := a; exact a
  split_ifs at p with c1 c2
  · cases refused_is p
    exact .inl ⟨rfl, (if_neg (by simp)).mp n⟩
  · have := kind _ p; cases e <;> simp_all [why, Ends]
  simp only [not_or, not_forall, not_not] at c1
  obtain ⟨-, -, j, hj, ho⟩ := c1
  replace p := p j hj ho
  split_ifs at p
  · have := kind _ p; cases e <;> simp_all [why, Ends]
  · obtain ⟨_, ⟨⟩, -⟩ := p
theorem pair_passed {out z'} (h : host.OpenSession.request_pair z y l q c = ok (.Ok out, z')) :
    z' = z ∧ OpenSession.pair_request z y l q c = ok (.Ok out) ∧ c.val ≠ [] ∧ t.step = 2 := by
  obtain ⟨r, er, p⟩ := spec_imp_exists (hJ.pair z t l q c hz hq)
  obtain ⟨rfl, n⟩ : (_ : Res _) = r ∧ _ := at_ok (P := fun r => _) (Host.notes z y l q c r er) h
  split_ifs at p with c1 c2
  · exact (not_refuses p).elim
  · exact (not_refuses p).elim
  exact ⟨(if_neg (by simp)).mp n, er, (not_or.1 c2).2, not_not.1 (not_or.1 (not_or.1 c1).2).1⟩
end
theorem reveal_room (hℓ : ℓ ∈ lines) (hJ : Judges O g J y) {z t} (hz : J z t) {ctx msg : Slice U8} {aud out z'} (hm : Room (msg.length + 2 ^ 22))
    (e : OpenSession.reveal z y ctx msg aud = ok (.Ok out, z')) : ∀ b ∈ out.val, Room (b.val.length + 8192) := fun q m => by
  have h := at_ok (P := fun r => _) (hJ.reveal z t ctx msg aud hz (by unfold Room at hm ⊢; omega)) e
  change (if _ then _ else _) at h
  split_ifs at h with c
  · exact (not_refuses h.1).elim
  have ho := gives_ok h.1
  obtain ⟨j, -, e⟩ := Opening.each_mem ho m
  obtain ⟨-, s2, s3, -, s5, -, -, -, s9⟩ := OpenTie.line_sizes ℓ hℓ
  have w : 192 * bits ℓ.t * ℓ.K ≤ 192 * 13 * 125 := Nat.mul_le_mul (Nat.mul_le_mul_left _ s9) s5
  have : q.val.length = 64 + 32 + 64 * ℓ.t + 192 * bits ℓ.t * ℓ.K + (ctx.length + 1) + msg.length := by
    rw [← Rust.bytes_length, ← e, revealRequestBytes]
    simp only [List.length_append, List.length_cons, length_B, members_len, wraps_len_t]
    simp only [Record.ask, Rust.bytes_length]
  unfold Room at hm ⊢; omega
variable (hℓ : ℓ ∈ lines) (hJ : Judges O g J y) (D : DeskFace O g J F y) {k k' : OpenCoordinator} (hk : F k u)
include D hk
theorem at_slot {v b} (h : At i k v b) : b = u.slot v i := by
  obtain ⟨n, e, rfl⟩ := h
  rw [parts_setNo (at_ok (D.shows k u hk).2.1 e)]; rfl
theorem slot_at' (v) : At i k v (u.slot v i) := by
  obtain ⟨n, e, h⟩ := spec_imp_exists (D.shows k u hk).2.1
  exact ⟨n, e, by rw [parts_setNo h]; rfl⟩
include hℓ
theorem comes_of {s} {c : Slice U8} (h : Comes y i k s (bytes c.val)) (a : u.Answers O g i (bytes c.val)) : ∃ m ∈ s.reply, bytes m.val = bytes c.val := by
  obtain ⟨l, hl⟩ := number_of hℓ i
  obtain ⟨b, e, p⟩ := spec_imp_exists ((D.shows k u hk).2.2.2.2.2 l c)
  obtain rfl := p.2 ⟨i, hl, a⟩
  exact h l c hl rfl e
theorem brought_of {s v} (h : Brought y i k s v) (a : u.Answers O g i (u.slot v.val i)) : ∃ m ∈ s.reply, bytes m.val = u.slot v.val i := by
  obtain ⟨c, hc⟩ := text_slice (i := i) v.val (listOf u.signers)
  have := h _ (slot_at' D hk v.val)
  change _ = u.slot v.val i at hc
  rw [← hc] at this a ⊢
  exact comes_of hℓ D hk this a
omit hℓ
include hJ in
theorem fails {e} (h : Fails y k e k') : After F u e k' := by
  rcases h with ⟨names, h⟩ | ⟨v, salts, hv, h⟩ | ⟨v, h | h | h⟩ | ⟨ctx, msg, aud, hm, h⟩ | ⟨l, b, h⟩
  · have p := at_ok (P := fun r => _) (D.offer k u names hk) h
    change (if _ then _ else _) at p
    split_ifs at p
    · exact after_same hk p rfl
    · obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := p
  · have p := at_ok (P := fun r => _) (D.begin k u v salts hk hv) h
    change (if _ then _ else _) at p
    split_ifs at p with c
    · exact after_same hk p rfl
    obtain ⟨w, s, r₀, -, -, -, p⟩ := p
    have nb := Option.not_isSome_iff_eq_none.1 (not_or.1 c).1
    rcases r₀ with z | a
    · cases p.1
    · cases a <;> cases p.1 <;> first
        | exact ⟨fun _ => p.2 ▸ hk, fun c => (c rfl).elim⟩
        | exact ⟨nofun, fun _ => ⟨_, p.2, (Opening.failed_batch ..).1.trans nb⟩⟩
  · rcases turn_cases (at_ok (P := fun r => _) (D.committed k u v hk) h) with p | ⟨z, hz, -, w, -, p⟩
    · exact after_same hk p rfl
    · exact after_inner hz p rfl (fun _ _ a => ⟨_, a.1⟩) fun _ _ => committed_err
  · rcases turn_cases (at_ok (P := fun r => _) (D.revealed k u v hk) h) with p | ⟨z, hz, -, p1, p2⟩
    · exact after_same hk p rfl
    by_cases c : ∀ j, ¬ u.Peer j
    · obtain ⟨w, -, p⟩ := p1 c
      exact after_inner hz p rfl (fun _ _ a => a.1.imp fun _ a => a.1) fun _ _ => revealed_err
    obtain ⟨j, hj⟩ := not_forall.1 c
    have p := p2 j (not_not.1 hj)
    dsimp only at p
    split_ifs at p
    · obtain ⟨l, -, ⟨⟩, p⟩ := p
      exact after_failed hz p (.inr (.inl ⟨_, rfl⟩))
    · obtain ⟨w, -, p⟩ := p
      exact after_inner hz p rfl (fun _ _ a => a.1.imp fun _ a => a.1) fun _ _ => revealed_err
  · rcases turn_cases (at_ok (P := fun r => _) (D.signed k u v hk) h) with p | ⟨z, hz, -, w, -, p⟩
    · exact after_same hk p rfl
    · exact after_inner hz p rfl (fun _ _ a => ⟨_, a.1⟩) fun _ _ => signed_err
  · have p := at_ok (P := fun r => _) (D.reveal k u ctx msg aud hk hm) h
    change (if _ then _ else _) at p
    split_ifs at p with c
    · exact after_same hk p rfl
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
    exact after_inner hz (p z hz) rfl (fun _ _ a => a.1.elim) fun _ _ => reveal_err
  · obtain ⟨p1, p2⟩ := at_ok (P := fun r => _) (D.pair k u l b hk) h
    by_cases c : ∀ i j q, ¬ u.Early O g l (bytes b.val) i j q
    · exact after_same hk (p1 c) rfl
    push_neg at c
    obtain ⟨i, j, q, c⟩ := c
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 c.1
    obtain ⟨q', v, -, hq, -, p⟩ := p2 i j q c z hz
    obtain ⟨t, ht, -⟩ := (D.sound k u hk).2.2.1 z hz
    exact after_inner hz p rfl (fun _ _ a => ⟨_, a.1⟩) fun _ _ => pair_err hJ ht hq
theorem foreign_same {y' : group.Group} (hy : dig y'.gid ≠ g.gid) {e} (h : Fails y' k e k') : k' = k := by
  let n : Slice U8 := (alloc.vec.Vec.new U8).deref
  let a : Array U8 32#usize := arr _ (0 : Key)
  let v₀ : Slice Text := (alloc.vec.Vec.new Text).deref
  let s₀ : Slice (Array U8 32#usize) := (alloc.vec.Vec.new _).deref
  rcases h with ⟨names, h⟩ | ⟨v, salts, hv, h⟩ | ⟨v, h | h | h⟩ | ⟨ctx, msg, aud, hm, h⟩ | ⟨l, b, h⟩
  · exact (at_ok (P := fun r => _) (D.foreign k u y' names v₀ s₀ n n a 0#u16 n hk hy).2.1 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v salts n n a 0#u16 n hk hy).2.2.1 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v s₀ n n a 0#u16 n hk hy).2.2.2.1 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v s₀ n n a 0#u16 n hk hy).2.2.2.2.2.1 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v s₀ n n a 0#u16 n hk hy).2.2.2.2.2.2.1 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v₀ s₀ ctx msg aud 0#u16 n hk hy).2.2.2.2.2.2.2 h).2
  · exact (at_ok (P := fun r => _) (D.foreign k u y' s₀ v₀ s₀ n n a l b hk hy).2.2.2.2.1 h).2
/-! ## Calls that pass keep the signers -/
theorem offer_moved {names out} (e : k.offer y names = ok (.Ok out, k')) : ∃ u', F k' u' ∧ u'.signers = u.signers := by
  have p := at_ok (P := fun r => _) (D.offer k u names hk) e
  change (if _ then _ else _) at p
  split_ifs at p
  exacts [(not_refuses p.1).elim, ⟨_, p.2, rfl⟩]
theorem begin_moved {v salts out} (hv : Roomy v) (e : k.begin y v salts = ok (.Ok out, k')) : ∃ u', F k' u' ∧ u'.signers = u.signers := by
  have p := at_ok (P := fun r => _) (D.begin k u v salts hk hv) e
  change (if _ then _ else _) at p
  split_ifs at p
  · exact (not_refuses p.1).elim
  obtain ⟨w, n, r₀, -, -, -, p⟩ := p
  rcases r₀ with z | b
  · exact ⟨_, p.2, rfl⟩
  · cases b <;> cases p.1
theorem committed_moved {v} (e : k.committed y v = ok (.Ok (), k')) : ∃ u', F k' u' ∧ u'.signers = u.signers := by
  rcases turn_cases (at_ok (P := fun r => _) (D.committed k u v hk) e) with p | ⟨z, -, -, w, -, p⟩
  · exact (not_refuses p.1).elim
  obtain ⟨_, _, -, -, p⟩ := inner_passed p
  exact ⟨_, p, rfl⟩
theorem reveal_moved {ctx msg aud out} (hm : Room ((msg : Slice U8).length + 2 ^ 22)) (e : k.reveal y ctx msg aud = ok (.Ok out, k')) :
    ∃ u', F k' u' ∧ u'.signers = u.signers := by
  have p := at_ok (P := fun r => _) (D.reveal k u ctx msg aud hk hm) e
  change (if _ then _ else _) at p
  by_cases c : u.batch = none
  · exact (not_refuses ((if_pos c).mp p).1).elim
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨_, _, -, -, p'⟩ := inner_passed ((if_neg c).mp p z hz)
  exact ⟨_, p', rfl⟩
include hJ in
theorem pair_parts {l b out} (e : k.request_pair y l b = ok (.Ok out, k')) : ∃ i j q z, ∃ q' c : Slice U8, u.Early O g l (bytes (b : Slice U8).val) i j q ∧
    u.batch = some z ∧ bytes q'.val = q ∧ Room q'.length ∧ c.val = b.val.drop 64 ∧ c.val ≠ [] ∧ OpenSession.pair_request z y l q' c = ok (.Ok out) ∧
      out.val.length = q'.val.length + 4675 ∧
      F k' { u with waits := some fun l => if l = i then .held (bytes c.val) else .due .Pair (bytes out.val), batch := some z } := by
  obtain ⟨p1, p2⟩ := at_ok (P := fun r => _) (D.pair k u l b hk) e
  by_cases c : ∀ i j q, ¬ u.Early O g l (bytes b.val) i j q
  · exact (not_refuses (p1 c).1).elim
  push_neg at c
  obtain ⟨i, j, q, c⟩ := c
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 c.1
  obtain ⟨q', v, eq, hq, ev, p⟩ := p2 i j q c z hz
  obtain ⟨t, ht, -⟩ := (D.sound k u hk).2.2.1 z hz
  obtain ⟨_, z', e₀, ⟨⟩, p'⟩ := inner_passed p
  obtain ⟨ez, e₁, n, -⟩ := pair_passed hJ ht hq e₀
  obtain ⟨_, _, e₂, -, len⟩ := pair_after hJ ht l q' v hq
  cases ok_injective (e₀.symm.trans e₂)
  exact ⟨i, j, q, z, q', v, c, hz, eq, hq, ev, n, e₁, len _ rfl, ez ▸ p'⟩
theorem revealed_moved {v out} (e : k.revealed y v = ok (.Ok out, k')) : ∃ u', F k' u' ∧ u'.signers = u.signers := by
  rcases turn_cases (at_ok (P := fun r => _) (D.revealed k u v hk) e) with p | ⟨z, hz, hf, p1, p2⟩
  · exact (not_refuses p.1).elim
  by_cases c : ∀ j, ¬ u.Peer j
  · obtain ⟨w, -, p⟩ := p1 c
    obtain ⟨_, _, -, -, p⟩ := inner_passed p
    exact ⟨_, p, rfl⟩
  obtain ⟨j, hj⟩ := not_forall.1 c
  have p := p2 j (not_not.1 hj)
  dsimp only at p
  by_cases short : 0 < (u.value v.val j).length ∧ (u.value v.val j).length < 4867
  · obtain ⟨_, -, ⟨⟩, -⟩ := (if_pos short).mp p
  obtain ⟨w, -, p⟩ := (if_neg short).mp p
  obtain ⟨_, _, -, -, p⟩ := inner_passed p
  exact ⟨_, p, rfl⟩
theorem signed_moved {v sig} (e : k.signed y v = ok (.Ok sig, k')) : ∃ u', F k' u' ∧ u'.batch = none := by
  rcases turn_cases (at_ok (P := fun r => _) (D.signed k u v hk) e) with p | ⟨z, hz, -, w, -, p⟩
  · exact (not_refuses p.1).elim
  obtain ⟨_, _, -, -, _, -, _, -, p⟩ := inner_passed p
  exact ⟨_, p, rfl⟩
omit hk in
include hJ in
theorem reached (gy : dig y.gid = g.gid) (r : Reach y k) : ∃ u, F k u := by
  induction r with
  | @new order k e =>
    obtain ⟨p1, p2⟩ := at_ok (D.new order) e
    obtain ⟨l, hl, eo⟩ : ∃ l : List (Fin ℓ.n), l.Perm (List.finRange _) ∧ nats order.val = l.map (·.val + 1) := by
      by_contra n; push_neg at n; exact not_refuses (p1 n)
    have := gives_ok (p2 l hl eo)
    exact ⟨_, this⟩
  | forget _ e ih => exact ih.elim fun u hk => ⟨_, at_ok (D.forget _ u _ hk) e⟩
  | foreign _ n e ih => exact ih.imp fun u hk => foreign_same D hk (fun c => n (Aeneas.Std.Array.ext _ _ (Sess.dig_inj.2 (c.trans gy.symm)))) e ▸ hk
  | call _ m ih =>
    obtain ⟨u, hk⟩ := ih
    rcases m with ⟨e, f⟩ | ⟨_, _, e⟩ | ⟨_, _, _, hv, e⟩ | ⟨_, e | ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, _, _, _, hm, e⟩ | ⟨_, _, _, e⟩
    · by_cases c : e = .Refused
      exacts [⟨_, (fails hJ D hk f).1 c⟩, ((fails hJ D hk f).2 c).imp fun _ => And.left]
    · exact (offer_moved D hk e).imp fun _ => And.left
    · exact (begin_moved D hk hv e).imp fun _ => And.left
    · exact (committed_moved D hk e).imp fun _ => And.left
    · exact (revealed_moved D hk e).imp fun _ => And.left
    · exact (signed_moved D hk e).imp fun _ => And.left
    · exact (reveal_moved D hk hm e).imp fun _ => And.left
    · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, p⟩ := pair_parts hJ D hk e; exact ⟨_, p⟩
end Rime.Tie.OpenTie.Face
