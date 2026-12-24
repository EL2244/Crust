import Refine.GyreHelped.Proof.Base
/-! # A value of the crate for each value of the specification -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

theorem Small.fits {α : Type} {l : List α} (h : Small l) : l.length ≤ Usize.max := by
  have := usize_big
  unfold Small at h; omega
theorem small_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (h : n < 2 ^ 32) : Small (ofFn f) := by rwa [Small, List.length_ofFn]
theorem exists_list {α β : Type} {R : α → β → Prop} {l : List β} (h : ∀ y ∈ l, ∃ x, R x y) : ∃ v, List.Forall₂ R v l := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons y l ih =>
    obtain ⟨x, hx⟩ := h y (by simp)
    obtain ⟨v, hv⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨x :: v, .cons hx hv⟩
theorem exists_vec {α β : Type} {R : α → β → Prop} {l : List β} (hl : Small l) (h : ∀ y ∈ l, ∃ x, R x y) :
    ∃ v : alloc.vec.Vec α, List.Forall₂ R v.val l := by
  obtain ⟨v, hv⟩ := exists_list h
  exact ⟨.from v (hv.length_eq ▸ hl.fits), by simpa using hv⟩
theorem exists_map {α β : Type} {f : α → β} {l : List β} (hl : Small l) (h : ∀ y ∈ l, ∃ x, f x = y) :
    ∃ v : alloc.vec.Vec α, v.val.map f = l := by
  obtain ⟨v, hv⟩ := exists_vec (R := fun x y => f x = y) hl h
  exact ⟨v, by rwa [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]⟩
theorem exists_u32 {n : ℕ} (h : n < 2 ^ 32) : ∃ a : U32, a.val = n := ⟨_, u32_mk_val n h⟩
theorem exists_usize {n : ℕ} (h : n < 2 ^ 32) : ∃ a : Usize, a.val = n := ⟨_, usize_mk_val n (by have := usize_big; omega)⟩
theorem exists_nats {l : List ℕ} (hl : Small l) (h : ∀ x ∈ l, x < 2 ^ 32) : ∃ v : alloc.vec.Vec U32, nats v.val = l :=
  exists_map hl fun x hx => exists_u32 (h x hx)
theorem exists_words {x : List Fq} (h : Small x) : ∃ v : alloc.vec.Vec U32, Holds v.val x := by
  refine exists_nats (by simpa [Small] using h) fun a ha => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  exact (ZMod.val_lt y).trans (by decide)
theorem exists_row (n : Usize) (hn : n.val < 2 ^ 32) (x : Fin n.val → Fq) : ∃ a : Array U32 n, Holds a.val (ofFn x) := by
  obtain ⟨v, hv⟩ := exists_words (small_ofFn x hn)
  exact ⟨.from v.val (by simpa using hv.length), by simpa using hv⟩
theorem exists_elems {y : List F11} (h : Small y) : ∃ v : alloc.vec.Vec (Array U32 11#usize), HoldsF v.val y :=
  exists_vec h fun y _ => exists_row 11#usize (by simp) (coords y)
theorem exists_array (n : Usize) {b : Bytes} (h : b.length = n.val) : ∃ a : Array U8 n, bytes a.val = b :=
  ⟨.from (unbytes b) (by simpa using h), by simp⟩
theorem exists_strings (n : Usize) {l : List Bytes} (hl : Small l) (h : ∀ b ∈ l, b.length = n.val) :
    ∃ v : alloc.vec.Vec (Array U8 n), Strings v.val l := exists_map hl fun b hb => exists_array n (h b hb)
theorem exists_bytes {b : Bytes} (h : Small b) : ∃ v : alloc.vec.Vec U8, bytes v.val = b :=
  ⟨.from (unbytes b) (by simpa using h.fits), by simp⟩
theorem exists_slice {b : Bytes} (h : Small b) : ∃ v : Slice U8, bytes v.val = b :=
  ⟨.from (unbytes b) (by simpa using h.fits), by simp⟩

/-- The lock field has `q^11` elements. -/
theorem card_F11 : Fintype.card F11 = q ^ 11 := by
  have e : Nat.card (Fin 11 → Fq) = Nat.card F11 := Nat.card_eq_of_bijective elem ⟨elem_injective, fun y => ⟨_, elem_coords y⟩⟩
  rw [Fintype.card_eq_nat_card, ← e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

variable {P : Setting}
theorem Setting.N_lt (P : Setting) : P.N < 2 ^ 32 := by have := P.signers; omega
theorem Setting.m_lt (P : Setting) : P.m < 2 ^ 32 := by have := P.helpers; omega
theorem Setting.k_lt (P : Setting) : P.k < 2 ^ 32 := by have := P.helpers; omega
theorem small_finRange {n : ℕ} (h : n < 2 ^ 32) : Small (List.finRange n) := by rwa [Small, List.length_finRange]

theorem exists_pin (P : Setting) : ∃ x, IsPin x P := by
  have := P.signers; have := P.helpers
  obtain ⟨r, e0⟩ := exists_array 32#usize (b := ofFn P.a.1) (by simp)
  obtain ⟨t, e1⟩ := exists_words (small_ofFn P.t (by norm_num))
  obtain ⟨a, e2⟩ := exists_usize P.N_lt
  obtain ⟨b, e3⟩ := exists_usize (n := P.T) (by omega)
  obtain ⟨c, e4⟩ := exists_usize P.m_lt
  obtain ⟨d, e5⟩ := exists_usize (n := P.h) (by omega)
  obtain ⟨e, e6⟩ := exists_usize P.k_lt
  obtain ⟨f, e7⟩ := exists_usize (n := P.level) (by omega)
  exact ⟨⟨r, t, .make 6#usize [a, b, c, d, e, f]⟩, e0, e1, by simp [nats, Array.make, *]⟩
theorem exists_holderKey (y : HolderKey P) (h1 : ∀ i, (y.holder i).length = 32) (h2 : ∀ a, (y.helper a).length = 32) :
    ∃ x, IsHolderKey x y := by
  obtain ⟨me, e0⟩ := exists_usize (y.me.2.trans P.N_lt)
  obtain ⟨s1, e1⟩ := exists_words (small_ofFn y.s1 (by norm_num))
  obtain ⟨σ, e2⟩ := exists_vec (R := fun (v : alloc.vec.Vec (Array U32 11#usize)) i => HoldsF v.val (ofFn (y.sigma i)))
    (small_finRange P.N_lt) fun i _ => exists_elems (small_ofFn _ (by norm_num))
  obtain ⟨k, e3⟩ := exists_elems (small_ofFn y.K (by norm_num))
  obtain ⟨u, e4⟩ := exists_strings 32#usize (small_ofFn y.holder P.N_lt) (List.forall_mem_ofFn_iff.2 h1)
  obtain ⟨v, e5⟩ := exists_strings 32#usize (small_ofFn y.helper P.m_lt) (List.forall_mem_ofFn_iff.2 h2)
  obtain ⟨c, e6⟩ := exists_array 64#usize P.kid_length
  obtain ⟨z, e7⟩ := exists_pin P
  exact ⟨⟨me, c, s1, σ, k, u, v, z⟩, e0, e1, e2, e3, e4, e5, e6, e7⟩
theorem exists_helperKey (y : HelperKey P) (h1 : ∀ i, (y.holder i).length = 32) (h2 : ∀ a, (y.peer a).length = 32) :
    ∃ x, IsHelperKey x y := by
  obtain ⟨me, e0⟩ := exists_usize (y.me.2.trans P.m_lt)
  obtain ⟨k, e2⟩ := exists_vec (R := fun (v : alloc.vec.Vec (Array U32 11#usize)) i => HoldsF v.val (ofFn (y.K i)))
    (small_finRange P.N_lt) fun i _ => exists_elems (small_ofFn _ (by norm_num))
  obtain ⟨u, e4⟩ := exists_strings 32#usize (small_ofFn y.holder P.N_lt) (List.forall_mem_ofFn_iff.2 h1)
  obtain ⟨v, e5⟩ := exists_strings 32#usize (small_ofFn y.peer P.m_lt) (List.forall_mem_ofFn_iff.2 h2)
  obtain ⟨c, e6⟩ := exists_array 64#usize P.kid_length
  obtain ⟨z, e7⟩ := exists_pin P
  exact ⟨⟨me, c, k, u, v, z⟩, e0, e2, e4, e5, e6, e7⟩
theorem small_flat {S : List (Fin P.N)} (h : S.length ≤ 1024) (s : Share P.N) : Small (s.flat S) := by
  rw [Small, Share.flat_length]; omega
theorem exists_share (a : Attempt P) (h : a.Formed) : ∃ x, IsShare x a := by
  have hS : a.S.length ≤ 1024 := by have := h.2.1; have := P.signers; omega
  obtain ⟨l, e0⟩ := exists_array 64#usize (b := ofFn a.id.1) (by simp only [List.length_ofFn]; rfl)
  obtain ⟨g, e1⟩ := exists_u32 a.id.2.1.2
  obtain ⟨s, e2⟩ := exists_u32 a.id.2.2.2
  obtain ⟨S, e3⟩ := exists_nats (l := a.S.map Fin.val) (by rw [Small, List.length_map]; omega)
    (List.forall_mem_map.2 fun j _ => j.2.trans P.N_lt)
  obtain ⟨d, e4⟩ := exists_words (small_ofFn a.d (by norm_num))
  obtain ⟨v, e5⟩ := exists_words (small_flat hS a.share)
  exact ⟨⟨l, g, s, S, d, v⟩, ⟨e0, e1, e2⟩, e3, e4, e5, h⟩
theorem exists_ready (g : Ready P.k) : ∃ x, IsReady x g := by
  obtain ⟨a, e0⟩ := exists_words (small_ofFn g.xi (by norm_num))
  obtain ⟨b, e1⟩ := exists_words (small_ofFn g.x (by norm_num))
  obtain ⟨c, e2⟩ := exists_words (small_ofFn g.e (by norm_num))
  obtain ⟨m, e3⟩ := exists_words (small_ofFn g.m (by norm_num))
  obtain ⟨d, e4⟩ := exists_vec (R := fun (v : alloc.vec.Vec U32) s => Holds v.val (ofFn (g.lane s).2))
    (small_finRange P.k_lt) fun i _ => exists_words (small_ofFn _ (by norm_num))
  obtain ⟨v, e5⟩ := exists_map (f := id) (small_ofFn (fun s => (g.lane s).1) P.k_lt) fun y _ => ⟨y, rfl⟩
  exact ⟨⟨a, b, c, m, d, v, .repeat _ 0#u8⟩, e0, e1, e2, e3, e4, by simpa using e5⟩
theorem exists_sender (y : Sender P) (h1 : ∀ i, (y.key.holder i).length = 32) (h2 : ∀ a, (y.key.peer a).length = 32)
    (h3 : y.rid.length = 64) (h4 : Small y.groups) (h5 : y.kid.length = 64) : ∃ x, IsSender x y := by
  obtain ⟨c, e4⟩ := exists_array 64#usize h5
  obtain ⟨k, e0⟩ := exists_helperKey y.key h1 h2
  obtain ⟨r, e1⟩ := exists_array 64#usize h3
  obtain ⟨g, e2⟩ := exists_vec (R := fun v (g : Ready P.k × Bool) => IsReady v g.1) h4 fun g _ => exists_ready g.1
  obtain ⟨s, e3⟩ := exists_map (f := id) (l := y.groups.map (·.2)) (by simpa [Small] using h4) fun y _ => ⟨y, rfl⟩
  exact ⟨⟨k, c, r, g, s⟩, e0, e1, e2, by simpa using e3, e4⟩
theorem exists_request (r : Request) (h : r.Fits) : ∃ x, IsRequest x r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g, e0⟩ := exists_words (x := r.groups) (by unfold Small; omega)
  obtain ⟨s, e1⟩ := exists_words (x := r.signers) (by unfold Small; omega)
  obtain ⟨n, e2⟩ := exists_strings 64#usize (l := r.nonces) (by unfold Small; omega) h6
  obtain ⟨l, e3⟩ := exists_u32 (n := r.level) (by omega)
  obtain ⟨a, e4⟩ := exists_words (x := r.senders) (by unfold Small; omega)
  exact ⟨⟨g, s, n, l, a⟩, e0, e1, e2, e3, e4⟩
theorem take_length {n : ℕ} (h : n ≤ 256) (o : Out) : (take n o).length = n := by
  rw [take, List.length_take, List.length_ofFn]; omega
theorem exists_fixed (mu : Bytes) (d : Vec 6 Fq) (e : Fin 308 → Fq) : ∃ (xe w1 : alloc.vec.Vec U32) (ct : Array U8 64#usize)
    (c : Array U32 256#usize), Fixed mu d e xe.val w1.val ct.val c.val := by
  obtain ⟨xe, e0⟩ := exists_words (small_ofFn e (by norm_num))
  obtain ⟨w1, e1⟩ := exists_nats (small_ofFn (fun k => (Layer.highOfPacked d e k).val) (by norm_num))
    (List.forall_mem_ofFn_iff.2 fun k => (ZMod.val_lt _).trans (by norm_num))
  obtain ⟨ct, e2⟩ := exists_array 64#usize (b := take 48 (H (mu ++ w1Encode (Layer.highOfPacked d e))) ++ List.replicate 16 0)
    (by rw [List.length_append, take_length (by norm_num)]; rfl)
  obtain ⟨c, e3⟩ := exists_row 256#usize (by simp) (Fips204.Ntt.ntt fun k => (Wrapped.chal H mu (Layer.highOfPacked d e) k : Fq))
  exact ⟨xe, w1, ct, c, e0, e1, e2, e3⟩
theorem exists_attempt (O : Oracles) (me : Fin P.N) (y : Attempt P × Stage) (h : y.1.Formed) (hm : me ∈ y.1.S) :
    ∃ x, IsAttempt O me x y := by
  obtain ⟨a, st⟩ := y
  obtain ⟨s, hs⟩ := exists_share a h
  have mu (msg) := exists_array 64#usize (b := P.mu msg) (take_length (by norm_num) _)
  have dig (f : Fin 64 → Fin 256) := exists_array 64#usize (b := ofFn f) (by simp only [List.length_ofFn]; rfl)
  cases st with
  | held => exact ⟨⟨s, .Held, default, default, default, default, default, default⟩, hs, hm, rfl⟩
  | first msg =>
    obtain ⟨u, hu⟩ := mu msg
    obtain ⟨c, hc⟩ := dig _
    exact ⟨⟨s, .First, u, c, default, default, default, default⟩, hs, hm, rfl, hu, hc⟩
  | second msg e =>
    obtain ⟨u, hu⟩ := mu msg
    obtain ⟨c, hc⟩ := dig _
    obtain ⟨xe, w1, ct, ch, hf⟩ := exists_fixed (P.mu msg) a.d e
    exact ⟨⟨s, .Second, u, c, xe, w1, ct, ch⟩, hs, hm, rfl, hu, hc, hf⟩
theorem exists_signer (O : Oracles) (y : Signer P) (h1 : ∀ i, (y.key.holder i).length = 32) (h2 : ∀ a, (y.key.helper a).length = 32)
    (h3 : Small y.nonces ∧ ∀ b ∈ y.nonces, b.length = 64) (h4 : Small y.held ∧ ∀ a ∈ y.held, a.1.Formed ∧ y.key.me ∈ a.1.S)
    (h5 : y.issued < 2 ^ 64) : ∃ x, IsSigner O x y := by
  obtain ⟨k, e0⟩ := exists_holderKey y.key h1 h2
  obtain ⟨n, e1⟩ := exists_strings 64#usize h3.1 h3.2
  obtain ⟨a, e2⟩ := exists_vec h4.1 fun a ha => exists_attempt O y.key.me a (h4.2 a ha).1 (h4.2 a ha).2
  exact ⟨⟨k, n, ⟨BitVec.ofNat 64 y.issued⟩, a⟩, e0, e1, e2, Nat.mod_eq_of_lt h5⟩
theorem exists_session (y : Session P) (h1 : y.a.Formed) (h2 : y.mu.length = 64) (h3 : y.chain.length = 64)
    (h4 : y.e = none → y.psi = none) : ∃ x, IsSession x y := by
  obtain ⟨a, mu, chain, e, psi⟩ := y
  obtain ⟨s, hs⟩ := exists_share a h1
  obtain ⟨u, hu⟩ := exists_array 64#usize h2
  obtain ⟨c, hc⟩ := exists_array 64#usize h3
  cases e with
  | none =>
    obtain rfl := h4 rfl
    obtain ⟨z, hz⟩ := exists_array 64#usize (b := List.replicate 64 0) rfl
    exact ⟨⟨s.label, s.group, s.lane, s.signers, u, s.d_low, s.values, c, .new _, .new _, z, default, .new _, .new _⟩, hs, hu, hc,
      ⟨rfl, rfl, hz⟩, rfl⟩
  | some e =>
    obtain ⟨xe, w1, ct, ch, hf⟩ := exists_fixed mu a.d e
    cases psi with
    | none => exact ⟨⟨s.label, s.group, s.lane, s.signers, u, s.d_low, s.values, c, xe, w1, ct, ch, .new _, .new _⟩, hs, hu, hc, hf, rfl⟩
    | some v =>
      obtain ⟨p1, e1⟩ := exists_words (small_ofFn v.1 (by norm_num))
      obtain ⟨p2, e2⟩ := exists_words (small_ofFn v.2 (by norm_num))
      exact ⟨⟨s.label, s.group, s.lane, s.signers, u, s.d_low, s.values, c, xe, w1, ct, ch, p1, p2⟩, hs, hu, hc, hf, e1, e2⟩
theorem exists_handed (y : Handed P) (h1 : y.request.Fits) (h2 : y.request.Rules P) (h3 : Small y.takes ∧ ∀ b ∈ y.takes, Small b) :
    ∃ x, IsHanded x y := by
  have hg : y.request.groups.length < 2 ^ 32 := by have := h1.1; omega
  have hS : (y.request.S P).length ≤ 1024 := (List.length_filterMap_le _ _).trans h1.2.1
  have table {f : Fin y.request.groups.length → Fin P.k → List ℕ} (h : ∀ p s, ∃ v : alloc.vec.Vec U32, nats v.val = f p s) :
      ∃ v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32)), v.val.map (·.val.map fun v => nats v.val) = ofFn fun p => ofFn (f p) :=
    exists_map (small_ofFn _ hg) (List.forall_mem_ofFn_iff.2 fun p =>
      exists_map (small_ofFn _ P.k_lt) (List.forall_mem_ofFn_iff.2 (h p)))
  obtain ⟨l, e0⟩ := exists_array 64#usize (b := ofFn y.label) (by simp only [List.length_ofFn]; rfl)
  obtain ⟨r, e1⟩ := exists_request y.request h1
  obtain ⟨s, e2⟩ := table (f := fun p s => if (y.lane p s).1 then [] else ((y.share p s).flat (y.request.S P)).map ZMod.val)
    fun p s => by
      split
      · exact ⟨.new _, rfl⟩
      · exact exists_words (small_flat hS _)
  obtain ⟨d, e3⟩ := table (f := fun p s => ofFn fun c => ((y.lane p s).2 c).val) fun p s =>
    exists_nats (small_ofFn _ (by norm_num)) (List.forall_mem_ofFn_iff.2 fun c => ((y.lane p s).2 c).2.trans (by norm_num))
  obtain ⟨v, e4⟩ := exists_map (f := fun v : alloc.vec.Vec Bool => v.val) (small_ofFn (fun p => ofFn fun s => (y.lane p s).1) hg)
    (List.forall_mem_ofFn_iff.2 fun p => ⟨.from _ (small_ofFn (fun s => (y.lane p s).1) P.k_lt).fits, by simp⟩)
  obtain ⟨t, e5⟩ := exists_map (f := fun v : alloc.vec.Vec U8 => bytes v.val) h3.1 fun b hb => exists_bytes (h3.2 b hb)
  exact ⟨⟨l, r, s, d, v, t⟩, e0, e1, ⟨h1, h2⟩, e2, e3, e4, e5⟩
end Refine.GyreHelped
