import Refine.QuorumLock.Statement.Stored
import Refine.QuorumLock.Proof.Game
import Refine.QuorumLock.Proof.Hash
/-! # The module stored -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust quorum_lock
open Common (Bytes)
open quorum_lock.share (Share)
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec

theorem Formed.body_length {s : Share} (h : Formed s) : (body s).length = 26 * (s.params.terms.val + 1) * (s.params.n.val + 1) := by
  have := h.1.f_lt
  rw [body, elemBytes_length, List.length_append, h.2.2.1.1, h.2.2.2.1, ← Nat.mul_add, Nat.mul_assoc]; congr 2; omega
theorem check_length (s : Share) : (check s).length = 32 := read_length ..
theorem wipe_array (a : Seed) : Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, e⟩ := each_ok (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) a.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, e]
theorem wipe_vec (a : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, e⟩ := each_ok (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) a.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]

theorem check_spec (p : Params) (inst : Seed) (k : Usize) (y : Slice U8) (hp : Valid p) (hi : k.val < p.n.val) :
    stored.check p inst k y ⦃ r => bytes r.val = Mldsa.read (stream "stored"
      (bytes inst.val ++ [.ofNat 256 (k.val + 1), .ofNat 256 p.n.val] ++ bytes y.val)) 0 32 ⦄ := by
  have := hp.most
  unfold stored.check Params.impl.n
  step*
  have a : byte i1 = .ofNat 256 (k.val + 1) := Fin.ext (by simp; scalar_tac)
  have b : byte i3 = .ofNat 256 p.n.val := Fin.ext (by simp; scalar_tac)
  rw [stream_eq _ s (by rw [s_post]; decide) (by simp [s_post]), ← a, ← b, r_post, s1_post, s2_post]
  simp [bytes]

theorem stored_len_spec : StoredLen := fun p hp => by
  have := hp.most; have := hp.terms
  have : 26 * (p.terms.val + 1) * (p.n.val + 1) ≤ 156 * 201 := Nat.mul_le_mul (by omega) (by omega)
  unfold stored.Params.stored_len stored.CHECK
  step*

theorem whole_spec (p : Params) (inst : Seed) (i : Usize) (b : Slice U8) (hp : Valid p) (hi : i.val < p.n.val) (n : ℕ)
    (hn : n = 26 * (p.terms.val + 1) * (p.n.val + 1)) (hb : b.val.length = n + 32) :
    stored.whole p inst i b ⦃ r => (r ↔ bytes (b.val.drop n) = Mldsa.read (stream "stored"
      (bytes inst.val ++ [.ofNat 256 (i.val + 1), .ofNat 256 p.n.val] ++ bytes (b.val.take n))) 0 32) ⦄ := by
  unfold stored.whole stored.whole_loop stored.CHECK
  step as ⟨m, hm⟩
  rw [← hn] at hm
  step as ⟨s, hs⟩
  replace hs : s.val = b.val.take m.val := by simp [hs, List.slice]
  step with check_spec p inst i s hp hi as ⟨due, hd⟩
  refine spec_bind (index_loop _ (fun k (w : U8) => w.val = 0 ↔ ∀ j < k, due.val[j]! = b.val[n + j]!)
    (fun w : U8 => w.val = 0 ↔ ∀ j < 32, due.val[j]! = b.val[n + j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun w hw => ?_
  · intro k it it' w hk e h
    simp only [stored.whole_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨m', hm'⟩
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, UScalar.val_xor, Nat.xor_eq_zero_iff, hx, hy, show z.val = n + k.val by omega,
      Nat.forall_lt_succ_right]
    exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩
  · intro it it' w e h
    simp only [stored.whole_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (wipe_array due) fun _ _ => (spec_ok _).2 ?_
  rw [decide_eq_true_eq, show w = 0#u8 ↔ w.val = 0 from ⟨congrArg _, fun q => UScalar.eq_of_val_eq q⟩, hw, ← hm, ← hs, ← hd, hm,
    bytes_injective.eq_iff]
  have l : due.val.length = 32 := by simp
  refine ⟨fun h => List.ext_getElem (by simp [hb]) fun j h1 h2 => ?_, fun h j hj => by rw [← h]; simp⟩
  have := h j (l ▸ h2)
  rw [getElem!_pos _ j h2, getElem!_pos _ _ (by omega)] at this
  simp [this]

theorem loads : Loads := fun p inst i b hp => by
  have bad : (∀ s : Share, s.params = p → s.instance = inst → s.index = i → Formed s → bytes b.val ≠ sealed s) →
      (ok (.Err .Malformed) : Result (core.result.Result Share Abort)) ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧ ∀ s, r = .Ok s ↔
        s.params = p ∧ s.instance = inst ∧ s.index = i ∧ Formed s ∧ bytes b.val = sealed s ⦄ :=
    fun h => (spec_ok _).2 ⟨by simp, fun s => ⟨by simp, fun ⟨a, a', c, d, e⟩ => absurd e (h s a a' c d)⟩⟩
  unfold stored.load Params.impl.n
  simp only [bind_tc_ok]
  split
  · exact bad fun s a _ c d => absurd d.2.1 (by rw [a, c]; scalar_tac)
  have hi : i.val < p.n.val := by scalar_tac
  step with stored_len_spec p hp as ⟨m, hm⟩
  generalize hn : 26 * (p.terms.val + 1) * (p.n.val + 1) = n at hm
  split
  · refine bad fun s a _ _ d e => ?_
    have := congrArg List.length e
    rw [sealed, List.length_append, d.body_length, check_length, a, hn, bytes_length] at this
    scalar_tac
  have hb : b.val.length = n + 32 := by scalar_tac
  have cut : ∀ s : Share, s.params = p → Formed s → (bytes b.val = sealed s ↔
      bytes (b.val.take n) = body s ∧ bytes (b.val.drop n) = check s) := fun s a d => by
    conv_lhs => rw [← List.take_append_drop n b.val, bytes_append]
    exact ⟨fun e => List.append_inj e (by rw [d.body_length, a, hn]; simp; omega), fun e => by rw [e.1, e.2, sealed]⟩
  step with whole_spec p inst i b hp hi n hn.symm hb as ⟨w, hw⟩
  split
  swap
  · refine bad fun s a a' c d e => ‹¬ _› (hw.2 ?_)
    obtain ⟨e1, e2⟩ := (cut s a d).1 e
    rw [e1, e2, check, named, a, a', c]
  step as ⟨k, hk⟩
  rw [hn] at hk
  step as ⟨x, hx⟩
  replace hx : x.val = b.val.take k.val := by simp [hx, List.slice]
  refine spec_mono (store_refines'.2 p inst i x hp) fun r hr => ⟨hr.1, fun s => (hr.2 s).trans ?_⟩
  refine and_congr_right fun a => and_congr_right fun a' => and_congr_right fun c => and_congr_right fun d => ?_
  rw [cut s a d, hx, hk]
  refine ⟨fun e => ⟨e, ?_⟩, (·.1)⟩
  rw [hw.1 ‹_›, e, check, named, a, a', c]; rfl

theorem sealed_spec (i : Usize) (s : Share) (h : Formed s) (hi : s.index = i) :
    stored.sealed s.params s.instance i s ⦃ r => bytes r.val.val = sealed s ⦄ := by
  have := h.1.most; have := h.1.terms
  have : 26 * (s.params.terms.val + 1) * (s.params.n.val + 1) ≤ 156 * 201 := Nat.mul_le_mul (by omega) (by omega)
  unfold stored.sealed
  step with store_refines'.1 s h as ⟨x, hx⟩
  have lx : x.val.length ≤ 156 * 201 := by rw [← bytes_length, hx]; exact h.body_length ▸ this
  step with check_spec s.params s.instance i x.deref h.1 (hi ▸ h.2.1) as ⟨z, hz⟩
  step with stored_len_spec _ h.1 as ⟨m, hm⟩
  refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity])) fun o ho => ?_
  step as ⟨t, ht⟩
  refine spec_bind (extend_spec _ _ (by simp [ho, ht, alloc.vec.Vec.with_capacity]; scalar_tac)) fun o' ho' => ?_
  refine spec_bind (wipe_vec x) fun _ _ => spec_bind (wipe_array z) fun _ _ => (spec_ok _).2 ?_
  rw [ho', ho, ht, bytes_append, bytes_append, deref_val, hx, to_slice_val, hz, deref_val, hx, ← hi]
  simp [alloc.vec.Vec.with_capacity, sealed, check, named, body]

theorem deal_spec [Ext] {p inst} {seed : Seed} {shares} (hp : Valid p) (nz : ∃ x ∈ seed.val, x ≠ 0#u8)
    (e : share.deal p inst seed = ok shares) (len : shares.val.length = p.n.val)
    (all : ∀ i s, shares.val[i]? = some s → s.params = p ∧ s.instance = inst ∧ s.index.val = i ∧ Formed s) :
    stored.deal p inst seed ⦃ r => ∃ out, r = .Ok out ∧ out.val.map (bytes ·.val.val) = shares.val.map sealed ⦄ := by
  have := hp.most
  unfold stored.deal stored.deal_loop Params.impl.n
  step with erased_spec seed as ⟨z, hz⟩
  rw [if_neg fun c => let ⟨x, m, ne⟩ := nz; ne (hz.1 c x m), e]
  clear hz nz e
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ p.n (by
    simp only [zeroize.Zeroizing.Insts.CoreCloneClone.clone, vec_clone, bind_tc_ok])) fun out ⟨_, lo⟩ => ?_
  refine spec_bind (index_loop _ (fun k (st : alloc.vec.Vec Share × alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) =>
      st.1.val = shares.val.take (p.n.val - k) ∧ st.2.val.length = p.n.val ∧
      (st.2.val.drop (p.n.val - k)).map (bytes ·.val.val) = (shares.val.drop (p.n.val - k)).map sealed)
    (fun r : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8)) => r.val.map (bytes ·.val.val) = shares.val.map sealed) _ _ _ (by simp)
    ⟨(List.take_of_length_le len.le).symm, lo, by
      show (out.val.drop p.n.val).map _ = (shares.val.drop p.n.val).map _
      rw [List.drop_of_length_le lo.le, List.drop_of_length_le len.le]; rfl⟩
    ?_ ?_) fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
  · rintro k it it' ⟨v, o⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [stored.deal_loop.body, Params.impl.n, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    have jn : j.val < shares.val.length := by omega
    have nk : p.n.val - k.val = j.val + 1 := by omega
    step as ⟨s, v', hs, hv⟩
    rw [h1, nk, List.take_add_one, List.getElem?_eq_getElem jn, Option.toList_some] at hs hv
    rw [List.getLast?_concat] at hs
    rw [List.dropLast_concat] at hv
    subst hs
    obtain ⟨a1, a2, a3, a4⟩ := all j.val _ (List.getElem?_eq_getElem jn)
    have := sealed_spec j _ a4 (UScalar.eq_of_val_eq a3)
    rw [a1, a2] at this
    step with this as ⟨y, hy⟩
    step as ⟨old, back, h0, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [show p.n.val - (k.val + 1) = j.val by omega]
    subst hb
    refine ⟨hv, by simpa using h2, ?_⟩
    rw [nk] at h3
    simp only [alloc.vec.Vec.set_val_eq]
    rw [List.drop_eq_getElem_cons jn, List.drop_eq_getElem_cons (by simp; omega), List.map_cons, List.map_cons, List.getElem_set_self, hy,
      List.drop_set_of_lt (by omega), h3]
  · rintro it it' ⟨v, o⟩ e ⟨-, -, h3⟩
    simp only [stored.deal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3⟩

theorem deals : Deals := by
  refine ⟨fun p inst seed z => ?_, fun F _ U X K T f p inst seed c hU hp hX hc nz => ?_⟩
  · obtain ⟨r, e, hr⟩ := spec_imp_exists (erased_spec seed)
    simp [stored.deal, e, hr.2 z]
  · obtain ⟨shares, e, h1, h2⟩ := spec_imp_exists (deal_refines' F U K T f p inst seed c hU hp hX hc)
    have all i s (h : shares.val[i]? = some s) := let ⟨a, b, c, d⟩ := h2 i s h; And.intro a (And.intro b (And.intro c d.formed))
    obtain ⟨_, e', out, rfl, ho⟩ := spec_imp_exists (deal_spec hp.1 nz e h1 all)
    refine ⟨shares, out, e, e', ho, fun i b hb => ?_⟩
    have := congrArg (·[i.val]?) ho
    simp only [List.getElem?_map, hb, Option.map_some] at this
    obtain ⟨s, hs, es⟩ := Option.map_eq_some_iff.1 this.symm
    obtain ⟨a1, a2, a3, a4⟩ := all _ _ hs
    obtain ⟨r, er, hr⟩ := spec_imp_exists (loads p inst i b.val.deref hp.1)
    exact ⟨s, hs, er.trans (congrArg _ ((hr.2 s).2 ⟨a1, a2, UScalar.eq_of_val_eq a3, a4, by rw [deref_val, es]⟩))⟩

theorem moved : Moved := fun s s' p inst i b x hs hp hb e => by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (loads p inst i b hp)
  obtain ⟨a1, -, -, a4, a5⟩ := (hr.2 s').1 (Result.ok_injective (er.symm.trans e))
  have same : check s' = check s := (List.append_inj' (a5.symm.trans hb) (by rw [check_length, check_length])).2
  refine (em (named s' = named s)).imp (fun h => ?_) (⟨·, same⟩)
  obtain ⟨h, hbody⟩ := List.append_inj h (by simp)
  obtain ⟨hi, hn⟩ := List.append_inj h (by simp)
  have m := hs.1.most; have m' := a4.1.most; have k := hs.2.1; have k' := a4.2.1
  simp only [List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true] at hn
  have en : s'.params.n = s.params.n := UScalar.eq_of_val_eq (by omega)
  have l := congrArg List.length hbody
  rw [a4.body_length, hs.body_length, en, Nat.mul_left_inj (by omega)] at l
  have et : s'.params.terms = s.params.terms := UScalar.eq_of_val_eq (by omega)
  have lim {l : List Elem} {n m l'} (h : AllReduced l n) (h' : AllReduced l' m) : ∀ a ∈ l ++ l', Limbs a := fun a m =>
    (List.mem_append.1 m).elim (fun m => (h.2 a m).limbs) fun m => (h'.2 a m).limbs
  obtain ⟨er, ec⟩ := List.append_inj (elemBytes_inj (lim a4.2.2.1 a4.2.2.2) (lim hs.2.2.1 hs.2.2.2) hbody)
    (by rw [a4.2.2.1.1, hs.2.2.1.1, et, a4.1.third, hs.1.third, en])
  refine ⟨?_, a1 ▸ en, a1 ▸ et⟩
  cases s; cases s'
  simp only [share.Share.mk.injEq]
  exact ⟨a1, Std.Array.ext _ _ (bytes_injective hi), UScalar.eq_of_val_eq (by simp only at hn m m' k k'; omega), alloc.vec.Vec.ext _ _ er,
    alloc.vec.Vec.ext _ _ ec⟩

theorem stored_refines' : StoredRefines := ⟨loads, deals, stored_len_spec⟩

section
open _root_.QuorumLock hiding Params Vote
variable {P : _root_.QuorumLock.Params} (S : Stage P)
theorem loaded_eq (G : S.Good) (seed : Seed) (nz : ∃ x ∈ seed.val, x ≠ 0#u8) : S.loaded seed = S.dealt := by
  funext w s Φ i
  obtain ⟨shares, out, e, e', ho, h⟩ := deals.2 P.F S.U (X := { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) }) _ _ _ S.p
    (S.R.inst s) seed (S.words Φ) G.root G.sized (fun _ _ => rfl) (G.words Φ).1 nz
  obtain ⟨held, es, -, -, h3, -⟩ := G.dealt w s Φ i
  have e0 : @share.deal { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) } S.p (S.R.inst s) (.repeat _ 0#u8) = ok shares := e
  have ek : (⟨.ofNat _ (S.R.index i)⟩ : Usize) = held.index := by
    rw [← h3]; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (BitVec.ofNat_toNat ..) |>.trans (by simp))
  have es' := es
  rw [Stage.dealt, e0, value_ok, Option.bind_some, ← h3] at es'
  have := congrArg (·[held.index.val]?) ho
  simp only [List.getElem?_map, es', Option.map_some] at this
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨t, ht, el⟩ := h _ b hb
  obtain rfl := Option.some.inj (ht.symm.trans es')
  rw [es, Stage.loaded, Stage.strings, e', value_ok, ek, ← h3]
  simp only [Option.bind_eq_bind, Option.bind_some, List.getElem?_map, hb, Option.map_some, el, value_ok]

theorem held_eq {F : Type} [Field F] {U : F} (hU : Root U) {a b : List Elem} {K n : ℕ} (hn : 0 < n) (ha : AllReduced a ((K + 1) * n))
    (hb : AllReduced b ((K + 1) * n)) (h : ∀ (k : Fin (K + 1)) (e : Fin n), elem U a[k.val * n + e.val]! = elem U b[k.val * n + e.val]!) : a = b := by
  refine List.ext_getElem (ha.1.trans hb.1.symm) fun m h1 h2 => elem_inj hU (ha.2 _ (List.getElem_mem _)) (hb.2 _ (List.getElem_mem _)) ?_
  have hm : m < (K + 1) * n := ha.1 ▸ h1
  have := h ⟨m / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hm)⟩ ⟨m % n, Nat.mod_lt _ hn⟩
  simp only [Nat.div_add_mod'] at this
  rwa [getElem!_pos a m h1, getElem!_pos b m h2] at this

/-- The string that the public deal gives to a corrupt party depends only on the polynomials that the adversary handed in. -/
theorem corrupt_strings (G : S.Good) (seed : Seed) (nz : ∃ x ∈ seed.val, x ≠ 0#u8) (w s) (Ψ Φ : Polys P) (same : Same Ψ Φ) :
    ∃ out out', @quorum_lock.stored.deal { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) } S.p (S.R.inst s) seed = ok (.Ok out) ∧
      @quorum_lock.stored.deal { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Ψ) } S.p (S.R.inst s) seed = ok (.Ok out') ∧
      out.val.length = S.p.n.val ∧ ∀ c ∈ P.Corrupt,
        (out.val[S.R.index c]?).map (bytes ·.val.val) = (out'.val[S.R.index c]?).map (bytes ·.val.val) := by
  have D (Θ : Polys P) := deals.2 P.F S.U (X := { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Θ) }) _ _ _ S.p
    (S.R.inst s) seed (S.words Θ) G.root G.sized (fun _ _ => rfl) (G.words Θ).1 nz
  have E (Θ : Polys P) := spec_imp_exists (deal_refines' P.F S.U (X := { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Θ) }) _ _ _ S.p
    (S.R.inst s) seed (S.words Θ) G.root G.sized (fun _ _ => rfl) (G.words Θ).1)
  obtain ⟨sh, out, e1, e2, m, -⟩ := D Φ
  obtain ⟨sh', out', e1', e2', m', -⟩ := D Ψ
  obtain ⟨t, f1, l, h⟩ := E Φ
  obtain ⟨t', f1', l', h'⟩ := E Ψ
  obtain rfl := Result.ok_injective (e1.symm.trans f1)
  obtain rfl := Result.ok_injective (e1'.symm.trans f1')
  refine ⟨out, out', e2, e2', by simpa [l] using congrArg List.length m, fun c hc => ?_⟩
  have lt := G.index_lt c
  rw [← List.getElem?_map, ← List.getElem?_map, m, m', List.getElem?_map, List.getElem?_map]
  have g := List.getElem?_eq_getElem (lt.trans_eq l.symm)
  have g' := List.getElem?_eq_getElem (lt.trans_eq l'.symm)
  obtain ⟨a1, a2, a3, a4⟩ := h _ _ g
  obtain ⟨b1, b2, b3, b4⟩ := h' _ _ g'
  rw [g, g']
  generalize sh.val[S.R.index c] = x at *
  generalize sh'.val[S.R.index c] = y at *
  have sz := G.sized
  have fl := sz.1.f_lt
  have r : x.rows.val = y.rows.val := by
    refine held_eq G.root (K := P.K) (n := P.f + 1) (by omega) ?_ ?_ fun k e => ?_
    · have := a4.formed.2.2.1; rwa [a1, sz.2.1, sz.2.2.1] at this
    · have := b4.formed.2.2.1; rwa [b1, sz.2.1, sz.2.2.1] at this
    · rw [a4.rows, b4.rows, a3, b3, ← S.R.point]
      have := (same k c hc).1 e
      simp only [evalAt, (G.words _).2] at this
      exact this
  have q : x.columns.val = y.columns.val := by
    have T : S.p.n.val - P.f = P.N - P.f := sz.2.2.2
    refine held_eq G.root (K := P.K) (n := P.N - P.f) (by have := sz.2.2.1; omega) ?_ ?_ fun k e => ?_
    · have := a4.formed.2.2.2; rwa [a1, sz.2.1, sz.2.2.1, T] at this
    · have := b4.formed.2.2.2; rwa [b1, sz.2.1, sz.2.2.1, T] at this
    · rw [a4.columns, b4.columns, a3, b3, ← S.R.point]
      have := (same k c hc).2 e
      simp only [evalAt, (G.words _).2] at this
      exact this
  simp only [Option.map_some, sealed, check, named, body, r, q, a1, b1, a2, b2, a3, b3]

theorem public_hides' : PublicHides := fun P S seed G nz => by
  have same : playedPublic S seed = played S := by
    refine congrArg (Common.Env.mk (played S).σ (played S).start) (funext fun q => funext fun ⟨w, st⟩ => ?_)
    cases q <;> simp only [loaded_eq S G _ (nz _)] <;> rfl
  refine ⟨same, fun A => same ▸ (code_hides' P S A G).2, fun w s Ψ Φ h => ?_⟩
  obtain ⟨o, o', e, e', lo, c⟩ := corrupt_strings S G _ (nz s) w s Ψ Φ h
  refine ⟨o.val.map (·.val), o'.val.map (·.val), by rw [Stage.strings, e, value_ok], by rw [Stage.strings, e', value_ok], fun x hx => ?_⟩
  have g := List.getElem?_eq_getElem ((G.index_lt x).trans_eq lo.symm)
  have := c x hx
  rw [g] at this
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨b.val, by rw [List.getElem?_map, g, Option.map_some, alloc.vec.Vec.ext _ _ (bytes_injective eb)],
    by rw [List.getElem?_map, hb, Option.map_some]⟩
end

end Refine.QuorumLock
