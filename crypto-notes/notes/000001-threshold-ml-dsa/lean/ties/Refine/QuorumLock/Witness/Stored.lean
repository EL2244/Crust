import Refine.QuorumLock.Witness.Stage
import Fips204.Witness.Keccak
/-! # Stored shares: what loads, and what does not -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust quorum_lock
open Common (Bytes)

/-- **Witness and control.** At each setting, instance and party, the share of zeros loads under its own check, so a writer who forms
the check passes. Its body under any other ending is refused, though the inner load takes this body. -/
def Rewrites : Prop := ∀ p inst (i : Usize), Valid p → i.val < p.n.val → ∃ (s : share.Share) (b x : Slice U8),
  (∀ y ∈ body s, y = 0) ∧ bytes b.val = sealed s ∧ stored.load p inst i b = ok (.Ok s) ∧
  bytes x.val = body s ∧ share.Share.load p inst i x = ok (.Ok s) ∧
  ∀ (b' : Slice U8) t, bytes b'.val = body s ++ t → t ≠ check s → stored.load p inst i b' = ok (.Err .Malformed)
/-- **A writer can file a share again.** Rows and columns that load at one place load under each instance and party, with a new check. -/
def Refiles : Prop := ∀ p inst i (b : Slice U8) s, Valid p → stored.load p inst i b = ok (.Ok s) → ∀ inst' (i' : Usize), i'.val < p.n.val →
  ∃ (b' : Slice U8) (s' : share.Share), stored.load p inst' i' b' = ok (.Ok s') ∧ s'.rows = s.rows ∧ s'.columns = s.columns
/-- **Control on cSHAKE256.** At 3 of 4, a string that loads for the first party of one instance is refused for the second party and
under another instance, and a string of zeros of this length is refused. -/
def Misfiled : Prop := ∃ p, Params.new 4#usize 32#usize = ok (.Ok p) ∧ ∃ (b z : Slice U8) (s : share.Share),
  stored.load p (.repeat _ 0#u8) 0#usize b = ok (.Ok s) ∧ stored.load p (.repeat _ 0#u8) 1#usize b = ok (.Err .Malformed) ∧
  stored.load p (.repeat _ 1#u8) 0#usize b = ok (.Err .Malformed) ∧
  z.val = .replicate b.val.length 0#u8 ∧ stored.load p (.repeat _ 0#u8) 0#usize z = ok (.Err .Malformed)

theorem string_of (x : Bytes) (h : x.length ≤ 2 ^ 20) : ∃ b : Slice U8, bytes b.val = x :=
  ⟨.from (unbytes x) (by simp [unbytes]; scalar_tac), by simp⟩
theorem refused {p inst i} {b : Slice U8} (hp : Valid p)
    (h : ∀ s : share.Share, s.params = p → s.instance = inst → s.index = i → Formed s → bytes b.val ≠ sealed s) :
    stored.load p inst i b = ok (.Err .Malformed) := by
  obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (stored_refines.1 p inst i b hp)
  cases r with
  | Err _ => rw [e, h1 _ rfl]
  | Ok s => exact let ⟨a, a', c, d, f⟩ := (h2 s).1 rfl; absurd f (h s a a' c d)
theorem any_loads (s : share.Share) (f : Formed s) : ∃ b : Slice U8, bytes b.val = sealed s ∧
    stored.load s.params s.instance s.index b = ok (.Ok s) := by
  have := f.1.most; have := f.1.terms
  have cap : 26 * (s.params.terms.val + 1) * (s.params.n.val + 1) ≤ 156 * 201 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨b, eb⟩ := string_of (sealed s) (by
    rw [sealed, List.length_append, f.body_length, check_length]; exact (Nat.add_le_add_right cap _).trans (by norm_num))
  obtain ⟨r, e, -, h⟩ := spec_imp_exists (stored_refines.1 s.params s.instance s.index b f.1)
  exact ⟨b, eb, e.trans (congrArg _ ((h s).2 ⟨rfl, rfl, rfl, f, eb⟩))⟩
theorem refiles : Refiles := fun p inst i b s hp e inst' i' hi => by
  obtain ⟨r, er, -, h⟩ := spec_imp_exists (stored_refines.1 p inst i b hp)
  obtain ⟨rfl, -, -, f, -⟩ := (h s).1 (Result.ok_injective (er.symm.trans e))
  obtain ⟨b', -, e'⟩ := any_loads { s with «instance» := inst', index := i' } ⟨f.1, hi, f.2.2⟩
  exact ⟨b', _, e', rfl, rfl⟩
theorem rewrites : Rewrites := fun p inst i hp hi => by
  obtain ⟨-, -, -, b4, b5, -⟩ := Sized.bounds ⟨hp, rfl, rfl, rfl⟩
  have := hp.most; have := hp.terms
  have cap : 26 * (p.terms.val + 1) * (p.n.val + 1) ≤ 156 * 201 := Nat.mul_le_mul (by omega) (by omega)
  let v (n : ℕ) (h : n ≤ 1200) : alloc.vec.Vec Elem := .from (.replicate n field.ZERO) (by simp; scalar_tac)
  have ev n h : (v n h).val = .replicate n field.ZERO := alloc.vec.Vec.from_val _ _
  have all n h : AllReduced (v n h).val n := ⟨by simp [ev], fun a m => List.eq_of_mem_replicate (ev n h ▸ m) ▸ zero_reduced⟩
  let s : share.Share := ⟨p, inst, i, v _ b5, v _ b4⟩
  have f : Formed s := ⟨hp, hi, all _ b5, all _ b4⟩
  obtain ⟨b, eb, e⟩ := any_loads s f
  obtain ⟨x, ex⟩ := string_of (body s) (by rw [f.body_length]; exact cap.trans (by norm_num))
  obtain ⟨r', e', -, h'⟩ := spec_imp_exists (store_refines.2 p inst i x hp)
  refine ⟨s, b, x, fun y m => ?_, eb, e, ex,
    e'.trans (congrArg _ ((h' s).2 ⟨rfl, rfl, rfl, f, ex⟩)), fun b' t et ne => refused hp fun s' a a' c d es => ne ?_⟩
  · simp only [body, s, ev, elemBytes, List.mem_flatten, List.mem_map, List.mem_append, List.mem_replicate] at m
    obtain ⟨_, ⟨a, ha, rfl⟩, m⟩ := m
    obtain rfl : a = field.ZERO := ha.elim (·.2) (·.2)
    revert y; unfold field.ZERO; decide +kernel
  · obtain ⟨e1, e2⟩ := List.append_inj (et.symm.trans es) (by rw [f.body_length, d.body_length, a])
    rw [e2, check, check, named, named, ← e1, a, a', c]

/-- The first byte of the check on x. -/
noncomputable def first (x : Bytes) : ℕ :=
  Fips204.Twin.stream 136 0x04 (Mldsa.cshakeHead [] ("quorum-lock/stored".toList.map fun c => .ofNat 256 c.toNat) ++ x) 1 / 256 ^ 0 % 256
theorem first_eq (s : share.Share) : ((check s).headD 0).val = first (named s) := by
  rw [first, ← Fips204.Twin.sponge_eq 136 (by decide) 0x04 (by decide) _ 1 0 (by decide), Fips204.Keccak.sponge_eq_spongeP,
    Mldsa.labelled_eq _ _ (by decide)]
  rfl
set_option maxRecDepth 100000 in
theorem firsts : let at' (a j : Fin 256) := first (.replicate 32 a ++ [j, 4] ++ .replicate 780 0)
    at' 0 1 ≠ at' 0 2 ∧ at' 0 1 ≠ at' 1 1 ∧ at' 0 1 ≠ 0 := by
  rewrite [show first = fun x => Fips204.Twin.stream 136 0x04
    (Mldsa.cshakeHead [] ("quorum-lock/stored".toList.map fun c => .ofNat 256 c.toNat) ++ x) 1 / 256 ^ 0 % 256 from rfl,
    Mldsa.cshakeHead, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem misfiled : Misfiled := by
  let p : Params := ⟨4#usize, 1#usize, 5#usize, 10#usize, 32#usize⟩
  have hp : Valid p := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨s, b, -, zero, eb, e, -⟩ := rewrites p (.repeat _ 0#u8) 0#usize hp (by decide)
  obtain ⟨r, er, -, hr⟩ := spec_imp_exists (stored_refines.1 p (.repeat _ 0#u8) 0#usize b hp)
  obtain ⟨a, a', c, d, -⟩ := (hr s).1 (Result.ok_injective (er.symm.trans e))
  have len (t : share.Share) (q : t.params = p) (f : Formed t) : (body t).length = 780 := by rw [f.body_length, q]; rfl
  have flat : body s = .replicate 780 0 := List.eq_replicate_iff.2 ⟨len s a d, zero⟩
  have at' (t : share.Share) (x : U8) (k : Usize) (q : t.params = p) (q' : t.instance = .repeat _ x) (q'' : t.index = k)
      (z : body t = .replicate 780 0) : named t = .replicate 32 (byte x) ++ [.ofNat 256 (k.val + 1), 4] ++ .replicate 780 0 := by
    rw [named, q, q', q'', z, Std.Array.repeat_val, bytes, List.map_replicate]; rfl
  have other (x k) (ne : first (.replicate 32 0 ++ [1, 4] ++ .replicate 780 0) ≠
      first (.replicate 32 (byte x) ++ [.ofNat 256 (k.val + 1), 4] ++ .replicate 780 0)) :
      stored.load p (.repeat _ x) k b = ok (.Err .Malformed) := refused hp fun t q q' q'' f et => ne <| by
    obtain ⟨e1, e2⟩ := List.append_inj (eb.symm.trans et) (by rw [len s a d, len t q f])
    rw [← at' t x k q q' q'' (e1 ▸ flat), ← first_eq, ← e2, first_eq, at' s _ _ a a' c flat]; rfl
  have lb : b.val.length = 812 := by rw [← bytes_length, eb, sealed, List.length_append, len s a d, check_length]
  obtain ⟨z, ez⟩ := string_of (.replicate 812 0) (by rw [List.length_replicate]; norm_num)
  refine ⟨p, ?_, b, z, s, e, other _ _ firsts.1, other _ _ firsts.2.1, bytes_injective ?_, refused hp fun t q q' q'' f et => firsts.2.2 ?_⟩
  · obtain ⟨r, e, h⟩ := spec_imp_exists (params_refine.1 4#usize 32#usize 5#usize 10#usize)
    rw [params_refine.2, e]
    rcases r with ⟨n, f, k, t, x⟩ | _
    · obtain ⟨v, rfl, rfl, rfl, rfl⟩ := h
      rw [show f = 1#usize from UScalar.eq_of_val_eq (v.third.trans (show ((4#usize : Usize).val - 1) / 3 = _ by decide))]
    · exact absurd (by decide) h.2
  · rw [ez, lb, bytes, List.map_replicate]; rfl
  · obtain ⟨e1, e2⟩ := List.append_inj ((List.replicate_add 780 32 0).symm.trans (ez.symm.trans et)) (by rw [len t q f, List.length_replicate])
    have := first_eq t
    rw [← e2, at' t _ _ q q' q'' e1.symm] at this
    exact this.symm

/-- On seeds that are not zero, all parties load the strings of the public deal and lock, and Open gives every payload. -/
theorem stored_run {F : Type} [Field F] (U : F) [X : Ext] (H : Hashes F) {K T f : ℕ} (p : Params) (inst seed : Seed)
    (c : alloc.vec.Vec Elem) (α : Fin K → F) (m : Slice U8) (x : Fin p.n.val → Slice U8) (seeds : Fin p.n.val → Seed)
    (hU : Root U) (hp : Sized p K T f) (hX : Plays U X p H)
    (hc : ∀ count : Usize, count.val = (K + 1) * T * (f + 1) → X.hash_coefficients seed inst count = ok c)
    (hc' : AllReduced c.val ((K + 1) * T * (f + 1))) (hα : Mults U X (H.digest inst m.val) α)
    (hx : ∀ i, (x i).val.length = p.payload.val) (nz : ∃ y ∈ seed.val, y ≠ 0#u8) (live : ∀ i, ∃ y ∈ (seeds i).val, y ≠ 0#u8) :
    ∃ out sent o, stored.deal p inst seed = ok (.Ok out) ∧
      (∀ (i : Fin p.n.val) (k : Usize), k.val = i.val → ∃ y s b, out.val[i.val]? = some y ∧ stored.load p inst k y.val.deref = ok (.Ok s) ∧
        s.lock m (x i) (seeds i) = ok (.Ok b) ∧ sent.val[i.val]? = some b) ∧
      «open».open p inst m sent = ok (.Ok o) ∧
      ∀ i : Fin p.n.val, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val := by
  obtain ⟨shares, sent, o, e, h, eo, ho⟩ := honest_run U H p inst seed c α m x seeds hU hp hX hc hc' hα hx live
  obtain ⟨shares', out, e', ed, hm, hl⟩ := stored_refines.2.1.2 F U K T f p inst seed c hU hp hc hc' nz
  obtain rfl := Result.ok_injective (e.symm.trans e')
  refine ⟨out, sent, o, ed, fun i k hk => ?_, eo, ho⟩
  obtain ⟨s, b, hs, el, hb⟩ := h i
  have := congrArg (·[i.val]?) hm
  simp only [List.getElem?_map, hs, Option.map_some] at this
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨s', hs', ey⟩ := hl k y (hk ▸ hy)
  obtain rfl := Option.some.inj ((hk ▸ hs').symm.trans hs)
  exact ⟨y, _, b, hy, ey, el, hb⟩

noncomputable def dealN : ℕ := Fips204.Twin.stream 136 0x04
  (Mldsa.cshakeHead [] ("quorum-lock/deal".toList.map fun c => .ofNat 256 c.toNat) ++ (.replicate 32 1 ++ .replicate 32 7)) 8
def byteOf (n j : ℕ) : Fin 256 := .ofNat 256 (n / 256 ^ j % 256)
theorem deal_twin (j : ℕ) (hj : j < 1088) : stream "deal" (.replicate 32 1 ++ .replicate 32 7) j = byteOf dealN j := by
  apply Fin.ext
  rw [byteOf, Fin.val_ofNat, Nat.mod_mod, dealN, ← Fips204.Twin.sponge_eq 136 (by decide) 0x04 (by decide) _ 8 j (by omega),
    Fips204.Keccak.sponge_eq_spongeP, Mldsa.labelled_eq _ _ (by decide)]
  rfl
set_option maxRecDepth 100000 in
theorem enough : Fips204.Twin.now dealN (fun n => decide (324 ≤ (kept (byteOf n) 330).length)) = true := by
  rewrite [dealN, Mldsa.cshakeHead, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem kept_congr (f g : ℕ → Fin 256) (m : ℕ) (h : ∀ j < 3 * m, f j = g j) : kept f m = kept g m := by
  have : ∀ i ∈ List.range m, number (Mldsa.read f (3 * i) 3) % 2 ^ 23 = number (Mldsa.read g (3 * i) 3) % 2 ^ 23 := fun i hi => by
    have := List.mem_range.1 hi
    rw [Mldsa.read, Mldsa.read, show (fun j : Fin 3 => f (3 * i + j)) = fun j : Fin 3 => g (3 * i + j) from
      funext fun j => h _ (by have := j.isLt; omega)]
  rw [kept, kept, List.map_congr_left this]
theorem kept_eq : kept (stream "deal" (.replicate 32 1 ++ .replicate 32 7)) 330 = kept (byteOf dealN) 330 :=
  kept_congr _ _ _ fun j hj => deal_twin j (by omega)
/-- With the crate's own hashes, at 3 of 4 and a seed of ones, the public deal returns four strings and each loads. -/
theorem real_deal : ∃ p out, Params.new 4#usize 32#usize = ok (.Ok p) ∧
    @stored.deal real p (.repeat _ 7#u8) (.repeat _ 1#u8) = ok (.Ok out) ∧ out.val.length = 4 ∧
    ∀ (i : Usize) b, out.val[i.val]? = some b → ∃ s, stored.load p (.repeat _ 7#u8) i b.val.deref = ok (.Ok s) := by
  obtain ⟨p, hp, -⟩ := misfiled
  obtain ⟨r, e, h⟩ := spec_imp_exists (params_refine.1 4#usize 32#usize 5#usize 10#usize)
  rw [← params_refine.2, hp] at e
  obtain rfl := Result.ok_injective e
  obtain ⟨v, hn, -, hk, -⟩ := h
  have hf : p.f.val = 1 := by rw [v.third, hn]; decide
  have sz : Sized p 5 3 1 := ⟨v, by rw [hk]; decide, hf, by rw [hn]; decide⟩
  have en := enough
  rw [Fips204.Twin.now_eq, decide_eq_true_eq, ← kept_eq] at en
  have b1 : bytes (Std.Array.repeat 32#usize 1#u8).val = .replicate 32 1 := by rw [Std.Array.repeat_val, bytes, List.map_replicate]; rfl
  have b7 : bytes (Std.Array.repeat 32#usize 7#u8).val = .replicate 32 7 := by rw [Std.Array.repeat_val, bytes, List.map_replicate]; rfl
  obtain ⟨c, ec, rc, -⟩ := spec_imp_exists (samplers_refine.2 (.repeat _ 1#u8) (.repeat _ 7#u8) 36#usize 330 (by decide) (by rw [b1, b7]; exact en))
  have hc : ∀ count : Usize, count.val = (5 + 1) * 3 * (1 + 1) → real.hash_coefficients (.repeat _ 1#u8) (.repeat _ 7#u8) count = ok c :=
    fun k hk => by rw [show k = 36#usize from UScalar.eq_of_val_eq hk]; exact ec
  obtain ⟨sh, out, e1, e2, m, l⟩ := stored_refines.2.1.2 Design _ (X := real) 5 3 1 p _ _ c design_root sz hc rc
    ⟨1#u8, by rw [Std.Array.repeat_val]; decide, by decide⟩
  obtain ⟨t, f1, len, -⟩ := spec_imp_exists (deal_refines Design _ (X := real) 5 3 1 p _ _ c design_root sz hc rc)
  obtain rfl := Result.ok_injective (e1.symm.trans f1)
  refine ⟨p, out, hp, e2, ?_, fun i b hb => let ⟨s, _, e⟩ := l i b hb; ⟨s, e⟩⟩
  have := congrArg List.length m
  simp only [List.length_map] at this
  rw [this, len, hn]; decide

/-- At five multipliers the bound on the public calls is Q / 2^206, if different seeds of the model read as different strings. -/
theorem public_at_design (σ : Type) [Fintype σ] (p : Params) (v : Valid p) (C : Finset (Fin p.n.val)) (hC : C.card ≤ p.f.val)
    (hK : p.terms.val = 5) (S : Stage (digests σ p v C)) (G : S.Good) (E : S.R.seed.Injective) (seed : σ → Seed) (nz : ∀ s, ∃ x ∈ (seed s).val, x ≠ 0#u8)
    (A : Common.Prog (Ask S) (fun _ => Reply _) Prop) (Q : ℕ) (hQ : Q ≤ 2 ^ 192) (h1 : A.Calls (Ask.isHash S) Q)
    (h2 : A.Calls (Ask.isMult S) Q) :
    |(playedPublic S seed).Pr A - (_root_.QuorumLock.idealDealt _).Pr (A.via (toModel S))| ≤ Q / 2 ^ 206 := by
  rw [(public_hides _ S seed G nz).1]; exact at_design σ p v C hC hK S G E A Q hQ h1 h2

end Refine.QuorumLock
