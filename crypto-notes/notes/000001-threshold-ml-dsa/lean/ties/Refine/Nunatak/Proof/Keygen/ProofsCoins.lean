import Refine.Nunatak.Proof.Keygen.ProofsModel
import Refine.Nunatak.Proof.Keygen.Layout
import Refine.Nunatak.Proof.FqCoins
import Refine.Mldsa.Proof.Keccak
import Refine.Nunatak.Proof.Keygen.Words
/-! # Digests, salts, streams and coins of the three proofs -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine.Check (IsNode)
open nunatak (Abort)

abbrev FQ [nunatak.Ext] := nunatak.field.Fq11.Insts.NunatakFieldFieldU32
namespace Proofs
/-- The first n digests of a chain. -/
def upTo (g : ℕ → Str64) (n : ℕ) : Bytes := (List.range n).flatMap fun i => str64 (g i)
theorem upTo_length (g : ℕ → Str64) (n : ℕ) : (upTo g n).length = 64 * n := by
  rw [upTo, flatMap_length _ _ 64 fun _ => str64_length _, List.length_range]
theorem upTo_succ (g : ℕ → Str64) (n : ℕ) : upTo g (n + 1) = upTo g n ++ str64 (g n) := by simp [upTo, List.range_succ]
theorem upTo_six (g : ℕ → Str64) : upTo g 6 = chainBytes fun i => g i := (finRange_flatMap 6 fun i => str64 (g i)).symm
theorem upTo_block (g : ℕ → Str64) {n i : ℕ} (h : i < n) : ((upTo g n).drop (64 * i)).take 64 = str64 (g i) := by
  have := flatMap_block (List.range n) (fun i => str64 (g i)) 64 (fun _ => str64_length _) [] i (by simpa)
  rw [List.append_nil] at this
  rw [upTo, this, List.take_left' (str64_length _), List.getElem_range]
theorem chainAt_head (H : Hashes) (s : Str64) (h) : (chainAt H s h).2.1 = read32 (H.head (str64 s) (h.flatMap itemBytes)) := rfl
theorem chainAt_point (H : Hashes) (s : Str64) (h) : (chainAt H s h).2.2 = H.point (str64 s) (h.flatMap itemBytes) := rfl
theorem links_length (H : Hashes) (s : Str64) (g : ℕ → Str64) (i : ℕ) :
    ((links H s g i).1.flatMap itemBytes).length = 96 + 97 * i := by
  induction i with
  | zero => simp [links, itemBytes]
  | succ i ih =>
    simp only [links, List.flatMap_append, List.length_append, ih]
    simp [itemBytes, fqBytes_length (chainAt H s _).2.2]; omega

variable [nunatak.Ext] {H : Hashes} (R : Runs H)
include R
theorem digest_at (k : Std.Array U8 32#usize) (d : Slice U8) {key : Str32} {data : Bytes} (hk : bytes k.val = str32 key)
    (hd : bytes d.val = data) : nunatak.hash.digest k d ⦃ r => bytes r.val = str64 (read64 (H.digest (str32 key) data)) ⦄ :=
  spec_mono (R.digest k d) fun r h => by rw [← hk, ← hd, ← h, str64_read64' (by simp)]
theorem seed_at {x : nunatak.keygen.Keygen} {st : State H} (K : Keyed H x st) (j : Usize) {p : Party} (hj : j.val = p)
    (l : Slice U8) (n : U32) {purpose : String} (hl : bytes l.val = label purpose) : nunatak.keygen.Keygen.seed x j l n ⦃ s =>
      Mldsa.Gives s (H.str (str32 (st.keys p)) (str64 st.sid) (label purpose) n.val) 0 ⦄ := by
  unfold nunatak.keygen.Keygen.seed
  have := p.2
  step as ⟨a, ha⟩
  refine spec_mono (R.stream _ _ _ _) fun s h => ?_
  rwa [hl, K.sid, show bytes a.val = str32 (st.keys p) by rw [← K.keys p, ← hj, ha, getElem!_pos]] at h
theorem one_use_at {x : nunatak.keygen.Keygen} {st : State H} (K : Keyed H x st) (j : Usize) {p : Party} (hj : j.val = p)
    (l : Slice U8) (n : U32) {purpose : String} (hl : bytes l.val = label purpose) : nunatak.keygen.Keygen.one_use x j l n ⦃ r =>
      bytes r.val = str32 (read32 (oneUse H (str32 (st.keys p)) (str64 st.sid) purpose n.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.one_use
  refine spec_bind (seed_at R K j hj l n hl) fun s h => ?_
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with Mldsa.squeeze_spec as ⟨t, y, ly, hy, _⟩
  have ly' : y.val.length = 32 := by simpa using ly
  rw [str32_read32' (by simp [oneUse, Mldsa.read])]
  simpa [ly', oneUse] using hy
theorem named_bytes_spec (salt sid) (p place : Usize) (data : Slice U8) {k : Str32} {s : Str64}
    (hk : bytes salt.val = str32 k) (hs : bytes sid.val = str64 s) (hp : p.val < 256) (hi : place.val < 256)
    (hd : data.val.length < 2 ^ 20) : nunatak.keygen.named_digest salt sid p place data ⦃ r => bytes r.val =
      str64 (read64 (H.digest (str32 k) (str64 s ++ [.ofNat 256 p.val, .ofNat 256 place.val] ++ bytes data.val))) ⦄ := by
  unfold nunatak.keygen.named_digest
  have l : sid.val.length = 64 := sid.property
  have w (n) : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl
  step as ⟨n, hn⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v₁, h₁⟩
  have l₁ : v₁.val.length = 64 := by simp [h₁, w, l]
  step as ⟨v₂, h₂⟩
  have l₂ : v₂.val.length = 65 := by simp [h₂, l₁]
  step as ⟨v₃, h₃⟩
  have l₃ : v₃.val.length = 66 := by simp [h₃, l₂]
  step as ⟨v₄, h₄⟩
  have e : bytes (alloc.vec.Vec.deref v₄).val = str64 s ++ [.ofNat 256 p.val, .ofNat 256 place.val] ++ bytes data.val := by
    have c (z : Usize) (hz : z.val < 256) : byte (UScalar.cast .U8 z) = .ofNat 256 z.val :=
      Fin.ext (by simp [byte, UScalar.cast_val_eq])
    rw [deref_val, h₄, h₃, h₂, h₁]
    simp [w, hs, c, hp, hi]
  refine spec_bind (digest_at R _ _ hk e) fun o ho => ?_
  step
  exact ho
theorem named_digest_spec (salt sid) (p place : Usize) (data : Slice U8) {k : Str32} {s : Str64} {y : HashIn field}
    (hk : bytes salt.val = str32 k) (hs : bytes sid.val = str64 s) (hp : p.val < 256) (hi : place.val < 256)
    (hd : data.val.length < 2 ^ 20) (hy : hashBytes y = str64 s ++ [.ofNat 256 p.val, .ofNat 256 place.val] ++ bytes data.val) :
    nunatak.keygen.named_digest salt sid p place data ⦃ r => bytes r.val = str64 (oracle H (.digest k y)) ⦄ :=
  spec_mono (named_bytes_spec R salt sid p place data hk hs hp hi hd) fun _ h => h.trans (by rw [← hy]; rfl)
theorem start_chain_spec (salt sid) (pu : Usize) (data : Slice U8) {k : Str32} {s : Str64} {p : Fin 3} {stmt : Dealt ⊕ ModPair}
    (hk : bytes salt.val = str32 k) (hs : bytes sid.val = str64 s) (hp : pu.val = p) (hd : bytes data.val = stmtBytes stmt) :
    nunatak.keygen.start_chain sid pu salt data ⦃ r => bytes r.val = str64 (oracle H (.digest k (.statement s p stmt))) ⦄ := by
  unfold nunatak.keygen.start_chain
  have len : data.val.length < 2 ^ 20 := by
    rw [← bytes_length, hd]; cases stmt <;> simp [stmtBytes]
  rw [chain_len, bind_tc_ok]
  refine spec_bind (named_digest_spec R salt sid pu 0#usize data (y := .statement s p stmt) hk hs (by omega) (by simp) len
    (by rw [hd, hp]; rfl)) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by have := usize_big; simp; omega)) fun v hv => ?_
  simpa [hv] using ha
theorem point_spec (L : Check.Laws FQ fqReading) (sid) (chain : Slice U8) {s : Str64} {g : ℕ → Str64} {n : ℕ} (hn : n ≤ 5)
    (hs : bytes sid.val = str64 s) (hc : bytes chain.val = upTo g (n + 1)) :
    nunatak.keygen.point sid chain ⦃ r => Canonical r ∧ fq r = (links H s g n).2 ∧ (1 ≤ n → ¬ IsNode fqReading.nd (fq r)) ⦄ := by
  unfold nunatak.keygen.point
  have len : chain.val.length = 64 * (n + 1) := by rw [← bytes_length, hc, upTo_length]
  have first : bytes (chain.val.take 64) = str64 (g 0) := by
    rw [bytes_take, hc]; simpa using upTo_block g (Nat.succ_pos n)
  simp only [digest_len, coins_len, room_new, vec_wiped, Std.lift, bind_tc_ok]
  step as ⟨count, hcount⟩
  step as ⟨s₀, h₀, l₀⟩
  step as ⟨input, hinput⟩
  step as ⟨s₁, h₁, l₁⟩
  refine spec_bind (R.head sid s₁) fun a ha => ?_
  rw [h₁, ← h₀] at ha
  have la : a.val.length = 32 := a.property
  step as ⟨input₁, hinput₁⟩
  refine spec_bind L.zero fun z ⟨hz, hz'⟩ => ?_
  have e₀ : bytes s₀.val = str64 (g 0) := by rw [h₀]; simpa [List.slice] using first
  have cnt : count.val = n + 1 := by simp only [hcount, Slice.len_val, Slice.length, len]; simp
  unfold nunatak.keygen.point_loop
  refine spec_bind (Pₘ := fun y => Canonical y.2 ∧ fq y.2 = (links H s g n).2 ∧ (1 ≤ n → ¬ IsNode fqReading.nd (fq y.2))) ?_
    fun ⟨_, _⟩ h => (spec_ok _).2 h
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × nunatak.field.Fq11 × Std.Array U8 33#usize) => 1 ≤ k ∧
    bytes y.1.val = (links H s g (k - 1)).1.flatMap itemBytes ∧ Canonical y.2.1 ∧ fq y.2.1 = (links H s g (k - 1)).2 ∧
    (2 ≤ k → ¬ IsNode fqReading.nd (fq y.2.1))) _ _ _ _ (by simp [cnt]) ⟨le_rfl, ?start, hz, hz', by simp⟩ ?_ ?_
  case start =>
    have : bytes a.val = str32 (chainAt H s [.dg (g 0)]).2.1 := by
      rw [chainAt_head, List.flatMap_singleton, itemBytes, ← hs, ← e₀, ← ha, str32_read32' (by simp [la])]
    show bytes input₁.val = (links H s g 0).1.flatMap itemBytes
    simp [hinput₁, hinput, e₀, this, links, itemBytes]
  · rintro i it it' ⟨v, r, b⟩ hi e ⟨one, hv, -, -, -⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    simp only [hk, Nat.add_sub_cancel] at hv ⊢
    have lv : v.val.length = 96 + 97 * k := by rw [← bytes_length, hv, links_length]
    simp only [nunatak.keygen.point_loop.body, e, digest_len, Std.lift, bind_tc_ok]
    step as ⟨i₁, hi₁⟩
    step as ⟨i₂, hi₂⟩
    step as ⟨i₃, hi₃⟩
    step as ⟨d, hd, ld⟩
    have ed : bytes d.val = str64 (g (k + 1)) := by
      rw [hd, List.slice, bytes_take, bytes_drop, hc, show i₃.val - i₁.val = 64 by omega, show i₁.val = 64 * (k + 1) by omega]
      exact upTo_block g (by omega)
    have ld' : d.val.length = 64 := by rw [← bytes_length, ed, str64_length]
    step as ⟨v₁, h₁⟩
    have e₁ : bytes v₁.val = ((links H s g k).1 ++ [ChainItem.dg (g (k + 1))]).flatMap itemBytes := by
      simp [h₁, hv, ed, itemBytes]
    refine spec_bind (Eleven.fq_point_spec (R.point sid (alloc.vec.Vec.deref v₁))) fun ρ ⟨c, hρ, nn⟩ => ?_
    have hρ' : fq ρ = (links H s g (k + 1)).2 := by rw [hρ, hs, deref_val, e₁]; exact (chainAt_point H s _).symm
    simp only [Array.to_slice_mut]
    refine spec_bind (L.to_bytes ρ b.to_slice c (by simp [fqReading])) fun o ho => ?_
    have lo : o.val.length = 33 := by rw [← bytes_length, ho]; exact fqBytes_length _
    have vo : (b.from_slice o).val = o.val := by simp [lo]
    have l₁ : v₁.val.length = 160 + 97 * k := by simp [h₁, lv, ld']; omega
    step as ⟨v₂, h₂⟩
    refine ⟨_, rfl, by omega, ?_, c, hρ', fun _ => nn⟩
    show bytes v₂.val =
      (((links H s g k).1 ++ [ChainItem.dg (g (k + 1))]) ++ [ChainItem.pt (links H s g (k + 1)).2]).flatMap itemBytes
    rw [List.flatMap_append, ← e₁, h₂, bytes_append, Array.val_to_slice, vo, ho, ← hρ']
    simp [itemBytes, fqReading]
  · rintro it it' ⟨v, r, b⟩ e ⟨-, -, c, hr, nn⟩
    simp only [nunatak.keygen.point_loop.body, e, bind_tc_ok, spec_ok]
    rw [cnt] at hr nn
    exact ⟨_, rfl, c, hr, fun h => nn (by omega)⟩
/-- The coin of level k, on the chain so far. -/
theorem coin_spec (L : Check.Laws FQ fqReading) (sid) (chain : Slice U8) (level : Usize) {s : Str64} {g : ℕ → Str64}
    (hk : level.val < 5) (hs : bytes sid.val = str64 s) (hc : bytes chain.val = upTo g (level.val + 1)) {n : ℕ} (hn : n ≤ 704)
    (u0 v0 : FqE) : nunatak.keygen.coin sid chain level ⦃ c =>
      Check.Agrees fqReading FQ ⟨weightsOf H s (g 0), pointsOf H s g, u0, v0⟩ n level.val c ∧
      ¬ Check.WrongCoin fqReading level.val c ⦄ := by
  unfold nunatak.keygen.coin
  have len : chain.val.length = 64 * (level.val + 1) := by rw [← bytes_length, hc, upTo_length]
  split
  · rename_i z
    subst z
    simp only [digest_len, Std.lift, bind_tc_ok, Array.to_slice_mut]
    step as ⟨s₀, h₀, l₀⟩
    step as ⟨s₁, h₁⟩
    have e₀ : bytes s₀.val = str64 (g 0) := by
      rw [h₀, List.slice, bytes_take, bytes_drop, hc]; exact upTo_block g (Nat.succ_pos _)
    have l₀' : s₀.val.length = 64 := by rw [← bytes_length, e₀, str64_length]
    have e₁ : bytes ((Array.repeat 64#usize 0#u8).from_slice s₁).val = str64 (g 0) := by simp [h₁, l₀', e₀]
    refine ⟨fun _ m hm => Eleven.fq_oracle_weights_spec (P := fun v => Check.Held fqReading v n _)
      (spec_mono (R.weights _ _ m (by omega)) fun v ⟨a, b⟩ => ⟨a.trans hm, fun y hy => ?_, fun j hj => ?_⟩), fun h => h rfl⟩
    · obtain ⟨j, h, rfl⟩ := List.getElem_of_mem hy; exact (b j h).1
    · have h : j < v.val.length := by omega
      rw [Check.rd, List.getElem?_eq_getElem h]
      refine (b j h).2.trans ?_
      rw [hs, e₁]
      exact ((dif_pos (show j < 704 by omega)).trans (congrArg (H.weights _ · j) (List.append_nil _))).symm
  · rename_i z
    have z' : 1 ≤ level.val := by scalar_tac
    refine spec_bind (point_spec R L sid chain hk.le hs hc) fun r ⟨c, hr, nn⟩ => ?_
    simp only [spec_ok]
    refine ⟨fun _ _ => ⟨c, hr.trans ?_⟩, fun h => h.elim (by omega) (nn z')⟩
    show _ = (links H s g (level.val - 1 + 1)).2
    rw [Nat.sub_add_cancel z']
theorem last_coin_spec (L : Check.Laws FQ fqReading) (sid) (chain : Slice U8) {s : Str64} {g : ℕ → Str64}
    (hs : bytes sid.val = str64 s) (hc : bytes chain.val = upTo g 6) : nunatak.keygen.last_coin sid chain ⦃ r =>
      Canonical r ∧ fq r = pointsOf H s g 4 ∧ ¬ IsNode fqReading.nd (fq r) ⦄ :=
  spec_mono (point_spec R L sid chain le_rfl hs hc) fun _ h => ⟨h.1, h.2.1, h.2.2 (by omega)⟩

omit R in
theorem lacker_third (st : State H) (K : Piece) {a b : Role} (ne : a ≠ b) (ha : a ≠ lacking K) (hb : b ≠ lacking K) :
    (st.lacker K).val = 3 - (st.roles a).val - (st.roles b).val := by
  have inj := st.roles.injective
  have h₁ := inj.ne ne; have h₂ := inj.ne ha; have h₃ := inj.ne hb
  unfold PState.lacker
  revert h₁ h₂ h₃
  generalize st.roles a = x, st.roles b = y, st.roles (lacking K) = z
  revert x y z; decide
theorem plenty_flow {N} (st : State H) (K : Piece) (p : Fin 3) : Check.Plenty fqReading (flowAt st K p) 0 N := by
  have place (n : ℕ) : Check.place fqReading (flowAt st K p) 0 n = Rule.modq.place (flowAt st K p) 0 (11 * n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      show Rule.modq.place _ (Check.place fqReading _ 0 n) 11 = _
      rw [ih, Nat.mul_succ, Nat.add_comm]
      exact (Function.iterate_add_apply _ _ _ _).symm
  rintro ⟨n, -⟩ k hk
  rw [place]
  have := (R.plenty (str32 (st.keys (st.lacker K))) (str64 st.sid) p (k + 11 * n + 1)).2 "proof" (by simp) _ (Nat.lt_succ_self _)
  unfold Rule.place at this ⊢
  rwa [Function.iterate_add_apply] at this
variable {x : nunatak.keygen.Keygen} {st : State H} (K : Keyed H x st) {p : Fin 3} {pu : Usize} (hp : pu.val = p)
include K hp
theorem proof_stream_spec (a b : Usize) (J : Piece) {ra rb : Role} (ha : a.val = st.roles ra) (hb : b.val = st.roles rb)
    (ne : ra ≠ rb) (na : ra ≠ lacking J) (nb : rb ≠ lacking J) :
    nunatak.keygen.Keygen.proof_stream x a b pu ⦃ s => Mldsa.Gives s (flowAt st J p) 0 ⦄ := by
  unfold nunatak.keygen.Keygen.proof_stream
  have e := lacker_third st J ne na nb
  have := (st.roles ra).2; have := (st.roles rb).2; have := p.2
  have : (st.roles ra).val ≠ (st.roles rb).val := fun h => ne (st.roles.injective (Fin.ext h))
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (seed_at R K j (p := st.lacker J) (by omega) _ _ (purpose := "proof") (by decide +kernel)) fun s h => ?_
  rwa [show (UScalar.cast .U32 pu).val = p by simp [UScalar.cast_val_eq, hp]; omega] at h
theorem salt_spec {roles} (hr : IsRoles roles st.roles) (job : x.job = .Generate roles) (a b : Usize) {δ : Str64}
    (ha : a.val = st.roles p) (hb : b.val = st.roles (if p = 2 then 1 else 2))
    (hδ : p ≠ 0 → bytes (x.held.val[(st.roles p).val]!).val = str64 δ) :
    nunatak.keygen.Keygen.salt x a b pu ⦃ r => bytes r.val = str32 (saltAt st p δ) ⦄ := by
  unfold nunatak.keygen.Keygen.salt
  have ne : p ≠ if p = 2 then 1 else 2 := by fin_cases p <;> decide
  have e := lacker_third st (PState.secondPair p) ne (by fin_cases p <;> decide) (by fin_cases p <;> decide)
  have := (st.roles p).2; have := (st.roles (if p = 2 then 1 else 2)).2; have := p.2
  have : (st.roles p).val ≠ (st.roles (if p = 2 then 1 else 2)).val := fun h => ne (st.roles.injective (Fin.ext h))
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (one_use_at R K j (p := st.lacker (PState.secondPair p)) (by omega) _ _ (purpose := "salt")
    (by decide +kernel)) fun one h => ?_
  rw [show (UScalar.cast .U32 pu).val = p by simp [UScalar.cast_val_eq, hp]; omega] at h
  rw [job, signer_eq hr ha]
  simp only [bind_tc_ok, ne_eq, EmbeddingLike.apply_eq_iff_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, saltAt]
  by_cases z : p = 0
  · simp only [z, not_true_eq_false, if_false, if_true, spec_ok]; subst z; exact h
  · simp only [z, not_false_eq_true, if_true, if_false, Array.to_slice_mut]
    step as ⟨y, hy⟩
    have ey : bytes y.to_slice.val = str64 δ := by
      rw [← hδ z, ← ha, Array.val_to_slice, hy, getElem!_pos]
    refine spec_bind (R.digest one y.to_slice) fun d hd => ?_
    have ld : d.val.length = 64 := d.property
    step as ⟨s₃, h₃, l₃⟩
    step as ⟨s₄, h₄⟩
    have l₃' : s₃.val.length = 32 := by simpa using l₃
    show _ = str32 (read32 (H.digest _ _))
    rw [h, ey] at hd
    erw [← hd]
    rw [str32_read32 (by simp [ld])]
    simp [h₄, l₃', h₃, List.slice, bytes_take]

end Proofs
end Refine.Nunatak.Keygen
