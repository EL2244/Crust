import Refine.Seed.Statement.LockTop
import Refine.Seed.Proof.Links
import Refine.Seed.Proof.Top

/-! # The code's calls on one key give the model's values -/

namespace Refine.Seed.LockTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Seed Refine.Seed.Proof Rust
open _root_.Seed.Keys (Rho rho pack cbd InRange unpack)
open _root_.Seed.Timelock (Word Kem Ek Sent sealMsg verdict)
attribute [local irreducible] List.ofFn

/-! ## Values -/

theorem bits_unbits (w : Word) : bitsOf (unbits w) = w := by
  have : Function.Bijective bitsOf := (Fintype.bijective_iff_injective_and_card bitsOf).2
    ⟨fun _ _ => Locks.bitsOf_inj, by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num⟩
  exact Classical.epsilon_spec (this.2 w)
theorem unbits_bits (k : Key) : unbits (bitsOf k) = k := Locks.eps_bits k
theorem unbits_inj {a b : Word} (h : unbits a = unbits b) : a = b := by rw [← bits_unbits a, h, bits_unbits]

theorem sliceOf_val {α : Type} (l : List α) (h : l.length ≤ 2 ^ 21) : (sliceOf l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  rw [sliceOf, dif_pos this]; simp
theorem wordsAt_val (l : List F) (h : l.length ≤ 2 ^ 21) : (wordsAt l).val = l.map word :=
  sliceOf_val _ (by rwa [List.length_map])
theorem nats_words (l : List F) : nats (l.map word) = l.map ZMod.val := by
  rw [nats, List.map_map]; exact List.map_congr_left fun x _ => Games.word_val x
theorem octets_length (l : List ℕ) (h : l.length ≤ 2 ^ 21) : (octetsAt l).val.length = l.length := by
  rw [octetsAt, sliceOf_val _ (by rwa [List.length_map]), List.length_map]
theorem nats_octets (l : List ℕ) (h : l.length ≤ 2 ^ 21) (hb : ∀ x ∈ l, x < 256) : nats (octetsAt l).val = l := by
  rw [octetsAt, sliceOf_val _ (by rwa [List.length_map]), nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hb x hx)
theorem ofFn_lt {n : ℕ} (f : Fin n → Fin 256) : ∀ x ∈ List.ofFn fun i => (f i).val, x < 256 := fun x hx => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact (f i).isLt
theorem label_length (l : Label) : (labelBytes l).length ≤ 2 ^ 20 := by
  rw [labelBytes, List.length_ofFn]; have := l.1.isLt; omega
theorem nats_label (l : Label) : nats (octetsAt (labelBytes l)).val = labelBytes l :=
  nats_octets _ ((label_length l).trans (by norm_num)) (ofFn_lt _)
theorem label_fits (l : Label) : (octetsAt (labelBytes l)).length ≤ 2 ^ 20 := by
  have := octets_length _ ((label_length l).trans (by norm_num : 2 ^ 20 ≤ 2 ^ 21))
  have := label_length l
  show (octetsAt (labelBytes l)).val.length ≤ _
  omega
theorem pack12_lt : ∀ l : List ℕ, ∀ x ∈ pack12 l, x < 256
  | [], _, h => by cases h
  | [a], x, h => by simp only [pack12, List.mem_cons, List.not_mem_nil, or_false] at h; omega
  | a :: b :: l, x, h => by
    simp only [pack12, List.mem_cons] at h
    rcases h with h | h | h | h
    · omega
    · omega
    · omega
    · exact pack12_lt l x h

theorem ran_of {α : Type} {x : Result α} {v : α} (h : x ⦃ r => r = v ⦄) : ran x = some v := by
  obtain ⟨o, e, rfl⟩ := spec_imp_exists h
  have : ∃ o', x = .ok o' := ⟨o, e⟩
  rw [ran, dif_pos this, Games.of_ok h this.choose_spec]
theorem ran_map {α β : Type} {x : Result α} {f : α → β} {v : β} (h : x ⦃ r => f r = v ⦄) : (ran x).map f = some v := by
  obtain ⟨o, e, rfl⟩ := spec_imp_exists h
  rw [ran_of (v := o) (by rw [e]; exact (spec_ok o).2 rfl)]; rfl

theorem number_digit : ∀ (x : Common.Bytes) (i : ℕ) (h : i < x.length), number x / 256 ^ i % 256 = (x[i]).val
  | a :: x, 0, _ => by rw [number_cons]; simp
  | a :: x, i + 1, h => by
    rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * number x) / 256 = number x by
      have := a.isLt; omega]
    exact number_digit x i (by simpa using h)
theorem seed_bytes (a : Std.Array U8 32#usize) (r : Rho) (h : number (bytes a.val) = r.val) : nats a.val = rhoBytes r := by
  have l : a.val.length = 32 := by simp
  refine List.ext_getElem (by rw [rhoBytes, List.length_ofFn, Rust.nats_length, l]) fun i h1 _ => ?_
  simp only [rhoBytes, List.getElem_ofFn]
  rw [← h, number_digit _ _ (by simpa [bytes, nats] using h1)]
  simp only [nats, bytes, List.getElem_map]; rfl

theorem ntts_length (t : _root_.Seed.Keys.Vec) : (ntts t).length = 1024 := List.length_ofFn
theorem packed_length (t : _root_.Seed.Keys.Vec) : (pack12 ((ntts t).map ZMod.val)).length = 1536 := by
  rw [pack12_length, List.length_map, ntts_length]; rfl
theorem ekBytes_form (x : Ek) : ekBytes x = pack12 ((ntts x.2).map ZMod.val) ++ rhoBytes x.1 := by
  rw [ekBytes, encoded, ntts, List.map_ofFn]; rfl
theorem ek_length (x : Ek) : (ekBytes x).length = 1568 := by
  rw [ekBytes_form, List.length_append, packed_length, rhoBytes, List.length_ofFn]

/-! ## The key, sealing and reading -/

variable [varve_keys.Ext]

theorem key_at (run : Dig) (view : Usize) (ρ : Std.Array U8 32#usize) (r : Rho) (h : nats ρ.val = rhoBytes r) t
    (offset : Fin 205 → F) : keyAt run view ρ t offset ⦃ k => keyRun k = run ∧ k.view = view ∧
      nats k.ek.val = ekBytes (r, t) ∧ nats k.offset.val = List.ofFn fun g => (offset g).val ⦄ := by
  have e1 := wordsAt_val (ntts t) (by rw [ntts_length]; norm_num)
  have e2 := wordsAt_val (List.ofFn offset) (by rw [List.length_ofFn]; norm_num)
  refine spec_mono (Locks.key_new_spec _ _ _ _ _ _ (fun y hy => ?_) ?_) fun k ⟨⟨_, a⟩, b, c, d⟩ => ⟨?_, b, ?_, ?_⟩
  · have := Games.reduced_words (ntts t) y (e1 ▸ hy); omega
  · show (wordsAt (ntts t)).val.length ≤ _
    rw [e1, List.length_map, ntts_length]; norm_num
  · rw [keyRun, a, Games.dig_digArr]
  · rw [c, e1, nats_words, h]; exact (ekBytes_form (r, t)).symm
  · rw [d, e2, nats_words, List.map_ofFn]; rfl

theorem key_is : KeyIs := fun run view ω t offset => by
  have e := wordsAt_val (List.ofFn ω) (by rw [List.length_ofFn]; norm_num)
  unfold codeKey
  refine spec_bind (packs.1 _ (by show (wordsAt _).val.length = _; rw [e, List.length_map, List.length_ofFn])
    (e ▸ Games.reduced_words _)) fun ρ hρ => key_at run view ρ _ (seed_bytes ρ _ ?_) t offset
  rw [hρ]
  congr 2
  funext i
  have hi : i.val < ((List.ofFn ω).map word).length := by rw [List.length_map, List.length_ofFn]; exact i.isLt
  rw [e, getElem!_pos ((List.ofFn ω).map word) i.val hi, List.getElem_map, Games.fv_word, List.getElem_ofFn]

theorem seal_is : SealIs := fun L kem hL hK k x l M up coins hk => by
  unfold codeSeal
  refine spec_bind ((seals L hL).2.2 k (naming k) _ (keyArr M) up (keyArr (unbits coins)) (label_fits l)) fun r hr => ?_
  rw [spec_ok, hr, show (naming k).sid = k.sid from rfl]
  simp only [ne_eq, not_true, false_or]
  split
  · rfl
  have := Locks.seal_msg L k l M (unbits (kem.encaps x coins).1) (kem.encaps x coins).2
  simp only [bits_unbits, Prod.mk.eta] at this
  rw [hk, Games.key_keyArr, Games.key_keyArr, hK.1, bits_unbits, nats_label, this]
  simp only [Option.map_some, sentBytes, unbits_bits]

theorem read_is {L kem} (hL : LocksAre L) (hK : KemIs L kem) (k : varve_keys.key.Key) (r : Rho)
    (y : Fin 2 → _root_.Seed.Keys.Vec) (hy : ∀ t, InRange 2 (y t)) (hk : nats k.ek.val = ekBytes (kem.keyOf r y).1)
    (cand : Slice U16) (hc : nats cand.val = List.ofFn fun g => (pack (y 0) g).val) (l : Label) (b : Slice U8) :
    codeRead k cand l b ⦃ m => m = if b.length = 1632 then
      (verdict kem (tablesOf L (keyRun k) k.view.val) (kem.keyOf r y) l (sentOf b.val)).map unbits else none ⦄ := by
  have len : k.ek.val.length = 1568 := by rw [← Rust.nats_length, hk, ek_length]
  obtain ⟨s, hs⟩ : ∃ s : Slice U8, s.val = k.ek.val.drop 1536 :=
    ⟨_, sliceOf_val _ (by rw [List.length_drop]; omega)⟩
  have tk : nats (k.ek.val.take 1536) = pack12 ((ntts (kem.keyOf r y).1.2).map ZMod.val) := by
    rw [nats, List.map_take, ← nats, hk, ekBytes_form, List.take_left' (packed_length _)]
  have dr : nats s.val = rhoBytes r := by
    rw [hs, nats, List.map_drop, ← nats, hk, ekBytes_form, List.drop_left' (packed_length _)]; rfl
  have es : (unpack fun g => fv cand.val[g.val]!) = y 0 := by
    rw [← _root_.Seed.Timelock.unpack_pack (hy 0)]
    congr 1
    funext g
    have cl : cand.val.length = 205 := by rw [← Rust.nats_length, hc, List.length_ofFn]
    have := List.getElem_of_eq hc (i := g.val) (by rw [Rust.nats_length, cl]; exact g.isLt)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at this
    rw [getElem!_pos cand.val g.val (by omega), fv, this, ZMod.natCast_zmod_val]
  have V := verdicts L hL kem (kem.keyOf r y).1 k s cand (octetsAt (labelBytes l)) b l len (by rw [hs])
    ⟨(ntts (kem.keyOf r y).1.2).map ZMod.val, by
      have := unpack12_pack12 ((ntts (kem.keyOf r y).1.2).map ZMod.val) fun x hx => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt z
      rwa [List.length_map, ntts_length, ← tk] at this, fun i => by
      have e : ∀ l : List F, (List.map (fun a : F => a) (do let a ← l.map ZMod.val; pure (a : F))) = l := fun l => by
        simp [bind_pure_comp, Function.comp_def, List.flatMap_map]
      refine (congrArg (block · i.val) (e _)).trans ?_
      funext c
      have hc : 256 * i.val + c.val < (ntts (kem.keyOf r y).1.2).length := by rw [ntts_length]; omega
      rw [block, List.getD_eq_getElem _ _ hc]
      simp only [ntts, List.getElem_ofFn]
      exact congrArg₂ nttOne (congrArg _ (Fin.ext (by dsimp only; omega))) (Fin.ext (by dsimp only; omega))⟩
    (hK.2.2 r s dr) (hk ▸ hK.2.1 _) (nats_label l)
  dsimp only at V
  unfold codeRead
  refine spec_bind V fun o ⟨v1, v2⟩ => ?_
  obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 ((v2 y rfl hy).1 hc)
  refine spec_bind (v1 o rfl) fun m hm => ?_
  rw [spec_ok, show m.map key = (m.map fun z => bitsOf (key z)).map unbits by
    rw [Option.map_map]; exact congrArg (Option.map · m) (funext fun z => (unbits_bits _).symm), hm, es]
  split <;> rfl

theorem open_is {L kem} (hL : LocksAre L) (hK : KemIs L kem) (k : varve_keys.key.Key) (r : Rho)
    (y : Fin 2 → _root_.Seed.Keys.Vec) (hy : ∀ t, InRange 2 (y t)) (hk : nats k.ek.val = ekBytes (kem.keyOf r y).1)
    (P : (Fin 21 → F) × (Fin 205 → F)) (ho : nats k.offset.val = List.ofFn fun g => ((pack (y 0) - P.2) g).val)
    (l : Label) (b : Slice U8) : codeOpen k (padList P) l b ⦃ m => m = if b.length = 1632 then
      (verdict kem (tablesOf L (keyRun k) k.view.val) (kem.keyOf r y) l (sentOf b.val)).map unbits else none ⦄ := by
  have pl : (padList P).length = 226 := by rw [padList, List.length_append, List.length_ofFn, List.length_ofFn]
  have ev := wordsAt_val (padList P) (by rw [pl]; norm_num)
  have ol : k.offset.val.length = 205 := by rw [← Rust.nats_length, ho, List.length_ofFn]
  unfold codeOpen
  refine spec_bind (releases k _ ol (ev ▸ Games.reduced_words _)) fun c ⟨c1, c2⟩ => ?_
  rw [if_pos (by show (wordsAt _).val.length = _; rw [ev, List.length_map, pl])] at c2
  obtain ⟨c, rfl, c3⟩ := Option.map_eq_some_iff.1 c2
  refine read_is hL hK k r y hy hk _ ?_ l b
  rw [Rust.deref_val, nats, Locks.nats_fvs_val _ (c1 c rfl), c3, ev, ← List.map_drop, Games.fvs_words, padList,
    List.drop_left' List.length_ofFn]
  refine List.ext_getElem (by
    rw [List.length_map, List.length_zipWith, fvs, List.length_map, ol, List.length_ofFn, List.length_ofFn]; rfl)
    fun i h1 h2 => ?_
  have hi : i < 205 := by rwa [List.length_ofFn] at h2
  have := List.getElem_of_eq ho (i := i) (by rw [Rust.nats_length, ol]; exact hi)
  simp only [nats, List.getElem_map, List.getElem_ofFn] at this
  simp only [fvs, List.getElem_map, List.getElem_zipWith, List.getElem_ofFn, fv, this, ZMod.natCast_zmod_val,
    Pi.sub_apply, sub_add_cancel]

end Refine.Seed.LockTop.Proof
