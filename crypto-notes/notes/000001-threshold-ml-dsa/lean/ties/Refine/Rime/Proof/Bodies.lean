import Refine.Rime.Statement.Bodies
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Listed
import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Keccak
import Fips204.Main
import Rust.Std.Spec
/-! # hash.rs and the calls of ML-DSA-87 meet their laws -/
noncomputable section
namespace Rime.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Fips204 Refine.Mldsa Rust
variable [Y : rime_hash.Ext]
set_option linter.unusedSectionVars false

theorem first_read (f : ℕ → Fin 256) (n : ℕ) : first f n = Refine.Mldsa.read f 0 n := rfl
theorem shake256_body (y out : Slice U8) :
    rime_hash.hash.shake256 y out ⦃ r => bytes r.val = first (Keccak.shake256 (bytes y.val)) out.length ⦄ := by
  unfold rime_hash.hash.shake256
  step as ⟨x, hx⟩
  step with with_spec x y hx as ⟨x1, h1⟩
  step with finish_spec x1 h1 as ⟨s, hs⟩
  step with squeeze_spec s out hs as ⟨t, o, _, ho, _⟩
  rw [ho, first_read, shake256_eq]; rfl
theorem shake128_body (y out : Slice U8) :
    rime_hash.hash.shake128 y out ⦃ r => bytes r.val = first (Keccak.shake128 (bytes y.val)) out.length ⦄ := by
  unfold rime_hash.hash.shake128
  step as ⟨x, hx⟩
  step with with_spec x y hx as ⟨x1, h1⟩
  step with finish_spec x1 h1 as ⟨s, hs⟩
  step with squeeze_spec s out hs as ⟨t, o, _, ho, _⟩
  rw [ho, first_read, shake128_eq]; rfl
theorem verify_body (vk ctx msg sig : Slice U8) : rime_hash.ext.verify vk ctx msg sig ⦃ r => r = true ↔ Filled ml87 (bytes vk.val) ∧
    Fips204.verify ml87 real used (bytes vk.val) (bytes msg.val) (bytes sig.val) (bytes ctx.val) = some (some true) ⦄ := by
  unfold rime_hash.ext.verify
  step as ⟨b, hb⟩
  split
  · rename_i c
    exact spec_mono (verify_spec .MlDsa87 vk ctx msg sig) fun r hr => hr.trans (and_iff_right (of_decide_eq_true (hb ▸ c))).symm
  · rename_i c
    exact (spec_ok _).2 (iff_of_false nofun fun h => c (hb.trans (decide_eq_true h.1)))
theorem identity_body (k : Array U8 32#usize) : rime_hash.ext.identity k ⦃ r =>
    bytes r.val = (keyGen ml87 real used (bytes k.val)).elim [] (·.1) ⦄ := by
  unfold rime_hash.ext.identity rime_hash.wipe.Wiped.new
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨b, s, t, h1, h2, h3⟩
  have l : (keyGen ml87 real used (bytes k.val)).isSome → b = true := fun h => h1.2 
    ⟨pk_post1.trans (by simp only [rime_hash.params.IDENTITY]; rfl), v_post1.trans rfl, h⟩
  split
  · rename_i hb; have := h3 hb; simp only [par] at this; simp [this]
  · rename_i hb; cases e : keyGen ml87 real used (bytes k.val) with
    | none => simp
    | some x => exact absurd (l (by simp [e])) hb
theorem sign_body (k : Array U8 32#usize) (ctx msg : Slice U8) (rnd : Array U8 32#usize) : rime_hash.ext.sign k ctx msg rnd ⦃ r =>
    r.map (bytes ·.val) = (keyGen ml87 real used (bytes k.val)).bind fun x => if Filled ml87 x.1 then
      (Fips204.sign ml87 real used x.2 (bytes msg.val) (bytes ctx.val) (bytes rnd.val)).join else none ⦄ := by
  unfold rime_hash.ext.sign rime_hash.wipe.Wiped.new
  simp only [bind_tc_ok]
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨b, s, t, h1, h2, h3⟩
  have l : (keyGen ml87 real used (bytes k.val)).isSome → b = true := fun h => h1.2 
    ⟨v_post1.trans (by simp only [rime_hash.params.IDENTITY]; rfl), v1_post1.trans rfl, h⟩
  step as ⟨sig, e1, e2⟩
  split
  · rename_i hb
    have e := h3 hb; simp only [par] at e
    have hl := (Fips204.Main.correct ml87 (by simp [Stock]) real used _ _).1 _ e
    step with filled_spec as ⟨f, hf⟩
    rw [show ({ slice := s } : alloc.vec.Vec U8).deref.val = s.val by simp [alloc.vec.Vec.deref]] at hf
    rw [e, Option.bind_some]; simp only [par] at hf ⊢
    split
    case isFalse n => rw [if_neg fun h => n (hf.trans (decide_eq_true h))]; simp
    rename_i y
    rw [if_pos (of_decide_eq_true (hf ▸ y))]
    step as ⟨c, u, g, g2, g3⟩
    have dv : ({ slice := t } : alloc.vec.Vec U8).deref.val = t.val := by simp [alloc.vec.Vec.deref]
    rw [dv] at g g3; simp only [par] at g g3
    have hs : sig.slice.val.length = ml87.sigLen := e2.trans (by simp only [rime_hash.params.SIGNATURE]; rfl)
    split
    · rename_i hc; simp only [spec_ok, Option.map_some, g3 hc]; rfl
    · rename_i hc
      cases e' : (sign ml87 real used (bytes t.val) (bytes msg.val) (bytes ctx.val) (bytes rnd.val)).join with
      | none => simp
      | some x => exact absurd (g.2 ⟨by simpa using hl.2.1, hs, by simp [e']⟩) hc
  · rename_i hb; cases e : keyGen ml87 real used (bytes k.val) with
    | none => simp
    | some x => exact absurd (l (by simp [e])) hb
theorem f_loop_body (start : U32) (count : Usize) (keyed : mldsa.keccak.Xof) (M : Bytes) (p : U8) (lab : List U8)
    (hk : Took keyed 136 24 4 M) (h : start.val + count.val ≤ 2 ^ 32)
    (v : alloc.vec.Vec (Array U8 136#usize)) (hv : v.val.length = count.val) (input : Array U8 69#usize)
    (h0 : input.val.take 1 = [p]) (h5 : input.val.drop 5 = lab) :
    rime_hash.hash.f_loop ⟨0#usize, count⟩ start v keyed input ⦃ r => r.val.length = count.val ∧ ∀ m < count.val, fixed 136 (r.val[m]!).val =
      fun i : Fin 136 => Keccak.spongeP 136 24 4 (M ++ (byte p :: Rust.le 4 (start.val + m) ++ bytes lab) ++ [0, 1]) i ⦄ := by
  unfold rime_hash.hash.f_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec (Array U8 136#usize) × Array U8 69#usize) => s.1.val.length = count.val ∧
    s.2.val.take 1 = [p] ∧ s.2.val.drop 5 = lab ∧ ∀ m < j, fixed 136 (s.1.val[m]!).val =
      fun i : Fin 136 => Keccak.spongeP 136 24 4 (M ++ (byte p :: Rust.le 4 (start.val + m) ++ bytes lab) ++ [0, 1]) i) _ _ _ _
    (by simp) ⟨hv, h0, h5, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, x⟩ hi e ⟨a1, a2, a3, a4⟩
    unfold nextOf at e
    dsimp only at a1 a2 a3 a4
    unfold rime_hash.hash.f_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, back, b1, b2, b3⟩
    step as ⟨c, ec⟩
    have hc : c.val = i.val := by rw [ec]; simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨n, en⟩
    step as ⟨a, ea⟩
    step as ⟨s1, e1⟩
    step as ⟨s2, e2⟩
    step as ⟨y, ey⟩
    step as ⟨s3, e3⟩
    subst ey
    have l4 : s2.val.length = 4 := by rw [e2, e1]; simp
    have lx : x.val.length = 69 := by simp
    have hx : (back s2).val = x.val.take 1 ++ s2.val ++ x.val.drop 5 := by
      rw [b3, List.setSlice!, l4, lx, show min 4 (69 - 1) = 4 from rfl, List.take_of_length_le l4.le]
    have hb : bytes s3.val = byte p :: Rust.le 4 (start.val + i.val) ++ bytes lab := by
      have : bytes s2.val = Rust.le 4 n.val := by rw [e2, e1, ← u32_to_le n]; simp [ea, core.num.U32.to_le_bytes]
      rw [e3, Array.val_to_slice, hx, a2, a3, bytes_append, bytes_append, this, en, hc]; rfl
    step with with_spec y s3 hk as ⟨x1, h1⟩
    step with finish_kmac_xof_spec x1 h1 as ⟨s4, h4⟩
    step as ⟨a1', back1, f1, f2⟩
    step as ⟨s5, back2, g1, g2⟩
    step with squeeze_spec s4 s5 h4 as ⟨t, s6, k1, k2, _⟩
    have l5 : s5.val.length = 136 := by rw [g1]; simp
    have hv6 : (back2 s6).val = s6.val := by rw [g2]; exact Array.from_slice_val _ _ (by rw [k1, l5]; rfl)
    refine ⟨_, rfl, by simp [f2, a1], by rw [hx, a2]; rfl, by rw [hx, a2, ← a3]; simp [l4], fun m hm => ?_⟩
    simp only [f2, alloc.vec.Vec.set_val_eq]
    by_cases c : m = i.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hv6, fixed, k2, l5, hb]
      exact fix_ofFn _ |>.trans (by simp)
    · rw [← a4 m (by omega)]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' ⟨o, x⟩ e ⟨a1, -, -, a4⟩
    unfold nextOf at e
    unfold rime_hash.hash.f_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a4⟩
theorem f_body (k : Array U8 32#usize) (purpose : U8) (start : U32) (count : Usize) (label : Array U8 64#usize)
    (h : start.val + count.val ≤ 2 ^ 32) : rime_hash.hash.f k purpose start count label ⦃ r => r.val.map (fun b => fixed 136 b.val) =
      (List.range count.val).map fun m => fun i : Fin 136 => Keccak.kmacXof256 (bytes k.val)
        (byte purpose :: Rust.le 4 (start.val + m) ++ bytes label.val) (ascii "rime") i ⦄ := by
  unfold rime_hash.hash.f rime_hash.wipe.Wiped.new
  step*
  · exact array_clone _
  have hx : (index_mut_back s4).val = purpose :: List.replicate 4 purpose ++ label.val := by
    rw [s2_post2, s4_post, s3_post]; simp [List.setSlice!]
  apply spec_mono (f_loop_body start count keyed _ purpose label.val keyed_post h v (by simp [v_post]) _
    (by rw [hx]; rfl) (by rw [hx]; simp))
  rintro r ⟨h1, h2⟩
  refine List.ext_getElem (by simp [h1]) fun m hm _ => ?_
  simp only [List.length_map, h1] at hm
  have := h2 m hm
  rw [getElem!_pos r.val m (by omega)] at this
  simp only [List.getElem_map, List.getElem_range, this, kmac_eq, s_post, s1_post, Array.val_to_slice]
  rfl
omit Y in
theorem accepted_lengths {pk M s c : Bytes} (h : Fips204.verify ml87 real used pk M s c = some (some true)) :
    pk.length = 2592 ∧ s.length = 4627 := by
  by_contra n
  have : pk.length ≠ ml87.pkLen ∨ s.length ≠ ml87.sigLen := not_and_or.1 n
  unfold Fips204.verify verifyInternal verifyMu at h
  split at h <;> simp_all
omit Y in
theorem bodies_meet : Bodies := by
  intro X φ ρ κ O h
  have : rime_hash.Ext := { X.toExt with }
  have kb (k : Array U8 32#usize) : (key k).bytes = bytes k.val := ofFn_fixed 32 _ (by simp)
  have db (k : Array U8 64#usize) : (dig k).bytes = bytes k.val := ofFn_fixed 64 _ (by simp)
  refine ⟨@Computes.mk (keyed X) _ _ _ _ h.shake256 h.shake128
    (fun k p s c l hh _ => ?_) (fun k => ?_) (fun k c m r _ => ?_) (fun vk c m s => ?_) h.stock h.ek h.valid h.enc h.dec,
    @Computes.mk (hashed X) _ _ _ _ (fun y o => shake256_body y o) (fun y o => shake128_body y o) h.f h.identity h.sign h.verify
      (fun set pk c m s => verify_spec set pk c m s) h.ek h.valid h.enc h.dec⟩
  · apply spec_mono (f_body k p s c l hh)
    intro r hr; rw [hr]; simp only [Fns.stock, kb, db]; congr 1; funext m i
    rw [show Fin.ofNat 256 p.val = byte p from Fin.ext (Nat.mod_eq_of_lt (byte p).isLt)]
  · apply spec_mono (identity_body k)
    intro r hr; rw [hr]; simp only [Fns.stock, kb]
    cases e : keyGen ml87 real used (bytes k.val) with
    | none => rfl
    | some x =>
      have := ((Fips204.Main.correct ml87 (by simp [Stock]) real used x.1 x.2).1 _ e).1
      simp only [Option.elim, Option.isSome_some, if_true]; exact (ofFn_fix 2592 _ this).symm
  · apply spec_mono (sign_body k c m r)
    intro x hx; rw [hx]; simp only [Fns.stock, kb]
    cases ek : keyGen ml87 real used (bytes k.val) with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      split
      case isFalse => rfl
      cases e : (sign ml87 real used y.2 (bytes m.val) (bytes c.val) (bytes r.val)).join with
      | none => rfl
      | some s =>
        have c1 := Fips204.Main.correct ml87 (by simp [Stock]) real used y.1 y.2
        have c2 := c1.1 _ ek
        have := accepted_lengths ((c1.2 c2.2.1 c2.2.2 _ _ _ [] s).2.2.1 (Option.join_eq_some_iff.1 e))
        exact congrArg some (ofFn_fix 4627 _ this.2).symm
  · apply spec_mono (verify_body vk c m s)
    intro r hr; rw [hr]; simp only [Fns.stock, decide_eq_true_eq]
    refine ⟨fun a => ?_, fun ⟨l1, l2, a⟩ => ?_⟩
    · have l := accepted_lengths a.2; simp only [Rust.bytes_length] at l
      exact ⟨l.1, l.2, by rwa [B.bytes, B.bytes, ofFn_fixed _ _ l.1, ofFn_fixed _ _ l.2]⟩
    · rwa [B.bytes, B.bytes, ofFn_fixed _ _ l1, ofFn_fixed _ _ l2] at a
end Rime.Tie
