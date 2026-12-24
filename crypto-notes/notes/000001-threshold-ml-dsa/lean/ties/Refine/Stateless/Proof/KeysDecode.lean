import Refine.Stateless.Proof.KeysMarks
/-! # Keys::decode on all bytes -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nunatak_stateless
open Refine.Nunatak (RustTag slice_read at_array)

/-- The fields of k, apart from the expanded key, are read from their places in l. -/
structure Reads (k : keys.Keys) (l : List U8) : Prop where
  me : k.me.val = (l[0]!).val
  fixed : k.kd.val = seg l 1 64 ∧ k.cookie.val = seg l 321 32 ∧ k.pk.val = seg l 353 1952 ∧
    k.rules.val = number (bytes (seg l (l.length - 68) 4))
  keys : ∀ j < 4, (k.seeds.val[j]!).val = seg l (65 + 32 * j) 32 ∧ (k.pair.val[j]!).val = seg l (193 + 32 * j) 32
  t0 : k.t0.val.length = 1536 ∧ ∀ i < 1536, (k.t0.val[i]!).val = 4096 - (u2 l (2305 + 2 * i) : ℤ)
  own : (k.pieces.val[k.me.val]!).val = []
  pieces : ∀ j < 4, j ≠ k.me.val → (k.pieces.val[j]!).val.length = 2816 ∧
    ∀ i < 2816, ((k.pieces.val[j]!).val[i]!).val = u3 l (5377 + 8448 * slot k.me.val j + 3 * i)
  marks : ∀ j < 4, k.lacks.val[j]! = (markAt l 0).testBit j ∧ bytes (k.names.val[j]!).val = nameAt l j
  none : ∀ j < 4, ∀ g < 4, setAt l k.me.val j g = none → ((k.key_tags.val[j]!).val[g]!).val = []
  tags : ∀ j < 4, ∀ g < 4, ∀ a, setAt l k.me.val j g = some a → ((k.key_tags.val[j]!).val[g]!).val.length = 2816 ∧
    ∀ n < 2816, ∀ r < 9, ((((k.key_tags.val[j]!).val[g]!).val[n]!).val[r]!).val = u3 l (a + 27 * n + 3 * r)
/-- The marks lie in their ranges and give the length, and the names fit the flags. -/
structure Formed (me : ℕ) (l : List U8) : Prop where
  length : l.length = 258885 ∨ l.length = setsEnd l 3 + 328
  flags : markAt l 0 < 16 ∧ (markAt l 0).testBit me = false
  forms : ∀ i < 3, markAt l (1 + i) ≤ 4
  named : l.length ≠ 258885 → ∀ j < 4, (nameAt l j = List.replicate 64 0 ↔ j = me ∨ (markAt l 0).testBit j)
/-- The values lie in their ranges, the own seed is zero, and a pair key is zero exactly where none is held. -/
structure Fine (me : ℕ) (l : List U8) : Prop where
  low : ∀ i < 1536, u2 l (2305 + 2 * i) < 8192
  zero : ∀ i < 32, ((seg l (65 + 32 * me) 32)[i]!).val = 0
  pair : ∀ j < 4, ((∀ i < 32, ((seg l (193 + 32 * j) 32)[i]!).val = 0) ↔ j = me ∨ (markAt l 0).testBit j)
  pieces : ∀ j < 4, j ≠ me → ∀ i < 2816, u3 l (5377 + 8448 * slot me j + 3 * i) < q
  tags : ∀ j < 4, ∀ g < 4, ∀ a, setAt l me j g = some a → ∀ n < 2816, ∀ r < 9, u3 l (a + 27 * n + 3 * r) < q
  fits : ∀ i < 1536, 0 ≤ 8192 * (Nunatak.bitsAt 10 (bytes (seg l 353 1952)) 32 i : ℤ) + (4096 - (u2 l (2305 + 2 * i) : ℤ)) ∧
    8192 * (Nunatak.bitsAt 10 (bytes (seg l 353 1952)) 32 i : ℤ) + (4096 - (u2 l (2305 + 2 * i) : ℤ)) < q
/-- The version that the bytes store is no later one, and the last 64 bytes are the digest of the others under it. -/
def Digest [nunatak_stateless.Ext] (l : List U8) : Prop := ∀ v : U32, v.val = number (bytes (seg l (l.length - 68) 4)) →
  NoLater v ∧ ∀ (s : Slice U8) d, s.val = l.take (l.length - 64) → keys.stored_digest v s = ok d →
    d.val = l.drop (l.length - 64)
/-- The public key expands. -/
def Opens (l : List U8) : Prop := ∀ (s : Slice U8) r, s.val = seg l 353 1952 →
  mldsa.verify.PublicKey.expand .MlDsa65 s = ok r → r.isSome

theorem zero_of {x : U32} (h : ¬ (x != 0#u32) = true) : x.val = 0 := by scalar_tac
theorem not_zero {x : U32} (h : (x != 0#u32) = true) : x.val ≠ 0 := by scalar_tac
theorem Formed.sets {me l} (h : Formed me l) : setsEnd l 3 ≤ l.length := by
  rcases h.length with e | e
  exacts [by rw [setsEnd_short e]; omega, by omega]
theorem Formed.long {me l} (h : Formed me l) : 31049 ≤ l.length := by
  have := setsEnd_mono l (show 0 ≤ 3 by omega)
  rw [setsEnd_zero] at this
  rcases h.length with e | e <;> omega
theorem Formed.short {me l} (h : Formed me l) : l.length ≤ 487241 := by
  have := setsEnd_le l 3
  rcases h.length with e | e <;> omega
theorem Formed.within {me l} (h : Formed me l) (hme : me < 4) {j g a} (hj : j < 4) (e : setAt l me j g = some a) :
    a + 76032 ≤ l.length := by
  have := h.sets
  unfold setAt at e
  dsimp only at e
  split at e
  · cases e
  rename_i c
  simp only [not_or] at c
  have ne := c.1
  have nx := setsEnd_succ l (slot me j)
  have mono := setsEnd_mono l (show slot me j + 1 ≤ 3 by unfold slot; split <;> omega)
  rw [rank_eq] at e c
  rw [if_neg c.2.2.2.1] at nx
  rw [← Option.some.inj e]
  split_ifs at nx ⊢ with u v <;> first | omega | exact absurd u.1 v
@[step] theorem no_key_tags_spec :
    keys.no_key_tags ⦃ a => ∀ j < 4, ∀ g < 4, ((a.val[j]!).val[g]!).val = [] ⦄ := by
  simp only [keys.no_key_tags, keys.no_sets, bind_tc_ok]
  refine (spec_ok _).2 fun j hj g hg => ?_
  interval_cases j <;> interval_cases g <;> rfl
theorem decode_spec [nunatak_stateless.Ext] (hv : ∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ _ => True ⦄)
    (hr : oracle.RULES ⦃ _ => True ⦄) (b : Slice U8) : keys.Keys.decode b ⦃ r => match r with
      | .Ok k => Formed k.me.val b.val ∧ k.me.val < 4 ∧ Reads k b.val ∧ Fine k.me.val b.val ∧
        mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public) ∧ Digest b.val
      | .Err a => a = .Key ∧ ¬ (Formed (b.val[0]!).val b.val ∧ (b.val[0]!).val < 4 ∧ Digest b.val ∧ Opens b.val ∧
        Fine (b.val[0]!).val b.val) ⦄ := by
  have h4 := parties
  have wide' (x : U8) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
  unfold keys.Keys.decode
  have hk := marks_len
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨n, en⟩
  refine spec_ite (fun c => (spec_ok _).2 ⟨rfl, fun h => by have := h.1.long; scalar_tac⟩) fun c => ?_
  have hl : 31049 ≤ b.val.length := by scalar_tac
  clear c en e1 e2 e3 e4 e5
  step with slice_read as ⟨x, ex⟩
  step as ⟨x', ex'⟩
  refine spec_ite (fun c => (spec_ok _).2 ⟨rfl, fun h => by have := wide' x; have := h.2.1; scalar_tac⟩) fun c' => ?_
  have hme : x.val < 4 := by have := wide' x; scalar_tac
  step with slice_read as ⟨y, ey⟩
  step as ⟨me, eme⟩
  have em : me.val = (b.val[0]!).val := by rw [eme, wide', ey]
  have m4 : me.val < 4 := by rw [em, ← ex]; exact hme
  step with read_marks_spec b hl as ⟨marks, hm⟩
  step with at_array as ⟨fl, efl⟩
  have vfl : fl.val = markAt b.val 0 := by rw [efl]; exact hm 0 (by omega)
  step with read_names_spec b me fl hl as ⟨names, named, hn1, hn2⟩
  rw [vfl] at hn2
  step with marks_fit_spec b.val me marks b.len m4 hm as ⟨fit, hfit⟩
  rw [show b.len.val = b.val.length from rfl] at hfit
  refine spec_ite (fun u0 => ?_) fun u0 => (spec_ok _).2 ⟨rfl, fun h => u0 (hfit.2
    ⟨h.1.flags.1, em ▸ h.1.flags.2, h.1.forms, h.1.length⟩)⟩
  refine spec_ite (fun u1 => ?_) fun u1 => (spec_ok _).2 ⟨rfl, fun h => u1 (hn2.2 (em ▸ h.1.named))⟩
  have F : Formed me.val b.val := ⟨(hfit.1 u0).2.2.2, ⟨(hfit.1 u0).1, (hfit.1 u0).2.1⟩, (hfit.1 u0).2.2.1, hn2.1 u1⟩
  have most := F.short
  clear hfit hn2 u0 u1
  step as ⟨i7, e7⟩
  have e7 : i7.val = b.val.length - 64 := by scalar_tac
  step as ⟨s, sb, es, esb⟩
  step as ⟨i4, e4⟩
  step with range_spec b i4 i7 (by omega) as ⟨s1, f1⟩
  rw [show i7.val - i4.val = 4 by omega, show i4.val = b.val.length - 68 by omega] at f1
  have l1 : s1.val.length = 4 := f1 ▸ seg_length (by omega)
  step as ⟨s2, f2⟩
  step as ⟨s3, f3⟩
  step
  step as ⟨rules, er⟩
  have er' : rules.val = number (bytes (seg b.val (b.val.length - 68) 4)) := by
    have := u32_from_le (sb s2)
    rw [esb, f2, copied _ _ l1, f1] at this
    rw [← this, ← f2, ← esb]
    exact congrArg BitVec.toNat er
  obtain ⟨now, enow, -⟩ := spec_imp_exists hr
  simp only [enow, bind_tc_ok]
  refine spec_ite (fun c => (spec_ok _).2 ⟨rfl, fun h => by have := (h.2.2.1 rules er').1 now enow; scalar_tac⟩) fun c => ?_
  have early : NoLater rules := fun v ev => by
    obtain rfl : v = now := Result.ok_injective (ev.symm.trans enow)
    scalar_tac
  clear c
  step as ⟨s4, f4⟩
  have f4' : s4.val = b.val.take (b.val.length - 64) := by rw [f4, e7]; simp [List.slice]
  obtain ⟨d, ed, -⟩ := spec_imp_exists (show keys.stored_digest rules s4 ⦃ _ => True ⦄ by
    unfold keys.stored_digest
    step as ⟨p, ep⟩
    exact hv _ _ _ (by simp [Brief, ep]) (by rw [Brief, f4', List.length_take]; omega))
  simp only [ed, bind_tc_ok]
  step as ⟨s5, f5⟩
  step as ⟨s6, f6⟩
  step as ⟨same, eq⟩
  refine spec_ite (fun w => ?_) fun w => (spec_ok _).2 ⟨rfl, fun h => w (eq.2 ?_)⟩
  swap
  · rw [f5, f6, e7, Std.Array.val_to_slice, (h.2.2.1 rules er').2 s4 d f4' ed]
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step with range_spec b i9 i10 (by omega) as ⟨s7, f7⟩
  rw [e9, e10] at f7
  step as ⟨pk, epk⟩
  step
  obtain ⟨o, eo, -⟩ := spec_imp_exists (Mldsa.expands .MlDsa65 pk.deref).1
  simp only [eo, bind_tc_ok]
  rcases o with _ | pub
  · exact (spec_ok _).2 ⟨rfl, fun h => by simpa using h.2.2.2.1 pk.deref none (by simp [epk, f7]) eo⟩
  step with read_low_spec b (by omega) as ⟨t0, out, l0, h0, ho⟩
  have vpk : pk.deref.val = seg b.val 353 1952 := by rw [deref_val, epk, f7]
  step with t_outside_spec pk.deref t0.deref (vpk ▸ seg_length (by omega)) (by rwa [deref_val]) as ⟨no, hno⟩
  rw [vpk, deref_val] at hno
  step as ⟨a8, e8⟩
  step with read_secrets_spec (b := b) (m := marks) (h := by omega)
    as ⟨bad, k, g1, g2, g3, g4, g5, gn, gt, g6, g7, g8, g9, g10, g11, g12⟩
  rw [hm 0 (by omega)] at g11 g12
  step with read_key_tags_spec k b marks (g1 ▸ m4) hm F.forms F.sets (by rw [gt]; exact e8) as ⟨bad2, k2, t1, t2, t3⟩
  rw [g1] at t2 t3
  step as ⟨both, eboth⟩
  have both0 : both.val = 0 ↔ bad.val = 0 ∧ bad2.val = 0 := by rw [eboth, UScalar.val_or, Nat.or_eq_zero_iff]
  refine spec_ite (fun u => (spec_ok _).2 ⟨rfl, fun h => ?_⟩) fun u => ?_
  · exact not_zero u (ho.2 h.2.2.2.2.low)
  have fits : no.val = 0 ↔ _ := (hno fun i hi => by have := ho.1 (zero_of u) i hi; rw [h0 i hi]; omega).trans
    (forall₂_congr fun i hi => by rw [h0 i hi])
  refine spec_ite (fun u' => (spec_ok _).2 ⟨rfl, fun h => not_zero u' (fits.2 h.2.2.2.2.fits)⟩) fun u' => ?_
  step as ⟨bad', eb⟩
  refine spec_ite (fun v => (spec_ok _).2 ⟨rfl, fun h => ?_⟩) fun v => ?_
  · have G : Fine me.val b.val := em ▸ h.2.2.2.2
    exact not_zero (eb ▸ v) (both0.2 ⟨g12.2 ⟨G.zero, G.pair, G.pieces⟩, t3.2 G.tags⟩)
  obtain ⟨z, z'⟩ := both0.1 (zero_of (eb ▸ v))
  replace z := g12.1 z
  replace z' := t3.1 z'
  have nil {T : Type} : ((Std.Array.make 4#usize [alloc.vec.Vec.new T, .new T, .new T, .new T]).val[me.val]!).val = [] := by
    generalize me.val = m at m4
    interval_cases m <;> rfl
  generalize k2.key_tags = tg at t1 t2
  subst t1
  have gm : k.me.val = me.val := by rw [g1]
  exact (spec_ok _).2 ⟨gm ▸ F, gm ▸ m4, ⟨gm.trans em, ⟨g6, g7, by rw [g2, epk, f7], g5 ▸ er'⟩, g8, g4 ▸ ⟨l0, h0⟩,
    by show (k.pieces.val[k.me.val]!).val = []; rw [gm, g9]; exact nil, gm ▸ g10, fun j hj => ⟨g11 j hj, gn ▸ hn1 j hj⟩,
    gm ▸ fun j hj g hg => (t2 j hj g hg).1, gm ▸ fun j hj g hg => (t2 j hj g hg).2⟩,
    gm ▸ ⟨ho.1 (zero_of u), z.1, z.2.1, z.2.2, z', fits.1 (zero_of u')⟩,
    by show mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public); rw [g2, g3]; exact eo,
    fun v' ev => ⟨UScalar.eq_of_val_eq (ev.trans er'.symm) ▸ early, fun s' d' es ed' => by
      rw [show v' = rules from UScalar.eq_of_val_eq (ev.trans er'.symm), show s' = s4 from Slice.ext _ _ (es.trans f4'.symm),
        ed] at ed'
      rw [← Result.ok_injective ed', ← Std.Array.val_to_slice, ← f5, bytes_inj.1 (eq.1 w), f6, e7]⟩⟩
theorem Reads.shaped {k : keys.Keys} {l : List U8} (h : Reads k l) (me : k.me.val < 4) (f : Fine k.me.val l)
    (e : mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public)) : Shaped k := by
  obtain ⟨r, er, -, hr⟩ := spec_imp_exists (Mldsa.expands .MlDsa65 k.pk.deref).1
  obtain rfl : r = some k.public := by simpa [e] using er.symm
  refine ⟨me, by simpa using hr _ rfl, ⟨h.t0.1, fun i hi => ?_⟩, fun j hj ne => ⟨(h.pieces j hj ne).1, fun i hi => ?_⟩,
    fun j hj g hg => ?_⟩
  · have := f.low i hi; rw [h.t0.2 i hi]; omega
  · rw [(h.pieces j hj ne).2 i hi]; exact f.pieces j hj ne i hi
  · rcases s : setAt l k.me.val j g with _ | a
    · exact .inl (h.none j hj g hg s)
    · exact .inr ⟨(h.tags j hj g hg a s).1, fun i hi r hr => by
        rw [(h.tags j hj g hg a s).2 i hi r hr]; exact f.tags j hj g hg a s i hi r hr⟩
theorem Reads.consistent {k : keys.Keys} {l : List U8} (h : Reads k l) (f : Fine k.me.val l) : Consistent k := fun i hi => by
  rw [h.fixed.2.2.1, h.t0.2 i hi]; exact f.fits i hi
end Refine.Stateless.Stored
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Rust nunatak_stateless

/-- Stored keys are read on all bytes, and keys that decode have their shape. -/
theorem keys_decode [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) (b : Slice U8) :
    keys.Keys.decode b ⦃ r => ∀ k, r = .Ok k → Shaped k ∧ Consistent k ⦄ :=
  WP.spec_mono (Stored.decode_spec hT.others.1 hT.others.2.2 b) <| by
    rintro _ h k rfl
    exact ⟨h.2.2.1.shaped h.2.1 h.2.2.2.1 h.2.2.2.2.1, h.2.2.1.consistent h.2.2.2.1⟩
/-- Keys that decode hold a key of the model, under any MAC. -/
theorem decode_holds [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) {b : Slice U8} {k : keys.Keys}
    (e : keys.Keys.decode b = ok (.Ok k)) (mac : Mac) : ∃ (K : Keys) (p : Stateless.Party), K.Z.mac = mac ∧ HoldsKeys K p k := by
  obtain ⟨r, er, h⟩ := WP.spec_imp_exists (keys_decode hT b)
  obtain rfl : r = .Ok k := by simpa [e] using er.symm
  exact (h k rfl).1.holds (h k rfl).2 mac
/-- Total.decode, and the keys of a party that decodes. -/
theorem party_decode [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) (b : Slice U8) :
    party.Party.decode b ⦃ r => ∀ x, r = .Ok x → Shaped x.keys ∧ x.cache = none ∧ keys.Keys.decode b = ok (.Ok x.keys) ⦄ := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (keys_decode hT b)
  unfold party.Party.decode
  rcases r with k | a
  · simp only [e, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, party.Party.new]
    exact (WP.spec_ok _).2 fun x hx => by cases hx; exact ⟨(h k rfl).1, rfl, rfl⟩
  · simp [e, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem zero_iff (a : Std.Array U8 32#usize) : (∀ x ∈ a.val, x.val = 0) ↔ ∀ i < 32, (a.val[i]!).val = 0 := by
  refine ⟨fun h i hi => ?_, fun h x hx => ?_⟩
  · rw [getElem!_pos a.val i (by simpa using hi)]; exact h _ (List.getElem_mem _)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa [getElem!_pos a.val i hi] using h i (by simpa using hi)
open Stored in
theorem stores_of [nunatak_stateless.Ext] {k : keys.Keys} {l : List U8} (M : Formed k.me.val l) (me : k.me.val < 4)
    (R : Stored.Reads k l) (F : Fine k.me.val l) (x : mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public))
    (G : Digest l) : Stores l k := by
  have long := M.long
  refine ⟨M.length, M.flags.1, M.forms, fun p s d ep es ed => (G k.rules R.fixed.2.2.2).2 s d es ?_,
    ⟨R.fixed.2.2.2, (G k.rules R.fixed.2.2.2).1⟩, (zero_iff _).2 ((R.keys _ me).1 ▸ F.zero), R.own, (R.marks _ me).1.trans M.flags.2, R.me, me, R.fixed.1, R.fixed.2.1,
    R.fixed.2.2.1, x, ⟨R.t0.1, fun i hi => ?_⟩, fun j hj => ⟨(R.keys j hj).1, (R.keys j hj).2, (R.marks j hj).1,
      (R.marks j hj).2, ?_, fun n => ?_, fun ne => ⟨(R.pieces j hj ne).1, fun i hi => ?_⟩, fun g hg => ?_⟩⟩
  · rw [← ed, keys.stored_digest, lift, bind_tc_ok]
    exact congrArg (oracle.view_at _ · _) (Slice.ext _ _ (bytes_inj.1 (by rw [ep]; rfl)))
  · rw [numberAt_two _ _ (by omega)]
    exact ⟨R.t0.2 i hi, F.low i hi, R.consistent F i hi⟩
  · rw [zero_iff, (R.keys j hj).2, (R.marks j hj).1]; exact F.pair j hj
  · rw [(R.marks j hj).1]; exact M.named n j hj
  · have : slot k.me.val j ≤ 2 := by unfold slot; split <;> omega
    dsimp only
    rw [(R.pieces j hj ne).2 i hi, rank_eq, numberAt_three _ _ (by omega)]
    exact ⟨rfl, F.pieces j hj ne i hi⟩
  · dsimp only
    split
    · exact R.none j hj g hg ‹_›
    · rename_i a s
      have := M.within me hj s
      exact ⟨(R.tags j hj g hg a s).1, fun i hi r hr => by
        rw [(R.tags j hj g hg a s).2 i hi r hr, numberAt_three _ _ (by omega)]
        exact ⟨rfl, F.tags j hj g hg a s i hi r hr⟩⟩
open Stored in
theorem Stores.fine [nunatak_stateless.Ext] {k : keys.Keys} {l : List U8} (h : Stores l k) :
    Formed (l[0]!).val l ∧ (l[0]!).val < 4 ∧ Digest l ∧ Opens l ∧ Fine (l[0]!).val l := by
  obtain ⟨len, fl, forms, dg, ⟨rules, early⟩, seed, -, own, me, m4, -, -, pk, x, ⟨-, t0⟩, all⟩ := h
  have M : Formed k.me.val l := ⟨len, ⟨fl, (all _ m4).2.2.1.symm.trans own⟩, forms, fun n j hj => by
    rw [← (all j hj).2.2.1]; exact (all j hj).2.2.2.2.2.1 n⟩
  have long := M.long
  rw [← me]
  refine ⟨M, m4, fun v ev => ?_, fun s r es er => ?_, fun i hi => ?_, ?_, fun j hj => ?_, fun j hj ne i hi => ?_,
    fun j hj g hg a s i hi r hr => ?_, fun i hi => ?_⟩
  · obtain rfl : v = k.rules := UScalar.eq_of_val_eq (ev.trans rules.symm)
    refine ⟨early, fun s d es ed => ?_⟩
    rw [keys.stored_digest, lift, bind_tc_ok] at ed
    exact dg _ s d rfl es ed
  · obtain rfl : s = k.pk.deref := Slice.ext _ _ (by rw [es, deref_val, pk, seg])
    obtain rfl : r = some k.public := by simpa [x] using er.symm
    rfl
  · rw [← numberAt_two _ _ (by omega)]; exact (t0 i hi).2.1
  · rw [seg, ← (all _ m4).1]; exact (zero_iff _).1 seed
  · rw [seg, ← (all j hj).2.1, ← zero_iff, ← (all j hj).2.2.1]; exact (all j hj).2.2.2.2.1
  · have : slot k.me.val j ≤ 2 := by unfold slot; split <;> omega
    have y := ((all j hj).2.2.2.2.2.2.1 ne).2 i hi
    rw [← numberAt_three _ _ (by omega), ← rank_eq, ← y.1]; exact y.2
  · have y := (all j hj).2.2.2.2.2.2.2 g hg
    have := M.within m4 hj s
    simp only [s] at y
    rw [← numberAt_three _ _ (by omega), ← (y.2 i hi r hr).1]; exact (y.2 i hi r hr).2
  · rw [seg, ← pk, ← numberAt_two _ _ (by omega), ← (t0 i hi).1]; exact (t0 i hi).2.2
/-- decode gives the keys that the bytes store, and a party starts from them. -/
theorem decodes [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) : Decodes := fun b => by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (Stored.decode_spec hT.others.1 hT.others.2.2 b)
  rw [e, WP.spec_ok]
  rcases r with k | a
  · obtain ⟨M, me, R, F, x, G⟩ := h
    exact ⟨by simp [party.Party.decode, e, core.result.Result.Insts.CoreOpsTry.branch, party.Party.new], stores_of M me R F x G⟩
  · exact ⟨by simp [party.Party.decode, e, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], h.1, fun _ s => h.2 s.fine⟩

end Refine.Stateless
