import Refine.MoulinBlock.Proof.Engine.State
import Refine.MoulinBlock.Proof.Engine.Loops
/-! # src/engine/lattice.rs: what several steps call, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
set_option maxRecDepth 4000
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
theorem sent_spec {r r' m n x y} (h : Residues r m n x) (h' : Residues r' m n y) (hn : 8 ∣ n ∧ n < 2 ^ 24) :
    engine.long.lattice.sent r r' ⦃ b => bytes b.val = residueBytes m n (y - x) ⦄ := by
  unfold engine.long.lattice.sent
  rw [residues_clone, bind_tc_ok]
  exact spec_bind (residues_sub h' h (within_refl m)) fun _ e => residues_write e hn
theorem less_short {x : alloc.vec.Vec I64} {y : Slice I64} {u v a b} (hx : Short x.val 1 1 (fun _ => u) a)
    (hy : Short y.val 1 1 (fun _ => v) b) (h : a + b < 2 ^ 63) : less x y ⦃ r => Short r.val 1 1 (fun _ => u - v) (a + b) ⦄ := by
  have lx := hx.ints.1; have ly := hy.ints.1
  unfold less less_loop
  simp only [secret_deref, bind_tc_ok]
  refine set_loop (fun s : alloc.vec.Vec I64 => s.val) (fun i w => w.val = co (u - v) i) (fun _ => True) _ _ x (by simp) trivial ?_ ?_
  · intro i it it' t hi e _ len old
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi len
    have cu := coefs_small (.inl rfl) hx (i := i) (by omega); have cv := coefs_small (.inl rfl) hy (i := i) (by omega)
    have eu := hx.ints.2 i (by omega); have ev := hy.ints.2 i (by omega)
    simp only [less_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩; step as ⟨q, hq⟩; step as ⟨w, hw⟩
    refine put_spec' t i (by omega) fun _ back _ hb => (spec_ok _).2 ⟨_, w, rfl, hb w, ?_⟩
    rw [← getElem!_pos t.val _ (by omega), old] at hp; rw [← getElem!_pos y.val _ (by omega)] at hq
    rw [hw, core.num.I64.wrapping_sub_val_eq, hp, hq, eu, ev, co_sub, ← coefs_one u (by omega), ← coefs_one v (by omega)]
    rw [abs_le] at cu cv; apply Int.bmod_eq_of_le <;> omega
  · intro it it' t e _ len all
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at len all
    simp only [less_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ⟨len.trans lx, fun i hi => by rw [all i (by omega), coefs_one _ (by omega)]⟩, fun _ _ => in_any _,
      fun _ _ => (Moulin.Engine.size_sub_le u v).trans (add_le_add (hx.small 0 one_pos) (hy.small 0 one_pos))⟩
include hH in
theorem vector_spec (d : engine.sample.Draws) (masks : Bool) {s : String} (hs : bytes (Rust.toStr s).val = ascii s) (n : Usize)
    {a k : ℕ} (ha : Stride a) (hn : n.val = 16384 / a * k) (h : 4 ∣ n.val ∧ n.val < 2 ^ 20) :
    vector d (Rust.toStr s) masks n ⦃ r => Short r.val a k (elem a (if masks then chain H (bytes d.val) 3 0 s 1 else
      Engine.small H (bytes d.val) s 0)) (if masks then 7440 else 48) ⦄ := by
  unfold vector
  cases masks <;> simp only [if_true, Bool.false_eq_true, if_false]
  · exact spec_mono (small_spec hH hs 0#usize n (by decide) h.2 h.1) fun r hr => short_of ha (hn ▸ hr) fun i => small_le ..
  · have t3 : top 3 0 = 7440 := tops.2.2.2.2.2.1
    refine spec_bind chains.2.2.2.2.2.1 fun c hc => spec_mono (narrow_spec hH hs 1#usize n (by decide) h.2 hc (by rw [t3]; decide))
      fun r hr => short_of ha (hn ▸ hr) fun i => ?_
    have := chain_le H (bytes d.val) 3 0 s 1 i
    rwa [t3] at this
include hH hP in
theorem draw_values (d : engine.sample.Draws) (masks : Bool) : engine.long.lattice.draw P.s d masks ⦃ r =>
    let z := secretsOf P.j fun v => if masks then chain H (bytes d.val) 3 0 v 1 else Engine.small H (bytes d.val) v 0
    let b := if masks then 7440 else 48
    r.1.bits.val = (if masks then 13 else 6) ∧ OpenAre D {P.j} r.1 z.1 b ∧ GapAre r.1 z.1 b ∧ ErrorsAre r.2 P.j z.2 b ⦄ := by
  obtain ⟨len, nodup, mem⟩ := signers_facts D
  have np : P.s.parties.val.length = D.T := by simpa [nats, len] using congrArg List.length hP.parties.1
  have few := hP.parties.2
  have V (s) (hs : s ∈ _) := vector_spec hH d masks (names s hs)
  have nv := n_val
  unfold engine.long.lattice.draw draw_loop
  refine spec_bind (Pₘ := fun x : engine.relations.Values => x.rk.val = []) ?_ fun x hx => ?_
  · unfold engine.relations.Values.Insts.CoreDefaultDefault.default moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
    step*
  let v (s : String) := if masks then chain H (bytes d.val) 3 0 s 1 else Engine.small H (bytes d.val) s 0
  let b := if masks then 7440 else 48
  refine spec_bind (Pₘ := fun x : engine.relations.Values => x.rk.val.length = D.T ∧ ∀ p < D.T,
      if p = P.s.place.val then Short (x.rk.val[p]!).val 16 6 (elem 16 (v "rk")) b else (x.rk.val[p]!).val = []) ?_ fun x hx => ?_
  · refine push_loop (fun x : engine.relations.Values => x.rk.val) (fun p (y : alloc.vec.Vec I64) =>
      if p = P.s.place.val then Short y.val 16 6 (elem 16 (v "rk")) b else y.val = []) (fun _ => True) _ _ _ x (by simp) trivial ?_ ?_
    · intro i it it' t _ hi e _ l
      simp only [hx, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi l
      simp only [draw_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lengths_eq]
      split
      · step as ⟨n, hn⟩
        refine spec_bind (V "rk" (by simp) n (a := 16) (k := 6) (by simp [Stride]) (by simp [hn]) (by simp [hn])) fun s hs =>
          spec_bind (push_val _ _ (by simp at l; omega)) fun w hw => (spec_ok _).2 ⟨_, s, rfl, hw, ?_⟩
        rw [if_pos (by scalar_tac)]; exact hs
      · unfold moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
        step as ⟨s, hs⟩
        refine spec_bind (push_val _ _ (by simp at l; omega)) fun w hw => (spec_ok _).2 ⟨_, s, rfl, hw, ?_⟩
        rw [if_neg (by scalar_tac)]; simp [hs]
    · intro it it' t l e _ h1 h2 h3
      simp only [hx, alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.nil_append, np] at h1 h2 h3
      simp only [draw_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1, h2]; rfl, fun p hp => by simpa [h1] using h3 p hp⟩
  have one (s) (hs : s ∈ _) := V s hs ring.N (a := 1) (k := 1) (.inl rfl) nv (by rw [nv]; decide)
  refine spec_bind (one "sk" (by simp)) fun sk hsk => spec_bind (one "uk" (by simp)) fun uk huk =>
    spec_bind (one "ck" (by simp)) fun ck hck => ?_
  simp only [low_base.1, low_base.2, bind_tc_ok, lengths_eq]
  refine spec_bind (V "cn" (by simp) _ (a := 128) (k := 42) (by simp [Stride]) rfl (by decide)) fun cn hcn => ?_
  refine spec_bind (Pₘ := fun w : U32 => w.val = if masks then 13 else 6) ?_ fun bits hb => ?_
  · cases masks
    · simp [SMALL_BITS]
    · unfold MASK_BITS engine.params.RESPONSE_BITS; simp only [if_true]; step*
  have nom : Nominal bits b := by
    clear * - hb; cases masks
    · exact ⟨by rw [hb]; show 48 ≤ 2 ^ 7; norm_num, .inl hb⟩
    · exact ⟨by rw [hb]; show 7440 ≤ 2 ^ 14; norm_num, .inr ⟨hb.ge, hb.le.trans (by norm_num)⟩⟩
  step as ⟨n2, h2⟩
  refine spec_bind (V "e2" (by simp) n2 (a := 16) (k := 6) (by simp [Stride]) (by simp [h2]) (by simp [h2])) fun e2 he2 => ?_
  step as ⟨n3, h3⟩
  refine spec_bind (V "e3" (by simp) n3 (a := 16) (k := 32) (by simp [Stride]) (by simp [h3]) (by simp [h3])) fun e3 he3 => ?_
  step as ⟨n4, h4⟩
  refine spec_bind (V "e4" (by simp) n4 (a := 1) (k := 1) (by simp [Stride]) (by simp [h4]) (by simp [h4])) fun e4 he4 => ?_
  step as ⟨n5, h5⟩
  refine spec_bind (V "e5" (by simp) n5 (a := 128) (k := 42) (by simp [Stride]) (by simp [h5]) (by simp [h5])) fun e5 he5 => ?_
  have s1 {l s} (h : Short l 1 1 (elem 1 (v s)) b) : Short l 1 1 (fun _ => elem 1 (v s) 0) b :=
    h.eq (.inl rfl) fun k hk => congrArg _ (Nat.lt_one_iff.1 hk)
  refine (spec_ok _).2 ⟨hb, ⟨nom, ?_, ((s1 (s := "ck") hck).eq (.inl rfl) fun _ _ => by simp only [secretsOf, v])⟩, ⟨nom, ((s1 (s := "sk") hsk).eq (.inl rfl) fun _ _ => by simp only [secretsOf, v]), ((s1 (s := "uk") huk).eq (.inl rfl) fun _ _ => by simp only [secretsOf, v]), hcn.eq (by simp [Stride]) fun k hk => by simp [nth, hk, secretsOf, v]⟩,
    he2.eq (by simp [Stride]) fun k hk => by simp [nth, hk, secretsOf, v], he3.eq (by simp [Stride]) fun k hk => by simp [nth, hk, secretsOf, v],
    ((s1 (s := "e4") he4).eq (.inl rfl) fun _ _ => by simp only [secretsOf, v]), he5.eq (by simp [Stride]) fun k hk => by simp [nth, hk, secretsOf, v], fun i k ne => by simp [secretsOf, ne]⟩
  refine List.forall₂_iff_get.2 ⟨hx.1.trans len.symm, fun p h1 h2 => ?_⟩
  have := hx.2 p (len ▸ h2)
  rw [getElem!_pos _ p h1] at this
  have pl := List.getElem?_eq_some_iff.1 hP.place
  have iff : (signers D)[p] = P.j ↔ p = P.s.place.val := by rw [← pl.2]; exact nodup.getElem_inj_iff
  simp only [List.get_eq_getElem, mem_singleton, iff]
  split at this
  · rename_i c; rw [if_pos c]; exact this.eq (by simp [Stride]) fun k hk => by simp [nth, hk, secretsOf, v, iff.2 c]
  · rename_i c; rw [if_neg c]; exact ⟨this, fun e => by simp [secretsOf, mt iff.1 c]⟩
theorem claims_of_spec {links : Slice _} {o cm} {y z u : ℕ → O}
    (hl : links.val.length = 3 ∧ ∀ i < 3, Holds links.val[i]! (modOf (4 * i)) 128 4 fun c => y (4 * i + c))
    (ho : Holds o .Q1 128 24 z) (hc : Holds cm .Q1 128 42 u) : claims_of links o cm ⦃ r => r.val.length = 36 ∧
      ∀ c < 36, Holds r.val[c]! (modOf c) 128 1 fun _ => u (6 + c) + if c < 12 then y c else z (c - 12) ⦄ := by
  have st : Stride 128 := by simp [Stride]
  have bv := base_val
  unfold claims_of claims_of_loop
  simp only [counts.2.2.1, bind_tc_ok]
  refine push_loop (fun s : alloc.vec.Vec _ => s.val) (fun c r => Holds r (modOf c) 128 1 fun _ => u (6 + c) + if c < 12 then y c else z (c - 12))
    (fun _ => True) _ _ _ _ (by decide) trivial ?_ ?_
  · intro c it it' t _ hi e _ l
    have hi : c.val < 36 := hi
    have wq : Within (modOf c) .Q1 := by unfold modOf Within; split_ifs <;> decide
    simp only [claims_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, claim_modulus_spec c hi, counts.2.2.2.1, counts.2.1]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (holds_slice st hc wq i2 _ (s := 6 + c) (t := 1) (by rw [h2, bv, h1]) bv (by omega) (by decide)) fun a ha => ?_
    refine spec_bind (Pₘ := fun r => Holds r (modOf c) 128 1 fun _ => u (6 + c) + if c.val < 12 then y c else z (c - 12)) ?_
      fun r hr => spec_bind (push_val _ _ (by simp at l; omega)) fun w hw => (spec_ok _).2 ⟨_, r, rfl, hw, hr⟩
    rw [ha.res.modulus]
    split
    · have lt : c.val < 12 := by scalar_tac
      unfold engine.params.LINKS_EACH
      step as ⟨i4, h4⟩; step as ⟨r, hr⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
      have := hl.2 i4 (by omega)
      rw [getElem!_pos _ _ (by omega), ← hr, show modOf (4 * i4.val) = modOf c by unfold modOf; split_ifs <;> first | rfl | omega] at this
      refine spec_bind (holds_slice st this (within_refl _) i6 _ (s := i5) (t := 1) (by rw [h6, bv]) bv (by omega) (by decide)) fun b hb =>
        spec_mono (holds_add st ha hb (within_refl _)) fun _ e => e.eq st fun k hk => ?_
      rw [if_pos lt, Nat.lt_one_iff.1 hk]; congr 2; omega
    · have lt : ¬ c.val < 12 := by scalar_tac
      step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
      refine spec_bind (holds_slice st ho wq i6 _ (s := i5) (t := 1) (by rw [h6, bv]) bv (by omega) (by decide)) fun b hb =>
        spec_mono (holds_add st ha hb (within_refl _)) fun _ e => e.eq st fun k hk => ?_
      rw [if_neg lt, Nat.lt_one_iff.1 hk, h5]; rfl
  · intro it it' t l e _ h1 h2 h3
    simp only [claims_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h1] using h2, fun c hc => by simpa [h1] using h3 c hc⟩
variable {L : channel.Landed} {l : Landed} (h : LandedIs L l) (hT : l.parties.signers.length = D.T)
include h in
theorem read_claims_spec (hW : Wire.Wide) (a : Usize) (fit : ∀ c < 36, a.val + c < l.fields.length ∧ Fits (forms (modOf c) 128) (l.common.getD (a + c) [])) :
    read_claims L a ⦃ r => r.val.length = 36 ∧ ∀ c < 36,
      Holds r.val[c]! (modOf c) 128 1 fun _ => elem 128 (residuesIn (modOf c) 128 (l.common.getD (a + c) [])) 0 ⦄ := by
  have few := h.fields.few; have := usize_big
  unfold read_claims read_claims_loop
  simp only [counts.2.2.1, bind_tc_ok]
  refine push_loop (fun s : alloc.vec.Vec _ => s.val) (fun c r => Holds r (modOf c) 128 1 fun _ =>
    elem 128 (residuesIn (modOf c) 128 (l.common.getD (a + c) [])) 0) (fun _ => True) _ _ _ _ (by decide) trivial ?_ ?_
  · intro c it it' t _ hi e _ n
    have hi : c.val < 36 := hi
    have f := fit c hi
    simp only [read_claims_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, claim_modulus_spec c hi]
    step as ⟨i, hi'⟩
    refine spec_bind (Wire.common_spec hW h (by omega)) fun y hy => ?_
    rw [hi'] at hy
    refine spec_bind (holds_read (d := 128) (n := 1) (by simp [Stride]) _ base_val (by rw [base_val]; decide) y (by rw [base_val, hy]; exact f.2))
      fun r hr => spec_bind (push_val _ _ (by simp at n; omega)) fun w hw => (spec_ok _).2 ⟨_, r, rfl, hw, ?_⟩
    rw [base_val, hy] at hr; exact hr.eq (by simp [Stride]) fun k hk => by rw [Nat.lt_one_iff.1 hk]
  · intro it it' t n e _ h1 h2 h3
    simp only [read_claims_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h1] using h2, fun c hc => by simpa [h1] using h3 c hc⟩
include h hT in
theorem read_listed_spec (hW : Wire.Wide) (a : Usize) (hf : l.fields[a.val]? = some (field .listed (forms .Q3 6144)))
    (fit : Fits ((field .listed (forms .Q3 6144)).common l.parties) (l.common.getD a [])) (b : ℕ) : read_listed L a ⦃ r =>
      List.Forall₂ (fun r i => Holds r .Q3 16 6 (nth fun k => linesIn D l a b (.ua i k))) r.val (signers D) ⦄ := by
  obtain ⟨len, nodup, mem⟩ := signers_facts D
  have few := h.fine.1
  unfold read_listed read_listed_loop
  refine spec_bind (senders_spec h hf) fun n hn => ?_
  have hn : n.val = D.T := by simpa [field, Wire.Parties.places, hT] using hn
  refine push_loop (fun s : alloc.vec.Vec _ => s.val) (fun p r => Holds r .Q3 16 6 (elem 16 (residuesIn .Q3 6144 (l.entry a p))))
    (fun _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro p it it' t _ hi e _ k
    simp only [read_listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lengths_eq]
    step as ⟨i, hi'⟩
    have iv : i.val = 6144 := by simp [hi']
    refine spec_bind (Wire.entry_spec hW h hf trivial fit.1 (by simp [field, Wire.Parties.places]; omega)) fun y hy => ?_
    refine spec_bind (holds_read (d := 16) (n := 6) (by simp [Stride]) i iv (by omega) y (by rw [iv, hy]; exact entry_fits hf fit (by omega)))
      fun r hr => spec_bind (push_val _ _ (by simp at k; omega)) fun w hw => (spec_ok _).2 ⟨_, r, rfl, hw, by rwa [iv, hy] at hr⟩
  · intro it it' t k e _ h1 h2 h3
    simp only [read_listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have h1 : t.val = k := h1
    simp only [hn, UScalar.ofNatCore_val_eq, Nat.sub_zero, zero_add] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_iff_get.2 ⟨by rw [h1, h2, len], fun p p1 p2 => ?_⟩⟩
    have := h3 p (len ▸ p2)
    rw [← h1, getElem!_pos _ p p1] at this
    exact this.eq (by simp [Stride]) fun q hq => by simp [nth, hq, linesIn, nodup.idxOf_getElem]
/-- A pass over whole entries of a list, span by span. An entry holds m elements of the list's stride. -/
def passed (η : ℕ → ℕ → ℤ) (f : ℕ → Stream) (i pos m : ℕ) (v : ℕ → O) (c : ℕ) : O :=
  lifted (strideOf i) m (fun t => ∑ r ∈ range 256, η (4 * i + c) r * entryAt (f r) (pos + t)) v
variable {p : engine.long.project.Pass} {f η i inputs pos done d n φ cnt y} (hp : PassAt p f η i inputs pos done d n φ cnt y)
  (k : Usize) (hk : k.val = i ∧ i < 3) {m : ℕ} (hm : spanOf i ∣ 16384 / strideOf i * m)
  (most : done + 16384 / strideOf i * m ≤ 2 ^ 24 ∧ ∀ u, cnt u ≤ done)
include hp hk hm most
omit hk hm most hp in
theorem lifted_add (d n n' : ℕ) (φ : ℕ → ℤ) (v : ℕ → O) :
    lifted d (n + n') φ v = lifted d n φ v + lifted d n' (fun t => φ (16384 / d * n + t)) fun e => v (n + e) := by
  unfold lifted; rw [sum_range_add]; simp only [mul_add, add_assoc]
omit hm most hp in
theorem span_at {β} {g : Usize → Result β} {post} (h : ∀ s : Usize, s.val = spanOf i → g s ⦃ post ⦄) :
    (do let a ← engine.long.project.SPANS; let s ← Array.index_usize a k; g s) ⦃ post ⦄ := by
  have nv := n_val
  unfold engine.long.project.SPANS ring.ESCROW
  step as ⟨x, hx⟩; step as ⟨s, hs⟩
  refine h s ?_
  obtain ⟨rfl, lt⟩ := hk
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  rcases this with c | c | c <;> simp [hs, c, spanOf, nv, hx]
/-- The loop over the spans of an entry. A turn adds span number s, for the inputs that Y tracks. -/
theorem span_turns (body) (b : Usize) (hb : b.val * spanOf i = 16384 / strideOf i * m) (Y : ℕ → ℕ → ℕ → O) (h0 : Y 0 = y)
    (hs : ∀ (s : Usize) it it' q d n φ cnt, s.val < b.val → nextOf it = ok (some s, it') →
      (∀ u, cnt u ≤ done + s * spanOf i) → PassAt q f η i inputs (pos + s * spanOf i) (done + s * spanOf i) d n φ cnt (Y s) →
      body (it, q) ⦃ r => ∃ q' d n φ cnt, r = .cont (it', q') ∧ (∀ u, cnt u ≤ done + (s + 1) * spanOf i) ∧
        PassAt q' f η i inputs (pos + (s + 1) * spanOf i) (done + (s + 1) * spanOf i) d n φ cnt (Y (s + 1)) ⦄)
    (hd : ∀ it it' q, nextOf it = ok (none, it') → body (it, q) = ok (.done q)) :
    loop body (⟨0#usize, b⟩, p) ⦃ p => ∃ d n φ cnt, (∀ u, cnt u ≤ done + 16384 / strideOf i * m) ∧
      PassAt p f η i inputs (pos + 16384 / strideOf i * m) (done + 16384 / strideOf i * m) d n φ cnt (Y b) ⦄ := by
  refine index_loop body (fun s q => ∃ d n φ cnt, (∀ u, cnt u ≤ done + s * spanOf i) ∧
    PassAt q f η i inputs (pos + s * spanOf i) (done + s * spanOf i) d n φ cnt (Y s)) _ _ b p (by simp)
    ⟨d, n, φ, cnt, by simpa using most.2, by simpa [h0] using hp⟩ ?_ fun it it' q e h => ?_
  · rintro s it it' q lt e ⟨d, n, φ, cnt, c, h⟩
    exact spec_mono (hs s it it' q d n φ cnt lt e c h) fun _ ⟨q', d, n, φ, cnt, r, c, h⟩ => ⟨q', r, d, n, φ, cnt, c, h⟩
  · rw [hd it it' q e]; exact (spec_ok _).2 ⟨_, rfl, hb ▸ h⟩
omit hp hm most in
theorem span_facts : Stride (strideOf i) ∧ 0 < spanOf i ∧ 16384 / strideOf i * (spanOf i * strideOf i / 16384) = spanOf i := by
  obtain ⟨-, lt⟩ := hk
  interval_cases i <;> simp [Stride, strideOf, spanOf]
omit hp hm most in
theorem passed_succ (v : ℕ → O) (s : ℕ) : passed η f i pos (spanOf i * strideOf i / 16384 * (s + 1)) v =
    passed η f i pos (spanOf i * strideOf i / 16384 * s) v + fun c => lifted (strideOf i) (spanOf i * strideOf i / 16384)
      (fun t => ∑ r ∈ range 256, η (4 * i + c) r * entryAt (f r) (pos + s * spanOf i + t))
      fun e => v (spanOf i * strideOf i / 16384 * s + e) := by
  funext c
  simp only [passed, mul_add_one, lifted_add, Pi.add_apply, ← mul_assoc, (span_facts k hk).2.2, add_assoc, mul_comm (spanOf i) s]
theorem pass_integers_spec (h1 : 0 < inputs) {x : Slice I64} {v b} (hx : Short x.val (strideOf i) m v b) :
    pass_integers p k x ⦃ p => ∃ d n φ cnt, (∀ u, cnt u ≤ done + 16384 / strideOf i * m) ∧
      PassAt p f η i inputs (pos + 16384 / strideOf i * m) (done + 16384 / strideOf i * m) d n φ cnt
        (Function.update y 0 (y 0 + passed η f i pos m v)) ⦄ := by
  obtain ⟨st, sp, se⟩ := span_facts k hk
  have big := usize_big
  obtain ⟨b, hb⟩ := hm
  have em : spanOf i * strideOf i / 16384 * b = m := Nat.eq_of_mul_eq_mul_left st.pos (by rw [← mul_assoc, se, hb])
  have len : x.val.length = 16384 / strideOf i * m := hx.ints.1
  unfold pass_integers pass_integers_loop
  refine span_at k hk fun w hw => ?_
  step as ⟨c, hc⟩
  have hc : c.val = b := by rw [hc, hw]; simp only [Slice.len_val, Slice.length]; rw [len, hb, Nat.mul_div_cancel_left _ sp]
  refine spec_mono (span_turns hp k hk ⟨b, hb⟩ most _ c (by rw [hc, hb, mul_comm])
    (fun s => Function.update y 0 (y 0 + passed η f i pos (spanOf i * strideOf i / 16384 * s) v)) ?_ ?_ ?_) fun r hr => by rwa [hc, em] at hr
  · have z (v) : passed η f i pos 0 v = 0 := funext fun _ => by simp [passed, lifted]
    simp [z]
  · intro s it it' q d n φ cnt lt e c h
    have le : (s.val + 1) * spanOf i ≤ 16384 / strideOf i * m := by rw [hb, mul_comm (spanOf i)]; exact Nat.mul_le_mul_right _ (by omega)
    have lm : spanOf i * strideOf i / 16384 * s + spanOf i * strideOf i / 16384 ≤ m := by
      rw [← em, ← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    rw [add_one_mul] at le
    simp only [pass_integers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (pass_next h (by omega)) fun q1 h1 => span_at k hk fun w hw => ?_
    step as ⟨a, ha⟩
    have ea : a.val = 16384 / strideOf i * (spanOf i * strideOf i / 16384 * s) := by rw [ha, hw, ← mul_assoc, se]
    refine spec_bind (pass_add_integers h1 0#usize ‹_› x hx a ⟨ea, lm⟩ (by have c0 := c 0; have m1 := most.1; rw [se]; show cnt 0 + spanOf i ≤ _; clear * - le c0 m1; omega))
      fun q2 h2 => (spec_ok _).2 ⟨q2, _, _, _, _, rfl, fun u => ?_, by simpa [passed_succ k hk, add_one_mul, add_assoc, Pi.add_def] using h2⟩
    have := c u; have := c 0
    rw [se, add_one_mul, Function.update_apply]; split <;> simp <;> omega
  · intro it it' q e
    simp only [pass_integers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
theorem pass_residues_spec (h1 : 0 < inputs) {x m' v} (hx : Holds x m' (strideOf i) m v) (hw : Within (modOf (4 * i)) m') :
    pass_residues p k x ⦃ p => ∃ d n φ cnt, (∀ u, cnt u ≤ done + 16384 / strideOf i * m) ∧
      PassAt p f η i inputs (pos + 16384 / strideOf i * m) (done + 16384 / strideOf i * m) d n φ cnt
        (Function.update y 0 (y 0 + passed η f i pos m v)) ⦄ := by
  obtain ⟨st, sp, se⟩ := span_facts k hk
  have big := usize_big
  obtain ⟨b, hb⟩ := hm
  have em : spanOf i * strideOf i / 16384 * b = m := Nat.eq_of_mul_eq_mul_left st.pos (by rw [← mul_assoc, se, hb])
  have len : x.len.val = 16384 / strideOf i * m := hx.res.len
  unfold pass_residues pass_residues_loop
  refine span_at k hk fun w hw => ?_
  step as ⟨c, hc⟩
  have hc : c.val = b := by rw [hc, hw]; skip; rw [len, hb, Nat.mul_div_cancel_left _ sp]
  refine spec_mono (span_turns hp k hk ⟨b, hb⟩ most _ c (by rw [hc, hb, mul_comm])
    (fun s => Function.update y 0 (y 0 + passed η f i pos (spanOf i * strideOf i / 16384 * s) v)) ?_ ?_ ?_) fun r hr => by rwa [hc, em] at hr
  · have z (v) : passed η f i pos 0 v = 0 := funext fun _ => by simp [passed, lifted]
    simp [z]
  · intro s it it' q d n φ cnt lt e c h
    have le : (s.val + 1) * spanOf i ≤ 16384 / strideOf i * m := by rw [hb, mul_comm (spanOf i)]; exact Nat.mul_le_mul_right _ (by omega)
    have lm : spanOf i * strideOf i / 16384 * s + spanOf i * strideOf i / 16384 ≤ m := by
      rw [← em, ← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    rw [add_one_mul] at le
    simp only [pass_residues_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (pass_next h (by omega)) fun q1 h1 => span_at k hk fun w hw => ?_
    step as ⟨a, ha⟩
    have ea : a.val = 16384 / strideOf i * (spanOf i * strideOf i / 16384 * s) := by rw [ha, hw, ← mul_assoc, se]
    refine spec_bind (pass_add h1 0#usize ‹_› hx ‹Within _ _› a ⟨ea, lm, by omega⟩ (by have c0 := c 0; have m1 := most.1; rw [se]; show cnt 0 + spanOf i ≤ _; clear * - le c0 m1; omega))
      fun q2 h2 => (spec_ok _).2 ⟨q2, _, _, _, _, rfl, fun u => ?_, by simpa [passed_succ k hk, add_one_mul, add_assoc, Pi.add_def] using h2⟩
    have := c u; have := c 0
    rw [se, add_one_mul, Function.update_apply]; split <;> simp <;> omega
  · intro it it' q e
    simp only [pass_residues_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
theorem pass_both_spec (h2 : inputs = 2) {x : Slice I64} {v b} (hx : Short x.val (strideOf i) m v b) {z m' w}
    (hz : Holds z m' (strideOf i) m w) (hw : Within (modOf (4 * i)) m') :
    pass_both p k x z ⦃ p => ∃ d n φ cnt, (∀ u, cnt u ≤ done + 16384 / strideOf i * m) ∧
      PassAt p f η i inputs (pos + 16384 / strideOf i * m) (done + 16384 / strideOf i * m) d n φ cnt
        (Function.update (Function.update y 0 (y 0 + passed η f i pos m v)) 1 (y 1 + passed η f i pos m w)) ⦄ := by
  obtain ⟨st, sp, se⟩ := span_facts k hk
  have big := usize_big
  obtain ⟨b, hb⟩ := hm
  have em : spanOf i * strideOf i / 16384 * b = m := Nat.eq_of_mul_eq_mul_left st.pos (by rw [← mul_assoc, se, hb])
  have len : x.val.length = 16384 / strideOf i * m := hx.ints.1
  unfold pass_both pass_both_loop
  refine span_at k hk fun w' hw' => ?_
  step as ⟨c, hc⟩
  have hc : c.val = b := by rw [hc, hw']; simp only [Slice.len_val, Slice.length]; rw [len, hb, Nat.mul_div_cancel_left _ sp]
  refine spec_mono (span_turns hp k hk ⟨b, hb⟩ most _ c (by rw [hc, hb, mul_comm])
    (fun s => Function.update (Function.update y 0 (y 0 + passed η f i pos (spanOf i * strideOf i / 16384 * s) v)) 1
      (y 1 + passed η f i pos (spanOf i * strideOf i / 16384 * s) w)) ?_ ?_ ?_) fun r hr => by rwa [hc, em] at hr
  · have z (v) : passed η f i pos 0 v = 0 := funext fun _ => by simp [passed, lifted]
    simp [z]
  · intro s it it' q d n φ cnt lt e c h
    have le : (s.val + 1) * spanOf i ≤ 16384 / strideOf i * m := by rw [hb, mul_comm (spanOf i)]; exact Nat.mul_le_mul_right _ (by omega)
    have lm : spanOf i * strideOf i / 16384 * s + spanOf i * strideOf i / 16384 ≤ m := by
      rw [← em, ← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    rw [add_one_mul] at le
    simp only [pass_both_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (pass_next h (by omega)) fun q1 h1 => span_at k hk fun w' hw' => ?_
    step as ⟨a, ha⟩
    have ea : a.val = 16384 / strideOf i * (spanOf i * strideOf i / 16384 * s) := by rw [ha, hw', ← mul_assoc, se]
    refine spec_bind (pass_add_integers h1 0#usize (by simp [h2]) x hx a ⟨ea, lm⟩ (by have c0 := c 0; have m1 := most.1; rw [se]; show cnt 0 + spanOf i ≤ _; clear * - le c0 m1; omega))
      fun q2 g2 => span_at k hk fun w'' hw'' => ?_
    step as ⟨a', ha'⟩
    have ea' : a'.val = 16384 / strideOf i * (spanOf i * strideOf i / 16384 * s) := by rw [ha', hw'', ← mul_assoc, se]
    refine spec_bind (pass_add g2 1#usize (by simp [h2]) hz hw a' ⟨ea', lm, by omega⟩ (by have := c 1; rw [se]; simp; omega))
      fun q3 g3 => (spec_ok _).2 ⟨q3, _, _, _, _, rfl, fun u => ?_, by
        convert g3 using 1
        · rw [add_one_mul, add_assoc]
        · rw [add_one_mul, add_assoc]
        · funext u; simp only [Function.update_apply, passed_succ k hk, UScalar.ofNatCore_val_eq]
          split_ifs <;> simp_all [add_assoc, Pi.add_def]⟩
    have := c u; have := c 0; have := c 1
    have e1 : (1#usize : Usize).val = 1 := rfl
    have e0 : (0#usize : Usize).val = 0 := rfl
    simp only [se, add_one_mul, Function.update_apply, e0, e1, one_ne_zero, if_false]; split_ifs <;> omega
  · intro it it' q e
    simp only [pass_both_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
end Refine.MoulinBlock.Engine
