import Refine.MoulinBlock.Proof.Engine.Codes
import Refine.MoulinUnaided.Proof.Engine.Relations
import Refine.MoulinUnaided.Proof.Engine.Sample
import Refine.MoulinUnaided.Proof.Engine.Reply
import Refine.MoulinUnaided.Proof.Engine.Challenge
import Refine.MoulinUnaided.Proof.Bytes
/-! # src/engine/relations.rs, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (GapAre openPart gapPart split_spec packed_spec unpack_spec nth_congr strand_nil holds_zero
  key_terms_spec own_terms_spec cut_form_spec cut_spec uncut_spec)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.relations
variable (D : Scene G) (S : Finset (Party G))
/-- rk at the signers S, empty at the others, and ck. -/
structure OpenAre (x : Values) (w : Part G → O) (b : ℕ) : Prop where
  nominal : Nominal x.bits b
  rk : List.Forall₂ (fun (v : alloc.vec.Vec I64) i => if i ∈ S then Short v.val 16 6 (nth fun e => w (.rk i e)) b
    else v.val = [] ∧ ∀ e, w (.rk i e) = 0) x.rk.val (signers D)
  ck : Short x.ck.val 1 1 (fun _ => w .ck) b
/-- The fields of the upload but the ciphertexts, with Ua at the signers S alone. -/
structure FieldsAre (f : engine.relations.Fields) (B : Field G → O) : Prop where
  ua : List.Forall₂ (fun r i => if i ∈ S then Holds r .Q3 16 6 (nth fun e => B (.line (.ua i e))) else Residues r .Q3 0 0)
    f.ua.val (signers D)
  (ka : Holds f.ka .Q2 1 1 fun _ => B (.ka 0)) (kb : Holds f.kb .Q2 1 1 fun _ => B (.kb 0))
  (ub : Holds f.ub .Q3 16 32 (nth fun g => B (.line (.ub g)))) (ca : Holds f.ca .Q3 1 1 fun _ => B (.line .ca))
  (cb : Holds f.cb .Q3 128 42 (nth fun g => B (.line (.cb g)))) (cm : Holds f.cm .Q1 128 42 (nth fun g => B (.cm g)))
/-- The map of each field of the upload. -/
def mapOf (w : Part G → O) : Field G → O
  | .line l => D.plain w l | .ka r => D.s.ka r * w .sk | .kb r => Γ • w .sk - D.s.ka r * w .uk | .cm g => D.hide w g | _ => 0
variable {D S} [X : Ext] {P : Signer G} {c : crs.Crs} {x : Values} {w : Part G → O} {b : ℕ} {B : Field G → O}
theorem fields_times {f ch γ} (h : ChIs ch γ) (hf : FieldsAre D D.t.old f B) (few : D.T ≤ 128) :
    Fields.times f ch ⦃ r => FieldsAre D D.t.old r fun y => γ * B y ⦄ := by
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have he : ring.ESCROW.val = 1024 := by simp [ring.ESCROW]
  have hn := n_val
  have := usize_big
  unfold Fields.times Fields.times_loop
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have ua := forall₂_iff.1 (hL ▸ hf.ua)
  have old (j) : L j ∈ D.t.old := (mem_sort (· ≤ ·)).1 (show L j ∈ signers D from hL ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
  have mul {n} (v : Fin n → O) (j) (hj : j < n) : γ * nth v j = nth (fun e => γ * v e) j := by simp [nth, hj]
  refine spec_bind (push_loop (fun r i => if i ∈ D.t.old then Holds r .Q3 16 6 (nth fun e => γ * B (.line (.ua i e))) else Residues r .Q3 0 0)
    (fun p : alloc.vec.Vec _ => p.val) L _ (by simpa using ua.1) rfl (fun j it it' s lt e len => ?_) fun it it' s e => ?_) fun u hu => ?_
  · simp only [Fields.times_loop.body, e, bind_tc_ok]
    refine spec_bind (ua.vec_index lt) fun v hv => ?_
    rw [if_pos (old _)] at hv
    refine spec_bind (times_residues_spec h (.inr (.inl rfl)) hv (by norm_num) _ he) fun z hz => ?_
    exact spec_bind (alloc.vec.Vec.push_spec s z (by have := f.ua.property; have := ua.1; omega)) fun s' hs' =>
      (spec_ok _).2 ⟨s', z, rfl, hs', by rw [if_pos (old _)]; exact hz.eq (.inr (.inl rfl)) (mul _)⟩
  · simp only [Fields.times_loop.body, e, bind_tc_ok]; rfl
  refine spec_bind (times_residues_spec h (.inl rfl) hf.ka (by norm_num) _ hn) fun ka hka => ?_
  refine spec_bind (times_residues_spec h (.inl rfl) hf.kb (by norm_num) _ hn) fun kb hkb => ?_
  refine spec_bind (times_residues_spec h (.inr (.inl rfl)) hf.ub (by norm_num) _ he) fun ub hub => ?_
  refine spec_bind (times_residues_spec h (.inl rfl) hf.ca (by norm_num) _ hn) fun ca hca => ?_
  refine spec_bind (times_residues_spec h (.inr (.inr rfl)) hf.cb (by norm_num) _ hb) fun cb hcb => ?_
  refine spec_bind (times_residues_spec h (.inr (.inr rfl)) hf.cm (by norm_num) _ hb) fun cm hcm => ?_
  exact (spec_ok _).2 ⟨hL ▸ forall₂_iff.2 hu, hka, hkb, hub.eq (.inr (.inl rfl)) (mul _), hca, hcb.eq (.inr (.inr rfl)) (mul _),
    hcm.eq (.inr (.inr rfl)) (mul _)⟩
theorem FieldsAre.eq {f B'} (h : FieldsAre D S f B) (ua : ∀ i e, B (.line (.ua i e)) = B' (.line (.ua i e)))
    (ka : B (.ka 0) = B' (.ka 0)) (kb : B (.kb 0) = B' (.kb 0)) (ub : ∀ g, B (.line (.ub g)) = B' (.line (.ub g)))
    (ca : B (.line .ca) = B' (.line .ca)) (cb : ∀ g, B (.line (.cb g)) = B' (.line (.cb g))) (cm : ∀ g, B (.cm g) = B' (.cm g)) :
    FieldsAre D S f B' :=
  ⟨by simpa only [← ua] using h.ua, ka ▸ h.ka, kb ▸ h.kb, nth_congr ub ▸ h.ub, ca ▸ h.ca, nth_congr cb ▸ h.cb, nth_congr cm ▸ h.cm⟩
theorem zero_spec (hx : OpenAre D S x w b) : Fields.zero x ⦃ r => FieldsAre D S r 0 ⦄ := by
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have hn := n_val
  have := usize_big
  unfold Fields.zero Fields.zero_loop
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have rk := forall₂_iff.1 (hL ▸ hx.rk)
  refine spec_bind (push_loop (fun r i => if i ∈ S then Holds r .Q3 16 6 (nth fun e => (0 : Field G → O) (.line (.ua i e))) else Residues r .Q3 0 0)
    (fun p : alloc.vec.Vec _ => p.val) L _ (by simpa using rk.1) rfl (fun j it it' s lt e len => ?_) fun it it' s e => ?_) fun ua hua => ?_
  · simp only [Fields.zero_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (rk.vec_index lt) fun v hv => ?_
    have room : s.val.length < Usize.max := by have := x.rk.property; have := rk.1; omega
    by_cases c : L ⟨j, lt⟩ ∈ S
    · rw [if_pos c] at hv
      refine spec_bind (holds_zero _ (.inr (.inl rfl)) _ (by simpa using hv.ints.1) (by simp [hv.ints.1]) (n := 6)) fun z hz => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s z room) fun s' hs' => (spec_ok _).2 ⟨s', z, rfl, hs', by rw [if_pos c]; exact hz.2⟩
    · rw [if_neg c] at hv
      refine spec_bind (residues_zero _ _ (by simp [hv.1])) fun z hz => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s z room) fun s' hs' => (spec_ok _).2 ⟨s', z, rfl, hs', by
        rw [if_neg c]; simpa [hv.1] using hz⟩
  · simp only [Fields.zero_loop.body, e, bind_tc_ok]; rfl
  simp only [counts.2.2.2.2, bind_tc_ok]
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun ka hka => ?_
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun kb hkb => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (holds_zero _ (.inr (.inl rfl)) _ (by omega) (by omega) (n := 32)) fun ub hub => ?_
  refine spec_bind (holds_zero _ (.inl rfl) _ hn (by omega) (n := 1)) fun ca hca => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (holds_zero _ (.inr (.inr rfl)) _ (by omega) (by omega) (n := 42)) fun cb hcb => ?_
  step as ⟨i5, h5⟩
  refine spec_bind (holds_zero _ (.inr (.inr rfl)) _ (by omega) (by omega) (n := 42)) fun cm hcm => ?_
  exact (spec_ok _).2 ⟨hL ▸ forall₂_iff.2 hua, hka.1, hkb.1, hub.2, hca.1, hcb.2, hcm.2⟩
theorem sub_open_spec {f} (hP : InPlace P D) (hc : CrsIs P D c) (hx : OpenAre D S x w b) (hf : FieldsAre D S f B) :
    Fields.sub_open_terms f P.s c x ⦃ r => FieldsAre D S r (B - mapOf D (openPart w)) ⦄ := by
  have he : ring.ESCROW.val = 1024 := by simp [ring.ESCROW]
  have s16 : Stride 16 := .inr (.inl rfl)
  obtain ⟨L, hL⟩ : ∃ L : Fin (signers D).length → Party G, signers D = List.ofFn L := ⟨_, List.ofFn_get _ |>.symm⟩
  have rk := forall₂_iff.1 (hL ▸ hx.rk)
  have old (j) : L j ∈ D.t.old := (mem_sort (· ≤ ·)).1 (show L j ∈ signers D from hL ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
  have grid {n} (A : Fin n → Fin 6 → O) (v : Fin 6 → O) (i : Fin n) :
      ∑ e ∈ range 6, nth (nth A ((6 * i + e) / 6)) ((6 * i + e) % 6) * nth v e = ∑ e, A i e * v e := by
    rw [sum_range]
    refine sum_congr rfl fun e _ => ?_
    rw [show (6 * i.val + e.val) / 6 = i by omega, show (6 * i.val + e.val) % 6 = e by omega]; simp [nth]
  have inside {n} (A : Fin n → Fin 6 → O) (h : ∀ i e, In 16 (A i e)) (k) (hk : k < n * 6) : In 16 (nth (nth A (k / 6)) (k % 6)) := by
    rw [nth, dif_pos (by omega), nth, dif_pos (by omega)]; exact h _ _
  let term (g : Fin 32) (j : ℕ) : O := if h : j < (signers D).length then ∑ e, D.s.W (L ⟨j, h⟩) g e * w (.rk (L ⟨j, h⟩) e) else 0
  unfold Fields.sub_open_terms Fields.sub_open_terms_loop
  refine spec_bind (Pₘ := fun r => r.2 = c ∧ FieldsAre D S r.1 fun y => match y with
    | .line (.ua i e) => (B - mapOf D (openPart w)) (.line (.ua i e))
    | .line (.ub g) => (B - mapOf D (openPart w)) (.line (.ub g))
    | y => B y) ?_ ?_
  · refine index_loop _ (fun j (s : engine.relations.Fields) => s.ka = f.ka ∧ s.kb = f.kb ∧ s.ca = f.ca ∧ s.cb = f.cb ∧ s.cm = f.cm ∧
      Upto (fun r (i : Fin _) => if L i ∈ S then Holds r .Q3 16 6 (nth fun e => B (.line (.ua (L i) e)) -
        if i.val < j then ∑ k, D.s.Ae e k * w (.rk (L i) k) else 0) else Residues r .Q3 0 0) (signers D).length s.ua.val id ∧
      Holds s.ub .Q3 16 32 (nth fun g => B (.line (.ub g)) - ∑ i ∈ range j, term g i)) _ _ _ _ (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, by simpa [Upto] using forall₂_iff.1 (hL ▸ hf.ua), by simpa using hf.ub⟩ ?_ ?_
    · rintro j it it' s lt e ⟨e1, e2, e3, e4, e5, ua, ub⟩
      replace lt : j.val < (signers D).length := by simpa [rk.1] using lt
      simp only [Fields.sub_open_terms_loop.body, e, bind_tc_ok, secret_deref]
      refine spec_bind (rk.vec_index lt) fun v hv => ?_
      have step_ua (i : Fin (signers D).length) (ne : i.val ≠ j.val) : (i.val < j.val + 1) = (i.val < j.val) := propext (by omega)
      by_cases m : L ⟨j, lt⟩ ∈ S
      · rw [if_pos m] at hv
        have full : v.val ≠ [] := fun h => by have := hv.ints.1; simp [h] at this
        rw [show alloc.vec.Vec.is_empty Global v = ok false by simp [alloc.vec.Vec.is_empty, full]]
        simp only [bind_tc_ok, Bool.false_eq_true, if_false]
        refine spec_bind (rk.vec_index lt) fun v hv => ?_
        rw [if_pos m] at hv
        refine spec_bind (factor_of (.inr ⟨rfl, rfl⟩) (l := v.deref) (by simpa using hv) _ he _ hx.nominal) fun k hk => ?_
        have at' := alloc.vec.Vec.index_mut_usize_spec s.ua j (by simpa [ua.1] using lt)
        rw [← alloc.vec.Vec.index_mut_slice_index] at at'
        refine spec_bind at' ?_
        rintro ⟨r, back⟩ ⟨hr, hback⟩
        have hr' := ua.at lt
        rw [id, if_pos m] at hr'
        refine spec_bind (holds_times (rows := 6) (.inr ⟨rfl, rfl⟩) ⟨hc.ae, inside _ hc.inside.1⟩ hk (by norm_num)) fun r1 h1 => ?_
        refine spec_bind (holds_sub s16 (r := r) (by simpa [hr] using hr') h1 (within_refl _)) fun r2 h2 => ?_
        have plen : P.s.parties.val.length = (signers D).length := by simpa [nats] using congrArg List.length hP.parties.1
        step as ⟨a, ha⟩
        have pt : a.val = G.point (L ⟨j, lt⟩) := by
          have := congrArg (·[j.val]?) hP.parties.1
          simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (plen ▸ lt), List.getElem?_eq_getElem lt, Option.map_some,
            Option.some.injEq] at this
          rw [ha, this]; congr 1; exact (List.getElem_of_eq hL _).trans (List.getElem_ofFn ..)
        refine spec_bind (hc.escrow _ (old _) a pt) fun r3 h3 => ?_
        refine spec_bind (holds_times (rows := 32) (.inr ⟨rfl, rfl⟩) ⟨h3, inside _ (hc.inside.2 _)⟩ hk (by norm_num)) fun r4 h4 => ?_
        refine spec_bind (holds_sub s16 ub h4 (within_refl _)) fun r5 h5 => (spec_ok _).2 ⟨_, rfl, e1, e2, e3, e4, e5, ?_, ?_⟩
        · refine ⟨by simp [hback, ua.1], fun i _ => ?_⟩
          rw [show (back r2).val = s.ua.val.set j r2 by simp [hback], At.get_set]
          split
          · rename_i c
            obtain rfl : i = ⟨j, lt⟩ := Fin.ext c.1.symm
            rw [id, if_pos m]
            refine h2.eq s16 fun e he => ?_
            rw [grid D.s.Ae _ ⟨e, he⟩]; simp [nth, he]
          · rename_i c
            simp only [id, step_ua i (by have := ua.1; have := i.isLt; omega)]; exact ua.2 i i.isLt
        · refine h5.eq s16 fun g hg => ?_
          rw [grid (D.s.W _) _ ⟨g, hg⟩]; simp [nth, hg, sum_range_succ, term, lt, sub_sub]
      · rw [if_neg m] at hv
        rw [show alloc.vec.Vec.is_empty Global v = ok true by simp [alloc.vec.Vec.is_empty, hv.1]]
        simp only [bind_tc_ok, if_true]
        refine (spec_ok _).2 ⟨_, rfl, e1, e2, e3, e4, e5, ⟨ua.1, fun i _ => ?_⟩, ub.eq s16 fun g hg => ?_⟩
        · by_cases c : i.val = j.val
          · obtain rfl : i = ⟨j, lt⟩ := Fin.ext c
            have := ua.2 ⟨j, lt⟩ lt
            simp only [id, if_neg m] at this ⊢; exact this
          · simp only [id, step_ua i c]; exact ua.2 i i.isLt
        · simp [nth, hg, sum_range_succ, term, lt, hv.2]
    · rintro it it' s e ⟨e1, e2, e3, e4, e5, ua, ub⟩
      simp only [Fields.sub_open_terms_loop.body, e, bind_tc_ok]
      have len : (alloc.vec.Vec.len x.rk).val = (signers D).length := by simpa using rk.1
      rw [len] at ua ub
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, e1 ▸ hf.ka, e2 ▸ hf.kb, ub.eq s16 fun g hg => ?_, e3 ▸ hf.ca, e4 ▸ hf.cb, e5 ▸ hf.cm⟩
      · rw [hL]
        exact forall₂_iff.2 ⟨ua.1, fun i hi => by simpa [mapOf, openPart, Scene.plain] using ua.2 i hi⟩
      · have all : ∑ i ∈ range (signers D).length, term ⟨g, hg⟩ i = ∑ j ∈ D.t.old, ∑ e, D.s.W j ⟨g, hg⟩ e * w (.rk j e) := by
          rw [sum_range, ← Finset.sum_map_toList D.t.old, ← (sort_perm_toList D.t.old (· ≤ ·)).map _ |>.sum_eq,
            show D.t.old.sort (· ≤ ·) = List.ofFn L from hL, List.map_ofFn, List.sum_ofFn]
          exact sum_congr rfl fun i _ => by simp [term]
        simp [nth, hg, all, mapOf, openPart, Scene.plain, strand_nil]
  rintro ⟨s, _⟩ ⟨rfl, hs⟩
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one hx.ck _ hx.nominal) fun k hk => spec_bind (times_one (.one hc.ca) hk) fun r hr => ?_
  refine spec_bind (holds_sub (.inl rfl) hs.ca hr (within_refl _)) fun ca hca => spec_bind (times_one (.one hc.cb) hk) fun r2 h2 => ?_
  refine spec_bind (low_spec h2) fun r3 h3 => spec_bind (holds_sub (.inr (.inr rfl)) hs.cb h3 (within_refl _)) fun cb hcb => ?_
  refine spec_bind (times_one (.one hc.cm) hk) fun r5 h5 => spec_bind (low_spec h5) fun r6 h6 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hs.cm h6 (within_refl _)) fun cm hcm => (spec_ok _).2 ?_
  refine ⟨hs.ua, by simpa [mapOf, openPart] using hs.ka, by simpa [mapOf, openPart] using hs.kb, hs.ub, hca,
    hcb.eq (.inr (.inr rfl)) fun g hg => ?_, hcm.eq (.inr (.inr rfl)) fun g hg => ?_⟩ <;>
    simp [nth, hg, mapOf, openPart, Scene.plain, Scene.hide]
theorem sub_gap_spec {f} (hc : CrsIs P D c) (hx : GapAre x w b) (hf : FieldsAre D S f B) :
    Fields.sub_gap_terms f c x ⦃ r => FieldsAre D S r (B - mapOf D (gapPart w)) ⦄ := by
  have hn := n_val
  have := usize_big
  let pack (g : ℕ) : O := strand 16 (g % 16) (if g < 16 then w .sk else w .uk)
  have sk := hx.sk; have uk := hx.uk
  unfold Fields.sub_gap_terms Fields.sub_gap_terms_loop
  step as ⟨k, hk⟩
  refine spec_bind (zeros_spec k) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.1 = x ∧ Ints r.2.val (16384 / 16 * 32) (coefs 16 pack)) ?_ ?_
  · refine index_loop _ (fun j (p : alloc.vec.Vec I64) => p.val.length = 32768 ∧ ∀ i < j, (p.val[i]!).val = coefs 16 pack i ∧
      (p.val[16384 + i]!).val = coefs 16 pack (16384 + i)) _ _ _ _ (by simp) ⟨by rw [hz.1, hk, hn], by simp⟩ ?_ ?_
    · rintro i it it' p hi e ⟨len, h⟩
      rw [hn] at hi
      simp only [Fields.sub_gap_terms_loop.body, e, bind_tc_ok, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      have l1 := sk.ints.1; have l2 := uk.ints.1
      refine spec_bind (packed_spec i hi) fun a ha => ?_
      step as ⟨u, hu⟩
      refine put_spec' p i (by omega) fun _ back _ hback => ?_
      show (engine.relations.packed i >>= _) ⦃ _ ⦄
      refine spec_bind (packed_spec i hi) fun a' ha' => ?_
      step as ⟨v, hv⟩
      step as ⟨j, hj⟩
      refine put_spec' (back u) j (by rw [hback]; simp; omega) fun _ back' _ hback' => (spec_ok _).2 ⟨_, rfl, by simp [hback, hback', len], fun m hm => ?_⟩
      have eu : u.val = coefs 16 pack i := by
        rw [hu, ← getElem!_pos x.sk.val a.val (by omega), sk.ints.2 _ (by omega), coefs_one _ (by omega), coefs, ha]
        simp only [pack, if_pos (show i.val / (16384 / 16) < 16 by omega)]
        rw [co_strand (by norm_num), if_pos ⟨by omega, by omega⟩]; congr 1; omega
      have ev : v.val = coefs 16 pack (16384 + i) := by
        rw [hv, ← getElem!_pos x.uk.val a'.val (by omega), uk.ints.2 _ (by omega), coefs_one _ (by omega), coefs, ha']
        simp only [pack, if_neg (show ¬ (16384 + i.val) / (16384 / 16) < 16 by omega)]
        rw [co_strand (by norm_num), if_pos ⟨by omega, by omega⟩]; congr 1; omega
      rw [hback', hback, At.get_set, At.get_set, At.get_set, At.get_set, List.length_set]
      by_cases c : m = i.val
      · subst c
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos ⟨by omega, by omega⟩]; exact ⟨eu, ev⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h m (by omega)
    · rintro it it' p e ⟨len, h⟩
      simp only [Fields.sub_gap_terms_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, len, fun i hi => ?_⟩
      by_cases c : i < 16384
      · exact (h i (by omega)).1
      · have := (h (i - 16384) (by omega)).2
        rwa [show 16384 + (i - 16384) = i by omega] at this
  rintro ⟨x', p⟩ ⟨e, hp⟩
  obtain rfl : x = x' := e.symm
  have packed : Short p.val 16 32 pack b := ⟨hp, fun _ _ => In_strand (by norm_num) .., fun g _ => Moulin.Engine.size_le_iff.2 fun i => by
    rw [co_strand (by norm_num)]
    split_ifs
    exacts [(Moulin.Engine.natAbs_le_size _ _).trans (sk.small 0 one_pos), (Moulin.Engine.natAbs_le_size _ _).trans (uk.small 0 one_pos), Nat.zero_le _]⟩
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (factor_one sk _ hx.nominal) fun f hf' => spec_bind (times_one (.one hc.ka) hf') fun r hr => ?_
  refine spec_bind (holds_sub (.inl rfl) hf.ka hr (within_refl _)) fun ka hka => spec_bind bounds.1 fun g hg => ?_
  refine spec_bind (gapped_spec (.inl rfl) _ g (l := x.sk.deref) (by simpa using sk) (by norm_num)) fun r2 h2 => ?_
  refine spec_bind (holds_sub (.inl rfl) hf.kb h2 (within_refl _)) fun r3 h3 => ?_
  refine spec_bind (factor_one uk _ hx.nominal) fun f1 hf1 => spec_bind (times_one (.one hc.ka) hf1) fun r4 h4 => ?_
  refine spec_bind (holds_add (.inl rfl) h3 h4 (within_refl _)) fun kb hkb => spec_bind bounds.2.1 fun t ht => ?_
  refine spec_bind (gapped_spec (.inr (.inl rfl)) _ t (l := p.deref) (by simpa using packed) (by norm_num)) fun r6 h6 => ?_
  refine spec_bind (holds_sub (.inr (.inl rfl)) hf.ub h6 (within_refl _)) fun ub hub => spec_bind bounds.2.1 fun t' ht' => ?_
  refine spec_bind (gapped_spec (.inr (.inr rfl)) _ t' (l := x.cn.deref) (by simpa using hx.cn) (by norm_num)) fun r8 h8 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hf.cb h8 (within_refl _)) fun cb hcb => ?_
  refine spec_bind (holds_of _ (l := x.cn.deref) (by simpa using hx.cn) (by norm_num)) fun r10 h10 => ?_
  refine spec_bind (holds_sub (.inr (.inr rfl)) hf.cm h10 (within_refl _)) fun cm hcm => (spec_ok _).2 ?_
  refine ⟨by simpa [mapOf, gapPart, Scene.plain] using hf.ua, hka, hkb.eq (.inl rfl) fun _ _ => ?_, hub.eq (.inr (.inl rfl)) fun g hg => ?_,
    by simpa [mapOf, gapPart, Scene.plain] using hf.ca, hcb.eq (.inr (.inr rfl)) fun g hg => ?_, hcm.eq (.inr (.inr rfl)) fun g hg => ?_⟩
  · simp only [hg, Pi.sub_apply, mapOf, gapPart]; abel
  all_goals simp [nth, hg, ht, ht', mapOf, gapPart, Scene.plain, Scene.hide, Moulin.Engine.low, strand_nil, pack]
theorem negated_spec (hP : InPlace P D) (hc : CrsIs P D c) (hx : OpenAre D S x w b) (hx' : GapAre x w b) :
    Fields.negated_maps P.s c x ⦃ r => FieldsAre D S r (-mapOf D w) ⦄ := by
  refine spec_bind (zero_spec hx) fun z hz => spec_bind (sub_open_spec hP hc hx hz) fun a ha => spec_mono (sub_gap_spec hc hx' ha) fun r hr => ?_
  refine hr.eq (fun i e => ?_) ?_ ?_ (fun g => ?_) ?_ (fun g => ?_) fun g => ?_ <;>
    simp [mapOf, openPart, gapPart, Scene.plain, Scene.hide, Moulin.Engine.low, strand_nil] <;> abel
theorem key_step_spec {f lk fk b'} (hf : FieldsAre D S f B) (hx : GapAre x w b) (hl : Short x.lk.val 1 1 (fun _ => lk) b')
    {l : Slice I64} (hk : Short l.val 1 1 (fun _ => fk) b') :
    key_step f x l ⦃ r => Holds r .Q2 1 1 fun _ => B (.kb 0) * w .sk + B (.ka 0) * w .uk + Γ • lk + fk ⦄ := by
  unfold key_step
  refine spec_bind (key_terms_spec hf.ka hf.kb hx) fun t ht => ?_
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind bounds.1 fun g hg => spec_bind (gapped_spec (.inl rfl) _ g (l := x.lk.deref) (by simpa using hl) (by norm_num)) fun u hu => ?_
  refine spec_bind (holds_add (.inl rfl) ht hu (within_refl _)) fun v hv => ?_
  exact hg ▸ holds_integers (.inl rfl) hv hk
end Refine.MoulinBlock.Engine
