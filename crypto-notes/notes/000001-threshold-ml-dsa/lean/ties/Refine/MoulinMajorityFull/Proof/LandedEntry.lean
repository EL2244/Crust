import Refine.MoulinMajorityFull.Proof.LandedCommon
open Common _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
variable {G : Setup}
variable {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}

theorem vecsAre_forms {l : alloc.vec.Vec wire.Vector} {y : Form} (h : VecsAre l y) : FormsAre l.val [(y, 0)] :=
  ⟨[l.val], by simp, .cons ⟨l.val, [], by simp, h, .inl ⟨rfl, rfl⟩⟩ .nil⟩

theorem common_listed {f : MoulinMajority.Field G} (hl : (∃ y, f = .list y) ∨ ∃ w a b y m, f = .echo w a b y m) :
    f.common t = (f.senders t).map fun j => (f.entry t j, 0) := by
  rcases hl with ⟨y, rfl⟩ | ⟨w, a, b, y, m, rfl⟩ <;> rfl

theorem entry_of_forms {cr : quorum.Quorum} (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {c : wire.Field} {f : MoulinMajority.Field G}
    (hf : FieldIs t n kept c f) (hl : (∃ y, f = .list y) ∨ ∃ w a b y m, f = .echo w a b y m) (q : Usize)
    (hq : q.val < (allParties t).length) :
    c.entry_of cr q ⦃ r => FormsAre r.val [(f.entry t ((allParties t)[q.val]), 0)] ⦄ := by
  refine spec_mono (field_entry_of_spec hc hs q) fun r hr => ?_
  rw [hr]
  rcases hl with ⟨y, rfl⟩ | ⟨w, a, b, y, m, rfl⟩
  · obtain ⟨-, -, -, he, ho⟩ := hf
    rw [ho, ite_self]; exact vecsAre_forms he
  · obtain ⟨-, -, k0, -, he, ho, -⟩ := hf
    have hd := Loops.addsEnd_echo ok k0 hq
    by_cases hp : q.val < Loops.addsEnd t c
    · rw [if_pos hp]; simp only [Field.entry, if_pos (hd.1 hp)]; exact vecsAre_forms he
    · rw [if_neg hp]; simp only [Field.entry, if_neg (mt hd.2 hp), List.append_nil]; exact vecsAre_forms ho

theorem formsSize_take_add_one (l : List (Form × ℕ)) (m : ℕ) (hm : m < l.length) :
    formsSize (l.take (m + 1)) = formsSize (l.take m) + (l[m].1.size + l[m].2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, formsSize_append]; simp [formsSize]

theorem side_getElem (t : MoulinMajority.Task G) (s : quorum.Side) (m : ℕ) (hm : m < (sideParties t s).length) :
    ∃ hq : (placesOf t s).1 + m < (allParties t).length, (sideParties t s)[m] = (allParties t)[(placesOf t s).1 + m] := by
  have e := placesOf_parties t s
  have hlen : (sideParties t s).length = (placesOf t s).2 - (placesOf t s).1 := by
    rw [← e]; simp only [List.length_take, List.length_drop]; have := placesOf_le_length t s; simp [allParties] at this ⊢; omega
  have hq : (placesOf t s).1 + m < (allParties t).length := by have := placesOf_le_length t s; omega
  refine ⟨hq, ?_⟩
  simp only [← e, List.getElem_take, List.getElem_drop]; rfl

theorem entry_loop_spec {cr : quorum.Quorum} (hc : QuorumIs cr t) (hs : Small t) (ok : t.Ok) {c : wire.Field} {f : MoulinMajority.Field G}
    (hf : FieldIs t n kept c f) (hl : (∃ y, f = .list y) ∨ ∃ w a b y m, f = .echo w a b y m)
    (hcb : 8 * formsSize (f.common t) + 64 ≤ Usize.max) {k : ℕ} (hk : k < (f.senders t).length) (place : Usize)
    (hplace : place.val = (placesOf t c.from).1 + k) (en st : Usize) (hen : en.val = (placesOf t c.from).2)
    (hst : st.val = (placesOf t c.from).1) :
    link.received.Received.entry_loop place c.kind c.name c._fill c.entry c.other_entry c.from c.to c.packing c.named cr en 0#usize st
      ⦃ r => r.val = formsSize ((f.common t).take k) ⦄ := by
  obtain ⟨ck, cn, cfl, ce, co, cfr, cto, cpk, cnm⟩ := c
  simp only at hplace hen hst
  have hsend : sideParties t cfr = f.senders t := hf.1
  have hcl := common_listed (t := t) hl
  have hlenL : (f.common t).length = (f.senders t).length := by rw [hcl, List.length_map]
  have hsl : (f.senders t).length = (placesOf t cfr).2 - (placesOf t cfr).1 := by
    rw [← hsend, ← placesOf_parties]; simp only [List.length_take, List.length_drop]
    have := placesOf_le_length t cfr; simp [allParties] at this ⊢; omega
  have hle : formsSize ((f.common t).take k) ≤ formsSize (f.common t) := by
    conv_rhs => rw [← List.take_append_drop k (f.common t)]
    rw [formsSize_append]; omega
  obtain ⟨a, ha0⟩ : ∃ a, (placesOf t cfr).1 = a := ⟨_, rfl⟩
  rw [ha0] at hplace hst hsl
  unfold link.received.Received.entry_loop
  refine loop.spec_decr_nat (fun s => place.val - s.2.val) (fun s => a ≤ s.2.val ∧ s.2.val ≤ place.val ∧
    s.1.val = formsSize ((f.common t).take (s.2.val - a))) _ _ _ ?_ ⟨by simp [hst], by simp [hst]; omega, by simp [hst, formsSize]⟩
  rintro ⟨sta, other⟩ ⟨a1, a2, a3⟩
  unfold link.received.Received.entry_loop.body
  dsimp only at *
  by_cases ho : other < place
  ·
    have hoe : other < en := by scalar_tac
    rw [if_pos hoe, if_pos ho]
    have hm : other.val - a < (f.senders t).length := by scalar_tac
    obtain ⟨hq, hseat⟩ := side_getElem t cfr (other.val - a) (by rw [hsend]; exact hm)
    simp only [ha0] at hq hseat
    have ha : a + (other.val - a) = other.val := by omega
    have hq' : other.val < (allParties t).length := by rw [← ha]; exact hq
    step with entry_of_forms hc hs ok hf hl other hq' as ⟨s2, hs2⟩
    have hmc : other.val - a < (f.common t).length := by rw [hlenL]; exact hm
    have he : (f.common t)[other.val - a] = (f.entry t ((allParties t)[other.val]), 0) := by
      simp only [hcl, List.getElem_map]
      congr 2
      have h1 : (f.senders t)[other.val - a]'hm = (sideParties t cfr)[other.val - a]'(by rw [hsend]; exact hm) := by
        simp only [hsend]
      rw [h1, hseat]
      congr 1
    have e2 := formsSize_take_add_one (f.common t) (other.val - a) hmc
    rw [he] at e2
    dsimp only at e2
    simp only [Nat.add_zero] at e2
    have hle2 : formsSize ((f.common t).take (other.val - a + 1)) ≤ formsSize (f.common t) := by
      conv_rhs => rw [← List.take_append_drop (other.val - a + 1) (f.common t)]
      rw [formsSize_append]; omega
    have hb8 : 8 * sizeOf' [(f.entry t ((allParties t)[other.val]), 0)] ≤ Usize.max := by
      simp only [sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
    step with FormsAre.len_spec hs2 hb8 as ⟨m, hm2⟩
    simp only [sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hm2
    have hroom : sta.val + m.val ≤ Usize.max := by omega
    step as ⟨sta', hsta'⟩
    step as ⟨o', ho'⟩
    and_intros
    · scalar_tac
    · scalar_tac
    · rw [hsta', a3, hm2, ho', show other.val + 1 - a = other.val - a + 1 by omega, e2]
    · scalar_tac
  ·
    have e : other.val = place.val := by scalar_tac
    split <;> simp only [spec_ok] <;> (rw [a3, e, hplace]; congr 2; omega)

theorem entry_bytes_length (φ : MoulinMajority.Field G → List (Form × ℕ)) (fs : List (MoulinMajority.Field G)) (i : ℕ) (hi : i < fs.length) (d : Bytes)
    (hd : formsSize (formsOf φ fs) = d.length) : (bytesOf φ fs i d).length = formsSize (φ fs[i]) := by
  have e := formsSize_take_succ φ fs i hi
  have le := formsSize_take_le φ fs (i + 1)
  simp only [bytesOf, fieldForms_eq _ _ _ hi, List.length_take, List.length_drop]
  omega

theorem common_getElem {c : wire.Field} {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f)
    (hl : (∃ y, f = .list y) ∨ ∃ w a b y m, f = .echo w a b y m) {k : ℕ} (hk : k < (f.senders t).length) :
    ∃ hq : (placesOf t c.from).1 + k < (allParties t).length, ∃ hk' : k < (f.common t).length,
      (f.common t)[k] = (f.entry t ((allParties t)[(placesOf t c.from).1 + k]), 0) := by
  have hsend : sideParties t c.from = f.senders t := hf.1
  obtain ⟨hq, hseat⟩ := side_getElem t c.from k (by rw [hsend]; exact hk)
  have hcl := common_listed (t := t) hl
  have hk' : k < (f.common t).length := by rw [hcl, List.length_map]; exact hk
  refine ⟨hq, hk', ?_⟩
  simp only [hcl, List.getElem_map]
  congr 2
  have h1 : (f.senders t)[k]'hk = (sideParties t c.from)[k]'(by rw [hsend]; exact hk) := by simp only [hsend]
  rw [h1, hseat]
theorem landed_entry_at (h : LandedAt x t n kept fs common private') (hc : CommonFitsAt t fs common) (i : Usize)
    (hi : i.val < fs.length) (hl : (∃ f, fs[i.val] = .list f) ∨ ∃ w a b f m, fs[i.val] = .echo w a b f m)
    (k : ℕ) (hk : k < (fs[i.val].senders t).length) (place : Usize)
    (hplace : place.val = (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).1 + k) :
    x.entry i place ⦃ s => bytes s.val = pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (commonAt t) fs i.val common) ⦄ := by
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have hmax := h.short.1
  have ca : commonAt t fs[i.val] = fs[i.val].common t :=
    commonAt_eq (by rcases hl with ⟨_, e⟩ | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> nofun)
  have e := ca ▸ formsSize_take_succ (commonAt t) fs i.val hi
  have le := formsSize_take_le (commonAt t) fs (i.val + 1)
  rw [hc] at le
  have hcb : 8 * formsSize (fs[i.val].common t) + 64 ≤ Usize.max := by omega
  unfold link.received.Received.entry
  step as ⟨c, hcf⟩
  have hF : FieldIs t n kept c fs[i.val] := by subst hcf; exact h.fields.get hix hi
  have hplace' : place.val = (placesOf t c.from).1 + k := by rw [hplace, hcf]
  try simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_places_spec h.group h.small c.from as ⟨sd, hsd1, hsd2⟩
  step with entry_loop_spec h.group h.small h.ok hF hl hcb hk place hplace' sd.end sd.start hsd2 hsd1 as ⟨st, hst⟩
  step with landed_common_at h hc i hi as ⟨s, hs⟩
  obtain ⟨hq, hk', hck⟩ := common_getElem hF hl hk
  have hB := ca ▸ entry_bytes_length (commonAt t) fs i.val hi common hc
  have hsl : s.val.length = formsSize (fs[i.val].common t) := by
    have := congrArg List.length hs; simp only [bytes, List.length_map] at this; rw [this, hB]
  have e3 := formsSize_take_add_one (fs[i.val].common t) k hk'
  rw [hck] at e3
  dsimp only at e3
  have hle3 : formsSize ((fs[i.val].common t).take (k + 1)) ≤ formsSize (fs[i.val].common t) := by
    conv_rhs => rw [← List.take_append_drop (k + 1) (fs[i.val].common t)]
    rw [formsSize_append]; omega
  have hst' : st.val ≤ s.length := by simp only [Slice.length] at *; omega
  step as ⟨s1, hs1⟩
  have hq' : place.val < (allParties t).length := by rw [hplace']; exact hq
  step with entry_of_forms h.group h.small h.ok hF hl place hq' as ⟨s2, hs2⟩
  have hb8 : 8 * sizeOf' [(fs[i.val].entry t ((allParties t)[place.val]), 0)] ≤ Usize.max := by
    simp only [sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [hplace'] ; omega
  step with FormsAre.len_spec hs2 hb8 as ⟨m, hm⟩
  simp only [sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hm
  simp only [hplace'] at hm
  have hm1 : m.val ≤ s1.length := by simp only [Slice.length] at *; omega
  step as ⟨s3, hs3⟩
  have hdrop : ((fs[i.val].common t).drop k).take 1 = [(fs[i.val].common t)[k]] := by
    rw [List.drop_eq_getElem_cons hk']; rfl
  rw [pieceAt, fieldForms_eq (·.common t) _ _ hi, hdrop, hck, ← hs, ← hst]
  simp only [formsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← hm]
  rw [hs3, hs1]
  simp [List.slice, bytes, List.map_take, List.map_drop]

@[step] theorem landed_entry_spec (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (i : Usize)
    (hi : i.val < fs.length) (hl : (∃ f, fs[i.val] = .list f) ∨ ∃ w a b f m, fs[i.val] = .echo w a b f m)
    (k : ℕ) (hk : k < (fs[i.val].senders t).length) (place : Usize)
    (hplace : place.val = (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).1 + k) :
    x.entry i place ⦃ s => bytes s.val = pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common) ⦄ :=
  bytesOf_commonAt h.plain i.val common ▸ landed_entry_at h.toLandedAt (hc.at h.plain) i hi hl k hk place hplace
end Refine.MoulinMajorityFull
