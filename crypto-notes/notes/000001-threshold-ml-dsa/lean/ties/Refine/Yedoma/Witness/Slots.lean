import Refine.Yedoma.Statement.OnSlots
import Refine.Yedoma.Proof.Give.Forms
import Refine.Yedoma.Proof.ProfileModel
import ExactSeeds.SlotRuns.Witness.Engine
/-! # Shares and items hold the hands of the model -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Sign Refine.Yedoma.Proof.Give Classical
open _root_.ExactSeeds SlotRuns
open Common (Vec Fq q)

/-! ## Lists with given points -/
theorem planes_met {R : Type} [CommRing R] {z : ℕ → R} {m : ℕ} (span : Spans z m) (n : ℕ) (f : ℕ → R) :
    ∃ l : List U64, l.length = m * upTo n 64 ∧ ∀ i < n, f i = point z m l i := by
  choose g hg using span
  exact ⟨planes m n fun c i => g (f i) c, by simp [planes, packed, List.length_flatMap], fun i hi => by rw [point_planes z m _ hi]; exact hg _⟩
theorem residues_met {m : ℕ} [NeZero m] (n : ℕ) (f : ℕ → ZMod m) : ∃ l, Residues m n l ∧ ∀ i < n, f i = (l[i]! : ℕ) :=
  ⟨(List.range n).map (f · |>.val), ⟨by simp, fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt _⟩,
    fun i hi => by rw [getElem!_pos _ i (by simpa using hi)]; simp⟩
theorem values_fit {m n : ℕ} [NeZero m] (v : Vec n (ZMod m)) : Residues m (n * 256) (values v) :=
  ⟨List.length_ofFn, fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact ZMod.val_lt _⟩
theorem vector_values {m n : ℕ} [NeZero m] (v : Vec n (ZMod m)) (l : List ℕ) (i) : v i = vector m n (values v ++ l) i := by
  have lt : i.val < (values v).length := i.2.trans_eq (values_fit v).1.symm
  rw [vector, List.getD_append _ _ _ _ lt, List.getD_eq_getElem _ _ lt]
  simp only [values, List.getElem_ofFn, Fin.eta, ZMod.natCast_zmod_val]
theorem vector_met {m n : ℕ} [NeZero m] (v : Vec n (ZMod m)) : ∃ l, Residues m (n * 256) l ∧ ∀ i, v i = vector m n l i :=
  ⟨values v, values_fit v, fun i => by rw [← List.append_nil (values v)]; exact vector_values v _ i⟩
theorem key_met {m : ℕ} [NeZero m] (v : Vec 5 (ZMod m)) (w : Vec 6 (ZMod m)) :
    ∃ l, Residues m 2816 l ∧ (∀ i, v i = vector m 5 l i) ∧ ∀ i, w i = vector m 6 (l.drop 1280) i := by
  refine ⟨values v ++ values w, ⟨by rw [List.length_append, (values_fit v).1, (values_fit w).1], fun x hx => ?_⟩, vector_values v _, fun i => ?_⟩
  · exact (List.mem_append.1 hx).elim ((values_fit v).2 x) ((values_fit w).2 x)
  · rw [List.drop_left' (values_fit v).1, ← List.append_nil (values w)]; exact vector_values w _ i
theorem lane {n a j : ℕ} (hj : j < n) : (n * a + j) % n = j ∧ (n * a + j) / n = a :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]⟩

theorem near_met {p : Profile} {slot : ℕ} (one : slot < p.slots) {R : Type} [CommRing R] {z : ℕ → R} (span : Spans z p.degree) (P : ExactSeeds.Part)
    (a b : ℕ → ℕ → Fp) (zeta : ℕ → Fp) (rows columns : ℕ → ℕ → R) (mark : ℕ → R) :
    ∃ y : Near, (y.Fits p (partKind (Script.number P)) ∧ y.slot = slot) ∧ ∀ j < design.count P, (∀ c < P.width, b j c = (y.b[P.width * j + c]! : ℕ)) ∧
      (∀ c < P.height, a j c = (y.a[P.height * j + c]! : ℕ)) ∧ zeta j = (y.zeta[j]! : ℕ) ∧
      HoldsTables z p.degree y (design.count P) j (rows j) (columns j) (mark j) := by
  generalize hn : design.count P = n
  obtain ⟨la, fa, ea⟩ := residues_met (n * P.height) fun i => a (i / P.height) (i % P.height)
  obtain ⟨lb, fb, eb⟩ := residues_met (n * P.width) fun i => b (i / P.width) (i % P.width)
  obtain ⟨lz, fz, ez⟩ := residues_met n zeta
  obtain ⟨lm, fm, em⟩ := planes_met span n mark
  obtain ⟨lh, fh, eh⟩ := planes_met span (n * 34) fun i => rows (i % n) (i / n)
  obtain ⟨ll, fl, el⟩ := planes_met span (n * 32) fun i => columns (i % n) (i / n)
  refine ⟨⟨slot, la, lb, lz, lm, lh, ll⟩, ⟨by subst hn; cases P <;> exact ⟨one, fa, fb, fz, fm, fh, fl⟩, rfl⟩, fun j hj =>
    ⟨fun c hc => ?_, fun c hc => ?_, ez j hj, fun c hc => ?_, fun c hc => ?_, em j hj⟩⟩
  · have := eb (P.width * j + c) (by nlinarith); rwa [(lane hc).1, (lane hc).2] at this
  · have := ea (P.height * j + c) (by nlinarith); rwa [(lane hc).1, (lane hc).2] at this
  · have := eh (n * c + j) (by nlinarith); rwa [(lane hj).1, (lane hj).2] at this
  · have := el (n * c + j) (by nlinarith); rwa [(lane hj).1, (lane hj).2] at this

open SlotRuns.Witness SeedEngine.Witness in
theorem powers_span {m : ℕ} (h : m ∣ 8) : Spans (fun b => (powers m).gen ^ b) m := fun e => by
  refine ⟨fun c => coord m c e = 1, ?_⟩
  rw [show Finset.range m = Finset.range (powers m).dim by rw [dim_bits h], Finset.sum_range]
  refine ((powers m).basis.sum_repr e).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  have bit : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  have e' : coord m c e = (powers m).basis.repr e c := by rw [coord, dif_pos c.2]; rfl
  simp only [e', (powers m).basis_eq_pow]
  rcases bit ((powers m).basis.repr e c) with v | v <;> simp [v]
theorem degree_fits {p : Profile} (V : p.Valid) : p.degree ∣ 8 ∧ p.n + p.slots ≤ 2 ^ p.degree ∧ 0 < p.slots := by
  have := V.sizes
  have := V.packs
  unfold Profile.degree SeedEngine.degree
  split_ifs <;> exact ⟨by decide, by omega, by omega⟩
/-- **All tables are held by some items.** -/
theorem tables_met : TablesMet := fun _ V => ⟨⟨_, powers_span (degree_fits V).1⟩, fun _ _ _ span P rows columns mark =>
  let ⟨y, fits, held⟩ := near_met (degree_fits V).2.2 span P 0 0 0 rows columns mark
  ⟨y, fits.1, fun j hj => (held j hj).2.2.2⟩⟩

/-! ## Hands on slots -/
theorem top_range {p : Profile} (one : 0 < p.slots) {k : ℕ} (hk : k < 1536) : k / upTo 1536 p.slots < p.slots ∧
    (p.top (k / upTo 1536 p.slots)).1 ≤ k ∧ k - (p.top (k / upTo 1536 p.slots)).1 < (p.top (k / upTo 1536 p.slots)).2 := by
  have cover : 1536 ≤ upTo 1536 p.slots * p.slots := by
    have := Nat.div_add_mod' (1536 + p.slots - 1) p.slots
    have := Nat.mod_lt (1536 + p.slots - 1) one
    unfold upTo; omega
  simp only [Profile.top]
  generalize upTo 1536 p.slots = each at cover ⊢
  have pos : 0 < each := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have := Nat.div_add_mod k each
  have := Nat.mod_lt k pos
  refine ⟨(Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm]; omega), by omega, ?_⟩
  split <;> omega
theorem origin_met {p : Profile} (V : p.Valid) : ∃ U : U32, ∀ rid, ∀ i < 256, Origin.Fits p ⟨rid, i, U, U⟩ := by
  have all : ∀ m : Fin 32, card ⟨.ofNat 32 (2 ^ m.val - 1)⟩ = m ∧ (⟨.ofNat 32 (2 ^ m.val - 1)⟩ : U32).val < 2 ^ m.val := by decide
  have := V.sizes
  obtain ⟨a, b⟩ := all ⟨p.m, by omega⟩
  exact ⟨_, fun _ _ hi => ⟨hi, b.trans_le (Nat.pow_le_pow_right two_pos (by omega : p.m ≤ p.n)), a,
    congrArg UScalar.mk BitVec.and_self⟩⟩
theorem zeros_fit (n : ℕ) : Residues q n (.replicate n 0) := ⟨List.length_replicate, fun _ h => List.eq_of_mem_replicate h ▸ by decide⟩

theorem hands_met {p : Profile} (V : p.Valid) {G : SlotRuns.Engine p.model} {num : G.Sl ≃ Fin p.slots} {x : G.Seen} {z : ℕ → G.E} {t : Try}
    (span : Spans z p.degree) (lies : Lies num x t) (fair : t.facts.Fits p) (u : G.Hands) (g me) :
    ∃ k h gate, k.group = g ∧ k.me = me ∧ h.facts = t.facts ∧ Shaped p k h ∧
      Residues q 1536 gate ∧ Holds num x u z k h ∧ ∀ i, (u G.base).wire .long (.gate x.gate i) = vector q 6 gate i := by
  have one := (degree_fits V).2.2
  have := V.sizes
  obtain ⟨U, fo⟩ := origin_met V
  obtain ⟨li, lb, index, bits, long₁, long₂⟩ := fair
  obtain ⟨i₀, i₁, i₂, ei⟩ := List.length_eq_three.1 li
  obtain ⟨b₀, b₁, b₂, eb⟩ := List.length_eq_three.1 lb
  have bit (P) : (t.facts.bits[Script.number P]!) < p.slots := by rw [← (lies.bits P 0).1]; exact Fin.isLt _
  rw [ei] at index
  obtain ⟨long, fl, l₁, l₂⟩ := key_met (m := q) (fun i => (u G.base).wire .long (.key₁ i)) fun i => (u G.base).wire .long (.key₂ i)
  choose short fs s₁ s₂ using fun r : Fin p.slots =>
    key_met (m := 1021) (fun i => (u (num.symm r)).wire .short (.key₁ i)) fun i => (u (num.symm r)).wire .short (.key₂ i)
  choose w1 fw ew using fun r : Fin p.slots => planes_met span (4 * (p.top r).2) fun l =>
    if h : (p.top r).1 + l % (p.top r).2 < 6 * 256 ∧ l / (p.top r).2 < 4 then (u (num.symm r)).wire .two (.top x.name ⟨_, h.1⟩ ⟨_, h.2⟩) else 0
  choose near fn en using fun P => near_met (bit P) span P (fun j c => (u (x.lay.1.short P j)).wire .short (.a (x.owner P) P j c))
    (fun j c => (u (x.lay.1.short P j)).wire .short (.b (x.owner P) P j c)) (fun j => (u (x.lay.1.short P j)).wire .short (.zeta (x.owner P) P j))
    (fun j c => (u (x.lay.1.table P j)).wire .two (.rows (x.owner P) P j c)) (fun j c => (u (x.lay.1.table P j)).wire .two (.columns (x.owner P) P j c))
    fun j => (u (x.lay.1.table P j)).wire .two (.lam (x.owner P) P j)
  obtain ⟨y, fy, ey⟩ := vector_met (m := q) fun i => (u (x.lay.1.nonce i)).wire .long (x.nonceWire i)
  obtain ⟨gate, fg, eg⟩ := vector_met (m := q) fun i => (u G.base).wire .long (.gate x.gate i)
  let part (i s : ℕ) (kind : profile.Kind) (l : List ℕ) (v : Near) : Part := ⟨⟨t.facts.rid, i, U, U⟩, kind, ⟨0, s⟩, l, .replicate p.leaders (.replicate (shape kind).places 0),
    .replicate (if 0 < p.leaders then (shape kind).places else 0) 0, v⟩
  have fit (i s kind l v) (hi : i < 256) (hs : s < p.slots) (a : kind ≠ .Low) (b : Residues q (shape kind).places l) (c : v.Fits p kind) :
      (part i s kind l v).Fits p :=
    ⟨a, fo _ _ hi, by show 0 < p.m; omega, hs, b, List.length_replicate, fun _ h => List.eq_of_mem_replicate h ▸ zeros_fit _, zeros_fit _, c⟩
  have get {α : Type} [Inhabited α] (f : Fin p.slots → α) (r : Fin p.slots) : (List.ofFn f)[r.val]! = f r := by
    rw [getElem!_pos _ _ (by simp)]; simp
  refine ⟨⟨g, me, long, .ofFn short, .Run, t.facts.rid⟩, ⟨⟨⟨t.facts.rid, i₀, U, U⟩, .ofFn w1, near .low⟩,
      part i₁ t.facts.long.1 .Kept (y.take 768) (near .kept), part i₂ t.facts.long.2 .Fresh (y.drop 768) (near .fresh)⟩, gate, rfl, rfl, ?_,
    ⟨⟨fl, List.length_ofFn, fun l hl => ?_⟩, ⟨fo _ _ (index _ (by simp)), List.length_ofFn, fun r hr => ?_, (fn .low).1⟩, rfl,
      fit _ _ _ _ _ (index _ (by simp)) long₁ nofun ⟨?_, fun a ha => ?_⟩ (fn .kept).1, rfl,
      fit _ _ _ _ _ (index _ (by simp)) long₂ nofun ⟨?_, fun a ha => ?_⟩ (fn .fresh).1⟩, fg,
    ⟨⟨l₁, l₂⟩, fun s => ?_, fun i => ?_, fun k b => ?_, fun P j hj => ?_⟩, eg⟩
  · show (⟨_, [i₀, i₁, i₂], [(near .low).slot, (near .kept).slot, (near .fresh).slot], _⟩ : Facts) = _
    rw [(fn .low).2, (fn .kept).2, (fn .fresh).2, ← ei, eb]
    show (⟨_, _, [b₀, b₁, b₂], _⟩ : Facts) = _
    rw [← eb]
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hl; exact fs r
  · exact (congrArg List.length (get w1 ⟨r, hr⟩)).trans (fw ⟨r, hr⟩)
  · rw [List.length_take, fy.1]; rfl
  · exact fy.2 a (List.mem_of_mem_take ha)
  · rw [List.length_drop, fy.1]; rfl
  · exact fy.2 a (List.mem_of_mem_drop ha)
  · have a := s₁ (num s)
    have b := s₂ (num s)
    rw [num.symm_apply_apply] at a b
    simp only [get]; exact ⟨a, b⟩
  · exact (ey i).trans (congrArg (fun l => vector q 5 l i) (List.take_append_drop 768 y).symm)
  · obtain ⟨-, a, c⟩ := top_range one k.2
    rw [← lies.top k b] at a c
    dsimp only
    generalize x.lay.1.top k b = s at a c ⊢
    rw [get, ← ew (num s) _ (by have := b.2; unfold topLane; nlinarith), num.symm_apply_apply]
    have e₁ : (p.top (num s)).1 + topLane p (num s) k b % (p.top (num s)).2 = k := by rw [topLane, (lane c).1]; omega
    have e₂ : topLane p (num s) k b / (p.top (num s)).2 = b := by rw [topLane, (lane c).2]
    rw [dif_pos ⟨e₁.trans_lt k.2, e₂.trans_lt b.2⟩]
    simp only [e₁, e₂]
  · cases P <;> exact en _ j hj

/-- The engine of the model with the sizes of the profile. It packs what may be packed but for Low and Release. -/
def recipe {p : Profile} (V : p.Valid) : SlotRuns.Witness.Recipe p.model where
  κ := p.slots
  m := p.degree
  one := (degree_fits V).2.2
  deg := (degree_fits V).1
  fit := (degree_fits V).2.1
  brief := false
  direct := false
  w := Shares.Witness.byPairs _
  admits _ := True
  laid := let s : Fin p.slots := ⟨0, (degree_fits V).2.2⟩
    ⟨⟨⟨fun _ _ => s, fun _ _ => s, fun _ _ => s, fun _ _ => s, fun _ _ => s, fun _ => s, fun _ => s, fun _ => s⟩, trivial⟩⟩
  blocks _ := []
  levels _ := 0
  packs c y := SlotRuns.Engine.Packable p.model c y ∧ c ≠ .long
  family := Finset.powersetCard (p.slots + 1) Finset.univ
  lows O _ := O
theorem recipe_good {p : Profile} (V : p.Valid) (many : 1 < p.slots) : (recipe V).Good := by
  have := V.sizes
  obtain ⟨-, few, all, flat, -⟩ := V.packs.resolve_left (by omega)
  have := V.forms.1 flat
  have slow : ¬ p.model.fast = false := by simp [Profile.model, flat]
  refine ⟨fun h => absurd h slow, fun h => absurd h slow, fun O k hO => ⟨⟨Finset.Subset.rfl, ?_⟩, fun _ S _ h => ?_⟩,
    fun c y h => ⟨⟨?_, fun B hB => (Finset.mem_powersetCard.1 hB).2, fun A hA => ?_⟩, h.1⟩⟩
  · show p.f < O.card
    rw [hO]; show p.f < p.t; omega
  · rw [if_neg fun h => h.2 rfl] at h
    exact fun _ _ _ _ j hj _ => h hj
  · show p.t = p.m ∧ 2 * p.f + p.slots ≤ p.m ∧ p.slots ≤ p.f + 1
    omega
  · have hA : p.m ≤ A.card + p.f := hA
    obtain ⟨O, sub, card⟩ := Finset.exists_subset_card_eq (s := A) (n := p.slots) (by omega)
    exact ⟨O, sub, card, fun j hj => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hj, card]⟩⟩

/-- **The premises on slots hold together.** -/
theorem slots_met : SlotsMet := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, fun p V many approval => ?_⟩
  have one := (degree_fits V).2.2
  obtain ⟨U, -, valid, -⟩ := (recipe V).fits (Proof.profileOfModel p V).1 (recipe_good V many) ∅ (Nat.zero_le _)
  have span := powers_span (degree_fits V).1
  refine ⟨(recipe V).engine U, Equiv.refl _, _, valid, SlotRuns.Witness.card_bits (degree_fits V).1, span, fun _ _ => ⟨approval, nofun⟩,
    fun _ _ => ⟨trivial, nofun⟩, fun t D fair small => ?_⟩
  have ⟨_, bl, _, bits, l₁, l₂⟩ := fair
  have bit (P) : (t.facts.bits[Script.number P]!) < p.slots := by
    have : Script.number P < t.facts.bits.length := by rw [bl]; cases P <;> decide
    rw [getElem!_pos t.facts.bits _ this]; exact bits _ (List.getElem_mem this)
  let short : PerSlot (Fin p.slots) := fun P j => ⟨p.shortSlot t.facts.index[Script.number P]! j, Nat.mod_lt _ one⟩
  let table : PerSlot (Fin p.slots) := fun P _ => ⟨_, bit P⟩
  let L : Layout (Fin p.slots) := ⟨fun k _ => ⟨_, (top_range one k.2).1⟩, short, short, table, table,
    fun i => if i.val < 768 then ⟨_, l₁⟩ else ⟨_, l₂⟩, fun _ => ⟨0, one⟩, fun _ => ⟨0, one⟩⟩
  let got : ((recipe V).engine U).One
    | .plain .two (.top k i) => (((t.w1.getD k.val 0).testBit i).toNat : ZMod 2)
    | .plain .short (.shift e) => ((t.parts[Script.number e.1]!.v[e.2.val]! : ℕ) : Fp)
    | _ => 0
  let x : ((recipe V).engine U).Seen := ⟨(0, 0), (0, 0), (0, 0), (0, 0), (Classical.arbitrary _, 0), ⟨L, trivial⟩, fun _ => ⟨0, one⟩, [], chal t.c, D,
    got, fun _ => Classical.arbitrary _, 0⟩
  have lies : Lies (G := (recipe V).engine U) (Equiv.refl _) x t :=
    ⟨⟨rfl, rfl, fun _ h => h.2 rfl⟩, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun i => apply_ite Fin.val _ _ _, fun _ => ⟨rfl, rfl⟩, rfl⟩
  refine ⟨x, lies, rfl, fun i => ?_, fun _ => rfl, hands_met V span lies fair⟩
  have digits : ∀ w : Fin 16, (∑ b : Fin 4, 2 ^ b.val * ((((w.val.testBit b).toNat : ZMod 2)).val : ZMod 16)).val = w := by decide
  have lt : t.w1.getD i.val 0 < 16 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : t.w1[i.val]? with
    | none => decide
    | some w => exact small w (List.mem_of_getElem? e)
  exact congrArg Nat.cast (digits ⟨_, lt⟩)

end Refine.Yedoma.Witness
