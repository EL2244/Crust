import Refine.MoulinMajorityFull.Proof.WireBits
import Refine.MoulinMajorityFull.Proof.WireField
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {vs : List wire.Vector} {l : List (Form × ℕ)}

theorem lenAll_append (a b : List wire.Vector) : Bits.lenAll (a ++ b) = Bits.lenAll a + Bits.lenAll b := by
  simp [Bits.lenAll]
theorem lenAll_flatten (ps : List (List wire.Vector)) : Bits.lenAll ps.flatten = (ps.map Bits.lenAll).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [lenAll_append, ih]
theorem octets_lenOf {v : wire.Vector} {n : ℕ} (h : OctetsIs v n) : Bits.lenOf v = n := by
  obtain ⟨a, b, -⟩ := h; simp only [Bits.lenOf, a, b]; omega
theorem vecs_forms {a : List wire.Vector} {f : Form} (h : List.Forall₂ VecIs a f) : List.Forall₂ FormIs a f :=
  h.imp fun _ _ x => x
theorem PieceIs.lenAll {p : List wire.Vector} {x : Form × ℕ} (h : PieceIs p x) : Bits.lenAll p = x.1.size + x.2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [lenAll_append, (Bits.forms_fit (vecs_forms ha)).1]
  rcases hb with ⟨rfl, e⟩ | ⟨v, rfl, hv⟩
  · simp [Bits.lenAll, e]
  · simp [Bits.lenAll, octets_lenOf hv]

theorem FormsAre.lenAll (h : FormsAre vs l) : Bits.lenAll vs = sizeOf' l := by
  obtain ⟨ps, rfl, hp⟩ := h
  rw [lenAll_flatten]
  unfold sizeOf'
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, PieceIs.lenAll a, ih]

theorem lenOf_le_lenAll {v : wire.Vector} (hv : v ∈ vs) : Bits.lenOf v ≤ Bits.lenAll vs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)

@[step] theorem FormsAre.len_spec {s : Slice wire.Vector} (h : FormsAre s.val l) (hl : 8 * sizeOf' l ≤ Usize.max) :
    wire.len s ⦃ r => r.val = sizeOf' l ⦄ := by
  have e := h.lenAll
  refine spec_mono (Bits.wire_len_spec s (fun v hv => ?_) (by omega)) fun r hr => hr.trans e
  have := lenOf_le_lenAll hv
  simp only [Bits.lenOf] at this
  omega

theorem fitsAll_append : ∀ (a b : List wire.Vector) (d : Bytes),
    Bits.FitsAll (a ++ b) d ↔ Bits.FitsAll a (d.take (Bits.lenAll a)) ∧ Bits.FitsAll b (d.drop (Bits.lenAll a))
  | [], b, d => by simp [Bits.FitsAll, Bits.lenAll]
  | v :: a, b, d => by
    have e : Bits.lenAll (v :: a) = Bits.lenOf v + Bits.lenAll a := by simp [Bits.lenAll]
    simp only [List.cons_append, Bits.FitsAll, fitsAll_append a b, e, List.take_take, List.drop_take, List.drop_drop,
      and_assoc]
    rw [min_eq_left (by omega), Nat.add_sub_cancel_left, Nat.add_comm]
theorem octets_held {v : wire.Vector} {n : ℕ} (h : OctetsIs v n) (y : Bytes) : Bits.Held v y ↔ y.length = n := by
  have l := octets_lenOf h
  obtain ⟨a, b, c⟩ := h
  unfold Bits.Held
  rw [l, a, b, c]
  refine ⟨fun h => h.1, fun e => ⟨e, ?_, fun h => (h rfl).elim⟩⟩
  have := Bits.num_lt y
  rw [e] at this
  rwa [Nat.mul_comm]
theorem fitsAll_one_octets {v : wire.Vector} {n : ℕ} (h : OctetsIs v n) (d : Bytes) : Bits.FitsAll [v] d ↔ d.length = n := by
  simp only [Bits.FitsAll, octets_held h, List.length_take, octets_lenOf h, List.drop_eq_nil_iff]
  omega
theorem PieceIs.fits {p : List wire.Vector} {x : Form × ℕ} (h : PieceIs p x) (y : Bytes) :
    Bits.FitsAll p y ↔ ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  have F := Bits.forms_fit (vecs_forms ha)
  rw [fitsAll_append, F.2.2, F.1]
  rcases hb with ⟨rfl, e⟩ | ⟨w, rfl, hw⟩
  · rw [e]
    constructor
    · rintro ⟨⟨v, hv⟩, hd⟩
      refine ⟨v, [], ?_, rfl⟩
      rw [List.append_nil, ← hv, ← List.take_append_drop x.1.size y, show y.drop x.1.size = [] from hd, List.append_nil]
      simp
    · rintro ⟨v, e, rfl, he⟩
      obtain rfl : e = [] := List.length_eq_zero_iff.1 he
      refine ⟨⟨v, by simp [Byte.pack_length x.1 v]⟩, by simp [Byte.pack_length x.1 v, Bits.FitsAll]⟩
  · rw [fitsAll_one_octets hw]
    constructor
    · rintro ⟨⟨v, hv⟩, hd⟩
      exact ⟨v, y.drop x.1.size, by rw [← hv, List.take_append_drop], by rw [hd]⟩
    · rintro ⟨v, e, rfl, he⟩
      refine ⟨⟨v, by simp [Byte.pack_length x.1 v]⟩, by simp [Byte.pack_length x.1 v, he]⟩

theorem cut_isSome_iff (l : List (Form × ℕ)) (d : Bytes) : (cutBy l d).isSome ↔
    ∃ p : List Bytes, p.flatten = d ∧ List.Forall₂ (fun x y => ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2) l p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨a, b⟩ := Byte.cut_sound l d p hp
    exact ⟨p, a, b.imp fun x y ⟨hl, hy⟩ => ⟨MoulinMajority.unpack x.1 y, y.drop x.1.size, hy, by simp [hl]⟩⟩
  · rintro ⟨p, rfl, hp⟩
    rw [Byte.cut_complete l p hp]
    rfl

theorem flatten_fits : ∀ {ps : List (List wire.Vector)} {l : List (Form × ℕ)}, List.Forall₂ PieceIs ps l → ∀ d,
    Bits.FitsAll ps.flatten d ↔
      ∃ p : List Bytes, p.flatten = d ∧ List.Forall₂ (fun x y => ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2) l p
  | _, _, .nil, d => by
    simp only [List.flatten_nil, Bits.FitsAll, List.forall₂_nil_left_iff, exists_eq_right, List.flatten_nil]
    exact eq_comm
  | _, _, .cons (a := q) (b := x) hq hs, d => by
    rw [List.flatten_cons, fitsAll_append, PieceIs.fits hq, flatten_fits hs, PieceIs.lenAll hq]
    constructor
    · rintro ⟨hy, p, hp, hr⟩
      exact ⟨d.take (x.1.size + x.2) :: p, by rw [List.flatten_cons, hp, List.take_append_drop], .cons hy hr⟩
    · rintro ⟨_ | ⟨y, p⟩, hp, hr⟩
      · cases hr
      · cases hr with
        | cons h1 h2 =>
          obtain ⟨v, e, hy, he⟩ := h1
          have hl : y.length = x.1.size + x.2 := by rw [hy, List.length_append, Byte.pack_length x.1 v, he]
          rw [List.flatten_cons] at hp
          subst hp
          rw [List.take_left' hl, List.drop_left' hl]
          exact ⟨⟨v, e, hy, he⟩, p, rfl, h2⟩

theorem FormsAre.fits (h : FormsAre vs l) (d : Bytes) : Bits.FitsAll vs d ↔ (cutBy l d).isSome := by
  obtain ⟨ps, rfl, hp⟩ := h
  rw [flatten_fits hp, cut_isSome_iff]

theorem forall₂_left {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => (List.not_mem_nil h).elim
  | _, _, .cons r rs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_left rs a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
theorem FormsAre.plain (h : FormsAre vs l) : ∀ v ∈ vs, Plain v := by
  obtain ⟨ps, rfl, hp⟩ := h
  intro v hv
  obtain ⟨p, hp', hv'⟩ := List.mem_flatten.1 hv
  obtain ⟨x, -, a, b, rfl, ha, hb⟩ := forall₂_left hp p hp'
  rcases List.mem_append.1 hv' with m | m
  · obtain ⟨y, -, hy⟩ := forall₂_left ha v m
    exact .inl ⟨y, hy⟩
  · rcases hb with ⟨rfl, -⟩ | ⟨w, rfl, hw⟩
    · cases m
    · obtain rfl := List.mem_singleton.1 m
      exact .inr ⟨_, hw⟩
theorem modulus_ne_zero (h : Bool) : modulus h ≠ 0 := by
  cases h <;> simp [modulus, q, Moulin.P]
theorem plain_piece {v : wire.Vector} (h : Plain v) : PieceIs [v] (formOf v) := by
  rcases h with ⟨x, hx⟩ | ⟨n, hn⟩
  · have e : formOf v = ([(x.1, x.2)], 0) := by
      obtain ⟨a, -, c⟩ := hx
      have : ¬ v.modulus.val = 0 := c ▸ modulus_ne_zero x.1
      simp only [formOf, a, c]
      cases x.1 <;> simp [modulus, Moulin.P, q]
    rw [e]
    exact ⟨[v], [], by simp, .cons hx .nil, .inl ⟨rfl, rfl⟩⟩
  · have e : formOf v = ([], n) := by
      obtain ⟨a, -, c⟩ := hn
      rw [formOf, if_pos c, a]
    rw [e]
    exact ⟨[], [v], by simp, .nil, .inr ⟨v, rfl, hn⟩⟩
theorem flatten_singletons {α : Type} : ∀ l : List α, (l.map ([·])).flatten = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatten_cons, flatten_singletons l]; rfl
theorem formsAre_self (h : ∀ v ∈ vs, Plain v) : FormsAre vs (vs.map formOf) := by
  refine ⟨vs.map ([·]), (flatten_singletons vs).symm, ?_⟩
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun v hv => plain_piece (h v hv)
theorem FormsAre.shaped (h : FormsAre vs l) : Shaped vs l := by
  have s := formsAre_self h.plain
  refine ⟨h.plain, by rw [← s.lenAll, ← h.lenAll], fun d => ?_⟩
  have a := (s.fits d).symm.trans (h.fits d)
  cases e : (cutBy (vs.map formOf) d).isSome <;> cases e' : (cutBy l d).isSome <;> simp_all

theorem Shaped.plain (h : Shaped vs l) : ∀ v ∈ vs, Plain v := h.1
theorem Shaped.lenAll (h : Shaped vs l) : Bits.lenAll vs = sizeOf' l := (formsAre_self h.1).lenAll.trans h.2.1
theorem Shaped.fits (h : Shaped vs l) (d : Bytes) : Bits.FitsAll vs d ↔ (cutBy l d).isSome := by
  rw [(formsAre_self h.1).fits, h.2.2]
theorem Shaped.len_spec {s : Slice wire.Vector} (h : Shaped s.val l) (hl : 8 * sizeOf' l ≤ Usize.max) :
    wire.len s ⦃ r => r.val = sizeOf' l ⦄ := h.2.1 ▸ (formsAre_self h.1).len_spec (h.2.1 ▸ hl)
theorem cut_sizes {l : List (Form × ℕ)} {p : List Bytes}
    (h : List.Forall₂ (fun x y => ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2) l p) : p.flatten.length = sizeOf' l := by
  unfold sizeOf'
  induction h with
  | nil => rfl
  | cons a _ ih => obtain ⟨v, e, rfl, he⟩ := a; simp only [List.flatten_cons, List.length_append, he, ih, List.map_cons, List.sum_cons]; rw [Byte.pack_length _ v]
theorem cut_append_iff (l m : List (Form × ℕ)) (d : Bytes) : (cutBy (l ++ m) d).isSome ↔
    (cutBy l (d.take (sizeOf' l))).isSome ∧ (cutBy m (d.drop (sizeOf' l))).isSome := by
  simp only [cut_isSome_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    have a := List.forall₂_take_append _ _ _ h.flip
    have b := List.forall₂_drop_append _ _ _ h.flip
    have e := cut_sizes a.flip
    refine ⟨⟨_, ?_, a.flip⟩, _, ?_, b.flip⟩ <;> conv_rhs => rw [← List.take_append_drop l.length p, List.flatten_append]
    exacts [(List.take_left' e).symm, (List.drop_left' e).symm]
  · rintro ⟨⟨p, e, a⟩, q, e', b⟩
    exact ⟨p ++ q, by rw [List.flatten_append, e, e', List.take_append_drop], List.rel_append a b⟩
namespace Loops
theorem shaped_of_fits {vs : List wire.Vector} {l : List (Form × ℕ)} (hp : ∀ v ∈ vs, Plain v)
    (hs : Bits.lenAll vs = sizeOf' l) (hf : ∀ d, Bits.FitsAll vs d ↔ (cutBy l d).isSome) : Shaped vs l := by
  have s := formsAre_self hp
  refine ⟨hp, by rw [← s.lenAll, hs], fun d => ?_⟩
  have a := (s.fits d).symm.trans (hf d)
  cases e : (cutBy (vs.map formOf) d).isSome <;> cases e' : (cutBy l d).isSome <;> simp_all

theorem PieceIs.length_le {p : List wire.Vector} {x : Form × ℕ} (h : PieceIs p x) : p.length ≤ x.1.length + 1 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [List.length_append, ha.length_eq]
  rcases hb with ⟨rfl, -⟩ | ⟨v, rfl, -⟩ <;> simp
def piecesCount (l : List (Form × ℕ)) : ℕ := (l.map fun x => x.1.length + 1).sum
theorem FormsAre.length_le {vs : List wire.Vector} {l : List (Form × ℕ)} (h : FormsAre vs l) : vs.length ≤ piecesCount l := by
  obtain ⟨ps, rfl, hp⟩ := h
  unfold piecesCount
  induction hp with
  | nil => simp
  | cons a _ ih => simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]; have := Loops.PieceIs.length_le a; omega
theorem piecesCount_append (l m : List (Form × ℕ)) : piecesCount (l ++ m) = piecesCount l + piecesCount m := by
  simp [piecesCount]

end Loops
theorem Shaped.append {a b : List wire.Vector} {l m : List (Form × ℕ)} (ha : Shaped a l) (hb : Shaped b m) : Shaped (a ++ b) (l ++ m) := by
  refine Loops.shaped_of_fits (fun v h => (List.mem_append.1 h).elim (ha.1 v) (hb.1 v)) ?_ fun d => ?_
  · rw [lenAll_append, ha.lenAll, hb.lenAll]; simp [sizeOf']
  · rw [fitsAll_append, ha.fits, hb.fits, ha.lenAll, cut_append_iff]
def FormedAs (vs : List wire.Vector) (l : List (Form × ℕ)) : Prop := Shaped vs l ∧ vs.length ≤ Loops.piecesCount l
theorem FormsAre.formed (h : FormsAre vs l) : FormedAs vs l := ⟨h.shaped, Loops.FormsAre.length_le h⟩
theorem FormedAs.append {a b : List wire.Vector} {l m : List (Form × ℕ)} (ha : FormedAs a l) (hb : FormedAs b m) : FormedAs (a ++ b) (l ++ m) :=
  ⟨ha.1.append hb.1, by rw [List.length_append, Loops.piecesCount_append]; exact Nat.add_le_add ha.2 hb.2⟩
theorem formed_nil : FormedAs [] [] := FormsAre.formed ⟨[], rfl, .nil⟩
theorem shaped_empty {v : wire.Vector} {h : Bool} (e : VecIs v (h, 0)) : Shaped [v] [] := by
  have F : FormsAre [v] [([(h, 0)], 0)] := ⟨[[v]], rfl, .cons ⟨[v], [], rfl, .cons e .nil, .inl ⟨rfl, rfl⟩⟩ .nil⟩
  refine Loops.shaped_of_fits F.plain (by rw [F.lenAll]; simp [sizeOf', Form.size]) fun d => ?_
  rw [F.fits, cut_isSome_iff, cut_isSome_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    exact ⟨[], (List.length_eq_zero_iff.1 ((cut_sizes h).trans (by simp [sizeOf', Form.size]))).symm, .nil⟩
  · rintro ⟨p, rfl, h⟩
    cases h
    exact ⟨[[]], rfl, .cons ⟨0, [], by simp [MoulinMajority.pack, Form.size, le], rfl⟩ .nil⟩
end Refine.MoulinMajorityFull
