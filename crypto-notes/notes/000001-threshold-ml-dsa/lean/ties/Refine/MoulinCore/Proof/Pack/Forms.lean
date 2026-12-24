import Refine.MoulinCore.Proof.Pack.Base
open Common Moulin MoulinMajority
/-! # Vectors of values and of bytes against the protocol's pieces

A piece of a message is a form of field values followed by a count of bytes. Shaped vs l says that the vectors vs take the
same bytes as the pieces l. Then len counts these bytes, and fits takes just the strings that the protocol's cut takes. -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core

/-- The vector v holds n bytes. -/
def OctetsIs (v : pack.Vector) (n : ℕ) : Prop := v.count.val = n ∧ v.bits.val = 8 ∧ v.modulus.val = 0
/-- The piece that one vector of values or of bytes makes. -/
def formOf (v : pack.Vector) : Form × ℕ := if v.modulus.val = 0 then ([], v.count.val) else ([(v.modulus.val = q, v.count.val)], 0)
def Plain (v : pack.Vector) : Prop := (∃ x, FormIs v x) ∨ ∃ n, OctetsIs v n
/-- The bytes that a list of pieces takes. -/
def sizeOf' (l : List (Form × ℕ)) : ℕ := (l.map fun x => x.1.size + x.2).sum
/-- The vectors take the bytes that the pieces l take. -/
def Shaped (vs : List pack.Vector) (l : List (Form × ℕ)) : Prop := (∀ v ∈ vs, Plain v) ∧ sizeOf' (vs.map formOf) = sizeOf' l ∧
  ∀ d, (cutBy (vs.map formOf) d).isSome = (cutBy l d).isSome
/-- The vectors p are the form of the piece x, and then one vector of its bytes, or none if it has none. -/
def PieceIs (p : List pack.Vector) (x : Form × ℕ) : Prop :=
  ∃ a b, p = a ++ b ∧ List.Forall₂ FormIs a x.1 ∧ (b = [] ∧ x.2 = 0 ∨ ∃ v, b = [v] ∧ OctetsIs v x.2)
/-- The vectors hold the pieces l in a row. -/
def FormsAre (vs : List pack.Vector) (l : List (Form × ℕ)) : Prop := ∃ ps : List (List pack.Vector), vs = ps.flatten ∧ List.Forall₂ PieceIs ps l
variable {vs : List pack.Vector} {l : List (Form × ℕ)}

theorem lenAll_append (a b : List pack.Vector) : Bits.lenAll (a ++ b) = Bits.lenAll a + Bits.lenAll b := by
  simp [Bits.lenAll]
theorem lenAll_flatten (ps : List (List pack.Vector)) : Bits.lenAll ps.flatten = (ps.map Bits.lenAll).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [lenAll_append, ih]
theorem octets_lenOf {v : pack.Vector} {n : ℕ} (h : OctetsIs v n) : Bits.lenOf v = n := by
  obtain ⟨a, b, -⟩ := h; simp only [Bits.lenOf, a, b]; omega
theorem PieceIs.lenAll {p : List pack.Vector} {x : Form × ℕ} (h : PieceIs p x) : Bits.lenAll p = x.1.size + x.2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [lenAll_append, (Bits.forms_fit ha).1]
  rcases hb with ⟨rfl, e⟩ | ⟨v, rfl, hv⟩
  · simp [Bits.lenAll, e]
  · simp [Bits.lenAll, octets_lenOf hv]

/-- The vectors take the bytes of the pieces. -/
theorem FormsAre.lenAll (h : FormsAre vs l) : Bits.lenAll vs = sizeOf' l := by
  obtain ⟨ps, rfl, hp⟩ := h
  rw [lenAll_flatten]
  unfold sizeOf'
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, PieceIs.lenAll a, ih]

theorem lenOf_le_lenAll {v : pack.Vector} (hv : v ∈ vs) : Bits.lenOf v ≤ Bits.lenAll vs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)

/-- len counts the bytes of the pieces. -/
@[step] theorem FormsAre.len_spec {s : Slice pack.Vector} (h : FormsAre s.val l) (hl : 8 * sizeOf' l ≤ Usize.max) :
    pack.len s ⦃ r => r.val = sizeOf' l ⦄ := by
  have e := h.lenAll
  refine spec_mono (Bits.wire_len_spec s (fun v hv => ?_) (by omega)) fun r hr => hr.trans e
  have := lenOf_le_lenAll hv
  simp only [Bits.lenOf] at this
  omega

theorem fitsAll_append : ∀ (a b : List pack.Vector) (d : Bytes),
    Bits.FitsAll (a ++ b) d ↔ Bits.FitsAll a (d.take (Bits.lenAll a)) ∧ Bits.FitsAll b (d.drop (Bits.lenAll a))
  | [], b, d => by simp [Bits.FitsAll, Bits.lenAll]
  | v :: a, b, d => by
    have e : Bits.lenAll (v :: a) = Bits.lenOf v + Bits.lenAll a := by simp [Bits.lenAll]
    simp only [List.cons_append, Bits.FitsAll, fitsAll_append a b, e, List.take_take, List.drop_take, List.drop_drop,
      and_assoc]
    rw [min_eq_left (by omega), Nat.add_sub_cancel_left, Nat.add_comm]
theorem octets_held {v : pack.Vector} {n : ℕ} (h : OctetsIs v n) (y : Bytes) : Bits.Held v y ↔ y.length = n := by
  have l := octets_lenOf h
  obtain ⟨a, b, c⟩ := h
  unfold Bits.Held
  rw [l, a, b, c]
  refine ⟨fun h => h.1, fun e => ⟨e, ?_, fun h => (h rfl).elim⟩⟩
  have := Bits.num_lt y
  rw [e] at this
  rwa [Nat.mul_comm]
theorem fitsAll_one_octets {v : pack.Vector} {n : ℕ} (h : OctetsIs v n) (d : Bytes) : Bits.FitsAll [v] d ↔ d.length = n := by
  simp only [Bits.FitsAll, octets_held h, List.length_take, octets_lenOf h, List.drop_eq_nil_iff]
  omega
/-- A piece fits its vectors just when its values pack back and its tail has its length. -/
theorem PieceIs.fits {p : List pack.Vector} {x : Form × ℕ} (h : PieceIs p x) (y : Bytes) :
    Bits.FitsAll p y ↔ ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  have F := Bits.forms_fit ha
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

theorem flatten_fits : ∀ {ps : List (List pack.Vector)} {l : List (Form × ℕ)}, List.Forall₂ PieceIs ps l → ∀ d,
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

/-- Bytes fit the vectors just when the protocol's cut by the pieces takes them. -/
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
theorem plain_piece {v : pack.Vector} (h : Plain v) : PieceIs [v] (formOf v) := by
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
/-- Vectors that hold the pieces in a row take the same bytes as the pieces. -/
theorem FormsAre.shaped (h : FormsAre vs l) : Shaped vs l := by
  have s := formsAre_self h.plain
  refine ⟨h.plain, by rw [← s.lenAll, ← h.lenAll], fun d => ?_⟩
  have a := (s.fits d).symm.trans (h.fits d)
  cases e : (cutBy (vs.map formOf) d).isSome <;> cases e' : (cutBy l d).isSome <;> simp_all

/-! ## Shaped vectors -/
theorem Shaped.plain (h : Shaped vs l) : ∀ v ∈ vs, Plain v := h.1
theorem Shaped.lenAll (h : Shaped vs l) : Bits.lenAll vs = sizeOf' l := (formsAre_self h.1).lenAll.trans h.2.1
theorem Shaped.fits (h : Shaped vs l) (d : Bytes) : Bits.FitsAll vs d ↔ (cutBy l d).isSome := by
  rw [(formsAre_self h.1).fits, h.2.2]
theorem Shaped.len_spec {s : Slice pack.Vector} (h : Shaped s.val l) (hl : 8 * sizeOf' l ≤ Usize.max) :
    pack.len s ⦃ r => r.val = sizeOf' l ⦄ := h.2.1 ▸ (formsAre_self h.1).len_spec (h.2.1 ▸ hl)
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
theorem shaped_of_fits {vs : List pack.Vector} {l : List (Form × ℕ)} (hp : ∀ v ∈ vs, Plain v)
    (hs : Bits.lenAll vs = sizeOf' l) (hf : ∀ d, Bits.FitsAll vs d ↔ (cutBy l d).isSome) : Shaped vs l := by
  have s := formsAre_self hp
  refine ⟨hp, by rw [← s.lenAll, hs], fun d => ?_⟩
  have a := (s.fits d).symm.trans (hf d)
  cases e : (cutBy (vs.map formOf) d).isSome <;> cases e' : (cutBy l d).isSome <;> simp_all

theorem FormsAre.append {a b : List pack.Vector} {l m : List (Form × ℕ)} (ha : FormsAre a l) (hb : FormsAre b m) :
    FormsAre (a ++ b) (l ++ m) := by
  obtain ⟨ps, rfl, hp⟩ := ha
  obtain ⟨qs, rfl, hq⟩ := hb
  exact ⟨ps ++ qs, by simp, List.rel_append hp hq⟩
theorem PieceIs.length_le {p : List pack.Vector} {x : Form × ℕ} (h : PieceIs p x) : p.length ≤ x.1.length + 1 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [List.length_append, ha.length_eq]
  rcases hb with ⟨rfl, -⟩ | ⟨v, rfl, -⟩ <;> simp
/-- The count of vectors is at most one more than the count of values of each piece. -/
def piecesCount (l : List (Form × ℕ)) : ℕ := (l.map fun x => x.1.length + 1).sum
theorem FormsAre.length_le {vs : List pack.Vector} {l : List (Form × ℕ)} (h : FormsAre vs l) : vs.length ≤ piecesCount l := by
  obtain ⟨ps, rfl, hp⟩ := h
  unfold piecesCount
  induction hp with
  | nil => simp
  | cons a _ ih => simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]; have := Loops.PieceIs.length_le a; omega
theorem piecesCount_append (l m : List (Form × ℕ)) : piecesCount (l ++ m) = piecesCount l + piecesCount m := by
  simp [piecesCount]

end Loops
theorem Shaped.append {a b : List pack.Vector} {l m : List (Form × ℕ)} (ha : Shaped a l) (hb : Shaped b m) : Shaped (a ++ b) (l ++ m) := by
  refine Loops.shaped_of_fits (fun v h => (List.mem_append.1 h).elim (ha.1 v) (hb.1 v)) ?_ fun d => ?_
  · rw [lenAll_append, ha.lenAll, hb.lenAll]; simp [sizeOf']
  · rw [fitsAll_append, ha.fits, hb.fits, ha.lenAll, cut_append_iff]
/-- The vectors take the bytes of the pieces l, and are no more than piecesCount says. -/
def FormedAs (vs : List pack.Vector) (l : List (Form × ℕ)) : Prop := Shaped vs l ∧ vs.length ≤ Loops.piecesCount l
theorem FormsAre.formed (h : FormsAre vs l) : FormedAs vs l := ⟨h.shaped, Loops.FormsAre.length_le h⟩
theorem FormedAs.append {a b : List pack.Vector} {l m : List (Form × ℕ)} (ha : FormedAs a l) (hb : FormedAs b m) : FormedAs (a ++ b) (l ++ m) :=
  ⟨ha.1.append hb.1, by rw [List.length_append, Loops.piecesCount_append]; exact Nat.add_le_add ha.2 hb.2⟩
theorem formed_nil : FormedAs [] [] := FormsAre.formed ⟨[], rfl, .nil⟩
/-- A vector of no values takes no bytes. -/
theorem shaped_empty {v : pack.Vector} {h : Bool} (e : FormIs v (h, 0)) : Shaped [v] [] := by
  have F : FormsAre [v] [([(h, 0)], 0)] := ⟨[[v]], rfl, .cons ⟨[v], [], rfl, .cons e .nil, .inl ⟨rfl, rfl⟩⟩ .nil⟩
  refine Loops.shaped_of_fits F.plain (by rw [F.lenAll]; simp [sizeOf', Form.size]) fun d => ?_
  rw [F.fits, cut_isSome_iff, cut_isSome_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    exact ⟨[], (List.length_eq_zero_iff.1 ((cut_sizes h).trans (by simp [sizeOf', Form.size]))).symm, .nil⟩
  · rintro ⟨p, rfl, h⟩
    cases h
    exact ⟨[[]], rfl, .cons ⟨0, [], by simp [MoulinMajority.pack, Form.size, MoulinMajority.le], rfl⟩ .nil⟩

/-! ## The calls -/
theorem Plain.sane {v : pack.Vector} (h : Plain v) (hl : 8 * Bits.lenOf v + 64 ≤ Usize.max) : Bits.Sane v := by
  rcases h with ⟨x, hx⟩ | ⟨n, hn⟩
  · exact Bits.sane_form hx (by rwa [← Bits.lenOf_form hx])
  · rw [octets_lenOf hn] at hl
    obtain ⟨a, b, c⟩ := hn
    exact ⟨by omega, fun h => (h c).elim, by rw [a, b]; omega⟩
/-- fits takes the bytes just when the protocol's cut by the pieces takes them. -/
theorem Shaped.fits_spec {s : Slice pack.Vector} (h : Shaped s.val l) (hl : 8 * sizeOf' l + 64 ≤ Usize.max) (b : Slice U8) :
    pack.fits s b ⦃ r => r = true ↔ (cutBy l (Rust.bytes b.val)).isSome ⦄ := by
  rw [← h.fits]
  have e := h.lenAll
  exact Bits.fits_spec s b (fun v hv => (h.1 v hv).sane (by have := lenOf_le_lenAll hv; omega)) (by omega)
/-- Where the cut takes the bytes, it gives the pieces of their lengths. -/
theorem cutBy_eq {d : Bytes} (h : (cutBy l d).isSome) : cutBy l d = some (pieces (l.map fun x => x.1.size + x.2) d) := by
  unfold cutBy at h ⊢
  dsimp only at h ⊢
  split at h
  · rw [if_pos ‹_›]
  · cases h
theorem cutBy_length {d : Bytes} (h : (cutBy l d).isSome) : d.length = sizeOf' l := by
  obtain ⟨p, rfl, hp⟩ := (cut_isSome_iff l d).1 h
  exact cut_sizes hp
theorem shaped_nil : Shaped [] [] := formed_nil.1
theorem shaped_form {f : Form} (h : List.Forall₂ FormIs vs f) : Shaped vs [(f, 0)] :=
  FormsAre.shaped ⟨[vs], by simp, .cons ⟨vs, [], by simp, h, .inl ⟨rfl, rfl⟩⟩ .nil⟩
theorem shaped_octets {v : pack.Vector} {n : ℕ} (h : OctetsIs v n) : Shaped [v] [([], n)] :=
  FormsAre.shaped ⟨[[v]], rfl, .cons ⟨[], [v], rfl, .nil, .inr ⟨v, rfl, h⟩⟩ .nil⟩
theorem shaped_piece {f : Form} {v : pack.Vector} {n : ℕ} (h : List.Forall₂ FormIs vs f) (hv : OctetsIs v n) :
    Shaped (vs ++ [v]) [(f, n)] :=
  FormsAre.shaped ⟨[vs ++ [v]], by simp, .cons ⟨vs, [v], rfl, h, .inr ⟨v, rfl, hv⟩⟩ .nil⟩
/-- A vector of bytes takes what pieces of the lengths ns take, where its length is their sum. -/
theorem shaped_octets_split {v : pack.Vector} {ns : List ℕ} (h : OctetsIs v ns.sum) : Shaped [v] (ns.map fun n => ([], n)) := by
  have e : sizeOf' (ns.map fun n => (([] : Form), n)) = ns.sum := by simp [sizeOf', Form.size, Function.comp_def]
  refine Loops.shaped_of_fits (by simpa using .inr ⟨_, h⟩) (by rw [e]; simp [Bits.lenAll, octets_lenOf h]) fun d => ?_
  rw [fitsAll_one_octets h]
  refine ⟨fun hd => ?_, fun hd => e ▸ cutBy_length hd⟩
  clear e h
  induction ns generalizing d with
  | nil => rw [List.length_eq_zero_iff.1 hd]; exact (shaped_nil.fits []).1 rfl
  | cons n ns ih =>
    rw [List.map_cons, ← List.singleton_append, cut_append_iff]
    rw [List.sum_cons] at hd
    have s : sizeOf' [(([] : Form), n)] = n := by simp [sizeOf', Form.size]
    rw [s]
    refine ⟨(cut_isSome_iff ..).2 ⟨[d.take n], by simp, .cons ⟨0, d.take n, rfl, by simp; omega⟩ .nil⟩, ih _ (by simp; omega)⟩
@[step] theorem values_spec (n : Usize) : pack.Vector.values n ⦃ v => FormIs v (false, n.val) ⦄ :=
  spec_bind fpLaws.modulus fun _ hm => (spec_ok _).2 ⟨rfl, Bits.bits_p, hm⟩
@[step] theorem values_q_spec (n : Usize) : pack.Vector.values_q n ⦃ v => FormIs v (true, n.val) ⦄ :=
  spec_bind fqLaws.modulus fun _ hm => (spec_ok _).2 ⟨rfl, Bits.bits_q, hm⟩
@[step] theorem octets_spec (n : Usize) : pack.Vector.bytes n ⦃ v => OctetsIs v n.val ⦄ := (spec_ok _).2 ⟨rfl, rfl, rfl⟩
theorem OctetsIs.len_spec {v : pack.Vector} {n : ℕ} (h : OctetsIs v n) (hn : 8 * n ≤ Usize.max) : v.len ⦃ r => r.val = n ⦄ :=
  spec_mono (Bits.len_spec v (by rw [h.1, h.2.1]; omega)) fun _ hr => hr.trans (octets_lenOf h)
end Refine.Moulin
