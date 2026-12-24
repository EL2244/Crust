import Gyre.Party.Proof.HonestParts
import Gyre.Party.Statement.Wide
/-! # A toy world for honest runs: four parties, three to approve, and any tape chosen in advance -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial
open Gyre.Engine (Plan)

/-- The game's oracles have the lengths that an honest run needs, under every table. -/
theorem sound_oracles (κ : Fixed) (h : ∀ s, s.length = 64 → κ.validKey (κ.kemKey s) ∧ (κ.kemKey s).length = kemBytes)
    (hs : ∀ sk m rnd, (κ.sign sk m rnd).length ≤ sigBytes) (g : Table) : Sound (oracles κ g) :=
  ⟨by simp [oracles], by simp [oracles], h, fun _ _ _ _ => by
    simp only [oracles]; split_ifs; exacts [hs .., (List.length_replicate ..).le]⟩

/-! ## A decoder -/
def Closed (f n : ℕ) (l g : List (ℕ × List Fq)) : Prop :=
  g.Sublist l ∧ 2 * f + 1 ≤ g.length ∧ l.length ≤ g.length + f ∧ OnCurves f n g ∧ ∀ a ∈ l, OnCurves f n (a :: g) → a ∈ g
def decoder (f n : ℕ) (l : List (ℕ × List Fq)) : Option (List (ℕ × List Fq)) := if h : ∃ g, Closed f n l g then some h.choose else none
theorem keeps : Keeps decoder := fun f n l rise _ _ _ many on => by
  have h : ∃ g, Closed f n l g := ⟨l, .refl _, many, by omega, on, fun _ h _ => h⟩
  obtain ⟨s, -, -, -, c⟩ := h.choose_spec
  have nd : l.Nodup := List.Nodup.of_map _ (rise.imp ne_of_lt)
  obtain ⟨P, hP⟩ := on
  rw [decoder, dif_pos h, s.eq_of_length_le (List.Nodup.length_le_of_subset nd fun a ha => c a ha ⟨P, fun k hk => ⟨(hP k hk).1,
    fun b hb => (hP k hk).2 b ((List.mem_cons.1 hb).elim (· ▸ ha) (s.subset ·))⟩⟩)]
theorem Closed.sub {f n l g g'} (pts : Points (l.map (·.1))) (h : Closed f n l g) (h' : Closed f n l g') : g' ⊆ g := by
  have nd : l.Nodup := List.Nodup.of_map _ pts.1
  obtain ⟨s, -, few, ⟨P, hP⟩, c⟩ := h
  obtain ⟨s', many, -, ⟨P', hP'⟩, -⟩ := h'
  have big : f < (g.toFinset ∩ g'.toFinset).card := by
    have h1 := Finset.card_union_add_card_inter g.toFinset g'.toFinset
    have h2 : (g.toFinset ∪ g'.toFinset).card ≤ l.toFinset.card := Finset.card_le_card fun a ha => by
      simp only [Finset.mem_union, List.mem_toFinset] at ha ⊢; exact ha.elim (s.subset ·) (s'.subset ·)
    rw [List.toFinset_card_of_nodup nd] at h2
    rw [List.toFinset_card_of_nodup (nd.sublist s), List.toFinset_card_of_nodup (nd.sublist s')] at h1
    omega
  refine fun a ha => c a (s'.subset ha) ⟨P, fun k hk => ⟨(hP k hk).1, fun b hb => (List.mem_cons.1 hb).elim (fun e => ?_) ((hP k hk).2 b)⟩⟩
  have deg {Q : Fq[X]} (d : Q.natDegree ≤ f) : Q.degree < (g.toFinset ∩ g'.toFinset).card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast d.trans_lt big)
  have : P k = P' k := eq_of_degrees_lt_of_eval_index_eq (v := fun a : ℕ × List Fq => (a.1 : Fq)) _ (fun x hx y hy e => by
      have hx := s.subset (List.mem_toFinset.1 (Finset.mem_inter.1 hx).1); have hy := s.subset (List.mem_toFinset.1 (Finset.mem_inter.1 hy).1)
      exact List.inj_on_of_nodup_map pts.1 hx hy (pts.injOn (by simpa using ⟨_, hx⟩) (by simpa using ⟨_, hy⟩) e))
    (deg (hP k hk).1) (deg (hP' k hk).1) fun x hx => by
      rw [← (hP k hk).2 x (List.mem_toFinset.1 (Finset.mem_inter.1 hx).1), ← (hP' k hk).2 x (List.mem_toFinset.1 (Finset.mem_inter.1 hx).2)]
  rw [e, this]; exact (hP' k hk).2 a ha
theorem filter_sublist {β : Type} {s l : List β} (h : s.Sublist l) (nd : l.Nodup) : l.filter (· ∈ s) = s := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    rw [List.nodup_cons] at nd
    rw [List.filter_cons_of_neg (by simpa using fun m => nd.1 (h.subset m)), ih nd.2]
  | cons_cons a h ih =>
    rw [List.nodup_cons] at nd
    rw [List.filter_cons_of_pos (by simp)]
    exact congrArg _ ((List.filter_congr fun x hx => by simp [show x ≠ a from fun e => nd.1 (e ▸ hx)]).trans (ih nd.2))
/-- The decoder meets its rule on distinct points. -/
theorem decodes (f n : ℕ) (l : List (ℕ × List Fq)) (pts : Points (l.map (·.1))) : Decodes f n l (decoder f n l) := by
  refine ⟨fun g hg => ?_, fun g a b c d e => ?_⟩
  · unfold decoder at hg; split_ifs at hg with h
    · obtain rfl := Option.some.inj hg; exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.1⟩
    · cases hg
  · have h : ∃ g, Closed f n l g := ⟨g, a, b, c, d, e⟩
    have nd : l.Nodup := List.Nodup.of_map _ pts.1
    rw [decoder, dif_pos h, ← filter_sublist h.choose_spec.1 nd, ← filter_sublist a nd]
    exact congrArg _ (List.filter_congr fun x _ => decide_eq_decide.2
      ⟨fun m => Closed.sub pts ⟨a, b, c, d, e⟩ h.choose_spec m, fun m => Closed.sub pts h.choose_spec ⟨a, b, c, d, e⟩ m⟩)

/-! ## The world -/
/-- A key encapsulation with one secret, and signatures that always verify. -/
def toy : Fixed := ⟨fun s => s ++ zeros 1504, fun _ => True, fun _ _ => some (zeros kemBytes, zeros 32), fun _ _ => some (zeros 32),
  fun s => (List.replicate 2592 (s.headD 0), []), fun _ _ _ => zeros sigBytes, fun _ _ _ => True⟩
/-- The value that dealer `i` deals in row `r`, so that the row gives three values of `τ`. -/
def dealt (τ : ℕ → Fq) (i r : ℕ) : Fq :=
  let a := τ (3 * r); let b := τ (3 * r + 1); let c := τ (3 * r + 2)
  if i = 1 then 3 * a - b - (3 * b - c) * 2⁻¹ else if i = 2 then 4 * b - 3 * a - c else if i = 3 then a + (c - 3 * b) * 2⁻¹ else 0
/-- A link seed is its own key seed, each challenge is 1 in all places, and the points of a dealer are constant in each row. -/
def table (τ : ℕ → Fq) : Table
  | (.linkKemSeed, b) => fun k => b.1.getD k 0
  | (.challenge, _) => fun _ => 1
  | (.points, b) => fun r => dealt τ (b.1.getD 96 0).val r
  | _ => default
/-- The setup for masks of width `w`: four parties, three to approve, and the rows that the code deals. -/
def setupW (w : Bool) : Engine.Setup := ⟨4, 3, 1, 2 ^ 23, 4, ∅,
  fun B m => B.elim ((2944 + 11544) ⌈/⌉ (3 - 1)) fun B => (2944 + B * (Bridge.suiteOf w).len) ⌈/⌉ (m - 1)⟩
abbrev setup : Engine.Setup := setupW false
def seeds : Fin setup.N → Seed := fun j _ => byte (j + 1)
def me (i : ℕ) : Identity := identity setup toy seeds i []
def link (i : ℕ) : Bytes := List.ofFn (Circuit.nth seeds (i - 1))
def fresh (_ : ℕ) : Bytes := List.ofFn (0 : Seed)
def committee : Committee := ⟨1, 3, zeros 32, zeros 64, zeros 64, (upTo 4).map fun i => List.replicate 2592 (byte i),
  (upTo 4).map fun i => List.replicate 64 (byte i) ++ zeros 1504 ++ zeros sigBytes⟩
variable (τ : ℕ → Fq)
abbrev world : Oracles := oracles toy (table τ)

theorem sound : Sound (world τ) := sound_oracles _ (fun s h => ⟨trivial, by simp only [toy, zeros, h, List.length_append, List.length_replicate]⟩)
  (fun _ _ _ => (List.length_replicate ..).le) _
theorem getD_upTo {β : Type} (g : ℕ → β) {n i : ℕ} (h : i ∈ upTo n) (d : β) : ((upTo n).map g).getD (i - 1) d = g i := by
  obtain ⟨h1, h2⟩ := mem_upTo.1 h
  rw [List.getD_eq_getElem _ _ (by simp [upTo]; omega)]
  simp [upTo]; congr 1; omega
theorem all_eq : committee.all = upTo 4 := rfl
theorem link_eq {i : ℕ} (h : i ∈ upTo 4) : link i = List.replicate 64 (byte i) := by
  obtain ⟨h1, h2⟩ := mem_upTo.1 h
  rw [link, Circuit.nth, dif_pos (show i - 1 < setup.N by simp [setup, setupW]; omega)]
  simp [seeds, Nat.sub_add_cancel h1]
theorem linkKey_eq {i : ℕ} (h : i ∈ upTo 4) : committee.linkKey i = List.replicate 64 (byte i) ++ zeros 1504 := by
  rw [Committee.linkKey, committee, getD_upTo _ h, List.take_left' (by simp only [zeros, List.length_append, List.length_replicate])]
theorem kemSeed_eq {i : ℕ} (h : i ∈ upTo 4) : (world τ).linkKemSeed (link i) = List.replicate 64 (byte i) := by
  rw [link_eq h]
  simp only [oracles, Table.at, List.length_replicate, Nat.reducePow, Nat.reduceLT, dif_pos, table]
  exact List.ext_getElem (by simp) fun k h1 h2 => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
theorem byte_inj {i j : ℕ} (hi : i ∈ upTo 4) (hj : j ∈ upTo 4) (e : byte i = byte j) : i = j := by
  have := congrArg Fin.val e
  rwa [val_byte (by have := (mem_upTo.1 hi).2; omega), val_byte (by have := (mem_upTo.1 hj).2; omega)] at this
theorem works {x : Task} (i : ℕ) (purpose : String) (h : (text purpose).length ≤ 255) (what : Bytes) :
    Works (world τ) x me link fresh i purpose what := fun _ =>
  ⟨⟨h, trivial⟩, by simp only [Identity.sign, oracles, if_pos h, toy, zeros, List.length_replicate]⟩
theorem valid : committee.Valid (world τ) := by
  refine ⟨le_rfl, le_rfl, by decide, by decide, rfl, (List.nodup_range' ..).map_on fun i hi j hj e => byte_inj hi hj ?_,
    (List.nodup_range' ..).map_on fun i hi j hj e => byte_inj hi hj ?_, fun i hi => ⟨?_, ?_, trivial, by decide, trivial⟩⟩
  · exact (List.cons.inj (show byte i :: List.replicate 2591 _ = byte j :: List.replicate 2591 _ from e)).1
  · rw [linkKey_eq hi, linkKey_eq hj] at e
    exact (List.cons.inj (show byte i :: (List.replicate 63 _ ++ _) = byte j :: (List.replicate 63 _ ++ _) from e)).1
  · rw [committee, getD_upTo _ (n := 4) hi, List.length_replicate]
  · rw [committee, getD_upTo _ (n := 4) hi]; simp only [zeros, List.length_append, List.length_replicate]
theorem committed {x : Task} (h : x.who = committee) (v : x.Valid (world τ)) : Committed (world τ) x me link fresh := by
  refine ⟨v, ⟨.refl _, by rw [h]; decide⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i _ => works τ i _ (by decide) _⟩
  rw [h] at hi ⊢
  refine ⟨?_, by rw [kemSeed_eq τ hi, linkKey_eq hi]; rfl⟩
  rw [committee, getD_upTo _ (n := 4) hi]
  show _ = List.replicate 2592 (((link i).take 32).headD 0)
  rw [link_eq hi]; rfl
theorem headed (x : Task) (B : Batch) : Headed (world τ) x me link fresh B := fun i _ => works τ i _ (by decide) _
/-- No challenge is zero. -/
theorem not_zero : ∀ (P : Plan Fq) (V : Bytes), (V.length = 64 ∨ ∀ f, P ≠ .coin f) → ¬ Zero (world τ) V P
  | .sum v k, _, _ => not_zero (k v) _ (.inl ((sound τ).long.2.1 ..))
  | .coin f, V, h => by
    have l := h.resolve_right fun h => h f rfl
    rintro (e | e)
    · have := congrFun e 0
      simp [oracles, Table.at, l, table, Circuit.nth] at this
    · exact not_zero _ _ (.inl ((sound τ).long.2.1 ..)) e
  | .echo _, _, _ | .show .., _, _ | .tell .., _, _ | .lock _, _, _ | .ask _, _, _ | .store .., _, _ | .stop, _, _ => id
theorem through_const {P : List ℕ} (h : Points P) (ne : P ≠ []) (a : ℕ → Fq) (n : ℕ) :
    through P (P.map fun _ => (List.range n).map a) 0 n = (List.range n).map a := by
  refine List.map_congr_left fun c hc => ?_
  have := weights_eval h (P := C (a c)) (by simpa using List.length_pos_iff.2 ne) 0
  simp only [eval_C] at this
  rw [← List.map_prod_left_eq_zip, List.map_map, ← this]
  simp [Function.comp_def, List.getD_eq_getElem?_getD, List.mem_range.1 hc]
/-- The batch extracts the chosen values. -/
theorem clear_eq (x : Task) {B : Batch} (hl : B.listed = upTo 4) (hf : B.f = 1) (hs : B.sid.length = 64) (few : B.len ≤ 2 ^ 25) {t : ℕ}
    (ht : t / 3 < B.len) : clear (world τ) x link fresh B t = τ t := by
  have one : ∀ i ∈ upTo 4, through (B.seeded i) ((B.seeded i).map fun l =>
      B.stream (world τ) ((world τ).dealtKey (seedOf (world τ) x link fresh B i) B.sid i l) i l) 0 B.len = (List.range B.len).map (dealt τ i) := by
    intro i hi
    rw [← through_const (P := B.seeded i) (points_of_le ((hl ▸ List.nodup_range' .. : B.listed.Nodup).filter _) fun a ha => by
      have := (mem_upTo.1 (hl ▸ (List.mem_filter.1 ha).1)).2; omega) (by
      have := mem_upTo.1 hi
      simp only [Batch.seeded, hl, hf]
      obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals decide)]
    refine congrArg (through _ · _ _) (List.map_congr_left fun l _ => List.map_congr_left fun c hc => ?_)
    generalize hk : (world τ).dealtKey _ _ _ _ = k
    have lk : k.length = 32 := hk ▸ ((sound τ).short.2.2.2.2.2.1 ..).1
    have hc := List.mem_range.1 hc
    have at96 : (k ++ B.sid ++ word i ++ word l).getD 96 0 = byte i := by
      rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp [lk, hs])]
      simp [lk, hs, word, List.range_succ_eq_map]
    simp only [oracles, Table.at]
    rw [dif_pos (by simp [lk, hs, length_word]), Circuit.nth, dif_pos (by omega)]
    simp only [table, at96, val_byte (show i < 256 by have := (mem_upTo.1 hi).2; omega)]
  rw [clear, hl, List.map_congr_left one, hf, tape, ← List.map_prod_left_eq_zip, List.map_map]
  have two : (2 : Fq) * 2⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  have e : τ t = τ (3 * (t / 3) + t % 3) := by rw [Nat.div_add_mod]
  have h3 : (upTo 4).length - 1 = 3 := rfl
  simp only [h3, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
  rw [e, show upTo 4 = [1, 2, 3, 4] from rfl]
  generalize t / 3 = r
  obtain h | h | h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  all_goals simp [h, dealt]
  · linear_combination (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
  · linear_combination 2 * (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
  · linear_combination 5 * (τ (3 * r + 2) - 3 * τ (3 * r + 1)) * two
end Gyre.Party.Witness
