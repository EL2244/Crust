import Refine.Freshet.Proof.Carry.Marks
import Refine.Freshet.Proof.Carry.Sizes
/-! # The hashes of the specification read as the values of the model -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList first)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
namespace Oracle
variable {O O' : Oracles} {k : Mark} {g : Group} {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid own : Bytes} {pd : Dig} {sh : Shape}

/-! ## Hashes with a byte form -/
omit [Lock] in
theorem cover_read {b i c : ℕ} {op : Bytes} {p : Pad b} {v : Vals} (h : Reads O "freshet/cover" (sid ++ lotName i c ++ op) (zeros 64 ++ padBytes p, v)) :
    cover O sid i c op b = p := by
  rw [Prepare.cover, h.g, zeros, ← List.ofFn_const]; exact Refine.RangeKeys.Code.padOf_pad (fun _ => 0) p
omit [Lock] in
theorem draw_read {w₁ w₂ : Fin 6 → ℤ} {ws ws' : List ℕ} (h₁ : Uses w₁ ws) (h₂ : Uses w₂ ws') {i b n m : ℕ} {seed L : Bytes} {v : Vals}
    (h : Reads O "freshet/draw" (sid ++ lotName i b ++ seed) (L, v)) (hn : n = 4096 * ws.length * 5) (hm : m = n + 4096 * ws'.length * 6)
    (hL : m + 48 ≤ L.length) (hv : v.length = 17) :
    draw O sid i b seed w₁ w₂ = ⟨(Refine.Nilas.drawnVec 5 w₁ L 0, Refine.Nilas.drawnVec 6 w₂ L n), cut L m 48, v⟩ := by
  have e : ∀ n, bytesG O "freshet/draw" (sid ++ lotName i b ++ seed) n = first (L[·]!) n := fun n => by rw [bytesG, h.g]
  have eL := Refine.RangeKeys.Code.first_get L rfl
  unfold draw
  dsimp only
  rw [h₁.1, h₂.1, h.vals _ hv, ← hn, ← hm]
  refine congrArg₂ (Draw.mk · · v) ?_ ?_
  · rw [e, h₁.drawnVec _ (by omega), h₂.drawnVec _ (by omega)]
    conv_rhs => rw [← eL, h₁.drawnVec _ (by omega), h₂.drawnVec _ (by omega)]
  · rw [h.bytes_take hL, List.drop_take, Nat.add_sub_cancel_left, cut]
theorem commit_eq (ok : Y.Ok) (hk : Fair k) (i : Party Y) (b : Lot Y) (hb : b.val < Y.shape.keyLots) (op : Op) :
    let v : Dig × _root_.RangeKeys.Cover Y.G.toSetting := T (.commit (κ, i, b) op)
    commit (tabled a T κ sid own pd k) sid (i + 1) b (seedBytes (.ofFn op)) = (.ofFn v.1, v.2.1) := by
  have h := tabled_form (T := T) (a := a) (κ := κ) (sid := sid) (own := own) (pd := pd) ok hk (z := .commit (κ, i, b) op) (if_pos ⟨rfl, hb⟩)
  simp only [commit, h.gq, shown, fix_ofFn, Refine.RangeKeys.Bridge.ofFn_get]
/-- The vector, the opening in bytes and the opening in values of a lot. -/
theorem form_draw (ok : Y.Ok) (hk : Fair k) (hg : g.s = Y.s) (hsh : sh.keyLots = Y.shape.keyLots) (i : Party Y) (b : Lot Y) (σ : Op) :
    let v : (Fin 270336 → Fin 256) × Op := T (.draw (κ, i, b) σ)
    (Prepare.form (tabled a T κ sid own pd k) g sh sid (i + 1) b (seedBytes (.ofFn σ))).toDraw =
      ⟨Y.drawn b v.1, cut (.ofFn v.1) (Y.reads b) 48, .ofFn v.2⟩ := by
  have h := tabled_form (T := T) (a := a) (κ := κ) (sid := sid) (own := own) (pd := pd) ok hk (z := .draw (κ, i, b) σ) (if_pos rfl)
  intro v
  have l : (List.ofFn v.1).length = 270336 := List.length_ofFn
  unfold Prepare.form Setting.drawn Setting.reads
  rw [hsh, hg]
  split
  · exact draw_read (ws := [1, 7]) (ws' := [1, 3]) (by unfold Uses; decide) (by unfold Uses; decide) h (by decide) (by decide) (by rw [l]; decide) List.length_ofFn
  · exact draw_read (ws := [1, 7, 49, 346, 519]) (by unfold Uses; decide) (uses_last Y.s) h (by decide) (by simp) (by rw [l]; decide) List.length_ofFn
/-- A lot of an honest dealer under its marks. -/
theorem form_dealer (ok : Y.Ok) (hg : g.s = Y.s) (ha : g.a = a) (hsh : sh.keyLots = Y.shape.keyLots) (l : Party Y) (R : Fresh Y) (z : Joined)
    (req : Bytes) (b : Lot Y) : let o := outOf T a.2 κ l; let v := drawOf T κ l b
    Prepare.form (tabled a T κ z.session.sid own pd (dealerMark g T a κ l R z req)) g sh z.session.sid (l + 1) b
        (seedBytes (.ofFn ((coinsOf T κ l).seed b).1)) =
      ⟨⟨Y.drawn b v.1, cut (.ofFn v.1) (Y.reads b) 48, .ofFn v.2⟩,
        if b.val < Y.shape.keyLots then bodyBytes (o.bodies b).1 else padBytes (o.bodies b).2,
        if b.val < Y.shape.keyLots then .ofFn (o.cm b) else zeros 64⟩ := by
  intro o v
  have hk : Fair (dealerMark g T a κ l R z req) := (only_dealer _ _ _ _).mono
  have d := form_draw (T := T) (a := a) (κ := κ) (sid := z.session.sid) (own := own) (pd := pd) ok hk hg hsh l b ((coinsOf T κ l).seed b).1
  unfold Prepare.form at d ⊢
  rw [hsh] at d ⊢
  by_cases c : b.val < Y.shape.keyLots
  · simp only [if_pos c] at d ⊢
    rw [d, commit_eq ok hk l b c, ha]
    exact congrArg (fun u => Prepare.Lot.mk _ (bodyBytes u) _) ((add_comm ..).trans (by
      simp only [o, outOf, _root_.RangeKeys.content, if_pos c, Prod.fst_add]; rfl))
  · simp only [if_neg c] at d ⊢
    rw [d, ha]
    have e : ∀ n, n = Y.row.b → ∀ u, padBytes (Prepare.cover (tabled a T κ z.session.sid own pd (dealerMark g T a κ l R z req)) z.session.sid (l + 1) b
        (cut (.ofFn v.1) (Y.reads b) 48) n + ShortLived.enc n u) = padBytes (ShortLived.enc Y.row.b u + (padOf T κ l b).2.2) := by
      rintro _ rfl u
      rw [cover_read (tabled_hit hk (dealer_cover l R z req ok b)), add_comm]
    refine congrArg (fun u => Prepare.Lot.mk _ u _) ((e _ (hg ▸ ok.row.1.symm) _).trans ?_)
    simp only [o, outOf, _root_.RangeKeys.content, if_neg c, Prod.snd_add]; rfl
theorem table_eq (ok : Y.Ok) (hk : Fair k) (tb : Bytes) : bytesG (tabled a T κ sid own pd k) "freshet/table" (le 1 Y.s.n ++ tb) 64 =
    .ofFn (T (.g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))) : Dig) := 
  (tabled_form ok hk (z := .g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))) (by
    simp only [form]; rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, if_pos ⟨rfl, rfl⟩])).bytes List.length_ofFn
theorem digest_eq (ok : Y.Ok) (hk : Fair k) (tab M : Bytes) :
    digest (tabled a T κ sid own pd k) tab M = .ofFn (T (.g (.digest (tab ++ M))) : Dig) := 
  (tabled_form ok hk (z := .g (.digest (tab ++ M))) rfl).bytes List.length_ofFn
theorem multiplier_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (c : Fin 2) :
    multiplier (tabled a T κ sid own pd k) (.ofFn d) c = (T (.g (.mult d)) : Fin 2 → F) c := by
  have l : ∀ c : Fin 2, (List.ofFn (Y.coords ((T (.g (.mult d)) : Fin 2 → F) c))).length = 9 := fun _ => List.length_ofFn
  rw [multiplier, (tabled_form ok hk (z := .g (.mult d)) rfl).vals 0 (Refine.RangeKeys.Bridge.flatten_length _ l), ← ok.coords ((T (.g (.mult d)) : Fin 2 → F) c)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.zero_add, ← Refine.RangeKeys.Bridge.flatten_get _ l c (Finset.mem_range.1 hj)]; rfl
theorem spice_eq (hk : Fair k) : spice (tabled a T κ sid own pd k) = spice Y.O := (tabled_fixed hk).spice
theorem tag_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (b : Bool) (i j : Party Y) (y : F) :
    tag (tabled a T κ sid own pd k) (.ofFn d) b.toNat (spice Y.O own b.toNat (.ofFn d)) (i + 1) (j + 1) y =
      .ofFn (T (.g (.tag d b i j y)) : Fin 10 → Fin 256) := (tabled_form ok hk (z := .g (.tag d b i j y)) rfl).bytes List.length_ofFn
theorem check_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (i : Party Y) (y : F) :
    Spec.check (tabled a T κ sid own pd k) (.ofFn d) 0 (i + 1) y = .ofFn (T (.g (.check d i y)) : Fin 32 → Fin 256) := 
  (if_pos rfl).trans ((tabled_form ok hk (z := .g (.check d i y)) rfl).bytes List.length_ofFn)
theorem key_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (i : Party Y) (y : F) :
    Spec.check (tabled a T κ sid own pd k) (.ofFn d) 1 (i + 1) y = .ofFn (T (.g (.key d i y)) : Fin 24 → Fin 256) := 
  (if_neg one_ne_zero).trans ((tabled_form ok hk (z := .g (.key d i y)) rfl).bytes List.length_ofFn)
theorem salt_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (φ : Fin (Y.s.f + 1) → F) :
    Spec.salt (tabled a T κ sid own pd k) (.ofFn d) (.ofFn φ) = .ofFn (T (.g (.salt d φ)) : Fin 48 → Fin 256) := 
  (tabled_form ok hk (z := .g (.salt d φ)) rfl).bytes List.length_ofFn
theorem pad_eq (ok : Y.Ok) (hk : Fair k) (d : Dig) (i : Party Y) (y : F) :
    Spec.pad (tabled a T κ sid own pd k) (.ofFn d) (i + 1) y Y.s.width = .ofFn (T (.g (.pad d i y)) : Dealing.Share Y.G) := 
  (tabled_form ok hk (z := .g (.pad d i y)) rfl).vals 0 (List.length_ofFn.trans width_eq)
/-- A vote's check, spice, row and tags. -/
theorem ballot_eq (ok : Y.Ok) (hk : Fair k) (h : Holding) (τ : Table) (hτ : τ.s = Y.s) (l : Party Y) (hl : h.me = l + 1) (b : Bool) (d : Dig)
    (row column : List F) : h.ballot (tabled a T κ sid (cut h.bytes 65 32) pd k) τ b.toNat (.ofFn d) row column =
      (if b then .ofFn (T (.g (.key d l (τ.across column 0))) : Fin 24 → Fin 256) else .ofFn (T (.g (.check d l (τ.across column 0))) : Fin 32 → Fin 256)) ++
        spice Y.O (cut h.bytes 65 32) b.toNat (.ofFn d) ++ encs row ++
        (List.ofFn fun j : Party Y => .ofFn (T (.g (.tag d b l j (τ.across column (j + 1)))) : Fin 10 → Fin 256)).flatten := by
  unfold Holding.ballot
  dsimp only
  rw [spice_eq hk, hl, hτ, Setting.parties, List.range'_eq_map_range, List.flatMap_map, Refine.RangeKeys.Bridge.flatMap_range]
  congr 1
  · cases b
    · exact congrArg (· ++ _ ++ _) (check_eq ok hk d l _)
    · exact congrArg (· ++ _ ++ _) (key_eq ok hk d l _)
  · exact congrArg _ (congrArg _ (funext fun j => by rw [add_comm 1]; exact tag_eq ok hk d b l j _))

/-! ## Marked hashes -/
omit [Lock] in
theorem listed_read {i c : ℕ} {master r : Bytes} {v : Vals} (h : Reads O "freshet/listed" (sid ++ lotName i c ++ master) (r, v)) (hr : r.length = 48)
    (op : Bytes) : listed O sid i c master op = List.zipWith (· ^^^ ·) r op := by rw [listed, h.bytes hr]
omit [Lock] in
theorem stream_read {i l n : ℕ} {secret u : Bytes} {v : Vals} (h : Reads O "freshet/stream" (pair sid i l ++ secret) (u, v)) (hn : v.length = n) :
    stream O sid i l secret n = v := h.vals 0 hn
omit [Lock] in
theorem columnPad_read {n : ℕ} {key u : Bytes} {v : Vals} (h : Reads O "freshet/column" key (u, v)) (hn : v.length = n) : columnPad O key n = v := h.vals 0 hn
omit [Lock] in
theorem parcelDig_read {key pc : Bytes} {d : Dig} {v : Vals} (h : Reads O "freshet/parcel" (key ++ pc) (.ofFn d, v)) : parcelDig O key pc = .ofFn d := h.bytes List.length_ofFn
omit [Lock] in
theorem sieve_take (hs : sid.length = 64) (i l : ℕ) (secret : Bytes) : (sieve O sid i l secret).take 66 = pair sid i l :=
  List.take_left' (by simp [pair, hs])
theorem leaves_grain (ok : Y.Ok) (κ : Fin Y.U) (e : Link Y) (i m : Party Y) (b : Lot Y) :
    e.leaves i m "freshet/grain" (sieve Y.O e.sid (i + 1) (m + 1) e.secret ++ be 2 b) = some (.ofFn (e.grain b), []) :=
  any_hit ⟨_, List.mem_flatMap.2 ⟨b, List.mem_finRange _, List.mem_cons_self⟩, on_eq⟩ fun k hk y c => by
    obtain ⟨b', -, hk⟩ := List.mem_flatMap.1 hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · have := lots_le ok κ; have := b.isLt; have := b'.isLt
      obtain ⟨-, u, rfl⟩ := on_some.1 c
      rw [show b' = b from Fin.ext (be_inj (n := 2) (a := b') (b := b) (u := []) (v := []) (by omega) (by omega) (by simpa using u.symm)).1]
    · exact absurd (on_some.1 c).1 (by decide)
theorem leaves_leaf (e : Link Y) (i m : Party Y) (b : Lot Y) (u : Bytes) :
    e.leaves i m "freshet/leaf" (pair e.sid (i + 1) (m + 1) ++ (.ofFn (e.grain b) ++ u)) =
      some (.ofFn (e.leaf (((List.finRange Y.lots).find? (e.grain · = e.grain b)).getD b)), []) := by
  unfold Link.leaves Mark.any
  have hb := List.mem_finRange b
  generalize List.finRange Y.lots = L at *
  induction L with
  | nil => cases hb
  | cons c L ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, List.findSome?_cons,
      (only_on (M := ["freshet/grain"]) _ _).off "freshet/leaf" _, List.findSome?_cons, List.find?_cons]
    by_cases h : e.grain c = e.grain b
    · rw [on_hit (by rw [h, ← List.append_assoc]; exact List.prefix_append ..), decide_eq_true h]; rfl
    · rw [show Mark.on "freshet/leaf" _ _ "freshet/leaf" _ = none from if_neg fun p => h (by
        obtain ⟨r, p⟩ := p.2
        rw [List.append_assoc, List.append_cancel_left_eq] at p
        exact (ofFn_inj p).1), decide_eq_false h]
      exact ih ((List.mem_cons.1 hb).resolve_left fun p => h (p ▸ rfl))
/-- The leaves on a link between honest parties: each lot gets the leaf of the first lot with its salt. -/
def leafBytes (e : Link Y) : Bytes :=
  (List.finRange Y.lots).flatMap fun b => .ofFn (e.leaf (((List.finRange Y.lots).find? (e.grain · = e.grain b)).getD b))
theorem leaves_read (ok : Y.Ok) (κ : Fin Y.U) (hl : sh.lots g = Y.lots) (e : Link Y) (i m : Party Y) (hs : e.sid.length = 64)
    (h : ∀ s x y, e.leaves i m s x = some y → Reads O s x y) (high : Vals) : let key := sieve Y.O e.sid (i + 1) (m + 1) e.secret
    leaves O g sh key high = leafBytes e ∧ ∀ b : Lot Y, salted O g key high b = .ofFn (e.grain b) ++ pack (cut high (g.s.width * b) g.s.width) := by
  intro key
  have s : ∀ b : Lot Y, salted O g key high b = .ofFn (e.grain b) ++ pack (cut high (g.s.width * b) g.s.width) := fun b => by
    rw [salted, (h _ _ _ (leaves_grain ok κ e i m b)).bytes List.length_ofFn]
  refine ⟨?_, s⟩
  rw [leaves, hl, leafBytes, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun b _ => ?_
  rw [s, sieve_take hs, leaf, (h _ _ _ (leaves_leaf e i m b _)).bytes List.length_ofFn]
theorem leaves_tabled (hk : Fair k) {e : Link Y} {i m : Party Y} (h : Covers k (e.leaves i m)) :
    ∀ s x y, e.leaves i m s x = some y → Reads (tabled a T κ sid own pd k) s x y := fun _ _ _ c => tabled_hit hk (h _ _ _ c)
theorem leaves_marked (hk : Fair k) {e : Link Y} {i m : Party Y} (h : Covers k (e.leaves i m)) :
    ∀ s x y, e.leaves i m s x = some y → Reads (marked O k) s x y := fun _ _ _ c => marked_hit hk (h _ _ _ c)
omit [Lock] in
/-- Leaves and salts under a key read inputs behind its first 66 bytes alone. -/
theorem leaves_same {key : Bytes} (h : ∀ s ∈ ["freshet/grain", "freshet/leaf"], ∀ x, key.take 66 <+: x → SameAt O O' s x) :
    leaves O g sh key = leaves O' g sh key ∧ salted O g key = salted O' g key := by
  have s : salted O g key = salted O' g key := funext₂ fun high b => by
    rw [salted, salted, (h _ (by decide) _ ((List.take_prefix ..).trans (List.prefix_append ..))).bytes]
  refine ⟨funext fun high => List.flatMap_congr fun b _ => ?_, s⟩
  rw [s, leaf, leaf, (h _ (by decide) _ (List.prefix_append ..)).bytes]

end Oracle
end Refine.Freshet.Whole
