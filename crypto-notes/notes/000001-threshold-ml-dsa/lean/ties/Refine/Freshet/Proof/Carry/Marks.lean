import Refine.Freshet.Proof.Carry.Agree
import Refine.Freshet.Proof.Carry.Forms
import Refine.Freshet.Proof.Carry.Values
/-! # What marked, based and tabled oracles answer, and what the marks of the game name -/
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
variable {O : Oracles} {k k' : Mark} {s : String} {x : Bytes} {y : Bytes × Vals} {M S : List String}
  {g : Group} {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid own : Bytes} {pd : Dig}

/-- The labels that marks answer, and the labels of byte forms. -/
def markLabels : List String := ["freshet/dealer", "freshet/weights", "freshet/cover", "freshet/listed", "freshet/stream",
  "freshet/grain", "freshet/leaf", "freshet/parcel", "freshet/column"]
def formLabels : List String := ["freshet/commit", "freshet/draw", "freshet/table", "freshet/digest", "freshet/multipliers",
  "freshet/tag", "freshet/check", "freshet/key", "freshet/salt", "freshet/pad"]
/-- The labels that every call answers by the fixed functions. -/
def fixedLabels : List String := ["freshet/once", "freshet/ek", "freshet/session", "freshet/join", "freshet/kem", "freshet/request",
  "freshet/link", "freshet/sieve", "freshet/echo", "freshet/stamp", "freshet/root", "freshet/digests", "freshet/back",
  "freshet/header", "freshet/deal", "freshet/plan", "freshet/spins", "freshet/coins", "freshet/spares", "freshet/spot",
  "freshet/members", "freshet/spice"]
/-- All labels but that of the seed of the matrix. -/
def allLabels : List String := fixedLabels ++ markLabels ++ formLabels
/-- The mark answers under the labels M alone. -/
def Only (k : Mark) (M : List String) : Prop := ∀ s x, (k s x).isSome → s ∈ M
abbrev Fair (k : Mark) : Prop := Only k markLabels
/-- The mark k gives each answer of k'. -/
def Covers (k k' : Mark) : Prop := ∀ s x y, k' s x = some y → k s x = some y

omit [Lock] in
set_option maxRecDepth 20000 in
theorem label_inj {s s' : String} (h : s ∈ "freshet/rho" :: allLabels) (h' : s' ∈ "freshet/rho" :: allLabels) (e : label s = label s') :
    s = s' :=
  have plain : ("freshet/rho" :: allLabels).all (·.toList.all (·.toNat < 256)) = true := by decide
  have p := fun s h c hc => of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 plain s h) c hc)
  label_plain (p s h) (p s' h') e

/-! ## Marks -/
section Marks
omit [Lock]
theorem Only.mono (h : Only k M) (hM : M ⊆ S := by decide) : Only k S := fun s x c => hM (h s x c)
theorem Only.off (h : Only k M) (s : String) (x : Bytes) (hs : s ∉ M := by decide) : k s x = none := Option.not_isSome_iff_eq_none.1 fun c => hs (h s x c)
theorem only_none : Only (fun _ _ => none) M := fun _ _ c => absurd c Bool.false_ne_true
theorem only_on (p : Bytes → Prop) (y) (hs : s ∈ M := by decide) : Only (.on s p y) M := fun s' x c => by
  unfold Mark.on at c
  split at c
  · rename_i h; exact h.1 ▸ hs
  · cases c
theorem only_or (h : Only k M) (h' : Only k' M) : Only (k.or k') M := fun s x c => by
  rw [Mark.or, Option.isSome_or, Bool.or_eq_true] at c; exact c.elim (h s x) (h' s x)
theorem only_any {l : List Mark} (h : ∀ k ∈ l, Only k M) : Only (.any l) M := fun s x c => by
  obtain ⟨k, hk, c⟩ := List.findSome?_isSome_iff.1 c; exact h k hk s x c
theorem on_hit {p : Bytes → Prop} (h : p x) : Mark.on s p y s x = some y := if_pos ⟨rfl, h⟩
theorem on_eq : Mark.on s (· = x) y s x = some y := if_pos ⟨rfl, rfl⟩
theorem on_some {s' : String} {p : Bytes → Prop} {y'} : Mark.on s p y s' x = some y' ↔ s' = s ∧ p x ∧ y' = y := by
  unfold Mark.on
  split
  · rename_i h; simp [h, eq_comm]
  · rename_i h; simp only [reduceCtorEq, false_iff]; exact fun c => h ⟨c.1, c.2.1⟩
theorem any_none {l : List Mark} : Mark.any l s x = none ↔ ∀ k ∈ l, k s x = none := List.findSome?_eq_none_iff
theorem any_some {l : List Mark} (h : Mark.any l s x = some y) : ∃ k ∈ l, k s x = some y := List.exists_of_findSome?_eq_some h
/-- If one mark of the list answers, and the list gives no other answer than y, it gives y. -/
theorem any_of {l : List Mark} (hk : k ∈ l) {y'} (h : k s x = some y') (h' : ∀ y', Mark.any l s x = some y' → y' = y) : Mark.any l s x = some y := by
  cases e : Mark.any l s x with
  | none => rw [any_none.1 e k hk] at h; cases h
  | some u => rw [h' u e]
/-- If one mark of the list gives y, and none gives another answer, the list gives y. -/
theorem any_hit {l : List Mark} (h : ∃ k ∈ l, k s x = some y) (h' : ∀ k ∈ l, ∀ y', k s x = some y' → y' = y) : Mark.any l s x = some y :=
  have ⟨_, hk, e⟩ := h
  any_of hk e fun y' c => have ⟨k, hk, c⟩ := any_some c; h' k hk y' c
theorem covers_refl : Covers k k := fun _ _ _ h => h
theorem marked_rest : Rest (marked O k) O := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wide_hit (hk : Only k ("freshet/rho" :: allLabels)) (e : k s x = some y) : Reads (marked O k) s x y := by
  obtain ⟨a, b, c⟩ := marked_reads (O := O) (x := x) fun s' l c => label_inj (hk s' x c) (hk s x (by rw [e]; rfl)) l
  rw [e] at a b c; exact ⟨a, b, c⟩
theorem wide_miss (hk : Only k ("freshet/rho" :: allLabels)) (e : k s x = none) (hs : s ∈ "freshet/rho" :: allLabels) :
    SameAt (marked O k) O s x := by
  obtain ⟨a, b, c⟩ := marked_reads (O := O) (x := x) fun s' l c => label_inj (hk s' x c) hs l
  rw [e] at a b c; exact ⟨a, b, c⟩
theorem labels_apart : (∀ s ∈ fixedLabels ++ markLabels, s ∉ formLabels) ∧ (∀ s ∈ fixedLabels ++ formLabels, s ∉ markLabels) ∧
    "freshet/rho" ∉ allLabels := by decide +kernel
theorem marked_hit (hk : Fair k) (e : k s x = some y) : Reads (marked O k) s x y := wide_hit hk.mono e
theorem marked_miss (hk : Fair k) (e : k s x = none) (hs : s ∈ allLabels := by decide) : SameAt (marked O k) O s x :=
  wide_miss hk.mono e (List.mem_cons_of_mem _ hs)
theorem marked_agree (hk : Only k M) (S : List String) (hS : M ⊆ markLabels ∧ ∀ s ∈ S, s ∈ allLabels ∧ s ∉ M := by decide) :
    Agree (marked O k) O S :=
  ⟨fun s c x => marked_miss (hk.mono hS.1) (hk.off s x (hS.2 s c).2) (hS.2 s c).1, marked_rest⟩
end Marks

theorem only_leaves (e : Link Y) (i m : Party Y) : Only (e.leaves i m) ["freshet/grain", "freshet/leaf"] := only_any fun k hk => by
  obtain ⟨b, -, hk⟩ := List.mem_flatMap.1 hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact only_on _ _
theorem only_stream (sid secret : Bytes) (i m : Party Y) (v : Vals) : Only (streamMark sid secret i m v) ["freshet/stream"] := only_on _ _
theorem only_weights (w : Dealing.Weights Y.G) : Only (weightMark w) ["freshet/weights"] := only_on _ _
theorem only_pads (keys : List Bytes) (pads : Party Y → Option Vals) : Only (padMark keys pads) ["freshet/column"] := only_any fun k hk => by
  obtain ⟨j, -, hk⟩ := List.mem_filterMap.1 hk
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact only_on _ _
theorem only_corrupt (i l : Party Y) (t : Notes Y) (key front pc : Bytes) :
    Only (corruptMark g T κ i l t key front pc) ["freshet/parcel", "freshet/weights"] := only_or (only_on _ _) (only_weights _).mono
/-- The answers of a dealer's marks. -/
theorem dealer_cases {l : Party Y} {R : Fresh Y} {z : Joined} {req : Bytes} (h : dealerMark g T a κ l R z req s x = some y) :
    let sid := z.session.sid; let secret := secretsOf g z req R
    (s = "freshet/dealer" ∧ y = (.ofFn R.coins, freshOf T κ l)) ∨
    (s = "freshet/weights" ∧ y = ([], weightVals (T (.weights κ l (outOf T a.2 κ l).hd)))) ∨
    (∃ b : Lot Y, s = "freshet/cover" ∧ x = sid ++ lotName (l + 1) b ++ cut (.ofFn (drawOf T κ l b).1) (Y.reads b) 48 ∧
      y = (zeros 64 ++ padBytes (padOf T κ l b).2.2, [])) ∨
    (∃ b : Lot Y, s = "freshet/listed" ∧ x = sid ++ lotName (l + 1) b ++ seedBytes (.ofFn (coinsOf T κ l).master.1) ∧ y = (.ofFn (R.hide b), [])) ∨
    (∃ m : Party Y, s = "freshet/stream" ∧ x = pair sid (l + 1) (m + 1) ++ secret m ∧ y = ([], streamsOf g T κ l R m)) ∨
    ∃ m ∉ Y.C, Link.leaves ⟨sid, [], [], secret m, R.grain m, R.leaf m⟩ l m s x = some y := by
  obtain ⟨k, hk, h⟩ := any_some h
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | ⟨b, -, rfl | rfl⟩ | ⟨m, -, rfl | hk⟩
  · exact .inl ⟨(on_some.1 h).1, (on_some.1 h).2.2⟩
  · exact .inr (.inl ⟨(on_some.1 h).1, (on_some.1 h).2.2⟩)
  · exact .inr (.inr (.inl ⟨b, on_some.1 h⟩))
  · exact .inr (.inr (.inr (.inl ⟨b, on_some.1 h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨m, on_some.1 h⟩))))
  · split at hk
    · cases hk
    · exact .inr (.inr (.inr (.inr (.inr ⟨m, ‹_›, List.mem_singleton.1 hk ▸ h⟩))))
theorem only_dealer (l : Party Y) (R : Fresh Y) (z : Joined) (req : Bytes) : Only (dealerMark g T a κ l R z req)
    ["freshet/dealer", "freshet/weights", "freshet/cover", "freshet/listed", "freshet/stream", "freshet/grain", "freshet/leaf"] := fun s x c => by
  obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 c
  rcases dealer_cases c with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨m, -, c⟩
  iterate 5 decide
  exact (only_leaves _ l m).mono (by decide) s x (by rw [c]; rfl)
/-- The marks of a receiver of an honest dealing. -/
theorem only_taker (e : Link Y) (i l : Party Y) (v : Vals) (w : Dealing.Weights Y.G) :
    Only (.any [streamMark e.sid e.secret i l v, e.leaves i l, weightMark w])
      ["freshet/stream", "freshet/grain", "freshet/leaf", "freshet/weights"] := only_any fun k hk => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  exacts [(only_stream _ _ _ _ _).mono, (only_leaves _ _ _).mono, (only_weights _).mono]
/-- The marks of a party that shows leaves. -/
theorem only_shower (E : Party Y → Option (Link Y)) (l : Party Y) :
    Only (.any ((List.finRange Y.s.n).filterMap fun j => (E j).map (·.leaves j l))) ["freshet/grain", "freshet/leaf"] := only_any fun k hk => by
  obtain ⟨j, -, hk⟩ := List.mem_filterMap.1 hk
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact only_leaves _ _ _

/-! ## The based and the tabled oracles -/
theorem only_rho : Only (fun s _ => if s = "freshet/rho" then some (.ofFn a.1, []) else none) ("freshet/rho" :: allLabels) := fun s _ c => by
  dsimp only at c
  split at c
  · exact ‹s = _› ▸ List.mem_cons_self
  · cases c
theorem based_same (hs : s ∈ allLabels) : SameAt (based Y a) Y.O s x :=
  have h := wide_miss (O := Y.O) (x := x) (only_rho (a := a)) (if_neg fun c : s = "freshet/rho" => labels_apart.2.2 (c ▸ hs)) (List.mem_cons_of_mem _ hs)
  ⟨h.g, h.gq, h.values⟩
theorem based_agree (S : List String) (hS : S ⊆ allLabels := by decide) : Agree (based Y a) Y.O S :=
  ⟨fun _ c _ => based_same (hS c), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem based_rho (x : Bytes) : fix 32 (bytesG (based Y a) "freshet/rho" x 32) = a.1 := by
  have h := wide_hit (O := Y.O) (s := "freshet/rho") (x := x) (only_rho (a := a)) (if_pos rfl)
  rw [(Reads.mk (O := based Y a) h.g h.gq h.values).bytes List.length_ofFn, fix_ofFn]
theorem based_mat : (based Y a).mat a.1 = a.2 := if_pos rfl
theorem tabled_rest : Rest (tabled a T κ sid own pd k) Y.O := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem tabled_h (x : Bytes) : (tabled a T κ sid own pd k).h x = T (.h x) := rfl
/-- The answers of the table at byte forms, as a mark. -/
def formMark (T : Y.Table) (κ : Fin Y.U) (sid own : Bytes) (pd : Dig) : Mark :=
  fun s x => if h : ∃ z, form κ sid own pd z = some (s, x) then some (shown h.choose (T h.choose)) else none
theorem form_label {z : Point Y.G} (e : form κ sid own pd z = some (s, x)) : s ∈ formLabels := by
  rcases form_cases e with ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, -, rfl, -⟩ | ⟨-, rfl⟩ | ⟨_, -, rfl, -⟩ |
    ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ <;> decide
theorem only_form : Only (formMark T κ sid own pd) formLabels := fun s x c => by
  unfold formMark at c
  split at c
  · rename_i h; exact form_label h.choose_spec
  · cases c
theorem both_hit (hk : Fair k) (e : (k.or (formMark T κ sid own pd)) s x = some y) : Reads (tabled a T κ sid own pd k) s x y :=
  have h := wide_hit (O := based Y a) (only_or hk.mono only_form.mono) e; ⟨h.g, h.gq, h.values⟩
theorem both_miss (hk : Fair k) (e : (k.or (formMark T κ sid own pd)) s x = none) (hs : s ∈ allLabels) :
    SameAt (tabled a T κ sid own pd k) Y.O s x :=
  have h := (wide_miss (O := based Y a) (only_or hk.mono only_form.mono) e (List.mem_cons_of_mem _ hs)).trans (based_same hs)
  ⟨h.g, h.gq, h.values⟩
theorem tabled_hit (hk : Fair k) (e : k s x = some y) : Reads (tabled a T κ sid own pd k) s x y := both_hit hk (by rw [Mark.or, e]; rfl)
theorem tabled_form (ok : Y.Ok) (hk : Fair k) {z : Point Y.G} (e : form κ sid own pd z = some (s, x)) :
    Reads (tabled a T κ sid own pd k) s x (shown z (T z)) := both_hit hk (by
  have ex : ∃ z, form κ sid own pd z = some (s, x) := ⟨z, e⟩
  rw [Mark.or, hk.off s x (labels_apart.2.1 s (List.mem_append_right _ (form_label e))), Option.none_or, formMark, dif_pos ex]
  exact congrArg (fun z => some (shown z (T z))) (form_inj ok ex.choose_spec e))
theorem tabled_miss (hk : Fair k) (e : k s x = none) (hs : s ∈ fixedLabels ++ markLabels := by decide) :
    SameAt (tabled a T κ sid own pd k) Y.O s x :=
  both_miss hk (by rw [Mark.or, e, only_form.off s x (labels_apart.1 s hs)]; rfl) (List.mem_append_left _ hs)
theorem tabled_formless (hk : Fair k) (hs : s ∈ formLabels) (e : ∀ z, form (Y := Y) κ sid own pd z ≠ some (s, x)) :
    SameAt (tabled a T κ sid own pd k) Y.O s x := both_miss hk (by
  rw [Mark.or, hk.off s x (labels_apart.2.1 s (List.mem_append_right _ hs)), formMark, dif_neg (not_exists.2 e)]; rfl) (List.mem_append_right _ hs)
/-- Off its marks and the byte forms, a call reads the fixed functions. -/
theorem tabled_agree (hk : Only k M) (S : List String) (hS : M ⊆ markLabels ∧ ∀ s ∈ S, s ∈ fixedLabels ++ markLabels ∧ s ∉ M := by decide) :
    Agree (tabled a T κ sid own pd k) Y.O S :=
  ⟨fun s c x => tabled_miss (hk.mono hS.1) (hk.off s x (hS.2 s c).2) (hS.2 s c).1, tabled_rest⟩
theorem tabled_fixed (hk : Fair k) : Agree (tabled a T κ sid own pd k) Y.O fixedLabels :=
  tabled_agree hk _ ⟨List.Subset.refl _, fun s c => ⟨List.mem_append_left _ c, labels_apart.2.1 s (List.mem_append_left _ c)⟩⟩
/-- Off the byte forms, the table plays no part. -/
theorem tabled_marked (hk : Fair k) : Agree (tabled a T κ sid own pd k) (marked Y.O k) (fixedLabels ++ markLabels) :=
  ⟨fun s c x => by
    cases e : k s x with
    | none => exact (tabled_miss hk e c).trans (marked_miss hk e (List.mem_append_left _ c)).symm
    | some y => exact (tabled_hit hk e).same (marked_hit hk e), tabled_rest.trans marked_rest.symm⟩
/-- On the byte forms, the marks play no part. -/
theorem tabled_forms (hk : Fair k) (hk' : Fair k') : Agree (tabled a T κ sid own pd k) (tabled a T κ sid own pd k') (fixedLabels ++ formLabels) :=
  ⟨fun s c x => by
    have m : s ∈ allLabels := (List.mem_append.1 c).elim (fun c => List.mem_append_left _ (List.mem_append_left _ c)) (List.mem_append_right _)
    have e1 := hk.off s x (labels_apart.2.1 s c); have e2 := hk'.off s x (labels_apart.2.1 s c)
    cases e : formMark T κ sid own pd s x with
    | none => exact (both_miss hk (by rw [Mark.or, e1, e]; rfl) m).trans (both_miss hk' (by rw [Mark.or, e2, e]; rfl) m).symm
    | some y => exact (both_hit hk (y := y) (by rw [Mark.or, e1, e]; rfl)).same (both_hit hk' (by rw [Mark.or, e2, e]; rfl)),
    tabled_rest.trans tabled_rest.symm⟩
/-- The oracles of a call are based, or tabled under the name of the session with fair marks. -/
theorem for_cases (t : State Y) (l : Party Y) (R : Fresh Y) (z : Local) (c : Ask) : oraclesFor g T a t κ l R z c = based Y a ∨
    ∃ own pd k, Fair k ∧ oraclesFor g T a t κ l R z c = tabled a T κ (t.notes κ l).sid own pd k := by
  unfold oraclesFor
  dsimp only
  split
  · exact .inr ⟨_, _, _, (only_dealer _ _ _ _).mono, rfl⟩
  · refine .inr ⟨_, _, _, ?_, rfl⟩
    split
    · split
      · exact (only_corrupt _ _ _ _ _ _).mono
      · cases (t.notes κ _).links l
        exacts [only_none, (only_taker _ _ _ _ _).mono]
    · exact only_none
  · exact .inr ⟨_, _, _, (only_pads _ _).mono, rfl⟩
  · exact .inr ⟨_, _, _, (only_shower (fun j => (t.notes κ j).links l) l).mono, rfl⟩
  · exact .inr ⟨_, _, _, (only_pads _ _).mono, rfl⟩
  · exact .inr ⟨_, _, _, only_none, rfl⟩
  · exact .inl rfl
theorem for_fixed (t : State Y) (l : Party Y) (R : Fresh Y) (z : Local) (c : Ask) : Agree (oraclesFor g T a t κ l R z c) Y.O fixedLabels := by
  rcases for_cases (g := g) (T := T) (a := a) (κ := κ) t l R z c with e | ⟨_, _, _, hk, e⟩ <;> rw [e]
  exacts [based_agree _, tabled_fixed hk]

/-! ## What the marks of the game name -/
/-- The leaves of a link answer inputs behind its names alone. -/
theorem leaves_prefix {e : Link Y} {i m : Party Y} (h : e.leaves i m s x = some y) : pair e.sid (i + 1) (m + 1) <+: x := by
  obtain ⟨k, hk, h⟩ := any_some h
  obtain ⟨b, -, hk⟩ := List.mem_flatMap.1 hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · rw [(on_some.1 h).2.1, sieve, List.append_assoc]; exact List.prefix_append ..
  · exact (List.prefix_append ..).trans (on_some.1 h).2.1
theorem pads_hit {keys : List Bytes} {pads : Party Y → Option Vals} {j : Party Y} {v : Vals} (h : pads j = some v)
    (one : ∀ j' v', pads j' = some v' → keys[j'.val]! = keys[j.val]! → v' = v) : padMark keys pads "freshet/column" keys[j.val]! = some ([], v) :=
  any_hit ⟨_, List.mem_filterMap.2 ⟨j, List.mem_finRange _, by rw [h]; rfl⟩, on_eq⟩ fun k hk y c => by
    obtain ⟨j', -, hk⟩ := List.mem_filterMap.1 hk
    obtain ⟨v', hv, rfl⟩ := Option.map_eq_some_iff.1 hk
    rw [(on_some.1 c).2.2, one j' v' hv (on_some.1 c).2.1.symm]
theorem pads_miss {keys : List Bytes} {pads : Party Y → Option Vals} (h : ∀ j, (pads j).isSome → keys[j.val]! ≠ x) :
    padMark keys pads "freshet/column" x = none := any_none.2 fun k hk => by
  obtain ⟨j, -, hk⟩ := List.mem_filterMap.1 hk
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact if_neg fun c => h j (by rw [hv]; rfl) c.2.symm
theorem corrupt_parcel (i l : Party Y) (t : Notes Y) (key front pc : Bytes) :
    corruptMark g T κ i l t key front pc "freshet/parcel" (key ++ pc) = some (.ofFn (rootOf g T κ i l t pc), []) := by
  rw [corruptMark, Mark.or, on_eq]; rfl
theorem corrupt_weights (i l : Party Y) (t : Notes Y) (key front pc x : Bytes) : corruptMark g T κ i l t key front pc "freshet/weights" x =
    some ([], weightVals (T (.weights κ i (T (headerPoint g κ i front))))) := by
  rw [corruptMark, Mark.or, (only_on (M := ["freshet/parcel"]) _ _).off "freshet/weights" x, weightMark, on_hit trivial]; rfl
section Taker
variable (e : Link Y) (i l : Party Y) (v : Vals) (w : Dealing.Weights Y.G)
theorem taker_stream : Mark.any [streamMark e.sid e.secret i l v, e.leaves i l, weightMark w] "freshet/stream"
    (pair e.sid (i + 1) (l + 1) ++ e.secret) = some ([], v) := by
  rw [Mark.any, List.findSome?_cons, streamMark, on_eq]
theorem taker_weights (x : Bytes) :
    Mark.any [streamMark e.sid e.secret i l v, e.leaves i l, weightMark w] "freshet/weights" x = some ([], weightVals w) := by
  rw [Mark.any, List.findSome?_cons, (only_stream _ _ _ _ _).off "freshet/weights" x, List.findSome?_cons, (only_leaves _ _ _).off "freshet/weights" x,
    List.findSome?_cons, weightMark, on_hit trivial]
theorem taker_leaves : Covers (.any [streamMark e.sid e.secret i l v, e.leaves i l, weightMark w]) (e.leaves i l) := fun s x y c => by
  have m := only_leaves e i l s x (by rw [c]; rfl)
  rw [Mark.any, List.findSome?_cons, (only_stream _ _ _ _ _).off s x (by revert m; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> decide),
    List.findSome?_cons, c]
end Taker
theorem pair_prefix (ok : Y.Ok) {sid sid' : Bytes} (hs : sid.length = sid'.length) {i m i' m' : Party Y}
    (h : pair sid (i + 1) (m + 1) <+: x) (h' : pair sid' (i' + 1) (m' + 1) <+: x) : i = i' ∧ m = m' := by
  obtain ⟨u, e⟩ := h; obtain ⟨u', e'⟩ := h'
  have := pair_inj ok hs (e.trans e'.symm)
  exact ⟨this.2.1, this.2.2.1⟩
theorem shower_leaves (ok : Y.Ok) {E : Party Y → Option (Link Y)} (hE : ∀ j, ∀ e ∈ E j, e.sid.length = 64) (l : Party Y) {j : Party Y} {e : Link Y}
    (he : E j = some e) : Covers (.any ((List.finRange Y.s.n).filterMap fun j => (E j).map (·.leaves j l))) (e.leaves j l) := fun s x y c =>
  any_hit ⟨_, List.mem_filterMap.2 ⟨j, List.mem_finRange _, by rw [he]; rfl⟩, c⟩ fun k hk y' c' => by
    obtain ⟨j', -, hk⟩ := List.mem_filterMap.1 hk
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨rfl, -⟩ := pair_prefix ok ((hE _ _ he).trans (hE _ _ he').symm) (leaves_prefix c) (leaves_prefix c')
    cases he.symm.trans he'
    exact Option.some.inj (c'.symm.trans c)
theorem shower_off (ok : Y.Ok) {E : Party Y → Option (Link Y)} (hE : ∀ j, ∀ e ∈ E j, e.sid.length = 64) (l : Party Y) {j : Party Y}
    (he : E j = none) (hs : sid.length = 64) (hx : pair sid (j + 1) (l + 1) <+: x) :
    Mark.any ((List.finRange Y.s.n).filterMap fun j => (E j).map (·.leaves j l)) s x = none := any_none.2 fun k hk => by
  obtain ⟨j', -, hk⟩ := List.mem_filterMap.1 hk
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hk
  refine Option.eq_none_iff_forall_ne_some.2 fun y c => ?_
  obtain ⟨rfl, -⟩ := pair_prefix ok (hs.trans (hE _ _ he').symm) hx (leaves_prefix c)
  cases he.symm.trans he'
section Dealer
variable (l : Party Y) (R : Fresh Y) (z : Joined) (req : Bytes)
theorem dealer_coins (hx : List.ofFn R.seed <+: x) :
    dealerMark g T a κ l R z req "freshet/dealer" x = some (.ofFn R.coins, freshOf T κ l) :=
  any_of List.mem_cons_self (on_hit hx) fun y c => by
    rcases dealer_cases c with ⟨c, e⟩ | ⟨c, e⟩ | ⟨b', c, u, e⟩ | ⟨b', c, u, e⟩ | ⟨m', c, u, e⟩ | ⟨m', -, c⟩
    · exact e
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd (only_leaves _ _ _ _ _ (by rw [c]; rfl)) (by decide)
theorem dealer_weights (x : Bytes) :
    dealerMark g T a κ l R z req "freshet/weights" x = some ([], weightVals (T (.weights κ l (outOf T a.2 κ l).hd))) :=
  any_of (List.mem_cons_of_mem _ List.mem_cons_self) (on_hit trivial) fun y c => by
    rcases dealer_cases c with ⟨c, e⟩ | ⟨c, e⟩ | ⟨b', c, u, e⟩ | ⟨b', c, u, e⟩ | ⟨m', c, u, e⟩ | ⟨m', -, c⟩
    · exact absurd c (by decide)
    · exact e
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd (only_leaves _ _ _ _ _ (by rw [c]; rfl)) (by decide)
theorem dealer_cover (ok : Y.Ok) (b : Lot Y) : dealerMark g T a κ l R z req "freshet/cover"
    (z.session.sid ++ lotName (l + 1) b ++ cut (.ofFn (drawOf T κ l b).1) (Y.reads b) 48) = some (zeros 64 ++ padBytes (padOf T κ l b).2.2, []) :=
  any_of (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_finRange _, List.mem_cons_self⟩))))
    on_eq fun y c => by
    rcases dealer_cases c with ⟨c, e⟩ | ⟨c, e⟩ | ⟨b', c, u, e⟩ | ⟨b', c, u, e⟩ | ⟨m', c, u, e⟩ | ⟨m', -, c⟩
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at u
      obtain ⟨-, rfl, -⟩ := lotName_inj ok κ u; exact e
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd (only_leaves _ _ _ _ _ (by rw [c]; rfl)) (by decide)
theorem dealer_listed (ok : Y.Ok) (b : Lot Y) : dealerMark g T a κ l R z req "freshet/listed"
    (z.session.sid ++ lotName (l + 1) b ++ seedBytes (.ofFn (coinsOf T κ l).master.1)) = some (.ofFn (R.hide b), []) :=
  any_of (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_finRange _, List.mem_cons_of_mem _ List.mem_cons_self⟩))))
    on_eq fun y c => by
    rcases dealer_cases c with ⟨c, e⟩ | ⟨c, e⟩ | ⟨b', c, u, e⟩ | ⟨b', c, u, e⟩ | ⟨m', c, u, e⟩ | ⟨m', -, c⟩
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at u
      obtain ⟨-, rfl, -⟩ := lotName_inj ok κ u; exact e
    · exact absurd c (by decide)
    · exact absurd (only_leaves _ _ _ _ _ (by rw [c]; rfl)) (by decide)
theorem dealer_stream (ok : Y.Ok) (m : Party Y) : dealerMark g T a κ l R z req "freshet/stream"
    (pair z.session.sid (l + 1) (m + 1) ++ secretsOf g z req R m) = some ([], streamsOf g T κ l R m) :=
  any_of (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_finRange _, List.mem_cons_self⟩)) on_eq fun y c => by
    rcases dealer_cases c with ⟨c, e⟩ | ⟨c, e⟩ | ⟨b', c, u, e⟩ | ⟨b', c, u, e⟩ | ⟨m', c, u, e⟩ | ⟨m', -, c⟩
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · obtain ⟨-, -, rfl, -⟩ := pair_inj ok rfl u; exact e
    · exact absurd (only_leaves _ _ _ _ _ (by rw [c]; rfl)) (by decide)
theorem dealer_leaves (ok : Y.Ok) {m : Party Y} (hm : m ∉ Y.C) : Covers (dealerMark g T a κ l R z req)
    (Link.leaves ⟨z.session.sid, [], [], secretsOf g z req R m, R.grain m, R.leaf m⟩ l m) := fun s x y h =>
  any_of (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_finRange _, List.mem_cons_of_mem _ (by rw [if_neg hm]; exact List.mem_cons_self)⟩)) h
    fun y' c => by
    have hs := only_leaves _ _ _ s x (Option.isSome_iff_exists.2 ⟨_, h⟩)
    rcases dealer_cases c with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨m', -, c⟩
    iterate 5 exact absurd hs (by decide)
    obtain ⟨-, rfl⟩ := pair_prefix ok (sid := z.session.sid) (sid' := z.session.sid) rfl (leaves_prefix h :) (leaves_prefix c :)
    exact Option.some.inj (c.symm.trans h)
theorem dealer_off (ok : Y.Ok) {m : Party Y} (hm : m ∈ Y.C) (hs : s ∈ ["freshet/grain", "freshet/leaf"])
    (hx : pair z.session.sid (l + 1) (m + 1) <+: x) : dealerMark g T a κ l R z req s x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun y c => by
    rcases dealer_cases c with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨m', hm', c⟩
    iterate 5 exact absurd hs (by decide)
    obtain ⟨-, rfl⟩ := pair_prefix ok (sid' := z.session.sid) rfl hx (leaves_prefix c :)
    exact hm' hm
end Dealer

end Oracle
end Refine.Freshet.Whole
