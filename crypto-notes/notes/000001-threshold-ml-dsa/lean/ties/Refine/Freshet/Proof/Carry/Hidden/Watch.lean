import Refine.Freshet.Proof.Carry.Hidden.Fill
/-! # A watch on guesses and shown salts beside the reduction -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Frame Oracle

/-- Name and secret of a link. -/
def ends (t : Kept Y) (κ : Fin Y.U) (i m : Party Y) : Option (Bytes × Bytes) := ((t.notes κ i).links m).map fun e => (e.sid, e.secret)
/-- The salts of each link between honest parties differ. -/
def Spread (t : Kept Y) : Prop := ∀ κ i, ∀ m ∉ Y.C, ∀ e ∈ (t.notes κ i).links m, Injective e.grain
/-- A party that is about to deal has no link yet, and no link bears its names. -/
def Undealt (g : Group) (t : Kept Y) (sh : Salts Y) (κ : Fin Y.U) (l : Party Y) (z : Joined) : Prop := let sid := (t.notes κ l).sid
  z.session = ⟨g.mark, l + 1, shapeOf (Y.sh κ), sid⟩ ∧ sid.length = 64 ∧ (∀ m, ends t κ l m = none) ∧ (t.notes κ l).seed.isSome = false ∧
    (∀ m b, ¬ sh κ l m b) ∧ ∀ κ' m, ∀ e ∈ ends t κ' l m, e.1 ≠ sid
/-- A party that may show holds the key of each link, or a key behind names that no link bears. -/
def Sieved (t : Kept Y) (κ : Fin Y.U) (l : Party Y) (z : Spared) : Prop := z.earlier.session.shape = shapeOf (Y.sh κ) ∧
  ∀ i ∈ z.earlier.counted, ∃ j : Party Y, i = j + 1 ∧ (∀ b ∈ z.sorted[j.val]!.spare, b < Y.lots) ∧ let key := z.earlier.held.sieves[j.val]!
    (∀ e ∈ ends t κ j l, key = sieve Y.O e.1 (j + 1) (l + 1) e.2) ∧
      (ends t κ j l = none → ∃ sid : Bytes, sid.length = 64 ∧ pair sid (j + 1) (l + 1) <+: key)
variable (a : Rho × Mat)
/-- What the bound on guesses uses of a state. -/
def Sane (t : Kept Y) (sh : Salts Y) : Prop :=
  (∀ κ i m, ∀ e ∈ ends t κ i m, e.1.length = 64 ∧ ∀ κ', ∀ e' ∈ ends t κ' i m, e'.1 = e.1 → κ' = κ) ∧
  ∀ mb ∈ t.members, ∀ κ, ∀ l ∉ Y.C, (∀ z, t.hall.proc κ l = .joined z → Undealt (Y.group mb a) t sh κ l z) ∧
    ∀ z, t.hall.proc κ l = .spared z → Sieved t κ l z
/-- The tests of a showing pass. -/
def Passes (g : Group) (z : Spared) (d : Bytes) : Prop := z.earlier.session.group = g.mark ∧ g.s.Rising (numbers d) ∧ numbers d ⊆ z.earlier.counted
/-- The salts that a move shows. -/
def opened (t : Kept Y) : Move Y → Salts Y
  | .ask κ l (.show d) => fun κ' j m b => ∃ mb ∈ t.members, ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ (Ask.show d).Fits) ∧ ∃ z, t.hall.proc κ l = .spared z ∧
      Passes (Y.group mb a) z (bytes d.val) ∧ Shows κ l z (bytes d.val) κ' j m b ∧ (ends t κ' j m).isSome
  | _ => ⊥
def triedBy : Move Y → List Bytes | .guess x => [x] | _ => []
/-- The guesses, the shown salts, a mark that the state left the sane ones, and a mark that a guess met a hidden value before. -/
structure Watch (Y : Setting) where (tried : List Bytes) (shown : Salts Y) (dead found : Prop)
def Watch.next (w : Watch Y) (y : Move Y) (t t' : Kept Y) : Watch Y :=
  let tried := triedBy y ++ w.tried; let shown := w.shown ⊔ opened a t y; let dead := w.dead ∨ ¬ Sane a t w.shown
  ⟨tried, shown, dead, w.found ∨ ¬ dead ∧ ∃ x ∈ tried, Hidden t'.notes shown x⟩
def watch (pub : Party Y → Bytes) (y : Move Y) (u : Kept Y × Watch Y) : Below Y (y.Reply × Kept Y × Watch Y) :=
  (fun r => (r.1, r.2, u.2.next a y u.1 r.2)) <$> relay a pub y u.1

variable {a} {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y} {S : Store Y} {sh sh' : Salts Y}
theorem ends_fill : ends (fill S sh t) = ends t := by
  funext κ i m; rw [ends, fill_notes, fillNote, ends, Option.map_map]; rfl
theorem seeded_fill (κ i) : ((fill S sh t).notes κ i).seed.isSome = (t.notes κ i).seed.isSome := Option.isSome_map
theorem sane_fill : Sane a (fill S sh t) sh' = Sane a t sh' := by
  unfold Sane Undealt Sieved
  simp only [ends_fill, seeded_fill]
  rfl
theorem opened_fill (y) : opened a (fill S sh t) y = opened a t y := by
  unfold opened
  simp only [ends_fill]
  rfl
theorem leafBytes_spread {e : Link Y} (h : Injective e.grain) : leafBytes e = (List.finRange Y.lots).flatMap fun b => .ofFn (e.leaf b) := by
  refine List.flatMap_congr fun b _ => ?_
  cases c : (List.finRange Y.lots).find? (e.grain · = e.grain b) with
  | none => rfl
  | some b' => rw [Option.getD_some, show b' = b from h (by simpa using List.find?_some c)]
/-- The roots of a dealing do not read the salts, if these differ. -/
theorem deal_leaves (ok : Y.Ok) (hg : g.s = Y.s) {z : Joined} (u : Undealt g t sh κ l z) {γ : Party Y → Lot Y → Fin 32 → Fin 256}
    (h : ∀ m ∉ Y.C, Injective (γ m)) (h' : ∀ m ∉ Y.C, Injective (R.grain m)) : ∀ m ∉ Y.C, ∀ v,
      leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], v, γ m, R.leaf m⟩ l m)) g z.session.shape
          (sieve Y.O z.session.sid z.session.me (m.val + 1) v) [] =
        leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], v, R.grain m, R.leaf m⟩ l m)) g z.session.shape
          (sieve Y.O z.session.sid z.session.me (m.val + 1) v) [] := fun m hm v => by
  have read (γ) := (leaves_read (g := g) ok κ (sizes ok hg κ).lots ⟨(t.notes κ l).sid, [], [], v, γ, R.leaf m⟩ l m u.2.1
    (leaves_marked (O := Y.O) (only_leaves _ l m).mono covers_refl) []).1
  rw [u.1]
  have e := (leafBytes_spread (e := ⟨(t.notes κ l).sid, [], [], v, γ m, R.leaf m⟩) (h m hm)).trans
    (leafBytes_spread (e := ⟨(t.notes κ l).sid, [], [], v, R.grain m, R.leaf m⟩) (h' m hm)).symm
  exact ((read _).trans e).trans (read (R.grain m)).symm
theorem show_error {z : Spared} {d : Bytes} (h : ¬ Passes g z d) (O O' : Oracles) : z.show O g d = z.show O' g d := by
  unfold Spared.show Session.on
  dsimp only
  split
  · rename_i c
    simp only [Bind.bind, Except.bind]
    rw [if_pos (by by_contra n; exact h ⟨c, by tauto, by tauto⟩), if_pos (by by_contra n; exact h ⟨c, by tauto, by tauto⟩)]
  · rfl
theorem show_ok {z : Spared} {d : Bytes} (h : Passes g z d) (O : Oracles) : ∃ r, z.show O g d = .ok r := by
  unfold Spared.show Session.on
  dsimp only
  rw [if_pos h.1]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (by have := h.2; tauto)]
  exact ⟨_, rfl⟩
/-- A showing reads the salts that it opens, and no others. -/
theorem show_fill (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) {z : Spared} {d : Bytes} (k : Sieved t κ l z)
    (len : ∀ j, ∀ e ∈ ends t κ j l, e.1.length = 64) (s : Spread t) (s' : Spread (fill S sh t))
    (sub : Passes g z d → ∀ j b, Shows κ l z d κ j l b → (ends t κ j l).isSome → sh κ j l b) :
    (filledIn t κ l z).show (shower (fun j => ((fill S sh t).notes κ j).links l) l) g d =
      (filledIn t κ l z).show (shower (fun j => (t.notes κ j).links l) l) g d := by
  by_cases p : Passes g z d
  swap; · exact show_error (z := filledIn t κ l z) (fun c => p ⟨c.1, c.2⟩) _ _
  have len₁ : ∀ j, ∀ e ∈ (t.notes κ j).links l, e.sid.length = 64 := fun j e he =>
    len j (e.sid, e.secret) (by rw [ends, Option.mem_def.1 he]; rfl)
  have len₂ : ∀ j, ∀ e ∈ ((fill S sh t).notes κ j).links l, e.sid.length = 64 := fun j e he =>
    len j (e.sid, e.secret) (by rw [← ends_fill (S := S) (sh := sh), ends, Option.mem_def.1 he]; rfl)
  unfold Spared.show
  refine congrArg _ (funext fun _ => ite_congr rfl (fun _ => rfl) fun _ => congrArg _ (List.flatMap_congr fun i hi => ?_))
  obtain ⟨j, rfl, small, key, off⟩ := k.2 i (p.2.2 hi)
  simp only [filledIn, Nat.add_sub_cancel, k.1]
  cases he : (t.notes κ j).links l with
  | none =>
    obtain ⟨sid, hs, pre⟩ := off (by rw [ends, he]; rfl)
    have tk : (z.earlier.held.sieves[j.val]!).take 66 = pair sid (j + 1) (l + 1) := by
      obtain ⟨u, e⟩ := pre; rw [← e]; exact List.take_left' (by simp [pair, hs])
    have miss {E : Party Y → Option (Link Y)} (hE : ∀ j, ∀ e ∈ E j, e.sid.length = 64) (c : E j = none) :=
      leaves_same (O := shower E l) (O' := Y.O) (g := g) (sh := shapeOf (Y.sh κ)) (key := z.earlier.held.sieves[j.val]!) fun s hs' x hx =>
        marked_miss (only_shower _ l).mono (shower_off ok hE l c hs (tk ▸ hx))
          (by revert hs'; generalize s = s; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> decide)
    rw [(miss len₁ he).1, (miss len₁ he).2, (miss len₂ (by rw [fill_notes, fillNote]; simp only [he]; rfl)).1,
      (miss len₂ (by rw [fill_notes, fillNote]; simp only [he]; rfl)).2]
  | some e =>
    have he' : ((fill S sh t).notes κ j).links l = some (resalt ((S κ j).2 l) (sh κ j l) e) := by rw [fill_notes, fillNote]; simp only [he]; rfl
    have r₁ := leaves_read (g := g) ok κ (sizes ok hg κ).lots e j l (len₁ j e he) (leaves_marked (O := Y.O) (only_shower _ l).mono (shower_leaves ok len₁ l he))
    have r₂ := leaves_read (g := g) ok κ (sizes ok hg κ).lots _ j l (len₂ j _ he') (leaves_marked (O := Y.O) (only_shower _ l).mono (shower_leaves ok len₂ l he'))
    rw [key (e.sid, e.secret) (by rw [ends, he]; rfl)]
    refine congrArg₂ _ ((r₂ _).1.trans (((leafBytes_spread (s' κ j l hl _ he')).trans (leafBytes_spread (s κ j l hl _ he)).symm).trans (r₁ _).1.symm))
      (List.flatMap_congr fun b hb => ?_)
    refine ((r₂ _).2 ⟨b, small b hb⟩).trans (Eq.trans ?_ ((r₁ _).2 ⟨b, small b hb⟩).symm)
    rw [resalt]
    simp only [if_pos (sub p j ⟨b, small b hb⟩ ⟨rfl, rfl, hi, hb⟩ (by rw [ends, he]; rfl))]

end Refine.Freshet.Whole.Hid
