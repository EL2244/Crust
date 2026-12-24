import Refine.Freshet.Proof.Carry.Frame
import Refine.Freshet.Proof.Carry.Take.Core
/-! # Taking a dealing: the relation after the call -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
namespace Take
open Oracle Frame
open Refine.RangeKeys (get_set!)
variable {g : Group} {grp : prepare.shape.Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told}
  {i : Usize} {front pc : Slice U8} {j : Party Y} {x : Dealt} {zh : Held}

theorem partyAt_some {n : ℕ} (h : partyAt Y n = some j) : n = j + 1 := by
  unfold partyAt at h; split at h <;> cases h; dsimp only; omega
theorem partyAt_none {n : ℕ} (h : partyAt Y n = none) : n ∉ Y.s.parties := fun c => by
  have := Freshet.mem_parties.1 c
  rw [partyAt, dif_pos (by omega)] at h; cases h
theorem closed_take {y y' : Local} (hp : p.read = y) (hp' : p'.read = y') (h : y' = y ∨ ∃ x, y = .dealt x) :
    closed g T a s κ l (.take i front pc) R p p' r = (none, moved g T a s κ l (.take i front pc) R p p' r) := by
  unfold closed; rw [hp, hp']
  rcases h with rfl | ⟨x, rfl⟩
  · cases y' <;> rfl
  · rfl
theorem after_take (n : Notes Y) (got) (y : Dealt) (reply) : n.after g l R got (.dealt x) (.take i front pc) (.dealt y) reply =
    match partyAt Y i.val with
    | some j => if x.verdicts[j.val]! = 1 ∧ y.verdicts[j.val]! = 0 then
        { n with got := update n.got j (some got), hashed := frontStrings g n.sid i.val (bytes front.val) ++ n.hashed } else n
    | none => n := rfl
/-- A state that does not offer the call. -/
theorem off {y : Local} (h : ∀ x, y ≠ .dealt x) : (∀ O, under g κ l R O y (.take i front pc) = (y, none)) ∧
    serves g κ l R t y (.take i front pc) = pure (plainly (y, none) t) ∧
    ∀ (n : Notes Y) got reply, n.after g l R got y (.take i front pc) y reply = n := by
  cases y <;> first | exact absurd rfl (h _) | exact ⟨fun _ => rfl, rfl, fun _ _ _ => rfl⟩
theorem under_take (O : Oracles) (x : Dealt) : under g κ l R O (.dealt x) (.take i front pc) =
    next (.dealt x) (x.take O g i.val (bytes front.val) (bytes pc.val)) fun y => (.dealt y.2, [le 1 y.1], none) := rfl

section Ends
variable (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C)
include h hg hl
/-- A call that leaves notes and model as they were. -/
theorem quiet {c : Ask} (hc : Calm c) {z : Local} {got : Got Y} : let g := groupOf Y a grp; let p := s.hall.proc κ l
    p'.Good g → (closed g T a s κ l c R p p' r).1 = none → (let s' := (closed g T a s κ l c R p p' r).2
      s'.streams = s.streams ∧ s'.pads = s.pads ∧ s'.vouched = s.vouched) →
    (∀ (n : Notes Y) got, n.after g l R got p.read c p'.read (replyOf r) = n) →
    (∀ (n : Notes Y) got, n.after g l R got (t.hall.proc κ l) c z (replyOf r) = n) → Lifts T a g κ l t m z p'.read → signedOf r = none →
    ∀ v ∈ (PMF.pure (((z, r, none, got, t) : Served Y), m)).support, v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
      Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c v.1) v.2 := by
  intro g p good cl same n₁ n₂ L hr v hv
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
  exact ⟨rfl, cl.symm, rel_quiet h hg hl hc good rfl (n₁ _ _) ((relayed_notes _ _).trans (n₂ _ _)) same L fun b hb => by
    rw [hr] at hb; cases hb⟩
/-- A good verdict on the dealer j. -/
theorem took (hp : (s.hall.proc κ l).read = .dealt x) (hz : t.hall.proc κ l = .dealt { x with held := zh }) (hi : partyAt Y i.val = some j)
    (v1 : x.verdicts[j.val]! = 1) {D hd : Bytes} {u u' : Received} {y : Got Y} {hold} (σ) :
    let g := groupOf Y a grp; let p := s.hall.proc κ l; let c := Ask.take i front pc; let r : Told := some (.ok ([[0]], none))
    p'.read = .dealt (good x j D hd u) → p'.Good g → (closed g T a s κ l c R p p' r).2.sound →
    gotOf g T (fun j => DealOut.got (outOf T a.2 κ j)) κ l c = y →
    HeldRel T a g κ l (update (t.notes κ) l (notesAfter g (t.notes κ l) j y (bytes front.val))) (gets (m.proc κ l) j y hold)
      (keeps zh j D hd u') (keeps x.held j D hd u) →
    ∀ v ∈ (PMF.pure (((.dealt (good { x with held := zh } j D hd u'), r, none, y, t) : Served Y),
        ({ m with sub := σ } : Dealing.State Y.G).put κ l (gets (m.proc κ l) j y hold))).support,
      v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
      Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l R t (t.hall.proc κ l) c v.1) v.2 := by
  intro g p c r hp' good' sound got H v hv
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
  have cl := closed_take (g := g) (T := T) (a := a) (s := s) (κ := κ) (l := l) (i := i) (front := front) (pc := pc) (R := R) (r := r)
    hp hp' (.inr ⟨_, rfl⟩)
  have L := lifts h hg κ hl
  rw [hp, hz] at L
  obtain ⟨-, ses, seeds, -, ver, before, own⟩ := L
  have lt : j.val < x.verdicts.length := by
    by_contra c
    rw [getElem!_neg x.verdicts j.val c] at v1; cases v1
  have get (i : Party Y) : (x.verdicts.set j 0)[i.val]! = if i = j then 0 else x.verdicts[i.val]! := by
    rw [get_set! _ _ _ _ lt]; simp only [Fin.ext_iff]
  have after (n : Notes Y) (zh zh' : Held) (reply) : n.after g l R y (.dealt { x with held := zh }) c
      (.dealt { x with verdicts := x.verdicts.set j 0, held := zh' }) reply = notesAfter g n j y (bytes front.val) := by
    rw [after_take, hi]; dsimp only
    rw [if_pos ⟨v1, by rw [get, if_pos rfl]⟩, partyAt_some hi]; rfl
  generalize hm : ({ m with sub := σ } : Dealing.State Y.G).put κ l (gets (m.proc κ l) j y hold) = m'
  have mp : m'.proc κ l = gets (m.proc κ l) j y hold := by rw [← hm, Dealing.State.put]; simp only [update_self]
  have model : ModelAt κ l m m' := hm ▸ ModelAt.trans (m' := { m with sub := σ })
    ⟨fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩, id, fun _ => id, fun _ => id, fun _ _ => id, fun _ h => h⟩
    (ModelAt.put rfl (fun _ => id) (fun _ => id) fun _ _ => id)
  have inbox (i) : (m'.proc κ i).inbox = (m.proc κ i).inbox := by
    by_cases e : i = l
    · rw [e, mp]; rfl
    · rw [← hm, Dealing.State.put]; simp only [update_self, update_of_ne e]
  generalize hv : ((.dealt (good { x with held := zh } j D hd u'), r, none, y, t) : Served Y) = v
  have notes : (relayed g κ l R t (t.hall.proc κ l) c v).notes κ = update (t.notes κ) l (notesAfter g (t.notes κ l) j y (bytes front.val)) := by
    rw [← hv, hz, ← after _ zh _ (replyOf r)]; simp only [Frame.relayed, update_self]; rfl
  have nl := congrFun notes l
  rw [update_self] at nl
  have kept : KeptAt κ l t v.2.2.2.2 := hv ▸ KeptAt.refl h.running
  have S := stays_after (R := R) (R' := R) (p' := p') (r := r) h hg hl (c := c) trivial kept model
  have rest : v.2.2.2.2 = t := by rw [← hv]
  refine ⟨by rw [← hv], by rw [← hv, cl], rel_after h hg hl (c := c) trivial good' sound kept model ?_ ?_ ?_ (fun b hb => ?_) ?_⟩
  · rw [nl, noted, got, hp, hp', h.notes]; exact (after _ x.held _ _).symm
  · rw [hp', show v.1 = _ by rw [← hv]]
    refine ⟨rfl, nl ▸ ses, nl ▸ seeds, by rw [notes, mp]; exact H, fun i => ?_, mp ▸ before, ?_⟩
    · rw [nl, notesAfter, good]; dsimp only; rw [get]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg e, update_of_ne e]; exact ver i
    · rw [nl, notesAfter]; dsimp only
      by_cases e : l = j
      · simp [e]
      · rwa [update_of_ne e]
  · have sub : (t.notes κ l).hashed ⊆ ((relayed g κ l R t (t.hall.proc κ l) c v).notes κ l).hashed := nl ▸ List.subset_append_right ..
    have out : (relayed g κ l R t (t.hall.proc κ l) c v).out κ l = t.out κ l := by rw [Frame.relayed, rest]
    refine ⟨S.named (by rw [nl]; rfl) (by rw [nl]; rfl), S.links (by rw [nl]; rfl) (by rw [nl]; rfl) out, S.out out,
      S.passes (by rw [nl]; rfl) (by rw [cl]; rfl), S.echoed (by rw [nl]; rfl) sub (by rw [nl]; rfl) (by rw [nl]; rfl),
      S.decided (by rw [nl]; rfl) (.inr ⟨before.1 rfl, before.2.1 rfl⟩) sub (fun e he c => ?_) (by rw [nl]; rfl) (by rw [nl]; rfl)
        (by rw [mp]; rfl) (by rw [mp]; rfl),
      S.columns (by rw [nl]; rfl) (by rw [cl]; rfl) (by rw [Frame.relayed, rest]) (by rw [Frame.relayed, rest]) (.inr (before.1 rfl)) fun i => by rw [inbox],
      S.finals (by rw [mp]; rfl) (.inr before.2.2.2.1), S.unvoted (by rw [mp]; rfl) (by rw [mp]; rfl) (by rw [mp]; rfl) (by rw [Frame.relayed, rest])⟩
    rw [nl] at he
    refine (List.mem_append.1 he).resolve_left fun he => ?_
    rcases List.mem_pair.1 he with rfl | rfl <;> simp at c
  · rw [← hv] at hb; cases hb
  · exact S.vouched (by rw [cl]; rfl) (by rw [Frame.relayed, rest]) (by rw [Frame.relayed, rest]) (by rw [mp]; rfl)
end Ends

end Take
end Refine.Freshet.Whole
