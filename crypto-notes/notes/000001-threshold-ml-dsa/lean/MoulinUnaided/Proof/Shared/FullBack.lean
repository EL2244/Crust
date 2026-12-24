import Moulin.Proof.Engine.RedrawLogMove
import MoulinUnaided.Proof.Shared.NumberTop
import MoulinUnaided.Proof.Whole.Channels.LateFullLaw
import MoulinUnaided.Whole.ProtocolView
open Moulin.Engine MoulinUnaided.Whole.BaseView
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView
open Classical Finset MoulinUnaided.Whole.DigestLayer
variable {G : Setup} {F : Face G} {It : Type} {ρ : Rules G}

theorem nearAll_back (t : Moulin.Engine.Task G) (l : List (Common G)) : nearAll t.back l = nearAll t l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [nearAll, nearAll, ih]
    congr 1
    unfold Common.near; split <;> simp only [Task.back_new]
theorem near_back (d : Digest G) : d.back.near = d.near.back := by
  obtain ⟨⟨_ | _ | ⟨P, home, no, r⟩⟩, l⟩ := d
  · rfl
  · rfl
  · exact congrArg (Prod.mk _) (nearAll_back ⟨.hand P home no r⟩ l)
theorem near_snd {d d' : Digest G} (h : d.back.near = d'.back.near) : d.near.2 = d'.near.2 := by
  rw [near_back, near_back] at h; exact (congrArg Prod.snd h :)
theorem near_of_back {w : World G} (hw : w.Sane ρ) {τ τ' : Tag G} (h : τ ∈ w.tags) (h' : τ' ∈ w.tags) (hs : τ'.party = τ.party)
    (hd : τ.dg.2 ≠ []) (e : τ'.dg.back.near = τ.dg.back.near) : τ'.dg.near = τ.dg.near := by
  have hd' : τ'.dg.2 ≠ [] := Redraw.ne_nil_of_near (d := τ.dg.back) (d' := τ'.dg.back) e hd
  obtain ⟨a, ha, s, t, u⟩ := hw.tags τ h
  obtain ⟨a', ha', s', t', u'⟩ := hw.tags τ' h'
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ha'
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hd)
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hd')
  have n := (hw.nonce c a hc r ((Redraw.getLast?_of_suffix u hd).trans hr)).1
  have n' := (hw.nonce c' a' hc' r' ((Redraw.getLast?_of_suffix u' hd').trans hr')).1
  have k := τ.dg.near_nonces
  rw [← near_snd e, τ'.dg.near_nonces, hr, hr'] at k
  rw [s', hs, show r'.nonces = r.nonces from Option.some.inj k, ← s, n] at n'
  cases n'
  cases hc.symm.trans hc'
  exact Prod.ext (by rw [Digest.near_fst, Digest.near_fst, ← t, t']) (near_snd e)

def digs (w : World G) : List (Party G × Digest G) := w.runs.map fun a => (a.party, a.dg.back)
def Has (w : World G) := BaseView.Has (backed w)
def Holds (w w' : World G) : Prop := BaseView.Holds (backed w) (backed w')
theorem Holds.trans {w w' w'' : World G} (h : Holds w w') (h' : Holds w' w'') : Holds w w'' := BaseView.Holds.trans h h'
theorem digs_eq (w : World G) : digs w = (BaseView.digs w).map fun y => (y.1, y.2.back) := by
  rw [BaseView.digs, List.map_map]; rfl
theorem digs_same {w w' : World G} (h : BaseView.digs w' = BaseView.digs w) : digs w' = digs w := by rw [digs_eq, digs_eq, h]
theorem shifts_start {w w' : World G} {j t} (h : Shifts (BaseView.digs w) (BaseView.digs w') (.start j t : Deed G It Empty)) :
    Shifts (digs w) (digs w') (.start j t.back : Deed G It Empty) :=
  h.imp digs_same fun e => by rw [digs_eq, digs_eq, e, List.map_append]; rfl
theorem shifts_reply {w w' : World G} {c r a b} (h : Shifts (BaseView.digs w) (BaseView.digs w') (.reply c r a b : Deed G It Empty)) :
    Shifts (digs w) (digs w') (.reply c r a b : Deed G It Empty) :=
  h.imp digs_same fun ⟨y, hy, e⟩ => ⟨(y.1, y.2.back), by rw [digs_eq, Option.mem_def, List.getElem?_map, hy]; rfl,
    by rw [digs_eq, digs_eq, e, List.map_set]; rfl⟩
theorem nearTag_backed (w : World G) (e d j) : (backed w).nearTag e d j =
    (w.tags.find? fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.back.near = d.near).map fun τ => { τ with dg := τ.dg.back } :=
  List.find?_map ..
theorem backed_stays {s μ} {y : Move F} {w w' : World G} (hw : w.Sane ρ) (h : Moves ρ s μ y w w') {e d j τ} (hd : d.2 ≠ [])
    (ht : (backed w).nearTag e d j = some τ) : (backed w').nearTag e d j = some τ := by
  rw [nearTag_backed] at ht ⊢
  obtain ⟨τ₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 ht
  have hm := List.mem_of_find?_eq_some h₀
  obtain ⟨h1, -, h3⟩ : τ₀.party = j ∧ τ₀.echo = e ∧ τ₀.dg.back.near = d.near := by simpa using List.find?_some h₀
  have h4 : τ₀.dg.2 ≠ [] := Redraw.ne_nil_of_near (d' := τ₀.dg.back) h3 hd
  obtain ⟨τs, e1, hτs⟩ := Redraw.tags_new hw h hm h4
  rw [e1, Redraw.find?_append_none fun τ' hτ' => decide_eq_false fun h' => hτs τ' hτ' (h'.1.trans h1.symm)
    (near_of_back (hw.moves h) (e1 ▸ List.mem_append_right _ hm) (e1 ▸ List.mem_append_left _ hτ') (h'.1.trans h1.symm) h4
      (h'.2.2.trans h3.symm)), h₀]
  rfl
theorem holds_moves {s μ} {y : Move F} {w w' : World G} (hw : w.Sane ρ) (h : Moves ρ s μ y w w') : Holds w w' := by
  rintro i d ⟨h1, h2⟩
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h2
  have := backed_stays hw h h1 hτ
  exact ⟨⟨h1, by rw [this]; rfl⟩, funext fun j => by rw [seals, seals, this, hτ]⟩
theorem holds_fix (w : World G) (e d v) : Holds w (w.fix e d v) := fun i d' h => by
  have : ∃ f : Tag G → Tag G, (∀ τ, (f τ).dealing = τ.dealing) ∧ (backed (w.fix e d v)).nearTag .one d' i =
      (w.tags.find? fun τ => τ.party = i ∧ τ.echo = .one ∧ τ.dg.back.near = d'.near).map f := by
    refine ⟨fun τ => { (if τ.echo = e ∧ τ.dg = d then { τ with coin := v.1 } else τ) with dg := τ.dg.back },
      fun τ => by dsimp only; split <;> rfl, ?_⟩
    rw [nearTag_backed, World.fix, List.find?_map, Option.map_map]
    congr 1
    · funext τ; simp only [Function.comp_apply]; split <;> rfl
    · congr 1; funext τ; simp only [Function.comp_apply]; split <;> rfl
  obtain ⟨f, hf, this⟩ := this
  have k := h.2
  rw [nearTag_backed] at k
  refine ⟨⟨h.1, by rw [this, Option.isSome_map]; exact Option.isSome_map.symm.trans k⟩, funext fun j => ?_⟩
  rw [seals, seals, this, nearTag_backed]
  rcases w.tags.find? _ with _ | τ
  · rfl
  · simp only [Option.map_some, Option.elim_some, hf]
theorem has_of_tag {w : World G} {i d} (hd : d.2 ≠ []) (h : (w.nearTag .one d i).isSome) : Has w i d.back := by
  obtain ⟨τ, hτ, h1, h2, h3⟩ := World.nearTag_isSome.1 h
  exact ⟨hd, World.nearTag_isSome.2 ⟨_, List.mem_map_of_mem hτ, h1, h2, by
    show τ.dg.back.near = _
    rw [near_back, near_back, h3]⟩⟩
end MoulinUnaided.Whole.ProtocolView
