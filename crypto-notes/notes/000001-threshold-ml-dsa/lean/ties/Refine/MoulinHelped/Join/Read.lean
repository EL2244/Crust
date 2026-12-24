import Common.Hops.Proof.On
import Refine.MoulinHelped.Join.Top
import Refine.MoulinHelped.Statement.Read
open MoulinHelped
/-! # Each stored share reads -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common

open Common.Hop in
theorem never (G : Setup) (k : Kit G) {α : Type} (B : ByteAdversary G α) : (onBytes k fun (_ : α) _ => pure false).chance B = 0 := by
  rw [Common.Hop.chance_eq]
  have l : ∀ a s, Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).last a s) = pure false := fun _ _ => rfl
  have e : (onBytes k fun (_ : α) _ => pure false).play B = (fun _ => false) <$> Common.Hop.play
      (Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).first ()))
      (fun x s => Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).host x s)) (fun _ _ => pure ()) B := by
    rw [← Common.Hop.play_map]; unfold Game.play; simp only [l]; rfl
  rw [e, lazy_map, show (fun _ : Unit => false) = Function.const Unit false from rfl, PMF.map_const]
  simp
theorem allRead_of (h : PartyClaim) : AllRead := fun bits G k ok laid sized =>
  ⟨fun α r A M hR hM => le_antisymm ((carried_of_keeps (last := fun (_ : α) _ => pure false) (fun _ _ => .ret _)
      (keeps_of_party h bits ok laid sized fun X _ _ _ w _ _ _ T ⟨x, hx, no⟩ => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
        obtain ⟨y, v, -, -, m⟩ := T.at hi
        exact absurd ⟨_, _, T.reading m⟩ no) r A M hR hM).trans_eq (never G k _)) ENNReal.toReal_nonneg,
    fun _ _ _ _ ⟨_, _, r, _⟩ => r.shared.2.2.2.2.symm⟩
theorem oneRole_of (h : PartyClaim) : OneRole := fun bits G k ok laid sized α r A M hR hM =>
  le_antisymm ((carried_of_keeps (last := fun (_ : α) _ => pure false) (fun _ _ => .ret _)
    (keeps_with h bits ok laid sized fun X _ _ _ _ w t s _ E T ⟨⟨party, task, base, st, id⟩, he, b, y, z, rd, l1, l2, no⟩ => by
      obtain rfl : st = .ready b := rd
      obtain ⟨c, he⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨r, hr⟩ : ∃ r, t.2[c]? = some r := ⟨_, List.getElem?_eq_getElem (T.seen ▸ (List.getElem?_eq_some_iff.1 he).1)⟩
      obtain ⟨-, -, -, -, nk, -, ⟨-, er⟩ | ⟨-, H, keep, p, l, R, ⟨_, _, _, h1, hS, -, -, -, -, -, -, -, -, -, -, -, -, -, k0, -⟩, -, hl, LT, -⟩⟩ :=
        T.sessions c _ r he hr
      · obtain ⟨v, ev, hv⟩ := Aeneas.Std.WP.spec_imp_exists ((E.online.erased b er).1 y z _ l1 l2)
        exact absurd (hv ▸ ev) no
      cases hl.symm.trans h1
      obtain ⟨v, ev, hv⟩ := Aeneas.Std.WP.spec_imp_exists (E.online.long b H keep p y z (lineOf k w party 3 0)
        (decide (party ∉ World.keepers ⟨party, task, base, .ready b, id⟩)) R ⟨rfl, rfl, nofun, rfl, nofun⟩ l1 l2)
      rw [if_neg fun q => by
        have := q.2
        rw [hS.party.symm.trans LT.party, ← hS.t, (LT.task.ready nk (hS.t ▸ k0)).1.1, decide_eq_true_iff] at this
        exact not_iff_self this] at hv
      exact absurd (hv ▸ ev) no) r A M hR hM).trans_eq (never G k _)) ENNReal.toReal_nonneg
end Refine.Helped
