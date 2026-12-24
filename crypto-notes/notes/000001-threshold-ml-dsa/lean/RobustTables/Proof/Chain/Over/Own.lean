import RobustTables.Statement.Chain.Translator
import SeedEngine.Proof.SharingTools

/-! # Own points give the messages and entries of the run, on values -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open Firm Firm.Course Batch
variable {p : Profile}
namespace Onto.Values

/-! ## Equal points give equal messages -/
section Alike
variable {X : Firm p} {Z : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {D D' : Finset p.Party} {G G' : Z.Ground} {b : Name} {j : p.Party} {u : Z.Sight}
/-- The party j holds the same points for the batch on both grounds, each read with its own set of named holders. -/
structure Alike (D D' : Finset p.Party) (G G' : Z.Ground) (b : Name) (j : p.Party) : Prop where
  key : G.key D j = G'.key D' j
  nonce : ∀ a ∈ X.attempts b, G.nonce D j a = G'.nonce D' j a
  cover : ∀ a ∈ X.attempts b, G.cover D j a = G'.cover D' j a
  mask : G.mask D j = G'.mask D' j
  last : ∀ s, Z.pts.fill (Z.slotsΛ.a s) D (G.masks.2 s) (fun l => (G.offer.masks l).2 s) j =
    Z.pts.fill (Z.slotsΛ.a s) D' (G'.masks.2 s) (fun l => (G'.offer.masks l).2 s) j
theorem joined_congr {n : ℕ} {g g' : Name → Vec n X.R.R₁} (h : ∀ a ∈ X.attempts b, g a = g' a) (s : X.R.Slot) : u.joined b g s = u.joined b g' s :=
  funext fun _ => sum_congr rfl fun a ha => by rw [h a (List.mem_toFinset.1 (mem_filter.1 ha).1)]
theorem Alike.start (h : Alike D D' G G' b j) : u.start D G b j = u.start D' G' b j := by
  have e₁ : u.joined b (fun a => (G.nonce D j a).1) = u.joined b fun a => (G'.nonce D' j a).1 :=
    funext (joined_congr fun a ha => congrArg Prod.fst (h.nonce a ha))
  have e₂ : u.joined b (fun a => (G.nonce D j a).2) = u.joined b fun a => (G'.nonce D' j a).2 :=
    funext (joined_congr fun a ha => congrArg Prod.snd (h.nonce a ha))
  have e₃ (s : X.R.Slot) : ∑ a ∈ (X.attempts b).toFinset with Z.slotOf a = s, ∑ c, u.weight a c * Z.emb (G.cover D j a c + X.R.up₁ (u.first.1 a c)) =
      ∑ a ∈ (X.attempts b).toFinset with Z.slotOf a = s, ∑ c, u.weight a c * Z.emb (G'.cover D' j a c + X.R.up₁ (u.first.1 a c)) :=
    sum_congr rfl fun a ha => by rw [h.cover a (List.mem_toFinset.1 (mem_filter.1 ha).1)]
  simp only [Sight.start, e₁, e₂, e₃, h.key, h.last]
theorem Alike.folded (h : Alike D D' G G' b j) (l : List ℕ) (n : ℕ) : u.folded D G b j l n = u.folded D' G' b j l n := by
  induction n with
  | zero => exact h.start
  | succ n ih => simp only [Sight.folded, ih, h.mask]
theorem Alike.terms (h : Alike D D' G G' b j) : u.terms D G b j = u.terms D' G' b j := by
  funext x
  rcases x with x | m | s
  · refine sum_congr rfl fun a ha => ?_
    have ha := List.mem_toFinset.1 (mem_filter.1 ha).1
    simp only [Ground.form, h.key, h.nonce a ha, h.cover a ha]
  all_goals simp only [Sight.terms, h.folded, h.mask]
theorem Alike.tested (h : Alike D D' G G' b j) : u.tested D G b j = u.tested D' G' b j := by
  unfold Sight.tested
  simp only [h.folded, h.start]
end Alike

/-! ## The ground of a party -/
variable {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
/-- The points of the key and of the masks are those of any ground with these values, so nonces and covers decide. -/
theorem alike_own {key : Key} {k : R.Known} {o : R.Offer × R.Masks} {r} {m : Mine F} {j : p.Party} {b : Name} {x v r' named}
    (nonce : ∀ a ∈ Y.firm.attempts b, (ground C' key k o r m j).nonce {j} j a =
      Ground.nonce C'.1 (Y := R) ⟨⟨x, key.2, v⟩, k, { o.1 with r := r' }, o.2, named⟩ j a)
    (cover : ∀ a ∈ Y.firm.attempts b, ∀ i, coverAt R r a i j = F.R.pts₁.fill (F.R.slot₁ (R.slotOf a)) C'.1 (F.R.up₁ (v a i)) (r' a i) j) :
    Alike {j} C'.1 (ground C' key k o r m j) ⟨⟨x, key.2, v⟩, k, { o.1 with r := r' }, o.2, named⟩ b j := by
  have me := mem_singleton_self j
  refine ⟨funext fun t => Prod.ext (funext fun i => Points.fill_mem (R.isSlot t) _ _ me) (funext fun i => Points.fill_mem (R.isSlot t) _ _ me),
    nonce, fun a ha => funext fun i => (Points.fill_mem (R.isSlot _) _ _ me).trans (cover a ha i), ?_, fun t => Points.fill_mem (R.slotsΛ.slot t) _ _ me⟩
  funext n l
  unfold Ground.mask
  split_ifs
  exacts [(Points.fill_mem (R.slotsΛ.slot _) _ _ me).trans (dif_pos ‹_›), rfl]
theorem Alike.both {key : Key} {k : R.Known} {o : R.Offer × R.Masks} {r} {m : Mine F} {j : p.Party} {b : Name} {w r' named} (u : R.Sight)
    (a : Alike {j} C'.1 (ground C' key k o r m j) ⟨w, k, { o.1 with r := r' }, o.2, named⟩ b j) :
    u.sending C {j} (ground C' key k o r m j) b j = u.sending C C'.1 ⟨w, k, { o.1 with r := r' }, o.2, named⟩ b j ∧
      entering C' u (ground C' key k o r m j) b j = u.entering C ⟨w, k, { o.1 with r := r' }, o.2, named⟩ b j C' := by
  unfold Sight.sending Sight.entering entering
  rw [a.terms, a.tested]
  exact ⟨rfl, rfl⟩
end Onto.Values
open Onto.Values

theorem ownForms : OwnForms := by
  intro p F Y C C' E R _ _ X code N ε T key k o r m x named b j u G h
  refine Alike.both u (alike_own h fun a _ i => (Points.point_eq_fill (R.isSlot _) C' _ j).trans ?_)
  simp only [Finset.sum_apply, map_sum]
  rfl

end RobustTables.Chain
