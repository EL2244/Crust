import Gyre.Records.Proof.TypedDealReal
/-! # Parcels and challenges of an honest header -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem idx_get {γ : Type} {L : List (Party p)} {d : List γ} {P : Party p → γ → Prop} (h : List.Forall₂ P L d) {l} (hl : l ∈ L) :
    ∃ e, d[L.idxOf l]? = some e ∧ P l e := by
  induction h with
  | nil => cases hl
  | @cons a e L d q _ ih =>
    by_cases hal : a = l
    · subst hal; exact ⟨e, by simp, q⟩
    · have : l ∈ L := (List.mem_cons.1 hl).resolve_left (Ne.symm hal)
      obtain ⟨e', h₁, h₂⟩ := ih this
      exact ⟨e', by rw [List.idxOf_cons_ne _ hal]; simpa using h₁, h₂⟩
theorem idx_none {γ : Type} {L : List (Party p)} {d : List γ} {P : Party p → γ → Prop} (h : List.Forall₂ P L d) {l} (hl : l ∉ L) :
    d[L.idxOf l]? = none := by
  rw [List.idxOf_eq_length hl, h.length_eq]; simp
/-- After the parcels of an honest header are hashed, the header's digests are read back as its wires. -/
theorem ev_parcels (F : Fine Γ z z' enc enc₀) (h : Good z.public mat Γ H E g r) {sid : Digest} {a : Below p π} {o} (hl : r.1.listing sid = some (a, o))
    {j : Party p} (hj : j ∉ p.C) (w : Party p → Option (Parcel π)) (hj' : w j = none) (hw : ∀ l ∈ roll a.1.com a.2, l ≠ j → (w l).isSome) (hw' : ∀ l u, w l = some u → l ∈ roll a.1.com a.2) (hjl : j ∈ roll a.1.com a.2)
    (hlen : ∀ l u, w l = some u → u.item.length = if l ∈ seeded a.1.com a.2 j then 0 else a.rows + 16)
    (nb : ¬ (ev mat Γ H E g z b ((roll a.1.com a.2).mapM fun l => hash (.parcel (w l))) r).2.2.bad) :
    let e := ev mat Γ H E g z b ((roll a.1.com a.2).mapM fun l => hash (.parcel (w l))) r
    e.2.1.wires sid j e.1 = some fun l => if l = j then none else (w l).map fun u => ⟨(l, j) ∈ o, u.ct, u.c, u.kappa, embed a.rows u.item⟩ := by
  have P := ev_mapM_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (f := fun l => hash (.parcel (w l)))
    (I := fun _ => True) (P := fun l v r => r.1.get v = some (.parcel (w l))) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ q L => L.grows.get _ _ q) (fun l r hr _ nb => get_parcel (next_good F.keeps hr _ nb) (hash_logged F hr _ nb))
    (roll a.1.com a.2) h trivial nb
  have L := (ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps ((roll a.1.com a.2).mapM fun l => hash (.parcel (w l)))
    (r := r)).1
  dsimp only
  generalize ev mat Γ H E g z b ((roll a.1.com a.2).mapM fun l => hash (.parcel (w l))) r = e at P L nb ⊢
  have hl' := L.grows.listing hl
  have hb : e.2.1.batch sid = some a := listing_batch hl'
  have hwire : ∀ l, l ≠ j → e.2.1.wire sid j e.1 l = (w l).map fun u => ⟨(l, j) ∈ o, u.ct, u.c, u.kappa, embed a.rows u.item⟩ := by
    intro l hne
    by_cases hm : l ∈ roll a.1.com a.2
    · obtain ⟨v, hv, q⟩ := idx_get P hm
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hw l hm hne)
      have hls : (a.2 l).isSome := roll_mem.1 hm
      have hp : e.2.1.parcel v = some (w l) := by simp only [Core.parcel, q]; rfl
      simp only [Core.wire, hl', hv, hp, hu, Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rw [if_pos ⟨hls, hlen l u hu⟩]
    · rcases hu : w l with _ | u
      · simp only [Core.wire, hl', idx_none P hm, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none]
      · exact absurd (hw' l u hu) hm
  obtain ⟨vj, hvj, qj⟩ := idx_get P hjl
  unfold Core.wires
  rw [if_neg hj, if_pos ⟨a, hb, P.length_eq.symm, ⟨vj, hvj, by simp only [Core.parcel, qj, hj']; rfl⟩, fun l hm hne => by
    rw [hwire l hne]; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hw l hm hne); simp [hu]⟩]
  congr 1; funext l
  split_ifs with hne
  · rfl
  · exact hwire l hne
end Gyre.Records.Typed
