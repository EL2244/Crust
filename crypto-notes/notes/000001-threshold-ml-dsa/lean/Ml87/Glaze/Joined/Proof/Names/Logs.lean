import Ml87.Glaze.Centred.Proof.Names.Top
import Ml87.Glaze.Joined.Statement.Names
-- A copy of `Glaze.Joined.Proof.Names.Logs` at the constants of ML-DSA-87.
/-! # Names: tables, files and the two logs -/
noncomputable section
namespace Glaze.Game.Joined.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Below Γ} {C : Finset (Party Γ.ρ)} {O σ : Type} {RO : O → Type}

/-! ## Tables -/
abbrev Table₇ := Tab Ora₇.Ans
/-- The oracles of names beside a host of other oracles. -/
def beside (H : (z : O) → σ → PMF (RO z × σ)) : (z : O ⊕ Ora₇) → Table₇ × σ → PMF (Two RO Ora₇.Ans z × Table₇ × σ)
  | .inl z, u => (H z u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (ro Ora₇.law z u.1).map fun r => (r.1, r.2, u.2)
/-- The digest at a point under basis or steer-name. -/
def digestAt : (z : Ora₇) → z.Ans → Option Dig | .basis .., v | .name .., v => some v | _, _ => none
def Collides (T : Table₇) : Prop :=
  ∃ z z' v v' d, z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ digestAt z v = some d ∧ digestAt z' v' = some d
def marked : O ⊕ Ora₇ → Bool | .inr (.basis ..) | .inr (.name ..) => true | _ => false
def Grows (T T' : Table₇) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The table leads from the file to the name. -/
def Filed (Γ : Setting) (T : Table₇) (a : Rho × Mat) (x : Sn) (f : Bytes) : Prop :=
  ∃ bd pd, T (.basis a.1 f) = some bd ∧ T (.name (Γ.line x.1).record bd pd) = some x.2
def Shelved (Γ : Setting) (T : Table₇) (a : Rho × Mat) (s : Shelf) : Prop := ∀ x f, s x = some f → Filed Γ T a x f
variable {T T' : Table₇} {a : Rho × Mat}
theorem Collides.grow (h : Collides T) (g : Grows T T') : Collides T' :=
  let ⟨z, z', v, v', d, n, e, e', k⟩ := h; ⟨z, z', v, v', d, n, g _ _ e, g _ _ e', k⟩
theorem Filed.grow {x f} (h : Filed Γ T a x f) (g : Grows T T') : Filed Γ T' a x f := let ⟨b, p, e, e'⟩ := h; ⟨b, p, g _ _ e, g _ _ e'⟩
theorem Shelved.grow {s} (h : Shelved Γ T a s) (g : Grows T T') : Shelved Γ T' a s := fun x f e => (h x f e).grow g
theorem Filed.unique (c : ¬ Collides T) {x f f'} (h : Filed Γ T a x f) (h' : Filed Γ T a x f') : f = f' := by
  obtain ⟨b, p, e, k⟩ := h; obtain ⟨b', p', e', k'⟩ := h'
  by_contra n
  by_cases m : b = b'
  · exact c ⟨.basis a.1 f, .basis a.1 f', b, b', b, fun j => n (by injection j), e, e', rfl, m ▸ rfl⟩
  · exact c ⟨.name (Γ.line x.1).record b p, .name (Γ.line x.1).record b' p', x.2, x.2, x.2, fun j => m (by injection j), k, k', rfl, rfl⟩
theorem beside_grows (H : (z : O) → σ → PMF (RO z × σ)) {α : Type} (p : Prog (O ⊕ Ora₇) (Two RO Ora₇.Ans) α) (u) :
    ∀ r ∈ (lawWith (beside H) p u).support, Grows u.1 r.2.1 := by
  refine lawWith_inv (Inv := fun v : Table₇ × σ => Grows u.1 v.1) (fun x v i r hr => ?_) p fun _ _ => id
  rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact i
  · intro z w e
    have := mem_ro _ hy
    show y.2 z = some w
    rw [this.1]
    by_cases c : z = x
    · subst c; rw [update_self, this.2 w (i z w e)]
    · rw [update_of_ne c]; exact i z w e
/-- An install that passes leaves its file under its name. -/
theorem install_filed (H : (z : Bytes) → σ → PMF (Out × σ)) (a r f k u) :
    ∀ y ∈ (lawWith (beside H) (install Γ a r f k) u).support, ∀ x ∈ y.1, Filed Γ y.2.1 a x f := by
  have read (z v) : ∀ y ∈ (lawWith (beside H) (ora₇ z) v).support, y.2.1 z = some y.1 := fun y hy => by
    rw [ora₇, lawWith_call] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    show w.2 z = some w.1
    rw [(mem_ro _ hw).1, update_self]
  intro y hy x hx
  unfold install at hy
  split at hy
  swap; · rw [mem_lawWith_pure.1 hy] at hx; cases hx
  obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 hy
  have g := beside_grows H _ _ y hy
  obtain ⟨⟨_ | pd, v⟩, -, hy⟩ := mem_lawWith_seq.1 hy
  · rw [mem_lawWith_pure.1 hy] at hx; cases hx
  obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hy
  cases hx
  exact ⟨b.1, pd, g _ _ (read _ _ b hb), read (.name ..) _ d hd⟩

/-! ## The logs -/
structure Logs (C : Finset (Party Γ.ρ)) (T : Table₇) (a : Rho × Mat) (w : Log (scheme₇ P)) (w' : Log P.scheme) : Prop where
  pub : w'.pub = w.pub
  bad : w.Corrupt = (· ∈ C)
  bad' : w'.Corrupt = (· ∈ C)
  started : w'.Started = w.Started
  noted : w'.Noted = w.Noted
  joined : ∀ x ∈ Below.joins w', Filed Γ T a x.2.sn x.2.file ∧ (x.1, x.2.blocks, x.2.sn) ∈ requests w
  answered : ∀ x ∈ Below.answers w', x ∈ responses w
variable {w : Log (scheme₇ P)} {w' : Log P.scheme} {Qa Qs : ℕ} {s : Shelf} {i : Party Γ.ρ} {run : ℕ}
theorem inward_cases {x : In₇ P} {y} (e : s.inward x = some y) :
    (∃ id S b sn f, x = .request id S b sn ∧ s sn = some f ∧ y = P.list id S ⟨b, sn.1, sn.2, f⟩) ∨ (x = .other y ∧ P.listed y = none) := by
  rcases x with _ | ⟨id, S, b, sn⟩ | x
  · cases e
  · obtain ⟨f, h, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .inl ⟨_, _, _, _, _, rfl, h, rfl⟩
  · simp only [Shelf.inward] at e
    split_ifs at e with h; cases e; exact .inr ⟨rfl, h⟩
theorem add_noted {τ : Types} {S : Scheme τ O RO} (v : Log S) {j : τ.Id} {n : ℕ} (x o l j' n' y) :
    (v.add (.step j n x o l)).Noted j' n' y ↔ (j' = j ∧ n' = n ∧ y ∈ l) ∨ v.Noted j' n' y := by
  refine ⟨fun ⟨x', o', l', m, k⟩ => ?_, ?_⟩
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact .inl ⟨rfl, rfl, k⟩
    · exact .inr ⟨_, _, _, m, k⟩
  · rintro (⟨rfl, rfl, k⟩ | ⟨x', o', l', m, k⟩)
    exacts [⟨x, o, l, List.mem_cons_self, k⟩, ⟨x', o', l', List.mem_cons_of_mem _ m, k⟩]
open Named (add_corrupt add_started sub_add)
namespace Logs
theorem start (pub) : Logs (P := P) C T a ⟨pub, C.toList.map .corrupt⟩ ⟨pub, C.toList.map .corrupt⟩ := by
  have j : Below.joins (P := P) ⟨pub, C.toList.map .corrupt⟩ = [] ∧ Below.answers (P := P) ⟨pub, C.toList.map .corrupt⟩ = [] := by simp [Below.joins, Below.answers]
  exact ⟨rfl, by funext l; simp [Log.Corrupt], by funext l; simp [Log.Corrupt], by funext _ _ _; simp [Log.Started], by funext _ _ _; simp [Log.Noted],
    by rw [j.1]; nofun, by rw [j.2]; nofun⟩
variable (h : Logs C T a w w')
include h
theorem grow (g : Grows T T') : Logs C T' a w w' := { h with joined x m := ⟨(h.joined x m).1.grow g, (h.joined x m).2⟩ }
theorem skip (x o) : Logs C T a (w.add (.step i run (.inr x) o [])) w' :=
  ⟨h.pub, (add_corrupt ..).trans h.bad, h.bad', by funext _ _ _; simp only [add_started, h.started, reduceCtorEq, and_false, false_or],
    by funext _ _ _; simp only [add_noted, h.noted, List.not_mem_nil, and_false, false_or],
    fun y m => ⟨(h.joined y m).1, (sub_add ..).subset (h.joined y m).2⟩, fun y m => (sub_add ..).subset (h.answered y m)⟩
theorem command (t o o' l) : Logs C T a (w.add (.step i run (.inl t) o l)) (w'.add (.step i run (.inl t) o' l)) :=
  ⟨h.pub, (add_corrupt ..).trans h.bad, (add_corrupt ..).trans h.bad', by funext _ _ _; simp only [add_started, h.started, Sum.inl.injEq],
    by funext _ _ _; simp only [add_noted, h.noted], h.joined, h.answered⟩
theorem step (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y) (o l) :
    Logs C T a (w.add (.step i run (.inr x) (.inner o) l)) (w'.add (.step i run (.inr y) o l)) := by
  refine ⟨h.pub, (add_corrupt ..).trans h.bad, (add_corrupt ..).trans h.bad', by funext _ _ _; simp only [add_started, h.started, reduceCtorEq, and_false],
    by funext _ _ _; simp only [add_noted, h.noted], fun z m => ?_, fun z m => ?_⟩
  · obtain ⟨v, m, q⟩ := List.mem_filterMap.1 m
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨id, S, b, sn, f, rfl, k, rfl⟩ | ⟨rfl, n⟩ := inward_cases e
      · cases (P.reads ..).1.symm.trans q
        exact ⟨hs _ _ k, List.mem_cons_self⟩
      · cases n.symm.trans q
    · exact (h.joined z (List.mem_filterMap.2 ⟨v, m, q⟩)).imp_right fun r => (sub_add ..).subset r
  · obtain ⟨v, m, q⟩ := List.mem_filterMap.1 m
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨id, S, b, sn, f, rfl, k, rfl⟩ | ⟨rfl, n⟩ := inward_cases e
      · simp only [(P.reads ..).2, ite_self, reduceCtorEq] at q
      · exact List.mem_filterMap.2 ⟨_, List.mem_cons_self, q⟩
    · exact (sub_add ..).subset (h.answered z (List.mem_filterMap.2 ⟨v, m, q⟩))
theorem allows (c : ¬ Collides T) (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y)
    (al : (model₇ P Qa Qs).allows w i run (.inr x)) : (P.model Qa Qs).allows w' i run (.inr y) := by
  obtain ⟨id, S, b, sn, f, rfl, k, rfl⟩ | ⟨rfl, n⟩ := inward_cases e
  · refine ⟨fun z m => ?_, by rw [(P.reads ..).2]; nofun⟩
    cases (P.reads ..).1.symm.trans m
    have own : Filed Γ T a sn f := hs _ _ k
    refine ⟨le_trans ?_ al, fun p m e => Filed.unique c (h.joined p m).1 (e ▸ own)⟩
    have all : ∀ z ∈ insert (id, (⟨b, sn.1, sn.2, f⟩ : Order Γ)) (Below.joins w').toFinset, Filed Γ T a z.2.sn z.2.file ∧
        (z.1, z.2.blocks, z.2.sn) ∈ insert (id, b, sn) (requests w).toFinset := fun z m => by
      rcases mem_insert.1 m with rfl | m
      · exact ⟨own, mem_insert_self ..⟩
      · exact (h.joined z (List.mem_toFinset.1 m)).imp_right fun r => mem_insert_of_mem (List.mem_toFinset.2 r)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := (insert (id, (⟨b, sn.1, sn.2, f⟩ : Order Γ)) (Below.joins w').toFinset).image fun z => (z.1, z.2.blocks, z.2.sn))
      (image_subset_iff.2 fun z m => (all z m).2))
    rw [sum_image fun z m z' m' e => ?_]
    · rfl
    obtain ⟨id₁, b₁, r₁, n₁, f₁⟩ := z; obtain ⟨id₂, b₂, r₂, n₂, f₂⟩ := z'
    have u := (all _ m).1; have u' := (all _ m').1
    cases e
    cases Filed.unique c u u'
    rfl
  · exact ⟨by rw [n]; nofun, fun z m => le_trans (card_le_card (insert_subset_insert _ fun v m => List.mem_toFinset.2 (h.answered v (List.mem_toFinset.1 m)))) (al z m)⟩
theorem won {f : Forgery (types Γ)} (v : (model₇ P Qa Qs).Protects w (strictAt 0) f.origin ∧ (model₇ P Qa Qs).New w w.Approved false 0 f) :
    (P.model Qa Qs).Protects w' (strictAt 0) f.origin ∧ (P.model Qa Qs).New w' w'.Approved false 0 f := by
  have honest : (P.model Qa Qs).Honest w' = (model₇ P Qa Qs).Honest w := by
    funext _ _; simp only [Model.Honest, Log.Party, h.bad, h.bad', h.noted]; rfl
  have enough : (P.model Qa Qs).Enough w' = (model₇ P Qa Qs).Enough w := by funext _ _; simp only [Model.Enough, honest]
  have party : w'.Party = w.Party := rfl
  have agreed {s x y} : (P.model Qa Qs).Agreed w' s x y = (model₇ P Qa Qs).Agreed w s x y := by
    simp only [Model.Agreed, enough, party, h.started]
  have reach {s x y} (r : (P.model Qa Qs).Reach w' s x y) : (model₇ P Qa Qs).Reach w s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  have line {s x y} (r : (P.model Qa Qs).Line w' s x y) : (model₇ P Qa Qs).Line w s x y := by
    induction r with
    | first => exact .first
    | next _ m c b ih => exact .next ih (agreed ▸ m) c (by simpa only [Log.Party, h.started, h.noted] using b)
  refine ⟨⟨?_, fun x r => ?_⟩, fun x l t => v.2 x (line l) ?_⟩
  · simpa only [Log.Born, Log.Party, h.started, h.noted, h.pub] using v.1.1
  · have := v.1.2 x (reach r)
    simp only [Model.Fit, honest] at this ⊢
    exact this
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, h.started ▸ m⟩
end Logs

end Glaze.Game.Joined.Naming
