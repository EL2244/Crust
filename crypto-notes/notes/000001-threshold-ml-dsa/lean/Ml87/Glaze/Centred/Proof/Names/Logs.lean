import Ml87.Glaze.Centred.Proof.Names.Defs
-- A copy of `Glaze.Centred.Proof.Names.Logs` at the constants of ML-DSA-87.
/-! # The two logs -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable {T T' : Table₇} {a : Rho × Mat} {w : Log (scheme₇ D)} {w' : Log D.scheme} {Qa Qs Qr : ℕ} {s : Shelf} {i : Party Γ.ρ} {run : ℕ}

theorem Shelf.order_some {S : Finset (Party Γ.ρ)} {b sn B} (e : s.order S b sn = some B) :
    B.blocks = b ∧ B.sn = sn ∧ rowOf S sn = some B.row ∧ (Shelved Γ T a s → Known T a B) := by
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨f, hf, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  rcases sn with _ | x
  · cases hf; exact ⟨rfl, rfl, hr, fun _ => rfl⟩
  · cases hr; exact ⟨rfl, rfl, rfl, fun h => h x f hf⟩
theorem Shelf.inward_cases {x : In₇ Γ} {y} (e : s.inward x = some y) :
    (∃ id S b sn B, x = .request id S b sn ∧ s.order S b sn = some B ∧ y = (.pool1 id S B, fun _ => none)) ∨
    (∃ id b r r' os, x = .other (.answer id b r, os) ∧ y = (.answer id b r', os)) ∨
    (x = .other y ∧ (∀ id S B, y.1 ≠ .pool1 id S B) ∧ ∀ id b r, y.1 ≠ .answer id b r) := by
  rcases x with _ | ⟨id, S, b, sn⟩ | ⟨x, os⟩
  · cases e
  · obtain ⟨B, h, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .inl ⟨_, _, _, _, _, rfl, h, rfl⟩
  · cases x <;> cases e <;> first | exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩) | exact .inr (.inr ⟨rfl, nofun, nofun⟩)
theorem Shelved.known (h : Shelved Γ T a s) {x : In₇ Γ} {id S B os} (e : s.inward x = some (.pool1 id S B, os)) : Known T a B := by
  obtain ⟨_, _, _, _, _, -, o, e⟩ | ⟨_, _, _, _, _, -, e⟩ | ⟨-, e, -⟩ := Shelf.inward_cases e
  · cases e; exact (Shelf.order_some o).2.2.2 h
  · cases e
  · exact (e _ _ _ rfl).elim

section Events
variable {τ : Types} {S : Scheme τ O RO} (v : Log S) {j : τ.Id} {n : ℕ}
theorem add_corrupt (x o l) : (v.add (.step j n x o l)).Corrupt = v.Corrupt := funext fun _ => by simp [Log.Corrupt, Log.add]
theorem add_started (x o l j' n' t) : (v.add (.step j n x o l)).Started j' n' t ↔ (j' = j ∧ n' = n ∧ .inl t = x) ∨ v.Started j' n' t := by
  simp [Log.Started, Log.add, exists_or]
theorem add_noted (x o j' n' y) : (v.add (.step j n x o [])).Noted j' n' y ↔ v.Noted j' n' y := by
  refine ⟨fun ⟨x', o', l, m, k⟩ => ?_, fun ⟨x', o', l, m, k⟩ => ⟨x', o', l, List.mem_cons_of_mem _ m, k⟩⟩
  rcases List.mem_cons.1 m with m | m
  · cases m; cases k
  · exact ⟨_, _, _, m, k⟩
theorem sub_add {γ : Type} (f : Event S → Option γ) (e) : (v.events.filterMap f).Sublist ((v.add e).events.filterMap f) :=
  (List.sublist_cons_self ..).filterMap f
end Events
theorem plain_events {γ : Type} (F : Event (scheme₂ Γ) → Option γ) (G : Event D.scheme → Option γ)
    (h : ∀ i n x o l, F (.step i n (x.map id (·.1)) o.1 l) = G (.step i n x o l)) (h' : ∀ i, F (.corrupt i) = G (.corrupt i)) :
    (plainLog (D.log w')).events.filterMap F = w'.events.filterMap G := by
  simp only [plainLog, Draws.log, List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun | .step .. => h .. | .corrupt _ => h' _)

namespace Logs
theorem start (pub) : Logs (D := D) C T a ⟨pub, C.toList.map .corrupt⟩ ⟨pub, C.toList.map .corrupt⟩ := by
  have j : joins (D := D) ⟨pub, C.toList.map .corrupt⟩ = [] ∧ Named.answered (D := D) ⟨pub, C.toList.map .corrupt⟩ = [] := by simp [joins, Named.answered]
  exact ⟨rfl, by funext l; simp [Log.Corrupt], by funext l; simp [Log.Corrupt], by simp [Log.Started], by simp [Log.Noted], by simp [Log.Noted],
    by rw [j.1]; exact Nat.zero_le _, by rw [j.1]; nofun, by rw [j.2]; nofun⟩
variable (h : Logs C T a w w')
include h
theorem grow (g : Grows T T') : Logs C T' a w w' := { h with joined x m := ⟨(h.joined x m).1.grow g, (h.joined x m).2⟩ }
theorem skip (x o) : Logs C T a (w.add (.step i run (.inr x) o [])) w' :=
  ⟨h.pub, (add_corrupt ..).trans h.bad, h.bad', fun _ _ _ => by simp only [add_started, h.started, reduceCtorEq, and_false, false_or],
    fun _ _ _ => mt (add_noted ..).1 (h.noted _ _ _), h.noted', h.count.trans (sub_add ..).length_le,
    fun y m => ⟨(h.joined y m).1, (sub_add ..).subset (h.joined y m).2⟩, fun y m => (sub_add ..).subset (h.answered y m)⟩
theorem command (t o o') : Logs C T a (w.add (.step i run (.inl t) o [])) (w'.add (.step i run (.inl t) o' [])) :=
  ⟨h.pub, (add_corrupt ..).trans h.bad, (add_corrupt ..).trans h.bad', fun _ _ _ => by simp only [add_started, h.started, Sum.inl.injEq],
    fun _ _ _ => mt (add_noted ..).1 (h.noted _ _ _), fun _ _ _ => mt (add_noted ..).1 (h.noted' _ _ _), h.count, h.joined, h.answered⟩
theorem step (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y) {o o'}
    (same : ∀ id b r os, x = .other (.answer id b r, os) → o = .inner o') :
    Logs C T a (w.add (.step i run (.inr x) o [])) (w'.add (.step i run (.inr y) o' [])) := by
  have k := h.skip (i := i) (run := run) x o
  suffices (joins (w'.add (.step i run (.inr y) o' []))).length ≤ (requests (w.add (.step i run (.inr x) o []))).length ∧
      (∀ z ∈ joins (w'.add (.step i run (.inr y) o' [])), Known T a z.2 ∧
        (z.1, z.2.blocks, some z.2.row, z.2.sn) ∈ requests (w.add (.step i run (.inr x) o []))) ∧
      ∀ z ∈ Named.answered (w'.add (.step i run (.inr y) o' [])), z ∈ answers (w.add (.step i run (.inr x) o [])) from
    ⟨h.pub, k.bad, (add_corrupt ..).trans h.bad', fun _ _ _ => by simp only [add_started, h.started, reduceCtorEq, and_false, false_or],
      k.noted, fun _ _ _ => mt (add_noted ..).1 (h.noted' _ _ _), this.1, this.2.1, this.2.2⟩
  obtain ⟨id, S, b, sn, B, rfl, q, rfl⟩ | ⟨id, b, r, r', os, rfl, rfl⟩ | ⟨rfl, n, n'⟩ := Shelf.inward_cases e
  · obtain ⟨rfl, rfl, q₁, q₂⟩ := Shelf.order_some (T := T) (a := a) q
    refine ⟨Nat.succ_le_succ h.count, fun z m => ?_, k.answered⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨q₂ hs, q₁ ▸ List.mem_cons_self⟩
    · exact k.joined z m
  · refine ⟨k.count, k.joined, fun z m => ?_⟩
    obtain ⟨v, m, q⟩ := List.mem_filterMap.1 m
    rcases List.mem_cons.1 m with rfl | m
    · cases same _ _ _ _ rfl
      rcases o' with ⟨⟨_ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _, _⟩ <;> cases q
      exact List.mem_cons_self
    · exact k.answered z (List.mem_filterMap.2 ⟨v, m, q⟩)
  · obtain ⟨y, os⟩ := y
    cases y <;> first | exact (n _ _ _ rfl).elim | exact (n' _ _ _ rfl).elim | exact ⟨k.count, k.joined, k.answered⟩
theorem allows (c : ¬ Collides T) (hs : Shelved Γ T a s) {x y} (e : s.inward x = some y)
    (al : (model₇ D Qa Qs Qr).allows w i run (.inr x)) : (D.model Qa Qs Qr).allows w' i run (.inr y) := by
  obtain ⟨id, S, b, sn, B, rfl, q, rfl⟩ | ⟨id, b, r, r', os, rfl, rfl⟩ | ⟨rfl, n, n'⟩ := Shelf.inward_cases e
  · obtain ⟨rfl, rfl, q₁, q₂⟩ := Shelf.order_some (T := T) (a := a) q
    refine (congrArg (fun l : List (B32 × Order Γ) => ∑ p ∈ insert (id, B) l.toFinset, p.2.size ≤ Qa ∧ l.length < Qr)
      (plain_events (w' := w') _ _ (fun _ _ x _ _ => ?_) fun _ => rfl : _ = joins w')).mpr ⟨le_trans ?_ al.1, h.count.trans_lt al.2⟩
    · rcases x with _ | ⟨x, _⟩; rfl; cases x <;> rfl
    have all : ∀ z ∈ insert (id, B) (joins w').toFinset, Known T a z.2 ∧ (z.1, z.2.blocks, some z.2.row, z.2.sn) ∈
        insert (id, B.blocks, rowOf S B.sn, B.sn) (requests w).toFinset := fun z m => by
      rcases mem_insert.1 m with rfl | m
      · exact ⟨q₂ hs, q₁ ▸ mem_insert_self ..⟩
      · exact (h.joined z (List.mem_toFinset.1 m)).imp_right fun r => mem_insert_of_mem (List.mem_toFinset.2 r)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (s := (insert (id, B) (joins w').toFinset).image fun z => (z.1, z.2.blocks, some z.2.row, z.2.sn))
      (image_subset_iff.2 fun z m => (all z m).2))
    rw [sum_image fun z m z' m' e => ?_]
    · rfl
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    have nm : z.2.name = z'.2.name := by simpa [Order.sn, comp_def] using congrArg (Option.map Prod.snd) e.2.2.2
    exact Prod.ext e.1 ((all z m).1.unique c (all z' m').1 (by simp only [bare, e.2.1, e.2.2.1, nm]))
  · refine (congrArg (fun l : List (B32 × ℕ) => #(insert (id, b) l.toFinset) ≤ Qs)
      (plain_events (w' := w') _ _ (fun _ _ x o _ => ?_) fun _ => rfl : _ = Named.answered w')).mpr (le_trans (card_le_card
        (insert_subset_insert _ fun z m => List.mem_toFinset.2 (h.answered z (List.mem_toFinset.1 m)))) al)
    rcases x with _ | ⟨x, _⟩; rfl
    cases x <;> try rfl
    rcases o with ⟨u | _ | _ | _ | _ | _ | _, _⟩ <;> try rfl
    cases u <;> rfl
  · obtain ⟨y, os⟩ := y
    cases y <;> first | exact (n _ _ _ rfl).elim | exact (n' _ _ _ rfl).elim | trivial
theorem won {f : Forgery (types Γ)} (v : (model₇ D Qa Qs Qr).Protects w (strictAt 0) f.origin ∧ (model₇ D Qa Qs Qr).New w w.Approved false 0 f) :
    (D.model Qa Qs Qr).Protects w' (strictAt 0) f.origin ∧ (D.model Qa Qs Qr).New w' w'.Approved false 0 f := by
  have agreed {s x y} : (D.model Qa Qs Qr).Agreed w' s x y = (model₇ D Qa Qs Qr).Agreed w s x y := by
    simp only [Model.Agreed, Model.Enough, Model.Honest, Log.Party, h.started, h.bad, h.bad', h.noted, h.noted', exists_false, and_false]
  have reach {s x y} (r : (D.model Qa Qs Qr).Reach w' s x y) : (model₇ D Qa Qs Qr).Reach w s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  refine ⟨⟨.inl ?_, fun x r => ?_⟩, fun x l t => v.2 x ?_ ?_⟩
  · exact h.pub ▸ v.1.1.resolve_right fun ⟨_, _, _, _, _, _, _, m⟩ => h.noted _ _ _ m
  · have := v.1.2 x (reach r)
    simp only [Model.Fit, Model.Honest, Log.Party, h.bad, h.bad', h.noted, h.noted', exists_false, and_false] at this ⊢
    exact this
  · cases l with
    | first => exact .first
    | next _ _ _ m => obtain ⟨_, _, _, _, _, m⟩ := m; exact (h.noted' _ _ _ m).elim
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, (h.started ..).1 m⟩
end Logs

end Glaze.Game.Named
