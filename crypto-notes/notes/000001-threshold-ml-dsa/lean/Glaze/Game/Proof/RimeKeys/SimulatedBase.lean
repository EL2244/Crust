import Glaze.Game.Proof.RimeKeys.Tools
import Glaze.Game.Proof.Generated.PlantSimulatedKeys
import Glaze.Game.Proof.Generated.ShiftSessionsPlain
/-! # Deals with one piece for each party, logs without refused steps, and the simulator under the caller -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
variable {ρ : Row} {Γ : Setting} {R : ℕ}

/-! ## Deals -/
theorem compl_eq (e : ρ.T = ρ.N) {U : PieceSet ρ} {i : Party ρ} (h : i ∉ U.1) : U.1ᶜ = {i} := by
  have c : #U.1ᶜ = 1 := by have := i.pos; rw [card_compl, U.2, Fintype.card_fin]; omega
  obtain ⟨a, ha⟩ := card_eq_one.1 c
  have : i ∈ ({a} : Finset (Party ρ)) := ha ▸ mem_compl.2 h
  rw [ha, mem_singleton.1 this]
theorem secret_dealOf (e : ρ.T = ρ.N) (s : Party ρ → Pair) : (dealOf s).secret = ∑ i, s i := by
  have one (U : PieceSet ρ) : ∑ i ∈ U.1ᶜ, s i = ∑ i, if i ∉ U.1 then s i else 0 := by
    rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
  simp only [Deal.secret, dealOf, Pi.zero_apply, sub_zero, one]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have c : #(univ.erase i) = ρ.T - 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, e]
  rw [sum_eq_single ⟨univ.erase i, c⟩ (fun U _ ne => if_neg fun h => ne (Subtype.ext ?_)) fun h => (h (mem_univ _)).elim]
  · simp
  · rw [← compl_compl U.1, compl_eq e h, compl_singleton]
theorem heldBy_single (e : ρ.T = ρ.N) (s : Party ρ → Pair) (i : Party ρ) : (dealOf (Pi.single i (s i))).heldBy i = (dealOf s).heldBy i := by
  simp only [Deal.heldBy, dealOf, Deal.mk.injEq, and_true]
  funext U; split
  · rfl
  · next h => rw [compl_eq e h]; simp
/-- The shift that the simulator names gives the image of the hidden piece beside the other images. -/
theorem key_named (e : Γ.ρ.T = Γ.ρ.N) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (x : Made Γ.ρ) (y : Image) :
    (begun₃ x.drawn ((shown C j x).1.deal.secret - (0, centred y))).1.1 = (x.1, image x.1.2 ((x.2.1 j).getD 0) + y) := by
  have last : image x.1.2 (0, centred y) = y := by simp [image, modq_zero, app_zero, modq_centred]
  have key : (Generated.shift x.2.1.deal ((shown C j x).1.deal.secret - (0, centred y))).secret = (x.2.1 j).getD 0 + (0, centred y) := by
    have a : x.2.1.deal.secret = (x.2.1 j).getD 0 + (shown C j x).1.deal.secret := by
      simp only [Pieces.deal, secret_dealOf e, shown]
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), update_self,
        sum_congr rfl fun l hl => congrArg (Option.getD · 0) (update_of_ne (ne_of_mem_erase hl) _ x.2.1)]
      cases x.2.1 j <;> simp
    rw [Generated.Waiting.secret_shift, a]; abel
  show (x.1, image x.1.2 (Generated.shift x.2.1.deal _).secret) = _
  rw [key, image_add, last]

/-! ## Logs -/
/-- A refused step that asks for no pool. -/
def Idle : Event (scheme₃ Γ) → Prop
  | .step _ _ (.inr (.pool1 .., _)) _ _ => False
  | .step _ _ (.inr _) o n => o = (.inner .refused, none) ∧ n = []
  | _ => False
/-- The second list is the first without some such steps. -/
inductive Thins : List (Event (scheme₃ Γ)) → List (Event (scheme₃ Γ)) → Prop
  | nil : Thins [] []
  | keep (e) {l l'} : Thins l l' → Thins (e :: l) (e :: l')
  | drop {e l l'} : Idle e → Thins l l' → Thins (e :: l) l'
variable {l l' : List (Event (scheme₃ Γ))}
theorem Thins.sub (h : Thins l l') : ∀ e ∈ l', e ∈ l := by
  induction h with
  | nil => exact fun _ => id
  | keep e _ ih => exact fun a ha => (List.mem_cons.1 ha).elim (· ▸ List.mem_cons_self) fun b => List.mem_cons_of_mem _ (ih a b)
  | drop _ _ ih => exact fun a ha => List.mem_cons_of_mem _ (ih a ha)
theorem Thins.plain (h : Thins l l') (p : Plain l) : Plain l' := fun e he => p e (h.sub e he)
theorem Thins.allows (h : Thins l l') (pub pub') {Qa Qs Qr i run y} :
    (model₃ Γ Qa Qs Qr).allows ⟨pub, l⟩ i run y ↔ (model₃ Γ Qa Qs Qr).allows ⟨pub', l'⟩ i run y := by
  have same {β : Type} (f : Event (scheme₂ Γ) → Option β) (hf : ∀ i run z n, (∀ id S B, z ≠ .pool1 id S B) → f (.step i run (.inr z) (.inner .refused) n) = none) :
      (plainLog ⟨pub, l⟩).events.filterMap f = (plainLog ⟨pub', l'⟩).events.filterMap f := by
    simp only [plainLog]
    induction h with
    | nil => rfl
    | keep e _ ih => simp only [List.map_cons, List.filterMap_cons, ih]
    | @drop e _ _ d _ ih =>
      rcases e with ⟨i, run, t | ⟨z, os⟩, o, n⟩ | i
      · exact d.elim
      · have : (∀ id S B, z ≠ .pool1 id S B) ∧ o = (.inner .refused, none) := by
          cases z <;> first | exact d.elim | exact ⟨nofun, d.1⟩
        rw [List.map_cons, List.filterMap_cons_none (by rw [this.2]; exact hf i run z n this.1), ih]
      · exact d.elim
  simp only [model₃, model₂]
  rw [same _ fun _ _ z _ h => by cases z <;> first | rfl | exact (h _ _ _ rfl).elim, same _ fun _ _ z _ _ => by cases z <;> rfl]

/-! ## The simulator under the caller -/
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {tests : ℕ → Pair → Prop} {runs : Party Γ.ρ → ℕ}
abbrev Desk (Γ : Setting) (R : ℕ) := (Party Γ.ρ × ℕ → Secrets) × Lab Γ R
variable (test C j) in
def feign (E : Fin R → Shown Γ.ρ) : (y : Inner Γ) → Desk Γ R → OnOffer Γ R (y.Ans × Desk Γ R)
  | .hash z, g => (fun r => (r.1, g.1, r.2)) <$> below₇ C none (.inl (.inl z)) g.2
  | .ora z, g => (fun r => (r.1, g.1, r.2)) <$> below₇ C none (.inl (.inr z)) g.2
  | .ask c x, g => (fun r => (r.1, g.1, r.2)) <$> below₇ C c (.inr x) g.2
  | .act i run x, g => (fun r => (r.1, update g.1 (i, run) r.2.1, r.2.2)) <$> pretend₇ test C j E i run x (g.1 (i, run), g.2)
theorem planting_eq (A : Adversary (scheme₇ Γ tests) (Result Γ)) (E : Fin (runs j) → Shown Γ.ρ) : planting test C j n Qr tests runs A E =
    (fun r => (r.2.2.number r.1.1.first, ⟨holding r.1.1.k, r.1.2.1, r.1.2.2⟩)) <$>
      (caller C n Qr tests runs A).serve (feign test C j E) (fun _ => {}, {}) := by
  have e (x) (u : Top Γ tests × Desk Γ (runs j)) : (fun a => (a.1, a.2.1.1, (fun i run => (a.2.1.2 i run, a.2.2.1 (i, run))), a.2.2.2)) <$>
      ((fun a => (a.1.1, a.1.2, a.2)) <$> (ruling C n Qr tests runs x u.1).serve (feign test C j E) u.2) =
      planter test C j n Qr tests runs E x (u.1.1, (fun i run => (u.1.2 i run, u.2.1 (i, run))), u.2.2) := by
    obtain ⟨⟨w, st⟩, sec, g⟩ := u
    rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · simp only [ruling, serve_map, serve_call, feign, Functor.map_map, planter]
    · simp only [ruling, serve_map, serve_call, feign, Functor.map_map, planter]
    · simp only [ruling, planter]; split
      · have := serve_abs (fun u : Secrets × Lab Γ (runs j) => ((update sec (i, run) u.1, u.2) : Desk Γ (runs j))) (h := pretend₇ test C j E i run)
          (h' := fun o s => feign test C j E (.act i run o) s) (fun o s => by simp only [feign, update_self, update_idem])
          (control₇ True i x (st i run)) (sec (i, run), g)
        simp only [update_eq_self] at this
        simp only [serve_seq, serve_via, serve_call, ← this, serve_pure, _root_.map_bind, _root_.bind_map_left, map_pure]
        refine congrArg _ (funext fun r => congrArg Prog.ret ?_)
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun l => funext fun k => ?_) rfl))
        by_cases a : l = i
        · subst a; by_cases b : k = run
          · subst b; simp
          · simp [b]
        · simp [a]
      · rfl
    · rfl
    · simp only [ruling, planter]; split
      · simp only [serve_map, serve_call, feign, Functor.map_map]
      · rfl
  have := Generated.Pick.serve_joined (fun a : Top Γ tests × Desk Γ (runs j) => (a.1.1, (fun i run => (a.1.2 i run, a.2.1 (i, run))), a.2.2)) e
    (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none)) (⟨(), C.toList.map .corrupt⟩, fun _ _ => none) (fun _ => {}, {})
    fun a => pure (a.2.2.2.number a.1.1.first, (⟨holding a.1.1.k, a.1.2.1, a.1.2.2⟩ : Forgery (types Γ)))
  rw [caller, serve_map, Functor.map_map, ← bind_pure_comp]
  exact this

end Glaze.Game.RimeKeys.Plant.Simulating
