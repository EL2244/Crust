import Gyre.Records.Witness.Givers
/-! # Controls: what the events on a newcomer's share and on the key read -/
noncomputable section
namespace Gyre.Records.Witness
open Common Classical
open Finset hiding image
open Gyre.Circuit (nth)
open Gyre.Engine (Party Poly)
variable {π : Primitives}

theorem sent_zero {Γ H E n} (hn : 1280 ≤ n) (old : Reshare.Name ten) (j : Party ten) (k : Fin (5 * 256)) (τ : ℕ → Fq) (h : ∀ x, τ x = 0) :
    (Reshare.slice ((Reshare.program Γ H E n (0 : Vec 5 Fq) τ (.reshare old first)).run ([.echoed, .echoed] : Engine.View ten)).1.sent j).getD k 0 = 0 := by
  rw [Reshare.tell_run _ _ _ (show 1280 * first.f ≤ n from hn)]
  rw [show ∀ v : List Fq, (Engine.Plan.tell v .stop, true).1.sent = v from fun _ => rfl, ← Reshare.gifts, Reshare.slice_gifts]
  rw [Reshare.gift, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.2, Option.getD_some]
  simp [h]
/-- Control: the event on a newcomer's share reads its value. Two honest givers of a committee with bound 1 have sent slices 0, and the stored value is
unbacked exactly if it is not 0. -/
theorem value_seen (Γ H E) (old : Label ten π) (fit : old.bare.Fit) (ho : old.record.com = first) (R : Record ten π) (hR : R.com = first) (r M k)
    (hr : 640 ≤ r) (x : Proc ten π) (e) (v : Vec 5 Fq) : let V : Script ten π := ⟨{0, 1, 2}, k, [.echoed, .echoed]⟩
    let y (i : Party ten) : Proc ten π := { x with
      party := i, job := .reshare old R r, members := some (M, e), said := [.shares V []], points := fun _ _ => 0 }
    (∀ R' r' M' V' o, old ≠ .moved o R' r' M' V') →
    (State.Unbacked Γ H E ⟨[y 0, y 1], [(0, old, 0), (1, old, 0), (2, .moved old R r M V, v)], [], []⟩ ↔ v ≠ 0) := by
  intro V y born
  have room : 1280 ≤ Reshare.size ((Job.reshare old R r).task, M) {0, 1, 2} := by
    have : old.bare.com = first := ho ▸ by cases old <;> rfl
    simp only [Reshare.size, Reshare.rowsOf, Job.task, Job.rows, Reshare.Task.com, this, Option.getD_some, Nat.unpair_pair,
      show #({0, 1, 2} : Finset (Fin 10)) - first.f = 2 by decide]
    omega
  set s : State ten π := ⟨[y 0, y 1], [(0, old, 0), (1, old, 0), (2, .moved old R r M V, v)], [], []⟩ with hs
  have st (i : Party ten) (hi : i = 0 ∨ i = 1) : s.stored i old = some 0 := by
    rcases hi with rfl | rfl <;> simp [hs, State.stored]
  have sl (i : Party ten) (hi : i = 0 ∨ i = 1) (c : Fin (5 * 256)) :
      (Reshare.slice (place Γ H E s { y i with script := some V }).1.sent (2 : Party ten)).getD c 0 = 0 := by
    simp only [Job.task, hR] at room
    simp only [place, y, V, Job.task, hR, Job.name, Option.bind_some, st i hi, Option.getD_some]
    exact sent_zero room _ _ _ _ fun x => by simp [Reshare.tape, nth]
  constructor
  · rintro ⟨j, o, R', r', M', V', w, hm, no⟩ rfl
    simp only [hs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, h, rfl⟩
    · exact born _ _ _ _ _ h.symm
    · exact born _ _ _ _ _ h.symm
    cases h
    refine no ⟨fit, ho ▸ first_ok, ?_, 0, fun c => ⟨Reshare.Committee.cut_zero _, rfl, fun z hz => ?_⟩⟩
    · rw [ho]
      refine (by decide : first.f < #({0, 1} : Finset (Fin 10))).trans_le (card_le_card fun j hj => mem_filter.2 ⟨?_, ?_, y j, ⟨?_, rfl, rfl, .head _⟩, rfl⟩)
      · revert j; decide
      · rw [st j (by simpa using hj)]; rfl
      · rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hs]
    · have : z = y 0 ∨ z = y 1 := by simpa [hs] using hz.1
      rcases this with rfl | rfl
      · rw [sl 0 (.inl rfl)]; simp [Reshare.Committee.at]
      · rw [sl 1 (.inr rfl)]; simp [Reshare.Committee.at]
  · intro hv
    refine ⟨2, old, R, r, M, V, v, by simp [hs], fun ⟨_, _, _, P, hP⟩ => hv (funext fun c => ?_)⟩
    obtain ⟨cut, at0, e⟩ := hP c
    have e0 := (e (y 0) ⟨by simp [hs], rfl, rfl, .head _⟩).trans (sl 0 (.inl rfl) c)
    have e1 := (e (y 1) ⟨by simp [hs], rfl, rfl, .head _⟩).trans (sl 1 (.inr rfl) c)
    rw [ho] at cut e0 e1
    have := first_ok.poly_unique (K := {0, 1}) (by decide) (by decide) cut (Reshare.Committee.cut_zero _) fun i hi => by
      rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl
      · exact e0.trans (by simp [Reshare.Committee.at])
      · exact e1.trans (by simp [Reshare.Committee.at])
    rw [← at0, this]; rfl
/-- One value and any secret lie on a polynomial of the committee's degree. -/
theorem lone {p : Engine.Setup} (c : Reshare.Committee p) (ok : c.Ok) (one : 1 ≤ c.f) (i : Party p) (hi : i ∈ c.members) (u s : Fq) :
    ∃ P : Poly p, c.cut P = P ∧ P 0 = s ∧ u = c.at P i := by
  have nz := ok.2.2.2.2.2 i hi
  let L : Polynomial Fq := .C s + .C ((u - s) / c.point i) * .X
  have nd : L.natDegree ≤ c.f := le_trans (by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)) one
  refine ⟨fun j => L.coeff j, (Reshare.coeff_spec ok nd).1, by simp [L], ?_⟩
  rw [(Reshare.coeff_spec ok nd).2 i]
  simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp
  ring
/-- Control: the event on the key, and so the conclusion of `OfKey`, does not read the value that a lone newcomer stores. -/
theorem kept (E) (R₀ R : Record ten π) (hR : R.com = first) (r₀ M₀ V₀ rho r M V) (procs) (v : Vec 5 Fq) :
    let old : Label ten π := .born R₀ r₀ M₀ V₀ rho (image (E rho) (0, 0))
    ¬ State.Loses E ⟨procs, [(0, old, 0), (1, old, 0), (2, .moved old R r M V, v)], [], []⟩ := by
  intro old ⟨a, _, many, no⟩
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) many)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hw
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  have key : a.bare.key = (rho, image (E rho) (0, 0)) := by
    simp only [decide_eq_true_eq] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> (rw [← h1.2]; rfl)
  refine no ⟨(0, 0), ⟨by simp [size], by simp [size]⟩, by rw [key], fun b _ _ => ?_⟩
  by_cases hb : b = .moved old R r M V
  · subst hb
    choose P hP using fun k => lone first first_ok le_rfl 2 (by decide) (v k) 0
    refine ⟨P, fun k => ⟨show R.com.cut _ = _ from hR ▸ (hP k).1, (hP k).2.1.trans (by simp [modq]), fun j w h => ?_⟩⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
    · cases h
    · cases h
    · exact show _ = R.com.at _ _ from hR ▸ (hP k).2.2
  · refine ⟨0, fun k => ⟨Reshare.Committee.cut_zero _, by simp [modq], fun j w h => ?_⟩⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, h, -⟩
    · simp [Reshare.Committee.at]
    · simp [Reshare.Committee.at]
    · exact absurd h hb
/-- Witness: the premises of `OfKey` hold together in a written state, whose two givers are built from any given process. -/
theorem backed_kept (Γ H E) (x : Proc ten π) : ∃ s : State ten π, ¬ s.Unbacked Γ H E ∧ ¬ s.Loses E ∧
    ∃ i old R r M V u, (i, Label.moved old R r M V, u) ∈ s.disk :=
  let R : Record ten π := ⟨0, first, fun _ => x.spare.1⟩; let M : Engine.Members ten := fun _ => none
  ⟨_, fun h => (value_seen Γ H E (.born R 0 M ⟨∅, fun _ => none, []⟩ 0 (image (E 0) (0, 0))) (show first.Fit from show #_ ≤ _ by decide) rfl R rfl
    640 M (fun _ => none) le_rfl x R.keys 0 nofun).1 h rfl, kept E R R rfl _ _ _ _ _ _ _ _ 0, _, _, _, _, _, _, _, .tail _ (.tail _ (.head _))⟩
end Gyre.Records.Witness
