import Moulin.Proof.Engine.RunWholeOpen
import MoulinUnaided.Carries.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunShape
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}

theorem opens_stepsC (hμ : μ.Opening ρ s) (c : ℕ) (j : Party G) (t : Task G) (x : FirstDraws G) :
    Opens j (j ∈ t.old) (μ.stepsC ρ s c j t x) := by
  unfold Mode.stepsC
  split_ifs with h1 h2
  · exact (hμ c t j x).weaken fun _ => trivial
  · exact (opens_memberC _ j x).weaken fun _ => trivial
  · exact (opens_newcomer j _).weaken fun h => absurd h h2
theorem World.Opened.movesC (h : w.Opened) (hs : w.Sane ρ) (hμ : μ.Opening ρ s) {x : Move F} {w' : World G}
    (hm : MovesC ρ s μ x w w') : w'.Opened := by
  cases hm with
  | stay => exact h
  | @start _ j t x y hS _ hy =>
    have h1 := h.push j t x
    have ha0 : (w.push (.fresh j t x)).runs[w.runs.length]? = some (.fresh j t x) := by simp [World.push]
    rcases opens_stepsC hμ _ j t x y hy with rfl | ⟨m, k, rfl, he, h2⟩
    · exact h1.set (τ := []) ha0 (fun hn => absurd rfl hn) (by simp [Run.fresh]) (fun _ _ e => by simp at e)
        (fun _ _ e => by simp at e) (fun hl => by simp [Run.fresh] at hl) (by simp)
    · have ht : (m.echo.filter ((Run.fresh j t x).party ∈ ·.senders (Run.fresh j t x).dg.1)).toList.map
          (fun e => (⟨(Run.fresh j t x).party, e, (Run.fresh j t x).dg, m.dealing, m.coin⟩ : Tag G)) = [] := by simp [he]
      show World.Opened { w.push (.fresh j t x) with runs := _, tags := _ ++ _ }
      rw [ht]
      refine h1.set ha0 (fun hn => absurd rfl hn) (by simp [Run.fresh]) (fun e k hw _ => ?_) (fun _ _ _ e => by simp [Run.fresh] at e)
        (fun hl => by simp [Run.fresh] at hl) (by simp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      exact ⟨he, h2⟩
  | @reply _ c a e k r held off g v y ha hw hA h4 hy =>
    obtain ⟨hv1, hv2, -, -⟩ := fourth_if h4
    have hv : v.Opened := h.of_eq hv1 hv2
    have hva : v.runs[c]? = some a := hv1 ▸ ha
    have ham : a ∈ w.runs := List.mem_of_getElem? ha
    have hk0 : a.kept = none := by
      cases hk : a.kept with
      | none => rfl
      | some _ => have := hs.kept a ham (by simp [hk]); rw [hw] at this; cases this
    by_cases h0 : a.dg.2 = []
    · obtain ⟨he0, hsec⟩ := h.zero a ham e k hw h0
      rcases hsec (v.got μ a e r held off g) y hy with rfl | ⟨m', k', rfl, he1, ht⟩
      · dsimp only [World.after]
        refine hv.set hva (fun hn => absurd h0 hn) (fun hk => by simp [World.heard, hk0] at hk) (fun _ _ e => by simp at e)
          (fun _ _ e => by simp at e) (fun hl => by simp [World.heard, h0] at hl) (by simp)
      · dsimp only [World.after]
        refine hv.set hva (fun hn => absurd h0 hn) (fun hk => by simp [World.heard, hk0] at hk)
          (fun _ _ _ e => by simp [World.heard] at e) (fun e' k'' hw' _ => ?_) (fun hl => by simp [World.heard, h0] at hl) ?_
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hw'); exact he1
        · intro τ' hτ' _ r' hr' ho'
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 hτ'
          have hr'' : r :: a.dg.2 = [r'] := hr'
          rw [h0] at hr''
          obtain rfl : r = r' := (List.cons.inj hr'').1
          refine ⟨rfl, rfl, ?_, fun i => ?_⟩
          · show (r :: a.dg.2).getLast? = some r; rw [h0]; rfl
          · show r.body.ring _ = (if r :: a.dg.2 = [] then m'.body.ring else a.first) _
            rw [if_neg (List.cons_ne_nil _ _)]; exact ht ho' i
    · obtain ⟨b, τ, e', hbs, hbd, -, -, -, hbf, -, hτ⟩ := after_spec μ v c (v.heard μ a e r off) y
      rw [e']
      have hd : (v.heard μ a e r off).dg = (a.dg.1, r :: a.dg.2) := rfl
      refine hv.set hva (fun _ => ⟨hbs, by rw [hbd]; rfl, by rw [hbd]; exact List.suffix_cons _ _, hbf (by simp [hd])⟩) ?_ ?_ ?_ ?_ ?_
      · intro _; rw [hbd, hd]; simp only [List.length_cons]
        have := List.length_pos_of_ne_nil h0; omega
      · intro _ _ _ hb0; rw [hbd, hd] at hb0; simp at hb0
      · intro _ _ _ hb1; rw [hbd, hd] at hb1; simp only [List.length_cons] at hb1
        exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      · intro _
        rw [hbd, hbs, hd]; simp only [List.getLast?_cons_of_ne_nil h0]
        refine tests_of_suffix (w := v) (List.suffix_append _ _) ?_
        by_cases h1 : a.dg.2.length = 1
        · obtain ⟨r1, hr1⟩ := List.length_eq_one_iff.1 h1
          have he := h.one a ham e k hw h1
          have hwt : w.Tests a.party .one a.dg := hA.2 .one (by rw [he]; rfl)
          have : (a.dg.1, a.dg.2.getLast?.toList) = a.dg := Prod.ext rfl (by simp [hr1])
          rw [this]
          exact tests_of_suffix (by rw [hv2]) hwt
        · have h2 : 2 ≤ a.dg.2.length := by have := List.length_pos_of_ne_nil h0; omega
          exact tests_of_suffix (by rw [hv2]) (h.late a ham h2)
      · intro τ' hτ' _ r' hr' _
        obtain ⟨-, e3⟩ := hτ τ' hτ'
        rw [e3, hd] at hr'; simp only at hr'
        exact absurd (List.cons.inj hr').2 h0
  | refuse ha _ | audit ha _ => exact h.drop ha
  | four _ _ _ h4 => exact h.of_eq h4.frame.1 h4.frame.2.1
  | pass => exact h.of_eq rfl rfl
theorem ReachC.opened (h : ReachC ρ s μ w) (hμ : μ.Opening ρ s) : w.Opened := by
  induction h with
  | empty => exact opened_empty
  | step hr hm ih => exact ih.movesC hr.sane hμ hm
end Moulin.Engine
