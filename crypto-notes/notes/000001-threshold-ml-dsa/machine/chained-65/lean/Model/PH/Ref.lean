import Model.PH.Defs
import Model.SKC.End
import Model.SR.Main
import Model.PA.Main
import Model.PH.Legal
/-! From real disks to the question. -/
namespace E2E.SR.En
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.PL E2E.SKC
attribute [local irreducible] unifT
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem root_mem (H : RInv c s x σ z) {p : Party} {d : RDisk} (hd : d ∈ s.disk p) {r} (e : (termOf σ.names (some d.name)).root = some r) :
    r ∈ z.w.1.runs := by
  obtain ⟨P, ρ, d', _, _, _, _, _, _, _, _, _, _, _, a4, _⟩ := H.inv.disk _ d hd
  obtain ⟨⟨t, n⟩, ht, _⟩ := Option.map_eq_some_iff.1 a4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r', e1, e2⟩ := H.inv.names _ _ _ ht
  simp only [termOf, ht, Option.map_some, Option.getD_some] at e
  rw [e1] at e; cases e; exact e2

theorem end_found (H : RInv c s x σ z) (o : (Party × Nat) × Vec) :
    ((rfoundC c.U c.E o s).run (kst K c.cd c.nk c.cm) x).E (fun u => ind u.1)
      ≤ ((guessedC c.W (place c.cap σ o) z.w.1).run (vst c.E c.cap (unifT Om)) z.w.2).Pr (·.1) := by
  unfold rfoundC Dist.Pr
  by_cases h : Found o s ∧ RConsistent c.U c.E s ∧ AllStored c.U s
  case neg => rw [decide_eq_false h, E_false]; exact E_nonneg _ fun _ => ind_nonneg _
  obtain ⟨⟨d, hd, hit, i0, mk⟩, ⟨des, X, _, con⟩, sto⟩ := h
  have md := List.mem_of_getElem? hd
  obtain ⟨xs, -, k, fam, xt, fit, -, each⟩ := con _ _ mk
  have all := sto _ _ mk
  dsimp only at fit each all
  obtain ⟨a, r, a1, a2, a3, a4, a5, -⟩ := disk_at H md
  generalize hq : code c.cap o.1.1.1 (idxOf σ.names (some d.name)) = q at a1 a4
  have wc : c.W.com q = c.U.com o.1.1.1 := hq ▸ wide_com _ (H.inv.toInv0.idx_le _)
  have wg : c.W.good q = c.U.good o.1.1.1 := by unfold Setup.good; rw [wc]
  have ep : place c.cap σ o = ((q, o.1.1.2), o.2) := by
    simp only [place, H.shadow, erase, List.getElem?_map, hd, Option.map_some, eraseD, ← hq]
  have mem : ∀ i ∈ c.U.good o.1.1.1, ∃ d', z.w.1.disk (atId q i) = some d' ∧ d'.name = a.name ∧ d'.key = a.key ∧
      (z.w.2.1.disk (atId q i)).sec = fam i ∧ d.key = k := fun i hi => by
    obtain ⟨e, he, en⟩ := all i hi
    obtain ⟨b, _, b1, b2, b3, b4, -⟩ := disk_at H he
    have ek := (des.one _ _ e he d md (.inl en)).1
    rw [en] at b1 b2 b4
    have w : (code c.cap (atId o.1.1.1 i).1 (idxOf σ.names (some d.name)), (atId o.1.1.1 i).2) = atId q i := by rw [← hq]; rfl
    rw [w] at b1 b4
    exact ⟨b, b1, b2.trans a2.symm, by rw [b3, a3, ek], by rw [b4]; exact (each i hi e he en).2, ek.symm.trans (each i hi e he en).1⟩
  obtain ⟨nd, len, _⟩ := PA.good_facts c.U o.1.1.1
  have ne : c.U.good o.1.1.1 ≠ [] := fun e => by rw [e] at len; exact absurd len (Nat.not_lt_zero _)
  obtain ⟨i1, hi1⟩ := List.exists_mem_of_ne_nil _ ne
  have dk : a.key = k := a3.trans (mem i1 hi1).choose_spec.2.2.2.2
  unfold guessedC
  simp only [ep, a1, a5, Option.bind_some, wg, wc]
  split
  · rename_i n _
    rw [if_pos (show AllHold c.W z.w.1 q a from fun i hi => let ⟨b, b1, b2, b3, _⟩ := mem i (wg ▸ hi); ⟨b, b1, b2, b3⟩)]
    generalize hG : (⟨o.2, a.key, (c.U.com o.1.1.1).f, c.U.good o.1.1.1⟩ : Gs) = G
    have : ((askBit (.guess n (q, o.1.1.2) G)).run (vst c.E c.cap (unifT Om)) z.w.2).E (fun u => ind u.1) =
        ind (decide (G.Ok c.E z.w.2.1.disk (q, o.1.1.2))) :=
      ((E_bind _ _ _).trans (guess_step c.E engL c.cap.run z.w.2.1 z.w.2.2.1 z.w.2.2.2 n _ G _)).trans
        (E_pure (decide (G.Ok c.E z.w.2.1.disk (q, o.1.1.2)), z.w.2.1, z.w.2.2.1, z.w.2.2.2) fun z => ind z.1)
    have ok : G.Ok c.E z.w.2.1.disk (q, o.1.1.2) := by
      subst hG
      refine ⟨ne, by rw [a4]; exact hit, X d.name, xs, by rw [dk]; exact xt, fun n hn => ?_⟩
      have f := (fit.1 n).congr (sh' := fun i => (z.w.2.1.disk (q, Fin.ofNat 128 i.val)).p.getD n 0) fun i hi =>
        congrArg (·.p n) (mem i hi).choose_spec.2.2.2.1
      have e : (keySec (X d.name)).p n = (X d.name n : FP) := by simp only [keySec]; rw [if_pos hn]
      rw [e] at f; exact f
    rw [this, decide_eq_true ok, ind_true]
    exact E_test_le_one _ fun z => ⟨ind_nonneg _, ind_le_one _⟩
  · rename_i e
    exact absurd (root_mem H md (a2 ▸ a5)) (List.idxOf?_eq_none_iff.1 e)
end E2E.SR.En

namespace E2E.SR
open Skel E2E E2E.RO
theorem refC (K : Kem1) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdv K ((Party × Nat) × Vec)) (sm : np ≤ 2 ^ 120) :
    rplay U cap np false (Borne U) A (rfoundC U) (boxISys K cd nk cm true false) ≤
      play (wide U cap) cap false (simS K cd U cap np nk cm A) (fun _ => guessedC (wide U cap)) eng :=
  En.rplay_le keeps (fun _ q _ _ _ _ R => R.wake q) cd U cap np nk cm false sm A (fun o σ => place cap σ o) _ _
    (fun E => En.rinv0 ⟨cd, U, cap, E, np, nk, cm, false, sm⟩) fun _ o _ _ _ _ H => En.end_found H o
end E2E.SR
