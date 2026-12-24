import Model.AS.FitR
import Model.AS.SimS
import Model.AR.EnV
import Model.AR.EnE
import Model.PH.Top
/-! From real disks to the question. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SKC E2E.AR E2E.AX E2E.AS.Ft
attribute [local irreducible] unifT
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

noncomputable def rfoundB : EndA K ((Party × Nat) × Vec) := fun E o U s =>
  .ret (decide ((¬ Cor U o.1.1 ∧ Found o s) ∧ RConsistent U E s ∧ AllStored U s ∧ Lasting U s))
theorem root_in (H : RInv c s x σ z) {y : Y} (h : (look σ.names y).isSome) : ∃ r, (termOf σ.names (some y)).root = some r ∧ r ∈ z.w.1.runs := by
  obtain ⟨⟨t, n⟩, ht⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, r, e⟩ := H.inv.names _ _ _ ht
  exact ⟨r, by simpa only [termOf, ht, Option.map_some, Option.getD_some] using e⟩
theorem end_found (H : RInv c s x σ z) (o : (Party × Nat) × Vec) :
    ((rfoundB c.E o c.U s).run (kse K c.cd c.nk c.cm) x).E (fun u => ind u.1) ≤
      ((guessedA (placeA c.cap o σ) c.W z.w.1).run (vstN .one c.E c.cap) z.w.2).Pr (·.1) := by
  unfold rfoundB Dist.Pr placeA
  by_cases h : (¬ Cor c.U o.1.1 ∧ Found o s) ∧ RConsistent c.U c.E s ∧ AllStored c.U s ∧ Lasting c.U s
  case neg => rw [decide_eq_false h, En.E_false]; exact E_nonneg _ fun _ => ind_nonneg _
  obtain ⟨⟨nf, d, hd, hit, i0, mk⟩, ⟨des, X, _, con⟩, sto, -⟩ := h
  have md := List.mem_of_getElem? hd
  obtain ⟨xs, -, k, fam, xt, fit, -, each⟩ := con _ _ mk
  have all := sto _ _ mk
  dsimp only at fit each all
  obtain ⟨nm, a, a1, a2, a3, a4⟩ := was H md
  obtain ⟨r, a5, rm⟩ := root_in H nm
  rw [← a2] at a5
  have ep : ((σ.w.disk o.1.1)[o.1.2]?).map (·.name) = some d.name := by
    simp only [H.shadow, erase, List.getElem?_map, hd, Option.map_some, eraseD]
  rw [ep]
  unfold holderOf at a1 a4 ⊢
  generalize hq : code c.cap o.1.1.1 (idxOf σ.names (some d.name)) = q at a1 a4
  have wc : c.W.com q = c.U.com o.1.1.1 := hq ▸ wide_com _ (H.inv.toInv0.idx_le _)
  have wg : c.W.good q = c.U.good o.1.1.1 := by unfold Setup.good; rw [wc]
  have mem : ∀ i ∈ c.U.good o.1.1.1, ∃ d', z.w.1.disk (atId q i) = some d' ∧ d'.name = a.name ∧ d'.key = a.key ∧
      (z.w.2.1.disk (atId q i)).sec = fam i ∧ d.key = k := fun i hi => by
    obtain ⟨e, he, en⟩ := all i hi
    obtain ⟨-, b, b1, b2, b3, b4⟩ := was H he
    have ek := (des.one _ _ e he d md (.inl en)).1
    rw [en] at b1 b2 b4
    have w : holderOf c.cap σ (atId o.1.1.1 i) (some d.name) = atId q i := by rw [← hq]; rfl
    rw [w] at b1 b4
    exact ⟨b, b1, b2.trans a2.symm, by rw [b3, a3, ek], by rw [b4]; exact (each i hi e he en).2, ek.symm.trans (each i hi e he en).1⟩
  obtain ⟨nd, len, _⟩ := PA.good_facts c.U o.1.1.1
  have ne : c.U.good o.1.1.1 ≠ [] := fun e => by rw [e] at len; exact absurd len (Nat.not_lt_zero _)
  obtain ⟨i1, hi1⟩ := List.exists_mem_of_ne_nil _ ne
  have dk : a.key = k := a3.trans (mem i1 hi1).choose_spec.2.2.2.2
  unfold guessedA
  rw [if_neg (show ¬ Cor c.W (q, o.1.1.2) by unfold Cor; rw [wc]; exact nf)]
  unfold guessedC
  simp only [a1, a5, Option.bind_some, wg, wc]
  split
  · rename_i n _
    rw [if_pos (show AllHold c.W z.w.1 q a from fun i hi => let ⟨b, b1, b2, b3, _⟩ := mem i (wg ▸ hi); ⟨b, b1, b2, b3⟩)]
    generalize hG : (⟨o.2, a.key, (c.U.com o.1.1.1).f, c.U.good o.1.1.1⟩ : Gs) = G
    have : ((askBit (.guess n (q, o.1.1.2) G)).run (vstN .one c.E c.cap) z.w.2).E (fun u => ind u.1) =
        ind (decide (G.Ok c.E z.w.2.1.disk (q, o.1.1.2))) := by
      simp only [askBit, vstN_eq, Prog.wrap, AL.vaultN, vault, E_map, run, E_pure, E_bind]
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
    exact absurd rm (List.idxOf?_eq_none_iff.1 e)
theorem ind_split (a b : Prop) : ind (decide a) ≤ ind (decide (a ∧ b)) + ind (decide ¬ b) := by
  by_cases u : a <;> by_cases v : b <;> simp [u, v, ind] <;> decide +kernel
theorem foundA_split (U : Setup) (cap : Caps) (np : Nat) (A : RAdvA K ((Party × Nat) × Vec)) (S : Sys (AK.BQA K) (AK.BAA K)) :
    rplayA U cap np false BorneA A rfoundA S ≤
      rplayA U cap np false BorneA A rfoundB S + rplayA U cap np false BorneA (fun E => (A E).map fun _ => ()) rbrokenA S := by
  unfold rplayA
  rw [← E_add]
  refine E_mono _ fun E => ?_
  have e : rprogA U cap np false BorneA (fun E => (A E).map fun _ => ()) rbrokenA E = ((A E).via (rctrlA cap E np false) { U := U }).bind
      fun r => if BorneA r.2.U r.2.s then AX.up (rbrokenA E () r.2.U r.2.s) else .ret false :=
    via_unit _ _ _ fun t : ZA K => if BorneA t.U t.s then AX.up (rbrokenA E () t.U t.s) else .ret false
  rw [e]
  unfold rprogA
  rw [RO.out_bind, RO.out_bind, RO.out_bind, ← E_add]
  refine E_mono _ fun v => ?_
  rw [← E_add]
  refine E_mono _ fun r => ?_
  split
  · simp only [rfoundA, rfoundB, rbrokenA, AX.up, Prog.run, E_pure]
    refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (ind_split (¬ Cor r.1.2.U r.1.1.1.1 ∧ Found r.1.1 r.1.2.s)
      (RConsistent r.1.2.U E r.1.2.s ∧ AllStored r.1.2.U r.1.2.s ∧ Lasting r.1.2.U r.1.2.s)) (le_of_eq' ?_)) <;> congr
  · simp only [Prog.run, E_pure]; exact Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
attribute [local irreducible] rplayA AL.playA in
theorem found_of (St : AllSteps K) : StmtFound K (simS K) := fun cd U cap np nk cm _ sm _ A =>
  ⟨Rat.le_trans (foundA_split U cap np A _) (Rat.add_le_add_right.2 (En.rplayA_le St .one cd U cap np nk cm false sm A _ _ _
    fun _ _ o _ _ _ _ H _ => end_found H o)), fun _ _ _ _ h => simBy_within cd U cap np nk cm false _ A h⟩

end E2E.AS
