import Moulin.Proof.Signer.U.GEndCover
import Moulin.Proof.Signer.U.UpBase
import MoulinUnaided.Proof.Signer.G.EndWin
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {t : Trio G}

theorem fixed_mapM {α β : Type} (O : Table) (g : α → X β) (g' : α → β) (h : ∀ a, fixed O (g a) = PMF.pure (g' a)) :
    ∀ l : List α, fixed O (l.mapM g) = PMF.pure (l.map g')
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, fixed_bind, h a, PMF.pure_bind, fixed_bind, fixed_mapM O g g' h l, PMF.pure_bind]; rfl
def sevenPoints (O : Table) (l : Book) (of : ℕ) : List Bytes :=
  (l.filter fun e => e.counted ∧ e.of = of ∧ (none : Option Bytes).all (· = e.m)).filterMap fun e =>
    (O.pick e.row e.A e.mu e.wt).map (Firm.picked e.A e.mu e.wt)
theorem fixed_given_seven (l : Book) (of : ℕ) : fixed O (given l of none) = PMF.pure (sevenPoints O l of) := by
  unfold given
  rw [fixed_map, fixed_mapM O _ (fun e => (O.pick e.row e.A e.mu e.wt).map (Firm.picked e.A e.mu e.wt))
    fun e => by rw [fixed_map, fixed_steer, PMF.pure_map], PMF.pure_map, sevenPoints, List.filterMap_map]
  rfl
theorem fixed_given_box (r : Row) (pk : PK) (l : Firm.Log) : ∀ tl : Firm.Log, ∃ L,
    fixed O (Firm.given MoulinUnaided.Box.hash r pk l tl) = PMF.pure L ∧ ∀ p ∈ L, ∃ no i m aw sh w,
      (⟨.commit no i m aw sh, w⟩ : Ent) ∈ tl ∧ (∃ z, (⟨.release no i, z⟩ : Ent) ∈ l) ∧
      ∃ q ∈ O.pick r pk.A (O.mu pk m) (digits w aw sh), p = Firm.picked pk.A (O.mu pk m) (digits w aw sh) q
  | [] => ⟨[], rfl, fun p h => nomatch h⟩
  | ⟨u, v⟩ :: tl => by
    obtain ⟨L, hL, hp⟩ := fixed_given_box r pk l tl
    cases u with
    | commit no i m aw sh =>
      refine ⟨_, by simp only [Firm.given, fixed_bind, fixed_digest, PMF.pure_bind, fixed_steer, hL, fixed_pure]; rfl,
        fun p h => ?_⟩
      split_ifs at h with e
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ O.pick r pk.A (O.mu pk m) (digits v aw sh), p = _ := by
            cases e' : O.pick r pk.A (O.mu pk m) (digits v aw sh) with
            | none => simp [e'] at h
            | some q => simp only [e', Option.map_some, Option.toList_some, List.mem_singleton] at h; exact ⟨q, rfl, h⟩
          exact ⟨no, i, m, aw, sh, v, List.mem_cons_self .., e, q, hq, rfl⟩
        · obtain ⟨a, b, c, d, e2, w, h1, h2, h3⟩ := hp p h
          exact ⟨a, b, c, d, e2, w, List.mem_cons_of_mem _ h1, h2, h3⟩
      · obtain ⟨a, b, c, d, e2, w, h1, h2, h3⟩ := hp p h
        exact ⟨a, b, c, d, e2, w, List.mem_cons_of_mem _ h1, h2, h3⟩
    | _ =>
      refine ⟨L, by simp only [Firm.given]; exact hL, fun p h => ?_⟩
      obtain ⟨a, b, c, d, e2, w, h1, h2, h3⟩ := hp p h
      exact ⟨a, b, c, d, e2, w, List.mem_cons_of_mem _ h1, h2, h3⟩

theorem blockNo_inj {r r' : ℕ} {i i' : Tn} (h : blockNo r i = blockNo r' i') (h2 : i.2 = i'.2) : r = r' ∧ i = i' := by
  obtain ⟨⟨b, hb⟩, j⟩ := i
  obtain ⟨⟨b', hb'⟩, j'⟩ := i'
  simp only [blockNo] at h h2
  have : r = r' := by omega
  subst this
  have : b = b' := by omega
  subst this; subst h2
  exact ⟨rfl, rfl⟩

theorem box_sub (F : t.1.Facts O) (I : Inv t) {κ : ℕ} {pk : PK} {T : Vec 6 Fq} (hlive : (t.1.holder κ).live = some (pk, T))
    {no : ℕ} {i : Fin 4} {m : Bytes} {aw : Fin 768 → Fp} {sh : Digits} {w : Vec 6 Fq}
    (h1 : (⟨.commit no i m aw sh, w⟩ : Ent) ∈ t.2.2 κ) {z : Option (Vec 5 Fq)} (h3 : (⟨.release no i, z⟩ : Ent) ∈ t.2.2 κ)
    {q : Pick} (hq : q ∈ O.pick (t.1.holder κ).cls.row pk.A (O.mu pk m) (digits w aw sh)) :
    Firm.picked pk.A (O.mu pk m) (digits w aw sh) q ∈ sevenPoints O t.2.1 κ := by
  obtain ⟨c, u, a, j, hl, hj, ho, hk, hn, hi, hm, hW, hsh⟩ := I.first κ no i m aw sh w h1
  obtain ⟨c', u', a', j', hl', hj', ho', hk', hn', hi', e, he, ec, eo, er, eA, emu, ewt⟩ := I.third κ no i z h3
  obtain ⟨er', rfl⟩ := blockNo_inj (hn.symm.trans hn') (hi.symm.trans hi')
  obtain ⟨hw, hr, hd⟩ := led_iff.1 hl
  obtain ⟨hw', hr', hd'⟩ := led_iff.1 hl'
  have hcc : c' = c := by
    by_contra ne
    obtain ⟨P, key, rfl, -⟩ := waved_of F hl
    exact Finset.disjoint_left.1 (Waves.Led.apart (D := t.1) (P := P) (key := key) ⟨hw, hr, hd⟩ F ne hw' er'.symm
      ⟨_, hr', hd'⟩) hj' hj
  subst hcc
  rw [hl] at hl'; cases hl'
  obtain ⟨P, key, rfl, W⟩ := waved_of F hl
  have hran := F.runs a.run _ hr
  have hkey := hran.batch P key rfl
  have hof : key.of = κ := hk
  rw [← hof, hkey.live] at hlive
  cases hlive
  have hrow : (t.1.holder key.of).cls.row = (Run.batch P key).row := by
    show (t.1.holder (Run.batch P key).of).cls.row = _; rw [hran.cls]; rfl
  rw [← hof, hrow] at hq
  refine List.mem_filterMap.2 ⟨e, List.mem_filter.2 ⟨he, by simp [ec, eo, hk]⟩, ?_⟩
  have hwt : e.wt = digits w aw sh := by rw [ewt, hW, hsh, digits, add_comm aw]
  have hA : e.A = O (.a key.rho) := eA.trans W.A
  have hmu : e.mu = O.mu (key.pk (O (.a key.rho))) m := by rw [emu, W.mu, hm, W.A]
  rw [er, hA, hmu, hwt]
  simp only [StoredShare.pk] at hq ⊢
  rw [hq]; rfl

theorem ends (F : t.1.Facts O) (I : Inv t) (o : Plea) (n : Noises G) :
    fixed O (verdict false o (t.1.plus O n) t.2.1) true ≤ fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true := by
  rw [Firm.Above.fixed_verdict]
  split_ifs with hF
  · exact PMF.coe_le_one ..
  cases o with
  | found no k =>
    cases e : t.1.1.s.stored[no]? with
    | none => simp [verdict, Duo.plus_recs, e, PMF.pure_apply]
    | some x =>
      have h := F.recs x (List.mem_of_getElem? e)
      simp only [verdict, Duo.plus_recs, e, Option.elim, fixed_map, fixed_call, PMF.pure_map]
      by_cases z : Box.Finds (O (.a x.2.rho)) x.2.T k
      · exact (hF ⟨(x.2.of, k), by simp [lastU, e], _, Duo.holder_at h.lt, _, h.live, z⟩).elim
      · simp [z, PMF.pure_apply]
  | pair no f =>
    cases e : t.1.1.s.stored[no]? with
    | none => simp [verdict, Duo.plus_recs, e, PMF.pure_apply]
    | some x =>
      have h := F.recs x (List.mem_of_getElem? e)
      have hk := Duo.holder_at h.lt
      have hlive := h.live
      obtain ⟨Lb, hLb, hpb⟩ := fixed_given_box (O := O) (t.1.holder x.2.of).cls.row (x.2.pk (O (.a x.2.rho)))
        (t.2.2 x.2.of) (t.2.2 x.2.of)
      have won : fixed O (Firm.Above.won (lastU (.pair no f) t.1.1) t.1.2 t.2.2) =
          (fixed O (Firm.spots MoulinUnaided.Box.hash (x.2.pk (O (.a x.2.rho))) f)).bind fun y => PMF.pure (decide (∃ z ∈ y, z.1 ∉ Lb ∨ z.2)) := by
        generalize hh : t.1.holder x.2.of = k at hk hlive hLb
        obtain ⟨cls, s, runs, shown, live, tr⟩ := k
        simp only at hlive; subst hlive
        simp only [Firm.Above.won, lastU, e, Option.map_some, hk, Firm.wins, ← MoulinUnaided.Box.hash_eq, fixed_bind]
        rw [MoulinUnaided.Box.hash_eq, hLb]
        simp only [PMF.pure_bind, fixed_pure]
      rw [won]
      simp only [verdict, Duo.plus_recs, e, Option.elim, fixed_bind, fixed_call, PMF.pure_bind, Bool.false_eq_true,
        ↓reduceIte, fixed_given_seven, fixed_pure]
      refine bind_true_le _ fun y => pure_true_le fun hy => ?_
      rw [decide_eq_true_eq] at hy ⊢
      obtain ⟨z, hz, hz'⟩ := hy
      refine ⟨z, hz, hz'.imp (fun hn hb => hn ?_) id⟩
      obtain ⟨no', i', m', aw', sh', w', h1, ⟨z3, h3⟩, q, hq, hzq⟩ := hpb z.1 hb
      rw [hzq]
      exact box_sub F I hlive h1 h3 hq
end Moulin.Proof.FirmUp.End
