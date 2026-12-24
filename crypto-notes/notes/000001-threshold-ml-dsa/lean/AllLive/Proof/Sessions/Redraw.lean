import AllLive.Proof.Sessions.RedrawLaw
import Quantum.Proof.BaseLaw
/-! # Nonces are drawn at Reveal, through two games with a cell for the nonces of each state -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple
open scoped ENNReal
variable {G : Setting}
namespace Redraw
abbrev nonceDraw (G : Setting) : PMF (Fin G.r.K → Pair) := many G.r.K (32 * G.r.V, 1) (G.r.V, 1)
abbrev Wider (G : Setting) : Low G ⊕ ℕ → Type := Two Low.Ans fun _ => Fin G.r.K → Pair
def lowIn (z : Low G) : Prog _ (Wider G) z.Ans := call (Sum.inl z)
def cell (n : ℕ) : Prog _ (Wider G) (Fin G.r.K → Pair) := call (Sum.inr n)
def widerLaw (G : Setting) : (z : Low G ⊕ ℕ) → PMF (Wider G z) | .inl z => Low.law false z | .inr _ => nonceDraw G
/-- The nonces come from the cell of the state's number, at Commit. -/
def ahead : Sim G (Wider G) := { late.via lowIn with
  close := fun b _ _ n => do
    if ← sample (Outer.succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)) then do
      let cm ← lowIn (.tok n); let y ← cell n; let pad ← sample (unif G.r.Wraps)
      pure (some ⟨n, 0, y, 0, cm, cellsOf b.k.a.2 y + pad⟩)
    else pure none
  test := fun _ _ _ _ _ => tests G false }
/-- The same at Reveal. -/
def behind : Sim G (Wider G) := { ahead with
  close := fun _ _ _ n => do
    if ← sample (Outer.succeeds G.r.K (32 * G.r.V, 1) (G.r.V, 1)) then
      pure (some ⟨n, 0, 0, 0, ← lowIn (.tok n), ← sample (unif G.r.Wraps)⟩)
    else pure none
  shown := fun a => do let sd ← sample (unif Seed); pure { a with sd := sd, y := ← cell a.n } }
abbrev wideHost (G : Setting) := lazyHost (widerLaw G)
variable {T : LowTab G} {U : Tab (Wider G)} {c : Outer.Written G} {n : ℕ} {S : Set (Wait G)}
theorem law_lowIn (z : Low G) : lawWith (wideHost G) (lowIn z) U =
    peek (Low.law false z) (U (.inl z)) U fun v => update U (.inl z) (some v) := (law_read ..).trans (by congr!)
theorem law_cell (n : ℕ) : lawWith (wideHost G) (cell n) U = peek (nonceDraw G) (U (.inr n)) U fun v => update U (.inr n) (some v) :=
  (law_read ..).trans (by congr!)
theorem update_both {P : Low G → Prop} (e : ∀ z, P z → U (.inl z) = T z) (z : Low G) (v : z.Ans) (y) (p : P y) :
    update U (.inl z) (some v) (.inl y) = update T z (some v) y := by
  by_cases c : y = z
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne (fun e => c (Sum.inl.inj e)), update_of_ne c, e y p]
theorem tests_le {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Side R σ} {h' : Host R' σ'} {t t' J} (j : ∀ x, J x t x t') :
    Le h h' (tests G false) t (tests G false) t' J := fun F F' _ le => by
  rw [avg_tests, avg_tests]; exact testMean_mono fun x => le _ _ _ _ (j x)

/-! ## From late to ahead -/
def first : Tie G (LowTab G) (Tab (Wider G)) := fun _ n S T U => (∀ z, z.shared → U (.inl z) = T z) ∧
  (∀ j, n ≤ j → U (.inl (.tok j)) = none ∧ U (.inr j) = none) ∧ ∀ w ∈ S, w.a' = w.a
theorem first_keeps : Keeps (.plain (lowHost G)) (wideHost G) call lowIn (first c n S) := fun z T U hz i =>
  Le.peek (law_read ..) (by rw [law_lowIn, i.1 z hz]) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v, fun j l => by
    rw [update_of_ne (by rintro ⟨⟩; cases hz), update_of_ne (by simp)]; exact i.2.1 j l, i.2.2⟩
theorem fits_first (b : Fixed G) : Fits (.plain (lowHost G)) (wideHost G) late ahead b first where
  mono _ _ _ _ _ _ _ i l s := ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x c n S T U i := by
    have := first_keeps.plain (plain_reads false b c x) i
    rw [via_self] at this; exact this
  f y c n S T U i := by
    have := first_keeps.plain (Plain.call (z := .f y) rfl) i
    rw [via_self] at this; exact this
  mask i s lb k v K K' n S T U lv j := by
    have := first_keeps.inner false b i s lb k v lv j
    rw [via_self] at this; exact this
  close gid i c n S T U j hn _ := fun F F' _ le => by
    refine le_of_eq_of_le (avg_late ..) (le_of_le_of_eq (avg_le_avg fun o _ => ?_) (avg_bind' ..).symm)
    cases o with
    | false => exact (le _ _ _ _ (.inl ⟨rfl, rfl, j.1, fun k l => j.2.1 k (by omega), j.2.2⟩)).trans (Eq.ge (avg_pure ..))
    | true =>
      show avg (nonceDraw G) _ ≤ avg (lawWith _ ((lowIn (.tok n)).bind _) U) F'
      rw [lawWith_bind, law_lowIn, (j.2.1 n le_rfl).1, avg_bind', peek, Option.elim, avg_map', avg_pairs]
      refine avg_le_avg fun cm _ => ?_
      show _ ≤ avg (lawWith _ ((cell n).bind _) _) F'
      rw [lawWith_bind, law_cell]
      dsimp only
      rw [update_of_ne (a := Sum.inr n) (by simp), (j.2.1 n le_rfl).2, avg_bind', peek, Option.elim, avg_map']
      refine avg_le_avg fun x _ => le_of_le_of_eq (avg_le_avg fun pad _ => ?_) (avg_bind' ..).symm
      have off (y) (h1 : y ≠ .inl (.tok n)) (h2 : y ≠ .inr n) :
          update (update U (.inl (.tok n)) (some cm)) (.inr n) (some x) y = U y := by rw [update_of_ne h2, update_of_ne h1]
      refine (le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_, fun k l => ?_, ?_⟩)).trans (Eq.ge (avg_pure ..))
      · exact (off _ (by rintro ⟨⟩; cases hz) (by simp)).trans (j.1 z hz)
      · have := j.2.1 k (by omega)
        exact ⟨(off _ (by simp; omega) (by simp)).trans this.1, (off _ (by simp) (by simp; omega)).trans this.2⟩
      · rintro w (rfl | hw)
        · rfl
        · exact j.2.2 w hw
  shown w c n S T U i _ hw _ := by
    rw [i.2.2 w hw]
    refine Le.draw _ fun sd => .pure ⟨rfl, rfl, i.1, i.2.1, ?_⟩
    rintro v (rfl | hv)
    · rfl
    · exact i.2.2 v hv.1
  test w lb c n S T U i _ _ _ := fun F F' _ le =>
    le_of_eq_of_le (avg_early ..) (le_of_le_of_eq (testMean_mono fun x => le _ _ _ _ ⟨rfl, i.1, i.2.1, fun v hv => i.2.2 v hv.1⟩)
      (avg_tests ..).symm)

/-! ## From ahead to behind, at fixed oracles -/
def fixHost {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Host V Unit := fun x _ => .pure (g x, ())
variable (g : (z : Low G ⊕ ℕ) → Wider G z)
def second : Tie G Unit Unit := fun _ _ S _ _ => ∀ w ∈ S, w.opened = false → w.a.y = g (.inr w.a.n) ∧ w.a' = { w.a with y := 0 }
theorem fits_second (b : Fixed G) : Fits (.plain (fixHost g)) (fixHost g) ahead behind b (second g) where
  mono _ _ _ _ _ _ _ i _ s w hw := i w (s hw)
  read x c n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩
  f y c n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩
  mask i s lb k v K K' n S _ _ lv j := Keeps.inner (I := second g K.written n S)
    (fun z _ _ _ i => (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩) false b i s lb k v lv j
  close gid i c n S _ _ j _ _ := Le.draw _ fun
    | false => Le.pure (.inl ⟨rfl, rfl, j⟩)
    | true => (Le.refl (lowIn (.tok n)) ()).bind fun cm _ _ _ ⟨e, _⟩ F F' _ le => by
      subst e
      show avg ((PMF.pure _).bind _) F ≤ avg ((unif G.r.Wraps).bind _) F'
      rw [PMF.pure_bind]
      show avg ((unif G.r.Wraps).bind _) F ≤ _
      rw [avg_bind', avg_bind']
      refine le_of_le_of_eq (avg_le_avg fun pad _ => ?_) (mean_unif_equiv (Equiv.addLeft (cellsOf b.k.a.2 (g (.inr n)))) _)
      refine (avg_pure ..).le.trans (le_of_le_of_eq ?_ (avg_pure ..).symm)
      refine le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_⟩)
      rintro w (rfl | hw)
      · exact fun _ => ⟨rfl, rfl⟩
      · exact j w hw
  shown w c n S _ _ i _ hw o := Le.draw _ fun sd => Le.congr (Le.pure (a := { w.a with sd := sd }) (a' := { w.a with sd := sd })
    ⟨rfl, rfl, by rintro v (rfl | hv) <;> [exact nofun; exact i v hv.1]⟩) rfl (by
      rw [(i w hw o).2]
      refine (PMF.pure_bind ..).trans ?_
      show PMF.pure (Tok.mk _ _ (g (.inr w.a.n)) _ _ _, _) = _
      rw [← (i w hw o).1]; rfl)
  test w lb c n S _ _ i _ _ _ := tests_le fun _ => ⟨rfl, fun v hv => i v hv.1⟩

/-! ## From behind to redrawn -/
def third : Tie G (Tab (Wider G)) (LowTab G) := fun _ n S U T => (∀ z, True → U (.inl z) = T z) ∧
  (∀ j, n ≤ j → U (.inr j) = none) ∧ ∀ w ∈ S, w.opened = false → U (.inr w.a.n) = none ∧ w.a' = w.a
theorem third_read (i : third c n S U T) (z : Low G) :
    Le (.plain (wideHost G)) (lowHost G) (lowIn z) U (call z) T fun a U' a' T' => a' = a ∧ third c n S U' T' :=
  Le.peek ((law_lowIn z).trans (by rw [i.1 z trivial])) (law_read ..) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v,
    fun j l => (update_of_ne (by simp) ..).trans (i.2.1 j l),
    fun w hw o => ⟨(update_of_ne (by simp) ..).trans (i.2.2 w hw o).1, (i.2.2 w hw o).2⟩⟩
theorem third_keeps : Keeps (.plain (wideHost G)) (lowHost G) lowIn call (third c n S) := fun z _ _ _ i => third_read i z
theorem fits_third (b : Fixed G) : Fits (.plain (wideHost G)) (lowHost G) behind (redrawn false false) b third where
  mono _ _ _ _ _ _ _ i l s := ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x c n S U T i := by
    have := third_keeps.plain (plain_reads false b c x) i
    rw [via_self] at this; exact this
  f y c n S U T i := by
    have := third_keeps.plain (Plain.call (z := .f y) rfl) i
    rw [via_self] at this; exact this
  mask i s lb k v K K' n S U T lv j := by
    have := third_keeps.inner false b i s lb k v lv j
    rw [via_self] at this; exact this
  close gid i c n S U T j _ _ := Le.draw _ fun
    | false => Le.pure (.inl ⟨rfl, rfl, j.1, fun k l => j.2.1 k (by omega), j.2.2⟩)
    | true => (third_read j (.tok n)).bind fun cm U' _ T' ⟨e, j⟩ => by
      subst e
      refine Le.draw _ fun sw => Le.pure (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, j.1, fun k l => j.2.1 k (by omega), ?_⟩)
      rintro w (rfl | hw)
      · exact fun _ => ⟨j.2.1 n le_rfl, rfl⟩
      · exact j.2.2 w hw
  shown w c n S U T i hn hw o := by
    rw [(i.2.2 w hw o).2]
    refine Le.draw _ fun sd => Le.bind (Le.drawn (μ := nonceDraw G) ((law_cell _).trans (by rw [(i.2.2 w hw o).1]; rfl)) (law_sample _ _ T)
      (J := fun x U' x' T' => x' = x ∧ third c n {v ∈ S | v.a.n ≠ w.a.n} U' T') fun x => ⟨rfl, fun z _ => ?_, fun j l => ?_,
        fun y hy o => ⟨?_, (i.2.2 y hy.1 o).2⟩⟩) fun _ _ _ _ j => Le.pure ⟨by rw [j.1], rfl, j.2.1, j.2.2.1, ?_⟩
    · exact (update_of_ne (by simp) ..).trans (i.1 z trivial)
    · have := hn w hw
      exact (update_of_ne (by simp; omega) ..).trans (i.2.1 j l)
    · exact (update_of_ne (by simpa using hy.2) ..).trans (i.2.2 y hy.1 o).1
    · rintro v (rfl | hv)
      · exact nofun
      · exact j.2.2.2 v hv
  test w lb c n S U T i _ _ _ := tests_le fun _ => ⟨rfl, i.1, i.2.1, fun v hv => i.2.2 v hv.1⟩
instance (z : Low G ⊕ ℕ) : Countable (Wider G z) := by
  rcases z with (x | _ | _ | _ | ⟨_, u⟩ | _ | _ | _) | _
  · cases x <;> try infer_instance
    rename_i u; cases u <;> infer_instance
  all_goals first | infer_instance | (cases u <;> infer_instance)
end Redraw
open Redraw in
theorem redraws : Redraws := by
  intro G A _ _ ρ
  rw [chance_stored, chance_stored]
  refine ENNReal.toReal_mono (avg_ne_top _ fun _ => indB_le_one _) ?_
  have one := wholeRun_le fits_first (t := fun _ => none) (t' := fun _ => none)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h.elim⟩) ρ false A (fun r => indB r.1) (fun r => indB r.1)
    (fun _ _ d => d.elim) same_end
  have three := wholeRun_le fits_third (t := fun _ => none) (t' := fun _ => none)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h.elim⟩) ρ false A (fun r => indB r.1) (fun r => indB r.1)
    (fun _ _ d => d.elim) same_end
  refine one.trans (le_trans ?_ three)
  show avg (lawWith (wideHost G) _ _) _ ≤ avg (lawWith (wideHost G) _ _) _
  rw [law_lazy, law_lazy, ← avg_map' _ Prod.fst indB, ← avg_map' _ Prod.fst indB, ← lazy_eq_map, ← lazy_eq_map]
  refine averaged _ _ _ _ (widerLaw G) _ _ indB indB fun g => ?_
  show avg _ indB ≤ avg _ indB
  rw [Quantum.fixed_eq_lawWith, Quantum.fixed_eq_lawWith, avg_map', avg_map']
  exact wholeRun_le (fits_second g) (fun _ _ h => h.elim) ρ false A _ _ (fun _ _ d => d.elim) same_end
end AllLive.Proof
