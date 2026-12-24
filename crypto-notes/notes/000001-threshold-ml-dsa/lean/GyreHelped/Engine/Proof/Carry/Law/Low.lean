import GyreHelped.Engine.Proof.Carry.Law.Asks
/-! # The simulator's calls under the two hosts

The simulator's calls, answered with the private oracles below: in the middle game (`lowM`) and against the bare layer (`lowB`).
They are coupled on each call that the simulator makes outside its table of `G` (`low_cpl`), on each read of its own through that
table (`cache_cpl`), and on the adversary's calls of `G` (`oracle_hit`, `oracle_miss`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common
open GyreHelped.Layer (padAt oracleAt NonceRec)

variable {p : Setup} {L : Layer.LockField}

section Hosts
variable (H : Bytes → Out) (expandA : Rho → Mat) (A : Mat) (sk : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ}
  (hs : Fin n → Bare.Draw)
/-- The simulator's calls in the middle game, with the private oracles below. -/
def lowM := under (tab p L) (midCall H expandA A sk pk K₀ hs)
/-- The simulator's calls against the bare layer, with its private oracles below. -/
def lowB := under (tab p L) (bareCall H expandA A sk pk K₀ hs)
theorem lowM_inr (o : Oracle p L) (b : BSt p L) (T : OTab p L) :
    lowM H expandA A sk pk K₀ hs (.inr o) (b, T) = (tab p L (.inr o) T).map fun r => (r.1, b, r.2) := by
  simp only [lowM, under, midCall, lawWith_map, law_ask, PMF.map_comp]; rfl
theorem lowB_inr (o : Oracle p L) (b : BSt p L) (T : OTab p L) :
    lowB H expandA A sk pk K₀ hs (.inr o) (b, T) = (tab p L (.inr o) T).map fun r => (r.1, b, r.2) := by
  simp only [lowB, under, bareCall, lawWith_map, law_ask, PMF.map_comp]; rfl
end Hosts

variable {H : Bytes → Out} {expandA : Rho → Mat} {A : Mat} {sk : Pair} {pk : PK} {K₀ : Fin p.N → Fin L.ℓ → L.F} {n : ℕ}
  {hs : Fin n → Bare.Draw} {g : ℕ} {s : State p L} {cm cb : GCache p L}

/-- The calls that the simulator makes outside its table of `G`. -/
def LowOk (H : Bytes → Out) (expandA : Rho → Mat) (g : ℕ) (s : State p L) : BareQ H expandA p L ⊕ Oracle p L → Prop
  | .inl (.inl _) => False
  | .inl (.inr q) => AskOk g s q
  | .inr o => (∀ y, o ≠ .g y) ∧ Free g s o
/-- The calls that the game's host makes inside the simulator: reads of its own. -/
def OwnOk {Q : Type} (g : ℕ) (s : State p L) : Q ⊕ Oracle p L → Prop
  | .inl _ => False
  | .inr o => Free g s o

theorem low_cpl (x : BareQ H expandA p L ⊕ Oracle p L) (m b : BSt p L × OTab p L) (hx : LowOk H expandA g s x)
    (R : Rel g s cm m cb b) : Cpl (fun r r' => r.1 = r'.1 ∧ Rel g s cm r.2 cb r'.2)
      (lowM H expandA A sk pk K₀ hs x m) (lowB H expandA A sk pk K₀ hs x b) := by
  obtain ⟨bm, Tm⟩ := m
  obtain ⟨bb, Tb⟩ := b
  rcases x with (e | q) | o
  · exact hx.elim
  · exact Cpl.map (parties_cpl R hx)
  · rw [lowM_inr, lowB_inr]
    exact Cpl.map (own_cpl R hx.1 hx.2)

theorem cache_cpl (x : BareQ H expandA p L ⊕ Oracle p L) (m b : GCache p L × BSt p L × OTab p L) (hx : OwnOk g s x)
    (R : Rel g s m.1 m.2 b.1 b.2) : Cpl (fun r r' => r.1 = r'.1 ∧ Rel g s r.2.1 r.2.2 r'.2.1 r'.2.2)
      (under (lowM H expandA A sk pk K₀ hs) (simCall H expandA) x m)
      (under (lowB H expandA A sk pk K₀ hs) (simCall H expandA) x b) := by
  obtain ⟨cm, bm, Tm⟩ := m
  obtain ⟨cb, bb, Tb⟩ := b
  rcases x with x | o
  · exact hx.elim
  by_cases hg : ∀ y, o ≠ .g y
  · have e : ∀ c, simCall H expandA (.inr o) c = (·, c) <$> call (R := Two (BareR H expandA p L) Oracle.Reply) (Sum.inr o) := fun c => by
      cases o with
      | g y => exact (hg y rfl).elim
      | _ => rfl
    simp only [under, e, lawWith_map, lawWith_call, PMF.map_comp]
    exact Cpl.map (low_cpl (.inr o) _ _ ⟨hg, hx⟩ R)
  obtain ⟨y, rfl⟩ : ∃ y, o = .g y := by simpa using hg
  have e : Tm (.g y) = cb y := R.read_sim hx
  cases hb : cb y with
  | some v =>
    cases hm : cm y with
    | some w =>
      obtain rfl : w = v := Option.some.inj ((R.mine y w hm).symm.trans (e.trans hb))
      simp only [under, simCall, hb, hm, lawWith_pure, PMF.pure_map]
      exact Cpl.pure ⟨rfl, R⟩
    | none =>
      simp only [under, simCall, hb, hm, lawWith_pure, PMF.pure_map, lawWith_map, ask, lawWith_call, lowM_inr,
        tab_some (e.trans hb)]
      refine Cpl.pure ⟨rfl, { R with mine := fun y' w hw => ?_ }⟩
      by_cases h : y' = y
      · subst h
        obtain rfl : v = w := by simpa using hw
        exact e.trans hb
      · exact R.mine y' w ((update_of_ne h ..).symm.trans hw)
  | none =>
    have hm : cm y = none := by
      cases h : cm y with
      | none => rfl
      | some w => exact (R.mine y w h).symm.trans (e.trans hb)
    simp only [under, simCall, hb, hm, lawWith_map, ask, lawWith_call, lowM_inr, lowB_inr, tab_none (e.trans hb),
      tab_none (show Tb (.g y) = none from R.cached y hb), PMF.map_comp]
    refine Cpl.same_map _ fun v => ⟨rfl, { R with merge := ?_, cached := fun y' hy => ?_, mine := fun y' w hw => ?_ }⟩
    · show Merge _ _ (simTab (update cb y (some v)) (update Tb (.g y) (some v))) _ (update Tm (.g y) (some v))
      rw [simTab_cache cb Tb y v _ fun o ho => update_of_ne (ho y) ..]
      exact R.merge.put_sim (R.own hx) v
    · have h : y' ≠ y := fun h => by subst h; simp at hy
      exact (update_of_ne (fun e => h (Oracle.g.inj e)) ..).trans (R.cached y' ((update_of_ne h ..).symm.trans hy))
    · by_cases h : y' = y
      · subst h
        obtain rfl : v = w := by simpa using hw
        exact update_self (f := Tm) ..
      · exact (update_of_ne (fun e => h (Oracle.g.inj e)) ..).trans (R.mine y' w ((update_of_ne h ..).symm.trans hw))

theorem lowM_oracle (y : GIn p L) (b : BSt p L) (T : OTab p L) :
    lowM H expandA A sk pk K₀ hs (.inl (.inr (.oracle y.1 y.2.1 y.2.2))) (b, T) =
      (tab p L (.inr (.g y)) T).map fun r => (r.1, b, r.2) := lowM_inr H expandA A sk pk K₀ hs (.g y) b T
theorem lowB_oracle (y : GIn p L) (b : BSt p L) (T : OTab p L) :
    lowB H expandA A sk pk K₀ hs (.inl (.inr (.oracle y.1 y.2.1 y.2.2))) (b, T) =
      (lawWith (tab p L) (oracleAt b.table y) T).map fun r => (r.1.1, { b with table := r.1.2 }, r.2) := by
  show (lawWith (tab p L) ((fun x => (x.1, { b with table := x.2 })) <$> oracleAt b.table y) T).map _ = _
  rw [lawWith_map, PMF.map_comp]
  rfl

/-- The adversary's call of `G`, which the middle game passes to its oracle: the simulator against the bare layer answers it from
its table if it holds the point. -/
theorem oracle_hit {m b : BSt p L × OTab p L} (R : Rel g s cm m cb b) {y : GIn p L} {v : Fin 640 → Fq} (hb : cb y = some v) :
    lowM H expandA A sk pk K₀ hs (.inl (.inr (.oracle y.1 y.2.1 y.2.2))) m = .pure (v, m) := by
  have e : m.2 (.g y) = some v := by rw [R.merge.merged]; simp [simTab, hb]
  rw [show m = (m.1, m.2) from rfl, lowM_oracle, tab_some e, PMF.pure_map]
/-- Otherwise it passes the call to the bare layer, and stores the value. -/
theorem oracle_miss {m b : BSt p L × OTab p L} (R : Rel g s cm m cb b) {y : GIn p L} (hb : cb y = none) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel g s cm r.2 (update cb y (some r'.1)) r'.2)
      (lowM H expandA A sk pk K₀ hs (.inl (.inr (.oracle y.1 y.2.1 y.2.2))) m)
      (lowB H expandA A sk pk K₀ hs (.inl (.inr (.oracle y.1 y.2.1 y.2.2))) b) := by
  obtain ⟨bm, Tm⟩ := m
  obtain ⟨bb, Tb⟩ := b
  have e : Tm (.g y) = bb.table y := (R.merge.merged _).trans (by simp [simTab, hb, bareTab])
  have hc : ∀ v y', update cb y (some v) y' = none → Tb (.g y') = none := fun v y' hy => by
    have h : y' ≠ y := fun h => by subst h; simp at hy
    exact R.cached y' ((update_of_ne h ..).symm.trans hy)
  rw [lowM_oracle, lowB_oracle]
  cases h : bb.table y with
  | some v =>
    have e' : (oracleAt bb.table y : Act p L Empty (fun _ => Unit) _) = pure (v, bb.table) := by simp only [oracleAt, h]
    rw [tab_some (e.trans h), e', lawWith_pure, PMF.pure_map, PMF.pure_map]
    refine Cpl.pure ⟨rfl, { R with merge := ?_, cached := hc v }⟩
    show Merge _ _ (simTab (update cb y (some v)) Tb) _ Tm
    rw [simTab_cache cb Tb y v _ fun _ _ => rfl]
    exact R.merge.copy (o := .g y) hb h
  | none =>
    have e' : lawWith (tab p L) (oracleAt bb.table y) Tb = (unif (Fin 640 → Fq)).map fun v =>
        ((v, @update _ _ (fun a b => propDecidable (a = b)) bb.table y (some v)), Tb) := by
      simp only [oracleAt, h]; rfl
    rw [tab_none (e.trans h), e', PMF.map_comp, PMF.map_comp]
    refine Cpl.same_map _ fun v => ⟨rfl, { R with merge := ?_, cached := hc v, mine := mine_update R.mine (e.trans h) v }⟩
    show Merge _ _ (simTab (update cb y (some v)) Tb) (bareTab { bb with table := _ }) (update Tm (.g y) (some v))
    rw [simTab_cache cb Tb y v _ fun _ _ => rfl, bareTab_table]
    exact R.merge.put_both v
end GyreHelped.Engine.MidLaw
