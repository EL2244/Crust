import Freshet.Dealing.Proof.RealLazy.Games
/-! # Rules for runs of the lazy game's programs

How `run` passes through binds, reads and writes; the reads of the own table; and the small facts on `Same`, `Ext`,
`Pending` and states that differ in honest holdings. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type}
/-! ## Runs -/
theorem run_bind (m : LM G α) (f : α → LM G β) (t : ET G) :
    run (m >>= f) t = (run m t).bind fun r => run (f r.1) r.2 := by
  unfold run
  rw [PMF.bind_map]
  show PMF.map _ (lawWith orc (m t.1 >>= fun r => f r.1 r.2) t.2) = _
  rw [lawWith_seq, PMF.map_bind]; rfl
theorem run_pure (a : α) (t : ET G) : run (pure a : LM G α) t = .pure (a, t) := PMF.pure_map _ _
theorem run_map (f : α → β) (m : LM G α) (t : ET G) : run (f <$> m) t = (run m t).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, run_bind]; simp only [run_pure]; rfl
theorem run_get (t : ET G) : run (get : LM G (LState G)) t = .pure (t.1, t) := PMF.pure_map _ _
theorem run_get_bind (f : LState G → LM G β) (t : ET G) : run (get >>= f) t = run (f t.1) t := by
  rw [run_bind, run_get, PMF.pure_bind]
theorem run_modify (f : LState G → LState G) (t : ET G) : run (modify f : LM G Unit) t = .pure ((), f t.1, t.2) :=
  PMF.pure_map _ _
theorem run_modify_bind (f : LState G → LState G) (k : Unit → LM G β) (t : ET G) :
    run ((modify f : LM G Unit) >>= k) t = run (k ()) (f t.1, t.2) := by
  rw [run_bind, run_modify, PMF.pure_bind]
theorem run_lift (p : O G α) (t : ET G) :
    run (StateT.lift p : LM G α) t = (lawWith orc p t.2).map fun r => (r.1, t.1, r.2) := by
  unfold run
  show PMF.map _ (lawWith orc (p >>= fun a => pure (a, t.1)) t.2) = _
  rw [bind_pure_comp, lawWith_map, PMF.map_comp]; rfl
theorem run_still (p : O G α) (t : ET G) :
    run (fun st => (·, st) <$> p : LM G α) t = (lawWith orc p t.2).map fun r => (r.1, t.1, r.2) := by
  unfold run
  show PMF.map _ (lawWith orc ((·, t.1) <$> p) t.2) = _
  rw [lawWith_map, PMF.map_comp]; rfl
theorem mem_run_bind {m : LM G α} {f : α → LM G β} {t : ET G} {r : β × ET G} :
    r ∈ (run (m >>= f) t).support ↔ ∃ x ∈ (run m t).support, r ∈ (run (f x.1) x.2).support := by
  rw [run_bind, PMF.mem_support_bind_iff]
theorem mem_run_pure {a : α} {t : ET G} {r : α × ET G} : r ∈ (run (pure a : LM G α) t).support ↔ r = (a, t) := by
  rw [run_pure]; simp
theorem mem_run_modify {f : LState G → LState G} {t : ET G} {r : Unit × ET G} :
    r ∈ (run (modify f : LM G Unit) t).support ↔ r = ((), f t.1, t.2) := by
  rw [run_modify]; simp
theorem run_lWrite (z : Point G) (v : z.Ans) (t : ET G) : run (lWrite z v) t =
    .pure ((), { t.1 with own := update t.1.own z (some v), clash := t.1.clash || (t.1.own z).isSome }, t.2) :=
  run_modify _ _
/-- The host of `lRun`: coins give the drawn rows, and other points go by `lRead`. -/
def lServe (z : Point G) (st : LState G) : O G (z.Ans × LState G) := match z with
  | .coins κ i => pure (⟨fun _ => (0, 0), fun _ _ => 0, fun _ _ => 0, (0, 0), (st.rows κ i).getD fun _ _ _ => 0,
      fun _ => (0, 0), fun _ => (0, 0)⟩, st)
  | z => (lRead z).run st
theorem lServe_of_not_coins {z : Point G} (h : z.isCoins = false) : lServe z = lRead z := by
  cases z <;> first | rfl | simp [Point.isCoins] at h
/-- `lRun` is a run under the host `lServe` with the oracles below it. -/
theorem run_lRun (p : O G α) (t : ET G) : run (lRun p) t = lawWith (fun z t => run (lServe z) t) p t := by
  unfold run
  show PMF.map _ (lawWith orc (p.serve (fun z st => lServe z st) t.1) t.2) = _
  rw [lawWith_serve, PMF.map_comp]
  exact PMF.map_id _
theorem lRun_bind (p : O G α) (f : α → O G β) : lRun (p >>= f) = lRun p >>= fun a => lRun (f a) := by
  funext st; exact serve_seq _ _ _ _
theorem lRun_pure (a : α) : lRun (pure a : O G α) = pure a := rfl
theorem lRun_map (f : α → β) (p : O G α) : lRun (f <$> p) = f <$> lRun p := by
  rw [← bind_pure_comp, lRun_bind, ← bind_pure_comp]; rfl

/-! ## `Same` and `Ext` -/
theorem Same.refl (st : LState G) : Same st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {a b c : LState G} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.s.trans h.s, h'.sent.trans h.sent, h'.lots.trans h.lots, h'.masters.trans h.masters, h'.rows.trans h.rows,
    h'.seeds.trans h.seeds, h'.clash.trans h.clash, h'.pre.trans h.pre⟩
theorem Ext.refl (t : ET G) : Ext t t := ⟨Grows.refl _, rfl, rfl, rfl, fun _ _ => rfl, id⟩
theorem Ext.trans {a b c : ET G} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨h.grows.trans h'.grows, h'.pre.trans h.pre, h'.sent.trans h.sent, h'.dealt.trans h.dealt,
    fun z hz => (h'.links z hz).trans (h.links z hz), fun b => h'.bad (h.bad b)⟩
theorem Steps.pure (a : α) : Steps (pure a : LM G α) := fun t r hr => by rw [mem_run_pure.1 hr]; exact Ext.refl t
theorem Steps.bind {m : LM G α} {f : α → LM G β} (h : Steps m) (h' : ∀ a, Steps (f a)) : Steps (m >>= f) :=
  fun t r hr => by
    obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
    exact (h t x hx).trans (h' x.1 x.2 r hr)
theorem Steps.get_bind {f : LState G → LM G β} (h : ∀ st, Steps (f st)) : Steps (get >>= f) :=
  fun t r hr => h t.1 t r (by rwa [run_get_bind] at hr)
theorem Steps.ite {c : Prop} [Decidable c] {m m' : LM G α} (h : Steps m) (h' : Steps m') : Steps (if c then m else m') := by
  split <;> assumption
theorem Steps.forM {ι : Type} {f : ι → LM G Unit} (h : ∀ i, Steps (f i)) (L : List ι) : Steps (L.forM f) := by
  induction L with
  | nil => exact Steps.pure ()
  | cons i L ih => exact (h i).bind fun _ => ih
theorem Steps.foldlM {ι : Type} {f : α → ι → LM G α} (h : ∀ a i, Steps (f a i)) (L : List ι) (a : α) :
    Steps (L.foldlM f a) := by
  induction L generalizing a with
  | nil => exact Steps.pure a
  | cons i L ih => rw [List.foldlM_cons]; exact (h a i).bind fun b => ih b

/-- A pending point stays pending while the table grows and nothing is drawn. -/
theorem Pending.mono {t t' : ET G} (hg : Grows t.2 t'.2) (hs : t'.1.sent = t.1.sent) (hl : t'.1.lots = t.1.lots)
    (hm : t'.1.masters = t.1.masters) (hσ : t'.1.seeds = t.1.seeds) {z : Point G} (h : Pending t z) : Pending t' z := by
  cases z with
  | commit e op => obtain ⟨κ, i, b⟩ := e; obtain ⟨h1, h2, h3, y, h4, h5⟩ := h
                   exact ⟨h1, hs ▸ h2, hl ▸ h3, y, hg _ _ h4, h5⟩
  | draw e σ => obtain ⟨κ, i, b⟩ := e; obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, hs ▸ h2, hσ ▸ h3, hg _ _ h4⟩
  | list κ i m b => obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h; exact ⟨h1, hs ▸ h2, h3, hm ▸ h4, h0, hg _ _ h5⟩
  | root κ i l s x m => obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h2, hs ▸ h3, hg _ _ h4⟩
  | _ => exact h.elim
theorem Pending.own {t : ET G} {z : Point G} (h : Pending t z) : z.Own := by
  cases z with
  | root κ i l s x m => exact ⟨h.1, h.2.1⟩
  | commit | draw | list => trivial
  | _ => exact h.elim

/-! ## Reads of the own table -/
/-- The three cases of `lRead`: a shared point, a known own point, a fresh own point. -/
theorem run_lRead_shared {z : Point G} (h : ¬ z.Own) (t : ET G) :
    run (lRead z) t = (orc z t.2).map fun r => (r.1, t.1, r.2) := by
  have : lRead z = fun st => (·, st) <$> read z := by funext st; simp only [lRead, if_neg h]
  rw [this, run_still]; unfold read; rw [lawWith_call]
theorem run_lRead_some {z : Point G} (h : z.Own) {t : ET G} {v : z.Ans} (hv : t.1.own z = some v) :
    run (lRead z) t = .pure (v, t) := by
  unfold run; simp only [lRead, if_pos h, hv]; exact PMF.pure_map _ _
theorem run_lRead_none {z : Point G} (h : z.Own) {t : ET G} (hv : t.1.own z = none) :
    ∃ f : z.Ans → LState G, (∀ v, Same t.1 (f v) ∧ (f v).own = update t.1.own z (some v)) ∧
      run (lRead z) t = (Point.law z).map fun v => (v, f v, t.2) := by
  refine ⟨fun v => { t.1 with own := update t.1.own z (some v), lateHit := t.1.lateHit || lateAt t.1 z v },
    fun v => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_⟩
  unfold run; simp only [lRead, if_pos h, hv]
  rw [lawWith_sample_seq, PMF.map_bind]
  congr 1; funext v; exact PMF.pure_map _ _
/-- What any read of `lRead` does: the table and the own table grow, the own table only at the point read, which then
holds a value if it is an own point. -/
theorem mem_run_lRead {z : Point G} {t : ET G} {r : z.Ans × ET G} (hr : r ∈ (run (lRead z) t).support) :
    Same t.1 r.2.1 ∧ Grows t.2 r.2.2 ∧ Grows t.1.own r.2.1.own ∧ (∀ y, y ≠ z → r.2.1.own y = t.1.own y) ∧
      (z.Own → r.2.1.own z = some r.1 ∧ r.2.2 = t.2) ∧ (¬ z.Own → r.2.1 = t.1) := by
  by_cases h : z.Own
  · rcases hv : t.1.own z with _ | v
    · obtain ⟨f, hf, e⟩ := run_lRead_none h hv
      rw [e] at hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨(hf v).1, Grows.refl _, ?_, fun y hy => ?_, fun _ => ⟨?_, rfl⟩, fun n => (n h).elim⟩
      · show Grows t.1.own (f v).own; rw [(hf v).2]; exact Grows.update hv v
      · show (f v).own y = _; rw [(hf v).2, update_of_ne hy]
      · show (f v).own z = _; rw [(hf v).2, update_self]
    · rw [run_lRead_some h hv] at hr
      obtain rfl : r = (v, t) := by simpa using hr
      exact ⟨Same.refl _, Grows.refl _, Grows.refl _, fun _ _ => rfl, fun _ => ⟨hv, rfl⟩, fun _ => rfl⟩
  · rw [run_lRead_shared h] at hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨Same.refl _, grows_ro hx, Grows.refl _, fun _ _ => rfl, fun n => (h n).elim, fun _ => rfl⟩
/-- A bad state stays bad when the tables grow and nothing is drawn. -/
theorem Bad.mono {t t' : ET G} (hs : Same t.1 t'.1) (hg : Grows t.2 t'.2) (ho : Grows t.1.own t'.1.own) (h : Bad t) :
    Bad t' := by
  refine ⟨hs.pre.trans h.1, h.2.imp (fun c => hs.clash.trans c) fun ⟨z, hz, hn⟩ =>
    ⟨z, hz.mono hg hs.sent hs.lots hs.masters hs.seeds, ?_⟩⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
  rw [ho z v hv]; simp
theorem bad_lRead (z : Point G) {t : ET G} (h : Bad t) : ∀ r ∈ (run (lRead z) t).support, Bad r.2 := fun _ hr =>
  h.mono (mem_run_lRead hr).1 (mem_run_lRead hr).2.1 (mem_run_lRead hr).2.2.1
theorem bad_lServe (z : Point G) {t : ET G} (h : Bad t) : ∀ r ∈ (run (lServe z) t).support, Bad r.2 := by
  cases hz : z.isCoins
  · rw [lServe_of_not_coins hz]; exact bad_lRead z h
  · cases z with
    | coins κ i => intro r hr; obtain rfl : r = (_, t) := by simpa [run, lServe, PMF.pure_map] using hr
                   exact h
    | _ => simp [Point.isCoins] at hz
theorem bad_lRun (p : O G α) {t : ET G} (h : Bad t) : ∀ r ∈ (run (lRun p) t).support, Bad r.2 := by
  rw [run_lRun]; exact lawWith_inv (Inv := Bad) (fun z _ hb => bad_lServe z hb) p h

/-! ## Honest holdings -/
@[simp] theorem reHold_dealt (s : State G) (H) : (s.reHold H).dealt = s.dealt := rfl
@[simp] theorem reHold_sub (s : State G) (H) : (s.reHold H).sub = s.sub := rfl
@[simp] theorem reHold_vouched (s : State G) (H) : (s.reHold H).vouched = s.vouched := rfl
theorem reHold_proc (s : State G) (H) (κ l) : (s.reHold H).proc κ l = (s.proc κ l).reHold (H κ l) := rfl
theorem reHold_holdsDeal (s : State G) (H) (κ l d) : (s.reHold H).HoldsDeal κ l d ↔ s.HoldsDeal κ l d := Iff.rfl
theorem reHold_holdsPlan (s : State G) (H) (κ l π) : (s.reHold H).HoldsPlan κ l π ↔ s.HoldsPlan κ l π := Iff.rfl
theorem reHold_reHold (p : Process G) (h h' : Party G → Holding G) : (p.reHold h).reHold h' = p.reHold h' := by
  unfold Process.reHold; congr 1; funext i
  by_cases hi : i ∉ G.C
  · simp only [if_pos hi, Option.map_map]; rfl
  · simp only [if_neg hi]
/-- `sync` replaces the honest holdings of one session by what is drawn. -/
theorem run_sync (κ : Fin G.U) (s : State G) (H) (t : ET G) (h : t.1.s = s.reHold H) :
    run (sync κ) t = .pure ((), { t.1 with s := s.reHold (update H κ fun l i => holdingAt κ t.1 i l) }, t.2) := by
  unfold sync; rw [run_modify]
  have e : update t.1.s.proc κ (fun l => (t.1.s.proc κ l).reHold fun i => holdingAt κ t.1 i l) =
      (s.reHold (update H κ fun l i => holdingAt κ t.1 i l)).proc := by
    rw [h]; funext κ' l
    by_cases e : κ' = κ
    · subst e; simp only [update_self, reHold_proc]; exact reHold_reHold _ _ _
    · simp only [update_of_ne e, reHold_proc]
  have e' : ({ t.1.s with proc := update t.1.s.proc κ fun l => (t.1.s.proc κ l).reHold fun i => holdingAt κ t.1 i l } :
      State G) = s.reHold (update H κ fun l i => holdingAt κ t.1 i l) := by
    rw [e, h]; rfl
  rw [← e']; rfl
theorem SInv.reHold {s : State G} (h : SInv s) (H) : SInv (s.reHold H) := by
  refine ⟨fun κ l d hd i hi => ?_, h.table⟩
  have := h.took κ l d hd i hi
  show (if i ∉ G.C then _ else _) ≠ none
  split_ifs
  · exact this
  · simpa using this

/-! ## The lazy game's steps, by their draws -/
theorem lazyAct_prep (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (hx : ByAct x) :
    lazyAct κ a l x = prep κ a l x >>= fun _ => lAct κ a l x := by
  cases x with
  | deal => exact hx.elim
  | spares => exact hx.elim
  | take i =>
    have hi : i ∈ G.C := hx
    simp only [lazyAct, prep, if_pos hi, pure_bind]; rfl
  | openMasters =>
    simp only [lazyAct, prep, LawfulMonad.bind_assoc]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun st => ?_
    cases (st.s.proc κ l).plan with
    | none => simp only [pure_bind]
    | some π => by_cases h : st.s.HoldsPlan κ l π <;> simp only [h, if_true, if_false, pure_bind]
  | _ => simp only [lazyAct, prep, LawfulMonad.bind_assoc, pure_bind]
end Freshet.Dealing.RealLazy
