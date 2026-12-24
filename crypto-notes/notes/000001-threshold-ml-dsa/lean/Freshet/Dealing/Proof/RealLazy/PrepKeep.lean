import Freshet.Dealing.Proof.RealLazy.PrepSteps
import Freshet.Dealing.Proof.DealLaw
import Freshet.Dealing.Proof.Agree
/-! # The draws at first use keep the relation of the tables (`PrepStep`)

On related tables each hidden value is in the eager table, so a draw gives the real dealer's value, and the write that
follows puts the real table's value at the point that the draw names. Between a note and its writes the relation holds
off the points still to be written (`RelX`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type} {A : Mat} {W : Fin G.U → Party G → Rec G} {T : Tb G} {t : ET G}
/-- The relation of the tables, off the points `X` of the own table. -/
structure RelX (X : Point G → Prop) (A : Mat) (W : Fin G.U → Party G → Rec G) (T : Tb G) (t : ET G) : Prop where
  pre : t.1.pre = fun _ => none
  shared : ∀ z : Point G, z.unshared = false → T z = t.2 z
  own : ∀ z : Point G, z.Own → ¬ Pending t z → ¬ X z → T z = t.1.own z
  dealt : ∀ κ i snt, t.1.sent κ i = some snt →
    i ∉ G.C ∧ snt = (W κ i).snt ∧ RealHas A T κ i (W κ i) ∧ EagerHas t κ i (W κ i)
  unused : ∀ κ i, i ∉ G.C → t.1.sent κ i = none → Unused T t κ i
variable {X X' : Point G → Prop}
theorem RelE.relX (h : RelE A W T t) : RelX (fun _ => False) A W T t :=
  ⟨h.pre, h.shared, fun z hz hp _ => h.own z hz hp, h.dealt, h.unused⟩
theorem RelX.relE (h : RelX X A W T t) (hX : ∀ z, ¬ X z) : RelE A W T t :=
  ⟨h.pre, h.shared, fun z hz hp => h.own z hz hp (hX z), h.dealt, h.unused⟩
/-- What a draw keeps of the lazy game's state: the preparation's state, what was sent, and what is drawn. -/
structure Adv (st st' : LState G) : Prop where
  s : st'.s = st.s
  sent : st'.sent = st.sent
  lots : ∀ κ i a, st.lots κ i a ≠ none → st'.lots κ i a ≠ none
  masters : ∀ κ i, st.masters κ i ≠ none → st'.masters κ i ≠ none
  rows : ∀ κ i, st.rows κ i ≠ none → st'.rows κ i ≠ none
theorem Adv.refl (st : LState G) : Adv st st := ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem Adv.trans {a b c : LState G} (h : Adv a b) (h' : Adv b c) : Adv a c :=
  ⟨h'.s.trans h.s, h'.sent.trans h.sent, fun κ i a e => h'.lots κ i a (h.lots κ i a e),
    fun κ i e => h'.masters κ i (h.masters κ i e), fun κ i e => h'.rows κ i (h.rows κ i e)⟩
theorem ite_some_ne {γ : Type} {c : Prop} [Decidable c] {v : γ} {o : Option γ} (h : o ≠ none) :
    (if c then some v else o) ≠ none := by split <;> simp [h]
theorem adv_written (st : LState G) (z : Point G) (v : z.Ans) : Adv st (written st z v) :=
  ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem adv_setLot (st : LState G) (κ i a y) : Adv st (setLot st κ i a y) :=
  ⟨rfl, rfl, fun _ _ _ h => by rw [setLot_lots]; exact ite_some_ne h, fun _ _ h => h, fun _ _ h => h⟩
theorem adv_setSeed (st : LState G) (κ i a y) : Adv st (setSeed st κ i a y) :=
  ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
theorem adv_setMaster (st : LState G) (κ i y) : Adv st (setMaster st κ i y) :=
  ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ h => by rw [setMaster_masters]; exact ite_some_ne h, fun _ _ h => h⟩
theorem adv_setRows (st : LState G) (κ i y) : Adv st (setRows st κ i y) :=
  ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => by rw [setRows_rows]; exact ite_some_ne h⟩

/-! ## Notes and writes -/
/-- A write of the real table's value takes its point out of the exceptions. -/
theorem RelX.write {st : LState G} {T' : Tb G} (h : RelX X' A W T (st, T')) {z : Point G} {v : z.Ans} (hv : T z = some v)
    (hX : ∀ y, X' y → X y ∨ y = z) : RelX X A W T (written st z v, T') := by
  refine ⟨h.pre, h.shared, fun y hy hp hx => ?_, fun κ i snt e => (h.dealt κ i snt e).imp_right fun r =>
    r.imp_right fun r => ⟨r.1, r.2.lot, r.2.seed, r.2.master, r.2.rows, r.2.lots, r.2.seeds, r.2.masters, r.2.drawnRows⟩,
    fun κ i hi e => ?_⟩
  · show T y = update st.own z (some v) y
    by_cases e : y = z
    · subst e; rw [update_self, hv]
    · rw [update_of_ne e]
      exact h.own y hy (fun p => hp (p.mono (t' := (written st z v, T')) (Grows.refl _) rfl rfl rfl rfl))
        fun x => (hX y x).elim hx e
  · have u := h.unused κ i hi e
    exact ⟨u.coins, u.lot, u.seed, u.master, u.rows, u.lots, u.seeds, u.masters, u.drawnRows⟩
/-- A note of the dealer's own values keeps the relation off the points that it takes out of the pending ones. -/
theorem RelX.note (h : RelX X A W T t) {st' : LState G} (hpre : st'.pre = t.1.pre) (hsent : st'.sent = t.1.sent)
    (hown : st'.own = t.1.own) (hp : ∀ z, Pending t z → X' z ∨ Pending (st', t.2) z) (hX : ∀ z, X z → X' z)
    {κ : Fin G.U} {i : Party G} (hs : t.1.sent κ i ≠ none)
    (hl : ∀ κ' i' b, st'.lots κ' i' b = t.1.lots κ' i' b ∨ κ' = κ ∧ i' = i ∧ st'.lots κ i b = some ((W κ i).y b))
    (hσ : ∀ κ' i' b, st'.seeds κ' i' b = t.1.seeds κ' i' b ∨
      κ' = κ ∧ i' = i ∧ st'.seeds κ i b = some ((W κ i).c.seed b).1)
    (hm : ∀ κ' i', st'.masters κ' i' = t.1.masters κ' i' ∨ κ' = κ ∧ i' = i ∧ st'.masters κ i = some (W κ i).c.master.1)
    (hr : ∀ κ' i', st'.rows κ' i' = t.1.rows κ' i' ∨ κ' = κ ∧ i' = i ∧ st'.rows κ i = some (W κ i).c.rows) :
    RelX X' A W T (st', t.2) := by
  refine ⟨hpre.trans h.pre, h.shared, fun z hz hq hx => ?_, fun κ' i' snt e => ?_, fun κ' i' hi e => ?_⟩
  · rw [show (st', t.2).1.own = t.1.own from hown]
    exact h.own z hz (fun p => (hp z p).elim hx hq) fun x => hx (hX z x)
  · obtain ⟨h1, h2, h3, h4⟩ := h.dealt κ' i' snt (hsent ▸ e)
    refine ⟨h1, h2, h3, h4.lot, h4.seed, h4.master, h4.rows, fun b y e => ?_, fun b y e => ?_, fun y e => ?_, fun y e => ?_⟩
    · rcases hl κ' i' b with e' | ⟨rfl, rfl, e'⟩
      · exact h4.lots b y (e'.symm.trans e)
      · exact Option.some.inj (e.symm.trans e')
    · rcases hσ κ' i' b with e' | ⟨rfl, rfl, e'⟩
      · exact h4.seeds b y (e'.symm.trans e)
      · exact Option.some.inj (e.symm.trans e')
    · rcases hm κ' i' with e' | ⟨rfl, rfl, e'⟩
      · exact h4.masters y (e'.symm.trans e)
      · exact Option.some.inj (e.symm.trans e')
    · rcases hr κ' i' with e' | ⟨rfl, rfl, e'⟩
      · exact h4.drawnRows y (e'.symm.trans e)
      · exact Option.some.inj (e.symm.trans e')
  · have e0 : t.1.sent κ' i' = none := hsent ▸ e
    have u := h.unused κ' i' hi e0
    have ne : ¬ (κ' = κ ∧ i' = i) := fun ⟨a, b⟩ => hs (a ▸ b ▸ e0)
    exact ⟨u.coins, u.lot, u.seed, u.master, u.rows,
      fun b => ((hl κ' i' b).resolve_right fun x => ne ⟨x.1, x.2.1⟩).trans (u.lots b),
      fun b => ((hσ κ' i' b).resolve_right fun x => ne ⟨x.1, x.2.1⟩).trans (u.seeds b),
      ((hm κ' i').resolve_right fun x => ne ⟨x.1, x.2.1⟩).trans u.masters,
      ((hr κ' i').resolve_right fun x => ne ⟨x.1, x.2.1⟩).trans u.drawnRows⟩

/-! ## Each draw -/
theorem relX_ensureLot (h : RelX X A W T t) {κ i a} {r : Unit × ET G} (hr : r ∈ (run (ensureLot κ A i a) t).support) :
    RelX X A W T r.2 ∧ Adv t.1 r.2.1 := by
  rcases mem_ensureLot hr with ⟨e, -⟩ | ⟨snt, hs, x, hx, e⟩
  · rw [e]; exact ⟨h, Adv.refl _⟩
  · obtain ⟨-, rfl, h3, h4⟩ := h.dealt κ i snt hs
    obtain rfl := (mem_run_hid hx).2.2 h.pre _ (h4.lot a)
    rw [e]
    refine ⟨RelX.write (X' := fun z => X z ∨ z = .commit (κ, i, a) ((W κ i).y a).2) ?_ (h3.commit a) fun _ x => x,
      (adv_setLot ..).trans (adv_written ..)⟩
    refine h.note (st' := setLot t.1 κ i a ((W κ i).y a)) rfl rfl rfl (fun z hz => ?_) (fun _ x => Or.inl x)
      (κ := κ) (i := i) (by simp [hs]) (fun κ' i' b => ?_) (fun _ _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl)
      (fun _ _ => Or.inl rfl)
    · exact (pending_setLot (fun v hv => Option.some.inj ((h4.lot a).symm.trans hv)) (Grows.refl _) hz).imp_left Or.inr
    · by_cases e : κ' = κ ∧ i' = i ∧ b = a
      · obtain ⟨rfl, rfl, rfl⟩ := e; exact Or.inr ⟨rfl, rfl, (setLot_lots ..).trans (if_pos ⟨rfl, rfl, rfl⟩)⟩
      · exact Or.inl ((setLot_lots ..).trans (if_neg e))
theorem relE_ensureRows (hG : G.Valid) (h : RelE A W T t) {κ i} {r : Unit × ET G}
    (hr : r ∈ (run (ensureRows κ i) t).support) :
    RelE A W T r.2 ∧ Adv t.1 r.2.1 ∧ (t.1.sent κ i ≠ none → r.2.1.rows κ i ≠ none) := by
  rcases mem_ensureRows hr with ⟨e, h'⟩ | ⟨snt, hs, x, hx, e⟩
  · rw [e]; exact ⟨h, Adv.refl _, h'.resolve_left⟩
  · obtain ⟨-, rfl, h3, h4⟩ := h.dealt κ i snt hs
    obtain ⟨c', hc, hc0⟩ := h4.rows
    obtain rfl := (mem_run_hid hx).2.2 h.pre _ ⟨c', hc, rfl⟩
    have er : (fun v k => rowThrough (c'.rows v k 0) fun c => ((W κ i).snt.held c).rows v k) = (W κ i).c.rows := by
      funext v k
      rw [← rowThrough_eval hG ((W κ i).c.rows v k), hc0]
      congr 1
      · simp [Locks.evalRow, Fin.sum_univ_succ]
      · funext c; rw [h3.held c]; rfl
    rw [e]; dsimp only; rw [er]
    refine ⟨RelX.relE (X := fun _ => False) ?_ fun _ => id, adv_setRows .., fun _ => by simp [setRows_rows]⟩
    refine h.relX.note (st' := setRows t.1 κ i (W κ i).c.rows) rfl rfl rfl
      (fun z hz => Or.inr (hz.mono (t' := (setRows t.1 κ i _, t.2)) (Grows.refl _) rfl rfl rfl rfl)) (fun _ x => x)
      (κ := κ) (i := i) (by simp [hs]) (fun _ _ _ => Or.inl rfl) (fun _ _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl)
      fun κ' i' => ?_
    by_cases e : κ' = κ ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e; exact Or.inr ⟨rfl, rfl, (setRows_rows ..).trans (if_pos ⟨rfl, rfl⟩)⟩
    · exact Or.inl ((setRows_rows ..).trans (if_neg e))
theorem relE_masterLoop {κ i} (L : List (Lot G)) {t : ET G} (hs : t.1.sent κ i = some (W κ i).snt)
    (h : RelX (fun z => ∃ b ∈ L, ¬ b.val < G.ks ∧ z = .list κ i (W κ i).c.master.1 b) A W T t) :
    ∀ r ∈ (run (L.forM (masterPass κ A i (W κ i).snt (W κ i).c.master.1)) t).support, RelE A W T r.2 ∧ Adv t.1 r.2.1 := by
  induction L generalizing t with
  | nil => intro r hr; rw [mem_run_pure.1 hr]; exact ⟨h.relE (by simp), Adv.refl _⟩
  | cons b L ih =>
    intro r hr
    rw [forM_cons'] at hr
    obtain ⟨u, hu, hr'⟩ := mem_run_bind.1 hr
    have key : RelX (fun z => ∃ b ∈ L, ¬ b.val < G.ks ∧ z = .list κ i (W κ i).c.master.1 b) A W T u.2 ∧ Adv t.1 u.2.1 := by
      rcases mem_masterPass hu with ⟨hk, e⟩ | ⟨hk, x, hx, ⟨h', -⟩ | ⟨y, hy, e⟩⟩
      · rw [e]
        refine ⟨⟨h.pre, h.shared, fun z hz hp hx => h.own z hz hp ?_, h.dealt, h.unused⟩, Adv.refl _⟩
        rintro ⟨b', hb', hk', e⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hk' hk
        · exact hx ⟨b', hb', hk', e⟩
      · exact (ensureLot_in hx (by simp [hs]) h').elim
      · obtain ⟨h1, h2⟩ := relX_ensureLot h hx
        obtain ⟨-, -, h3, h4⟩ := h1.dealt κ i _ (by rw [h2.sent]; exact hs)
        obtain rfl := h4.lots b y hy
        rw [e]
        refine ⟨h1.write (h3.list b hk) ?_, h2.trans (adv_written ..)⟩
        rintro z ⟨b', hb', hk', ez⟩
        rcases List.mem_cons.1 hb' with rfl | hb''
        · exact Or.inr ez
        · exact Or.inl ⟨b', hb'', hk', ez⟩
    have := ih (t := u.2) (by rw [key.2.sent]; exact hs) key.1 r hr'
    exact ⟨this.1, key.2.trans this.2⟩
theorem relE_ensureMaster (h0 : 0 < G.Λ) (h : RelE A W T t) {κ i} {r : Unit × ET G}
    (hr : r ∈ (run (ensureMaster κ A i) t).support) :
    RelE A W T r.2 ∧ Adv t.1 r.2.1 ∧ (t.1.sent κ i ≠ none → r.2.1.masters κ i ≠ none) := by
  rcases mem_ensureMaster hr with ⟨e, h'⟩ | ⟨snt, hs, x, hx, hr'⟩
  · rw [e]; exact ⟨h, Adv.refl _, h'.resolve_left⟩
  · obtain ⟨-, rfl, -, h4⟩ := h.dealt κ i snt hs
    obtain rfl := (mem_run_hid hx).2.2 h.pre _ ⟨h0, h4.master h0⟩
    have := relE_masterLoop (t := (setMaster t.1 κ i (W κ i).c.master.1, t.2)) (T := T) (A := A) _ hs
      (h.relX.note (st' := setMaster t.1 κ i (W κ i).c.master.1) rfl rfl rfl (fun z hz =>
        (pending_setMaster (fun h0 v hv => Option.some.inj ((h4.master h0).symm.trans hv)) (Grows.refl _) hz).imp_left
          fun ⟨b, hk, e⟩ => ⟨b, List.mem_finRange b, hk, e⟩) (fun _ x => x.elim)
        (κ := κ) (i := i) (by simp [hs]) (fun _ _ _ => Or.inl rfl) (fun _ _ _ => Or.inl rfl) (fun κ' i' => by
          by_cases e : κ' = κ ∧ i' = i
          · obtain ⟨rfl, rfl⟩ := e; exact Or.inr ⟨rfl, rfl, (setMaster_masters ..).trans (if_pos ⟨rfl, rfl⟩)⟩
          · exact Or.inl ((setMaster_masters ..).trans (if_neg e))) (fun _ _ => Or.inl rfl)) r hr'
    exact ⟨this.1, (adv_setMaster ..).trans this.2, fun _ => this.2.masters κ i (by simp [setMaster_masters])⟩
/-- What a spare shows: its short vector, opening and seed. -/
def spareOf (ρ : Rec G) (b : Lot G) : Pair × Op × Op := (G.shape b (ρ.y b).1, (ρ.y b).2, (ρ.c.seed b).1)
theorem relE_showSpare {a : Rho × Mat} (h : RelE a.2 W T t) {κ i b acc} (hs : t.1.sent κ i ≠ none) {r : _ × ET G}
    (hr : r ∈ (run (showSpare κ a i b acc) t).support) :
    RelE a.2 W T r.2 ∧ Adv t.1 r.2.1 ∧ r.1 = update acc i (update (acc i) b (some (spareOf (W κ i) b))) := by
  obtain ⟨x, hx, h'⟩ := mem_showSpare hr
  obtain ⟨h1, h2⟩ := relX_ensureLot h.relX hx
  obtain ⟨snt, hs'⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨-, -, h3, h4⟩ := h1.dealt κ i snt (by rw [h2.sent]; exact hs')
  rcases h' with ⟨e, -⟩ | ⟨y, hy, h'⟩
  · exact (ensureLot_in hx hs e).elim
  obtain rfl := h4.lots b y hy
  rcases h' with ⟨σ, hσ, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain rfl := h4.seeds b σ hσ
    exact ⟨h1.relE fun _ => id, h2, rfl⟩
  · obtain rfl := (mem_run_hid hw).2.2 h1.pre _ (h4.seed b)
    refine ⟨RelX.relE (X := fun _ => False) (RelX.write (X' := fun z => z = .draw (κ, i, b) ((W κ i).c.seed b).1) ?_
      (h3.draw b) fun _ x => Or.inr x) fun _ => id, h2.trans ((adv_setSeed ..).trans (adv_written ..)), rfl⟩
    refine h1.note (st' := setSeed x.2.1 κ i b ((W κ i).c.seed b).1) rfl rfl rfl (fun z hz => ?_) (fun _ x => x.elim)
      (κ := κ) (i := i) (by rw [h2.sent]; exact hs) (fun _ _ _ => Or.inl rfl) (fun κ' i' b' => ?_) (fun _ _ => Or.inl rfl)
      (fun _ _ => Or.inl rfl)
    · exact pending_setSeed (fun v hv => Option.some.inj ((h4.seed b).symm.trans hv)) (Grows.refl _) hz
    · by_cases e : κ' = κ ∧ i' = i ∧ b' = b
      · obtain ⟨rfl, rfl, rfl⟩ := e; exact Or.inr ⟨rfl, rfl, (setSeed_seeds ..).trans (if_pos ⟨rfl, rfl, rfl⟩)⟩
      · exact Or.inl ((setSeed_seeds ..).trans (if_neg e))
end Freshet.Dealing.RealLazy
