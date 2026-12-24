import Freshet.Dealing.Proof.RealLazy.Steps
import Freshet.Dealing.Proof.RealLazy.Take
/-! # One move of the adversary, in the real game and in the eager game

From the steps (`RealLazy.Steps`): each move gives one reply in both games and keeps the relation, or leaves the eager state
bad (`move`); and on any run of the eager game a bad state stays bad, a dealer that sent has dealt, and only the
adversary's own call reads a root of an honest link (`eager_move`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The points that the adversary may call. -/
def Callable : Point G → Prop | .coins .. => False | .salt _ i l => i ∈ G.C ∨ l ∈ G.C | _ => True
variable (a : Rho × Mat) (sk : Party G → G.Γ.SK)
theorem host_call (z : Point G) (s : State G) : (host a (.call z) s).via (below sk) =
    if Callable z then (fun y => (some y, s)) <$> read z else pure (none, s) := by
  by_cases hz : Callable z
  · rw [if_pos hz]
    cases z with
    | coins κ i => exact hz.elim
    | salt κ i l => simp only [host]; rw [if_pos (show i ∈ G.C ∨ l ∈ G.C from hz), via_map, via_call]; rfl
    | _ => simp only [host]; rw [via_map, via_call]; rfl
  · rw [if_neg hz]
    cases z with
    | coins κ i => rfl
    | salt κ i l => simp only [host]; rw [if_neg (show ¬ (i ∈ G.C ∨ l ∈ G.C) from hz)]; rfl
    | _ => exact (hz trivial).elim
theorem lHost_call (z : Point G) (st : LState G) : lHost a sk (.call z) st =
    if Callable z then (some <$> lRead z : LM G (Option z.Ans)) st else pure (none, st) := by
  have e : ∀ z : Point G, (fun r => (some r.1, r.2)) <$> (lRead z).run st = (some <$> lRead z : LM G (Option z.Ans)) st :=
    fun z => (StateT.run_map _ _ _).symm
  by_cases hz : Callable z
  · rw [if_pos hz, ← e]
    cases z with
    | coins κ i => exact hz.elim
    | salt κ i l => simp only [lHost]; rw [if_pos (show i ∈ G.C ∨ l ∈ G.C from hz)]
    | _ => rfl
  · rw [if_neg hz]
    cases z with
    | coins κ i => rfl
    | salt κ i l => simp only [lHost]; rw [if_neg (show ¬ (i ∈ G.C ∨ l ∈ G.C) from hz)]
    | _ => exact (hz trivial).elim
theorem host_ask (κ : Fin G.U) (l : Party G) (x : Ask G) (s : State G) : (host a (.ask κ l x) s).via (below sk) =
    if l ∈ G.C then pure (none, s) else act s κ l a x := by
  simp only [host]
  split_ifs
  · rfl
  · rw [via_via]; simp only [via_call]; exact via_self _
theorem host_sign (i : Party G) (m : Bytes) (s : State G) : (host a (.sign i m) s).via (below sk) =
    if s.MaySign i m then (·, s) <$> (G.Γ.sign (sk i) m).via (fun x => read (.h x)) else pure (none, s) := by
  simp only [host]
  split_ifs
  · rw [via_map, via_call]; rfl
  · rfl
theorem host_submit (κ : Fin G.U) (i : Party G) (sub : Submission G) (s : State G) :
    (host a (.submit κ i sub) s).via (below sk) = pure (if i ∈ G.C then
      (true, { s with sub := update s.sub κ (update (s.sub κ) i (some sub)) }) else (false, s)) := rfl
/-- A program on `H` alone reads shared points alone. -/
theorem calls_h {α : Type} (p : Prog Bytes (fun _ => Out) α) :
    (p.via fun x => (read (.h x) : O G Out)).Calls Point.unshared 0 := by
  simpa using Prog.Calls.via (k := 0) (o := fun _ => false) (g := fun x => (read (.h x) : O G Out))
    (fun x => Prog.Calls.call_zero (unshared_eq_false.2 ⟨rfl, id⟩) _) (Prog.Calls.none p 0)
theorem eagerHost_ask (κ : Fin G.U) (l : Party G) (x : Ask G) (hx : x ≠ .deal) :
    eagerHost a sk (.ask κ l x) = if l ∈ G.C then (pure none : LM G (Option x.Value)) else lazyAct κ a l x := by
  funext st
  have : eagerHost a sk (.ask κ l x) st = lHost a sk (.ask κ l x) st := by cases x <;> first | rfl | exact (hx rfl).elim
  rw [this]; simp only [lHost]; split_ifs <;> rfl
theorem aheadHost_of (x : Move G) (s : State G) (hx : ∀ κ l, x = .ask κ l .deal → l ∈ G.C ∨ s.dealt κ l) :
    aheadHost a sk x s = (host a x s).via (below sk) := by
  have : ahead a.2 x s = pure () := by
    cases x with
    | ask κ l y =>
      cases y with
      | deal => simp only [ahead]; rw [if_neg]; rintro ⟨h1, h2⟩; exact (hx κ l rfl).elim h1 h2
      | _ => rfl
    | _ => rfl
  unfold aheadHost; rw [this]; rfl
theorem run_eager_deal {κ : Fin G.U} {l : Party G} {t : ET G} (h : l ∉ G.C ∧ ¬ t.1.s.dealt κ l) :
    run (eagerHost a sk (.ask κ l .deal)) t =
      (lawWith orc (eagerSent a.2 κ l) t.2).map fun r => (some (outOf r.1), afterDeal t.1 κ l r.1, r.2) := by
  unfold run; simp only [eagerHost, if_pos h]; rw [lawWith_map, PMF.map_comp]; rfl

variable {a sk}
/-- The relation of the tables does not read the preparation's state. -/
theorem RelE.with_s {A : Mat} {W} {T : Tb G} {t : ET G} (h : RelE A W T t) (s : State G) :
    RelE A W T ({ t.1 with s := s }, t.2) :=
  ⟨h.pre, h.shared, fun z hz hp => h.own z hz fun p => hp (p.mono (Grows.refl _) rfl rfl rfl rfl),
    fun κ i snt e => (h.dealt κ i snt e).imp_right fun r => r.imp_right fun r => ⟨r.1, ⟨r.2.lot, r.2.seed,
      r.2.master, r.2.rows, r.2.lots, r.2.seeds, r.2.masters, r.2.drawnRows⟩⟩,
    fun κ i hi e => have r := h.unused κ i hi e
      ⟨r.coins, r.lot, r.seed, r.master, r.rows, r.lots, r.seeds, r.masters, r.drawnRows⟩⟩
theorem RelW.tabs' {A : Mat} {W} {s : State G} {T T' : Tb G} {t t' : ET G} (h : RelW A W (s, T) t) (h' : RelE A W T' t')
    (hs : t'.1.s = t.1.s) (hsent : t'.1.sent = t.1.sent) : RelW A W (s, T') t' :=
  ⟨h', hs ▸ h.state, hsent ▸ h.dealt, h.inv, h.got⟩

/-- **An honest deal, as a move.** -/
theorem dealMove (hD : DealStep G) {W} {u : State G × Tb G} {t : ET G} (h : RelW a.2 W u t) (κ : Fin G.U) (l : Party G) :
    Cp (fun r r' => Bad r'.2 ∨ (r.1.1 = r'.1 ∧ Rel a.2 (r.1.2, r.2) r'.2))
      (lawWith orc (aheadHost a sk (.ask κ l .deal) u.1) u.2) (run (eagerHost a sk (.ask κ l .deal)) t) := by
  obtain ⟨H, hH⟩ := h.state
  by_cases hc : l ∉ G.C ∧ ¬ u.1.dealt κ l
  · have hc' : l ∉ G.C ∧ ¬ t.1.s.dealt κ l := by rw [hH]; exact hc
    rw [run_eager_deal a sk hc']
    have e : aheadHost a sk (.ask κ l .deal) u.1 = prefetch a.2 κ l >>= fun _ => act u.1 κ l a .deal := by
      simp only [aheadHost, ahead, if_pos hc, bind_map_left]; rw [host_ask, if_neg hc.1]
    rw [e, lawWith_seq, ← PMF.bind_pure_comp]
    have hs : t.1.sent κ l = none := by by_contra n; exact hc.2 ((h.dealt κ l).2 n)
    refine Cp.bind_bad (hD a.2 W u.2 t κ l h.tabs hc.1 hs) (fun r r' ⟨ρ, hρ, hR⟩ => ?_) fun r' hb y hy _ => ?_
    · have sent : (afterDeal t.1 κ l r'.1).sent κ l = some r'.1 := by simp [afterDeal]
      obtain ⟨-, -, hReal, -⟩ := hR.dealt κ l r'.1 sent
      simp only [update_self] at hReal
      rw [show lawWith orc _ _ = _ from hReal.knows_deal hc.2]
      refine Coupled.pure (Or.inr ⟨by rw [hρ], _, hR, ⟨H, ?_⟩, fun κ' i => ?_, ⟨h.inv.took, h.inv.table⟩, ?_⟩)
      · show (afterDeal t.1 κ l r'.1).s = _
        unfold afterDeal; rw [hH]; rfl
      · show update u.1.dealt κ (update (u.1.dealt κ) l True) κ' i ↔
          update t.1.sent κ (update (t.1.sent κ) l (some r'.1)) κ' i ≠ none
        by_cases e1 : κ' = κ
        · subst e1
          by_cases e2 : i = l
          · subst e2; simp
          · simp only [update_self, update_of_ne e2]; exact h.dealt _ _
        · simp only [update_of_ne e1]; exact h.dealt _ _
      · intro κ' l' i x hi hx
        obtain ⟨hd, hf⟩ := h.got κ' l' i x hi hx
        by_cases e1 : κ' = κ
        · subst e1
          have e2 : i ≠ l := fun e => hc.2 (e ▸ hd)
          exact ⟨by simpa [update_of_ne e2] using hd, by simpa [update_of_ne e2] using hf⟩
        · exact ⟨by simpa [update_of_ne e1] using hd, by simpa [update_of_ne e1] using hf⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact Or.inl hb
  · have hc' : ¬ (l ∉ G.C ∧ ¬ t.1.s.dealt κ l) := by rw [hH]; exact hc
    have e : aheadHost a sk (.ask κ l .deal) u.1 = pure (none, u.1) := by
      rw [aheadHost_of a sk _ _ fun κ' l' e => by cases e; tauto, host_ask]
      split_ifs with hl
      · rfl
      · simp only [act, if_pos (show u.1.dealt κ l by tauto)]
    have e' : run (eagerHost a sk (.ask κ l .deal)) t = .pure (none, t) := by
      unfold run; simp only [eagerHost, if_neg hc']; exact PMF.pure_map _ _
    rw [e, e']
    exact Coupled.pure (Or.inr ⟨rfl, W, h⟩)

/-- **One move** gives one reply in both games and keeps the relation, or the eager state is bad. -/
theorem move (hG : G.Valid) (hD : DealStep G) (hP : PrepStep G) (hS : SparesStep G) (hA : ActStep G) (hA' : StepsAct G)
    (x : Move G) {u : State G × Tb G} {t : ET G} (h : Rel a.2 u t) :
    Cp (fun r r' => Bad r'.2 ∨ (r.1.1 = r'.1 ∧ Rel a.2 (r.1.2, r.2) r'.2))
      (lawWith orc (aheadHost a sk x u.1) u.2) (run (eagerHost a sk x) t) := by
  obtain ⟨W, h⟩ := h
  obtain ⟨H, hH⟩ := h.state
  cases x with
  | call z =>
    rw [aheadHost_of a sk _ _ (fun _ _ e => by cases e), host_call]
    have e : eagerHost a sk (.call z) = if Callable z then some <$> lRead z else (pure none : LM G (Option z.Ans)) := by
      funext st; show lHost a sk (.call z) st = _; rw [lHost_call]; split_ifs <;> rfl
    rw [e]
    split_ifs with hz
    · rw [lawWith_map, run_map]
      unfold read; rw [lawWith_call]
      refine Coupled.map ((h.tabs.read (z := z) (by cases z <;> first | rfl | exact hz.elim)).imp fun r r' e => ?_)
      exact e.imp_right fun e => ⟨congrArg some e.1, W, h.tabs' e.2.1 e.2.2.s e.2.2.sent⟩
    · rw [run_pure]; exact Coupled.pure (Or.inr ⟨rfl, W, h⟩)
  | submit κ i sub =>
    rw [aheadHost_of a sk _ _ (fun _ _ e => by cases e), host_submit]
    have e : run (eagerHost a sk (.submit κ i sub)) t = .pure (if i ∈ G.C then
        (true, { t.1 with s := { t.1.s with sub := update u.1.sub κ (update (u.1.sub κ) i (some sub)) } }, t.2)
        else (false, t)) := by
      have : t.1.s.sub = u.1.sub := by rw [hH]; rfl
      unfold run; simp only [eagerHost, lHost, this]
      split_ifs <;> exact PMF.pure_map _ _
    rw [e]
    refine Coupled.pure (Or.inr ?_)
    split_ifs
    · exact ⟨rfl, W, h.tabs.with_s _, ⟨H, by show ({ t.1.s with sub := _ } : State G) = _; rw [hH]; rfl⟩, h.dealt,
        ⟨h.inv.took, h.inv.table⟩, h.got⟩
    · exact ⟨rfl, W, h⟩
  | sign i m =>
    rw [aheadHost_of a sk _ _ (fun _ _ e => by cases e), host_sign]
    have e : eagerHost a sk (.sign i m) t.1 = if u.1.MaySign i m then
        (·, t.1) <$> (G.Γ.sign (sk i) m).via (fun x => read (.h x)) else pure (none, t.1) := by
      have : t.1.s.MaySign i m ↔ u.1.MaySign i m := by rw [hH]; exact Iff.rfl
      simp only [eagerHost, lHost, this]
    unfold run; rw [e]
    split_ifs
    · rw [lawWith_map, lawWith_map, PMF.map_comp]
      refine Coupled.map ((h.tabs.shared_run (calls_h _)).imp fun r r' e => Or.inr ⟨e.1, W, h.tabs' e.2 rfl rfl⟩)
    · rw [lawWith_pure, lawWith_pure, PMF.pure_map]; exact Coupled.pure (Or.inr ⟨rfl, W, h⟩)
  | ask κ l x =>
    by_cases hx : x = .deal
    · subst hx; exact dealMove hD h κ l
    rw [aheadHost_of a sk _ _ (fun _ _ e => by cases e; exact (hx rfl).elim), host_ask, eagerHost_ask a sk κ l x hx]
    split_ifs with hl
    · rw [run_pure]; exact Coupled.pure (Or.inr ⟨rfl, W, h⟩)
    by_cases hb : ByAct x
    · rw [lazyAct_prep κ a l x hb, run_bind]
      refine Cp.right fun r hr => (hP a W u.2 t κ l x h.tabs hl r hr).elim (fun b => ?_) fun ⟨h1, h2, h3, h4⟩ => ?_
      · exact Coupled.of_forall _ fun y hy _ => Or.inl ((hA' a κ l x hb r.2 y hy).bad b)
      · exact (hA a W u r.2 κ l x (h.tabs' h1 h2 h3) hl hb h4).imp fun _ _ e => e.imp_right fun e => ⟨e.1, W, e.2⟩
    · cases x with
      | deal => exact (hx rfl).elim
      | spares => exact (hS a W u t κ l h hl).imp fun _ _ e => e.imp_right fun e => ⟨e.1, W, e.2⟩
      | take i => exact (takeStep hG a κ l i h hb).imp fun _ _ e => e.imp_right fun e => ⟨e.1, W, e.2⟩
      | _ => exact (hb trivial).elim

/-! ## What a move keeps on any run of the eager game -/
/-- A dealer that sent has dealt. -/
def SentDealt (st : LState G) : Prop := ∀ κ i, st.sent κ i ≠ none → st.s.dealt κ i
/-- What the move `x` keeps, from `t` to `t'`. -/
structure Keeps (x : Move G) (t t' : ET G) : Prop where
  bad : Bad t → Bad t'
  sent : SentDealt t.1 → SentDealt t'.1
  links : ∀ z : Point G, z.isLink = true → t'.1.own z ≠ none → t.1.own z ≠ none ∨ x = .call z
theorem Ext.keeps {t t' : ET G} (h : Ext t t') (x : Move G) : Keeps x t t' :=
  ⟨h.bad, fun d κ i e => by rw [h.dealt]; exact d κ i (h.sent ▸ e), fun z hz e => Or.inl (h.links z hz ▸ e)⟩
theorem Bad.with_s {t : ET G} (h : Bad t) (s : State G) : Bad ({ t.1 with s := s }, t.2) :=
  ⟨h.1, h.2.imp_right fun ⟨z, hz, e⟩ => ⟨z, hz.mono (Grows.refl _) rfl rfl rfl rfl, e⟩⟩
theorem Ext.with_s (t : ET G) (s : State G) (hs : s.dealt = t.1.s.dealt) : Ext t ({ t.1 with s := s }, t.2) :=
  ⟨Grows.refl _, rfl, rfl, hs, fun _ _ => rfl, fun b => b.with_s s⟩
theorem Ext.table (t : ET G) {T : Tb G} (h : Grows t.2 T) : Ext t (t.1, T) :=
  ⟨h, rfl, rfl, rfl, fun _ _ => rfl, fun b => Bad.mono (t := t) (t' := (t.1, T)) (Same.refl _) h (Grows.refl _) b⟩
theorem Pending.dealt {t : ET G} {z : Point G} (h : Pending t z) (κ l snt) : Pending (afterDeal t.1 κ l snt, t.2) z := by
  have hs : ∀ κ' i, t.1.sent κ' i ≠ none → (afterDeal t.1 κ l snt).sent κ' i ≠ none := fun κ' i e => by
    show update t.1.sent κ (update (t.1.sent κ) l (some snt)) κ' i ≠ none
    by_cases e1 : κ' = κ
    · subst e1
      by_cases e2 : i = l
      · subst e2; simp
      · simpa [update_of_ne e2] using e
    · simpa [update_of_ne e1] using e
  cases z with
  | commit e op => obtain ⟨κ, i, b⟩ := e; exact ⟨h.1, hs _ _ h.2.1, h.2.2⟩
  | draw e σ => obtain ⟨κ, i, b⟩ := e; exact ⟨h.1, hs _ _ h.2.1, h.2.2⟩
  | list κ i m b => exact ⟨h.1, hs _ _ h.2.1, h.2.2⟩
  | root κ i l s x m => exact ⟨h.1, h.2.1, hs _ _ h.2.2.1, h.2.2.2⟩
  | _ => exact h.elim

theorem eager_move (hP : StepsPrep G) (hA : StepsAct G) (x : Move G) (t : ET G) :
    ∀ r ∈ (run (eagerHost a sk x) t).support, Keeps x t r.2 := by
  intro r hr
  cases x with
  | call z =>
    have e : eagerHost a sk (.call z) = if Callable z then some <$> lRead z else (pure none : LM G (Option z.Ans)) := by
      funext st; show lHost a sk (.call z) st = _; rw [lHost_call]; split_ifs <;> rfl
    rw [e] at hr
    split_ifs at hr
    · rw [run_map] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨hs, -, -, ho, -⟩ := mem_run_lRead hy
      refine ⟨fun b => bad_lRead z b y hy, fun d κ i e => ?_, fun z' _ e => ?_⟩
      · show y.2.1.s.dealt κ i; rw [hs.s]; exact d κ i (hs.sent ▸ e)
      · by_cases ez : z' = z
        · exact Or.inr (by rw [ez])
        · exact Or.inl (ho z' ez ▸ e)
    · rw [mem_run_pure.1 hr]; exact (Ext.refl t).keeps _
  | submit κ i sub =>
    unfold run at hr; simp only [eagerHost, lHost, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    split_ifs
    · exact Ext.keeps (Ext.with_s t _ (by rfl)) _
    · exact (Ext.refl t).keeps _
  | sign i m =>
    unfold run at hr; simp only [eagerHost, lHost] at hr
    split_ifs at hr
    · rw [lawWith_map, PMF.map_comp] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (Ext.table t (grows_run _ _ y hy)).keeps _
    · rw [lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      subst hr; exact (Ext.refl t).keeps _
  | ask κ l x =>
    by_cases hx : x = .deal
    · subst hx
      by_cases hc : l ∉ G.C ∧ ¬ t.1.s.dealt κ l
      · rw [run_eager_deal a sk hc] at hr
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨fun b => ?_, fun d κ' i e => ?_, fun z _ e => Or.inl e⟩
        · have b' := (Ext.table t (grows_run _ _ y hy)).bad b
          exact ⟨b'.1, b'.2.imp_right fun ⟨z, hz, e⟩ => ⟨z, hz.dealt κ l y.1, e⟩⟩
        · show update t.1.s.dealt κ (update (t.1.s.dealt κ) l True) κ' i
          have e' : update t.1.sent κ (update (t.1.sent κ) l (some y.1)) κ' i ≠ none := e
          by_cases e1 : κ' = κ
          · subst e1
            by_cases e2 : i = l
            · subst e2; simp
            · simp only [update_self, update_of_ne e2] at e' ⊢; exact d _ _ e'
          · simp only [update_of_ne e1] at e' ⊢; exact d _ _ e'
      · unfold run at hr; simp only [eagerHost, if_neg hc, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr; exact (Ext.refl t).keeps _
    rw [eagerHost_ask a sk κ l x hx] at hr
    split_ifs at hr with hl
    · rw [mem_run_pure.1 hr]; exact (Ext.refl t).keeps _
    by_cases hb : ByAct x
    · rw [lazyAct_prep κ a l x hb] at hr
      exact ((((hP a κ l).1 x).bind fun _ => hA a κ l x hb) t r hr).keeps _
    · cases x with
      | deal => exact (hx rfl).elim
      | spares => exact ((hP a κ l).2 t r hr).keeps _
      | take i =>
        rw [run_take a κ l i hb] at hr
        split at hr
        · split_ifs at hr
          · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
            exact Ext.keeps (Ext.with_s t _ (by rfl)) _
          · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
            exact (Ext.refl t).keeps _
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
          exact (Ext.refl t).keeps _
      | _ => exact (hb trivial).elim
end Freshet.Dealing.RealLazy
