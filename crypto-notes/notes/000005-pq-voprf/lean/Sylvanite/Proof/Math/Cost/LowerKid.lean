import Sylvanite.Proof.Math.Cost.LowerPlain
/-! The two-level key id in the game on a published key. -/
open PMF
namespace Sylvanite.Cost
open Suite Seeding Bridge _root_.Sylvanite.Comp Privacy
variable {S : Suite} {Z : Seeding S} {α : Type}

theorem both_close_from (c : Z.C α) {T : ℕ} (hc : (c.subst Z.lowerK).Cost Z.wK T) {L : S.Logs}
    (hL : ∀ pk π, L.1.get (.kid pk π) = none) :
    Close (2 * Z.kidErr T) (outZ (c.subst Z.lowerK) (L, []))
      (((c.sim Z.both ([], [])).run S.rom L).map fun o => o.1.1) := by
  have h := (close_until_bad (h₁ := compose Z.both S.rom)
    (h₂ := fun q u => (Z.lowerK q).run Z.ideal u) (fun u => Bad u.1.2)
    (fun q u hb => run_inv _ (fun u => Bad u.1.2)
      (fun q u hb o ho => hb.mono (ideal_le q u o ho)) _ u hb)
    (fun q u _ => step_both q u) c (([], []), L)).map Prod.fst
  rw [← run_subst] at h
  rw [two_mul, run_sim, PMF.map_comp]
  refine Close.trans ?_ (h.symm.mono (bad_le hc _))
  have h := run_until_bad (h := Z.rom) (h' := Z.ideal) Rel (fun _ => False) (fun u => Bad u.1.2)
    (by simp) (fun q u hb o ho => hb.mono (ideal_le q u o ho))
    (fun q s u h _ hb => (step q s u h hb).mono (fun _ _ => .inr) le_rfl) (c.subst Z.lowerK)
    (s := (L, [])) (t := (([], []), L))
    ⟨rfl, by simp, fun q hq => by cases q <;> first | exact hq.elim | exact hL _ _, by simp,
      by simp [Pre], by simp, by simp [hL]⟩
  refine (h.close_bad_right (bad := fun o => Bad o.2.1.2) fun a b hab => ?_).mono
    (by simpa using bad_le hc _)
  rcases hab with f | f | f
  exacts [f.elim, .inl f, .inr f.1]

variable (X : S.OwnExt) (G : S.SymQ → S.P.F)

abbrev StT (S : Suite) := (S.H.Tag → ℕ) × S.Cache × S.cl.L
abbrev StT.init (S : Suite) : StT S := (fun _ => 0, fun _ _ => none, [])

noncomputable def oracleG (k : S.Pub) (q : S.OQ) (s : StT S) : S.M (S.OR q × StT S) :=
  (X.oracle k q s).at G

open Classical in
noncomputable def finalG (k : S.Pub) (o : S.Forgery × StT S) : S.M Bool :=
  if S.OneMore o.2.1 o.1 then allC (o.1.2.map fun io => (S.checkM k.kid o.1.1 io.1 io.2).at G)
  else .pure false

theorem play_at (A : S.OmuAdv) (k : S.Pub) : (X.play A k).at G =
    (A k.pk k.π).sim (oracleG X G k) (StT.init S) >>= finalG G k := by
  simp only [OwnExt.play, OwnM.at, subst_bind, subst_sim]
  congr 1; funext o
  simp only [finalG]
  split_ifs
  · rw [subst_allC, List.map_map]; rfl
  · rfl

theorem msAt_hon (c : S.M α) : (OwnM.hon c).at G = c := by
  rw [OwnM.hon, OwnM.at, subst_subst]; exact subst_ask_id c

theorem msAt_sym (c : S.Sym α) (w : S.Q → ℕ) : ((OwnM.sym c).at G).Cost w 0 := by
  rw [OwnM.sym, OwnM.at, subst_subst]
  exact Cost.subst (w := fun _ => 0) (fun _ => .pure _ _) (Cost.zero c)

theorem msAt_bind {β} (c : S.OwnM α) (f : α → S.OwnM β) :
    OwnM.at (c >>= f) G = c.at G >>= fun a => (f a).at G := subst_bind ..

theorem quiet_checkM (kid tag x o) : ((S.checkM kid tag x o).at G).Cost wKid 0 := by
  simp only [checkM, msAt_bind, msAt_hon]
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  · simp only [msAt_bind, msAt_hon]
    refine .bind0 (quiet_hash _ rfl) fun r => .bind0 (msAt_sym G _ _) fun F => ?_
    split_ifs
    · exact .pure _ _
    · rw [msAt_hon]; exact (quiet_hash _ rfl).map _
  · exact .pure _ _

theorem quiet_eval (k Λ seen tag req) : ((X.eval k Λ seen tag req).at G).Cost wKid 0 := by
  simp only [OwnExt.eval, msAt_bind, msAt_hon]
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  · simp only [msAt_bind, msAt_hon]
    refine .bind0 ((quiet_cl _).mono_weight wKid_le) fun b => ?_
    split_ifs
    · exact .pure _ _
    · simp only [msAt_bind, msAt_hon]
      refine .bind0 ((quiet_cl _).mono_weight wKid_le) fun w => .bind0 (msAt_sym G _ _) fun c =>
        .bind0 ?_ fun _ => .pure _ _
      unfold respondSym
      dsimp only
      split_ifs
      exacts [.pure _ _, .bind0 (quiet_hash _ rfl) fun _ => .pure _ _]
  · exact .pure _ _

theorem quiet_oracleG (k) {q : S.OQ} (h : ∀ q', q ≠ .hash q') (s) :
    (oracleG X G k q s).Cost wKid 0 := by
  cases q with
  | hash q => exact absurd rfl (h q)
  | eval => rw [oracleG, OwnExt.oracle, OwnM.at, subst_map]; exact (quiet_eval ..).map _
  | check => rw [oracleG, OwnExt.oracle, OwnM.at, subst_map]; exact (quiet_checkM ..).map _

theorem quiet_finalG (k o) : (finalG G k o).Cost wKid 0 := by
  unfold finalG
  split_ifs
  · generalize o.1.2 = l
    induction l with
    | nil => exact .pure _ _
    | cons c l ih => exact .bind0 (quiet_checkM ..) fun _ => .bind0 ih fun _ => .pure _ _
  · exact .pure _ _

theorem oracleG_hash (k) (q : S.Q) (s : StT S) : oracleG X G k (.hash q) s =
    (fun r => (r, s.1, s.2.1, X.note q r ++ s.2.2)) <$> ask q := by
  rw [oracleG, OwnExt.oracle, OwnM.at, subst_map]; rfl

noncomputable def oracleC (k : S.Pub) : ∀ q : S.OQ ⊕ Z.XQ, StT S →
    Z.C (SumR S.OR Z.XR q × StT S)
  | .inl (.hash q), s => (fun r => (r, s.1, s.2.1, X.note q r ++ s.2.2)) <$> Seeding.direct (.inl q)
  | .inl q, s => liftL (oracleG X G k q s)
  | .inr x, s => (·, s) <$> Seeding.direct (.inr x)

noncomputable def gameK (A : Z.OmuAdv) (M : S.P.MatA) (pk : PubKey S.H) (π : S.pk.Proof) :
    Z.C Bool :=
  liftL (hash (.kid pk π)) >>= fun kid =>
    (A pk π).sim (oracleC X G ⟨pk, π, kid, M⟩) (StT.init S) >>= fun o =>
      liftL (finalG G ⟨pk, π, kid, M⟩ o)

theorem sim_viaO_kid (k) {c : S.M α} (h : c.Cost (fun q => 1 - wKid q) 0) (s : StT S) :
    (c.subst viaO).sim (oracleG X G k) s = (·, s) <$> c := by
  rw [sim_subst]
  refine h.sim_quiet (fun q s e => ?_) s
  rw [viaO]; erw [sim_ask]; rw [oracleG_hash]
  rcases q with q | q
  · rfl
  · cases e

theorem play_both (A : Z.OmuAdv) (k : S.Pub) (t : Z.Tab) (n) :
    ((A k.pk k.π).sim (oracleC X G k) n).sim Z.both t = (fun o => ((o.1.1, o.2), o.1.2)) <$>
      ((A k.pk k.π).sim omuSim t).sim (oracleG X G k) n := by
  rw [sim_sim, sim_sim]
  erw [sim_map_state (τ := Z.Tab × StT S) Prod.swap (h' := fun q s =>
    (fun o => (o.1.1, o.1.2, o.2)) <$> (omuSim q s.1).sim (oracleG X G k) s.2) _ _ (t, n)]
  · simp
  rintro q ⟨t, n⟩
  rcases q with q | x
  · cases q with
    | hash q =>
      simp only [oracleC, omuSim, sim_map, Seeding.direct]; erw [sim_ask]
      by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
      · simp only [both, Seeding.raise, raiseB_of hq, subst_map, subst_ask, sim_map, viaO]
        erw [sim_ask]; simp [oracleG_hash]
      · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq
        rfl
    | eval | check =>
      simp only [oracleC, omuSim, sim_map, sim_liftL]
      erw [sim_ask, hon_quiet (quiet_oracleG X G k (by simp) _)]
      simp
  · have : (raiseX x t).Cost (fun q => 1 - wKid q) 0 := by
      cases x with
      | kid0 d d' =>
        simp only [raiseX]; split
        exacts [(quiet_hash _ rfl).map _, qb_own _ _]
      | _ => exact qb_own _ _
    simp only [oracleC, omuSim, sim_viaO_kid X G k this, sim_map, Seeding.direct]
    erw [sim_ask]; simp [both, Seeding.raise]

theorem gameK_both (A : Z.OmuAdv) (M pk π) (L : S.Logs) :
    (((gameK X G A M pk π).sim Z.both ([], [])).run S.rom L).map (fun o => o.1.1) =
      outS (serveT X (Z.typedOmu A) M G pk π) L := by
  simp only [gameK, serveT, outS, play_at, typedOmu, sim_bind, sim_liftL, run_bind, PMF.map_bind,
    sim_viaO_kid X G _ (qb_reg ..), run_map, run_reg, PMF.bind_map, PMF.bind_bind, sim_map,
    Function.comp_def, hon_quiet (quiet_finalG G _ _), PMF.map_comp]
  rw [Suite.hash]; erw [sim_ask]
  simp only [Seeding.hon, run_bind, run_map, run_reg, PMF.bind_map, PMF.bind_bind,
    Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext o; congr 1; funext t
  erw [play_both X G A ⟨pk, π, o.1, M⟩]
  simp only [run_map, PMF.bind_map, Function.comp_def]

theorem cost_gameK {A : Z.OmuAdv} {qH : ℕ} {pk π} (h : (A pk π).Cost wH qH) (M) :
    ((gameK X G A M pk π).subst Z.lowerK).Cost Z.wK (qH + 3) := by
  simp only [gameK, subst_bind, subst_liftL, subst_sim]
  refine .bind' (m := qH) (cost_lift (Cost.ask (w := wKid) (.inl (.kid pk π)))) (fun kid => ?_)
    (by simp [wKid]; omega)
  refine .bind' (m := 0) (Cost.sim (fun q n => ?_) h _)
    (fun o => cost_lift (quiet_finalG G _ _)) le_rfl
  rcases q with q | x
  · cases q with
    | hash q => exact ((Cost.ask _).map _).mono (Nat.zero_le _)
    | eval | check =>
      simp only [oracleC, subst_liftL]; exact cost_lift (quiet_oracleG X G _ (by simp) _)
  · exact ((Cost.ask _).map _).mono (by cases x <;> simp [wK, wX, wH])

theorem gameK_close {A : Z.OmuAdv} {qH : ℕ} {pk π} (h : (A pk π).Cost wH qH) (M) {L : S.Logs}
    (hL : ∀ pk π, L.1.get (.kid pk π) = none) :
    Close (2 * Z.kidErr (qH + 3)) (outZ ((gameK X G A M pk π).subst Z.lowerK) (L, []))
      (outS (serveT X (Z.typedOmu A) M G pk π) L) :=
  gameK_both X G A M pk π L ▸ both_close_from _ (cost_gameK X G h M) hL

end Sylvanite.Cost
