import Moulin.UEnd
import Moulin.UCoins
import Moulin.JTop
import Model.TheoremK
/-! From refinement to sound reports. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.SKC Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

/-- The adversary in the model, and the adversary against ML-KEM. -/
noncomputable def advS (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup)
    (A : Prog (Cmd XQ) Threshold.Ans Unit) : RAdv K Unit := fun E => (advR code room W U (A.map fun _ => ([], [], [])) E).map fun _ => ()
noncomputable def reduceS (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
    (A : Prog (Cmd XQ) Threshold.Ans Unit) (n k r g : Nat) : KemAdv :=
  kemProg codec (rprog (setupOf W) (Lim.cap ⟨n, k, r, g⟩) n false (Borne (setupOf W)) (advS code room W (setupOf W) A) (rbroken (setupOf W)))

theorem sim_note (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {α : Type}
    (f : α × World Lang.Store × List (Past Lang.Store) → Rat) (f' : ((α × Shadow) × RWorld K) × BK → Rat)
    (hf : ∀ a w l s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → Extra code W Ω s.keys t l ∧ Fix W w l →
      f (a, w, l) ≤ f' (((a, s), t), b))
    (A : Prog (Cmd XQ) Threshold.Ans α) : ∀ w l s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u →
    Extra code W Ω s.keys t l ∧ Fix W w l → ∀ n k r g, A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    u.n + n ≤ L.n → u.k + k ≤ L.k → u.r + r ≤ L.r → u.g + g ≤ L.g →
    (under Ω (A.via (withNote (stepP code W E pad)) (w, l))).E f ≤
      (under Ω (playR codec L (setup W hW) E (A.via (red code room W (setup W hW) E pad) s) t b)).E f' := by
  induction A with
  | ret a =>
    intro w l s t b gs fs u h x _ _ _ _ _ _ _ _ _ _ _ _
    exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hf a w l s t b gs fs u h x) (le_of_eq' (under_ret Ω (((a, s), t), b) f').symm))
  | ask c F ih =>
    intro w l s t b gs fs u h x n k r g h1 h2 h3 h4 l1 l2 l3 l4
    have a1 := h1.1; have a2 := h2.1; have a3 := h3.1; have a4 := h4.1
    have hu : (u.add c).le L := by simp only [Lim.add, Lim.le]; omega
    obtain ⟨a, w', s', t', b', gs', fs', g1, g2, h'⟩ := follows (L := L) hR hE hp h c hu
    simp only [via, withNote]
    rw [playR_bind, under_bind, under_bind, gives_under (g1.map _), gives_under g2]
    exact ih a w' _ s' t' b' gs' fs' _ h' ⟨extra_step hR hE hp h x.1 c hu g1 g2, fix_step h x.2 c g1⟩ _ _ _ _ (h1.2 a) (h2.2 a) (h3.2 a) (h4.2 a)
      (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega)
  | coin d F ih =>
    intro w l s t b gs fs u h x n k r g h1 h2 h3 h4 l1 l2 l3 l4
    simp only [via, playR]
    rw [under_coin, under_coin]
    exact E_mono_supp fun y hy => ih y w l s t b gs fs u h x n k r g (h1 y hy) (h2 y hy) (h3 y hy) (h4 y hy) l1 l2 l3 l4

attribute [local irreducible] Fips.matA Fips.expandA Gives in
theorem end_note (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w l s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (x : Extra code W Ω s.keys t l ∧ Fix W w l) :
    (under Ω (onto (askE E pad) (lost W (codeMachine code) (w, l)))).E ind ≤
      ind (decide (Borne (setup W hW) t ∧ ¬ (RConsistent (setup W hW) E t ∧ AllStored (setup W hW) t))) + ind (decide (Coll b.1.ro)) := by
  have g : Gives (oracleOf Ω E pad) (w.files.mapM fun z => Fips.matA ((keyIn z).take 32)) (fs.map fun z => E.xa z.2.key.ρ) := by
    rw [h.files.1, List.mapM_map]
    refine gives_mapM _ fun z m => ?_
    show Gives _ (Fips.matA ((keyIn (z.1, filePub W (party z.1) z.2, _)).take 32)) _
    rw [key_filePub _ (h.files.2 z m).2, List.take_append_of_le_length (by rw [(Orc.pk_facts _).1]; decide), (Orc.pk_facts _).2.1]
    exact gives_of_tr (f := Orc.answer id E pad) (fun z => (route z).2 (Ω (route z).1)) (Orc.tr_matA _ hE hp _)
  simp only [lost, h.flag, Bool.false_eq_true, if_false]
  rw [gives_under (gives_onto (gives_askE Ω E pad) (g.map _)), h.files.1, List.zip_map']
  have n1 := ind_nonneg (decide (Borne (setup W hW) t ∧ ¬ (RConsistent (setup W hW) E t ∧ AllStored (setup W hW) t)))
  have n2 := ind_nonneg (decide (Coll b.1.ro))
  by_cases c : ¬ w.NoGood W ∧ ¬ Sound (codeMachine code) W w (fs.map (entry W E)) l
  · refine Rat.le_trans (test_ind id _).2 ?_
    by_cases k : Coll b.1.ro
    · rw [decide_eq_true k] at n2 ⊢; simp only [ind, if_true] at *; grind
    · rw [decide_eq_true ⟨borne h k c.1, fun z => c.2 (sound_of h x.1 x.2 z.1 z.2)⟩] at n1 ⊢; simp only [ind, if_true] at *; grind
  · exact Rat.le_trans (le_of_eq' (congrArg ind (decide_eq_false c))) (Rat.add_nonneg n1 n2)

noncomputable def modelS (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Adv XQ) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => ((A.via (red code room W U E pad) .init).map fun r => forgery r.1 r.2).map fun _ => ()) (rbroken U) E
theorem modelS_eq (U : Setup) (A : Adv XQ) : (modelS code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E ((A.via (red code room W U E pad) .init).bind fun _ => .ret ()) {} ({}, {})).bind
      fun r => (if Borne U r.1.2 then rbroken U E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold modelS rprog playR
  dsimp only
  rw [map_map', Prog.map, via_bind]
theorem note_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Adv XQ) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameL code W E pad A) ind ≤ runP ((modelS code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [modelS_eq, gameL, under_bind, under_bind, playR_bind, under_bind]
  simp only [playR_ret, under_ret]
  refine sim_note (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w l s t b gs fs u h x => ?_) A (start _) [] .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, nofun⟩ L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
  refine Rat.le_trans (end_note hE hp h x) (le_of_eq' ?_)
  dsimp only
  split
  · next c =>
    rw [show decide (Borne (setup W hW) t ∧ _) = _ from decide_eq_decide.2 (and_iff_right c)]
    exact (under_ret Ω (_, b) fun r : Bool × BK => ind r.1 + ind (decide (Coll r.2.1.ro))).symm
  · next c =>
    rw [decide_eq_false fun z : Borne (setup W hW) t ∧ _ => c z.1]
    exact (under_ret Ω (false, b) fun r : Bool × BK => ind r.1 + ind (decide (Coll r.2.1.ro))).symm
theorem gameL_map {α β : Type} (A : Prog (Cmd XQ) Threshold.Ans α) (f : α → β) : gameL code W E pad (A.map f) = gameL code W E pad A := by
  unfold gameL Prog.map
  rw [via_bind, bind_bind]; rfl

attribute [local irreducible] rprog in
theorem to_modelS (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans Unit) (L : Lim) {q : Nat}
    (h0 : A.Budget Cmd.isXof q) (h1 : A.Budget Cmd.isCall L.n) (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r)
    (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameL code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (advS code room W (setup W hW) A) (rbroken (setup W hW))
        (boxSys K codec L.k L.r) + ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((q + 2 ^ 31 * L.n + 2 ^ 15 * (2 * L.n) : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gameL code W E pad A) ind ≤
      ((modelS code room W (setup W hW) L (A.map fun _ => ([], [], [])) E pad).out (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have b := advR_budget code room W (setup W hW) _ hR.cost (A.map fun _ => ([], [], [])) q L.n (budget_map h0 _) (budget_map h1 _) E
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _
      (fun E => (((A.map fun _ => ([], [], [])).via (red code room W (setup W hW) E pad) .init).map fun r => forgery r.1 r.2).map fun _ => ())
      (rbroken (setup W hW)) (fun _ _ _ => trivial)).2 E _ _ _ (budget_map (b.2.1 pad (Orc.goodPads_supp hp).1) _) (budget_map (b.2.2.1 pad (Orc.goodPads_supp hp).1) _)
      (budget_map (b.2.2.2 pad (Orc.goodPads_supp hp).1) _)).2.2.1
    rw [← gameL_map A fun _ => (([], [], []) : Forgery)]
    refine Rat.le_trans (note_le (hW := hW) hR hE hp _ (budget_map h1 _) (budget_map h2 _) (budget_map h3 _) (budget_map h4 _)) ?_
    rw [← unbox, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2 (coll_le codec L.k L.r _ _ f))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gameL code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (advS code room W (setup W hW) A) (rbroken (setup W hW)) E).out
        (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold modelS rprog advS advR Dist.Pr
    simp only [out, via, Prog.map, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem sure_of (hR : Refines code room Rep) : Sure code (reduceS code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : RWithin (advS code room W (setup W hW) A) (q + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n := fun E =>
    have b := advR_budget code room W (setup W hW) _ hR.cost (A.map fun _ => ([], [], [])) q n (budget_map h0 _) (budget_map h1 _) E
    ⟨budget_map b.1 _, budget_map b.2.1 _, budget_map b.2.2.1 _, budget_map b.2.2.2 _⟩
  have s1 := (consistent_sealed K).1 .line true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ δ γ G _ _ _ _ (by dsimp only; omega)
    false _ trivial b
  have s2 := consLoss_le (Lim.cap ⟨n, k, r, g⟩) (qR := q + 2 ^ 31 * n) (qM := 2 * n) (by omega)
  have s3 := (sealed62 K).2.2.2 codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ (rbroken (setup W hW))
    _ _ _ _ (fun _ _ _ => trivial) b
  simp only [reduceS, e]
  refine ⟨?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_note code W hW _ hR.cost_le A q n h0 h1
  have t2 := to_modelS hR hW A ⟨n, k, r, g⟩ h0 h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (a := q + 2 ^ 33 * (n + 1)) (x := 0) (n := n)
    (c := k * r) (by omega) (by omega) (by omega)
  have t4 := factor_le (m := q + 2 ^ 31 * n + 256 * n) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameL code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right t4 x0
  have s4 := Rat.le_trans s1 (Rat.add_le_add_right.2 s2)
  simp only [rsucc, storeLoss, if_true, roLoss, Prem.holds, kemGap, Lim.cap] at s4 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ n (k * r) = D at *
  generalize (1 + 1 / 2 ^ 125 : Rat) ^ (q + 2 ^ 31 * n + 256 * n) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameL code W E pad A) ind) = X at *
  refine final (a := 1 / 2 ^ 279) (b := ((0 : Nat) : Rat) / 2 ^ 400) (r := n * (1 / 2 ^ 249)) (Rat.le_trans t1 (le_of_eq' (by simp [Rat.div_def, Rat.zero_mul, Rat.add_zero]))) t5
    (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 (Rat.le_trans s4 (le_of_eq' ?_)))) t3
  rw [Rat.add_comm ((n : Rat) * _), Rat.div_def (g : Rat), Rat.div_def 1 (2 ^ 146), Rat.one_mul]
end Threshold.Moulin
