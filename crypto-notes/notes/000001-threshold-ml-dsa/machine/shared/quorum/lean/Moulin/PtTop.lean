import Moulin.PtEnd
import Moulin.ATop
import Model.PH.ShutR
/-! From refinement to the statement on parts. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}

/-- The last calls of the game, and what counts in the model. -/
noncomputable def lastP (code : Entry → Lang.Proc) (W : Num → Com) (s : List Try × World Lang.Store) : Orc Bool :=
  (tries (codeMachine code) s.2 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.1.take 128)).map fun l => decide (s.2.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
    ¬ s.2.NoGood W ∧ ((s.1.take 128).map (·.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2)
noncomputable def payP (U : Setup) (r : (Played × RWorld K) × BK) : Rat :=
  ind (decide (Borne U r.1.2 ∧ ¬ RPart U r.1.2 r.1.1.1)) + ind (decide (Coll r.2.1.ro))
theorem one_of {a b c : Bool} (h : a = true ∨ b = true ∨ c = true) : 1 ≤ ind a + ind b + ind c := by
  have := ind_nonneg a; have := ind_nonneg b; have := ind_nonneg c
  rcases h with rfl | rfl | rfl <;> simp only [ind_true] <;> grind
theorem lastP_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (o : List Try) :
    (under Ω (onto (askE E pad) (lastP code W (o, w)))).E ind ≤
      (under Ω ((playR codec L (setup W hW) E ((replay2 (lastOf (setup W hW) (o, s)).1).map (·, (lastOf (setup W hW) (o, s)).2)) t b).bind
        fun a => (clash (pairsOf a)).map (a, ·))).E fun r => payP (setup W hW) r.1 + ind r.2 := by
  have tk : (o.take 128).take 128 = o.take 128 := by rw [List.take_take, Nat.min_self]
  unfold lastP lastOf
  dsimp only
  generalize o.take 128 = o at tk ⊢
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((triesP_gives _ code o).map _)) ind))
    (ind_le_of (E_nonneg _ fun _ => Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) fun c => ?_)
  obtain ⟨nb, nd, r, ns, p, c⟩ := (c.resolve_left (by rw [h.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ => by
    obtain ⟨_, _, m2⟩ := List.mem_filterMap.1 m
    obtain ⟨_, m3, rfl⟩ := Option.map_eq_some_iff.1 m2
    exact heard_ne hR hE hp h m3 z
  obtain ⟨es, t', b', g, e, lg, ne, -, k⟩ := replay_gives (L := L) h (o.map Try.call) (by rw [List.map_map]; exact nd) (.refl b) h.good
    fun _ _ _ _ => rfl
  have sh := gives_all (SR.Ft.all_fst _ (SR.Ft.all_fst _ (replay_all _) _) _) g
  dsimp only at sh
  rw [under_bind, replay2]
  refine Rat.le_trans ?_ (le_of_eq' ((gives_under (st_play_map (st_play_map g _) _) _).trans (gives_under ((clash_gives Ω _).map _) _)).symm)
  refine one_of (Classical.byContradiction fun n₀ => ?_)
  have n : ¬ (Borne (setup W hW) t' ∧ ¬ RPart (setup W hW) t' (((o.map Try.call).filterMap (replyOf (setup W hW) s)).zip es)) ∧ ¬ Coll b'.1.ro ∧
      ¬ ∃ v ∈ (o.take 128).filterMap (pairOf s t'), SameHead v (Ω (.h v.1)).y (Ω (.h v.2)).y :=
    ⟨fun z => n₀ (.inl (decide_eq_true z)), fun z => n₀ (.inr (.inl (decide_eq_true z))), fun z => n₀ (.inr (.inr (decide_eq_true z)))⟩
  rw [tk] at n
  have hb : Borne (setup W hW) t' := borne_of_log (borne h (fun ⟨_, _, _, _, q1, q2, q⟩ => n.2.1 ⟨_, _, _, _, e.ro _ _ q1, e.ro _ _ q2, q⟩) nb) lg
  have f := Classical.byContradiction fun z => n.1 ⟨hb, z⟩
  have ln := congrArg List.length sh
  rw [List.length_map, List.length_map] at ln
  have al : ∀ j, j = 1 ∨ j = 2 → Parts W (o.filterMap (triedP (oracleOf Ω E pad) code w)) r ns p j := fun j hj =>
    parts_fit (es := es) h.good f (by
      rw [show (fun x : (Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec => x.1.1) = (·.1) ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (Nat.le_of_eq ln.symm), ← sh]; exact ne)
      (fun y m e1 e2 h2 z hz a ha l => by
        obtain ⟨x, m1, m2⟩ := List.mem_filterMap.1 m
        refine part_tried (b' := b') hR hE hp h m2 (fun c Q P z1 z2 z3 => ?_) (fun v z1 z2 => n.2.2 ⟨v, List.mem_filterMap.2 ⟨x, m1, z1⟩, z2⟩) hj e1 e2 h2 hz ha l
        obtain ⟨k1, k2⟩ := k _ (List.mem_map_of_mem m1) c Q P z1 z2 z3
        exact ⟨⟨List.mem_append_left _ k1, zip_mem (f := (·.1)) (g := (·.1)) sh ne (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem m1, z1⟩) k1 rfl⟩, k2⟩) r ns
  exact c.elim (· (al 1 (.inl rfl))) (· (al 2 (.inr rfl)))

noncomputable def gamePt (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) : PP Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (lastP code W r)
noncomputable def redP (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup)
    (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (pad : Orc.Pad) : RAdv K Played := fun E =>
  ((A.via (red code room W U E pad) .init).map (lastOf U)).bind fun a => (replay2 a.1).map (·, a.2)
theorem triesP_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gamePt code W E pad A) ind ≤ runP ((playR codec L (setup W hW) E (redP code room W (setup W hW) A pad E) {} ({}, {})).bind
      fun a => (clash (pairsOf a)).map (a, ·)) fun r => payP (setup W hW) r.1 + ind r.2 := by
  refine runP_le _ _ _ _ fun Ω => ?_
  rw [redP, map_bind', playR_bind, bind_bind, gamePt, under_bind, under_bind]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  dsimp only
  exact lastP_le hR hE hp h o
theorem pay_eq (U : Setup) (B : RAdv K Played) : runP (playR codec L U E (B E) {} ({}, {})) (payP U) =
    runP ((rprog U L.cap L.n false (Borne U) B (rpart U) E).via (boxP codec L.k L.r) ({}, {})) fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  unfold rprog playR runP
  rw [via_bind, E_run_bind]
  refine E_congr _ fun r => ?_
  unfold payP rpart
  split
  · next c => rw [show decide (Borne U r.1.1.2 ∧ _) = _ from decide_eq_decide.2 (and_iff_right c)]; exact (E_pure _ _).symm
  · next c => rw [decide_eq_false fun z : Borne U r.1.1.2 ∧ _ => c z.1]; exact (E_pure _ _).symm
theorem to_tries (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (q n : Nat)
    (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    (((A.via (step (codeMachine code) W) (start _)).bind (lastP code W)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      fac (q + C * n + (C + 2) * 128) * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePt code W E pad A) ind) +
        1 / 2 ^ 278 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind (lastP code W)) (q + C * n + (C + 2) * 128) :=
    (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind fun r => budget_map
      ((triesP_budget _ _ hK _).mono (Nat.mul_le_mul_left _ (List.length_take_le ..))) _
  unfold Dist.Pr
  refine env_pt _ hT ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP gamePt
  exact Blk.coins_le hW E pad A (lastP code W) _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
theorem add_three {x a b c d e : Rat} (h : x ≤ a + b + c) (h1 : b ≤ d) (h2 : c ≤ e) : x ≤ a + (d + e) := by grind
attribute [local irreducible] rprog in
theorem to_modelP (hR : Refines code room Rep) (hW : ∀ d, (W d).Fit) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (L : Lim) {qH qR qM qA : Nat}
    (b : RWithin (fun E => (advP code room W (setup W hW) A E).bind fun a => (replay2 a.1).map (·, a.2)) qH qR qM qA) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePt code W E pad A) ind) ≤
      rplay (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advP code room W (setup W hW) A E).bind fun a => (replay2 a.1).map (·, a.2))
        (rpart (setup W hW)) (boxSys K codec L.k L.r) +
        (((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 + ((qH + 2 ^ 12 * qM + 256 : Nat) : Rat) ^ 2 / 2 ^ 512) := by
  have nn : ∀ a k : Nat, 0 ≤ (a : Rat) ^ 2 / 2 ^ k := fun a k => div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))
  generalize hc : ((qR + 2 ^ 15 * qM : Nat) : Rat) ^ 2 / 2 ^ 512 + ((qH + 2 ^ 12 * qM + 256 : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ Rat.add_nonneg (nn ..) (nn ..)
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gamePt code W E pad A) ind ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (redP code room W (setup W hW) A pad) (rpart (setup W hW)) E).out
        (boxSys K codec L.k L.r)).E ind + c := fun E pad hE hp => by
    have s := (Orc.goodPads_supp hp).1
    have f := ((hopFair K codec (setup W hW) L.cap L.n false (Borne (setup W hW)) _ (redP code room W (setup W hW) A pad) (rpart (setup W hW))
      (fun _ _ _ => trivial)).2 E _ _ _ ((b E).2.1 pad s) ((b E).2.2.1 pad s) ((b E).2.2.2 pad s)).2.2.1
    rw [← unbox, ← hc]
    refine add_three (Rat.le_trans (triesP_le (hW := hW) hR hE hp A h1 h2 h3 h4) (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_right.2
      (Rat.le_trans (clash_fst _ pairsOf (payP _) fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
        (le_of_eq' ((pay_eq _ _).trans (E_add ..))))))) (coll_le codec L.k L.r _ _ f)
      (clash_le L _ E (redP code room W (setup W hW) A pad E) ((b E).1 pad s) ((b E).2.2.1 pad s) pairsOf pairs_ok)
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gamePt code W E pad A) ind) ≤
      ((rprog (setup W hW) L.cap L.n false (Borne (setup W hW)) (fun E => (advP code room W (setup W hW) A E).bind fun a => (replay2 a.1).map (·, a.2))
        (rpart (setup W hW)) E).out (boxSys K codec L.k L.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold rprog redP advP Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)

theorem advP_budget {U : Setup} {A} {c : RCmd K → Nat} {n m : Nat} (h : ∀ a b x y z, c (.phase a b x y z) = m)
    (b : Budget c (.coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map id : RC _) n) :
    Budget c ((advP code room W U A E).bind fun a => (replay2 a.1).map (·, a.2)) (n + m * 128) := fun pad hp => by
  have k := (b pad hp).bind (m := m * 128) fun r => budget_map (budget_map ((replay_budget h (lastOf U r).1).mono (Nat.mul_le_mul_left _
    (Nat.le_trans (List.length_filterMap_le ..) (by rw [List.length_map]; exact List.length_take_le ..)))) ((lastOf U r).1.zip ·)) (·, (lastOf U r).2)
  dsimp only at k ⊢
  rw [map_bind'] at k ⊢
  exact k
theorem finalP {s F X a b r r' k l c e e' D : Rat} (h1 : s ≤ F * X + a) (h2 : F * X ≤ 21 / 20 * X) (h3 : 0 ≤ a) (h4 : X ≤ r' + (k + l) + (c + e))
    (h5 : r + l + c + (a + b) ≤ D) (h6 : r' ≤ r) (h7 : 0 ≤ b) (h8 : e ≤ e') : s ≤ 21 / 20 * (k + D + e') := by grind
theorem sq_div_le {a b : Nat} (h : a ≤ b) : (a : Rat) ^ 2 / 2 ^ 512 ≤ (b : Rat) ^ 2 / 2 ^ 512 := by
  rw [Rat.div_def, Rat.div_def, ← Rat.natCast_pow, ← Rat.natCast_pow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.pow_le_pow_left h 2)) (by decide +kernel)
theorem parted_of (hR : Refines code room Rep) : Parted code (reduceP code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4
  obtain ⟨δ, G⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b : ∀ m, n ≤ m → RWithin (fun E => (advP code room W (setup W hW) A E).bind fun a => (replay2 a.1).map (·, a.2)) (q + 2 ^ 31 * n)
      (q + 2 ^ 31 * n) (2 * (n + 128)) m := fun m hm E =>
    have b := adv_budget code room W (setup W hW) _ hR.cost A id q n h0 h1 E
    ⟨advP_budget (m := 0) (fun _ _ _ _ _ => rfl) b.1, advP_budget (m := 0) (fun _ _ _ _ _ => rfl) b.2.1,
      (advP_budget (m := 1) (fun _ _ _ _ _ => rfl) b.2.2.1).mono (by omega), (advP_budget (m := 0) (fun _ _ _ _ _ => rfl) b.2.2.2).mono hm⟩
  have s1 := add_left_le (to_store (hops2 K) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (by dsimp only; omega) G _
    (rpart (setup W hW)) (fun _ _ _ => trivial) (b (n + 128) (by omega)))
    (part_ref _ _ _ _ _ _ (by dsimp only; omega) _ _ fun _ _ _ z => decide_eq_false (· z))
  have s3 := kemCalls K codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ false (Borne (setup W hW)) _ _ (rpart (setup W hW))
    _ _ _ _ (fun _ _ _ => trivial) (b n (Nat.le_refl n))
  simp only [reduceP, e]
  refine ⟨?_, (budget_two s3.1 s3.2.1).mono (by omega)⟩
  have t1 := to_tries hW _ hR.cost_le A q n h0 h1
  have t2 := to_modelP hR hW A ⟨n, k, r, g⟩ (b n (Nat.le_refl n)) h1 h2 h3 h4
  have t3 := small_le (SK.γ_nonneg G) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * (n + 128))) (a := q + 2 ^ 33 * (n + 129)) (x := 0) (n := n + 128)
    (c := k * r) (by omega) (by omega) (by omega)
  have x0 : 0 ≤ envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePt code W E pad A) ind :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have t5 := Rat.mul_le_mul_of_nonneg_right (factor_le (m := q + 2 ^ 31 * n + (2 ^ 31 + 2) * 128) (by omega)) x0
  simp only [rsucc, storeLoss, if_true, roLoss, kemGap, Lim.cap] at s1 t2
  simp only [advKem, Lim.cap]
  generalize delta γ _ (n + 128) (k * r) = D at *
  generalize fac (q + 2 ^ 31 * n + (2 ^ 31 + 2) * 128) = F at *
  generalize (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePt code W E pad A) ind) = X at *
  unfold lastP at t1
  exact finalP t1 t5 (by decide +kernel) (Rat.le_trans t2 (Rat.add_le_add_right.2 s1)) t3
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_add_right ..)) (by decide +kernel)) (by decide +kernel) (sq_div_le (by omega))
end Threshold.Moulin
