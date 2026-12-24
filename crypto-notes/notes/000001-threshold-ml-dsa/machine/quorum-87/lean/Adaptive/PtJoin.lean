import Adaptive.AlTop
import Moulin.PtTop
/-! From refinement to the statement on parts, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AS Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {Z : Size} {W : Num → Com}

noncomputable def clsA : BQA K → Nat | .q x => x.isCls | _ => 0
theorem cls_up {α : Type} {T : BP K α} {n : Nat} (h : Budget BQ.isCls T n) : Budget clsA (AX.up T) n := by
  induction T generalizing n with
  | ret x => rw [AX.up]; trivial
  | coin d k ih => rw [AX.up]; exact fun b hb => ih b (h b hb)
  | ask q k ih => rw [AX.up]; exact ⟨h.1, fun a => by cases a <;> first | exact budget_fail _ _ | exact ih _ (h.2 _)⟩
attribute [local irreducible] rctrl in
theorem cls_ctrlA (cap np) (z : ZA K) (q : RCmdA K) :
    Budget clsA (rctrlA cap E np false z q) (RCmdA.cost RCmd.isHash 0 q + 2 ^ 12 * RCmdA.cost RCmd.isMsg 1 q) := by
  unfold rctrlA
  dsimp only
  repeat' split
  all_goals first | trivial | exact budget_map (cls_up (cls_ctrl ..)) _ |
    exact ⟨Nat.zero_le _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem cls_boxA (nk cm) (s : BK) (q : BQA K) : (boxPA codec nk cm s q).Budget isC (clsA q) := by
  cases q with
  | q x => exact budget_map (cls_box codec nk cm s x) _
  | adv c => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | corruption p => unfold boxPA; exact cls_key fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
noncomputable def pairsA (r : (Played × ZA K) × BK) := pairsOf ((r.1.1, inFam (muted r.1.2.U r.1.2.s)), r.2)
theorem clash_leA (B : RCA Played) (z : ZA K) {qH qM : Nat} (h1 : B.Budget (RCmdA.cost RCmd.isHash 0) qH) (h2 : B.Budget (RCmdA.cost RCmd.isMsg 1) qM) :
    runP ((playA Z E B z ({}, {})).bind fun a => (clash (pairsA a)).map (a, ·)) (fun r => ind r.2) ≤
      ((qH + 2 ^ 12 * qM + 256 : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b : (playA Z E B z ({}, {})).Budget isC (qH + 2 ^ 12 * qM) :=
    Budget.via (cls_boxA Z.k Z.r) (Budget.via (cls_ctrlA Z.cap Z.n) (h1.add (h2.scale _)) _) _
  generalize playA Z E B z ({}, {}) = T at b ⊢
  refine Rat.le_trans ?_ (meet_le (T.bind fun a => (clash (pairsA a)).map (a, ·)) _ (b.bind fun a =>
    budget_map ((clash_budget _).mono (Nat.mul_le_mul_left 2 (pairs_ok _).1)) _))
  unfold runP
  rw [E_run_bind, E_run_bind]
  refine E_mono _ fun r => ?_
  rw [E_run_map, E_run_map]
  refine clash_meet _ (fun x m => ?_) false _ nofun
  obtain ⟨j, u, v, a1, a2, a3, rfl⟩ := (pairs_ok _).2 x m
  exact ⟨cls_part a1 a2, cls_part a1 a3⟩
noncomputable def payA (r : (Played × ZA K) × BK) : Rat :=
  ind (decide (BorneA r.1.2.U r.1.2.s ∧ ¬ RPart r.1.2.U (muted r.1.2.U r.1.2.s) r.1.1.1)) + ind (decide (Coll r.2.1.ro))
theorem payA_eq (B : RCA Played) (z b) : runP (playA Z E B z b) payA =
    runP (endA Z E BorneA rpartA B z b) fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  unfold endA runP
  rw [E_run_bind]
  refine E_congr _ fun r => ?_
  unfold payA rpartA rpart
  split
  · next c => rw [show decide (BorneA _ r.1.1.2.s ∧ _) = _ from decide_eq_decide.2 (and_iff_right c)]; exact (E_pure _ _).symm
  · next c => rw [decide_eq_false fun z : BorneA _ r.1.1.2.s ∧ _ => c z.1]; exact (E_pure _ _).symm
noncomputable def finP (code : Entry → Lang.Proc) (o : List Try) (s : State Lang.Store Unit) : Orc Bool :=
  (tries (codeMachine code) s.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.stand (·.1) o)).map fun l => decide (unparted s ((s.stand (·.1) o).map (·.1)) l)
noncomputable def thenP (o : List Try) (x : Shade) : RCA Played :=
  (upA (replay2 (x.replies ((x.stand (·.1) o).map Try.call)))).map (·, x.stand (·.1) o, x.s)
theorem finP_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w x h0 z b gs fs u v}
    (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (o : List Try) : (under Ω (onto (askE E pad) (finP code o (x.W, w, ())))).E ind ≤
      (under Ω ((playA Z E (thenP o x) z b).bind fun a => (clash (pairsA a)).map (a, ·))).E fun r => payA r.1 + ind r.2 := by
  have st : ∀ y ∈ State.stand (x.W, w, ()) (·.1) o, w.procs[y.1]?.any (Honest x.W ·.who) := fun y m => (List.mem_filter.1 m).2
  have tk := List.take_of_length_le (stand_len (x.W, w, ()) (·.1) o)
  unfold finP thenP
  rw [h.stand ()]
  generalize State.stand _ _ o = o at tk st ⊢
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((triesP_gives _ code o).map _)) ind))
    (ind_le_of (E_nonneg _ fun _ => Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) fun c => ?_)
  obtain ⟨nb, nd, r, ns, p, c⟩ := (c.resolve_left (by show ¬ w.flag = true; rw [h.rel.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ => by
    obtain ⟨_, _, m2⟩ := List.mem_filterMap.1 m
    obtain ⟨_, m3, rfl⟩ := Option.map_eq_some_iff.1 m2
    exact heard_ne hR hE hp h.rel m3 z
  obtain ⟨es, t', b', g, bn, ne, sh, k⟩ := h.replayed (Z := Z) (o.map Try.call) (by rw [List.map_map]; exact nd)
    (List.forall_mem_map.2 st)
  have g2 : Gives Ω (playA Z E (upA (replay2 (x.replies (o.map Try.call)))) z b) (((x.replies (o.map Try.call)).zip es, moved z t' []), b') :=
    upA_then g rfl
  rw [under_bind]
  refine Rat.le_trans ?_ (le_of_eq' ((gives_under (playA_map g2 _) _).trans (gives_under ((clash_gives Ω _).map _) _)).symm)
  refine one_of (Classical.byContradiction fun n₀ => ?_)
  have n : ¬ (BorneA z.U t' ∧ ¬ RPart z.U (muted z.U t') ((x.replies (o.map Try.call)).zip es)) ∧ ¬ Coll b'.1.ro ∧
      ¬ ∃ v ∈ (o.take 128).filterMap (pairOf x.s (inFam (muted z.U t'))), SameHead v (Ω (.h v.1)).y (Ω (.h v.2)).y :=
    ⟨fun z => n₀ (.inl (decide_eq_true z)), fun z => n₀ (.inr (.inl (decide_eq_true z))), fun z => n₀ (.inr (.inr (decide_eq_true z)))⟩
  rw [tk] at n
  have f := h.part_up (Classical.byContradiction fun z => n.1 ⟨bn n.2.1 nb, z⟩)
  rw [Shade.replies, setupOf_eq h0] at f sh
  have ln := congrArg List.length sh
  rw [List.length_map, List.length_map] at ln
  have al : ∀ j, j = 1 ∨ j = 2 → Parts x.W (o.filterMap (triedP (oracleOf Ω E pad) code w)) r ns p j := fun j hj =>
    h.parts_down (parts_fit (es := es) h.rel.good f (by
      rw [show (fun x : (Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec => x.1.1) = (·.1) ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (Nat.le_of_eq ln.symm), ← sh]; exact ne)
      (fun y m e1 e2 h2 z hz a ha l => by
        obtain ⟨q, m1, m2⟩ := List.mem_filterMap.1 m
        refine part_tried (b' := b') hR hE hp h.rel m2 (fun c Q P z1 z2 z3 => ?_) (fun v z1 z2 => n.2.2 ⟨v, List.mem_filterMap.2 ⟨q, m1, z1⟩, z2⟩)
          hj e1 e2 h2 hz ha l
        obtain ⟨k1, k2⟩ := k _ (List.mem_map_of_mem m1) c Q P z1 z2 z3
        exact ⟨⟨List.mem_append_left _ k1, zip_mem (f := (·.1)) (g := (·.1)) sh ne (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem m1, z1⟩) k1 rfl⟩, k2⟩)
      r ns)
  exact c.elim (· (al 1 (.inl rfl))) (· (al 2 (.inr rfl)))
theorem all_ge (Z : Size) : Z.q + 2 ^ 32 * (Z.n + 128) + 2 ^ 15 * (2 * (Z.n + 128)) ≤ Z.all 128 ∧
    Z.q + 2 ^ 32 * (Z.n + 128) + 2 ^ 12 * (2 * (Z.n + 128)) + 256 ≤ Z.all 128 := by
  unfold Size.all
  generalize Z.n + 128 = m
  omega
variable (code room W) in
noncomputable def padP (A : AdvA (Cmd XQ) (List Try)) (pad : Orc.Pad) : RAdvA K Played := fun E =>
  (A.via (redA code room E pad) { W := W, W0 := W }).bind fun r => thenP r.1 r.2
variable {A : AdvA (Cmd XQ) (List Try)} {ν : Nat} {γ : Rat} (hR : Refines code room Rep) (h : Within some W A Z ν γ)
include hR h
theorem padP_holds (pad) : Z.Holds 128 (padP code room W A pad) := fun E => by
  have b := padA_within (room := room) hR.cost W A h.2.2.2.2.1 h.2.2.2.2.2.1 pad E
  have k : ∀ r : List Try × Shade, _ := fun r => replies_within r.2 (l := (r.2.stand (·.1) r.1).map Try.call) (by rw [List.length_map]; exact stand_len ..) E
  have m : ∀ {c n} (r : List Try × Shade), Budget c (upA (replay (r.2.replies ((r.2.stand (·.1) r.1).map Try.call)))) n → Budget c (thenP r.1 r.2) n :=
    fun r a => budget_map (by rw [replay2, Prog.map, upA_bind]; exact a.bind (m := 0) fun _ => trivial) _
  exact ⟨(b.1.bind fun r => m r (k r).1).mono (by omega), (b.2.1.bind fun r => m r (k r).2.1).mono (by omega),
    (b.2.2.1.bind fun r => m r (k r).2.2.1).mono (by omega), (b.2.2.2.bind fun r => m r (k r).2.2.2).mono (by omega)⟩
attribute [local irreducible] rprogA finP thenP payA pairsA clash in
theorem to_parts (hB : Blind Rep) (hN : StmtCountA K) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (finP code)) ind) ≤
      typed W Z (advPt code room W A) rpartA (boxRA K) + (((Z.q + 2 ^ 32 * (Z.n + 128) + 2 ^ 15 * (2 * (Z.n + 128)) : Nat) : Rat) ^ 2 / 2 ^ 512 +
        (Z.all 128 : Rat) ^ 2 / 2 ^ 512) := by
  have nn : ∀ a k : Nat, 0 ≤ (a : Rat) ^ 2 / 2 ^ k := fun a k => div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))
  generalize hc : ((Z.q + 2 ^ 32 * (Z.n + 128) + 2 ^ 15 * (2 * (Z.n + 128)) : Nat) : Rat) ^ 2 / 2 ^ 512 + (Z.all 128 : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ Rat.add_nonneg (nn ..) (nn ..)
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (finP code)) ind ≤
      ((rprogA (setupOf W) Z.cap Z.n false BorneA (padP code room W A pad) rpartA E).out (boxRA K codec Z.k Z.r)).E ind + c := fun E pad hE hp => by
    have b := padP_holds hR h pad E
    obtain ⟨hW, -, -, -, -, h1, h2, h3, h4, h5⟩ := h
    have s : runP (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (finP code)) ind ≤
        runP ((playA Z E (padP code room W A pad E) { U := setupOf W } ({}, {})).bind fun a => (clash (pairsA a)).map (a, ·))
          fun r => payA r.1 + ind r.2 := runP_le _ _ _ _ fun Ω => by
      rw [padP, playA_bind, bind_bind, gamePA, under_bind, under_bind, setupOf_eq fun d => (hW d).1]
      refine sim_runA hR hE hp hB beside_true _ _ 0 (fun o w t x h0 z b gs fs u v r _ _ _ _ => ?_) A _ () _ _ _ _ _ _ _ _
        (relA_init fun d => (hW d).1) trivial _ _ _ _ _ h1 h2 h3 h4 h5 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
        (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
      dsimp only
      exact finP_le hR hE hp r o
    rw [← unboxA, ← hc]
    exact add_three (Rat.le_trans s (Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_right.2
      (Rat.le_trans (clash_fst _ pairsA payA fun _ => by unfold payA; exact Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
        (le_of_eq' ((payA_eq ..).trans (by rw [← endA_eq]; exact E_add ..)))))))
      (coll_leA codec Z.k Z.r _ _ (hN _ Z.cap Z.n false BorneA _ _ rpartA E _ _ (fun _ _ _ _ => trivial) b.2.1 b.2.2.1).2.1)
      (Rat.le_trans (clash_leA _ _ b.1 b.2.2.1) (sq_div_le (all_ge Z).2))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (finP code)) ind) ≤
      ((rprogA (setupOf W) Z.cap Z.n false BorneA (fun E => .coin Orc.padLaw fun pad => padP code room W A pad E) rpartA E).out
        (boxRA K codec Z.k Z.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold rprogA Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  rw [show advPt code room W A = fun E => .coin Orc.padLaw fun pad => padP code room W A pad E by unfold padP thenP; rfl, typed, rplayA]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
omit hR h
theorem arP1 {x t a e c : Rat} (h : x ≤ 21 / 20 * (t + (a + e)) + c) : x ≤ 21 / 20 * (t + e + a) + c + ((0 : Nat) : Rat) / 2 ^ 528 := by
  have : ((0 : Nat) : Rat) / 2 ^ 528 = 0 := by decide +kernel
  grind
theorem arP2 {a b k e : Rat} (h : a ≤ b + k) : a + e ≤ b + e + k := by grind
theorem Adaptive.partedA_of (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) (hS : StmtStoreA K) (hP : StmtPart K) :
    PartedA code (Adaptive.reduceP code room) := fun W A Z ν γ h => by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) (2 ^ 31) := fun e s x =>
    let ⟨_, h1, h2⟩ := hR.cost_le e; (Lang.events_budget _ _ h2).mono h1
  have hq := h.2.2.1; have hn := h.2.2.2.1
  have f := hP codec _ Z.cap Z.n Z.k Z.r ν (by omega) (setsOf h.1) _ (advLate code room W A fun _ _ o x =>
    .ret (x.replies ((x.stand (·.1) o).map Try.call), x.stand (·.1) o, x.s)) rpartA fun _ _ _ _ z => decide_eq_false (· z)
  simp only [advLate_bind, upC_eq, checks_eq] at f
  have J : Z.Holds 128 (advPt code room W A) := fun E => have b := fun pad => padP_holds hR h pad E
    ⟨fun p _ => (b p).1, fun p _ => (b p).2.1, fun p _ => (b p).2.2.1, fun p _ => (b p).2.2.2⟩
  rw [stepA_eq]
  exact below_gen hS h.2.1 J (arJ (arP1 (Rat.le_trans (to_ptA _ code W () A (fun d => (h.1 d).1) (finP code)
    ((late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h.2.2.2.2.1 h.2.2.2.2.2.1 _).bind (m := (2 ^ 31 + 2) * 128) fun r => budget_map
      ((triesP_budget _ _ hK _).mono (Nat.mul_le_mul_left _ (stand_len ..))) _)) (Rat.add_le_add_right.2 (times_le (by omega) (to_parts hR h hB hN)))))
    (by decide +kernel) (byteLoss_le (all_ge Z).1 (Nat.zero_le _)))
    (fun δ G => arP2 ((hS codec (setupOf W) Z.cap ⟨Z.n, Z.k, Z.r⟩ false _ _ _ _ _ _ J).1 δ γ rpartA G (by dsimp only; omega) fun _ _ _ _ => trivial))
    (Rat.add_le_add_right.2 f)
end Threshold.Moulin
