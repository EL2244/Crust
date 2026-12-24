import Aggregate.Flat.Proof.Hashed.LiveDigest
import Aggregate.Flat.Proof.Hashed.Named
import Aggregate.Flat.Proof.Hashed.VrLevels
import Aggregate.Flat.Statement.Accepted
open Aggregate.Iop Aggregate.Iop.Fields

/-! # The honest prover for the flat forms at 142 bits -/

set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.Hashed.OnVr
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader Aggregate.Flat
open Aggregate.Iop.Fields (K E2)
open Aggregate.Outer (keyCell)

/-! ## The block of nonces -/

/-- The nonces as one number, and a number as `m` words. -/
def pack : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w, v) :: ns => v + 2 ^ w * pack ns
@[inherit_doc pack]
def block : ℕ → ℕ → List Word
  | 0, _ => []
  | m + 1, V => Fin.ofNat _ V :: block m (V / 2 ^ 64)

theorem length_block : ∀ m V, (block m V).length = m
  | 0, _ => rfl
  | m + 1, _ => congrArg (· + 1) (length_block m _)
theorem digits_block : ∀ m V, V < 2 ^ (64 * m) → Nat.ofDigits (2 ^ 64) ((block m V).map Fin.val) = V
  | 0, V, h => by simp at h; simp [block, h]
  | m + 1, V, h => by
    rw [block, List.map_cons, Nat.ofDigits_cons, digits_block m _ (Nat.div_lt_of_lt_mul (by
      rwa [← pow_add, show 64 + 64 * m = 64 * (m + 1) by ring]))]
    exact Nat.mod_add_div V _
theorem pack_lt : ∀ ns : List (ℕ × ℕ), (∀ p ∈ ns, p.2 < 2 ^ p.1) → pack ns < 2 ^ widths ns
  | [], _ => by simp [pack, widths]
  | (w, v) :: ns, h => by
    have a : v < 2 ^ w := h _ (.head _)
    have b := Nat.mul_le_mul_left (2 ^ w) (pack_lt ns fun p hp => h p (.tail _ hp))
    rw [pack, show widths ((w, v) :: ns) = w + widths ns from rfl, pow_add]
    rw [Nat.mul_succ] at b
    omega
theorem blockOk_pack (b : List Word) : ∀ (ns : List (ℕ × ℕ)) (tk : ℕ), (∀ p ∈ ns, p.2 < 2 ^ p.1) →
    tk + widths ns ≤ 64 * b.length → Nat.ofDigits (2 ^ 64) (b.map Fin.val) / 2 ^ tk = pack ns → BlockOk b tk ns
  | [], _, _, _, _ => trivial
  | (w, v) :: ns, tk, h, hl, e => by
    have a : v < 2 ^ w := h _ (.head _)
    rw [show widths ((w, v) :: ns) = w + widths ns from rfl] at hl
    refine ⟨by omega, by rw [e, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a],
      blockOk_pack b ns _ (fun p hp => h p (.tail _ hp)) (by omega) ?_⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, e, pack, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, Nat.zero_add]

/-! ## The whole prover -/

/-- A row of the first tree: one word for each column in use. -/
def row0 (cols : ℕ) (f : ℕ → ℕ → K) (x : ℕ) : List Word := (List.range cols).map fun t =>
  ⟨(word_bijOn.surjOn (Set.mem_univ (f x t))).choose, (word_bijOn.surjOn (Set.mem_univ (f x t))).choose_spec.1⟩
theorem rowAt_row0 {cols : ℕ} {f : ℕ → ℕ → K} (h : ∀ r t, cols ≤ t → f r t = 0) (x j : ℕ) :
    rowAt cols 0 (row0 cols f x) j = algebraMap K E2 (f x j) := by
  rw [rowAt, if_pos rfl]
  split_ifs with hj
  · rw [row0, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    exact congrArg _ (word_bijOn.surjOn (Set.mem_univ (f x j))).choose_spec.2
  · rw [h x j (not_lt.1 hj)]

section
variable (key : Fin 8 → Word) (front : Prot (E2 × (ℕ → E2))) (ss : List Step) (gs : List ℕ) (mu cols m : ℕ) (lv : Lv)
  (lvs : List Lv) (f : ℕ → ℕ → K) (ks : List ℚ)
/-- The opening on the claim `o` of the rounds before it. -/
def opening (pt hv : Fin 5 → E2 × E2) (o : E2 × (ℕ → E2)) : Prot Unit :=
  Iop.levels Reader.cm (fun p => ∑ y ∈ range (2 ^ mu), eqv mu p y * o.2 y) mu (lv :: lvs) (fun r t => algebraMap K E2 (f r t))
    ⟨o.1, [], [], [], [], pt, hv, pt, 0⟩
/-- The prover hashes the first tree, sends a counter word and the root, and follows the strategy. Its proof opens with
its nonces in `m` words. -/
def runPlan (l : Link) : VPlan (List Word) :=
  treePlan key (treeOf 0) (row0 cols f) (mu - lv.k + lv.rate) fun tab =>
  drawPlan key ((Acc.sent ⟨l, [], []⟩ (wordsFor Decode.word 0)).sent (wordsFor quad (tab (mu - lv.k + lv.rate) 0))) 0
    (Decode.points e2 5) (ks.headD 0) (fun pt => SurvBy ⊤ ks.tail (check (Distinct pt) <| send _ fun hv =>
      front.bind (opening mu lv lvs f pt hv))) fun pt acc =>
  if hh : Distinct pt ∧ ∃ hv, SurvBy ⊤ ks.tail (front.bind (opening mu lv lvs f pt hv)) then
    walkPlan key (fun o => SurvBy ⊤ (ks.tail.drop gs.length) (opening mu lv lvs f pt hh.2.choose o))
      (fun o acc => levelsPlan key (fun p => ∑ y ∈ range (2 ^ mu), eqv mu p y * o.2 y)
        (fun acc => .done (some (block m (pack acc.nonces) ++ acc.body))) 0 mu (lv :: lvs)
        (fun r t => algebraMap K E2 (f r t)) (row0 cols f) tab ⟨o.1, [], [], [], [], pt, hh.2.choose, pt, 0⟩
        (ks.tail.drop gs.length) acc)
      front ss gs (ks.tail.take gs.length) (acc.sent (wordsFor (Decode.points e2 5) hh.2.choose))
  else .done none
end

variable {key : Fin 8 → Word} {front : Prot (E2 × (ℕ → E2))} {ss : List Step} {gs : List ℕ} {mu cols m : ℕ} {lv : Lv}
  {lvs : List Lv} {f : ℕ → ℕ → K} {ks : List ℚ} {l : Link}

theorem run_risk (hf : Follows front ss) (fit : AllFit 1280 102 ss) (hg : gs.length = rounds ss)
    (hl : levelsFit mu (lv :: lvs) = true) (hks : ∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1)
    (h : SurvBy ⊤ ks (Iop.outerCheck 5 Reader.cm ⟨mu, 0, 0, lv :: lvs⟩ front fun r t => algebraMap K E2 (f r t))) :
    (runPlan key front ss gs mu cols m lv lvs f ks l).Risk (riskOf (0 :: (gs ++ levelGrinds mu (lv :: lvs))) ks) := by
  obtain ⟨e, hs⟩ := surv_chal h
  have ht : ∀ δ ∈ ks.tail, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => hks δ (List.mem_of_mem_tail h)
  have hd : ∀ δ ∈ ks.tail.drop gs.length, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => ht δ (List.mem_of_mem_drop h)
  rw [congrArg (riskOf _) e, riskOf]
  refine tree_risk fun tab => draw_risk (by decide) (points_uniform e2 5) (hks _ (e ▸ .head _)).1 hs
    (riskOf_nonneg _ _ fun δ h => (ht δ h).2) fun pt acc hc => ?_
  split
  swap
  · rename_i hn; exact (hn (check_surv hc)).elim
  rename_i hh
  rw [riskOf_append, ← add_zero (riskOf (levelGrinds _ _) _)]
  exact walk_risk (add_nonneg (riskOf_nonneg _ _ fun δ h => (hd δ h).2) le_rfl)
    (fun o acc ho => by exact levels_risk le_rfl (fun _ => by exact ⟨rfl, le_rfl⟩) hl hd ho) hf fit hg
    (fun δ h => ht δ (List.mem_of_mem_take h)) (survBy_bind_inv (hg ▸ follows_rounds hf) hh.2.choose_spec)

theorem run_tidy (hf : Follows front ss) (sh : Shallow mu (lv :: lvs)) (hl : lvs.length < 200)
    (hw : ∀ g ∈ gs ++ levelGrinds mu (lv :: lvs), width g ≤ 64) :
    Tidy key (runPlan key front ss gs mu cols m lv lvs f ks l) l 0 (rounds ss + rounds (levelSteps e2 5 mu (lv :: lvs)) + 1)
      (1 + (4 + (20 + (msgWords ss + msgWords (levelSteps e2 5 mu (lv :: lvs)))))) (2 ^ (mu - lv.k + lv.rate + 1) +
      (1 + (triesAll gs + (triesAll (levelGrinds mu (lv :: lvs)) + treeCalls mu (lv :: lvs))))) := by
  rw [List.forall_mem_append] at hw
  refine tree_tidy sh.1 (by omega) fun tab => Tidy.sent (acc := ⟨l, [], []⟩) (d := Decode.word) (Tidy.sent (d := quad)
    (draw_tidy (gv := 0) (by decide) fun pt acc => ?_))
  split
  · exact Tidy.sent (d := Decode.points e2 5) (walk_tidy (fun o acc => levels_tidy (fun _ _ => tidy_done) sh
      (by simp only [List.length_cons]; omega) hw.2) hf hw.1)
  · exact tidy_done

theorem run_ends {L : KCell → Option Val} {π : List Word} {bits : ℕ} (hf : Follows front ss) (hg : gs.length = rounds ss)
    (ht : ∀ l ∈ lv :: lvs, 0 < l.t) (h2 : lvs ≠ []) (h0 : ∀ r t, cols ≤ t → f r t = 0)
    (hb : bits = (gs.map width).sum + ((levelGrinds mu (lv :: lvs)).map width).sum) (hm : bits ≤ 64 * m)
    (h : (runPlan key front ss gs mu cols m lv lvs f ks l).Reaches L π) :
    (m ≤ π.length ∧ Nat.ofDigits (2 ^ 64) ((π.take m).map Fin.val) < 2 ^ bits) ∧ ∃ t, Yields (fun c => L (keyCell key c))
      (afterKnown front ss gs ⟨mu, 0, 0, lv :: lvs⟩ cols bits) ⟨l, π.take m, 0, π.drop m, fun _ _ => none, fun _ => none⟩ () t := by
  obtain ⟨tab, h, full, agree⟩ := treePlan_reaches h
  obtain ⟨pt, acc₁, -, h1, y1⟩ := draw_reads h
  split at h1
  swap
  · cases h1
  rename_i hh
  obtain ⟨o, acc₂, h2', y2⟩ := walk_reads hf hg h1
  obtain ⟨acc₃, h3, y3⟩ := levels_reads (cols := cols) ht (fun _ => h2) ⟨full, agree, fun x => by simp [row0],
    fun x j _ => rowAt_row0 h0 x j, fun e => (e rfl).elim⟩ h2'
  obtain rfl : block m (pack acc₃.nonces) ++ acc₃.body = π := Option.some.inj h3
  have y := (reads_recv (d := Decode.word) (m := 0) (acc := ⟨l, [], []⟩) ⟨0, rfl⟩).bind (k := fun _ => _) ((reads_recv (quad_onto _)).bind
    (k := fun root => draws 0 (Decode.points e2 5) >>= fun pt => need (Distinct pt) >>= fun _ => recv (Decode.points e2 5) >>= fun hv =>
      walk front ss gs >>= fun o => Reader.levels cols (fun p => ∑ y ∈ range (2 ^ mu), eqv mu p y * o.2 y) 0 mu (lv :: lvs) root
        ⟨o.1, [], [], [], [], pt, hv, pt, 0⟩) (y1.bind ((reads_need hh.1).bind
      ((reads_recv (StreamProof.Keeps.surjective (points_uniform e2 5) _)).bind (y2.bind y3)))))
  obtain ⟨w, ns, e1, e2, e3, small, y⟩ := y
  simp only [List.nil_append] at e1 e2
  replace e3 : widths ns = bits := by rw [e3, hb]; simp [width]
  have lt : pack ns < 2 ^ bits := e3 ▸ pack_lt ns small
  have dg := digits_block m _ (lt.trans_le (Nat.pow_le_pow_right two_pos hm))
  rw [List.take_left' (length_block _ _), List.drop_left' (length_block _ _), e1, e2]
  refine ⟨⟨by simp [length_block], by rwa [dg]⟩, ?_⟩
  obtain ⟨t, y, -, r, k, -⟩ := y ⟨l, block m (pack ns), 0, w, fun _ _ => none, fun _ => none⟩ [] rfl (by simp)
    (blockOk_pack _ ns 0 small (by rw [length_block]; omega) (by simpa using dg))
  simp only [afterKnown, yields_bind] at y ⊢
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, _, _, a4, _, _, a5, _, _, a6, a7⟩ := y
  exact ⟨t, _, _, a1, _, _, a2, _, _, a3, _, _, a4, _, _, a5, _, _, a6, yields_bind.2 ⟨_, _, a7,
    (yields_need (u := ())).2 ⟨⟨by rw [k, hb]; simp [width], r⟩, rfl⟩⟩⟩

/-! ## Numbers -/

/-- A bound on the chance that a search fails, summed over the runs. -/
def caps : List ℕ → List ℚ → ℚ
  | g :: gs, δ :: ks => (if 31 ≤ triesOf g * δ then 1 / 2 ^ 44 else if 16 ≤ triesOf g * δ then 1 / 2 ^ 23 else 1 - δ) + caps gs ks
  | _, _ => 0

theorem pow_cap {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {n a b : ℕ} (h : a ≤ n * δ) (hb : (2 : ℝ) ^ b ≤ 2.718 ^ a) :
    (1 - δ) ^ n ≤ 1 / 2 ^ b := by
  refine (pow_le_exp h0 h1 n).trans ((Real.exp_le_exp.2 (neg_le_neg h)).trans ?_)
  rw [Real.exp_neg, one_div, ← mul_one (a : ℝ), Real.exp_nat_mul]
  exact inv_anti₀ (by positivity) (hb.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))

theorem riskOf_le : ∀ (gs : List ℕ) (ks : List ℚ), (∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1) → riskOf gs ks ≤ caps gs ks
  | g :: gs, δ :: ks, h => by
    have a : (0 : ℝ) ≤ δ := by exact_mod_cast (h δ (.head _)).1
    have b : (δ : ℝ) ≤ 1 := by exact_mod_cast (h δ (.head _)).2
    rw [riskOf, caps, Rat.cast_add]
    refine add_le_add ?_ (riskOf_le gs ks fun x hx => h x (.tail _ hx))
    split_ifs with c d
    · exact (pow_cap (a := 31) (b := 44) a b (by exact_mod_cast c) (by norm_num)).trans_eq (by norm_num)
    · exact (pow_cap (a := 16) (b := 23) a b (by exact_mod_cast d) (by norm_num)).trans_eq (by norm_num)
    · push_cast
      exact pow_le_of_le_one (by linarith) (by linarith) (by unfold triesOf; positivity)
  | [], _, _ => by simp [riskOf, caps]
  | _ :: _, [], _ => by simp [riskOf, caps]

theorem risk_mono {C V O : Type} [Fintype V] [Nonempty V] : ∀ {p : Plan C V O} {a b : ℝ}, p.Risk a → a ≤ b → p.Risk b
  | .done _, _, _, h, e => ⟨h.1, h.2.trans e⟩
  | .ask _ _, _, _, h, e => fun v => risk_mono (h v) e
  | .seek .., _, _, ⟨h0, h1, c, h2, h3, h4⟩, e => ⟨h0, h1, c, h2, h3.trans e, h4⟩

/-- The counts that the prover needs of a suite. -/
def Counts (Z : Suite) : Prop := ∀ x ∈ Z.systems, let y := x.2; let mu := y.1 + 13; let gs := Z.grinds y
  let all := gs ++ levelGrinds mu y.2.2; let ks := honestCheck (2 ^ 128) 5 (kind y) (gs.map odds)
  gs.length = rounds (Z.steps y) ∧ (∀ l ∈ y.2.2, 0 < l.t) ∧ (∀ g ∈ all, width g ≤ 64) ∧
  ((y.2.2.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++ List.replicate (lastVars mu y.2.2) (powG 2)).map width).sum =
    ((levelGrinds mu y.2.2).map width).sum ∧
  msgWords (Z.steps y) + msgWords (levelSteps e2 5 mu y.2.2) ≤ 100000 ∧
  (∀ l ∈ y.2.2.head?, 2 ^ (mu - l.k + l.rate + 1) + (1 + (triesAll gs + (triesAll (levelGrinds mu y.2.2) +
    treeCalls mu y.2.2))) + 3 ≤ 2 ^ 32) ∧ (∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1) ∧ caps (0 :: all) ks ≤ 1 / 2 ^ 35
instance (Z : Suite) : Decidable (Counts Z) := by unfold Counts; infer_instance

theorem plain_counts : Counts plain := by decide +kernel
theorem digest_counts₀ : Counts (withDigest 0) := by decide +kernel
theorem digest_counts (T : Table) : Counts (withDigest T) := by
  unfold Counts
  rw [(digest_twin T 0).1, (digest_twin T 0).2.1, (digest_twin T 0).2.2.1]
  exact digest_counts₀

/-! ## The keyed check -/

/-- Under each key, a plan with fresh cells whose proofs the check `chk` accepts. -/
def Serves (chk : List Word → Calls (Option Tx)) : Prop := ∀ key, ∃ p : VPlan (List Word),
  (∀ used, Clear key used 0 0 → p.Fresh used) ∧ p.Cost (2 ^ 32 - 3) ∧ p.Risk (1 / 2 ^ 35) ∧
    ∀ L π, p.Reaches L π → ∃ t, (chk π).Ends (fun c => L (keyCell key c)) (some t)

theorem run_serves {Z : Suite} {R c : ℕ} (hZ : Z.Numbers R c) (hC : Counts Z) {b : Cls} {y} (hy : Z.systems.lookup b.val = some y)
    {fr : ℕ × ℕ × List Lv → Prot (E2 × (ℕ → E2))} (hf : Follows (fr y) (Z.steps y)) {s : ℕ} {known : List Word}
    (hk : known.length ≤ 100000) (h0 : ∀ r t, (s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0)
    (h : SurvBy (fun _ => True) (honestCheck (2 ^ 128) 5 (kind y) ((Z.grinds y).map odds))
      (Iop.outerCheck 5 Reader.cm (kind y) (fr y) fun r t => algebraMap K E2 (f r t))) : Serves (Z.run b fr s known) := fun key => by
  have hm := Flat.mem_of_lookup hy
  obtain ⟨⟨-, fit, ro, -⟩, ⟨lf, two, three, -⟩, -⟩ := hZ.2 _ hm
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hC _ hm
  obtain ⟨n, r, _ | ⟨lv, lvs⟩⟩ := y
  · cases two
  replace fit := fit_of _ fit
  have hR := hZ.1
  simp only [checkSteps, allFit_append, rounds_append, rounds, kind, List.length_cons] at fit ro two three
  have td := run_tidy (key := key) (cols := (s + 2 ^ (n - 6) - 1) / 2 ^ (n - 6)) (f := f) (l := ⟨b, none, 0, 0, known⟩)
    (m := (((Z.grinds (n, r, lv :: lvs)).map width).sum + ((levelGrinds (n + 13) (lv :: lvs)).map width).sum + 63) / 64)
    (ks := honestCheck (2 ^ 128) 5 (kind (n, r, lv :: lvs)) ((Z.grinds (n, r, lv :: lvs)).map odds))
    hf (fit_levels e2 _ _ lf).1 (by omega) c3 (show 0 + _ < _ by dsimp only at ro ⊢; omega) (by dsimp only at c5 ⊢; unfold Nw; omega)
  refine ⟨_, td.1, cost_mono td.2 (Nat.le_sub_of_add_le (c6 lv rfl)), risk_mono (run_risk hf fit.1.2 c1 lf c7 h)
    ((riskOf_le _ _ c7).trans (((Rat.cast_le (K := ℝ)).2 c8).trans_eq (by norm_num))), fun L π hr => ?_⟩
  obtain ⟨a, t, ht⟩ := run_ends hf c1 c2 (by rintro rfl; cases two; contradiction) h0 rfl (by dsimp only; omega) hr
  refine ⟨t, ?_⟩
  simp only [Suite.run, hy, Option.elim_some, List.append_assoc, List.map_append (l₁ := Z.grinds _), List.sum_append] at c4 ⊢
  rw [c4, if_pos a]
  exact Calls.ends_bind.2 ⟨_, ht, rfl⟩

theorem ends_keyed {O C : Type} (φ : Cell Srt → C) (q : O → Prop) {D : C → Option Val} {o : O} : ∀ {p : Calls O},
    p.Ends (fun c => D (φ c)) o →
      Outer.Ends D ((q <$> Outer.prog p).via fun c => Common.call (R := fun _ => Val) (φ c)) (q o)
  | .ret _, h => congrArg q h
  | .call _ _, ⟨u, hu, h⟩ => ⟨u, hu, ends_keyed φ q h⟩

theorem completes {Stmt W : Type} (rel : Stmt → W → Prop) (list) (b : Stmt → Cls) (nm : Stmt → Val → Words Nw)
    (chk : Stmt → List Word → Val → Calls (Option Tx)) (ext) (names) (x : Stmt) (h : ∀ id, Serves fun π => chk x π id) :
    Completes ((⟨W, List Word, rel, list, fun x _ id => .round (b x) 0 0 (nm x id),
      fun x π id => (· ≠ none) <$> Outer.prog (chk x π id), ext⟩ : Outer.Check Srt Stmt).named names cv).system x
      (2 ^ 32) (1 / 2 ^ 35) := by
  choose p h1 h2 h3 h4 using h
  refine completes_named (T := Srt) (n := 2 ^ 32 - 1) _ names cv ?_
  refine completes_of_plan _ x (.ask (none, .keys (list x)) fun id => .ask (none, .round (b x) 0 0 (nm x id)) fun w =>
    p id (cv w)) _ _ ⟨id, fun u => ⟨by simp, fun w => h1 _ _ _ fun c hc => by simp at hc⟩⟩ (fun u w => h3 _ _)
    ⟨by norm_num, fun u => ⟨by norm_num, fun w => h2 _ _⟩⟩
    (fun π u w => noDraw_via (h := fun c => Common.call _) (fun _ v => (trivial : True)) (noDraw_map _ (noDraw_prog _)))
    fun D π ⟨u, hu, w, hw, hr⟩ => ⟨u, hu, w, hw, ?_⟩
  obtain ⟨t, ht⟩ := h4 _ _ _ _ hr
  rw [← eq_true (Option.some_ne_none t)]
  exact ends_keyed _ (· ≠ none) ht

end Aggregate.Hashed.OnVr

namespace Aggregate.Flat
open Aggregate.Hashed Aggregate.Hashed.OnVr Aggregate.Reader Finset

theorem Proof.accepted : Accepted := fun x sig hx hs => by
  obtain ⟨y, hy, l, hl, -⟩ := complete.2 x sig hx hs
  obtain ⟨_, f, -, -, h0, h⟩ := flatRuns x hx ⟨sig, hs⟩ y hy l hl
  refine completes _ _ _ _ verify _ _ x fun id => ?_
  simp only [verify, if_pos hx]
  have h1 := hx.1
  have h2 := count_le hx
  exact run_serves plain_numbers plain_counts hy (shaped _ (pub_ok hx hy).1).2.2.2.1
    (by rw [known_eq, List.length_append, rest_length, List.length_ofFn]; omega) h0 h

theorem digest_serves {T} {x : Shown} (hx : x.Sized) (hi : Set.InjOn (fun i => addr (x.key i)) x.signers)
    (hc : x.ct.length = digestWords x.rounded) {y} (hy : (withDigest T).systems.lookup x.byte.val = some y)
    {f : ℕ → ℕ → K}
    (h0 : ∀ r t, (x.slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0)
    (h : SurvBy (fun _ => True) (honestCheck (2 ^ 128) 5 (kind y) (((withDigest T).grinds y).map odds))
      (Iop.outerCheck 5 Reader.cm (kind y) (x.data T y).front fun r t => algebraMap K E2 (f r t))) (id) :
    Serves fun π => x.verify T π id := by
  simp only [Shown.verify, if_pos (And.intro hx (And.intro hi hc))]
  have h1 := hx.1
  have h2 := count_le hx
  have w : digestWords x.rounded ≤ 5248 := by unfold digestWords; split_ifs <;> omega
  exact run_serves (digest_numbers T) (digest_counts T) hy (fr := fun y => (x.data T y).front)
    (digest_follows ringOwes (digest_ok hx hy).1)
    (by rw [Shown.known, known_eq, List.length_append, List.length_append, rest_length, List.length_ofFn]; omega) h0 h

theorem Proof.digestAccepted : DigestAccepted := ⟨digestRuns.1, fun T x sig z hx hs hz => ⟨(digestRuns.2 T x sig z hx hs hz).1,
    fun ct e hi => by
  obtain ⟨y, hy, l, hl, -⟩ := (digestComplete.2 T x sig z hx hs hz).2 ct e
  obtain ⟨_, f, -, -, h0, h⟩ := (digestRuns.2 T x sig z hx hs hz).2 ct e y hy l hl
  exact completes _ _ _ _ (fun (y : Table × Shown) π id => y.2.verify y.1 π id) _ (·.2.hashes) (T, ⟨x, ct⟩)
    (digest_serves (x := ⟨x, ct⟩) hx hi e.1 hy h0 h)⟩⟩

end Aggregate.Flat
