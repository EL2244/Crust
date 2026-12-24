import Selection.Proof.Compose.Main
import Selection.Proof.Compose.Budgets
import Selection.Proof.Threshold.Checks
import Selection.Proof.Sdith.GenMean
import Selection.Proof.Sdith.Pre
/-! The bound for the threshold protocol, with the bound on the error of the simulator put in. -/
namespace Selection.Sdith
open Faest Seeds Ratio Repeat Protocol Scheme
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

theorem check_calls (T : Table P) (pk μ σ) : (T.scheme.check pk μ σ).AtMost (Query.otherIn Call.isCipher) P.verifyCalls :=
  AtMost.lift (p := cipherInVer) (fun q => by cases q <;> exact atMost_ask (S := T.scheme.All) _) (verify_calls pk σ)

theorem budgetMet : BudgetMet := by
  intro P hashes n qp hq hs Calls
  have h : ((n + P.verifyCalls : Nat) : Rat) + genCalls hashes ≤ n + P.verifyCalls + 39800 := by
    rw [Rat.natCast_add]; exact Rat.add_le_add_left.2 (genCalls_le P hashes)
  exact ⟨fun A hA => ⟨hq, ⟨_, fun pk => (Single.otherCalls _ sim A pk _ n qp (hA pk).1 (hA pk).2).2 _
      (check_calls ⟨_, pre, rows, encode, sim, 0⟩ pk), h⟩, hs⟩,
    fun A hA => ⟨hq, ⟨_, fun pk => (Single.otherCalls _ compactSim A pk _ n qp (hA pk).1 (hA pk).2).2 _
      (check_calls ⟨_, compactPre, compactRows, compactEncode, compactSim, 0⟩ pk), h⟩, hs⟩⟩

theorem tablesAre : TablesAre := fun _ => rfl

/-! ## The calls of `enc` -/

theorem sum_filter_add {β : Type} (g : β → Nat) {p q r : β → Bool} (h : ∀ x, (p x → r x ∧ ¬q x) ∧ (q x → r x)) (y : List β) :
    ((y.filter p).map g).sum + ((y.filter q).map g).sum ≤ ((y.filter r).map g).sum := by
  induction y with
  | nil => exact Nat.le_refl _
  | cons x y ih => have := h x; simp only [List.filter_cons]; grind

theorem recover_calls (salt) (i : Indices P) (y) {layers : List Nat} (hn : layers.Nodup) (nodes) :
    Costs (recover salt i y layers nodes)
      ((y.filter fun x => layers.any (P.inLayer · (x.1 / 2))).map fun x => 2 * innerBelow P.leaves x.1).sum := by
  induction layers generalizing nodes with
  | nil => trivial
  | cons h lower ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hn
    refine (((atMost_each (fun x => 2 * innerBelow P.leaves x.1) (fun x _ => below_calls salt x.1 x.2) #[]).map _).bind
      fun _ => ih h2 _).mono ?_
    rw [List.map_map]
    refine sum_filter_add (fun x : Nat × K => 2 * innerBelow P.leaves x.1) (fun x => ⟨fun a => ⟨by simp [a], fun b => ?_⟩, ?_⟩) y
    · obtain ⟨h', c, d⟩ := List.any_eq_true.1 b
      exact h1 (inLayer_unique a d ▸ c)
    · simp +contextual

theorem openedNodes_calls (salt) (i : Indices P) (y) : Costs (openedNodes salt i y) (2 * (P.leaves - 1)) := by
  refine ((recover_calls salt i _ ((List.reverse_perm _).nodup_iff.2 List.nodup_range') _).map _).mono ?_
  have h1 := cover_inner P.leaves (fun v => i.leaves.any fun u => u >>> (u.log2 - v.log2) == v) 1
  have h2 := innerBelow_root P.leaves
  have h3 (p) (l : List Nat) (y : List K) : (((l.zip y).filter p).map fun x => 2 * innerBelow P.leaves x.1).sum ≤
      (l.map fun u => 2 * innerBelow P.leaves u).sum := by
    induction l generalizing y with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      cases y with
      | nil => exact Nat.zero_le _
      | cons b y => have := ih y; simp only [List.zip_cons_cons, List.filter_cons]; grind
  exact Nat.le_trans (h3 ..) (Nat.le_trans h1 (by omega))

/-- `enc` runs `sel` at most twice, under any reading `g` of the calls. -/
theorem enc_calls' {T} (hT : T ∈ tables P) {p : Call → Bool} {g : (q : (O P).Q) → Prog (O P) ((O P).R q)}
    (hg : ∀ q, (g q).AtMost (S := O P) p (if Call.isCipher q then 1 else 0)) {row s}
    (h : ((sampleChallenge row).lift g).AtMost (S := O P) p s) (pub a z) :
    ((T.enc pub a row z).lift g).AtMost (S := O P) p (T.encCalls + 2 * s) := by
  have plain (z) : ((encode pub a row z).lift g).AtMost (S := O P) p s := by
    rw [encode, bind_eq, lift_bind]
    exact h.bind (m := 0) fun r => by rcases r with _ | ⟨_, _⟩ <;> trivial
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact (plain z).mono (by omega)
  · show ((compactEncode pub a row z).lift g).AtMost _ _
    rw [compactEncode, bind_eq, lift_bind]
    refine (h.bind (m := 2 * (P.leaves - 1) + s) fun r => ?_).mono (by dsimp only; omega)
    rcases r with _ | ⟨_, i⟩
    · trivial
    · dsimp only; rw [bind_eq, lift_bind]
      exact ((openedNodes_calls _ i z).lift hg).bind fun _ => plain _

/-! ## The bound -/

theorem table_facts {T} (hT : T ∈ tables P) : (∀ f, T.scheme.Unpredictable f T.sim (1 / 2 ^ 384)) ∧
    ∀ hashes qp D q', Spent (P := P) hashes qp D q' →
      mean hashes (fun f => T.scheme.advZk f T.sim qp D) ≤ 9 * q' / 2 ^ 128 + qp / 2 ^ P.level := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨minEntropy P, fun _ _ _ _ h => (idealBound' h).1⟩
  · exact ⟨compactMinEntropy P, fun _ _ _ _ h => (compactIdealBound' h).1⟩

theorem mean_sum (hashes : Prog Sig.empty (Hashes P)) {x a b c d e : Fns P → Rat} {u v w : Rat}
    (h : ∀ o, x o ≤ a o + b o + u + c o + (d o - e o) + v + w) :
    mean hashes x ≤ mean hashes a + mean hashes b + u + mean hashes c + (mean hashes d - mean hashes e) + v + w := by
  have := expect_mono (functions hashes) (f := x) (g := fun o => a o + b o + u + c o + (d o + -1 * e o) + v + w) fun o => by
    have := h o; grind
  simp only [expect_add, expect_mul_left, expect_const, expect_functions] at this
  grind

theorem spent_deployed {T} (hT : T ∈ tables P) [DecidableEq PK] {n t point corrupt keyBits mu digest A qc checks q}
    (h : Meets T n t point corrupt keyBits mu digest A qc checks q) (rule) (H : Hashes P) :
    let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
    Spends H (q.presign + q.sign) (G.S.distinguisher T.sim (G.reduction (G.behind rule (G.ofBox _ A))))
      (qc + T.encCalls * q.sign + P.verifyCalls) := by
  intro G f pk l M hl hM
  obtain ⟨-, -, hmu, hdg, hA, -, hq⟩ := h
  have keep (r k) (h : ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo r) k) := (wrapperCalls G).1 _ A r k h
  have keep' (r : Protocol.Call G → Bool) (k) (hr : ∀ q, r (.fn (.other q)) = false) (h) (pk) := Thr.behind_count rule pk hr (keep r k h pk)
  have bounded : Protocol.Bounded (Query.otherIn Call.isCipher) (G.behind rule (G.ofBox _ A)) { q with fn := qc } := fun pk =>
    ⟨Thr.cost_iff.1 (Thr.Cost.weaken (Thr.behind_cost (sg := 0) (pr := 0) (r₁ := 0) (r₂ := 0) (d := 0) rule pk
        (fun _ => Single.atMost_others (hdg ..)) (Thr.Cost.weaken (Thr.cost_iff.2 (keep _ _ hq pk))
          fun x => by cases x <;> exact Nat.le_refl _)) fun x => by cases x <;> exact Nat.le_refl _),
      keep' _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.1) pk, keep' _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.1) pk,
      keep' _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.2.1) pk,
      keep' _ _ (fun _ => rfl) (fun pk sh => (hA pk sh).2.2.2.2.2) pk⟩
  refine fresh_pinned (distinguisher_pinned (G := G) (e := T.encCalls)
    (Good := fun R => (pin f (G.S.sel R)).AtMost (novel (cipherIn H) f M) 0) novel_cipher (fun _ _ => ⟨_, rfl⟩) hmu (hdg pk)
    (fun _ h => h) (fun R h pub a _ z => enc_calls' hT (s := 0) (fun q => ?_) h pub a z) (check_calls T pk) bounded hl
    fun x hx => pinned_of_log ?_)
  · exact (Single.atMost_query_pure (T := O P) q _).mono (by have := novel_cipher (H := H) (f := f) (M := M) q; grind)
  · obtain ⟨a, h⟩ := logged_sel (H := H) (f := f) x.1
    exact h ▸ hM x hx

theorem collect {x a z g c d v w b N k q s : Rat} (h : x ≤ a + z + g + c + d + v / N + w / N) (hz : z ≤ b + k)
    (hg : g = s) (hq : q = w + v) : x ≤ a + c + d + (b + k + s + q / N) := by subst hg hq; grind

attribute [local irreducible] Scheme.distinguisher Spends BoxBounded mean in
theorem deployedIdeal : DeployedIdeal := by
  intro P T hT _ n t point corrupt keyBits mu digest G A qc checks q h hashes hs rule f A' pr
  have h1 := mean_sum hashes fun o => deployedROM_list G rfl h.1 h.2.1 ⟨7, 128⟩ ⟨rfl, Nat.le_refl 7⟩ rule o f T.sim _
    ((table_facts hT).1 o) A checks q h.2.2.2.2.1
  have h2 := (table_facts hT).2 hashes _ _ (qc + T.encCalls * q.sign + P.verifyCalls + 39800) ⟨h.2.2.2.2.2.1,
    ⟨_, spent_deployed hT h rule, by push_cast; exact Rat.add_le_add_left.2 (genCalls_le P hashes)⟩, hs⟩
  refine collect h1 (by exact_mod_cast h2) ((guess_eq _ rfl _ _).trans ?_) (by push_cast; rfl)
  show (_ * (((q.fn + (0 + 1) * (q.presign + q.sign) : Nat) : Rat) + _)) / _ = _
  push_cast; grind

/-! ## The hypotheses hold together, and the numbers are small -/

theorem coordinatorMeets : CoordinatorMeets := by
  refine ⟨⟨fun _ _ => Classical.propDecidable _⟩, fun P T hT _ h msg => ?_⟩
  intro point G given known plan
  have hi := Sanity.instanceHolds T.scheme pure (fun pk m => pure (h pk m)) 256 rfl (fun _ => trivial) fun _ _ => trivial
  refine ⟨hi.2 .., (hi.1 3 2 [2] (by decide) rfl).1, by decide, fun _ => trivial, fun _ _ => trivial,
    (honestBudgets G plan msg none _ _ []).2.1, by decide, fun pk sh => onBox_count (AtMost.map ?_ _)⟩
  refine (coordinator_calls (G := G) (p := Query.otherIn Call.isCipher) (c := if P.cipher then 2 ^ 33 else 0)
    (e := T.encCalls + 2 * if P.cipher then 2 ^ 33 else 0) (fun _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => AtMost.map (Single.atMost_others (S := T.scheme) (sel_calls _)) _)
    (fun pub a _ R z => Single.atMost_others (S := T.scheme) ?_) plan msg none pk).mono
    (n' := T.encCalls + if P.cipher then 3 * 2 ^ 33 else 0) (by split <;> omega)
  have := enc_calls' hT (g := ask) (fun q => atMost_ask (S := O P) q) (row := R[0])
    (by rw [lift_id]; exact sel_calls _) pub a z
  rwa [lift_id] at this

theorem deployedLevel : DeployedLevel := by
  intro P T hT Q qc checks q h0 h1 h2 h3 h4 h5
  have c {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := by exact_mod_cast h
  have h6 : (q.presign + q.sign) * (q.fn + 2 * (q.presign + q.sign)) ≤ (q.presign + q.sign) * 2 ^ 124 :=
    Nat.mul_le_mul_left _ (by omega)
  have h0 := c h0; have h1 := c h1; have h2 := c h2; have h4 := c h4; have h5 := c h5; have h6 := c h6
  have h7 := c (Nat.zero_le q.presign); have h8 := c (Nat.zero_le q.sign)
  push_cast at h0 h5 h6 h7 h8
  have h9 : ((q.presign : Rat) + q.sign) * (q.fn + 2 * (q.presign + q.sign)) / 2 ^ 384 ≤ (q.presign + q.sign) * (1 / 2 ^ 200) := by
    refine Rat.le_trans (div_le_div_right' (by decide +kernel) h6) ?_
    rw [Rat.div_def, Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (Rat.add_nonneg h7 h8)
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  simp only [Table.terms, Rat.natCast_add]
  generalize ((q.presign : Rat) + q.sign) * _ / 2 ^ 384 = x at h9 ⊢
  clear h6 c
  rcases hT with rfl | rfl <;> cases P <;>
    simp only [Params.verifyCalls, Params.treeCalls, Params.level, Params.leaves, Params.tau, Params.N, Params.kappa] <;>
    push_cast <;> constructor <;> grind

theorem meetsCounts : MeetsCounts := by
  intro P T _ n t point corrupt keyBits mu digest qc checks q h
  have := h.2.2.2.2.2.2 ⟨0, 0⟩ fun _ => none
  have h1 : 1 ≤ qc := this.1
  have h2 : 1 ≤ qc - 1 := (this.2 (0 : Block)).1
  omega

end Selection.Sdith
