import Gyre.Engine.Proof.SchemeLog
/-! # The bound at each fixed hash -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset Function
open scoped ENNReal
variable {p : Setup} (E : Rho → Mat) (H : Bytes → Out)

def watcher (A : Forger p E) : Watcher p := (fun f => (f.msg, f.sig)) <$> relayed E H A
theorem toOnline_eq (g N : ℕ) (A : Forger p E) : toOnline E H g N A = onlineW H E g N (watcher E H A) := by
  funext pk
  rw [onlineW_eq]
  simp only [coreW_via, watcher, serve_map, aside_map, Functor.map_map]
  rfl
theorem move_kind (i : Party p) (n s x) : isHashW (move E i n s x) = false := by
  unfold move
  split
  · split <;> rfl
  · rfl
  · rename_i M
    rcases M i with _ | k
    · rfl
    · rw [Option.bind_some]; split <;> rfl
  all_goals first | rfl | skip
  rename_i mv h _ _ _
  split
  · cases mv <;> first | rfl | exact (h _ rfl).elim
  · rfl
theorem guard_kind (x : Option (Move p)) : isHashW (guard x) = false ∧ drivesW (guard x) = false := by
  unfold guard; split <;> exact ⟨rfl, rfl⟩
theorem watcher_calls {A : Forger p E} {qG a : ℕ} (h : Bounded E A qG a) :
    (watcher E H A).Calls isHashW qG ∧ (watcher E H A).Calls drivesW a := by
  constructor
  · refine Prog.Calls.map (Prog.Calls.map ?_)
    rw [← one_mul qG]
    refine Prog.Calls.serve (fun x g => ?_) (h _).1 _
    rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · trivial
    · exact (Prog.Calls.call_one _).map
    · exact .ite (Prog.Calls.map (Prog.Calls.bind_le (a := 0) (b := 0) (.call_zero rfl 0) (fun s => Prog.Calls.bind_le (a := 0) (b := 0)
        (.call_zero (move_kind E ..) 0) (fun _ => .pure _ 0) le_rfl) (Nat.zero_le _))) trivial
    · trivial
    · exact .ite (Prog.Calls.map (.call_zero (guard_kind x).1 _)) trivial
  · refine Prog.Calls.map (Prog.Calls.map ?_)
    rw [← one_mul a]
    refine Prog.Calls.serve (fun x g => ?_) (h _).2 _
    rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · trivial
    · exact Prog.Calls.map (.call_zero rfl _)
    · exact .ite (Prog.Calls.map (Prog.Calls.bind_le (a := 0) (b := 1) (.call_zero rfl 0) (fun s => Prog.Calls.bind_le (a := 1) (b := 0)
        (.call_one _) (fun _ => .pure _ 0) le_rfl) le_rfl)) trivial
    · trivial
    · exact .ite (Prog.Calls.map (.call_zero (guard_kind x).2 _)) trivial

def ValidKey (pk : PK) (m : Bytes) (σ : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 pk m σ) = 1
theorem ground_accepts (pk : PK) (m : Bytes) (σ : Sig) (T : TabG p) :
    lawWith (ground H) (accepts (fun y => call (R := Oracle.Ans p) (.inl y)) 55 pk m σ) T = .pure (ValidKey H pk m σ, T) := by
  obtain ⟨P, a, b⟩ : ∃ P : Prop, accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 pk m σ = pure P ∧
      fixed H (accepts (call (R := fun _ : Bytes => Out)) 55 pk m σ) = .pure P := ⟨_, rfl, rfl⟩
  have e := via_accepts' (hash := call (R := fun _ : Bytes => Out)) (g := fun y => call (R := Oracle.Ans p) (.inl y)) 55 pk m σ
  simp only [via_call] at e
  rw [← e, ground_up, b, PMF.pure_map, ValidKey, Env.Pr, a, Env.law_pure]
  congr 2
  by_cases h : P
  · simp [eq_true h]
  · simp [eq_false h, PMF.pure_apply]
abbrev first (p : Setup) (E : Rho → Mat) : Kept p E := (⟨(), p.C.toList.map .corrupt⟩, fun _ _ => none)
/-- The law of the forgery, the log and the state, on the coins `ω`. -/
def runs (A : Forger p E) (ω : Coins p) := lawWith (tableHost Ask.law)
  (((A ((), fun i => if i ∈ p.C then some (fun _ => none) else none)).serve (relay E H) (first p E)).serve
    (watch E H plainHook ω) (start, ())) fun _ => none
theorem runs_logged (hp : p.Ok) (A : Forger p E) (ω : Coins p) : ∀ r ∈ (runs E H A ω).support, Logged' H E ω r.1.1.2 r.1.2.1 := by
  intro r hr
  rw [runs, serve_serve_pair, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  refine lawWith_serve_inv (Inv := fun (u : Kept p E × State p × Unit) _ => Logged' H E ω u.1 u.2.1) (fun x u t hu r hr => ?_) _
    ⟨.refl, fun i => (by simp [Log.Corrupt]), fun _ _ _ _ ⟨_, _, a⟩ => (by simp at a), fun _ _ _ a => (by cases a),
      fun _ _ _ ⟨_, _, _, a, _⟩ => (by simp at a), fun _ _ _ _ _ _ _ a => (by cases a)⟩ r hr
  rw [lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  exact lawWith_leaves (relay_logged hp ω x u.1 u.2.1 hu) t r hr
theorem game_law (A : Forger p E) (P : Forgery (types p) → Config (scheme p E) → Prop) (win : Goal (scheme p E) (Forgery (types p)))
    (hw : ∀ f g T, lawWith (ground H) (win f g) T = .pure (P f g, T)) :
    chanceAt H ((model p E).game p.C win A) = (mean (unif (Coins p)) fun ω => mean (runs E H A ω) fun r =>
      Common.ind (P r.1.1.1 (config E ω r.1.1.2 r.1.2.1 r.2))).toReal := by
  rw [chanceAt_eq]
  congr 1
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, bind_map_left]
  rw [lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun ω _ => ?_
  rw [lawWith_seq, mean_bind]
  refine (congrArg (mean · _) (serve_law H E ω _ (first p E) start fun _ => none)).trans ?_
  rw [mean_map]
  exact mean_congr _ fun r _ => by rw [hw, mean_pure]
/-- A win in the common game, as a proposition. -/
def Wins (f : Forgery (types p)) (w : Log (scheme p E)) : Prop :=
  (ValidKey H f.origin.key f.msg f.sig ∧ (model p E).Protects w (strictAt 2) f.origin) ∧ (model p E).New w w.Approved false 2 f
theorem wins_law (f : Forgery (types p)) (g : Config (scheme p E)) (T : TabG p) :
    lawWith (ground H) ((model p E).unapproved 2 f g) T = .pure (Wins E H f g.log, T) := by
  simp only [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  rw [lawWith_seq, ground_accepts, PMF.pure_bind]
  rfl
theorem beaten_of (hp : p.Ok) {ω : Coins p} {g : Kept p E} {s : State p} (h : Logged' H E ω g s) {f : Forgery (types p)}
    (hw : Wins E H f g.1) {NG N : ℕ} (c : s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N) :
    Beaten H E NG N ((f.msg, f.sig), s, ()) := by
  obtain ⟨⟨hv, hb, -⟩, hn⟩ := hw
  obtain ⟨-, -, i, rfl, run, aux, hs, hk⟩ := hb.resolve_left id
  obtain ⟨⟨e, he, ek⟩, hm⟩ := h.noted i run _ hk
  obtain ⟨n, hm⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨t, ht, hc⟩ := h.mine i run n hm
  have com : f.origin.com = committee p := hc _ aux (h.once i run _ _ ht hs)
  have org : f.origin = ⟨keyOf E e.2.1, committee p⟩ := by rw [← com, ek]
  refine ⟨e.2.1, by rw [← ek] at hv; exact hv, ⟨e.1, ?_⟩, ?_, c⟩
  · rw [State.stored, Option.isSome_map, List.find?_isSome]
    exact ⟨e, he, by simp⟩
  rintro ⟨w, B, M, V, hT⟩
  refine hn _ .first ⟨request E e.2.1 M f.msg, ⟨org.symm, rfl⟩, ?_⟩
  have Bs := (reaches p gyre gyreGood H E ω hp).2 s h.reached
  rw [Model.Enough, com]
  refine hT.trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hj with hj | hj
    · exact .inr fun a => a.2 ⟨j, rfl, (h.corrupt j).2 hj, fun b => b.1⟩
    · obtain ⟨x, hx, hV, -⟩ := Bs.said _ _ _ (mem_filter.1 hj).2
      obtain ⟨n, -, a, rfl, b, c⟩ := member_iff.1 hx
      exact .inl ⟨_, rfl, h.heard n x M _ w B _ a c b (hV.subset (by simp))⟩
  · refine disjoint_left.2 fun j hj hj' => ?_
    obtain ⟨x, hx, -⟩ := Bs.said _ _ _ (mem_filter.1 hj').2
    obtain ⟨n, -, a, rfl, -⟩ := member_iff.1 hx
    exact (Bs.honest n x a).1 hj
theorem realW_runs (A : Forger p E) (ω : Coins p) (φ : (Bytes × Sig) × State p × Unit → ℝ≥0∞) :
    mean (Env.closed.law (realW H E (watcher E H A) ω)) φ = mean (runs E H A ω) fun r => φ ((r.1.1.1.msg, r.1.1.1.sig), r.1.2) := by
  rw [realW, law_aside, mean_map, watcher, relayed, serve_map, serve_map, lawWith_map, lawWith_map, mean_map, mean_map]
  rfl
theorem atEachHash : AtEachHash := fun p E H A NG N qG a L hp hb hL => by
  have st : ∀ g, Online.Starts _ (toOnline E H g N A) N := fun g => by rw [toOnline_eq]; exact startsW H E g N _
  refine ⟨?_, st⟩
  have h0 : 0 ≤ ((qG : ℝ) + p.N * a) * luck p := mul_nonneg (by positivity) (luck_nonneg p)
  have := watched H E hp (watcher E H A) NG N (watcher_calls E H hb).1 (watcher_calls E H hb).2
  rw [capped, game_law E H A (fun f g => Wins E H f g.log ∧ g.shared.2.1.born.length ≤ NG ∧ (g.shared.2.1.first.map (·.2.2)).sum ≤ N) _
    fun f g T => by rw [lawWith_seq, wins_law, PMF.pure_bind]; rfl]
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg (sum_nonneg fun g _ => Env.pr_nonneg _ _) h0) (le_trans ?_ this)).trans ?_
  · refine mean_mono _ fun ω _ => ?_
    rw [realW_runs]
    exact mean_ind_mono _ fun r hr h => beaten_of E H hp (runs_logged E H hp A ω r hr) h.1 h.2
  · simp only [← toOnline_eq]
    refine add_le_add_left ((sum_le_sum fun g _ => (Online.unforgeable H E N L _ (st g) hL).1).trans_eq ?_) _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem fewReads : FewReads := fun p E x z => by
  refine Prog.Calls.bind_le (a := 4 * most p) (b := 0) ?_ (fun H => Prog.Calls.map ?_) le_rfl
  · rw [← one_mul (4 * most p)]
    exact Prog.Calls.via (fun y => .call_one _) (reading_spec (E := E) (plainHook (p := p)) z.1 x (z.2.1, ())).1
  · refine (Prog.Calls.serve (k := 0) (fun y T => ?_) (Prog.Calls.none _ 0) _).mono le_rfl
    rcases y with e | y | y
    · exact e.elim
    · exact Prog.Calls.map (.call_zero rfl _)
    · simp only [pads]; split
      · trivial
      · exact Prog.Calls.map (.sample _ _)
end Gyre.Engine.Scheme
