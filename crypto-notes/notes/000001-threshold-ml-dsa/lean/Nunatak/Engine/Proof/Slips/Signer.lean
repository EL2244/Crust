import Nunatak.Engine.Proof.Slips.SignerPot
/-! # The first slip is a false relation of a corrupt signer

The seeds and the weights are drawn at the start. Before each step the coins that no step has read may be drawn afresh, since
the dealer's message hides them under a pad. The sum of the runs' potentials, with the full chance for each run to come, does
not rise in the mean, and it is at least 1 when a run is delivered with a false relation of its corrupt signer. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem sum_set (f : Run F M → ℝ≥0∞) {l : List (Run F M)} (nd : (l.map (·.own)).Nodup) {i : ℕ} {r : Run F M} (hr : l[i]? = some r)
    (r' : Run F M) : ((l.set i r').map f).sum = ((l.filter fun x => x.own ≠ r.own).map f).sum + f r' := by
  induction l generalizing i with
  | nil => simp at hr
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases i with _ | i
    · obtain rfl : x = r := by simpa using hr
      have : (l.filter fun y => y.own ≠ x.own) = l :=
        List.filter_eq_self.2 fun y hy => decide_eq_true fun e => nd.1 (e ▸ List.mem_map_of_mem hy)
      rw [List.filter_cons_of_neg (by simp), this]
      simp [add_comm]
    · have hr' : l[i]? = some r := by simpa using hr
      have ne : x.own ≠ r.own := fun e => nd.1 (e ▸ List.mem_map_of_mem (List.mem_of_getElem? hr'))
      rw [List.filter_cons_of_pos (by simpa using ne), List.set_cons_succ, List.map_cons, List.sum_cons, ih nd.2 hr', List.map_cons,
        List.sum_cons, add_assoc]
theorem sum_self (f : Run F M → ℝ≥0∞) {l : List (Run F M)} (nd : (l.map (·.own)).Nodup) {i : ℕ} {r : Run F M} (hr : l[i]? = some r) :
    (l.map f).sum = ((l.filter fun x => x.own ≠ r.own).map f).sum + f r := by
  rw [← sum_set f nd hr r]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  rw [List.set_getElem_self]
theorem sum_set_le (f : Run F M → ℝ≥0∞) {l : List (Run F M)} (nd : (l.map (·.own)).Nodup) {i : ℕ} {r r' : Run F M}
    (hr : l[i]? = some r) (h : f r' ≤ f r) : ((l.set i r').map f).sum ≤ (l.map f).sum := by
  rw [sum_set f nd hr, sum_self f nd hr]; exact add_le_add le_rfl h

section Sums
variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey} {A : Mat} (N : ℕ) {W : World}
theorem watchedTake_some {z : RState F M} {x : FAsk F M W} {r : Run F M} {sd : Sid} {b : Body F}
    (h : watchedTake c z x = some (r, sd, b)) : ∃ i rq P, x = .inr (.body i b) ∧ z.runs[i]? = some r ∧ Watched c r ∧
      r.request F M = some rq ∧ r.sid = some sd ∧ r.st.part = some P ∧ ¬ r.st.failed := by
  rcases x with y | x
  · exact absurd h (by simp [watchedTake])
  cases x with
  | body i b' =>
    simp only [watchedTake, Option.bind_eq_some_iff] at h
    obtain ⟨r', hr, sd', hs, h⟩ := h
    split_ifs at h with k
    obtain ⟨rfl, rfl, rfl⟩ : r' = r ∧ sd' = sd ∧ b' = b := by simpa using h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 k.2.1
    obtain ⟨P, hp⟩ := Option.isSome_iff_exists.1 k.2.2.1
    exact ⟨i, _, P, rfl, hr, k.1, by rw [Run.request, ho]; rfl, hs, hp, k.2.2.2.1⟩
  | _ => exact absurd h (by simp [watchedTake])
/-- A step at which no coin of a corrupt signer's proof is read raises the sum by the full chance of a new run at most. -/
theorem sum_step {s : St F M} (h : Inv c Fpr key A s) {x : FAsk F M W} {z' : RState F M}
    (sh : Shape c A (viewOf c Fpr key s.Θ) s.Wt x s.z z')
    (hw : ∀ r sd b, watchedTake c s.z x = some (r, sd, b) → stageAfter (totalOf r.plan) r.st b = stage r.st) :
    (z'.runs.map (pot c Fpr key A N s.Θ s.Wt)).sum ≤ (s.z.runs.map (pot c Fpr key A N s.Θ s.Wt)).sum +
      x.isRun.toNat * (N / Fintype.card F.E + hiddenSound F) := by
  cases sh with
  | idle k w => rw [k.runs]; exact le_self_add
  | add r k d e m st hh ok new o nm w =>
    rw [e, List.map_append, List.sum_append, m, Bool.toNat_true, Nat.cast_one, one_mul, List.map_singleton, List.sum_singleton,
      pot_zero N _ _ (by rw [st]; rfl)]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact zero_le
    · exact rem_zero_le N (slots_le ok)
  | adopt i r n sd k d hr o e nm w =>
    have r₀ := h.run r (List.mem_of_getElem? hr)
    obtain ⟨b₁, b₂⟩ := r₀.sound.2.2 (r₀.sound.2.1 o).2
    have s₀ : stage r.st = 0 := stage_empty b₂ (by simp [Inputs.coinsOut, b₁])
    rw [e]
    exact (sum_set_le _ h.own hr (by rw [pot_zero N _ _ s₀, pot_zero N _ _ (by exact s₀)])).trans le_self_add
  | deal rq sd out k e => rw [e]; exact le_self_add
  | fail i r k d hr e w => 
    rw [e]
    exact (sum_set_le _ h.own hr
      (pot_fail N _ _ (r' := { r with st := { r.st with failed := true } }) rfl rfl rfl rfl rfl rfl rfl)).trans le_self_add
  | part i r rq sd P st gs k d hr hq hsd hp e hst given w =>
    have r₀ := h.run r (List.mem_of_getElem? hr)
    obtain ⟨b₁, b₂⟩ := r₀.sound.2.2 hp
    have s₀ : stage r.st = 0 := stage_empty b₂ (by simp [Inputs.coinsOut, b₁])
    have s₁ : stage st = 0 := stage_empty hst.1 hst.2.2.2.1
    rw [e]
    refine (sum_set_le _ h.own hr ?_).trans le_self_add
    rw [pot_zero N _ _ s₀, pot_zero N _ _ (by exact s₁)]
    dsimp only
    rw [hst.2.2.1]
  | take i r rq sd P b st k d hr hq hsd hp hl e hst w =>
    have r₀ := h.run r (List.mem_of_getElem? hr)
    rw [e]
    refine (sum_set_le _ h.own hr ?_).trans le_self_add
    rcases hst with rfl | t
    · exact pot_fail N _ _ rfl rfl rfl rfl rfl rfl rfl
    · refine pot_took N hq hsd r₀.ok hl.1 r₀.hist t ?_
      by_cases wt : Watched c r
      · exact .inr (hw r sd b (by rw [w, if_pos wt]))
      · exact .inl wt
/-- A step at which a run takes a body from a corrupt signer changes that run alone. -/
theorem sum_take {s : St F M} (h : Inv c Fpr key A s) {x : FAsk F M W} {z' : RState F M}
    (sh : Shape c A (viewOf c Fpr key s.Θ) s.Wt x s.z z') {r : Run F M} {sd : Sid} {b : Body F}
    (hw : watchedTake c s.z x = some (r, sd, b)) {rq : Request} (hq : r.request F M = some rq) :
    ∃ P st, r.st.part = some P ∧ (st = { r.st with failed := true } ∨
        Took s.Wt (Run.inputs F M A r rq sd (fam (viewOf c Fpr key s.Θ) rq sd)) P r.st b st) ∧
      (z'.runs.map (pot c Fpr key A N s.Θ s.Wt)).sum =
        ((s.z.runs.filter fun y => y.own ≠ r.own).map (pot c Fpr key A N s.Θ s.Wt)).sum + pot c Fpr key A N s.Θ s.Wt (ran r st) := by
  cases sh with
  | take i r' rq' sd' P b' st k d hr hq' hsd hp hl e hst w =>
    rw [hw] at w
    split_ifs at w
    obtain ⟨rfl, rfl, rfl⟩ : r = r' ∧ sd = sd' ∧ b = b' := by simpa using w
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    exact ⟨P, st, hp, hst, by rw [e, sum_set _ h.own hr]⟩
  | deal _ _ _ _ _ _ _ _ _ m => obtain ⟨_, _, rfl⟩ := m; simp [watchedTake] at hw
  | _ => simp_all
/-- A slip for a false relation of a signer leaves a run whose potential is 1. -/
theorem one_le_sum {s : St F M} (h : Inv c Fpr key A s) (live : s.z.slips = []) {x : FAsk F M W} {z' : RState F M}
    (sh : Shape c A (viewOf c Fpr key s.Θ) s.Wt x s.z z') (caught : SlipKind.signerRel ∈ z'.slips) :
    1 ≤ (z'.runs.map (pot c Fpr key A N s.Θ s.Wt)).sum := by
  have no : ∀ {q : Prop}, Base q s.z z' → ¬ q := fun b hq => by simpa [live] using b.slips.2 hq caught
  cases sh with
  | idle k => exact absurd trivial (no k.toBase)
  | take i r rq sd P b st k d hr hq hsd hp hl e hst w =>
    obtain ⟨del, fs⟩ := not_not.1 (no k)
    have r₀ := h.run r (List.mem_of_getElem? hr)
    have six : stage st = 6 := by
      refine if_pos ?_
      rcases hst with rfl | t
      · exact r₀.hist.fin del.1
      · exact (t.hist (by rw [total_inputs hq]; exact r₀.hist)).fin del.1
    rw [e, sum_set _ h.own hr]
    refine le_trans (le_of_eq ?_) le_add_self
    rw [pot, if_pos (by exact six), ind_pos]
    exact (out_iff (r := ran r st) hq hsd).2 ⟨by have := fs.1; rw [request_plan hq] at this; exact this, fs.2, .inl six⟩
  | _ => exact absurd trivial (no ‹Base True _ _›)
theorem sum_reset {s : St F M} (h : Inv c Fpr key A s) (C : CoinTab F) (W : Wts F) (Y : Shifts F) (p : B32 → Bool) :
    let s₁ := reset c Fpr key A s C W Y
    ((s₁.z.runs.filter fun y => p y.own).map (pot c Fpr key A N s₁.Θ s₁.Wt)).sum =
      ((s.z.runs.filter fun y => p y.own).map (pot c Fpr key A N s.Θ s.Wt)).sum := by
  intro s₁
  show (((s.z.runs.map _).filter _).map _).sum = _
  rw [List.filter_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun r m => pot_reset N (h.run r (List.mem_of_mem_filter m)) C W _)
end Sums

/-! ## The bound on a run -/
section Run
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {c : Corruption} {Fpr : PairKey → Sid → Seed F M} (a : Rho × Mat)
  (s₀ : Pair) (piece : Party → ModPair) {keys : Party → PairKey} (N : ℕ)
/-- The classes of asks that the bound counts: runs, calls of the weights, and reads of seeds. -/
def classes (W : World) : Fin 3 → FAsk F M W → Bool := ![FAsk.isRun, FAsk.isWeights, FAsk.isRead]
variable (c Fpr keys) in
/-- The full chance for each run to come, and the potentials of the runs so far. -/
def total (n : Fin 3 → ℕ) (s : St F M) : ℝ≥0∞ :=
  n 0 * (N / Fintype.card F.E + hiddenSound F) + (s.z.runs.map (pot c Fpr keys a.2 N s.Θ s.Wt)).sum
theorem mem_host {s : St F M} (h : Inv c Fpr keys a.2 s) {x : FAsk F M (Wp H E)} {r}
    (hr : r ∈ (host H E c Fpr a s₀ piece keys x s).support) :
    r.2.Θ = s.Θ ∧ r.2.Wt = s.Wt ∧ r.2.g = gNext c x s.z s.g ∧
      r.2.seen = s.seen ++ (openMarks c Fpr keys s.z r.2.z x ++ takeMarks c (fun k => (s.Θ k).coins) s.z x) ∧
      Shape c a.2 (viewOf c Fpr keys s.Θ) s.Wt x s.z r.2.z :=
  mem_kern H E (engine_shape c _ _ _ a s₀ piece _ (fun r m => (h.run r m).sound) x _) hr
theorem total_step (hc : c.active = true) {s : St F M} (h : Inv c Fpr keys a.2 s) (live : s.z.slips = []) (hN : s.seen.length ≤ N)
    (x : FAsk F M (Wp H E)) (n : Fin 3 → ℕ) (hn : x.isRun.toNat ≤ n 0) :
    mean (redraw c Fpr keys a.2 s) (fun s' => mean (host H E c Fpr a s₀ piece keys x s') fun r =>
      if r.2.z.slips = [] then total c Fpr a keys N (spend (classes _) n x) r.2
      else ind (r.2.z.slips.head? = some .signerRel)) ≤ total c Fpr a keys N n s := by
  have hat : ∀ C W Y, ∀ r ∈ (host H E c Fpr a s₀ piece keys x (reset c Fpr keys a.2 s C W Y)).support,
      (if r.2.z.slips = [] then total c Fpr a keys N (spend (classes _) n x) r.2 else ind (r.2.z.slips.head? = some .signerRel)) ≤
        (n 0 - x.isRun.toNat : ℕ) * (N / Fintype.card F.E + hiddenSound F) + (r.2.z.runs.map (pot c Fpr keys a.2 N
          (reset c Fpr keys a.2 s C W Y).Θ (reset c Fpr keys a.2 s C W Y).Wt)).sum := fun C W Y r hr => by
    obtain ⟨a₁, a₂, -, -, sh⟩ := mem_host H E a s₀ piece (h.reset hc C W Y) hr
    split_ifs
    · rw [total, a₁, a₂]; exact le_rfl
    · by_cases k : r.2.z.slips.head? = some .signerRel
      · exact (ind_le_one _).trans ((one_le_sum N (h.reset hc C W Y) live sh (List.mem_of_mem_head? k)).trans le_add_self)
      · rw [ind_neg k]; exact zero_le
  rw [mean_redraw]
  by_cases new : ∃ r sd b, watchedTake c s.z x = some (r, sd, b) ∧ stageAfter (totalOf r.plan) r.st b ≠ stage r.st
  · obtain ⟨r, sd, b, w, ne⟩ := new
    obtain ⟨i, rq, P, rfl, hr, wt, hq, hs, hp, hl⟩ := watchedTake_some w
    have m := List.mem_of_getElem? hr
    let β : CoinTab F → Wts F → ℝ≥0∞ := fun C W =>
      if stage r.st ≤ 5 then drawn c Fpr keys a.2 N s r rq sd P b C W else pot c Fpr keys a.2 N s.Θ s.Wt r
    have hβ : mean (unif (CoinTab F)) (fun C => mean (unif (Wts F)) fun W => β C W) ≤ pot c Fpr keys a.2 N s.Θ s.Wt r := by
      by_cases k : stage r.st ≤ 5
      · simp only [β, if_pos k]; exact mean_drawn N (h.run r m) wt hq hs hl k hN P b
      · simp only [β, if_neg k, mean_const, le_refl]
    calc _ ≤ mean (unif (CoinTab F)) fun C => mean (unif (Wts F)) fun W => β C W + (n 0 * (N / Fintype.card F.E + hiddenSound F) +
          ((s.z.runs.filter fun y => y.own ≠ r.own).map (pot c Fpr keys a.2 N s.Θ s.Wt)).sum) := by
          refine mean_mono _ fun C _ => mean_mono _ fun W _ => mean_le _ fun Y _ => mean_le _ fun y hy => (hat C W Y y hy).trans ?_
          obtain ⟨-, -, -, -, sh⟩ := mem_host H E a s₀ piece (h.reset hc C W Y) hy
          obtain ⟨P₁, st, hp₁, hst, e⟩ := sum_take N (h.reset hc C W Y) sh
            ((watchedTake_shift ..).trans (congrArg (Option.map _) w)) (rq := rq) hq
          rw [e, add_comm (β C W), add_assoc]
          refine add_le_add le_rfl (add_le_add (sum_reset N h C W Y fun o => o ≠ r.own).le ?_)
          by_cases k : stage r.st ≤ 5
          · simp only [β, if_pos k]
            rcases hst with rfl | t
            · rw [pot, if_neg (by change stage r.st ≠ 6; omega), if_pos (by rfl)]; exact zero_le
            · exact pot_le_drawn N hc h m wt hq hs hp hl C W Y hp₁ t ne
          · simp only [β, if_neg k]
            rcases hst with rfl | t
            · refine le_trans ?_ (pot_reset N (h.run r m) C W (shiftFor c Fpr keys a.2 (firstDealt s.z) s.Θ s.Wt
                (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y)).le
              exact pot_fail N _ _ rfl rfl rfl rfl rfl rfl rfl
            · have k₁ := ((h.reset hc C W Y).run _ (List.mem_map_of_mem m)).hist
              rw [← total_inputs (r := shiftRun c _ r) hq] at k₁
              have le := t.stage_le k₁
              have es := t.stage
              have f := (t.hist k₁).five
              rw [total_inputs (r := shiftRun c _ r) hq] at le es
              change stage r.st ≤ stageAfter (totalOf r.plan) r.st b at le
              change stage st = stageAfter (totalOf r.plan) r.st b at es
              have : stage st ≤ 6 := by rw [stage]; split_ifs <;> omega
              omega
      _ ≤ _ := by
          simp only [mean_add_const]
          rw [total, sum_self _ h.own hr, add_comm, ← add_assoc]
          exact add_le_add le_rfl hβ
  · refine mean_le _ fun C _ => mean_le _ fun W _ => mean_le _ fun Y _ => mean_le _ fun y hy => (hat C W Y y hy).trans ?_
    obtain ⟨-, -, -, -, sh⟩ := mem_host H E a s₀ piece (h.reset hc C W Y) hy
    refine (add_le_add le_rfl (sum_step N (h.reset hc C W Y) sh fun r₁ sd b w => ?_)).trans (le_of_eq ?_)
    · obtain ⟨⟨r, sd', b'⟩, w', e⟩ := Option.map_eq_some_iff.1 ((watchedTake_shift ..).symm.trans w)
      obtain ⟨rfl, rfl, rfl⟩ : shiftRun c _ r = r₁ ∧ sd' = sd ∧ b' = b := by simpa using e
      exact by_contra fun ne => new ⟨r, sd', b', w', ne⟩
    · have := sum_reset N h C W Y fun _ => true
      simp only [List.filter_true] at this
      rw [this, total, add_comm (List.sum _), ← add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hn]

/-- The first state over the tables. -/
def first (Θ : Seeds F M) (Wt : Wts F) : St F M := ⟨Θ, Wt, runStart, fun _ => 0, []⟩
theorem run_le (hc : c.active = true) {α : Type}
    (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) {n : Fin 3 → ℕ}
    (hp : ∀ i, Law.Calls (classes _ i) p (n i)) (Θ : Seeds F M) (Wt : Wts F) :
    mean (redraw c Fpr keys a.2 (first Θ Wt)) (fun s' => mean (lawWith (host H E c Fpr a s₀ piece keys) p s') fun r =>
      ind (r.2.z.slips.head? = some .signerRel)) ≤ n 0 * ((n 1 + 2 * n 2 : ℕ) / Fintype.card F.E + hiddenSound F) := by
  refine (redraw_bound (host H E c Fpr a s₀ piece keys) (redraw c Fpr keys a.2) (fun s => s.z.slips = [])
    (fun s => s.z.slips.head? = some .signerRel) (classes _)
    (fun m s => Inv c Fpr keys a.2 s ∧ s.seen.length + m 1 + 2 * m 2 ≤ n 1 + 2 * n 2) (total c Fpr a keys (n 1 + 2 * n 2))
    (fun m s _ l s' hs' => ?_) (fun x s k r hr => ?_) (fun x m s i l hm s' hs' r hr l' => ?_)
    (fun x m s i _ Φ hΦ => stat H E a s₀ piece hc i.1 x Φ hΦ)
    (fun x m s i l hm => total_step H E a s₀ piece (n 1 + 2 * n 2) hc i.1 l (by omega) x m (hm 0)) p hp (s := first Θ Wt)
    ⟨⟨fun _ e => by simp [first, runStart, RState.init] at e, fun _ e => by simp [first, runStart, RState.init] at e,
      List.nodup_nil, fun _ e => by simp [first, runStart, RState.init] at e, fun _ e => absurd rfl e⟩, by simp [first]⟩ rfl).trans
    (le_of_eq (add_zero _))
  · obtain ⟨C, W, Y, rfl⟩ := mem_redraw c Fpr keys a.2 hs'
    have : (reset c Fpr keys a.2 s C W Y).z.slips = [] := l
    simp [this]
  · obtain ⟨t, e⟩ := (mem_kern H E (engine_grows _ a.2 c piece x _ _) hr).2.2.2.2.1
    dsimp only at e
    rw [← e]
    rcases h : s.z.slips with _ | ⟨y, l⟩
    · exact absurd h k.1
    · simpa [h] using k.2
  · obtain ⟨C, W, Y, rfl⟩ := mem_redraw c Fpr keys a.2 hs'
    obtain ⟨a₁, a₂, a₃, a₄, sh⟩ := mem_host H E a s₀ piece (i.1.reset hc C W Y) hr
    refine ⟨(i.1.reset hc C W Y).step hc sh a₁ a₂ a₃ (fun y e => ?_) l', ?_⟩
    · rw [a₄]
      rcases e with e | e
      · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (List.mem_append_right _ e)
    · have k := length_marks c Fpr keys (fun k => ((reset c Fpr keys a.2 s C W Y).Θ k).coins) (reset c Fpr keys a.2 s C W Y).z r.2.z x
      have e : (reset c Fpr keys a.2 s C W Y).seen = s.seen := rfl
      have h₁ : x.isWeights.toNat ≤ m 1 := hm 1
      have h₂ : x.isRead.toNat ≤ m 2 := hm 2
      have := i.2
      rw [a₄, List.length_append, e]
      show _ + (m 1 - x.isWeights.toNat) + 2 * (m 2 - x.isRead.toNat) ≤ _
      omega
omit [EarlyRule] in
/-- Uniform tables stay uniform under the redraw of the first state. -/
theorem mean_first (f : St F M → ℝ≥0∞) :
    mean (unif (Seeds F M)) (fun Θ => mean (unif (Wts F)) fun Wt => f (first Θ Wt)) =
      mean (unif (Seeds F M)) fun Θ => mean (unif (Wts F)) fun Wt => mean (redraw c Fpr keys a.2 (first Θ Wt)) f := by
  have e : ∀ (Θ : Seeds F M) Wt C W Y, reset c Fpr keys a.2 (first Θ Wt) C W Y = first (tweakAll C Y Θ) W := fun Θ Wt C W Y => by
    have e₁ : newCoins (first Θ Wt).g (first Θ Wt).Θ C = C :=
      funext fun k => funext fun i => by simp [newCoins, keepCoins, first]
    have e₂ : newWts (first Θ Wt).seen (first Θ Wt).Wt W = W := funext fun x => if_neg (by simp [first])
    rw [reset, e₁, e₂]; rfl
  have self : ∀ Θ : Seeds F M, tweakAll (fun k => (Θ k).coins) 0 Θ = Θ := fun Θ => funext fun k => by
    simp only [tweakAll, tweak, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, sub_zero]
  have k : ∀ (Y : Shifts F) (g : Seeds F M → ℝ≥0∞),
      mean (unif (Seeds F M)) (fun Θ => mean (unif (CoinTab F)) fun C => g (tweakAll C Y Θ)) = mean (unif (Seeds F M)) g := fun Y g =>
    mean_fst_equiv ⟨fun x => (tweakAll x.2 Y x.1, fun k => (x.1 k).coins), fun x => (tweakAll x.2 (-Y) x.1, fun k => (x.1 k).coins),
      fun x => Prod.ext (by dsimp only; rw [tweakAll_tweakAll, add_neg_cancel, self]) rfl,
      fun x => Prod.ext (by dsimp only; rw [tweakAll_tweakAll, neg_add_cancel, self]) rfl⟩ g
  simp only [mean_redraw, e, mean_const]
  have k' : ∀ Θ : Seeds F M, (mean (unif (CoinTab F)) fun C => mean (unif (Wts F)) fun W => mean (unif (Shifts F)) fun Y =>
      f (first (tweakAll C Y Θ) W)) = mean (unif (Shifts F)) fun Y => mean (unif (CoinTab F)) fun C => mean (unif (Wts F)) fun W =>
        f (first (tweakAll C Y Θ) W) := fun Θ => by
    rw [mean_comm (unif (Shifts F))]
    exact congrArg _ (funext fun C => mean_comm _ _ _)
  simp only [k']
  rw [mean_comm (unif (Seeds F M)) (unif (Shifts F))]
  simp only [fun Y => k Y fun Θ => mean (unif (Wts F)) fun W => f (first Θ W), mean_const]
end Run

/-- **A false relation of a corrupt signer**: the first slip is of this kind with chance at most the signers' term. -/
theorem firstSlip : FirstSlip .signerRel := by
  intro _ H E F M Fpr c B b hB
  show (Wp H E).Pr (slipGame (Wp H E) c Fpr B .signerRel) ≤ signerTerm F b
  rw [pr_slipGame]
  have key : outer H E c Fpr (fun z => z.slips.head? = some .signerRel) B ≤
      b.runs * ((b.weights + 2 * b.reads : ℕ) / Fintype.card F.E + hiddenSound F) := by
    refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
    unfold Bound.inner
    by_cases hc : c.active = true
    · rw [mean_eager H E c Fpr a s _ _ hc _ fun z => ind (z.slips.head? = some .signerRel)]
      refine le_trans (le_of_eq ?_) ((mean_first a (c := c) (Fpr := Fpr) (keys := y.2.1) fun s' =>
        mean (lawWith (host H E c Fpr a s (pieceOfNamed c s y.1) y.2.1) (B.rest y.2.2) s') fun r =>
          ind (r.2.z.slips.head? = some .signerRel)).le.trans (mean_le _ fun Θ _ => mean_le _ fun Wt _ =>
          run_le H E a s _ hc _ (n := ![b.runs, b.weights, b.reads]) (fun i => ?_) Θ Wt))
      · exact congrArg _ (funext fun Θ => congrArg _ (funext fun Wt =>
          (mean_host H E c Fpr a s _ _ _ (first Θ Wt) fun z => ind (z.slips.head? = some .signerRel)).symm))
      · fin_cases i
        · exact (hB _).1.law
        · exact (hB _).2.2.2.2.2.2.2.1.law
        · exact (hB _).2.2.2.2.1.law
    · refine le_trans (mean_le _ fun r hr => (ind_neg fun k => ?_).le) zero_le
      refine lawWith_inv (Inv := fun u : RunSt F M => SlipKind.signerRel ∉ u.1.1.slips) (fun x u hu r hr e => hu ?_) _
        List.not_mem_nil r hr (List.mem_of_mem_head? k)
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (lawWith_leaves (engine_grows _ a.2 c _ x u.1.1 u.1.2) u.2 w hw).2 hc e
  have c₀ : (Fintype.card F.E : ℝ≥0∞) ≠ 0 := by simp
  have fin : hiddenSound F ≠ ⊤ := by
    have k : ∀ K, (Finset.range K).sup (Check.soundBound F.E) ≠ ⊤ := fun K =>
      ((Finset.sup_lt_iff bot_lt_top).2 fun ns _ => ENNReal.add_lt_top.2 ⟨ENNReal.div_lt_top (by simp) c₀,
        ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt (card_field F)))⟩).ne
    rw [hiddenSound]; exact k _
  have fin' : ((b.weights + 2 * b.reads : ℕ) : ℝ≥0∞) / Fintype.card F.E ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) c₀
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨fin', fin⟩)) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add fin' fin, ENNReal.toReal_div, signerTerm]
  simp only [ENNReal.toReal_natCast]
  push_cast
  ring
end Nunatak.Engine.Slips.Signer
