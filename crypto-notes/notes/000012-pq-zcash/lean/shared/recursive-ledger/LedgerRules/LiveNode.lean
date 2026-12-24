import LedgerRules.HistoryLaw
/-! The pruned node: state = function of the chain, acceptance, undo. Any history slot with a Law. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]
theorem need_ok (hP : P.Ok) {c b u} : need P c b = .ok u ↔ b = true := by cases b <;> simp [need, hP.on]
theorem forM_need (hP : P.Ok) {l : List (Ck × Bool)} {u} :
    (l.forM fun c => need P c.1 c.2) = .ok u ↔ ∀ c ∈ l, c.2 = true := by
  induction l with
  | nil => simp [List.forM, pure, Except.pure]
  | cons a r ih => simp only [List.forM, bind_ok, need_ok hP, ih]; simp
theorem Par.E_pos : 0 < P.E := Nat.two_pow_pos _
theorem Par.x_mono {a b} (h : a ≤ b) : P.x a ≤ P.x b := Nat.div_le_div_right (by omega)
theorem Par.x_succ (n) : P.x (n + 1) = (n - P.lag) / P.E := rfl
theorem Par.x_lo (n) : P.x n * P.E ≤ n - 1 - P.lag := Nat.div_mul_le_self _ _
theorem Par.x_hi (n) : n - 1 - P.lag < (P.x n + 1) * P.E := by
  have := Nat.lt_div_mul_add (a := n - 1 - P.lag) P.E_pos; rw [Nat.add_mul]; unfold Par.x; omega
theorem Par.x_turn (n) : P.x (n + 1) = P.x n + (P.turn n).toNat ∧ (P.turn n = true → P.x (n + 1) * P.E + P.lag = n) := by
  unfold Par.turn
  by_cases c : P.lag < n
  · have d := @Nat.succ_div (n - 1 - P.lag) P.E
    rw [show n - 1 - P.lag + 1 = n - P.lag by omega] at d
    by_cases q : (n - P.lag) % P.E = 0
    · have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero q)
      rw [if_pos (Nat.dvd_of_mod_eq_zero q)] at d
      exact ⟨by simpa [c, q, Par.x] using d, fun _ => by rw [P.x_succ]; omega⟩
    · rw [if_neg fun e => q (Nat.mod_eq_zero_of_dvd e)] at d
      have : ((n - P.lag) % P.E == 0) = false := by simpa using q
      exact ⟨by simpa [this, Par.x] using d, by simp [this]⟩
  · simp [c, Par.x, show n - P.lag = 0 by omega, show n - 1 - P.lag = 0 by omega]
/-- a leaf under anchor n was born at most one epoch above the index -/
theorem Par.x_born (hP : P.Ok) {h n} (l : h < n) : h / P.E ≤ P.x n + 1 := by
  have := P.x_hi n; have := hP.lag
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul P.E_pos).2 (by simp only [Nat.succ_mul, Nat.add_mul] at *; omega))
theorem Sound.tip (law : Sound o P Hs) (n) : n ≤ Hs.exp (P.x n) := by
  have := law.exp.1; have a := law.exp.2 (P.x n); have b := P.x_hi n
  rw [Nat.add_mul] at a b; omega
theorem Sound.mono (law : Sound o P Hs) {a b} (h : a ≤ b) : Hs.exp a ≤ Hs.exp b := by
  have := law.exp.2 a; have := law.exp.2 b; have := Nat.mul_le_mul_right P.E (show a + 2 ≤ b + 2 by omega); omega
/-- an anchor is usable for at least E - cut - lag blocks, and in the first block of the epoch after its index -/
theorem Sound.life (law : Sound o P Hs) (n) : n + P.E ≤ Hs.exp (P.x n) + law.cut + P.lag + 1 ∧ (P.x n + 1) * P.E ≤ Hs.exp (P.x n) ∧
    Hs.exp (P.x n) + law.cut + 1 ≤ n - 1 - P.lag + 2 * P.E := by
  have := law.exp.1; have a := law.exp.2 (P.x n); have b := P.x_hi n; have := P.x_lo n
  rw [Nat.add_mul] at a b ⊢; omega

variable (o P Hs) in
def newAnc (s : St W (Hs.S W)) (v : View W) (hs : Hs.S W) : Anc W :=
  ⟨s.n + 1, (s.fr.push o DomainTagNumber.nd v.root).root o DomainTagNumber.nd, Hs.root o hs, (s.sp o P).root o DomainTagNumber.sp⟩
variable (o P Hs) in
def nextSt (s : St W (Hs.S W)) (v : View W) (hs : Hs.S W) : St W (Hs.S W) :=
  let a := (newAnc o P Hs s v hs).word o P
  ⟨s.n + 1, s.fr.push o DomainTagNumber.nd v.root, (s.sp o P).push o DomainTagNumber.sp a,
    (s.n + 1, a) :: s.ancs.filter (fun y => s.n + 1 ≤ Hs.exp (P.x y.1)), hs,
    if P.turn s.n then s.fr.filterMap id ++ Hs.root o s.hs :: s.spf.getLast?.join.toList else s.last⟩
theorem apply_iff (hP : P.Ok) {s b s' ms} : apply o P Hs s b ms = .ok s' ↔
    (s.n + 1 < 2 ^ P.dH ∧ (b.leaves ++ ms).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true) ∧
    (∀ y ∈ b.flatten, ∀ c ∈ s.cks P Hs.exp y, c.2 = true) ∧
    ∃ hs, Hs.step o s.hs s.n (b.view o P ms) = .ok hs ∧ s' = nextSt o P Hs s (b.view o P ms) hs := by
  simp only [apply, bind_ok, need_ok hP, forM_need hP, pure, Except.pure, Except.ok.injEq,
    List.mem_flatMap, exists_const, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ⟨fun h y hy c hc => h c ⟨y, hy, hc⟩, fun h c ⟨y, hy, hc⟩ => h y hy c hc⟩ ?_)))
  exact exists_congr fun hs => and_congr Iff.rfl eq_comm

variable {vs : List (View W)} {as : List (Anc W)} {s s' : St W (Hs.S W)} {b : Blk W} {ms : List W}
theorem Ancs.idx (h : Ancs o P Hs vs as) {y} (m : y ∈ as) : as[y.n]? = some y := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  rwa [(h.opn i y e).1]
theorem Ancs.le (h : Ancs o P Hs vs as) {n an} (e : as[n]? = some an) : n ≤ vs.length := by
  have := (List.getElem?_eq_some_iff.1 e).1; have := h.len; omega
theorem Spec.known (h : Spec o P Hs vs as s) {y : Nat × W} :
    y ∈ s.ancs ↔ (∃ an, as[y.1]? = some an ∧ an.word o P = y.2) ∧ vs.length ≤ Hs.exp (P.x y.1) := by
  simp only [h.ancs, List.mem_reverse, List.mem_map, List.mem_filter, decide_eq_true_eq, h.n]
  constructor
  · rintro ⟨a, ⟨m, e⟩, rfl⟩; exact ⟨⟨a, h.anc.idx m, rfl⟩, e⟩
  · rintro ⟨⟨a, e, w⟩, l⟩
    have := (h.anc.opn _ _ e).1
    exact ⟨a, ⟨List.mem_of_getElem? e, this ▸ l⟩, by rw [this, w]⟩
theorem Spec.cks (law : Sound o P Hs) (h : Spec o P Hs vs as s) {y} : (∀ c ∈ s.cks P Hs.exp y, c.2 = true) ↔ BodyOk o P Hs as vs.length y := by
  simp only [St.cks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, h.known, h.n, UInt64.lt_iff_toNat_lt]
  exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, z⟩, e, f, g, i, l, j, k, _⟩ => ⟨⟨a, b, c, d⟩, e, f, g, i, j, k, l, z⟩,
    fun ⟨⟨a, b, c, d⟩, e, f, g, i, j, k, l, z⟩ => ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, z⟩, e, f, g, i, l, j, k, Nat.le_trans l (law.mono j)⟩⟩
theorem leaves_length (b : Blk W) : b.leaves.length = (b.view o P ms).pairs.length + b.flatten.length := by
  simp only [Blk.leaves, Blk.view]
  induction b.flatten with
  | nil => rfl
  | cons y r ih => rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]; simp [Body.leaves]; omega
theorem mem_view {g} : g ∈ (b.view o P ms).pairs ↔ ∃ y ∈ b.flatten, g.1 = y.1.x.toNat ∧ g.2 ∈ y.1.pairs := by
  simp only [Blk.view, List.mem_flatMap, List.mem_map]
  exact exists_congr fun y => and_congr Iff.rfl ⟨fun ⟨a, m, e⟩ => e ▸ ⟨rfl, m⟩, fun ⟨e, m⟩ => ⟨_, m, by rw [← e]⟩⟩
theorem fits_of (hP : P.Ok) (h : Ancs o P Hs vs as) (r : vs.length + 1 < 2 ^ P.dH) (l : (b.leaves ++ ms).length ≤ P.room)
    (k : ∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y) : Fits P Hs vs.length (b.view o P ms) := by
  refine ⟨r, ?_, fun g m => ?_⟩
  · have := leaves_length (o := o) (P := P) (ms := ms) b
    cases e : b.flatten with
    | nil => simp [Blk.view, e, Nat.two_pow_pos]
    | cons => have := hP.room; simp [e] at *; omega
  · obtain ⟨y, hy, e, _⟩ := mem_view.1 m
    obtain ⟨an, a, _⟩ := (k y hy).known
    rw [e]; exact ⟨Nat.le_trans (k y hy).idx (P.x_mono (h.le a)), (k y hy).age⟩
/-- acceptance by the pruned node, in terms of the whole chain -/
theorem Spec.apply_iff (hP : P.Ok) (law : Sound o P Hs) (h : Spec o P Hs vs as s) : apply o P Hs s b ms = .ok s' ↔
    (vs.length + 1 < 2 ^ P.dH ∧ (b.leaves ++ ms).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true) ∧
    (∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y) ∧
    ∃ hs, Hs.step o s.hs vs.length (b.view o P ms) = .ok hs ∧ s' = nextSt o P Hs s (b.view o P ms) hs := by
  simp only [ChainCircuits.apply_iff hP, h.cks law, h.n]
theorem Spec.apply_inv (hP : P.Ok) (law : Sound o P Hs) (h : Spec o P Hs vs as s) (a : apply o P Hs s b ms = .ok s') :
    (∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y) ∧ Fits P Hs vs.length (b.view o P ms) ∧ (b.leaves ++ ms).length ≤ P.room :=
  let ⟨r, k, _⟩ := (h.apply_iff hP law).1 a; ⟨k, fits_of hP h.anc r.1 r.2.1 k, r.2.1⟩
/-- native half of acceptance: a block is accepted if it has room, its bodies pass, and its dated words are new -/
theorem Spec.accepts (hP : P.Ok) (law : Law o P Hs) (h : Spec o P Hs vs as s) (r : vs.length + 1 < 2 ^ P.dH)
    (l : (b.leaves ++ ms).length ≤ P.room) (one : (!P.one || b.all Pack.one) = true)
    (k : ∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y)
    (nd : (shown (b.view o P ms).pairs).Nodup) (fresh : ∀ d ∈ shown (b.view o P ms).pairs, d ∉ shown (acts vs)) :
    ∃ s', apply o P Hs s b ms = .ok s' :=
  let ⟨hs, e⟩ := law.live h.run (fits_of hP h.anc r l k) nd fresh
  ⟨_, (h.apply_iff hP law.toSound).2 ⟨⟨r, l, one⟩, k, hs, e, rfl⟩⟩

theorem mem_take_n (h : ∀ (i : Nat) (an : Anc W), as[i]? = some an → an.n = i) {m y} (e : y ∈ as.take m) : y.n < m := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem e
  rw [List.getElem?_take] at e; split at e
  · rwa [h i y e]
  · cases e
theorem spOf_len (h : ∀ (i : Nat) (an : Anc W), as[i]? = some an → an.n = i) (m) : (spOf o P as m).length ≤ P.E + P.lag := by
  unfold spOf
  rw [List.length_map, ← List.take_append_drop (P.x m * P.E) (as.take m), List.filter_append, List.filter_eq_nil_iff.2]
  · have := List.length_filter_le (fun y : Anc W => decide (P.x y.n = P.x m)) ((as.take m).drop (P.x m * P.E))
    have := P.x_hi m; rw [Nat.add_mul] at this; simp at *; omega
  · intro y e c
    rw [List.take_take] at e
    have := mem_take_n h e; have := P.x_lo y.n
    rw [of_decide_eq_true c] at this; omega
theorem Ancs.splen (hP : P.Ok) (h : Ancs o P Hs vs as) (m) : (spOf o P as m).length + 1 < 2 ^ (P.lgE + 1) := by
  have := spOf_len (o := o) (P := P) (fun i an e => (h.opn i an e).1) m
  have := hP.lag; unfold Par.E at *; omega
theorem spOf_app {m} (l) (h : m ≤ as.length) : spOf o P (as ++ l) m = spOf o P as m := by
  simp [spOf, List.take_append_of_le_length h]
theorem oldOf_snoc {m} {a : Anc W} (h : P.x m ≤ P.x a.n) : oldOf o P (as ++ [a]) m = oldOf o P as m := by
  have : ¬ P.x a.n + 1 = P.x m := by omega
  simp [oldOf, List.filter_append, this]
theorem Run.det {vs vs' s s'} (r : Run o P Hs vs s) (r' : Run o P Hs vs' s') (e : vs = vs') : s = s' := by
  induction r generalizing vs' s' with
  | nil => cases r' with
    | nil => rfl
    | snoc => simp at e
  | snoc _ _ a ih => cases r' with
    | nil => simp at e
    | snoc q _ b =>
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      cases e2; subst e1; cases ih q rfl
      exact Except.ok.inj (a.symm.trans b)
/-- the last anchor opens on the state -/
theorem Spec.tip (h : Spec o P Hs vs as s) : ∃ an, as[s.n]? = some an ∧ an.rt = s.fr.root o DomainTagNumber.nd ∧ an.hr = Hs.root o s.hs := by
  have hn := h.n; have := h.anc.len; have := h.room
  have q := List.getElem?_eq_getElem (show s.n < as.length by omega)
  obtain ⟨_, a, ⟨sn, r, b⟩, _⟩ := h.anc.opn _ _ q
  rw [List.take_of_length_le (by omega)] at a r
  exact ⟨_, q, by rw [a, h.fr, frOf_root _ _ _ _ (by simp; omega)], by rw [b, r.det h.run rfl]⟩
theorem Spec.next (hP : P.Ok) (law : Sound o P Hs) (h : Spec o P Hs vs as s) {v hs} (f : Fits P Hs vs.length v)
    (e : Hs.step o s.hs vs.length v = .ok hs) :
    Spec o P Hs (vs ++ [v]) (as ++ [newAnc o P Hs s v hs]) (nextSt o P Hs s v hs) := by
  have hn := h.n; have hl := h.anc.len; have sl := h.anc.splen hP (s.n + 1)
  have fr : s.fr.push o DomainTagNumber.nd v.root = frOf o DomainTagNumber.nd P.dH ((vs ++ [v]).map (·.root)) := by
    rw [h.fr, List.map_append, List.map_singleton, frOf_snoc]
  have anc : Ancs o P Hs (vs ++ [v]) (as ++ [newAnc o P Hs s v hs]) := by
    refine ⟨by simp [hl], fun n an q => ?_⟩
    have ln : n ≤ s.n + 1 := by have := (List.getElem?_eq_some_iff.1 q).1; simp at this; omega
    rw [spW, spOf_app _ (by omega), oldOf_snoc (P.x_mono ln)]
    by_cases c : n < as.length
    · rw [List.getElem?_append_left c] at q
      rw [List.take_append_of_le_length (by omega)]; exact h.anc.opn n an q
    · obtain rfl : n = vs.length + 1 := by omega
      obtain rfl : newAnc o P Hs s v hs = an := by simpa [← hl] using q
      rw [List.take_of_length_le (by simp)]
      refine ⟨by simp [newAnc, hn], ?_, ⟨hs, h.run.snoc f e, rfl⟩, ?_⟩
      · simp only [newAnc, fr]; exact frOf_root _ _ _ _ (by simpa using f.1)
      · simp only [newAnc, h.sp, root_top]; rw [frOf_root _ _ _ _ (by omega), hn]; rfl
  have all : ((as ++ [newAnc o P Hs s v hs]).filter fun y => P.x y.n = P.x (s.n + 1)).map (·.word o P) =
      spOf o P as (s.n + 1) ++ [(newAnc o P Hs s v hs).word o P] := by
    rw [spOf, List.take_of_length_le (by omega)]; simp [List.filter_append, newAnc]
  refine ⟨by simp [ChainCircuits.nextSt, hn], by have := f.1; rwa [← hn] at this, fr, ?_, ?_, h.run.snoc f e, anc, ?_, ?_⟩
  rotate_left 2
  · show (s.sp o P).push o DomainTagNumber.sp _ = frOf o DomainTagNumber.sp _ (((as ++ _).filter fun y => P.x y.n = P.x (s.n + 1)).map _) ++ _
    rw [h.sp, push_top _ _ _ _ _ _ sl, all, oldOf_snoc (m := (ChainCircuits.nextSt o P Hs s v hs).n) (Nat.le_refl _)]; rfl
  · show (if P.turn s.n then _ else s.last) = if P.x (s.n + 1) = 0 then _ else
      (frOf o DomainTagNumber.nd P.dH (((vs ++ _).take (P.x (s.n + 1) * P.E + P.lag)).map _)).filterMap id ++
        ((as ++ _)[P.x (s.n + 1) * P.E + P.lag]?).toList.flatMap _
    have ⟨d, k⟩ := P.x_turn s.n
    by_cases z : P.x (s.n + 1) = 0
    · rw [if_pos z, if_neg (fun c => by simp [c] at d; omega), h.last, if_pos (by omega)]
    have lo := P.x_lo (s.n + 1)
    have := Nat.mul_pos (Nat.pos_of_ne_zero z) P.E_pos
    obtain ⟨a0, q⟩ : ∃ a0, as[P.x (s.n + 1) * P.E + P.lag]? = some a0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have qn := (h.anc.opn _ _ q).1
    rw [if_neg z, List.getElem?_append_left (by omega), q, List.take_append_of_le_length (by omega)]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [oldOf_snoc (P.x_mono (show _ ≤ s.n + 1 by omega))]
    split
    · next c =>
      have k := k c
      obtain ⟨an, t1, _, t3⟩ := h.tip
      cases (k ▸ q).symm.trans t1
      rw [h.spf, qn, ← t3, k, List.take_of_length_le (by omega), ← h.fr]; simp
    · next c =>
      have d : P.x s.n = P.x (s.n + 1) := by simpa [c] using d.symm
      rw [h.last, d, if_neg z, q]; simp
  · have d := (P.x_turn (s.n + 1)).1
    show (if P.turn (s.n + 1) then _ ++ [some (Fr.root o DomainTagNumber.sp (((s.sp o P).push o DomainTagNumber.sp _).take _))]
      else (s.sp o P).push o DomainTagNumber.sp _) = frOf o DomainTagNumber.sp _ (spOf o P _ (s.n + 1 + 1)) ++ [some (root o DomainTagNumber.sp _ (oldOf o P _ (s.n + 1 + 1)))]
    rw [h.sp, push_top _ _ _ _ _ _ sl]
    split
    · next c =>
      have d : P.x (s.n + 1 + 1) = P.x (s.n + 1) + 1 := by simpa [c] using d
      rw [List.take_left' (by simp), frOf_root _ _ _ _ (by simpa using sl), ← all, oldOf, d, spOf, (List.filter_eq_nil_iff (l := List.take _ _)).2]
      · simp [frOf]
      · intro y m c
        have := P.x_mono (Nat.le_of_lt_succ (mem_take_n (fun i an e => (anc.opn i an e).1) m))
        rw [of_decide_eq_true c] at this; omega
    · next c =>
      have d : P.x (s.n + 1 + 1) = P.x (s.n + 1) := by simpa [c] using d
      rw [oldOf_snoc (Nat.le_of_eq d), ← all, spOf, oldOf, oldOf, d, List.take_of_length_le (by simp; omega)]
  · have := law.tip (s.n + 1)
    simp only [ChainCircuits.nextSt, h.ancs, List.filter_append, List.filter_reverse, List.filter_map, List.filter_filter]
    simp only [newAnc, List.filter_cons, this, decide_true, if_true, List.filter_nil, List.map_append, List.map_cons,
      List.map_nil, List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 3; apply List.filter_congr; intro y _; simp; omega
theorem Spec.init : Spec o P Hs [] (Arch.init o P Hs).ancs (genesis o P Hs) := by
  have x0 : P.x 0 = 0 := by simp [Par.x]
  have x1 : P.x 1 = 0 := by simp [Par.x]
  refine ⟨rfl, Nat.two_pow_pos _, rfl, ?_, ?_, .nil, ⟨rfl, fun n an q => ?_⟩, ?_, by simp [genesis, x0]⟩
  · simp [St.sp, Par.turn, genesis, spOf, oldOf, Arch.init, x0, x1, frOf, Anc.word, root_eq, Fr.new, List.replicate_succ, Fr.push]
  · simp [genesis, Arch.init, x0, Anc.word]
  · cases n with
    | succ n => simp [Arch.init] at q
    | zero =>
      obtain rfl : _ = an := by simpa [Arch.init] using q
      exact ⟨rfl, by simp [root_eq], ⟨_, .nil, rfl⟩, rfl⟩
  · simp [genesis, oldOf, Arch.init, x0, frOf, Anc.word, root_eq, Fr.new, List.replicate_succ, Fr.push]
theorem ArchOk.init : ArchOk o P Hs (Arch.init o P Hs) := ⟨Spec.init, rfl, by simp [Arch.init]⟩
theorem ArchOk.push (hP : P.Ok) (law : Sound o P Hs) {a} (h : ArchOk o P Hs a) (b ms) : ArchOk o P Hs (a.push o P Hs b ms) := by
  unfold Arch.push; split
  · exact h
  · next s e =>
    have k := h.spec.apply_inv hP law e
    obtain ⟨_, _, hs, e', rfl⟩ := (h.spec.apply_iff hP law).1 e
    refine ⟨h.spec.next hP law k.2.1 e', by simp [h.root, Blk.view], fun l m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact h.room l m
    · rw [List.mem_singleton.1 m]; exact Nat.le_trans k.2.2 hP.room.2
theorem archOk (hP : P.Ok) (law : Sound o P Hs) (ch : List (Blk W)) : ArchOk o P Hs (arch o P Hs ch) := by
  induction ch with
  | nil => exact .init
  | cons b _ ih => exact ih.push hP law b []
variable {ch : List (Blk W)}
theorem views_cons : views o P (b :: ch) = views o P ch ++ [b.view o P] := by simp [views]
theorem leaves_cons : leaves o P (b :: ch) = leaves o P ch ++ [b.leaves] := by simp [leaves]
@[simp] theorem views_length : (views o P ch).length = ch.length := by simp [views]
@[simp] theorem leaves_len : (leaves o P ch).length = ch.length := by simp [leaves]
theorem views_root : (views o P ch).map (·.root) = (leaves o P ch).map (root o DomainTagNumber.nd P.dI) := by
  simp [views, leaves, Blk.view, Function.comp_def]
theorem arch_cons (e : (arch o P Hs ch).st = s) (a : apply o P Hs s b = .ok s') : arch o P Hs (b :: ch) =
    ⟨s', (arch o P Hs ch).leaves ++ [b.leaves], (arch o P Hs ch).views ++ [b.view o P],
      (arch o P Hs ch).ancs ++ [⟨s'.n, s'.fr.root o DomainTagNumber.nd, Hs.root o s'.hs, (s.sp o P).root o DomainTagNumber.sp⟩]⟩ := by
  show (arch o P Hs ch).push o P Hs b = _
  unfold Arch.push; rw [e, a, List.append_nil]
theorem Chain.arch (c : Chain o P Hs ch s) : (arch o P Hs ch).st = s ∧ (arch o P Hs ch).views = views o P ch ∧
    (arch o P Hs ch).leaves = leaves o P ch := by
  induction c with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ a ih => rw [arch_cons ih.1 a, views_cons, leaves_cons, ih.2.1, ih.2.2]; exact ⟨rfl, rfl, rfl⟩
theorem Chain.spec (hP : P.Ok) (law : Sound o P Hs) (c : Chain o P Hs ch s) :
    Spec o P Hs (views o P ch) (ChainCircuits.arch o P Hs ch).ancs s := by
  induction c with
  | nil => exact Spec.init
  | cons c a ih =>
    obtain ⟨_, _, hs, e, rfl⟩ := (ih.apply_iff hP law).1 a
    rw [arch_cons c.arch.1 a, views_cons]
    exact ih.next hP law (ih.apply_inv hP law a).2.1 e
theorem Chain.det (c : Chain o P Hs ch s) (c' : Chain o P Hs ch s') : s = s' := c.arch.1.symm.trans c'.arch.1
theorem Chain.suffix {l} (c : Chain o P Hs (l ++ ch) s) : ∃ s0, Chain o P Hs ch s0 ∧
    (ChainCircuits.arch o P Hs ch).ancs <+: (ChainCircuits.arch o P Hs (l ++ ch)).ancs := by
  induction l generalizing s with
  | nil => exact ⟨s, c, List.prefix_refl _⟩
  | cons b l ih =>
    cases c with
    | cons c a =>
      obtain ⟨s0, c0, p⟩ := ih c
      refine ⟨s0, c0, p.trans ?_⟩
      rw [List.cons_append, arch_cons (ch := l ++ ch) c.arch.1 a]; exact List.prefix_append _ _
theorem Chain.room (hP : P.Ok) (law : Sound o P Hs) (c : Chain o P Hs ch s) : ∀ l ∈ leaves o P ch, l.length ≤ 2 ^ P.dI := by
  induction c with
  | nil => simp [leaves]
  | cons c a ih =>
    simp only [leaves_cons, List.mem_append, List.mem_singleton]
    rintro l (m | rfl)
    · exact ih l m
    · simpa using Nat.le_trans ((c.spec hP law).apply_inv hP law a).2.2 hP.room.2

theorem filter_split {α : Type} (p : α → Bool) (l : List α) (h : l.Pairwise fun a b => p b = true → p a = true) :
    l.filter p ++ l.filter (fun a => !p a) = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have h := List.pairwise_cons.1 h
    cases c : p a
    · have : ∀ b ∈ r, p b = false := fun b m => by cases q : p b; rfl; simpa [c] using h.1 b m q
      rw [List.filter_eq_nil_iff.2 (by simpa [c] using this), List.filter_eq_self.2 (by simpa [c] using this)]; rfl
    · simp [c, ih h.2]
theorem Ancs.sorted (h : Ancs o P Hs vs as) : as.Pairwise fun a b => a.n < b.n :=
  List.pairwise_iff_getElem.2 fun i j hi hj l => by
    rw [(h.opn i _ (List.getElem?_eq_getElem hi)).1, (h.opn j _ (List.getElem?_eq_getElem hj)).1]; exact l
/-- undo inverts apply, seams included -/
theorem Spec.undo (hP : P.Ok) (law : Law o P Hs) (h : Spec o P Hs vs as s) (a : apply o P Hs s b ms = .ok s') :
    undo Hs s' (mark P Hs s) = s := by
  obtain ⟨_, _, hs, e, rfl⟩ := (h.apply_iff hP law.toSound).1 a
  have u := law.undo h.run (h.apply_inv hP law.toSound a).2.1 e
  rw [← h.n] at u
  simp only [ChainCircuits.undo, mark, ChainCircuits.nextSt, u, List.tail_cons]
  rw [filter_split]
  rw [h.ancs, List.pairwise_reverse, List.pairwise_map]
  refine (h.anc.sorted.filter _).imp fun {a b} l q => ?_
  have := law.mono (P.x_mono (Nat.le_of_lt l)); simp at q ⊢; omega

/-! Lifts. -/
variable (o P) in
def ancC (e : U) (rt hr sp : W) : Call W := (DomainTagNumber.an, [(val o).n e, rt, hr, sp])
variable (o P) in
def liftC (ls : List (LWit W U Bool)) : List (Call W) :=
  ls.flatMap fun l => ancC o l.e l.rt l.hr l.sp :: climbCalls o DomainTagNumber.sp l.low l.path
variable (o P) in
/-- native calls: every anchor word and every sp tree -/
def ancsC (as : List (Anc W)) : List (Call W) :=
  as.flatMap fun a => ancC o (.ofNat (P.x a.n)) a.rt a.hr a.sp ::
    (DomainTagNumber.sp, [root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as a.n), root o DomainTagNumber.sp (P.lgE + 1) (spOf o P as a.n)]) ::
    (rootCalls o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as a.n) ++ rootCalls o DomainTagNumber.sp (P.lgE + 1) (spOf o P as a.n))
theorem ancOf_eq (hP : P.Ok) (e rt hr sp) : ancOf (val o) P e rt hr sp = o.H DomainTagNumber.an [(val o).n e, rt, hr, sp] := by
  simp [ancOf, uN, hP.on, val]
theorem lift_ok (hP : P.Ok) {a} {l : LWit W U Bool} : P.ok (Lift (val o) P a l) = true ↔
    a = ancOf (val o) P l.e l.rt l.hr l.sp ∧ (val o).climb DomainTagNumber.sp l.low l.path = l.sp := by
  simp [Par.ok, Lift, hP.on, Chk.ok, Alg.tt, show (val o).cB true = true from rfl]
theorem unlift_cons {a r a'} {l : LWit W U Bool} : unlift o P a (l :: r) = some a' ↔
    l.path.length = P.lgE + 2 ∧ P.ok (Lift (val o) P a l) = true ∧ unlift o P l.low r = some a' := by
  simp [unlift, and_assoc]
theorem mem_sp (h : Ancs o P Hs vs as) {n w} (m : w ∈ oldOf o P as n ∨ w ∈ spOf o P as n) :
    ∃ n' < n, ∃ an', as[n']? = some an' ∧ w = an'.word o P := by
  simp only [spOf, oldOf, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
  rcases m with ⟨y, ⟨m, e⟩, rfl⟩ | ⟨y, ⟨m, _⟩, rfl⟩
  · exact ⟨y.n, Nat.lt_of_not_le fun q => by have := P.x_mono q; omega, y, h.idx m, rfl⟩
  · exact ⟨y.n, mem_take_n (fun i an e => (h.opn i an e).1) m, y, h.idx (List.mem_of_mem_take m), rfl⟩
theorem climb_in {D t d xs x} {p : Path W Bool} (n : NC o.H (zero o) D) (a : climbCalls o t x p ⊆ D)
    (b : rootCalls o t d xs ⊆ D) (hl : p.length = d) (h : (val o).climb t x p = root o t d xs) (nz : x ≠ zero o) : x ∈ xs := by
  have g := (climb_unique o n a b hl h).1
  rw [List.getD_eq_getElem?_getD] at g
  cases c : xs[ofBits (p.map (·.1))]? with
  | none => rw [c] at g; exact (nz g).elim
  | some y => rw [c] at g; exact g ▸ List.mem_of_getElem? c
theorem unlift_sound (hP : P.Ok) {D} (nc : NC o.H (zero o) D) (h : Ancs o P Hs vs as) (hD : ancsC o P as ⊆ D) {a} (nz : a ≠ zero o)
    {ls} {n : Nat} {an : Anc W} (hl : liftC o ls ⊆ D) (e : as[n]? = some an) (u : unlift o P (an.word o P) ls = some a) :
    ∃ n' ≤ n, ∃ an' : Anc W, as[n']? = some an' ∧ a = an'.word o P := by
  induction ls generalizing n an with
  | nil => cases u; exact ⟨n, Nat.le_refl _, an, e, rfl⟩
  | cons l r ih =>
    obtain ⟨len, ok, u⟩ := unlift_cons.1 u
    obtain ⟨k1, k2⟩ := (lift_ok hP).1 ok
    have hr : liftC o r ⊆ D := fun c m => hl (by simp only [liftC, List.flatMap_cons]; exact List.mem_append_right _ m)
    have h1 : ∀ c ∈ ancC o l.e l.rt l.hr l.sp :: climbCalls o DomainTagNumber.sp l.low l.path, c ∈ D :=
      fun c m => hl (List.mem_flatMap.2 ⟨l, .head _, m⟩)
    have h2 := fun c m => hD (List.mem_flatMap.2 ⟨an, List.mem_of_getElem? e, show c ∈ _ from m⟩)
    have ⟨o1, _, _, o4⟩ := h.opn n an e
    rw [Anc.word, ancOf_eq hP, ancOf_eq hP] at k1
    have q : an.sp = l.sp := by have := (nc.args (h2 _ (.head _)) (h1 _ (.head _)) k1).2; simp_all
    have lz : l.low ≠ zero o := by
      cases r with
      | nil => cases u; exact nz
      | cons l' r =>
        rw [((lift_ok hP).1 (unlift_cons.1 u).2.1).1, ancOf_eq hP]
        exact nc.ne (hr (List.mem_flatMap.2 ⟨l', .head _, .head _⟩))
    obtain ⟨p, ⟨b, y⟩, pe⟩ := (List.eq_nil_or_concat l.path).resolve_left fun e => by simp [e] at len
    rw [List.concat_eq_append] at pe
    have h3 : climbCalls o DomainTagNumber.sp l.low (p ++ [(b, y)]) ⊆ D := fun c m => h1 c (.tail _ (pe ▸ m))
    simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq] at h3
    rw [pe, climb_app, ← q, o4, spW] at k2
    rw [o1] at h2
    have pl : p.length = P.lgE + 1 := by simpa [pe] using len
    have top := h3.2 (.head _)
    have m : l.low ∈ oldOf o P as n ∨ l.low ∈ spOf o P as n := by
      split at k2
      · cases b <;> exact (nc.ne top k2).elim
      · cases b
        · exact .inl (climb_in nc h3.1 (fun c m => h2 c (.tail _ (.tail _ (List.mem_append_left _ m)))) pl
            (List.cons.inj (nc.args top (h2 _ (.tail _ (.head _))) k2).2).1 lz)
        · exact .inr (climb_in nc h3.1 (fun c m => h2 c (.tail _ (.tail _ (List.mem_append_right _ m)))) pl
            (List.cons.inj (List.cons.inj (nc.args top (h2 _ (.tail _ (.head _))) k2).2).2).1 lz)
    obtain ⟨n1, l1, a1, e1, w1⟩ := mem_sp h m
    obtain ⟨n2, l2, a2, e2, w2⟩ := ih hr e1 (w1 ▸ u)
    exact ⟨n2, by omega, a2, e2, w2⟩
theorem Ancs.filter_len (h : Ancs o P Hs vs as) (p : Anc W → Bool) (lo hi) (hp : ∀ y ∈ as, p y = true → lo ≤ y.n ∧ y.n < hi) :
    (as.filter p).length ≤ hi - lo := by
  have s := h.sorted; clear h
  induction as generalizing lo with
  | nil => simp
  | cons a r ih =>
    have s := List.pairwise_cons.1 s
    rw [List.filter_cons]; split
    · next c =>
      have := hp a (.head _) c
      have := ih (a.n + 1) (fun y m q => ⟨s.1 y m, (hp y (.tail _ m) q).2⟩) s.2
      simp; omega
    · exact ih lo (fun y m => hp y (.tail _ m)) s.2
theorem Ancs.oldlen (hP : P.Ok) (h : Ancs o P Hs vs as) (n) : (oldOf o P as n).length ≤ 2 ^ (P.lgE + 1) := by
  have := h.filter_len (fun y => P.x y.n + 1 = P.x n) ((P.x n - 1) * P.E) ((P.x n - 1 + 1) * P.E + P.lag + 1) fun y _ c => by
    have := P.x_lo y.n; have := P.x_hi y.n; rw [← of_decide_eq_true c]; simp only [Nat.add_sub_cancel]; omega
  have := hP.lag; rw [oldOf, List.length_map]; rw [Nat.add_mul] at *; unfold Par.E at *; omega
/-- whatever lift a stranger builds is valid, -/
theorem lift_valid {X} (hP : P.Ok) {a : Arch W X} (h : Ancs o P Hs vs a.ancs) {n0 n w} (g : a.lift o P n0 n = some w) :
    ∃ a0 an, a.ancs[n0]? = some a0 ∧ a.ancs[n]? = some an ∧ n0 < n ∧ w.low = a0.word o P ∧
      ∀ r, unlift o P (an.word o P) (w :: r) = unlift o P (a0.word o P) r := by
  have key : ∀ (L : List (Anc W)) (i : Nat) (b : Anc W), L.length ≤ 2 ^ (P.lgE + 1) → L[i]? = some b → (val o).climb DomainTagNumber.sp (b.word o P)
      (pathOf o DomainTagNumber.sp (P.lgE + 1) (L.map (·.word o P)) i) = root o DomainTagNumber.sp (P.lgE + 1) (L.map (·.word o P)) := fun L i b l e => by
    have := (List.getElem?_eq_some_iff.1 e).1
    have c := climb_pathOf o DomainTagNumber.sp (P.lgE + 1) (L.map (·.word o P)) i (by simpa) (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_map, e] at c
  have l1 := h.splen hP n; have l2 := h.oldlen hP n
  rw [spOf, List.length_map] at l1; rw [oldOf, List.length_map] at l2
  unfold Arch.lift at g
  obtain ⟨an, e, g⟩ := Option.bind_eq_some_iff.1 g
  have ⟨o1, _, _, o4⟩ := h.opn n an e
  have fin : ∀ (L : List (Anc W)) (i : Nat) (b : Anc W) (q : Path W Bool), L.findIdx? (·.n = n0) = some i → L[i]? = some b → b ∈ a.ancs → b.n < n →
      q.length = P.lgE + 2 → (n ≠ 0 → (val o).climb DomainTagNumber.sp (b.word o P) q = spW o P a.ancs n) →
      w = ⟨b.word o P, .ofNat (P.x n), an.rt, an.hr, an.sp, q⟩ → ∃ a0 an, a.ancs[n0]? = some a0 ∧ a.ancs[n]? = some an ∧
      n0 < n ∧ w.low = a0.word o P ∧ ∀ r, unlift o P (an.word o P) (w :: r) = unlift o P (a0.word o P) r :=
      fun L i b q f e' m lt ql c we => by
    obtain ⟨hi, pi, _⟩ := List.findIdx?_eq_some_iff_getElem.1 f
    have bn : b.n = n0 := by rw [← (List.getElem?_eq_some_iff.1 e').2]; exact of_decide_eq_true pi
    refine ⟨b, an, bn ▸ h.idx m, e, bn ▸ lt, we ▸ rfl, fun r => ?_⟩
    subst we
    rw [unlift, if_pos]
    rw [Bool.and_eq_true, lift_ok hP]
    exact ⟨by simp [ql], by rw [Anc.word, o1], by rw [o4]; exact c (by omega)⟩
  by_cases x : P.x n0 = P.x n <;> simp only [x, ite_true, ite_false, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at g <;>
    obtain ⟨i, f, b, e', g⟩ := g <;> have m := List.mem_filter.1 (List.mem_of_getElem? e')
  · refine fin _ i b _ f e' (List.mem_of_mem_take m.1) (mem_take_n (fun i an e => (h.opn i an e).1) m.1) (by simp) (fun z => ?_) g.symm
    rw [climb_app, key _ i b (by omega) e', spW, if_neg z]; simp [Alg.climb, val, oldOf, spOf]
  · refine fin _ i b _ f e' m.1 (Nat.lt_of_not_le fun q => ?_) (by simp) (fun z => ?_) g.symm
    · have := P.x_mono q; have := of_decide_eq_true m.2; omega
    · rw [climb_app, key _ i b l2 e', spW, if_neg z]; simp [Alg.climb, val, oldOf, spOf, x]
/-- and it can build one from any earlier anchor of the same index or the one before -/
theorem lift_some {X} {a : Arch W X} (h : Ancs o P Hs vs a.ancs) {n0 n} (l : n0 < n) (ln : n ≤ vs.length)
    (x : P.x n ≤ P.x n0 + 1) : (a.lift o P n0 n).isSome = true := by
  have := h.len
  have e0 := List.getElem?_eq_getElem (show n0 < a.ancs.length by omega)
  have n0e := (h.opn _ _ e0).1
  have key : ∀ (L : List (Anc W)) (f : Nat → Anc W → LWit W U Bool), a.ancs[n0] ∈ L →
      ((L.findIdx? (·.n = n0)).bind fun i => L[i]?.bind fun b => some (f i b)).isSome = true := fun L f m => by
    cases q : L.findIdx? (·.n = n0) with
    | none => have := List.findIdx?_eq_none_iff.1 q _ m; simp [n0e] at this
    | some i => simp [(List.findIdx?_eq_some_iff_getElem.1 q).1]
  have := P.x_mono (Nat.le_of_lt l)
  unfold Arch.lift
  by_cases c : P.x n0 = P.x n <;>
    simp only [c, ite_true, ite_false, bind, pure, List.getElem?_eq_getElem (show n < a.ancs.length by omega), Option.bind_some]
  · exact key _ _ (List.mem_filter.2 ⟨List.mem_of_getElem? (i := n0) (by rw [List.getElem?_take, if_pos l, e0]), by simp [n0e, c]⟩)
  · exact key _ _ (List.mem_filter.2 ⟨List.getElem_mem _, by simp [n0e]; omega⟩)
/-- paths: a leaf below anchor n is found, climbs to rt, and its upper height bits give the epoch of its block -/
theorem find_complete {X} {a : Arch W X} (hv : a.views.map (·.root) = a.leaves.map (root o DomainTagNumber.nd P.dI))
    (room : ∀ l ∈ a.leaves, l.length ≤ 2 ^ P.dI) {n x} (hn : n ≤ 2 ^ P.dH) :
    (∀ p, a.find o P n x = some p → p.length = P.dI + P.dH ∧
      (val o).climb DomainTagNumber.nd x p = root o DomainTagNumber.nd P.dH ((a.views.take n).map (·.root)) ∧
      ∃ h < n, x ∈ a.leaves.getD h [] ∧ ofBits ((p.drop (P.dI + P.lgE)).map (·.1)) = h / P.E) ∧
    ((∃ l ∈ a.leaves.take n, x ∈ l) → (a.find o P n x).isSome = true) := by
  unfold Arch.find
  cases q : (a.leaves.take n).findIdx? (·.contains x) with
  | none => exact ⟨by simp, fun ⟨l, m, c⟩ => by have := List.findIdx?_eq_none_iff.1 q l m; simp [c] at this⟩
  | some h =>
    refine ⟨fun p e => ?_, fun _ => rfl⟩
    obtain rfl := Option.some.inj e
    obtain ⟨hi, pi, _⟩ := List.findIdx?_eq_some_iff_getElem.1 q
    have ⟨h1, h2⟩ : h < n ∧ h < a.leaves.length := by simp at hi; omega
    have g : a.leaves.getD h [] = a.leaves[h] := by simp [List.getD_eq_getElem?_getD, h2]
    have m : x ∈ a.leaves[h] := by simpa using pi
    have i1 := List.idxOf_lt_length_of_mem m
    have i2 := room _ (List.getElem_mem h2)
    have c1 := climb_pathOf o DomainTagNumber.nd P.dI a.leaves[h] _ i1 (by omega)
    have c2 := climb_pathOf o DomainTagNumber.nd P.dH ((a.views.take n).map (·.root)) h (by rw [List.map_take, hv]; simp; omega) (by omega)
    rw [g]
    refine ⟨by simp, ?_, h, h1, g ▸ m, ?_⟩
    · rw [climb_app, ← c2]; congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1, List.getElem_idxOf] at c1
      rw [List.map_take, hv]; simpa [List.getD_eq_getElem?_getD, h1, h2] using c1
    · rw [← List.drop_drop, List.drop_left' (by simp), ofBits_eq, idx_drop, ← ofBits_eq, bits_pathOf _ _ _ _ _ (by omega)]; rfl
end LedgerRules.ChainCircuits
