import LargeFew.Proof.Wire.Locks.Defs

/-! # With keys, rows and streams fixed: the tables of the true locks and of the late ones -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds coupled_unif)
open MoulinCores.Wire.Locks (Reads)
open MoulinCores.Wire.Pads (ro_eq)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer) (g : (c : Cell R) → c.Val) {α : Type}

abbrev law (q : OnC R α) (T : Cells R) : PMF (α × Cells R) := lawWith (mix Cell.law Soft g) q T
abbrev hashAt (z : Hash R) : Cell R := .table (.hash z)
def sig (v : View p) (i : ℕ) (l : p.Signer) (b : Bool) : R.K := g (.table (.sigma v i l b))
def xiOf (v : View p) (l : p.Signer) : Xi R.w R.s := g (.table (.xi v l))
def trueChain (v : View p) (i : ℕ) (j : p.Signer) : Chain R := ((List.range i).map fun n => (xiOf g (home v n) j, sig g (home v n) n j false), xiOf g v j)
/-- The call is at a true point. -/
def Real : Hash R → Prop | .commit .. => False | .body v i j k => k = trueChain g v i j | .lock v i j k | .tell v i j k => k = sig g v i j true
def Guess.Holds : Guess R → Prop | xi v l k => k = xiOf g v l | sigma v i l b k => k = sig g v i l b
def Bad (log : List (Guess R)) : Prop := ∃ q ∈ log, q.Holds g
def restOf (y : p.Helper → Wires R) (x : p.Req) : Slot R → Rows R := weigh x ∅ fun a => if a ∈ C then (y a).rows 0 else g (.table (.rows x)) a
def whole (J : Job R) (v : View p) (i : ℕ) : Vec 5 Fq :=
  modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1)
/-- The true response. -/
def share (J : Job R) (v : View p) (i : ℕ) : p.Signer → Vec 5 Fq := shared Cs v (whole J v i - response (restOf C g J.named.points v.list.coin.1) v i)
  fun l => response (weigh v.list.coin.1 C (g (.table (.streams v.list.coin.1)) · l)) v i
def Gone (B : Rec R) (v : View p) (i : ℕ) (j : p.Signer) : Prop := j ∈ B.who v ∧ Answers v i ∧ ∃ J ∈ B.jobs v.list.coin.1, ¬ J.Live v i
def Exempt (B : Rec R) (T' : Cells R) : Hash R → Prop
  | .body v i j k => k = trueChain g v i j ∧ Gone B v i j
  | .lock v i j k => k = sig g v i j true ∧ T' (.table (.ahead v i j)) ≠ none
  | _ => False
def Own (B : Rec R) : Hash R → Prop
  | .body v i j k => j ∈ B.who v ∨ ∀ q ∈ guesses (.body v i j k), Opened Cs B q.key
  | .tell .. => True
  | _ => False
structure Tabs (B : Rec R) (set : View p × ℕ × p.Signer × R.K → Option (Vec 5 Fq)) (T T' : Cells R) : Prop where
  same : ∀ z, ¬ Exempt g B T' z → T (hashAt z) = T' (hashAt z)
  ahead : ∀ v i j a, T' (.table (.ahead v i j)) = some a → ∃ J ∈ B.jobs v.list.coin.1, T (hashAt (.lock v i j (sig g v i j true))) = some (a - share C Cs g J v i j)
  set : ∀ v i j k y, set (v, i, j, k) = some y → k = sig g v i j true ∧ T (hashAt (.lock v i j k)) = some y
  asked : ∀ z, T' (hashAt z) ≠ none → Real g z → Own Cs B z

variable {C Cs g} {B B' : Rec R} {T T' : Cells R} {set} {z : Hash R} {v : View p} {i : ℕ} {j : p.Signer} {J : Job R}
theorem law_cell {c : Cell R} (h : ¬ Soft c) : law g (cell c) T = .pure (g c, T) := by rw [law, cell, lawWith_call, mix_hard h]
theorem law_soft {c : Cell R} (h : Soft c) : law g (cell c) T = ro Cell.law c T := by rw [law, cell, lawWith_call, mix_soft h]
theorem law_seq {β : Type} (q : OnC R α) (f : α → OnC R β) : law g (q >>= f) T = (law g q T).bind fun r => law g (f r.1) r.2 := lawWith_seq ..
theorem law_map {β : Type} (q : OnC R α) (f : α → β) : law g (f <$> q) T = (law g q T).map fun r => (f r.1, r.2) := lawWith_map ..
theorem onC_look (c : Table R) : onC (look c) = cell (.table c) := via_call ..
theorem onC_seq {β : Type} (q : Bare R α) (f : α → Bare R β) : onC (q >>= f) = onC q >>= fun a => onC (f a) := via_bind ..
theorem onC_map {β : Type} (q : Bare R α) (f : α → β) : onC (f <$> q) = f <$> onC q := via_map ..
theorem law_hard_seq {β : Type} (c : Cell R) (h : ¬ Soft c) (f : c.Val → OnC R β) : law g (cell c >>= f) T = law g (f (g c)) T := by
  rw [law_seq, law_cell h, PMF.pure_bind]
theorem law_soft_seq {β : Type} (c : Cell R) (h : Soft c) (f : c.Val → OnC R β) :
    law g (cell c >>= f) T = (ro Cell.law c T).bind fun r => law g (f r.1) r.2 := by rw [law_seq, law_soft h]
theorem law_chain : law g (onC (chain v i j)) T = .pure (trueChain g v i j, T) := by
  have m (l : List ℕ) : law g (onC (l.mapM fun n => do pure (← look (.xi (home v n) j), ← look (.sigma (home v n) n j false)))) T =
      .pure (l.map fun n => (xiOf g (home v n) j, sig g (home v n) n j false), T) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have one : law g (onC (do pure (← look (.xi (home v a) j), ← look (.sigma (home v a) a j false)))) T =
          .pure ((xiOf g (home v a) j, sig g (home v a) a j false), T) :=
        (law_hard_seq (.table (.xi (home v a) j)) id _).trans (law_hard_seq (.table (.sigma (home v a) a j false)) id _)
      rw [List.mapM_cons, onC_seq, law_seq]
      erw [one]; rw [PMF.pure_bind, onC_seq, law_seq]
      erw [ih]; exact PMF.pure_bind ..
  rw [chain, onC_seq, law_seq]
  erw [m]; rw [PMF.pure_bind]
  exact law_hard_seq (.table (.xi v j)) id _
theorem law_tell : law g (ownTrue (.tell v i j)) T = ro Cell.law (hashAt (.tell v i j (sig g v i j true))) T :=
  (law_hard_seq (.table (.sigma v i j true)) id _).trans ((congrArg (law g · T) (onC_look _)).trans (law_soft trivial))
theorem law_body : law g (ownTrue (.body v i j)) T = ro Cell.law (hashAt (.body v i j (trueChain g v i j))) T := by
  rw [ownTrue, onC_seq, law_seq, law_chain, PMF.pure_bind]
  exact (congrArg (law g · T) (onC_look _)).trans (law_soft trivial)
theorem keys_eq {k : Chain R} (s : k.1.length = i) : (guesses (.body v i j k)).map Guess.key = chainKeys v i j := by
  have (l : List (Xi R.w R.s × R.K)) (n : ℕ) : (((l.zipIdx n).flatMap fun x => [Guess.xi (home v x.2) j x.1.1, .sigma (home v x.2) x.2 j false x.1.2]).map Guess.key) =
      (List.range' n l.length).flatMap fun n => [KeyAt.xi (home v n) j, .sigma (home v n) n j false] := by
    induction l generalizing n with
    | nil => rfl
    | cons a l ih => simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih, List.length_cons, List.range'_succ]; rfl
  rw [guesses, List.map_cons, this, s, chainKeys, List.range_eq_range']; rfl
theorem real_iff : Real g z ↔ Shaped z ∧ ∀ q ∈ guesses z, q.Holds g := by
  cases z with
  | commit => simp [Real, Shaped]
  | lock | tell => simp [Real, Shaped, guesses, Guess.Holds]
  | body v i j k =>
    obtain ⟨l, ξ⟩ := k
    simp only [Real, Shaped, guesses, List.forall_mem_cons, trueChain, Prod.mk.injEq, List.mem_flatMap, Guess.Holds]
    refine ⟨fun ⟨a, b⟩ => ⟨by simp [a], b, ?_⟩, fun ⟨a, b, c⟩ => ⟨List.ext_getElem (by simp [a]) fun n h _ => ?_, b⟩⟩
    · rintro q ⟨⟨x, n⟩, m, m'⟩
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 m)
      simp only [a, List.getElem_map, List.getElem_range] at e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m'
      rcases m' with rfl | rfl <;> simp [← e]
    · have m : (l[n], n) ∈ l.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (by simp [h])
      have c₁ := c _ ⟨_, m, List.mem_cons_self⟩
      have c₂ := c _ ⟨_, m, List.mem_cons_of_mem _ List.mem_cons_self⟩
      simp only [List.getElem_map, List.getElem_range]
      exact Prod.ext c₁ c₂
theorem shut_some {q} (e : shut Cs B z = some q) : q ∈ guesses z ∧ ¬ Opened Cs B q.key := by
  unfold shut at e; split_ifs at e
  exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem shut_none (s : Shaped z) (e : shut Cs B z = none) : ∀ q ∈ guesses z, Opened Cs B q.key := fun q m => by
  rw [shut, if_pos s] at e; simpa using List.find?_eq_none.1 e q m
/-- A dead body is not open. -/
theorem dead_shut (s : Sound R v) (e : B.jobs v.list.coin.1 = some J) (a : Answers v i) (d : ¬ J.Live v i) {k : Chain R} (len : k.1.length = i) :
    ¬ ∀ q ∈ guesses (.body v i j k), Opened Cs B q.key := fun all => by
  obtain ⟨c, m, n⟩ := dead_key (Cs := Cs) s e a d j
  rw [← keys_eq len] at m
  obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
  exact n (all q m')

theorem Tabs.mono (h : Tabs C Cs g B set T T') (l : Later B B') : Tabs C Cs g B' set T T' := by
  refine ⟨fun z n => h.same z fun e => n ?_, fun v i j a e => ?_, h.set, fun z n r => ?_⟩
  · cases z with
    | body v i j k => obtain ⟨a, b, c, J, d, f⟩ := e; exact ⟨a, l.who _ b, c, J, l.jobs _ _ d, f⟩
    | _ => exact e
  · obtain ⟨J, a, b⟩ := h.ahead v i j a e; exact ⟨J, l.jobs _ _ a, b⟩
  · have := h.asked z n r
    cases z with
    | body v i j k => exact this.imp (l.who _ ·) fun a q m => (a q m).mono l
    | _ => exact this
theorem hash_ne {z' : Hash R} (e : z' ≠ z) (T : Cells R) (y) : update T (hashAt z) y (hashAt z') = T (hashAt z') := update_of_ne (fun c => e (by cases c; rfl)) _ T
/-- A write at one point of Hash, which was empty or held this value on the left. -/
theorem Tabs.write (h : Tabs C Cs g B set T T') (y y' : z.Val) (old : ∀ w, T (hashAt z) = some w → w = y) (e : y = y' ∨ Exempt g B T' z) (own : Real g z → Own Cs B z) :
    Tabs C Cs g B set (update T (hashAt z) (some y)) (update T' (hashAt z) (some y')) := by
  have keep {z' w} (a : T (hashAt z') = some w) : update T (hashAt z) (some y) (hashAt z') = some w := by
    by_cases c : z' = z
    · subst c; rw [update_self, old w a]
    · rw [hash_ne c, a]
  have ex (z') : Exempt g B (update T' (hashAt z) (some y')) z' ↔ Exempt g B T' z' := by
    cases z' <;> simp only [Exempt]
    rw [update_of_ne (by nofun)]
  refine ⟨fun z' n => ?_, fun v i j a d => ?_, fun v i j k w d => ⟨(h.set v i j k w d).1, keep (h.set v i j k w d).2⟩, fun z' n r => ?_⟩
  · rw [ex] at n
    by_cases c : z' = z
    · subst c; rw [update_self, update_self, e.resolve_right n]
    · rw [hash_ne c, hash_ne c, h.same z' n]
  · rw [update_of_ne (by nofun)] at d
    obtain ⟨J, a, b⟩ := h.ahead v i j a d; exact ⟨J, a, keep b⟩
  · by_cases c : z' = z
    · exact c ▸ own (c ▸ r)
    · exact h.asked z' (hash_ne c T' _ ▸ n) r
/-- A read at a point where both tables agree. -/
theorem Tabs.read (h : Tabs C Cs g B set T T') (e : T (hashAt z) = T' (hashAt z)) (own : Real g z → Own Cs B z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs C Cs g B set r.2 r'.2 ∧ ∀ z' ≠ z, r.2 (hashAt z') = T (hashAt z') ∧ r'.2 (hashAt z') = T' (hashAt z')) 1 0
      (ro Cell.law (hashAt z) T) (ro Cell.law (hashAt z) T') := by
  rw [ro_eq, ro_eq, ← e]
  refine coupled_maps _ fun y hy => ⟨rfl, h.write y y (fun w a => ?_) (.inl rfl) own, fun z' c => ⟨hash_ne c .., hash_ne c ..⟩⟩
  rw [a] at hy; exact ((PMF.mem_support_pure_iff ..).1 hy).symm
/-- The stream of a lock, and the response that is drawn ahead. -/
theorem Tabs.lock (h : Tabs C Cs g B set T T') (e : B.jobs v.list.coin.1 = some J) :
    Coupled (fun r r' => (r.1 : Vec 5 Fq) = r'.1 - share C Cs g J v i j ∧ Tabs C Cs g B set r.2 r'.2 ∧ r.2 (hashAt (.lock v i j (sig g v i j true))) = some r.1) 1 0
      (ro Cell.law (hashAt (.lock v i j (sig g v i j true))) T) (ro Cell.law (.table (.ahead v i j)) T') := by
  rcases d : T' (.table (.ahead v i j)) with _ | a
  · have n : T (hashAt (.lock v i j (sig g v i j true))) = none :=
      (h.same (.lock v i j _) fun x => x.2 d).trans (by_contra fun c => h.asked (.lock v i j _) c rfl)
    rw [ro_none _ n, ro_none _ d]
    refine Coupled.map ((coupled_unif (Equiv.addRight (share C Cs g J v i j))).mono ?_ le_rfl le_rfl)
    rintro y _ rfl
    dsimp only
    have keep {z' w} (a : T (hashAt z') = some w) : update T (hashAt (.lock v i j (sig g v i j true))) (some y) (hashAt z') = some w := by
      rw [hash_ne (by rintro rfl; rw [n] at a; cases a), a]
    refine ⟨by simp, ⟨fun z' c => ?_, fun v' i' j' a c => ?_, fun v i j k w d => ⟨(h.set v i j k w d).1, keep (h.set v i j k w d).2⟩, fun z' c r => ?_⟩, update_self (hashAt _) _ T⟩
    · have ne : z' ≠ .lock v i j (sig g v i j true) := by rintro rfl; exact c ⟨rfl, by simp⟩
      rw [hash_ne ne, update_of_ne (by nofun)]
      refine h.same z' fun x => c ?_
      cases z' with
      | lock v' i' j' k =>
        refine ⟨x.1, ?_⟩
        by_cases q : Cell.table (R := R) (.ahead v' i' j') = .table (.ahead v i j)
        · cases q; simp
        · rw [update_of_ne q]; exact x.2
      | _ => exact x
    · by_cases q : Cell.table (R := R) (.ahead v' i' j') = .table (.ahead v i j)
      · cases q
        rw [update_self] at c; cases c
        exact ⟨J, e, (update_self ..).trans (by simp)⟩
      · rw [update_of_ne q] at c
        obtain ⟨J', a, b⟩ := h.ahead _ _ _ a c; exact ⟨J', a, keep b⟩
    · rw [update_of_ne (by nofun)] at c; exact h.asked z' c r
  · obtain ⟨J', e', b⟩ := h.ahead v i j a d
    cases e.symm.trans e'
    rw [ro_some _ b, ro_some _ d]; exact Coupled.pure ⟨rfl, h, b⟩
theorem Tabs.put (h : Tabs C Cs g B set T T') {y} (e : T (hashAt (.lock v i j (sig g v i j true))) = some y) :
    Tabs C Cs g B (update set (v, i, j, sig g v i j true) (some y)) T T' := ⟨h.same, h.ahead, fun v' i' j' k w d => by
  rw [update_apply] at d; split_ifs at d with c
  · cases c; cases d; exact ⟨rfl, e⟩
  · exact h.set _ _ _ _ _ d, h.asked⟩

/-- The bodies of j, where those that meet D are dead and move by d. -/
theorem Tabs.bodies (h : Tabs C Cs g B set T T') (m : j ∈ B.who v) (d : Fin 16 → p.Signer → Bool → R.K)
    (eq : ∀ i : Fin 16, T (hashAt (.body v i j (trueChain g v i j))) = T' (hashAt (.body v i j (trueChain g v i j))))
    (new : ∀ i : Fin 16, Answers v i → d i ≠ 0 → Gone B v i j ∧ T' (hashAt (.body v i j (trueChain g v i j))) = none) :
    Coupled (fun r r' => r.1 = r'.1 + (only v (0, 0, 0, d), 0) ∧ Tabs C Cs g B set r.2 r'.2) 1 0 (law g (bodiesBy ownTrue v j) T) (law g (bodiesBy ownTrue v j) T') := by
  simp only [bodiesBy, law_seq]
  refine coupled_seq (coupled_each (fun k T₁ T₂ => Tabs C Cs g B set T₁ T₂ ∧ ∀ i : Fin 16, k ≤ i → T₁ (hashAt (.body v i j (trueChain g v i j))) =
      T₂ (hashAt (.body v i j (trueChain g v i j))) ∧ (Answers v i → d i ≠ 0 → T₂ (hashAt (.body v i j (trueChain g v i j))) = none))
    (fun i (a b : (p.Signer → Bool → R.K) × Tag) => a.2 = b.2 ∧ (Answers v i → a.1 = b.1 + d i)) (fun i T₁ T₂ ⟨t, pts⟩ => ?_)
    ⟨h, fun i _ => ⟨eq i, fun a b => (new i a b).2⟩⟩) fun r r' ⟨e, t, _⟩ => Coupled.pure ⟨?_, t⟩
  · split_ifs with a
    swap
    · exact Coupled.pure ⟨⟨rfl, fun c => (a c).elim⟩, t, fun i' c => pts i' (by omega)⟩
    rw [← law, ← law, law_seq, law_seq, law_tell, law_tell]
    refine coupled_seq (t.read (z := .tell v i j _) (t.same (.tell ..) id) fun _ => trivial) ?_
    rintro ⟨tag, T₃⟩ ⟨_, T₄⟩ ⟨rfl, t', off⟩
    dsimp only at t' off ⊢
    rw [law_map, law_map, law_body, law_body]
    have o (i' : Fin 16) := off (.body v i' j (trueChain g v i' j)) nofun
    have later {T₅ T₆ : Cells R} (off : ∀ z' ≠ Hash.body v i j (trueChain g v i j), T₅ (hashAt z') = T₃ (hashAt z') ∧ T₆ (hashAt z') = T₄ (hashAt z'))
        (i' : Fin 16) (c : i.val + 1 ≤ i') : T₅ (hashAt (.body v i' j (trueChain g v i' j))) = T₆ (hashAt (.body v i' j (trueChain g v i' j))) ∧
          (Answers v i' → d i' ≠ 0 → T₆ (hashAt (.body v i' j (trueChain g v i' j))) = none) := by
      obtain ⟨a, b⟩ := off (.body v i' j (trueChain g v i' j)) fun q => by injection q; omega
      rw [a, b, (o i').1, (o i').2]; exact pts i' (by omega)
    have here := (o i).1.trans ((pts i le_rfl).1.trans (o i).2.symm)
    by_cases z : d i = 0
    · exact Coupled.map ((t'.read here fun _ => .inl m).mono (fun r r' ⟨e, t, off⟩ => ⟨⟨by rw [e], fun _ => by rw [e, z, add_zero]⟩, t, later off⟩) le_rfl le_rfl)
    · have n := (o i).2.trans ((pts i le_rfl).2 a z)
      rw [ro_none _ n, ro_none _ (here.trans n), PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((coupled_unif (Equiv.subRight ((d i, 0) : (p.Signer → Bool → R.K) × Tag))).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact ⟨⟨by simp, fun _ => by simp⟩, t'.write (z := .body v i j _) _ _ (fun w c => by rw [here.trans n] at c; cases c) (.inr ⟨rfl, (new i a z).1⟩) fun _ => .inl m,
        later fun z' c => ⟨hash_ne c .., hash_ne c ..⟩⟩
  · refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) (funext fun i => by simp [(e i).1])
    · funext i; simp [only]
    · funext i; simp [only]
    · funext i; simp [only]
    · funext i o c
      simp only [only, Prod.snd_add, Prod.fst_add, Pi.add_apply]
      split_ifs with a
      · rw [(e i).2 a.1]; rfl
      · simp

end LargeFew.Wire.Locks
