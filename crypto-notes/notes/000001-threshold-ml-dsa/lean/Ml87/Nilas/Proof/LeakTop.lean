import Ml87.Nilas.Proof.LeakMoves
-- A copy of `Nilas.Proof.LeakTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The counts of `spread`, and the bounds of the game with Leak -/
noncomputable section
namespace Nilas.Leak
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α : Type}

/-! ## From a sound win to an honest win below -/
section Sound
variable (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) {K : List (I.PK × I.SK)} {U : ℕ}
theorem law_fetch (t : State P I) (ht : t.keys = copies U K) (hn : t.next = 0) : ∀ (l : List ℕ) (c : List ℕ), (∀ p ∈ l, p < K.length) →
    lawWith (answers γ a (copies U K)) (l.mapM fun p => (fun r => ((copies U K).map (·.1))[p]?.bind fun pk =>
      r.map fun r => (pk, r.1)) <$> (call (Move.corrupt p) : Below P I _)) { t with corrupt := c } =
      .pure (l.map (K[·]?), { t with corrupt := l.reverse ++ c })
  | [], c, _ => rfl
  | p :: l, c, h => by
    have hp := h p List.mem_cons_self
    have e : (copies U K)[p]? = some K[p] := by
      have := copies_get K hp U 0 (Nat.zero_le _)
      rwa [Nat.mul_zero, Nat.zero_add, List.getElem?_eq_getElem hp] at this
    rw [List.mapM_cons, lawWith_seq, lawWith_map, lawWith_call,
      answers_corrupt γ a _ (g := { t with corrupt := c }) (k := K[p]) (ht ▸ e), PMF.pure_map, PMF.pure_bind, lawWith_seq]
    rw [law_fetch t ht hn l (p :: c) fun q hq => h q (List.mem_cons_of_mem _ hq), PMF.pure_bind, lawWith_pure]
    simp [List.getElem?_map, e, List.getElem?_eq_getElem hp]
theorem all_keys (K : List α) : ((List.range K.length).map (K[·]?)).filterMap id = K := by
  have : (List.range K.length).map (K[·]?) = K.map some := List.ext_getElem? fun i => by
    by_cases h : i < K.length <;> simp [h]
  rw [this]; simp
theorem sound_last {out : Output I} {g : Seen P I} {s : Kept P I} {t : State P I} (h : Rel K U g s t) :
    ind (Sound γ U a out g) ≤ fixed γ (passesIf P I (honest P I) (a, out, t)) True := by
  rw [fixed_passes_honest]
  refine ind_mono fun ⟨T, nd, np, _, ℓ, nl, p, ⟨j, hj, k, hk, hc, hL, few⟩, r, er, hp, hv⟩ => ⟨T, nd, np, ℓ, ?_⟩
  subst hp
  have e : s.1.runs ℓ = none := by
    cases e : s.1.runs ℓ with
    | none => rfl
    | some y =>
      obtain ⟨e1, e2⟩ := h.taken ℓ y e
      rw [er] at e1; cases e1
      exact (e2.elim nl hc).elim
  obtain ⟨-, -, f3, f4⟩ := h.free ℓ r e er
  obtain ⟨n1, n2⟩ := h.numbered ℓ r er
  exact ⟨_, ⟨j, hj, k, by rw [h.below, number, copies_get K n2 U _ (n1.trans_le h.le), ← h.keys, hk], f4, hL,
    (h.log ℓ r.p _ _ n2).trans_lt few⟩, _, f3, rfl, hv⟩
theorem next_grows (x : Call P I) (g : Seen P I) : Leaves (fun r => g.1.next ≤ r.2.1.next) (host P I a x g) := by
  have onr {β : Type} (ℓ) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b β)) :
      Leaves (fun r => g.1.next ≤ r.2.next) (onRun P I ℓ g.1 f) :=
    (leaves_onRun (X := fun _ _ => True) ℓ g.1 fun _ => Hop.leaves_true _).mono fun y hy => by
      rcases hy with rfl | ⟨_, _, -, -, -, e⟩
      · exact le_rfl
      · rw [e]
  rcases x with x | ℓ
  swap
  · exact le_rfl
  refine Leaves.map _ ?_
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => le_rfl
  | offer p L i =>
    simp only [Nilas.host]; split
    · exact leaves_ite (fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => Nat.le_succ _) fun _ => le_rfl
    · exact le_rfl
  | «open» => exact onr ..
  | commit => exact leaves_seq _ fun _ => leaves_seq _ fun _ => onr ..
  | finish =>
    refine Leaves.bind (onr ..) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | reveal => refine Leaves.bind (onr ..) fun y hy => leaves_pure ?_; dsimp only; split <;> exact hy
  | answer => exact onr ..
  | other =>
    simp only [Nilas.host]; split
    · exact leaves_ite (fun _ => Hop.leaves_map _ fun _ => le_rfl) fun _ => le_rfl
    · exact le_rfl
  | corrupt => simp only [Nilas.host]; split <;> exact le_rfl
theorem sound_from (𝒜 : Adversary P I) :
    (mean (fixed γ (((𝒜 (a, K.map (·.1))).serve (host P I a) (⟨K, [], fun _ => none, 0, []⟩, [])).via (signing P I K)))
      fun r => ind (Sound γ U a r.1 r.2)) ≤
    mean (fixed γ (((spread P I K.length U 𝒜 (a, (copies U K).map (·.1))).serve (Nilas.host P I a)
      ⟨copies U K, [], fun _ => none, 0, []⟩).via (signing P I (copies U K))))
      fun r => fixed γ (passesIf P I (honest P I) (a, r.1, r.2)) True := by
  rw [Common.via_serve, Common.via_serve, Split.fixed_serve, Split.fixed_serve]
  have f := law_fetch γ a (K := K) (U := U) ⟨copies U K, [], fun _ => none, 0, []⟩ rfl rfl (List.range K.length) []
    fun p hp => List.mem_range.1 hp
  have e : lawWith (answers γ a (copies U K)) (spread P I K.length U 𝒜 (a, (copies U K).map (·.1)))
      ⟨copies U K, [], fun _ => none, 0, []⟩ = (lawWith (within γ a K U) (𝒜 (a, K.map (·.1)))
        ((⟨K, [], fun _ => none, 0, []⟩, []), ⟨copies U K, (List.range K.length).reverse ++ [], fun _ => none, 0, []⟩)).map
        fun r => (r.1, r.2.2) := by
    rw [spread, lawWith_seq, fetch, lawWith_map, f, PMF.pure_map, PMF.pure_bind, all_keys, lawWith_map, lawWith_serve,
      PMF.map_comp]
    rfl
  refine le_trans ?_ ((congrArg (mean · _) e).trans (mean_map ..)).ge
  refine related (h₁ := above γ a K) (h₂ := within γ a K U) (fun g u => Rel K U g u.1 u.2) (fun g => U < g.1.next)
    (step_le γ a) (fun x g b r hr => b.trans_le (Split.fixed_leaves γ (Nilas.leaves_via (next_grows a x g) _) r hr))
    (fun out g u r => sound_last γ a r) (fun out g b => ind_neg fun s => absurd s.2.2.2.1 (not_le.2 b)) _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => rfl,
    fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun j hj => ?_, fun _ _ _ _ _ => le_rfl⟩
  simpa using hj
theorem sound_le (n : ℕ) (𝒜 : Adversary P I) : (mean (fixed γ (run P I n 𝒜)) fun x => ind (Sound γ U x.1 x.2.1 x.2.2)) ≤
    fixed γ (runC P I n U (spread P I n U 𝒜) >>= passesIf P I (honest P I)) True := by
  rw [← mean_ind_true]
  simp only [run, runC, Split.fixed_seq, Split.fixed_sample, Split.fixed_pure, mean_bind, mean_pure, mean_ind_true]
  refine mean_mono _ fun a _ => mean_mono _ fun made _ => ?_
  have := sound_from γ a (K := List.ofFn made) (U := U) 𝒜
  rwa [List.length_ofFn] at this
end Sound
theorem to_honest [Inhabited I.Sig] {n qS U w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) : chance P I n 𝒜 ≤
    outside P I n w 𝒜 + (real P I).prob (runC P I n U (spread P I n U 𝒜) >>= passesIf P I (honest P I)) := by
  let q : Option (Option ℕ) → Code I.PK P.b Prop := fun
    | none => runC P I n U (spread P I n U 𝒜) >>= passesIf P I (honest P I)
    | some none => if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False
    | some (some p) => eufGame P I n p 𝒜
  have := le_sum_of_fixed Point.law (Finset.insertNone (Finset.insertNone (Finset.range n))) (gameOf P I (wins P I) n 𝒜) q
    fun γ => by
      simp only [Finset.sum_insertNone, q]
      refine ((split_fixed γ h).trans (add_le_add le_rfl (sound_le γ n 𝒜))).trans_eq ?_
      ac_rfl
  simp only [Finset.sum_insertNone, q] at this
  have top (p : Code I.PK P.b Prop) : lazy Point.law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have sum := ENNReal.sum_ne_top.2 fun p (_ : p ∈ Finset.range n) => top (eufGame P I n p 𝒜)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.add_ne_top.2 ⟨top _, sum⟩⟩) this
  rw [ENNReal.toReal_add (top _) (ENNReal.add_ne_top.2 ⟨top _, sum⟩), ENNReal.toReal_add (top _) sum,
    ENNReal.toReal_sum fun p _ => top _] at this
  have hm : (lazy Point.law (if 1 < w then run P I n 𝒜 >>= fun x => msisEnd P I (bare x) else pure False)
      (fun _ => none) True).toReal = if 1 < w then World.rom.msis87 (toMsis P I n 𝒜) else 0 := by
    split_ifs
    · exact (msis_eq n 𝒜).symm
    · show (PMF.pure False True).toReal = 0
      simp
  simp only [outside, euf_eq, chance, World.prob, real, via_self, ← hm]
  linarith

/-! ## Counts -/
section Counts
variable {o : Move P I → Bool} {n k U : ℕ} {a : Rho × Mat}
theorem calls_points (h : ∀ y, o (.point y) = false) (q : Code I.PK P.b α) :
    (q.via fun y => call (Move.point y) : Below P I α).Calls o 0 := by
  induction q with
  | ret x => trivial
  | draw d f ih => exact ih
  | ask x f ih => exact ⟨by simp [h], fun r => by rw [Nat.zero_sub]; exact ih r⟩
theorem quiet_onKept (h : ∀ y, o (.point y) = false) (x s) : (onKept P I a x s).Calls o 0 := (calls_points h _).map
theorem calls_takeOver (h : ∀ j, (o (.corrupt j)).toNat ≤ k) (pick) (s : Kept P I) :
    (takeOver P I n pick s).Calls o ((s.2.filter pick).length * k) := by
  refine Prog.Calls.bind_le (b := 0) ?_ (fun _ => trivial) le_rfl
  generalize s.1 = g
  induction s.2.filter pick generalizing g with
  | nil => trivial
  | cons e l ih =>
    rw [List.foldlM_cons]
    exact Prog.Calls.bind_le (Prog.Calls.bind_le (b := 0) ((Prog.Calls.call _).mono (h _)) (fun _ => trivial) le_rfl)
      (fun g => ih g) (by simp [Nat.succ_mul]; omega)
theorem calls_fetch (h : ∀ j, (o (.corrupt j)).toNat ≤ k) (pks) : (fetch P I n pks).Calls o (n * k) := by
  have := calls_mapM (o := o) (l := List.range n) (c := k) (f := fun p => (fun r => pks[p]?.bind fun pk =>
    r.map fun r => (pk, r.1)) <$> (call (Move.corrupt p) : Below P I _)) fun p _ => ((Prog.Calls.call _).mono (h p)).map
  rw [List.length_range] at this
  exact this.map
theorem list_onKept (x) (s : Kept P I) : Leaves (fun r => r.2.2 = s.2) (onKept P I a x s) := Hop.leaves_map _ fun _ => rfl
theorem list_takeOver (pick) (s : Kept P I) : Leaves (fun r => r.2 = s.2.filter (!pick ·)) (takeOver P I n pick s) :=
  leaves_seq _ fun _ => rfl
theorem calls_toRun {ℓ x s} (h : (onKept P I a x s).Calls o k) (h' : (o x).toNat ≤ k) : (toRun P I a ℓ x s).Calls o k :=
  Prog.Calls.ite h ((Prog.Calls.call _).mono h').map
theorem calls_relayOffer {p L i s} (h : ∀ j, (o (.offer j L i)).toNat ≤ k) : (relay P I n U a (.inl (.offer p L i)) s).Calls o k :=
  Prog.Calls.ite (Prog.Calls.bind_le (b := 0) ((Prog.Calls.call _).mono (h _)) (fun y => by cases y <;> trivial) le_rfl) trivial
/-- A move makes one move below, beside one for each run that it takes over. -/
theorem relay_moves (x : Call P I) (s : Kept P I) : ∃ c ≤ s.2.length + 2 * (!x.isOracle).toNat,
    (relay P I n U a x s).Calls (fun x => !x.isOracle) c ∧
    Leaves (fun r => c + r.2.2.length ≤ s.2.length + 2 * (!x.isOracle).toNat) (relay P I n U a x s) := by
  have q (x s) := quiet_onKept (a := a) (o := fun x : Move P I => !x.isOracle) (fun _ => rfl) x s
  have run (ℓ x) : 1 ≤ s.2.length + 2 * 1 ∧ (toRun P I a ℓ x s).Calls (fun x => !x.isOracle) 1 ∧
      Leaves (fun r => 1 + r.2.2.length ≤ s.2.length + 2 * 1) (toRun P I a ℓ x s) :=
    ⟨by omega, calls_toRun ((q x s).mono (Nat.zero_le _)) (Bool.toNat_le _), leaves_ite
      (fun _ => (list_onKept x s).mono fun r e => by rw [e]; omega) fun _ => Hop.leaves_map _ fun _ => by dsimp only; omega⟩
  have split (pick : ℕ × ℕ → Bool) : (s.2.filter pick).length * 1 + (s.2.filter (!pick ·)).length = s.2.length := by
    rw [Nat.mul_one, ← List.length_eq_length_filter_add]
  rcases x with x | ℓ
  swap
  · have := split (·.1 = ℓ)
    refine ⟨_, ?_, (calls_takeOver (fun _ => Bool.toNat_le _) (·.1 = ℓ) s).map,
      Leaves.map _ ((list_takeOver (n := n) (·.1 = ℓ) s).mono fun r e => ?_)⟩
    · omega
    · dsimp only; rw [e]; omega
  cases x with
  | point x => exact ⟨0, Nat.zero_le _, (Prog.Calls.call _).map, Hop.leaves_map _ fun _ => by simp⟩
  | offer p L i =>
    refine ⟨1, show 1 ≤ s.2.length + 2 * 1 by omega, calls_relayOffer fun _ => Bool.toNat_le _,
      leaves_ite (fun _ => leaves_seq _ fun y => ?_) fun _ => ?_⟩
    · cases y
      · show 1 + s.2.length ≤ s.2.length + 2 * 1; omega
      · show 1 + (s.2.length + 1) ≤ s.2.length + 2 * 1; omega
    · show 1 + s.2.length ≤ s.2.length + 2 * 1; omega
  | other p ctx M =>
    refine ⟨0, Nat.zero_le _, q .., (list_onKept (a := a) (.other p ctx M) s).mono fun r e => ?_⟩
    have := congrArg List.length e
    omega
  | corrupt p =>
    have := split (·.2 = p)
    refine ⟨_, ?_, Prog.Calls.bind_le (b := 0) (calls_takeOver (fun _ => Bool.toNat_le _) (·.2 = p) s) (fun _ => q ..) le_rfl,
      Leaves.bind (list_takeOver (n := n) (·.2 = p) s) fun s' e => (list_onKept (a := a) (.corrupt p) s').mono fun r e' => ?_⟩
    · omega
    · have := congrArg List.length (e'.trans e)
      omega
  | _ => exact ⟨1, run ..⟩
theorem serve_moves (A : Prog (Call P I) (Reply P I) α) {m : ℕ} (h : A.Calls (fun x => !x.isOracle) m) (s : Kept P I) :
    (A.serve (relay P I n U a) s).Calls (fun x => !x.isOracle) (2 * m + s.2.length) := by
  induction A generalizing m s with
  | ret x => trivial
  | draw d f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    obtain ⟨c, le, h1, h2⟩ := relay_moves (n := n) (U := U) (a := a) x s
    have := h.1
    dsimp only at this
    refine (calls_bind_leaves (c := 2 * m + s.2.length - c) h1 h2 fun r hr => (ih r.1 (h.2 r.1) r.2).mono ?_).mono (by omega)
    dsimp only at *; omega
theorem relay_offers (x : Call P I) (s : Kept P I) : (relay P I n U a x s).Calls Move.isOffer (1 * x.isOffer.toNat) := by
  have q (x : Move P I) (s : Kept P I) := quiet_onKept (a := a) (o := Move.isOffer) (fun _ => rfl) x s
  have t (pick) := calls_takeOver (n := n) (o := Move.isOffer) (k := 0) (fun _ => le_rfl) pick s
  rcases x with x | ℓ
  swap
  · exact (t _).map
  cases x with
  | point x => exact (Prog.Calls.call _).map
  | offer p L i => exact calls_relayOffer fun _ => le_rfl
  | other p ctx M => exact q ..
  | corrupt p => exact Prog.Calls.bind_le (b := 0) (t _) (fun _ => q ..) le_rfl
  | _ => exact calls_toRun (q ..) le_rfl
theorem relay_oracles {qI : ℕ} (hI : Bounded I qI) {x : Call P I} (hx : ¬ x.isOracle) (s : Kept P I) :
    (relay P I n U a x s).Calls Move.isOracle (P.T + 5 + qI) := by
  have q {x : Move P I} (hx : ¬ x.isOracle) (s) : (onKept P I a x s).Calls Move.isOracle (P.T + 5 + qI) :=
    ((Prog.Calls.via (k := 1) (fun y => Prog.Calls.call _) (calls_host (Marks.all fun _ => true) hI a _ hx s.1)).mono
      (by unfold cost; omega)).map
  have t (pick) := calls_takeOver (n := n) (o := Move.isOracle) (k := 0) (fun _ => le_rfl) pick s
  rcases x with x | ℓ
  swap
  · exact ((t _).mono (by omega)).map
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i => exact calls_relayOffer fun _ => Nat.zero_le _
  | other p ctx M => exact q (by exact Bool.false_ne_true) s
  | corrupt p => exact Prog.Calls.bind_le (t _) (fun _ => q (by exact Bool.false_ne_true) _) (by omega)
  | _ => exact calls_toRun (q (by exact Bool.false_ne_true) s) (Nat.zero_le _)
theorem moves_spread {qS w : ℕ} {𝒜 : Adversary P I} (h : Moves P I 𝒜 qS U w) :
    Nilas.Moves P I (spread P I n U 𝒜) (2 * qS + n) U w := fun i =>
  ⟨Prog.Calls.bind_le (calls_fetch (k := 1) (fun _ => Bool.toNat_le _) _) (fun _ => (serve_moves _ (h _).1 _).map) (by simp; omega),
    Prog.Calls.bind_le (calls_fetch (k := 0) (fun _ => le_rfl) _)
      (fun _ => (Prog.Calls.serve relay_offers (h _).2.1 _).map) (by omega),
    leaves_seq _ fun _ => Leaves.map _ (leaves_served (h _).2.2 _ _)⟩
theorem oracles_spread {q qS w qI : ℕ} {𝒜 : Adversary P I} (hI : Bounded I qI) (h : Moves P I 𝒜 qS U w)
    (hq : ∀ i, (𝒜 i).Calls Call.isOracle q) (i) : (spread P I n U 𝒜 i).Calls Move.isOracle (q + extra P qS qI) := by
  refine Prog.Calls.bind_le (calls_fetch (k := 0) (fun _ => le_rfl) _) (fun _ => (Prog.Calls.serve_two (k := 1)
    (k' := P.T + 5 + qI) (fun x s => ?_) (hq _) (h _).1 _).map) (by unfold extra; rw [Nat.mul_comm qS]; omega)
  split_ifs with c
  · rcases x with x | ℓ
    · cases x with
      | point x => exact (Prog.Calls.call _).map
      | _ => cases c
    · cases c
  · exact relay_oracles hI c s

/-! ## The rules through `spread` -/
variable (P I) in
def spreadLayer (n U : ℕ) : Layer ((Rho × Mat) × List I.PK) (Reply P I) (Output I) ((Rho × Mat) × List I.PK)
    (Move.Reply (P := P) (I := I)) (Output I) where
  σ := (Rho × Mat) × Kept P I
  Z := Empty
  V := Nothing
  ν := fun e => e.elim
  first i := Split.left ((fun keys => ((i.1, keys.map (·.1)), i.1, ⟨keys, [], fun _ => none, 0, []⟩, [])) <$> fetch P I n i.2)
  host x s := Split.left ((fun r => (r.1, s.1, r.2)) <$> relay P I n U s.1 x s.2)
  last out _ := pure out
theorem spread_eq (𝒜 : Adversary P I) : spread P I n U 𝒜 = (spreadLayer P I n U).run 𝒜 := by
  funext i
  have e : (spreadLayer P I n U).run 𝒜 i = aside (V' := Nothing) (fun e : Empty => e.elim) (Split.left (spread P I n U 𝒜 i)) := by
    unfold Layer.run spreadLayer spread Split.left
    refine congrArg _ ?_
    simp only [Common.via_bind]
    rw [Common.via_map, bind_map_left]
    refine congrArg _ (funext fun keys => ?_)
    dsimp only
    rw [← Common.via_serve, serve_const (fun c x s => relay P I n U c x s) i.1, Common.via_map, Common.via_map, bind_map_left,
      bind_pure_comp]
  rw [e, aside, serve_left, Functor.map_map, id_map']
theorem calls_left {Q Z : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {p : Prog Q R α} {k : ℕ} (h : p.Calls c k) :
    (Split.left p : Prog (Q ⊕ Z) (Two R V) α).Calls (onBelow c) k := by
  induction p generalizing k with
  | ret x => trivial
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem rules_spread {qS w qI : ℕ} {𝒜 : Adversary P I} {v : Rules} (hI : Bounded I qI) (h : Moves P I 𝒜 qS U w)
    (hv : v.Bounds Call.isOracle 𝒜) : (v.under id (extra P qS qI)).Bounds Move.isOracle (spread P I n U 𝒜) := by
  rw [spread_eq]
  refine rulesPass _ _ _ _ _ _ _ _ (spreadLayer P I n U) _ _ _ (fun x s hx => ?_)
    ⟨((0, 0), ⟨[], [], fun _ => none, 0, []⟩, [])⟩ 𝒜 v _ (fun i => ?_) hv
  · rcases x with x | ℓ
    · cases x with
      | point x => exact ⟨call (R := Two Move.Reply Nothing) (.inl (.point x)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      | _ => cases hx
    · cases hx
  · refine Law.spends_of_calls (calls_left (calls_fetch (k := 0) (fun _ => le_rfl) _).map).law (Nat.zero_le _) fun y j l =>
      Hop.Pass.mine_mono (mine_of (L := spreadLayer P I n U) (fun _ => 0) (fun _ => True) (w₁ := 0) (N := qS)
        (fun x s hx => Hop.spends_of (calls_left (relay_oracles hI hx s.2).map).law
          (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
        (fun _ _ _ _ => trivial) (Hop.leaves_true _) (h y.1).1.law (by simp)) (by unfold extra at l; rw [Nat.mul_comm qS] at l; omega)
end Counts

/-! ## The bounds -/
theorem boundRules_all : BoundRules := by
  intro P I _ W eS μ n qS U w qI 𝒜 v fit hI hA hv
  have giv : Given P I (2 * qS + n) U w qI (spread P I n U 𝒜) := ⟨hI, moves_spread hA⟩
  have hv' := rules_spread (n := n) hI hA hv
  obtain ⟨a, a0⟩ := toCoresC (n := n) giv hv'
  have core : ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCoreOn P I n U u (spread P I n U 𝒜)) ≤ ∑ u ∈ Finset.range U,
      (((v.under id (extra P qS qI)).under (fun k => max k 2) (own P n (2 * qS + n) w qI)).set 1 (4 * P.cap + 8 * w + 4) P.cap
        (P.cap * μ) + latticeAt P I W eS n U u 𝒜) := Finset.sum_le_sum fun u _ =>
    (ShortLived.boundRules (signer P) W eS μ fit _ w _ (coreRulesC giv hv' u).2 (coreRulesC giv hv' u).1).trans (add_assoc ..).le
  have b := root_mono (add_le_add (add_le_add (add_le_add core le_rfl) le_rfl) le_rfl) a0
  have c := to_honest (n := n) hA
  unfold rulesSide
  dsimp only at a b ⊢
  linarith
theorem bound_all : Bound := by
  intro P I _ W eS μ n q₀ qS₀ U w qI 𝒜 fit hI hA hq
  have mv := moves_spread (n := n) hA
  have c := to_honest (n := n) hA
  have cnt : Counted P I (spread P I n U 𝒜) (q₀ + extra P qS₀ qI) (2 * qS₀ + n) U w := fun i => ⟨oracles_spread hI hA hq i, mv i⟩
  unfold classicalSide
  generalize q₀ + extra P qS₀ qI = q at *
  generalize 2 * qS₀ + n = qS at *
  have hv : (Rules.counted q).Bounds Move.isOracle (spread P I n U 𝒜) :=
    (rulesMeet _ _ _ _ Move.isOracle).1 _ q fun i => Prog.Calls.law (cnt i).1
  obtain ⟨a, -⟩ := toCoresC (n := n) ⟨hI, mv⟩ hv
  have core : ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCoreOn P I n U u (spread P I n U 𝒜)) ≤ ∑ u ∈ Finset.range U,
      (P.cap * ((calls P n q qS w qI : ℝ) + 4 * P.cap + 8 * w + 4) * μ + latticeAt P I W eS n U u 𝒜) :=
    Finset.sum_le_sum fun u _ => (ShortLived.bound (signer P) W eS μ fit _ _ w (countsC hI cnt u).1
      (countsC hI cnt u).2).trans (add_assoc ..).le
  have c0 : 0 ≤ ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCoreOn P I n U u (spread P I n U 𝒜)) :=
    Finset.sum_nonneg fun u _ => Plan.chance_nonneg _ _
  set m : ℕ := own P n qS w qI with hm
  set N : ℕ := calls P n q qS w qI with hN'
  have hNm : ((1 : ℕ) : ℝ) * q + m = N := by simp only [hN', hm, calls, own]; push_cast; ring
  have mN : (m : ℝ) ≤ N := by rw [← hNm]; have : (0 : ℝ) ≤ q := q.cast_nonneg; push_cast; linarith
  have col : (Rules.counted q).collide 1 m (1 / 2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have fac : (Rules.counted q).factor 1 m (2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  have hid : (Rules.counted q).hideE 1 m (handles P U / 2 ^ 384) = N * (handles P U / 2 ^ 384) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have hX : (Rules.counted q).hideX 1 m (handles P U / 2 ^ 384) = 0 := rfl
  have h0 : 0 ≤ handles P U := by unfold handles; positivity
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have e385 : (2 : ℝ) ^ 385 = 2 * 2 ^ 384 := pow_succ' 2 384
  rw [col, fac, hid, hX, add_zero, e385] at a
  have p0 := pair_nonneg N
  have x0 : (0 : ℝ) < 2 ^ 384 := by positivity
  have y0 : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 384 = x at *
  generalize (2 : ℝ) ^ 512 = y at *
  generalize handles P U = H at *
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg c0 (mul_nonneg N0 (div_nonneg h0 x0.le)))
    (mul_nonneg (div_nonneg p0 two_pos.le) (div_nonneg one_pos.le y0.le))) (div_nonneg (mul_nonneg m0 h0) y0.le))] at a
  have b1 : 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y ≤ N * (2 * N + H) / y := by
    rw [show 3 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y = (3 * (N * (N - 1) / 2) + m * H) / y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right mN h0]) y0.le
  have b2 : H ^ 2 / (2 * x) + N * (H / x) ≤ H * (N + H) / x := by
    rw [show H ^ 2 / (2 * x) + N * (H / x) = (H ^ 2 / 2 + N * H) / x by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) x0.le
  dsimp only
  linarith

/-! ## The whole verifier, and adversaries that leak nothing -/
theorem serve_quiet (a : Rho × Mat) (A : Prog (Move P I) Move.Reply α) (g : State P I) :
    (A.via fun x => call (R := Reply P I) (.inl x)).serve (host P I a) (g, []) =
      (fun r => (r.1, r.2, [])) <$> A.serve (Nilas.host P I a) g := by
  induction A generalizing g with
  | ret x => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b g)
  | ask x f ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem covers_all : Covers := by
  refine fun P I n => ⟨fun 𝒜 => ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_, fun 𝒜 => ?_⟩
  · simpa using le_sum_of_fixed Point.law {()} (gameOf P I (Verified.wins P I) n 𝒜) (fun _ => gameOf P I (wins P I) n 𝒜) fun γ => by
      rw [Finset.sum_singleton, fixed_gameOf, fixed_gameOf]
      exact mean_mono _ fun x _ => wins_le γ _
  · have e (γ) : fixed γ (gameOf P I (wins P I) n (quiet P I 𝒜)) True = fixed γ (game P I n 𝒜) True := by
      rw [fixed_gameOf, ← mean_ind_true]
      simp only [run, game, quiet, serve_quiet, Common.via_map, Split.fixed_seq, Split.fixed_map, Split.fixed_pure, mean_bind,
        mean_pure, mean_map, mean_ind_true]
      rfl
    refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
    · simpa using le_sum_of_fixed Point.law {()} _ (fun _ => game P I n 𝒜) fun γ => by rw [Finset.sum_singleton, e]
    · simpa using le_sum_of_fixed Point.law {()} _ (fun _ => gameOf P I (wins P I) n (quiet P I 𝒜)) fun γ => by
        rw [Finset.sum_singleton, e]
end Nilas.Leak
