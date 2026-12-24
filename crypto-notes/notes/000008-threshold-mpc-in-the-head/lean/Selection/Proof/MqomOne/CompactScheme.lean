import Selection.Proof.Mqom.Guess
import Selection.Proof.MqomOne.Compact
import Selection.Proof.MqomOne.Correct
import Selection.Proof.MqomOne.Whole
/-! The scheme with the compact table, from the scheme with the plain one. -/
namespace Selection.MqomOne
open Faest Faest.Enum Scheme Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params} {α β : Type}

theorem released_opened (f : Fns P) (salt root) (i : Indices P) :
    ev f (released salt i ((mask i).opened (grown f salt (shape P) root))) =
      release i (sketch (grown f salt (shape P) root)) := by
  rw [ev_released i (Heap.length_opened ..)
    (.ofFn fun e => (grown f salt (shape P) root).toList.getD (P.tau * i[e].toNat + e) 0),
    openSeeds_opened, fill_hide, release_eq']

theorem ex_compactPre {S : Sig} {F : (q : S.Q) → S.R q} {f : Fns P} {lift : {α : Type} → Prog (O P) α → Prog S α}
    (h : ∀ {α} (p : Prog (O P) α) g, ex F (lift p) g = ex f p g) (pk w g) :
    ex F (lift (compactPre pk w)) g = avg fun salt => avg fun root => let p := ev f (preFrom pk w salt root)
      g (p.1, p.2.1, sketch (grown f salt (shape P) root)) := by
  simp only [h, compactPre, ex_bind, ex_block, ex_det (det_expand ..), ex_det (det_leavesWith ..),
    ex_det (det_finish ..), ex_pure, preFrom, ev_bind, grown]

theorem preFrom_spec (f : Fns P) (pk w salt root) : let p := ev f (preFrom pk w salt root)
    p.1.salt = salt ∧ p.2.2 = table (grown f salt (shape P) root) := by
  simp only [preFrom, finish, ev_bind, ev_pure, grown, assemble, and_self]

/-- Replace the opened nodes by the released values. -/
def convert (ch : Option (scheme P).Ch) (t : (scheme P).Triple) : Prog (O P) (scheme P).Triple := do
  pure (t.1, t.2.1, ← ch.elim (pure []) fun ch => released t.1.salt ch.2 t.2.2)

theorem det_convert (ch t) : Deterministic (convert (P := P) ch t) :=
  det_bind (by cases ch; trivial; exact det_released ..) fun _ => trivial

theorem ex_compactSim (f : Fns P) (pk ch g) :
    ex f (compactSim pk ch) g = ex f (sim pk ch) fun t => g (ev f (convert ch t)) :=
  (ex_bind ..).trans (congrArg _ (funext fun t => ex_det (det_convert ch t) g))

theorem ex_compactReal (f : Fns P) (pk w ch g) : ex f ((compact P).realTriple pk w ch) g =
    ex f ((scheme P).realTriple pk w ch) fun t => g (ev f (convert ch t)) := by
  refine (ex_bind ..).trans ((ex_compactPre (lift := fun p => p) (fun _ _ => rfl) pk w _).trans ?_)
  simp only [Scheme.realTriple, pre, ex_bind, ex_block, ex_det (det_preFrom ..), ex_pure]
  refine avg_congr fun salt => avg_congr fun root => congrArg g ?_
  obtain ⟨h1, h2⟩ := preFrom_spec f pk w salt root
  cases ch with
  | none => rfl
  | some ch => simp only [convert, ev_bind, ev_pure, Option.elim, h1, h2]; rw [phi_table, released_opened]; rfl

theorem compactMinEntropy : CompactMinEntropy := by
  intro P (f : Fns P) pk ch pub a
  have h := minEntropy P f pk ch pub a
  rw [prob_sim, prob_sim] at h
  show ex f _ _ ≤ _ * ex f _ _
  simp only [ex_bind, ex_pure, decide_eq_true_eq, ind_ite, ex_compactSim, convert, ev_bind, ev_pure]
  exact h

attribute [local irreducible] sampleChallenge encode openedNodes released preFrom

theorem det_compactEncode (pub a id y) : Deterministic (compactEncode (P := P) pub a id y) := by
  refine det_bind (det_sample _) fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact det_bind (by unfold openedNodes; exact det_settle ..) fun _ => det_encode ..

theorem encode_compact (f : Fns P) (pk w salt root id) :
    let p := ev f (preFrom pk w salt root)
    let ch := ev f (sampleChallenge id)
    ev f (compactEncode p.1 p.2.1 id ((compact P).phi ch (sketch (grown f salt (shape P) root)))) =
      ev f (encode p.1 p.2.1 id ((scheme P).phi ch p.2.2)) := by
  intro p ch
  obtain ⟨h1, h2⟩ := preFrom_spec f pk w salt root
  rw [compactEncode, ev_bind]
  cases h : ev f (sampleChallenge id) with
  | none => unfold encode; simp only [ev_bind, h]
  | some c =>
    obtain ⟨n, i⟩ := c
    simp only [ch, h, ev_bind, p, h1, h2]
    rw [phi_table]
    show ev f (encode _ _ _ (ev f (openedNodes salt i (release i _)))) = _
    rw [← released_opened, openedNodes_released i (Heap.length_opened ..)]

theorem sameSignatures : SameSignatures := by
  intro P F pk w μ g
  generalize hG : (fun | .other q => F (.other q) | .g j x => F (.g j x) | .last ι μ c => F (.last ι μ c) :
    (compact P).Functions) = G
  have others {α : Type} (p : Prog (O P) α) (g) : ex G ((compact P).others p) g = ex (othersOf F) p g :=
    ex_lift _ (fun _ => by rw [← hG]; rfl) p g
  have fin (p : (compact P).Presig) (g) : ex G ((compact P).fin p μ) g = g (ev (othersOf F) (compactEncode p.1 p.2.1
      (lastOf F (presigId F p.1 p.2.1) μ) ((compact P).phi (ev (othersOf F)
        (sampleChallenge (lastOf F (presigId F p.1 p.2.1) μ))) p.2.2))) := by
    have h1 (g) : ex G ((compact P).inp p.1 p.2.1) g = g (presigId F p.1 p.2.1) := by rw [← hG]; rfl
    have h2 (ι g) : ex G ((compact P).row ι μ) g = g (#v[lastOf F ι μ] : Vector (BitVec 256) 1) := by rw [← hG]; rfl
    simp only [Scheme.fin, Scheme.challenge, ex_bind, h1, h2, others, ex_pure, ex_det (det_sample _),
      ex_det (det_compactEncode ..)]
    rfl
  show ex F _ g = ex G _ g
  rw [ex_bind, ex_bind, ex_compactPre (lift := (compact P).others) others]
  simp only [ex_others, pre, ex_bind, ex_block, ex_det (det_preFrom ..), fin, encode_compact]
  exact avg_congr fun _ => avg_congr fun _ => (ex_det (det_fin ..) _).trans (congrArg g (ev_fin ..))

/-! The error of the simulator -/

def convertSession (s : (scheme P).Row × (scheme P).Triple) : Prog (O P) ((scheme P).Row × (scheme P).Triple) := do
  pure (s.1, ← convert (← (scheme P).sel s.1) s.2)

theorem det_convertSession (s) : Deterministic (convertSession (P := P) s) :=
  det_bind (det_sample _) fun _ => det_bind (det_convert ..) fun _ => trivial

def plainOf (D : (scheme P).Distinguisher) : (scheme P).Distinguisher := fun pk l => do
  D pk (← mapList convertSession l)

theorem ex_vec_comp {f : Fns P} {p : Prog (O P) α} {p' : Prog (O P) β} {A : α → β}
    (h : ∀ g, ex f p' g = ex f p fun a => g (A a)) (n g) :
    ex f (vec p' n) g = ex f (vec p n) fun v => g (v.map A) := by
  induction n with
  | zero => exact congrArg g (by simp)
  | succ n ih =>
    refine (ex_bind _ _ _).trans ((ih _).trans (Eq.trans ?_ (ex_bind _ _ _).symm))
    refine congrArg _ (funext fun v => (ex_bind _ _ _).trans ((h _).trans (Eq.trans ?_ (ex_bind _ _ _).symm)))
    exact congrArg _ (funext fun a => congrArg g (by simp))

theorem game_eq (f : Fns P) {T T' : PK P → Vector K 2 → Option (scheme P).Ch → Prog (O P) (scheme P).Triple}
    (h : ∀ pk w ch g, ex f (T' pk w ch) g = ex f (T pk w ch) fun t => g (ev f (convert ch t))) (n)
    (D : (scheme P).Distinguisher) :
    (compact P).probOthers f ((compact P).zkGame T' n D) = (scheme P).probOthers f ((scheme P).zkGame T n (plainOf D)) := by
  show ex f _ _ = ex f _ _
  simp only [Scheme.zkGame, ex_bind, plainOf, ex_det (det_mapList det_convertSession _), ev_mapList]
  refine congrArg _ (funext fun (pk, w) => (ex_vec_comp (A := fun s => ev f (convertSession s)) (fun g => ?_) _ _).trans
    (congrArg (ex f _) (funext fun v => by rw [Vector.toList_map])))
  simp only [ex_bind, ex_det (det_sample _), h, ex_pure, convertSession, ev_bind, ev_pure]

theorem advZk_eq (H : Hashes P) (qp D) : advZkCompact H qp D = advZkIdeal H qp (plainOf D) := by
  refine congrArg icm (funext fun E => ?_)
  rw [Scheme.advZk, Scheme.advZk, game_eq _ (ex_compactReal _), game_eq _ fun pk _ => ex_compactSim _ pk]

theorem budget_plainOf {D : (scheme P).Distinguisher} {qp q} (h : Budget D qp q) :
    Budget (plainOf D) qp (qp * (leafCount P - 1) + q) := by
  intro pk l hl
  have h1 (s) : Calls (convertSession (P := P) s) (leafCount P - 1) :=
    Calls.skip (by show Calls (sampleChallenge _) 0; unfold sampleChallenge; exact calls_search ..) fun ch =>
      Calls.last (p := convert ch s.2) (Calls.last (by
        cases ch; trivial
        show Calls (released ..) _
        unfold released; exact size_shape (P := P) ▸ (calls_expandOpen ..).last))
  have h2 (l) : All (fun l' => l'.length = l.length) (mapList (convertSession (P := P)) l) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact all_skip fun _ => ih.bind fun _ h => congrArg (· + 1) h
  exact AtMost.bind_on (hl ▸ atMost_mapList fun s _ => h1 s) (h2 l) fun l' hl' => h pk l' (hl'.trans hl)

theorem compactIdealBound : CompactIdealBound := by
  intro P H ν qp q D hD qE bound
  have h := idealBound P H ν qp _ _ (budget_plainOf hD)
  have e : qp * (leafCount P - 1) + q + genCalls P + qp * nodeCalls P = qE := by
    have : 1 ≤ leafCount P := by cases P <;> decide
    simp only [qE, Nat.add_sub_assoc this, Nat.mul_add]; omega
  rw [e] at h
  rw [advZk_eq]; exact h

set_option exponentiation.threshold 500 in
theorem compactIdealBoundFast : CompactIdealBoundFast := by
  intro H qp q D hD hq bound
  have h := compactIdealBound .fast H 4 qp q D hD
  suffices b : _ ≤ bound from ⟨Rat.le_trans h.1 b, Rat.le_trans h.2 b⟩
  clear h
  have h0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have h1 : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hq
  have h3 (k : Nat) : (qp : Rat) ^ (k + 1) ≤ qp * (2 ^ 64) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Rat.mul_le_mul_of_nonneg_right ih h0
      have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg h0 (Rat.pow_nonneg (n := k) (show (0 : Rat) ≤ 2 ^ 64 by decide)))
      rw [Rat.pow_succ, Rat.pow_succ (2 ^ 64)]; grind
  have h4 := Ratio.choose_le qp 5
  have h5 := h3 4
  have h6 := h3 1
  rw [show factorial 5 = 120 from rfl] at h4
  rw [show nodeCalls .fast + leafCount .fast - 1 = 30462 from rfl, show Params.tau .fast = 17 from rfl,
    show depth .fast = 13 from rfl, show genCalls .fast = 4288 from rfl]
  simp only [bound]
  generalize (qp : Rat) ^ 5 = x at *
  generalize (qp : Rat) ^ 2 = y at *
  push_cast at *
  grind

theorem calls_compactCheck (pk μ σ) :
    ((compact P).check pk μ σ).AtMost (Query.otherIn Call.counts) (genCalls P + nodeCalls P) := by
  have h := calls_check (P := P) pk μ σ
  unfold Scheme.check at h ⊢
  show AtMost _ ((verify pk σ).lift _) _
  change AtMost _ ((verify pk σ).lift _) _ at h
  generalize verify pk σ = p, genCalls P + nodeCalls P = n at h ⊢
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i _ (h i)
  | query q k ih =>
    cases q <;> exact atMost_query.2 ⟨(atMost_query.1 h).1, fun r => ih r _ ((atMost_query.1 h).2 r)⟩

theorem compact_pre_le (H : Hashes P) (A : (compact P).PreForger) {q qc qp} (hA : (compact P).Bounded A q qp)
    (hc : ∀ pk, (A pk).AtMost (PreQ.calls (Query.otherIn Call.counts)) qc) (hq : qp ≤ 2 ^ 64) {x y : Rat}
    (h : ∀ D, Budget D qp (qc + (genCalls P + nodeCalls P)) → advZkCompact H qp D ≤ x + y) :
    icm (fun E => (compact P).probROM ((cipherIn H).fns E) ((compact P).preGame A)) ≤
      icm (fun E => (compact P).probROM ((cipherIn H).fns E) ((compact P).nmaGame ((compact P).nmaForger compactSim A))) +
        x + y + (q + qp) / 2 ^ 190 :=
  regroup (Single.preFromKeyOnlyAveraged (compact P) _ (idealCipher 128 128) (cipherIn H).fns compactSim _ rfl
      (fun _ => compactMinEntropy _ _) A q qp hA)
    (h ((compact P).distinguisher compactSim A) fun pk l hl =>
      (Single.otherCalls (compact P) compactSim A pk Call.counts qc qp (hc pk) (hA pk).2).2 _ (calls_compactCheck pk) l hl)
    (Single.guessTermLevel (compact P) q qp _ (Nat.le_refl _) (Nat.le_refl _) Rat.le_refl hq)

theorem compactPreBoundFast : CompactPreBoundFast := by
  intro H A q qc qp S q' hA hc hq
  refine compact_pre_le H A hA hc hq fun D hD => ?_
  have e0 : qc + (genCalls .fast + nodeCalls .fast) + genCalls .fast = q' := by
    have h1 : nodeCalls .fast = 26111 := by decide
    have h2 : genCalls .fast = 4288 := rfl
    omega
  have h := (compactIdealBoundFast H qp _ D hD hq).1
  rwa [show (4288 : Rat) = (genCalls .fast : Nat) from rfl, ← Rat.natCast_add, e0] at h

end Selection.MqomOne
