import Sylvanite.Proof.Math.Uc.QRealDefs
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Final.Judge
/-! Costs and sizes of the world with simulated clients, and clashes of references. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap.Keys
open Model Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ} {lim : ℕ∞} {α β : Type}
  {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}

/-- What each call of the servers and of the simulated clients costs. -/
def wBoth (n cKey cLoad cBlind cEval cFin cVal : ℕ) : Both → ℕ
  | .inl q => wServe cKey cEval cVal q
  | .inr q => cLoad * Cli.wLoad q + cBlind * Cli.wStart q + (cFin + n * cVal) * Cli.wFinish q

/-- Hash queries and weighted calls together. -/
abbrev wAll (M : Model Q R) (w : Both → ℕ) : (M.E ⊕ Q) ⊕ Both → ℕ :=
  Sum.elim (Sum.elim M.cost fun _ => 1) w

/-- The weight of the server calls that involve a session or a finish. -/
def wBad : Both → ℕ | .inl q => q.wSession + q.wFinish | _ => 0
def wKeys : Both → ℕ | .inl q => q.wKey | _ => 0

theorem cost_values {w : (M.E ⊕ Q) ⊕ Both → ℕ} {c : ℕ} (hw : ∀ i t x, w (.inr (.inl (.value i t x))) ≤ c)
    (i t xs n) : (values (M := M) (Leak := Leak) i t (List.take n xs)).Cost w (n * c) :=
  (cost_mapM (n := c) (fun _ => Cost.map ((Cost.ask _).mono (hw ..)) _) _).mono
    (Nat.mul_le_mul_right _ (List.length_take_le ..))

/-- The cost of one call of mid under any weight. -/
theorem cost_mid {w : (M.E ⊕ Q) ⊕ Both → ℕ} {a : ℕ} (ha : ∀ q, w (.inl (.inr q)) = a)
    (hsh : ∀ pk, (S.shorten pk).QBound cLoad)
    {c cv : ℕ} (hv : ∀ i t x, w (.inr (.inl (.value i t x))) ≤ cv) (q : Call fun _ : Q => False)
    (hc : match q with
      | .hash .. => True
      | .key src => w (.inr (.inl (.key src))) ≤ c
      | .corrupt i => w (.inr (.inl (.corrupt i))) ≤ c
      | .upkeep i => w (.inr (.inl (.upkeep i))) ≤ c
      | .eval i t r => w (.inr (.inl (.eval i t r))) ≤ c
      | .value .. => cv ≤ c
      | .check i t x y => w (.inr (.inl (.check i t x y))) ≤ c
      | .cli (.load l) => w (.inr (.inr (.load l))) + a * cLoad ≤ c
      | .cli (.start k t x) => w (.inr (.inr (.start k t x))) + S.nOut * cv ≤ c
      | .cli (.finish j r) => w (.inr (.inr (.finish j r))) + S.nOut * cv ≤ c) (s : Mid) :
    (mid (M := M) K false lim q s).Cost w c := by
  have hon' : ∀ {β} {p : Comp Q R β} {n}, p.QBound n →
      (alone (hon p) : M.Adv Both (BothR Leak) β).Cost w (a * n) := fun hp =>
    Cost.subst (w := fun q => w (.inl q)) (fun q => Cost.ask _)
      (Cost.subst (fun q => (Cost.ask _).mono (by simp [ha])) (Cost.smul a hp))
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp only [mid] at hc ⊢
  · exact h.elim
  · exact Cost.map ((Cost.ask _).mono hc) _
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono hc) _]
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono hc) _]
  · split; · exact .pure ..
    exact Cost.bind (m := 0) ((Cost.ask _).mono hc) fun r => by split <;> exact .pure ..
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono ((hv ..).trans hc)) _]
  · split; exacts [.pure .., Cost.map ((Cost.ask _).mono hc) _]
  · refine ((Cost.ask _).bind (m := a * cLoad) fun r => ?_).mono hc
    split
    · refine Cost.bind (m := 0) (hon' ?_) fun _ => .pure ..
      unfold differs; split; exacts [.pure .., (hsh _).map _]
    · exact .pure ..
  · simp only [Bool.false_eq_true, if_false]
    split; · exact Cost.map ((Cost.ask _).mono (le_self_add.trans hc)) _
    split; · exact Cost.map ((Cost.ask _).mono (le_self_add.trans hc)) _
    rw [bind_map_left]
    refine ((Cost.coin _ 0).bind fun _ => (Cost.ask _).bind (m := S.nOut * cv) fun r => ?_).mono
      (by simpa using hc)
    split
    · exact (cost_values hv ..).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  · split; · exact .pure ..
    split; · exact .pure ..
    refine ((Cost.ask _).bind (m := S.nOut * cv) fun r => ?_).mono hc
    split
    · exact .pure ..
    · exact .pure ..
    · split <;> simp only [Bool.false_eq_true, if_false] <;>
        exact (cost_values hv ..).bind (m := 0) fun _ => .pure ..

variable (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)

include h in
theorem cost_midAdv (hZ : Bound Z qH u qU qE qV qL qS qF) : (midAdv K false lim Z).Cost
    (wAll M (wBoth S.nOut cKey cLoad cBlind cEval cFin cVal)) (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) := by
  have := (hZ.hash.add ((((hZ.key.smul (cKey + 1)).add (hZ.upkeep.smul cKey)).add
    (hZ.eval.smul cEval)).add (hZ.value.smul cVal))).add (((hZ.load.smul (2 * cLoad)).add
    (hZ.start.smul (cBlind + S.nOut * cVal))).add (hZ.finish.smul (cFin + 2 * S.nOut * cVal)))
  rw [midAdv, wrap_eq]
  refine (Cost.sim ?_ this _).mono (by unfold tDummy tMid; nlinarith [Nat.zero_le (qF * (S.nOut * cVal))])
  rintro (q | q) s
  · exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
  refine cost_mid (a := 1) (cv := cVal) (fun _ => rfl) h.costs.shorten (fun _ _ _ => by
    simp [wBoth, wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck]) q ?_ s
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;>
    simp [wBoth, wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck,
      Cli.wLoad, Cli.wStart, Cli.wFinish] <;> nlinarith

include h in
theorem calls_midAdv {w : Both → ℕ} {v n} (hv : ∀ i t x, w (.inl (.value i t x)) = 0)
    (hc : ∀ q, w (.inr q) = 0) (h₁ : ∀ src, w (.inl (.key src)) ≤ v (.key src))
    (h₂ : ∀ q, q.wKey + q.wSession + q.wFinish = 0 → w (.inl q) = 0) (hZ : Calls Z v n) :
    Calls (midAdv K false lim Z) w n := by
  refine Calls.wrap (fun q s => ?_) hZ _
  refine cost_mid (a := 0) (cv := 0) (fun _ => rfl) h.costs.shorten (by simp [hv]) q ?_ s
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;> simp [hc, h₁] <;> exact (h₂ _ rfl).trans_le zero_le

include h in
theorem marked_costs : (S.simulated C.marked false).ClientCosts cLoad cBlind (cFin + S.nOut * cVal) := by
  have c := h.costs
  refine Costs.simulated (X := C.marked) (cKey := cKey) (cE := cEval) ⟨c.derive, c.keyGen, c.upkeep, c.validate,
    c.shorten, c.stored, c.blind, fun _ _ _ => (c.start ..).map _, c.blindEval, c.finalize,
    fun _ _ => (c.finish ..).map _, c.evaluate, c.verify, c.xfn, c.fn⟩ (fun st r => ?_) false
  have := h.few st.1 r
  show Cl.Leaves _ (_ <$> C.finish st.1 r)
  generalize C.finish st.1 r = p at this
  induction p with
  | pure a => exact this
  | query q k ih => exact fun r => ih r (this r)
  | sample p k ih => exact fun r => ih r (this r)

/-- A weight may be lowered where no call is made. -/
theorem Cost.off {X : Type} {RX : X → Type} {c : Comp X RX β} {w b : X → ℕ} {n}
    (h₁ : c.Cost w n) (h₀ : c.Cost b 0) {X' : Type} {RX' : X' → Type} {σ} {g : ∀ x, σ → Comp X' RX' (RX x × σ)}
    {w' : X' → ℕ} (hg : ∀ x s, b x = 0 → (g x s).Cost w' (w x)) (s) : (c.sim g s).Cost w' n := by
  induction h₁ generalizing s with
  | pure a n => exact .pure ..
  | query q k n _ ih =>
    obtain ⟨e, hk⟩ := h₀.of_query
    exact (hg q s (by omega)).bind fun o => ih _ ((hk _).mono (by omega)) _
  | sample p k n _ ih => exact .sample _ _ _ fun x => ih x (h₀.of_sample x) s

/-- The whole game. -/
noncomputable abbrev dummyProg (K : Kit S O) (C : S.ClientSim) (lim : ℕ∞) (Z : Env M (fun _ => False) Leak α) :=
  serve (both S.servers ((S.simulated C.marked false).clients ⊤)) (midAdv K false lim Z) ({}, {})

include h in
theorem bad_midAdv : Calls (midAdv K false lim Z) wBad 0 :=
  calls_midAdv h (v := fun _ => 0) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
    (fun q e => by simp only [wBad]; omega) (Calls.zero Z)

include h in
theorem cost_dummyProg (hZ : Bound Z qH u qU qE qV qL qS qF) :
    (dummyProg K C lim Z).Cost (Sum.elim M.cost fun _ => 1) (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) := by
  refine Cost.off (cost_midAdv h hZ) (bad_midAdv h) ?_ _
  rintro (q | q | q) s e
  · exact Cost.map (Cost.ask ..) _
  · simp only [wBad, Sum.elim_inr] at e
    exact cost_hon ((cost_servers h.costs q _ (by omega) (by omega)).map _)
  · exact cost_hon ((qbound_clients _ (marked_costs h) ..).map _)

theorem _root_.Sylvanite.Comp.Leaves.mono {X : Type} {RX : X → Type} {p p' : β → Prop} {c : Comp X RX β}
    (h : c.Leaves p) (e : ∀ a, p a → p' a) : c.Leaves p' := by
  induction h with
  | pure a => exact .pure (e _ a)
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem _root_.Sylvanite.Comp.Leaves.and {X : Type} {RX : X → Type} {p p' : β → Prop} {c : Comp X RX β}
    (h : c.Leaves p) (h' : c.Leaves p') : c.Leaves fun a => p a ∧ p' a := by
  induction h with
  | pure a => cases h'; exact .pure ⟨a, ‹_›⟩
  | query _ ih => cases h'; rename_i e; exact .query fun r => ih r (e r)
  | sample _ ih => cases h'; rename_i e; exact .sample fun r => ih r (e r)

/-- The sizes of the lists in the final state. -/
theorem sizes (hZ : Bound Z qH u qU qE qV qL qS qF) : Comp.Leaves (fun o => o.2.keys.length ≤ u ∧
    o.2.f.held.length ≤ qL ∧ o.2.own.length ≤ (qS + qF) * S.nOut) (midAdv K false lim Z) := by
  have touch : ∀ (l : List Bytes) (i t) (s : Mid), (l.foldl (fun s x => s.touch (i, t, x)) s).keys = s.keys ∧
      (l.foldl (fun s x => s.touch (i, t, x)) s).f = s.f ∧
      (l.foldl (fun s x => s.touch (i, t, x)) s).own = s.own := fun l i t => by
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl, rfl⟩
    | cons a l ih => exact fun s => ih _
  have step : ∀ q (s : Mid), Comp.Leaves (fun o => o.2.keys.length ≤ s.keys.length + (match q with | .key _ => 1 | _ => 0) ∧
      o.2.f.held.length ≤ s.f.held.length + (match q with | .cli q => q.wLoad | _ => 0) ∧
      o.2.own.length ≤ s.own.length + (match q with | .cli q => q.wStart + q.wFinish | _ => 0) * S.nOut)
      (mid (M := M) K false lim q s) := by
    intro q s
    rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;>
      simp only [mid, Bool.false_eq_true, if_false, Cli.wLoad, Cli.wStart, Cli.wFinish]
    · exact h.elim
    · exact .map _ fun _ => by simp
    · split; exacts [.pure (by simp), .map _ fun _ => by simp]
    · split; exacts [.pure (by simp), .map _ fun _ => by simp]
    · split; · exact .pure (by simp)
      refine .bind _ fun r => ?_
      split
      · exact .pure (by split <;> [split; skip] <;> simp [Mid.put])
      · exact .pure (by simp)
    · split; exacts [.pure (by simp), .map _ fun _ => by simp [Mid.touch]]
    · split; exacts [.pure (by simp), .map _ fun _ => by simp [Mid.touch]]
    · refine .bind _ fun r => ?_
      split <;> exact .bind _ fun _ => .pure (by simp)
    · split; · exact .map _ fun _ => by simp
      split; · exact .map _ fun _ => by simp
      rw [bind_map_left]
      refine .bind _ fun _ => .bind _ fun r => ?_
      split
      · exact .bind _ fun _ => .pure (by simp [Mid.put]; omega)
      · exact .pure (by simp)
    · split; · exact .pure (by simp)
      split; · exact .pure (by simp)
      refine .bind _ fun r => ?_
      split
      · exact .pure (by split <;> simp)
      · exact .pure (by simp [Mid.put])
      · split <;> exact .bind _ fun _ => .bind _ fun _ => .pure (by simp [touch, Mid.put]; omega)
  have one : ∀ {w : Call (fun _ : Q => False) → ℕ} {n} (μ : Mid → ℕ) (c : ℕ), μ {} = 0 → Calls Z w n →
      (∀ q s, Comp.Leaves (fun o => μ o.2 ≤ μ s + w q * c) (mid (M := M) K false lim q s)) →
      Comp.Leaves (fun o => μ o.2 ≤ n * c) (midAdv K false lim Z) := fun μ c h0 hw hs => by
    rw [midAdv, wrap_eq]
    have := Comp.Leaves.sim_count (h := wrapH (mid (M := M) K false lim)) (fun k s => μ s ≤ k * c)
      (fun k n s e => e.trans (by nlinarith)) (by
        rintro (q | q) k s e
        · exact .map _ fun _ => by simpa using e
        · exact (hs q s).mono fun o a => a.trans (by simp [add_mul, e])) hw (k := 0) (s := {}) (by simp [h0])
    simpa using this
  have a := one (·.keys.length) 1 rfl hZ.key fun q s => (step q s).mono fun o e => by
    refine e.1.trans (le_of_eq ?_); cases q <;> simp
  have b := one (·.f.held.length) 1 rfl hZ.load fun q s => (step q s).mono fun o e => by
    refine e.2.1.trans (le_of_eq ?_); cases q <;> simp
  have c := one (·.own.length) S.nOut rfl (hZ.start.add hZ.finish) fun q s => (step q s).mono fun o e => by
    refine e.2.2.trans (le_of_eq ?_); cases q <;> simp
  exact (a.and (b.and c)).mono fun o e => by simpa using e

/-- Two honest keys have one reference. -/
def Twins (ks : List (Option (Bytes × Bytes))) : Prop :=
  ¬ ks.Pairwise fun a b => ∀ x ∈ a, ∀ y ∈ b, x.2 ≠ y.2

def pub (S : Scheme Q R Leak) (k : Option (S.SK × Bytes)) : Option (Bytes × Bytes) :=
  k.map fun k => (k.2, S.ref k.1)

/-- Notes the keys that the servers announce. -/
def noteKeys : ∀ q : Srv, List (Option (Bytes × Bytes)) →
    M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × List (Option (Bytes × Bytes)))
  | .key src, s => (fun r => (r, s ++ [r.2])) <$> call (RG := Srv.Ans Leak) (.key src)
  | q, s => (·, s) <$> call (RG := Srv.Ans Leak) q

theorem twins_le {ok} (hM : M.Pointwise ok) {εD εF} (hd : S.KdfCore M εD) (hf : S.FreshCore M εF)
    {A : M.Adv Srv (Srv.Ans Leak) β} {n} (h₁ : Model.Hashes A n) (h₂ : Calls A Srv.wKey u) :
    Pr (M.run (serve S.servers A {})) (fun o => Twins (o.2.keys.map (pub S))) ≤ εD n u + u ^ 2 * εF := by
  have noted : ∀ (T : Scheme Q R Leak) (ks : ℕ → Option T.Minted) (E : List _ → Prop),
      Pr (M.run (Prod.fst <$> serve (T.preset ks) (Prod.snd <$> wrap noteKeys A []) {})) E =
        Pr (M.run (serve (T.preset ks) A {})) fun o => E (o.2.keys.map (pub T)) := fun T ks E => by
    rw [serve_map, serve_wrap_of _ _ (fun q s => (fun o => (o.1, match q, o.1 with
      | .key _, r => s.1 ++ [r.2] | _, _ => s.1, o.2)) <$> T.preset ks q s.2) (by
        intro q s; cases q <;> simp [noteKeys, Functor.map_map]), Functor.map_map, Functor.map_map]
    refine (congrArg (Pr · E) (Cl.map_eq hM (fun _ (x : _ × T.Servers) (y : T.Servers) =>
      x.2 = y ∧ x.1 = y.keys.map (pub T)) (h' := T.preset ks) ?_ A (s := ([], {})) (s' := {})
      (f := fun o => o.2.1) (f' := fun o => o.2.keys.map (pub T)) (fun _ _ => ⟨rfl, rfl⟩)
      fun _ _ _ _ _ e => e.2)).trans (by rw [run_map', Pr_map])
    rintro H - q ⟨l, s⟩ _ ⟨rfl, hl⟩
    dsimp only at hl
    subst hl
    rw [eval_map]
    refine Lift.map_left (Lift.refl _ fun o ho => ⟨rfl, rfl, ?_⟩)
    cases q
    case key src =>
      simp only [preset, eval_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨⟨_ | seed, s'⟩, h1, h2⟩ := ho
      · simp at h2; subst h2; simp [show s'.keys = s.keys from (newSeed_keys h1).1, pub]
      · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
        obtain ⟨k, -, h2⟩ := h2
        simp at h2; subst h2; simp [show s'.keys = s.keys from (newSeed_keys h1).1, pub]
    all_goals
      rcases early_keys ho with ⟨-, e⟩ | ⟨e, -⟩
      exacts [by simp only [e], by cases e]
  have hB : Model.Hashes (Prod.snd <$> wrap noteKeys A []) n :=
    (Hashes.wrap (w := fun _ => 0) (m := 0) (fun q s => by cases q <;> exact (Hashes.call _).map _) h₁
      (Calls.zero A) _).map _
  have cB : Calls (Prod.snd <$> wrap noteKeys A []) Srv.wKey u :=
    (Calls.wrap (fun q s => by cases q <;> exact (Calls.call _ _).map _) h₂ _).map _
  have := (hd _ _ _ hB cB Twins).1
  rw [Scheme.real, Scheme.real, ← early_none, ← early_none, noted, noted, early_none, early_none] at this
  refine this.trans ((add_comm ..).trans_le (add_le_add le_rfl ?_))
  rw [serve_early hM S.fresh_fresh u]
  refine le_trans ?_ ((keys_fresh (S := S.fresh) hM hf u).trans (by
    gcongr; exact_mod_cast (Nat.choose_le_pow u 2)))
  refine Cl.avg_le hM fun H _ τ e t => ?_
  rw [at_run_hon_bind, at_run_hon, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun ks hks => ?_
  classical
  split_ifs with c
  swap; · exact Pr_le_one ..
  refine (pr_eq_zero fun o ho => ?_).le
  rw [Cl.serve_at H e t] at ho
  have m := serve_measure e t (h := S.fresh.preset (ks[·]?)) (·.keys.length)
    (fun q s o ho => (early_length ho).le) h₂ {} o (by rwa [← Cl.serve_at H e t] at ho)
  have i := serve_inv e t (fun s : S.fresh.Servers => ∀ (i : ℕ) k, s.keys[i]? = some (some k) → ∀ x : S.fresh.Minted, ks[i]? = some x →
    x.2 = some k) (fun q s hs o ho i k hi x hx => by
      rcases early_keys ho with ⟨-, e⟩ | ⟨-, k', e, e'⟩
      · exact hs i k (e ▸ hi) x hx
      · rw [e] at hi
        rcases Nat.lt_trichotomy i s.keys.length with l | rfl | l
        · exact hs i k (by rwa [List.getElem?_append_left l] at hi) x hx
        · simp at hi; subst hi; exact ((e' x hx).resolve_left (by simp)).symm
        · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi) A (by simp) o ho
  rw [Twins, not_not, List.pairwise_map, List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at c
  have len := keys_length hks
  intro a b ha hb ab x hx y hy e
  simp only [pub, Option.mem_def, Option.map_eq_some_iff] at hx hy
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', rfl⟩ := hy
  have ha' : a < ks.length := by simp at m; omega
  have hb' : b < ks.length := by simp at m; omega
  exact c a b ha' hb' ab ⟨k, k', Prod.ext (i a k (by simp [ha, hk]) _ (List.getElem?_eq_getElem ha'))
    (i b k' (by simp [hb, hk']) _ (List.getElem?_eq_getElem hb')), e⟩

end Sylvanite.Final.Uc.Wrap.Keys
