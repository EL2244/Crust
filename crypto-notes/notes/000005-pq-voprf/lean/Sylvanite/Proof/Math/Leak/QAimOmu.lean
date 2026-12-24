import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Quantum.LeakInst
/-! The operations of the reductions for one-more unforgeability, call by call. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Model Scheme Bridge Suite Seeding Leak Nizk Consts
open Quantum hiding hon
open Sylvanite.Comp hiding pure

theorem cost_sim_off {X Y σ α : Type} {RX : X → Type} {RY : Y → Type} {w bad : X → ℕ} {v : Y → ℕ}
    {k : ∀ x, σ → Comp Y RY (RX x × σ)} (hk : ∀ x s, bad x = 0 → (k x s).Cost v (w x))
    {c : Comp X RX α} {n} (h : c.Cost w n) (h0 : c.Cost bad 0) (s) : (c.sim k s).Cost v n := by
  induction h generalizing s with
  | pure => exact .pure ..
  | sample p f n _ ih => exact .sample _ _ _ fun b => ih b (h0.of_sample b) s
  | query x f n _ ih =>
    obtain ⟨a, b⟩ := h0.of_query
    exact (hk x s (Nat.le_zero.1 a)).bind fun o => ih o.1 ((b o.1).mono (Nat.zero_sub _).le) o.2

section
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type} {p₀ : M.E → ℕ} {v : Q → ℕ}
  {S : Scheme Q R Leak} {n cK cE cV : ℕ}

variable (v S) in
/-- What the servers' programs cost at the weights `v`. -/
structure Scheme.Serves (cK cE cV : ℕ) : Prop where
  keyGen : ∀ s, (S.keyGen s).Cost v cK
  upkeep : ∀ k, (S.upkeep k).Cost v cK
  blindEval : ∀ k t r, (S.blindEval k t r).Cost v cE
  verify : ∀ k t x y, (S.verify k t x y).Cost v cV

theorem Owns.guessAt (f : Serves v S cK cE cV) {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qK qU qE qV}
    (h : Owns p₀ v A n) (hK : Calls A Srv.wKey qK) (hU : Calls A Srv.wUpkeep qU)
    (hE : Calls A Srv.wEval qE) (hV : Calls A Srv.wCheck qV) (h0 : Calls A wOther 0) (u) [NeZero u] (k) :
    Owns p₀ v (S.fresh.guess u A k) (n + (cK * (qK + qU) + cE * qE + cV * qV)) := by
  have seed : ∀ src s, (S.fresh.newSeed src s).Cost v 0 := by
    rintro (_ | ⟨j, l⟩) s
    · exact (Cost.coin _ _).map _
    simp only [newSeed]; split
    exacts [.pure _ _, .bind (m := 0) (.coin _ 0) fun _ => .bind (m := 0) (.coin _ 0) fun _ => .pure _ _]
  have srv : ∀ q, wOther q = 0 → ∀ s, (S.fresh.servers q s).Cost v
      (cK * (q.wKey + q.wUpkeep) + cE * q.wEval + cV * q.wCheck) := fun q hq s => by
    cases q with
    | key src =>
      refine .bind' (m := cK) (seed _ _) ?_ (by simp [Srv.wKey, Srv.wUpkeep]; omega)
      rintro ⟨_ | sd, s'⟩
      exacts [.pure _ _, .bind (m := 0) (f.keyGen _) fun _ => .pure _ _]
    | corrupt => rw [Scheme.servers, onKey]; split <;> exact .pure _ _
    | upkeep =>
      rw [Scheme.servers, onKey]; split
      exacts [(((f.upkeep _).map _).map _).mono (by simp [Srv.wKey, Srv.wUpkeep]; omega), .pure _ _]
    | eval =>
      rw [Scheme.servers, onKey]; split
      exacts [(((f.blindEval ..).map _).map _).mono (by simp [Srv.wEval]; omega), .pure _ _]
    | check =>
      rw [Scheme.servers, onKey]; split
      exacts [(((f.verify ..).map _).map _).mono (by simp [Srv.wCheck]), .pure _ _]
    | _ => cases hq
  refine .sample _ _ _ fun i => Cost.map ?_ _
  rw [wrap_eq]
  refine cost_sim_off (bad := Sum.elim (fun _ => 0) wOther) ?_
    (Cost.add h ((((hK.add hU).smul cK).add (hE.smul cE)).add (hV.smul cV))) h0 _
  rintro ((e | q) | q) s b
  iterate 2 exact Cost.map (Cost.ask ..) _
  refine Cost.mono (n := cK * (q.wKey + q.wUpkeep) + cE * q.wEval + cV * q.wCheck) ?_ (by simp [wOwn])
  have p := fun q n => (Owns.call (p₀ := p₀) (v := v) (M := M) (RG := fun q : One => q.srv.Ans Leak) q).mono
    (Nat.zero_le n)
  change Cost _ (S.fresh.others i k q s) _
  cases q <;> simp only [Scheme.others] <;> (try split_ifs) <;> first
    | exact (Owns.hon (srv _ b _)).map _
    | exact (p ..).map _
    | exact ((Owns.hon (seed ..)).map _).mono (Nat.zero_le _)
end

variable {P : Params} {C : Consts P} {M : Reg Bytes}

section
variable {N : Proofs P C.hashes} {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R}
  {E : (C.suite N).cl.Thin} {sz : (C.seeding N).Q → ℕ} {iH cv ca aA m qE qV : ℕ}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}

/-- Two for a string, `sz` for a typed query. -/
abbrev bySize₂ (sz : (C.seeding N).Q → ℕ) : TQ C N → ℕ := Sum.elim (fun _ => 2) sz

theorem owns_up₂ {G RG α} {A : (Qrom M).Adv G RG α} {n} (h : Model.Hashes A n) :
    Owns (M := qromT β M) (Qrom M).cost (bySize₂ sz) (upA β.lower askStr A) (2 * n) := by
  refine Cost.subst ?_ (h.smul 2)
  rintro ((e | q) | q)
  exacts [(Cost.ask _).mono (Nat.le_mul_of_pos_left _ two_pos), Cost.ask _, Cost.ask _]

theorem size_recheck (z : SizesR E ρ sz iH cv ca) (k t r) :
    ((C.seeding N).lift (recheck k t r)).Cost sz (iH + cv) := by
  unfold recheck
  simp only [Seeding.lift, Comp.subst_bind]
  refine Cost.bind ((Cost.ask _).mono (z.ht ..)) fun x => ?_
  split
  · erw [liftCl, subst_subst]; exact Cost.subst (fun q => Cost.ask _) (z.verify ..)
  · exact .pure ..

theorem cache_ops (z : SizesR E ρ sz iH cv ca) (W t)
    (hx : ∀ pk π, ((C.seeding N).lift (expandKey pk π)).Cost sz aA) {A : OneAdv (qromT β M) ℕ}
    (h : ∀ k, Owns (M := qromT β M) (Qrom M).cost (bySize₂ sz) (A k) m)
    (hE : ∀ k, Calls (A k) One.wEval qE) (hV : ∀ k, Calls (A k) One.wCheck qV) (k) :
    (playR β E ρ k (cache W t A k.pk k.π)).Cost opsS
      (aA + (m + (3 * iH + (cv + ca) + 1) * qE + 3 * iH * qV) + 3 * iH * (qE * P.nMain + 1)) := by
  have up : ∀ {α n} {c : (C.seeding N).M α}, c.Cost sz n →
      (alone (hon (liftR c)) : (qromT β M).Adv _ (C.suite N).OR α).Cost
        (Seeding.wCall 1 1 0 iH cv ca sz (Qrom M).cost) n := fun h =>
    Cost.subst (w := fun x => Seeding.wCall 1 1 0 iH cv ca sz (Qrom M).cost (.inl x)) (fun _ => Cost.ask _)
      (Cost.subst (w := Sum.elim (fun _ => 2) sz) (by
        rintro (_ | q); exacts [Cost.ask _, (Cost.ask _).mono (one_mul _).le]) (Cost.liftR h))
  refine (cost_playS (a := 1) (b := 1) (s := 0) (qE := qE) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z k
    (Cost.mono_weight (w := Seeding.wCall 1 1 0 iH cv ca sz (Qrom M).cost) ?_ (Cost.bind
      (m := m + (3 * iH + (cv + ca) + 1) * qE + 3 * iH * qV) (up (hx ..))
      fun ck => Cost.map ?_ _)) ?_).mono (le_of_eq (by rw [one_mul, add_zero]; rfl))
  · rintro (((_ | _) | _ | _) | _ | _ | _) <;> exact le_rfl
  · rw [wrap_eq]
    refine Cost.sim ?_ (Cost.add (Cost.add (h _) ((hE _).smul _)) ((hV _).smul _)) _
    rintro ((e | b | q) | q) s
    · exact Cost.map (Cost.ask ..) _
    · exact Cost.map (Cost.ask ..) _
    · exact Cost.map ((Cost.ask _).mono (by show 1 * sz q ≤ sz q + 0 + 0; omega)) _
    refine Cost.mono (cached_cost (M := qromT β M)
      (v := fun q => (3 * iH + (cv + ca) + 1) * q.wEval + 3 * iH * q.wCheck) ck _
      (fun t r _ _ => (up (size_recheck z ..)).mono ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ _ _ => ?_) q s)
      (Nat.add_le_add_right (Nat.le_add_left ..) _)
    · show _ ≤ (3 * iH + (cv + ca) + 1) * 1 + 3 * iH * 0; omega
    · show 1 * (3 * iH + (cv + ca)) + 1 + 0 * _ ≤ (3 * iH + (cv + ca) + 1) * 1 + 3 * iH * 0; omega
    · show 3 * (1 * iH) + 0 ≤ (3 * iH + (cv + ca) + 1) * 0 + 3 * iH * 1; omega
  · exact ((Calls.alone _ _).bind fun k => (Calls.wrap (cached_cost (v := One.wEval) k _ (fun _ _ _ _ =>
      (Calls.alone _ _).mono (Nat.zero_le _)) (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ _ => le_rfl)
      (hE _) _).map _).mono (by omega)

theorem owns_redKey {L : N.Shows} {kept W} {p₀ : (qromT β M).E → ℕ} {a b}
    (h₁ : ∀ pk π, ((C.seeding N).lift (Leak.own L kept pk π)).Cost sz a)
    (h₂ : ∀ s, sz (.inl (.inl (.expA s))) ≤ b) (h₃ : ∀ k t, sz (.inl (.inl (.ht k t))) ≤ iH)
    {A : OneAdv (qromT β M) Shown} (h : ∀ k, Owns p₀ (bySize₂ sz) (A k) m)
    (hV : ∀ k, Calls (A k) One.wCheck qV) (k) :
    Owns p₀ (bySize₂ sz) (redKey L W kept A k) (a + (b + (m + iH * qV))) := by
  unfold redKey told
  split
  swap; · exact .pure ..
  refine Cost.bind (Owns.hon (Cost.liftR (h₁ ..))) fun g => Cost.bind (Owns.hon (Cost.liftR ?_))
    fun ld => (Owns.wrapAt (calls_cost (c := iH) g ld _ (fun t x y b => Owns.hon (Cost.liftR ?_))
      (by simp [wOwn])) (h _) ((hV _).smul iH) ()).map _
  · erw [loadShown, Seeding.lift, subst_map]
    exact Cost.map ((Cost.ask _).mono (h₂ _)) _
  · unfold checkShown; split
    · erw [Seeding.lift, subst_map]
      exact Cost.map ((Cost.ask _).mono (h₃ ..)) _
    · exact .pure ..

theorem calls_redKey {L : N.Shows} {kept W} {M : Model (TQ C N) (TR C N)} {A : OneAdv M Shown} {w}
    (h : ∀ k, Calls (A k) w m) (k) : Calls (redKey L W kept A k) w m := by
  unfold redKey told
  split
  · exact Cost.bind0 (Calls.alone ..) fun g => Cost.bind0 (Calls.alone ..) fun ld =>
      (Calls.wrap (calls_cost (c := 0) g ld _ (fun _ _ _ _ => Calls.alone ..) (by simp)) (h _) ()).map _
  · exact .pure ..
end

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k) (z : LazySizes C c k)
include z

theorem size_expandKey (pk π) : ((C.seeded c k).lift (expandKey pk π)).Cost
    (lazySize (bridge h (proofBytes h f))) (2 ^ 27) := by
  have p := static_prices h f
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul z.n z.B
  exact Asks.cost (asks_lift (.bind (m := 3) (p.hExpA _)
    (fun _ => .bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl) (by omega)))

theorem size_keyGen (s) : ((C.seeded c k).keyGen s).Cost (lazySize (bridge h (proofBytes h f)))
    (2 ^ 49 - 2 ^ 27) := by
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul z.n z.B
  have a2 : (8 + P.e) * C.B ≤ 9 * 2 ^ 20 := Nat.mul_le_mul (by have := h.e; omega) z.B
  have kB := z.kB
  have k1 := z.pk.1
  refine (Asks.cost ((static_prices h f).keyGen s)).mono
    ((Nat.mul_le_mul z.tries.2 (?_ : _ ≤ num(nonceBlocks + 2) * 2 ^ 32)).trans (by norm_num))
  simp only [provePrice]; omega

theorem size_wEvaluate (W sk t r) : ((C.seeded c k).wEvaluate W sk t r).Cost
    (lazySize (bridge h (proofBytes h f))) (2 ^ 23) := by
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) :=
    Nat.mul_le_mul (by have := z.cl.2.1; omega) (by have := z.cB; omega)
  have := z.cl.2.2
  have := h.e
  refine (Asks.cost ((static_prices h f).wEvaluate W ..)).mono ?_
  simp only [verifyPrice]; omega

omit z in
theorem size_wPrf (W kid key t x) : ((C.seeded c k).wPrf W kid key t x).Cost
    (lazySize (bridge h (proofBytes h f))) 67 :=
  (Asks.cost ((static_prices h f).wPrf W ..)).mono (by have := h.e; omega)

theorem size_expA (s) : lazySize (bridge h (proofBytes h f)) (.inl (.inl (.expA s))) ≤ 81 * 2 ^ 20 :=
  (of_ticks ((static_prices h f).expA s)).1.trans
    (show P.n * P.n * C.B ≤ 81 * 2 ^ 20 from Nat.mul_le_mul z.n z.B)

theorem serves_typed {Leak} {W} (Y : Parties C (proofs C.hashes c k) Leak) (Good) {cV}
    (h₁ : ∀ s, (Y.keyGen s).Cost (lazySize (bridge h (proofBytes h f))) (2 ^ 49 - 1))
    (h₂ : ∀ a b, (Y.upkeep a b).Cost (lazySize (bridge h (proofBytes h f))) (2 ^ 49))
    (h₃ : ∀ a t r, (Y.blindEval a t r).Cost (lazySize (bridge h (proofBytes h f))) (2 ^ 23))
    (h₄ : ∀ a t x y, (Y.verify a t x y).Cost (lazySize (bridge h (proofBytes h f))) cV) :
    Serves (bySize₂ (lazySize (bridge h (proofBytes h f)))) (typed W Y Good) (2 ^ 49) (2 ^ 23) cV := by
  refine ⟨fun s => ?_, fun _ => (Cost.liftR (h₂ ..)).map _, fun _ _ _ => Cost.liftR (h₃ ..),
    fun _ _ _ _ => Cost.liftR (h₄ ..)⟩
  show Cost _ (match Function.partialInv encD s with | none => _ | some s => _) _
  split
  · exact .pure ..
  refine Cost.liftR (Cost.bind' (m := 1) (h₁ _) ?_ (by norm_num))
  rintro ⟨l, _ | ⟨a, k⟩⟩
  exacts [.pure .., Cost.bind (m := 0) (Asks.cost (asks_extra ((static_prices h f).kid2 _))) fun _ => .pure ..]

variable {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f)) {a : ℕ}
  (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) (Y cc pub t)
  {n : Count} (h1 : n.value = 0) (h2 : n.session = 0) (h3 : n.close = 0)
include eβ h1 h2 h3

omit z eβ in
theorem others_zero {Leak} {A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery} (a : AtServers A n) :
    Calls A wOther 0 := by
  have c : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls A w m := fun h => h.mono_weight (by simp)
  have := ((c a.value).add (c a.session)).add (c a.close)
  rwa [h1, h2, h3] at this

/-- The forger of `Data.forger`, for any number `u` of keys. -/
theorem omu_ops {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery} (a : AtServers A n) (u key) :
    ((T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub).body
      (cache T.W t (T.qguess u A)) key).Cost opsS
      (n.ops + 2 ^ 49 * (n.key + n.upkeep + 1)) := by
  have a' := a.qbound (C := C) (N := proofs C.hashes c k) T.β.lower
  have o : Calls (upA T.β.lower askStr A) wOther 0 := .upA (others_zero h1 h2 h3 a)
  have m := Nat.mul_le_mul_left n.eval z.main
  have s : Serves (bySize₂ (lazySize T.β)) T.sch (2 ^ 49) (2 ^ 23) 67 := by
    rw [eβ]
    exact serves_typed h f z _ _ (fun _ => ((size_keyGen h f z _).map _).mono (by norm_num))
      (fun _ _ => .pure ..) (fun _ _ _ => (size_wEvaluate h f z ..).map _)
      fun _ _ _ _ => (size_wPrf h f ..).map _
  refine (cache_ops (β := T.β) (eβ ▸ sizes_lazy h f z ok hn ha pk) T.W t (eβ ▸ size_expandKey h f z)
    (Owns.guessAt s (owns_up₂ a.hash) a'.key a'.upkeep a'.eval a'.check o (u - 1 + 1))
    (guess_eval a'.eval) (guess_check a'.check) key).mono ?_
  rw [Count.ops]; omega

/-- The forger of `Data.forgerL`. -/
theorem omu_opsL {A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery} (a : AtServers A n) (u key) :
    ((T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub).body (cache T.W t
      (redKey (shows _ c k) T.W (keptLazy C c k) (guessOne (shows _ c k) T.W T.Good T.β u A))) key).Cost opsS
      (n.ops + 2 ^ 49 * (n.key + n.upkeep + 1)) := by
  have a' := QPrfL.qboundL (T := T) a
  have o : Calls (upA T.β.lower askStr A) wOther 0 := .upA (others_zero h1 h2 h3 a)
  have m := Nat.mul_le_mul_left n.eval z.main
  have sz := sizes_lazy h f z ok hn ha pk
  have hL := shows_ok C.hashes c k
  have s : Serves (bySize₂ (lazySize T.β)) (T.SL (shows _ c k)) (2 ^ 49) (2 ^ 23) (65 + 67) := by
    rw [eβ]
    exact serves_typed h f z _ _
      (fun _ => (cost_keyGenLoad hL (size_expA h f z) (size_keyGen h f z _)).mono (by norm_num))
      (fun _ _ => (cost_upkeep hL (size_expA h f z) (size_keyGen h f z)).mono (by norm_num))
      (fun _ _ _ => (size_wEvaluate h f z ..).map _) fun _ _ _ _ => Leak.cost_verify T.W sz.ht (size_wPrf h f ..)
  have w : ∀ pk π, ((C.seeded c k).lift (Leak.own (shows _ c k) (keptLazy C c k) pk π)).Cost
      (lazySize T.β) (2 ^ 49 - 2 ^ 28) := fun _ _ => by
    have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul z.n z.B
    have kB := z.kB
    have k1 := z.pk.1
    rw [eβ]
    refine (Asks.cost (asks_lift (asks_own (static_prices h f) (m := 2 ^ 28)
      (fun q => spend_cost (size_pk h f z q)) ..))).mono ((Nat.add_le_add_right
      (Nat.mul_le_mul z.tries.2 (?_ : _ ≤ num(nonceBlocks + 2) * 2 ^ 32)) _).trans (by omega))
    simp only [provePrice]; omega
  refine (cache_ops (β := T.β) (eβ ▸ sz) T.W t (eβ ▸ size_expandKey h f z)
    (owns_redKey (W := T.W) w (eβ ▸ size_expA h f z) (eβ ▸ sz.ht)
      (Owns.guessAt s (owns_up₂ a.hash) a'.key a'.upkeep a'.eval a'.check o (u - 1 + 1)) (guess_check a'.check))
    (calls_redKey (guess_eval a'.eval)) (calls_redKey (guess_check a'.check)) key).mono ?_
  rw [Count.ops]; omega

end Sylvanite.Final
