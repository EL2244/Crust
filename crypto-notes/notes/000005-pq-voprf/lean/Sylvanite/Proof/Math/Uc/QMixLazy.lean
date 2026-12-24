import Sylvanite.Proof.Math.Uc.QMixPin
import Sylvanite.Proof.Math.Uc.QMixTwoCl
import Sylvanite.Proof.Math.Uc.QMixLower
import Sylvanite.Proof.Math.Uc.QMixCost
/-! The clients inside may read lazily, and then ask few strings. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Nizk Bridge Consts Suite Seeding
open Sylvanite.Comp hiding pure

section Generic
variable {Q G σ α Leak : Type} {R : Q → Type} {RG : G → Type}

theorem patchedLaw_congr [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
    {h h' : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)} (e : ∀ g s H, (h g s).eval H = (h' g s).eval H)
    (b) (c : Comp (Op R M ⊕ G) (SumR OpR RG) α) (s) : patchedLaw b h c s = patchedLaw b h' c s := by
  have : ∀ H, Unp.patchedAt (M := M) H b h = Unp.patchedAt H b h' := fun H => by
    funext x t; cases x <;> simp only [Unp.patchedAt, e]
  refine qrom_congr fun H => ?_
  have m : ∀ h, evalAt (Prod.fst <$> c.sim (patched b h) ([], s)) H =
      (evalAt (c.sim (patched b h) ([], s)) H).map Prod.fst := fun h => by
    rw [← eval_den, ← eval_den, ← eval_map]; simp only [den, sim_map, Functor.map_map]
  exact (m h).trans (Eq.trans (by rw [Unp.evalAt_patched, Unp.evalAt_patched, this]) (m h').symm)

variable {S : Scheme Q R Leak} {H H' : ∀ q, R q} (h : S.Stable H H')
include h

theorem same_onKey {β} (s i) (d : β) {c} (hc : ∀ k pk, SameLaw H H' (c k pk)) :
    SameLaw H H' (S.onKey s i d c) := by
  unfold Scheme.onKey; split
  exacts [(hc ..).map _, .pure _]

theorem same_key (src s) : SameLaw H H' (S.servers (.key src) s) := by
  refine SameLaw.bind ?_ ?_
  · rcases src with _ | ⟨j, l⟩
    · exact (SameLaw.coin _).map _
    · simp only [Scheme.newSeed]; split_ifs
      · exact .pure _
      · exact (SameLaw.coin _).bind fun _ => (h.derive ..).bind fun _ => .pure _
  · rintro ⟨_ | seed, s⟩
    exacts [.pure _, (h.keyGen _).bind fun _ => .pure _]

theorem same_clients (lim q s) : SameLaw H H' (S.clients lim q s) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
  · exact (h.validate ..).bind fun _ => .pure _
  · split_ifs
    exacts [(h.stored ..).bind fun _ => .pure _, .pure _]
  · split
    exacts [(h.blind ..).bind fun _ => .pure _, .pure _]
  · split
    · split_ifs
      exacts [.pure _, (h.finalize ..).bind fun _ => .pure _]
    · exact .pure _
end Generic

theorem same_workT {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type}
    {S : Scheme (Q ⊕ Q') (SumR R R') Leak} {H H'} (h : S.Stable H H') (e : ∀ q, H (.inl q) = H' (.inl q))
    (g s) : SameLaw H H' (workT S S.blind g s) := by
  rcases g with q | _ | _ | _ | _ | (⟨_, h'⟩ | _ | _ | _ | _ | _ | _ | _)
  · exact (SameLaw.ask (e q)).map _
  · exact (h.validate ..).map _
  · exact (h.stored ..).map _
  · exact (h.blind ..).map _
  · exact (h.finalize ..).map _
  · exact h'.elim
  · exact (same_key h ..).map _
  · refine SameLaw.map (c := S.servers _ _) ?_ _
    simp only [Scheme.servers]
    refine same_onKey h _ _ _ fun _ _ => ?_
    exact .pure _
  · refine SameLaw.map (c := S.servers _ _) ?_ _
    simp only [Scheme.servers]
    refine same_onKey h _ _ _ fun _ _ => ?_
    exact (h.upkeep _).map _
  · refine SameLaw.map (c := S.servers _ _) ?_ _
    simp only [Scheme.servers]
    refine same_onKey h _ _ _ fun _ _ => ?_
    exact (h.blindEval ..).map _
  · refine SameLaw.map (c := S.servers _ _) ?_ _
    simp only [Scheme.servers]
    refine same_onKey h _ _ _ fun _ _ => ?_
    exact (h.evaluate ..).map _
  · refine SameLaw.map (c := S.servers _ _) ?_ _
    simp only [Scheme.servers]
    refine same_onKey h _ _ _ fun _ _ => ?_
    exact (h.verify ..).map _
  · exact (same_clients h ..).map _

/-! ### Attempts -/
section Attempts
variable {S : Suite} {X : S.cl.Sim} {code : X.Code} {α β : Type}

/-- The same under every table of programmed entries. -/
def SameP (H H' : ∀ q, S.cl.R q) (d : Comp (AP S.cl.R) APR α) : Prop :=
  letI := S.cl.decQ
  ∀ E, SameLaw H H' (d.sim patch E)

variable {H H' : ∀ q, S.cl.R q}
theorem SameP.bind {d : Comp (AP S.cl.R) APR α} {f : α → Comp (AP S.cl.R) APR β} (h : SameP H H' d)
    (hf : ∀ a, SameP H H' (f a)) : SameP H H' (d >>= f) := fun E => by
  rw [sim_bind]; exact (h E).bind fun o => hf _ _
theorem SameP.pure (a : α) : SameP H H' (Pure.pure a) := fun _ => rfl
theorem SameP.map {d : Comp (AP S.cl.R) APR α} (h : SameP H H' d) (f : α → β) : SameP H H' (f <$> d) :=
  h.bind fun _ => .pure _
theorem SameP.coin (p : PMF α) : SameP H H' (Comp.coin p) := fun _ => (SameLaw.coin p).map _
theorem SameP.retryN {d : Comp (AP S.cl.R) APR (Option α)} (h : SameP H H' d) (n) :
    SameP H H' (Suite.retryN d n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact h.bind fun | none => ih.map _ | some _ => .pure _

theorem same_simAttempt (hc : ∀ st K ρ z, SameP H H' (code st K ρ z)) (ck t h p) :
    SameP H H' (simAttempt code ck t h p) :=
  (SameP.coin _).bind fun | none => .pure _ | some _ => (hc _ _ _ _).map _

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (S.cl.R q)} {pr : S.cl.Q → ℕ} {n : ℕ}
theorem pays_simAttempt (hc : ∀ st K ρ z, letI := S.cl.decQ; Pays ι pr (code st K ρ z) n) (ck t h p) :
    letI := S.cl.decQ; Pays ι pr (simAttempt code ck t h p) n :=
  letI := S.cl.decQ
  ((Pays.coin _).bind (k := n) fun | none => .pure _ _ | some _ => (hc _ _ _ _).map _).mono (by omega)
end Attempts

theorem lowerLog_cost {Q : Type} {R : Q → Type} (β : Bridge Bytes Block Q R) (E : Log Q R) :
    (lowerLog β E).QBound (logPrice (fun q => Nat.card (β.I q)) E) := by
  have r : ∀ q is, (β.readList q is).QBound is.length := fun q is => by
    induction is with
    | nil => exact .pure _ _
    | cons i is ih => exact Cost.mono (.query _ _ _ fun _ => ih.map _) (by simp [add_comm])
  induction E with
  | nil => exact .pure _ _
  | cons e E ih =>
    refine Cost.bind (n := Nat.card (β.I e.1)) ?_ fun _ => ih.map _
    unfold restOf; split_ifs
    exacts [.pure _ _, ((r ..).map _).mono (by simp)]

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (ok : c.Ok) (h : C.Fits) (f : ProofFits c k)

/-! ### Costs -/

open Classical in
theorem pays_twoCode (st key x z) : letI := (C.suite (proofs C.hashes c k)).cl.decQ
    Pays (onCl (Z := C.seeded c k) fun q => lazyRead (bridge h (proofBytes h f)) (.inr q))
      (fun q => Nat.card ((bridge h (proofBytes h f)).I (.inl (.inr (.inl q)))))
      (twoCode ok C.hashes st key x z) (provePrice c.logN (c.μ + 3) c.B + 1) := by
  letI : DecidableEq (Nizk.Q _ _ _ _) := (c.sys C.hashes).decQ
  have : NeZero c.B := ⟨f.Bc⟩
  have e : Nat.card (Fin 2 × Fin c.B) ≤ 2 * c.B := by simp
  refine pays_two (dom := domOf C 0x40) (g := c.g) ((c.tail C.hashes).iop.comap (·, key)) f.Bc rfl rfl
    (fun q => ?_) (fun i d => ?_) (fun _ _ => ?_) _ _ _
  · exact ⟨lazy_count h f (.inl (.inr (.inl (.inl q)))) rfl rfl card_unit, card_unit⟩
  · exact ⟨lazy_count h f (.inl (.inr (.inl (.inr (.chal i d))))) rfl (I := Fin 2 × Fin c.B) rfl e, e⟩
  · rfl

theorem onStrings_cost {α β : Type} {d : Comp (AP (C.suite (proofs C.hashes c k)).cl.R) APR (Option β)} {n}
    (hd : letI := (C.suite (proofs C.hashes c k)).cl.decQ
      Pays (onCl (Z := C.seeded c k) fun q => lazyRead (bridge h (proofBytes h f)) (.inr q))
      (fun q => Nat.card ((bridge h (proofBytes h f)).I (.inl (.inr (.inl q))))) d n)
    (g : (ℕ × Option β) → Log Bytes (RB Bytes Block) → α) :
    (((liftR ((C.seeded c k).lift (attemptsOf d)) : Comp (TQ C _) (TR C _) _).subst
      (lazyRead (bridge h (proofBytes h f)))) >>= fun o =>
      g o.1 <$> lowerLog (bridge h (proofBytes h f)) (clLog o.2)).QBound (P.blindTries * n) := by
  letI := (C.suite (proofs C.hashes c k)).cl.decQ
  have := hd.retryN P.blindTries [] _ (fun o => g o.1 <$> lowerLog (bridge h (proofBytes h f)) (clLog o.2)) 0
    fun o => ((lowerLog_cost ..).map _).mono (by simp [logPrice, clLog, Function.comp_def])
  refine Cost.mono ?_ (le_of_eq (show P.blindTries * n + 0 + 0 = _ from rfl))
  refine (congrArg (fun a => Comp.QBound (a >>= _) _) ?_).mpr this
  simp only [attemptsOf, liftR, Seeding.lift, liftCl, subst_subst]
  congr 1; funext q
  erw [subst_ask, subst_ask, subst_ask]

/-- Strings per start of a session inside. -/
def startPrice (P : Params) (logN μ B : ℕ) : ℕ :=
  P.e * 64 + 1 + P.nMain + P.blindTries * (provePrice logN (μ + 3) B + 1)

theorem onStrings_bind {α γ} (β ι) (a : (C.suite (proofs C.hashes c k)).M γ)
    (b : γ → (C.suite (proofs C.hashes c k)).M (α × _)) :
    onStrings β ι (a >>= b) = ((liftR ((C.seeded c k).lift a) : Comp (TQ C _) (TR C _) _).subst ι) >>=
      fun r => onStrings β ι (b r) := by
  simp only [onStrings, liftR, Seeding.lift, Comp.subst_bind, bind_assoc]

theorem oneBlind_cost (ck t xs) : (onStrings (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f)))
    (oneBlind (twoCode ok C.hashes) ck t xs)).QBound (startPrice P c.logN c.μ c.B) := by
  have p := lazy_prices h f
  unfold oneBlind
  rw [onStrings_bind]
  refine Cost.bind' (asks_liftR (asks_lift (p.hHt ..)))
    (m := P.nMain * 1 + P.blindTries * (provePrice c.logN (c.μ + 3) c.B + 1)) (fun r => ?_)
    (by simp [startPrice, add_assoc])
  split
  swap; · exact .pure _ _
  rw [onStrings_bind]
  refine Cost.bind (asks_liftR (asks_lift (.forFin fun _ => (p.hH1 ..).map _))) fun x => ?_
  split_ifs
  · exact .pure _ _
  letI := (C.suite (proofs C.hashes c k)).cl.decQ
  exact onStrings_cost h f (((Pays.coin _).bind fun _ =>
    (pays_simAttempt (S := C.suite (proofs C.hashes c k)) (pays_twoCode ok h f) _ _ _ _).map _).mono (zero_add _).le) _

theorem blankBlind_cost (ck t) : (onStrings (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f)))
    (blankBlind (twoCode ok C.hashes) ck t)).QBound (startPrice P c.logN c.μ c.B) := by
  have p := lazy_prices h f
  unfold blankBlind
  rw [onStrings_bind]
  refine Cost.bind' (asks_liftR (asks_lift (p.hHt ..)))
    (m := P.blindTries * (provePrice c.logN (c.μ + 3) c.B + 1)) (fun r => ?_)
    (by simp only [startPrice]; omega)
  split
  swap; · exact .pure _ _
  exact onStrings_cost h f (pays_simAttempt (S := C.suite (proofs C.hashes c k)) (pays_twoCode ok h f) _ _ _ _) _

include h in
theorem startPrice_le (z : LazySizes C c k) : startPrice P c.logN c.μ c.B ≤ 2 ^ 38 := by
  obtain ⟨-, cB, -, -, -, main, ⟨bt, -⟩, ⟨c1, c2, -⟩, -⟩ := z
  have e := h.e
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  refine (Nat.add_le_add (?_ : _ ≤ 100) (Nat.mul_le_mul bt (?_ : _ ≤ 2 ^ 33 - 100))).trans (by norm_num)
    <;> (try simp only [provePrice]) <;> omega

variable (z : LazySizes C c k) (W : (C.suite (proofs C.hashes c k)).Codec) (Good : P.PkWit → Prop)
include z

theorem dummyStart_cost (ck info lens) : (dummyStart W (bridge h (proofBytes h f))
    (lazyRead (bridge h (proofBytes h f))) (twoCode ok C.hashes) ck info lens).QBound (2 ^ 38) := by
  unfold dummyStart; split
  · split_ifs
    exacts [.pure _ _, ((blankBlind_cost ok h f ..).map _).mono (startPrice_le h z)]
  · exact .pure _ _

theorem one_costs (fg) : (one W Good (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f)))
    (twoCode ok C.hashes) fg).Costs (2 ^ 30) (2 ^ 38) 32 where
  validate := (lazy_costs_le z W Good).validate
  stored := (lazy_costs_le z W Good).stored
  finish := (lazy_costs_le z W Good).finalize
  start ck t xs := by
    simp only [one]; split
    exacts [((oneBlind_cost ok h f ..).map _).mono (startPrice_le h z), .pure _ _]

/-! ### Lazy reading changes nothing -/
omit z
variable (s : C.Small c k) (y : LazyFits c k)
include s y

open Classical in
theorem same_twoCode (O st key x z) : SameP (S := C.suite (proofs C.hashes c k))
    (fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun q => fullFn (bridge h (proofBytes h f)) O (.inr (.inl (.inr (.inl q)))))
    (twoCode ok C.hashes st key x z) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
  have ncl := wire_near O (clCodec_ok h f).inj (g := c.g) (logN := c.logN) y.cl.1 y.cl.2.1
    (fun _ => rfl) (fun _ _ => used_cl h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fcl : ((c.tail C.hashes).iop.comap (·, key)).Fit
      fun i m => ((C.clCodec c).msg i m).isSome :=
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ y.cl.2.2.1),
      show c.μ + 3 ≤ _ by have := y.cl.2.2.2; omega, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r⟩
  letI : DecidableEq (Nizk.Q _ _ _ _) := (c.sys C.hashes).decQ
  exact fun E => same_two ncl fcl _ _ _ E

theorem onStrings_lazy {α} (O) {d : (C.suite (proofs C.hashes c k)).M (α × _)}
    (hd : Near.Sm (Z := C.seeded c k) (fun q => lazyFn O (bridge h (proofBytes h f)) (.inr q))
      (fun q => fullFn (bridge h (proofBytes h f)) O (.inr q)) d) :
    (onStrings (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f))) d).eval O =
      (onStrings (bridge h (proofBytes h f)) (bridge h (proofBytes h f)).lower d).eval O := by
  simp only [onStrings, Comp.eval_bind]
  rw [(SameLaw.liftR (Near.lift hd)).subst (eval_lazyRead O _) (eval_lower _ O)]

theorem one_start_lazy (O fg fg' ck t xs) :
    ((one W Good (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f)))
      (twoCode ok C.hashes) fg).start ck t xs).eval O =
    ((one W Good (bridge h (proofBytes h f)) (bridge h (proofBytes h f)).lower
      (twoCode ok C.hashes) fg').start ck t xs).eval O := by
  have n := (lazy_agree h f s y O).near
  simp only [one]; split
  swap; · rfl
  rw [eval_map, eval_map, onStrings_lazy h f s y O]
  refine (n.hsh _).bind fun r => ?_
  split
  swap; · exact .pure _
  refine (SameLaw.forFin fun _ => (n.hsh _).map _).bind fun x => ?_
  split_ifs
  · exact .pure _
  exact Near.liftCl (SameP.retryN ((SameP.coin _).bind fun _ =>
    (same_simAttempt (S := C.suite (proofs C.hashes c k)) (same_twoCode ok h f s y O) _ _ _ _).map _) _ [])

end Sylvanite.Final.Uc
