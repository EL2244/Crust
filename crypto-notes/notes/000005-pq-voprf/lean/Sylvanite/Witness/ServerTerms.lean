import Sylvanite.Witness.TimedZero
import Sylvanite.Witness.ClientPerm
import Sylvanite.Solution.Rom
import Sylvanite.Solution.Traces
import Sylvanite.Solution.Keccak
import Sylvanite.Solution.Time
/-!
The bounds on forgery in the claims omu, traced, perm and time are not empty: their premises on the code can be met, the terms for
Module-LWE and the PRF are zero for every adversary that names no pair, and the games of the code can be won.
-/
open ENNReal Function
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Terms
open Final Final.Model Final.Scheme Suite Seeding Bridge Timed Impl Impl.Code Claim
open Sylvanite.Comp hiding pure

/-- The adversary names no pair. -/
abbrev Silent {Q R} (A : Comp Q R Forgery) := Always (·.2.2 = []) A

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) [Nonempty (Fin (C.suite N).P.m)]

theorem any {Q R α} (c : Comp Q R α) : Always (fun _ => True) c := .of_forall (fun _ => trivial) c
theorem fst {Q Q' R R' σ α} {p : α → Prop} {c : Comp Q R α} (hc : Always p c) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    Always p (Prod.fst <$> c.sim h s) := (always_fst hc h s).map fun _ e => e

theorem mono {Q R α} {p p' : α → Prop} {c : Comp Q R α} (h : Always p c) (e : ∀ a, p a → p' a) : Always p' c := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b m => ih b (h b m)

theorem base_zero (e : (C.suite N).η = Consts.cbdElt P) {G : OneAdv (Rom.via D.β.lower) ℕ} (h : ∀ k, Always (·.2 = []) (G k)) :
    assumed (against (setup₀ D) (D.base G)) = 0 := by
  rw [assumed_eq e, hard_eq_zero _ fun k L => ?_]
  have : Always (fun f => ∀ g, ¬ (C.suite N).OneMore g f) (D.base G k.pk k.π) := by
    refine (any _).bind fun t _ => fst (fst (Always.subst ((any _).bind fun ck _ => (always_fst (h _) _ _).map ?_) _) _ _) _ _
    intro o a g m
    have l := m.1
    unfold parseFg at l; split at l
    · rename_i x
      have b := congrArg (·.2.length) x.choose_spec
      generalize x.choose = y at b l
      simp only [a, List.map_nil, List.length_nil, List.length_map] at b
      exact absurd (Eq.trans (α := ℕ) b l) (Nat.succ_ne_zero _).symm
    · simp at l
  exact mono (always_fst this _ _) fun _ a => a _

theorem guess_silent {Q R Leak} (S : Scheme Q R Leak) {M : Model Q R} (u) [NeZero u] {A : M.Adv Srv (Srv.Ans Leak) Forgery}
    (h : Silent A) (k) : Always (·.2 = []) (S.guess u A k) :=
  (any _).bind fun _ _ => (always_fst h _ _).map fun _ e => e

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem own_silent {G RG} {A : Rom.Adv G RG Forgery} (h : Silent A) : Silent (typedAdv D.β.lower (ownSpare A)) :=
  (fst h _ _).subst _
end

variable (s : SuiteId)

/-- The code builds its context, and the sponge has traces of the form required. -/
theorem premises : (∃ cx, s.row.Loads cx) ∧ Nonempty Leak.Dict ∧ Nonempty (∀ O, Hashing O) :=
  ⟨(Aeneas.Std.WP.spec_imp_exists s.new).imp fun _ h => h.1, ⟨.sponge⟩, ⟨Hashing.oracle⟩⟩

/-- The reductions of omu and of perm, for any number of keys. -/
theorem omu_zero (u) {A} (h : Silent A) : assumed (against s.row.setup (s.row.forger.omu u A)) = 0 :=
  base_zero s.D s.serverCores.eta (guess_silent _ _ (own_silent s.D (h.subst _)))
theorem perm_zero (u l) {A} (h : Silent A) : assumed (against s.row.setup (s.row.forger.omu u (viaSim l A))) = 0 :=
  omu_zero s u (fst h _ _)

/-- Those of traced, for any program that completes the leakage. -/
theorem traced_zero {L} (E : View → Comp Final.Bytes (RB Final.Bytes Block) (Sylvanite.Leak.Shown → L)) (u) {A} (h : Silent A) :
    assumed (against s.row.setup ((s.D.redL.own.told s.D.specL E).omu u A)) = 0 := by
  refine base_zero s.D s.serverCores.eta fun k => ?_
  unfold Leak.redKey Leak.told
  split
  · exact (any _).bind fun _ _ => (any _).bind fun _ _ => fst (guess_silent _ _ (own_silent s.D (fst h _ _)) _) _ _
  · exact rfl

/-- With these terms zero, the bounds for one key and 2^100 hash calls. -/
theorem server_small {Z : Suite} [Nonempty (Fin Z.P.m)] {C : Z.Setup} (z : assumed C = 0) (k : Numbers) (hk : k = s.row.plain ∨ k = s.row.traced) :
    k.server C 1 (2 ^ 100) + slack (2 ^ 100 + 2 ^ 22) ≤ 1 / 2 ^ 97 := by
  have hK : k.K ≤ 16 := by rcases hk with rfl | rfl <;> exact Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide)
  rw [Numbers.server, z, slack]
  grw [hK]
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one, toReal_zero]
  set_option exponentiation.threshold 600 in norm_num

/-- An adversary that makes a key, hashes, sends a request and tests an answer meets the premises of `Sharp.omu`, and the bound of the
claim time is small for it. -/
theorem time_small : let A := Timed.relay (L := Option Bool) ((0, [], []) : Forgery); let n : Count := ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    let x : Cost.Extra := ⟨1, 100, 0⟩
    (AtServers A { n with check := x.tests } ∧ Cost.Checks A x 200 ∧
      Cost.Wide A Cost.srvNums Cost.srvStrs Cost.forged (1 - ·.wCheck) n 5 300 ∧
      Cost.strings n + (32 + s.row.rates.weight) * x.tests ≤ 2 ^ 44) ∧
    ∀ cx, sylvanite_core.api.context s.row.rust.id = .ok (some cx) →
      let M : Cost.Machines s.row.Z _ := (Cost.machines s.row.rust.id cx s.conf).seeing noAttempt
      Cost.server M s.row.plain (M.omu · A) n.key (2 ^ 44) ≤ 1 / 2 ^ 150 := by
  intro A n x
  have a : AtServers A { n with check := x.tests } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => ?_); exact .pure ..
  have z : Cost.Checks A x 200 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => ?_
      exact .pure ..
    · iterate 4 refine step (by first | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_
      refine step ?_ fun _ => .pure ..
      simp [x, Srv.wCheck, Cost.srvStrs, Cost.size]
    · iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => ?_
      exact .pure ..
    · unfold A Timed.relay
      refine pay 1 ?_ fun _ => ?_; rotate_left
      refine pay 0 (by exact le_rfl) fun _ => ?_
      refine pay 0 (by exact le_rfl) fun _ => ?_
      refine pay 103 ?_ fun _ => ?_; rotate_left
      refine pay 0 ?_ fun _ => ?_; rotate_left
      all_goals simp [Cost.srvStrs, Cost.size, Cost.forged, Comp.Bound, Srv.wCheck]
      all_goals omega
  have w : Cost.Wide A Cost.srvNums Cost.srvStrs Cost.forged (1 - ·.wCheck) n 5 300 := by
    refine ⟨⟨?_, (relay_writes _ 300 (by simp [Cost.forged, Cost.size])).mono (by omega) fun _ => id⟩, ?_, by norm_num [n]⟩
    all_goals (iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_); exact .pure ..
  refine ⟨⟨a, z, w, by cases s <;> decide⟩, fun cx e => ?_⟩
  intro M
  obtain ⟨cx', e', -⟩ := Aeneas.Std.WP.spec_imp_exists s.new
  obtain rfl : cx' = cx := by
    have found : sylvanite_core.suites.suite s.rust.id = .ok (some s.rust) := by
      cases s
      · rw [show sylvanite_core.suites.P192T.id = 2#u8 by unfold sylvanite_core.suites.P192T; rfl]; unfold sylvanite_core.suites.suite; rfl
      · rw [show sylvanite_core.suites.V192.id = 3#u8 by unfold sylvanite_core.suites.V192; rfl]; unfold sylvanite_core.suites.suite; rfl
      · rw [show sylvanite_core.suites.V192T.id = 4#u8 by unfold sylvanite_core.suites.V192T; rfl]; unfold sylvanite_core.suites.suite; rfl
      · rw [show sylvanite_core.suites.B192.id = 5#u8 by unfold sylvanite_core.suites.B192; rfl]; unfold sylvanite_core.suites.suite; rfl
    simpa using (Chain.context_of found e').symm.trans e
  have c : s.conf = Cost.confOf s.gauss s.gaussBits := by cases s <;> rfl
  have h : M.solves (M.omu 0 A) = 0 := by
    simp only [M, c]
    exact s.solves_zero e' (a.seeing (Srv.relabel noAttempt))
      ⟨z.tests.seeing _, z.bytes.seeing _, z.spare.seeing _, Cost.bound_seeing _ z.calls⟩ (w.seeing _) (by decide) rfl rfl rfl
      (by
        have : A.Bound (Sum.elim (fun _ => 0) fun _ => 0) 0 (·.2 = ([], [])) := by
          iterate 5 refine ⟨le_rfl, fun _ => ?_⟩
          exact rfl
        convert Cost.bound_seeing (Srv.relabel noAttempt) this using 1
        funext q; cases q <;> rfl) 0
  have hK : (s.K : ℝ≥0∞) ≤ 16 := Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide)
  simp only [Cost.server, n, Finset.sum_range_one, h]
  grw [hK]
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one, toReal_zero]
  set_option exponentiation.threshold 600 in norm_num

/-! ### The fields on servers, one by one -/

/-- How a model counts an adversary, turns it into one with a random oracle, and what that loses after `N` calls of its primitive. -/
structure Frame (M : Model Final.Bytes (RB Final.Bytes Block)) where
  fits : ∀ {G RG α}, M.Adv G RG α → (G → List Srv) → (G → List (Cli Unit)) → Count → ℕ → Prop
  up : ∀ {G RG α}, M.Adv G RG α → Rom.Adv G RG α
  loss : ℕ → ℝ≥0∞

noncomputable abbrev Frame.rom : Frame Rom := ⟨fun A s c n _ => Within A s c n, fun A => A, fun _ => 0⟩
noncomputable abbrev Frame.perm (l : ℕ) : Frame Rpm := ⟨WithinP l, viaSim l, slack⟩

section
variable {M L} {Z : Suite} [Nonempty (Fin Z.P.m)] (F : Frame M) (c : ℕ) (Γ : Play M L) (C : Z.Setup) (k : Numbers) (red : Forgers Z L)
  (S : Scheme Final.Bytes (RB Final.Bytes Block) L)

def Omu : Prop := ∀ A n N T, F.fits A ([·]) (fun _ => []) n N → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
  (n.told c).work ≤ T → Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key (F.up A))) n.key T + F.loss (N + 2 ^ 22) ∧
    Uses C (red.omu n.key (F.up A)) T n.eval n.check
def OmuAll : Prop := ∀ A n N T, F.fits A ([·]) (fun _ => []) n N → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
  Γ.servers (S.omu A) ≤ k.server (against C (red.omuAll n.key (F.up A))) n.key T + k.client n.session T + F.loss (N + 2 ^ 22) ∧
    Uses C (red.omuAll n.key (F.up A)) T n.eval (n.told c).hash
def Poprf (Y : Simulator M Rom L) : Prop := ∀ A n N T, F.fits A ([·]) (fun _ => []) n N → 0 < n.key →
  (n.told c).work + 6 * (n.told c).hash ≤ T →
  gap (Γ.servers A) (S.ideal Y A true) ≤ k.server (against C (red.prf n.key (F.up A))) n.key T + k.client n.session T + F.loss N ∧
    Uses C (red.prf n.key (F.up A)) T n.eval (n.told c).hash
def Password : Prop := ∀ g p A n N T, F.fits A Pw.srvCalls Pw.cliCalls n N → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
  Γ.pw g p A ≤ p + k.server (against C (red.pw n.key g p (F.up A))) n.key T + k.client n.session T + k.client n.start T + F.loss N ∧
    Uses C (red.pw n.key g p (F.up A)) T n.eval (n.told c).hash

variable {c C k red S}

/-- These are the fields of the claims with traces. -/
theorem of_secureAt {Γ : Play Rom L} {X La Y} (h : SecureAt c Γ S X La Y C k red) :
    Omu .rom c Γ C k red S ∧ OmuAll .rom c Γ C k red S ∧ Poprf .rom c Γ C k red S Y ∧ Password .rom c Γ C k red := by
  simp only [Omu, OmuAll, Poprf, Password, add_zero]
  exact ⟨fun A n _ => h.omu A n, fun A n _ => h.omuAll A n, fun A n _ => h.poprf A n, fun g p A n _ => h.password g p A n⟩

/-- And of those over a permutation; `Flaw.secureP_at` gives the form without traces at `c = 0`. -/
theorem of_securePAt {l} {Γ : Play Rpm L} {X La Y} (h : SecurePAt c l Γ S X La Y C k red) : let F := Frame.perm l
    Omu F c Γ C k red S ∧ OmuAll F c Γ C k red S ∧ Poprf F c Γ C k red S ((Shake.sponge.emul l).simulator Y) ∧
    Password F c Γ C k red := ⟨h.omu, h.omuAll, h.poprf, h.password⟩
end

/-- The forgers of the claims without traces. -/
noncomputable abbrev plainForgers : Forgers s.row.Z (Option Bool) :=
  ⟨s.row.forger.omu, fun u A => s.row.forger.prf u (s.row.spec.omu A), s.row.forger.prf, s.row.forger.pw⟩

/-- The bound on forgery is small for a forger that does nothing, with traces, over a permutation and with both. So a game that is
always won does not meet it. -/
theorem bite_traced {L} (E) (Γ : Play Rom L) (S) (h : Omu .rom (2 ^ 20) Γ s.row.setup s.row.traced (s.D.redL.own.told s.D.specL E) S) :
    Γ.servers (S.omu (pure (0, [], []))) ≤ 1 / 2 ^ 97 :=
  (h _ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 (2 ^ 100) (by constructor <;> exact .pure ..) one_pos rfl rfl rfl (by decide)).1.trans
    ((add_le_add le_rfl zero_le).trans (server_small s (traced_zero s E 1 (by exact rfl)) _ (.inr rfl)))

theorem bite_perm (l) (Γ : Play Rpm (Option Bool)) (S) (h : Omu (.perm l) 0 Γ s.row.setup s.row.plain (plainForgers s) S) :
    Γ.servers (S.omu (pure (0, [], []))) ≤ 1 / 2 ^ 97 :=
  (h _ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (2 ^ 100) (2 ^ 100)
    ⟨by constructor <;> exact .pure .., .pure .., .pure ..⟩ one_pos rfl rfl rfl (by decide)).1.trans
    (server_small s (perm_zero s 1 l (A := pure (0, [], [])) (by exact rfl)) _ (.inl rfl))

theorem bite_permT {L} (E l) (Γ : Play Rpm L) (S)
    (h : Omu (.perm l) (2 ^ 20) Γ s.row.setup s.row.traced (s.D.redL.own.told s.D.specL E) S) :
    Γ.servers (S.omu (pure (0, [], []))) ≤ 1 / 2 ^ 97 :=
  (h _ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (2 ^ 100) (2 ^ 100)
    ⟨by constructor <;> exact .pure .., .pure .., .pure ..⟩ one_pos rfl rfl rfl (by decide)).1.trans
    (server_small s (traced_zero s E 1 (by exact rfl)) _ (.inr rfl))

/-- The statements in time give a small bound for the adversary of `time_small`. -/
theorem bite_time (Γ : Play Rom (Option Bool)) (h : s.D.Sharp s.row.rates s.row.rust.id s.conf noAttempt Γ s.row.plain) :
    Γ.servers (s.row.spec.omu (Cost.untimed (Timed.relay (0, [], [])))) ≤ 1 / 2 ^ 150 :=
  have ⟨⟨a, z, w, t⟩, b⟩ := time_small s
  h.elim fun cx ⟨e, h⟩ => (h.omu _ _ _ _ _ _ _ a z w one_pos (by decide) rfl rfl rfl t).1.trans (b cx e)

/-- An adversary that makes a key, calls the permutation both ways, hashes and sends a request meets the premises over a permutation. -/
theorem perm_premises {L l} (hl : 2 ≤ l) : AtServersP (RG' := Srv.Ans L) l
    (.query (.inr (.key (some (0, [])))) fun _ => .query (.inl (.inl (.fwd (fun _ => 0, fun _ => 0)))) fun y =>
      .query (.inl (.inl (.inv y))) fun _ => .query (.inl (.inr [])) fun _ => .query (.inr (.eval 0 [] [])) fun _ => .pure ())
    ⟨3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ (2 ^ 58 + 3) := by
  have p : (Shake.pad []).length = 1 := by decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 11 (iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _ | exact (by decide : 1 ≤ 3 - 0 - 1) | decide) fun _ => ?_); exact .pure ..
  all_goals
    iterate 5 refine step (by dsimp only [Sum.elim, Sponge.calls, Sponge.long]; simp [Srv.keccaks, Srv.long, Shake.sponge, p] <;> omega) fun _ => ?_
    exact .pure ..

/-- The game of the code can be won: a forger without a bound on its time computes the function of the key. -/
theorem code_won (twice h) : 1 - 1 / 2 ^ 70 ≤ (s.row.game twice h).servers (s.row.spec.omu (Omu.solver s.row.spec Rom [] [])) := by
  rw [show s.row.game twice h = _ from apiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) twice h]
  refine (s.solver_won (t := []) (x := []) ⟨by simp, fun _ => rfl, rfl, by simp⟩).trans_eq
    (Eq.trans (congrArg _ ?_) (s.D.spec.omuAdv_mapLeak noAttempt _).symm)
  simp only [Omu.solver, seeing, subst_bind, call, subst_ask, bind_map_left]
  refine congrArg₂ _ rfl (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | ⟨pk, r⟩; · rfl
  simp only [Srv.relabel, subst_bind, alone, Model.hon, subst_subst]; rfl

/-- In the games with traces and over a permutation, an adversary at the servers that answers `true` at once does so with probability one. -/
theorem total [Leak.Dict] {cx} (e : s.row.Loads cx) (m o twice) :
    (tracedPlay s.D cx m).servers (pure true) = 1 ∧ (permPlay s.D s.rust.id twice).servers (pure true) = 1 ∧
      (tracedPermPlay s.D cx.s.id o).servers (pure true) = 1 := by
  have one : ∀ {Q R L} (M : Model Q R) (S : Scheme Q R L), S.real (M := M) (pure true) true = 1 := fun M S => by
    show (M.init.bind fun x => (PMF.pure (true, x)).map Prod.fst) true = 1
    simp [PMF.pure_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [tracedPlay, playMean_eq ((s.apiTraced e).1 m)]; exact one ..
  all_goals
    show Ex _ (fun π => Scheme.real _ (pure true) true) = 1
    simp only [one, ex_const]

end Sylvanite.Witness.Terms
