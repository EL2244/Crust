import Sylvanite.Witness.ServerTerms
import Sylvanite.Witness.ServerRefuted
import Sylvanite.Witness.TimedPerm
/-!
The bounds on POPRF, on forgery with all calls and on passwords are each small for the idle adversary, with traces, over a
permutation and with both. The bound on forgery in time over a permutation is small for an adversary that calls the permutation.
`Uses` bounds what it names.
-/
open ENNReal Function
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Terms
open Final Final.Model Final.Scheme Suite Seeding Bridge Timed Impl Impl.Code Claim
open Sylvanite.Comp hiding pure
variable (s : SuiteId)

open sylvanite_core Aeneas.Std in
theorem found : suites.suite s.rust.id = .ok (some s.rust) := by
  cases s
  · rw [show suites.P192T.id = 2#u8 by unfold suites.P192T; rfl]; unfold suites.suite; rfl
  · rw [show suites.V192.id = 3#u8 by unfold suites.V192; rfl]; unfold suites.suite; rfl
  · rw [show suites.V192T.id = 4#u8 by unfold suites.V192T; rfl]; unfold suites.suite; rfl
  · rw [show suites.B192.id = 5#u8 by unfold suites.B192; rfl]; unfold suites.suite; rfl

theorem redL_zero {F} (h : Silent F) : assumed (against s.row.setup (manyKeys s.D.β.lower (typed s.D.W (Leak.parties (shows _ s.cl s.key) s.D.W) s.D.Good)
    (fun A => s.D.base (Leak.redKey (shows _ s.cl s.key) s.D.W (Leak.keptShown s.C s.cl s.key) A)) 1 F)) = 0 := by
  refine base_zero s.D s.serverCores.eta fun k => ?_
  unfold Leak.redKey Leak.told
  split
  · exact (any _).bind fun _ _ => (any _).bind fun _ _ => fst (guess_silent _ _ h _) _ _
  · exact rfl

theorem all_small {Z : Suite} [Nonempty (Fin Z.P.m)] {C : Z.Setup} (z : assumed C = 0) (k : Numbers) (hk : k = s.row.plain ∨ k = s.row.traced) :
    k.server C 1 (2 ^ 100) + k.client 0 (2 ^ 100) + k.client 0 (2 ^ 100) + slack (2 ^ 100 + 2 ^ 22) ≤ 1 / 2 ^ 96 := by
  have c : k.client 0 (2 ^ 100) + k.client 0 (2 ^ 100) ≤ 1 / 2 ^ 97 := by
    simp only [Numbers.client, Nat.cast_zero, ENNReal.zero_div, zero_add]
    rw [← toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
    set_option exponentiation.threshold 600 in norm_num
  calc _ = k.server C 1 (2 ^ 100) + slack (2 ^ 100 + 2 ^ 22) + (k.client 0 (2 ^ 100) + k.client 0 (2 ^ 100)) := by ring
    _ ≤ 1 / 2 ^ 97 + 1 / 2 ^ 97 := add_le_add (server_small s z k hk) c
    _ = _ := by
      rw [← toReal_eq_toReal_iff' (by finiteness) (by finiteness), toReal_add (by finiteness) (by finiteness)]; simp; norm_num

abbrev one : Count := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem idle_omu {Q R L} {M : Model Q R} (S : Scheme Q R L) : S.omu (M := M) (pure (0, [], [])) = pure false :=
  if_neg fun m => by simpa using m.2.1

section
variable {M L} (F : Frame M) (Γ : Play M L) (S) (Y : Simulator M Rom L)

/-- Each of the three fields, taken alone, bounds the idle adversary by 2^-96. -/
def Bites (c : ℕ) (k : Numbers) (red : Forgers s.row.Z L) : Prop :=
  (Poprf F c Γ s.row.setup k red S Y → gap (Γ.servers (pure true)) (S.ideal Y (pure true) true) ≤ 1 / 2 ^ 96) ∧
  (OmuAll F c Γ s.row.setup k red S → Γ.servers (S.omu (pure (0, [], []))) ≤ 1 / 2 ^ 96) ∧
  (Password F c Γ s.row.setup k red → Γ.pw 0 0 (pure []) ≤ 1 / 2 ^ 96)

variable {F} in
theorem bites {c k red} (hk : k = s.row.plain ∨ k = s.row.traced)
    (fits : ∀ (G : Type) (RG : G → Type) α (a : α) u v, F.fits (RG := RG) (pure a) u v one (2 ^ 100))
    (loss : ∀ N ≤ 2 ^ 100 + 2 ^ 22, F.loss N ≤ slack (2 ^ 100 + 2 ^ 22))
    (z₁ : assumed (against s.row.setup (red.prf 1 (F.up (pure true)))) = 0)
    (z₂ : assumed (against s.row.setup (red.omuAll 1 (F.up (pure (0, [], []))))) = 0)
    (z₃ : assumed (against s.row.setup (red.pw 1 0 0 (F.up (pure [])))) = 0) : Bites s F Γ S Y c k red := by
  have w : (one.told c).work + 6 * (one.told c).hash ≤ 2 ^ 100 := by simp only [Count.told, Count.work]; omega
  refine ⟨fun h => (h _ one _ _ (fits ..) one_pos w).1.trans ((add_le_add le_self_add (loss _ (by omega))).trans (all_small s z₁ k hk)),
    fun h => (h _ one _ _ (fits ..) one_pos w).1.trans ((add_le_add le_self_add (loss _ le_rfl)).trans (all_small s z₂ k hk)),
    fun h => (h 0 0 _ one _ _ (fits ..) one_pos w).1.trans ?_⟩
  rw [zero_add]
  exact (add_le_add le_rfl (loss _ (by omega))).trans (all_small s z₃ k hk)
end

theorem bite_traced_all {L} (E) (Γ : Play Rom L) (S Y) : Bites s .rom Γ S Y (2 ^ 20) s.row.traced (s.D.redL.own.told s.D.specL E) := by
  have z := fun {α} (A) (p : Pays _ _ (fun _ => True) _ _ A) => redL_zero s (Pays.forger (α := α) _ (Leak.lastT (shows _ s.cl s.key) s.D.W s.D.Good)
    (Leak.clientSim _ s.D.W s.D.Good) (Leak.echo _ s.D.W s.D.Good) p)
  refine bites s Γ S Y (.inr rfl) (fun _ _ _ _ _ _ => by constructor <;> exact .pure ..) (fun _ _ => zero_le)
    (z _ ?_) (z _ ?_) (z _ (by exact trivial))
  · exact trivial
  · erw [idle_omu]; exact trivial

theorem bite_perm_all (l) (Γ : Play Rpm (Option Bool)) (S Y) : Bites s (.perm l) Γ S Y 0 s.row.plain (plainForgers s) := by
  refine bites s Γ S Y (.inl rfl) (fun _ _ _ _ _ _ => ⟨by constructor <;> exact .pure .., .pure .., .pure ..⟩)
    (fun _ _ => by show slack _ ≤ _; unfold slack; gcongr) (s.prfZero (A := pure true) trivial) ?_
    (quiet_pw_zero s.D s.codec_ok.tag s.serverCores.eta (A := pure []) (g := 0) (p := 0) (.pure ..))
  show assumed (against _ (s.row.forger.prf 1 (s.row.spec.omu (pure (0, [], []))))) = 0
  rw [idle_omu]
  exact s.prfZero (A := pure false) trivial

theorem bite_permT_all {L} (E l) (Γ : Play Rpm L) (S Y) :
    Bites s (.perm l) Γ S Y (2 ^ 20) s.row.traced (s.D.redL.own.told s.D.specL E) := by
  have z := fun {α} (A) (p : Pays _ _ (fun _ => True) _ _ A) => redL_zero s (Pays.forger (α := α) _ (Leak.lastT (shows _ s.cl s.key) s.D.W s.D.Good)
    (Leak.clientSim _ s.D.W s.D.Good) (Leak.echo _ s.D.W s.D.Good) p)
  refine bites s Γ S Y (.inr rfl) (fun _ _ _ _ _ _ => ⟨by constructor <;> exact .pure .., .pure .., .pure ..⟩)
    (fun _ _ => by show slack _ ≤ _; unfold slack; gcongr) (z _ ?_) (z _ ?_) (z _ (by exact trivial))
  · exact trivial
  · erw [idle_omu]; exact trivial

theorem bound_fst {Q Q' R R' σ α} {p : α → Prop} {w : Q → ℕ} {c : Comp Q R α} {n} (hc : c.Bound w n p)
    (h : ∀ q, σ → Comp Q' R' (R q × σ)) (t) : (Prod.fst <$> c.sim h t).Bound (fun _ => 0) 0 p := by
  have any : ∀ {β γ} {P : γ → Prop} (d : Comp Q' R' β) {k : β → Comp Q' R' γ}, (∀ b, (k b).Bound (fun _ => 0) 0 P) →
      (d >>= k).Bound (fun _ => 0) 0 P := fun d _ hk => by
    induction d with
    | pure a => exact hk a
    | query q f ih => exact ⟨le_rfl, ih⟩
    | sample p f ih => exact ih
  induction c generalizing n t with
  | pure a => exact hc
  | query q k ih => rw [sim_query, map_bind]; exact any _ fun o => ih _ (hc.2 _) _
  | sample p k ih => exact fun b => ih b (hc b) _

/-- The premises of forgery in time over a permutation are met by an adversary that calls the permutation, and the bound is small for it. -/
theorem bite_timeP (d : Aeneas.Std.Usize) (hd : 136 * d.val < 2 ^ 30) (x) (Γ : Play Rpm (Option Bool))
    (h : Data.SharpP s.row.rates.long d s.D s.row.rust.id s.conf noAttempt Γ s.row.plain) :
    Γ.servers (s.row.spec.omu (Cost.silent (turner x (0, [], [])))) ≤ 1 / 2 ^ 150 := by
  obtain ⟨cx, e, h⟩ := h
  obtain ⟨a, z, w⟩ := turner_hyps (L := Option Bool) d.val x ((0, [], []) : Forgery)
  have o : (turner (L := Option Bool) x ((0, [], []) : Forgery)).Bound (fun _ => 0) 0 (· = (0, [], [])) :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => rfl⟩⟩⟩⟩
  have o' := bound_fst o (Cost.Sim.emul d).onAdv (Cost.Sim.emul d).init
  have none : ∀ v : Srv → ℕ, v (.key none) = 0 → v (.eval 0 [] [1]) = 0 → Calls (turner (L := Option Bool) x ((0, [], []) : Forgery)) v 0 :=
    fun v a b => step a.le fun _ => step (Nat.zero_le _) fun _ => step (Nat.zero_le _) fun _ =>
      step (b.le.trans (Nat.zero_le _)) fun _ => .pure ..
  have ck : Cost.Checks (Cost.coded d (turner (L := Option Bool) x ((0, [], []) : Forgery))) ⟨0, 0, 0⟩ 10 :=
    ⟨Emul.calls _ (none _ rfl rfl), Emul.calls _ (none _ rfl (Nat.zero_mul _)), Emul.calls _ (none _ rfl rfl),
      (Chain.bound_and (Bound.of_cost (Emul.calls _ (z.calls.mono_weight fun q =>
        (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (one_mul _).le))) o').mono le_rfl (by rintro _ ⟨-, rfl⟩; decide)⟩
  have w' : Cost.WideP (turner (L := Option Bool) x ((0, [], []) : Forgery)) Cost.srvNums Cost.srvStrs Cost.forged (1 - ·.wCheck)
      ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ 5 10 :=
    ⟨⟨w.effort.ticks, (Chain.bound_and w.effort.writes o).mono le_rfl (by rintro _ ⟨-, rfl⟩; simp [Cost.forged, Cost.size])⟩,
      w.calls, w.requests⟩
  refine (h.omu _ _ ⟨0, 0, 0⟩ _ (2 ^ 44) _ _ _ a ck w' one_pos (by decide) rfl rfl rfl (by cases s <;> decide)).1.trans ?_
  obtain ⟨cx', e', -⟩ := Aeneas.Std.WP.spec_imp_exists s.new
  obtain rfl : cx' = cx := by simpa using (Chain.context_of (found s) e').symm.trans e
  have c : s.conf = Cost.confOf s.gauss s.gaussBits := by cases s <;> rfl
  have k := s.solves_zero e' (x := ⟨0, 0, 0⟩) ((Cost.within_of (d := d) a.toWithin).seeing (Srv.relabel noAttempt))
    ⟨ck.tests.seeing _, ck.bytes.seeing _, ck.spare.seeing _, Cost.bound_seeing _ ck.calls⟩
    ((w'.adv hd (Cost.hashes_of a.toWithin)).seeing _) (by decide) rfl rfl rfl (by
      have : (Cost.coded d (turner (L := Option Bool) x ((0, [], []) : Forgery))).Bound (Sum.elim (fun _ => 0) fun _ => 0) 0
          (·.2 = ([], [])) := by
        convert o'.mono le_rfl (fun _ e => congrArg Prod.snd e) using 1
        · funext q; cases q <;> rfl
        · rfl
      convert Cost.bound_seeing (Srv.relabel noAttempt) this using 1
      funext q; cases q <;> rfl) 0
  have hK : (s.K : ℝ≥0∞) ≤ 16 := Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide)
  simp only [Cost.server, Finset.sum_range_one, c, slack]
  erw [k]
  grw [hK]
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one, toReal_zero]
  set_option exponentiation.threshold 600 in norm_num

/-- `Uses` bounds the forger's tests and the queries to the PRF. -/
theorem uses_bites {Z : Suite} [Nonempty (Fin Z.P.m)] (C : Z.Setup) (pk : PubKey Z.H) (π : Z.pk.Proof) (t x y) (F T e v) :
    ¬ Uses C (fun _ _ => .query (.check t x y) fun _ => .pure (t, [])) T e 0 ∧
      (Uses C F T e v → (against C F).redPrf.QBound ((2 * Z.P.nMain + Z.P.nChk) * e + v + 1)) := by
  refine ⟨fun h => ?_, And.right⟩
  exact absurd (h.1 pk π).2.2.of_query.1 (by simp [OQ.wV])

end Sylvanite.Witness.Terms
