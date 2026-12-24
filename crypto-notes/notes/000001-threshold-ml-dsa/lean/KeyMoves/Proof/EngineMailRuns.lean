import KeyMoves.Proof.EngineMailBare
import MoulinTables.Proof.Engine.Whole

/-! # One working key: from messages to the functionality -/
noncomputable section
namespace KeyMoves.OnEngine
namespace Mail
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinTables MoulinTables.Wire MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Swap MoulinTables.Run.Local
open MoulinCores.Run (Enters.bare Enters.passing Enters.ideal_law Enters.passing_law)
open MoulinCores.Run.Swap (lift aside_serve serve_quiet serve_forM calls_aside calls_forM)
attribute [local instance] exactDraws
variable (tm : Team) (Q : ℕ) (up : Bool) {α : Type}

theorem play_passing' (key g) (P : tm.F.RunPlayer tm.C tm.C' α) (φ) :
    (tm.play Q key g (barePorts tm.F tm.C tm.C') up P φ).via (Enters.passing id) = tm.play Q key g (tm.F.runPorts tm.C tm.C') up P φ := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> Enters.passing (G := tm.G) id c) (barePorts tm.F tm.C tm.C') (tm.F.runPorts tm.C tm.C') :=
    ⟨fun _ _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call ..⟩
  have := play_serve' tm Q up (b := fun c (s : Unit) => (·, s) <$> Enters.passing (G := tm.G) id c) (E := barePorts tm.F tm.C tm.C')
    (E' := tm.F.runPorts tm.C tm.C') (u := fun c s => (·, s) <$> call c) key g () (fun _ s => s) (fun _ _ _ => True) () (fun _ => ⟨rfl, trivial⟩) ?_ P φ
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro υ c h s _
  refine ⟨?_, Local.leaves_true _⟩
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z
  · simp only [hostBy, serve_map, serve_hashed, Functor.map_map]
  · exact turn_hash Q (E := barePorts tm.F tm.C tm.C') (E' := tm.F.runPorts tm.C tm.C') key υ h s z
  · exact host_key tm Q up key υ h s W a b
  · simp only [hostBy, turnBy]; split <;> rfl
  · rfl
  · exact turn_draw Q key υ h s W j
  · simp only [hostBy, turnBy]; split <;> rfl
  · exact turn_collect Q key υ h s W j n
  · exact turn_commit Q (E := barePorts tm.F tm.C tm.C') (E' := tm.F.runPorts tm.C tm.C') key υ h s j a
  · rfl
  · exact turn_late Q (E := barePorts tm.F tm.C tm.C') (E' := tm.F.runPorts tm.C tm.C') key υ h s x
  · cases z <;> rfl
theorem ideal_eq' (key g) (P : tm.F.MailPlayer tm.C tm.C' α) (φ) :
    (Setting.ideal tm.X.profile matching).law (tm.play Q key g (tm.F.mailPorts tm.C tm.C') up P φ) True = tm.onRuns Q key g up (through tm.X P) φ := by
  have : Subsingleton (tm.G.Read → tm.G.Entry) := inferInstanceAs (Subsingleton (Unit → Unit))
  rw [Team.onRuns, Enters.ideal_law _ _ id, play_bare', ← play_passing', Enters.passing_law]

section Counts
variable {Y Z β : Type} {A : Y → Type} {B : Z → Type} {o : Y → Bool}
theorem calls_play' (E : Ports tm.F tm.C tm.C' Y A Z β B) {c : Bytes ⊕ tm.F.Turn tm.C tm.C' Z → Bool} (store : ∀ i v y, (E.store i v y).Calls o 0)
    (fix : ∀ k, (E.fix k).Calls o 0) (result : ∀ j n, (E.result j n).Calls o 0) (draw : ∀ j, (E.draw j).Calls o (c (.inr (.draw j))).toNat)
    (start : ∀ j x, (E.start j x).Calls o (c (.inr (.start j x))).toNat) (pass : ∀ z, (E.pass z).Calls o (c (.inr (.engine z))).toNat)
    (key g) {P : tm.F.Player tm.C tm.C' Z β B α} {n} (h : P.Calls c n) (φ) : (tm.play Q key g E up P φ).Calls o n := by
  rw [play_eq']
  have one (υ) : ∀ x s, (hostBy tm Q up E key υ x s).Calls (inCode o) (1 * (c x).toNat) := by
    rintro (z | x) s
    · exact calls_hosting Q E store fix result draw start pass key υ (.inl z) s
    · cases x
      case key a b =>
        refine calls_hosting Q (if up then tm.raise E (tm.upper b) else E) ?_ ?_ ?_ ?_ ?_ ?_ key υ (.inr (.key a b)) s <;> cases up <;>
          first | assumption | exact fun _ _ _ => store ..
      all_goals exact calls_hosting Q E store fix result draw start pass key υ (.inr _) s
  refine (Calls.via (k := 1) (o := Sum.elim o fun _ => false) ?_ (calls_aside _ (Calls.sample_bind fun υ => Calls.bind_le (a := 1 * n) (b := 0)
    (Calls.serve (one υ) h _) (fun r => Calls.pure _ 0) (le_refl _)))).mono (by omega)
  rintro (z | z)
  · simpa [fixH] using Calls.call (o := o) z
  · trivial
end Counts
theorem counts' (key g) {P : tm.F.MailPlayer tm.C tm.C' α} {h h' h'' m b} (hP : MailCalls P h h' h'' m b) (φ) :
    (⟨h'', m, m, m, m⟩ : Setting.Counts).Bound (tm.play Q key g (tm.F.mailPorts tm.C tm.C') up P φ) := by
  have starts : (tm.play Q key g (tm.F.mailPorts tm.C tm.C') up P φ).Calls isStart m := calls_play' tm Q up _ ?_ ?_ ?_ ?_ ?_ ?_ key g hP.2.2.2.1 φ
  refine ⟨calls_play' tm Q up _ ?_ ?_ ?_ ?_ ?_ ?_ key g hP.2.2.1 φ, calls_play' tm Q up _ ?_ ?_ ?_ ?_ ?_ ?_ key g hP.2.2.2.1 φ,
    calls_play' tm Q up _ ?_ ?_ ?_ ?_ ?_ ?_ key g hP.2.2.2.1 φ, calls_play' tm Q up _ ?_ ?_ ?_ ?_ ?_ ?_ key g hP.2.2.2.1 φ, few_of_calls starts⟩
  all_goals first
    | exact fun _ _ _ => Calls.call_zero rfl _ | exact fun _ _ => Calls.call_zero rfl _ | exact fun _ => Calls.call_zero rfl _
    | exact fun _ _ => Calls.call_one _ | exact fun _ => Calls.call_one _
    | (rintro (_ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.call_one _)
end Mail
open Common SeedEngine SeedEngine.Setting MoulinTables.Run MoulinTables.Run.Frame

theorem mailToRuns : MailToRuns := fun t Q key g α P φ k ε h h' h'' m b J hP => by
  have good := programGood t.p t.F t.C t.C' t.X J.frame J.rules
  have r : residues t.F.R.K = Fintype.card t.F.R.K := by
    rw [residues, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue t.F.R.K)
      ⟨(IsLocalRing.residue t.F.R.K).injective, IsLocalRing.residue_surjective⟩).toEquiv).symm
  have e := SeedEngine.realizes _ (setting_ok t.F J.sets.1 J.sets.2) t.X.profile matching good.1 k 0 J.fields.1
    (by rintro (_ | m | _ | _) -; exacts [r ▸ J.fields.2.1, m.elim, J.fields.2.2.1, J.fields.2.2.2])
    (.inr (by
      rintro (o | _) y hy
      · simp only [Rules.profile] at hy
        split at hy
        · cases hy; exact (good.2 o).2
        · cases hy
      · cases hy)) Prop _ _ (Mail.counts' t Q true key g hP φ)
  rw [← Mail.ideal_eq', ← @Swap.error_eq exactDraws _ _ _ _ t.X, Team.onMail]
  have d := ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans e
  rw [sub_le_iff_le_add'] at d
  refine (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.le.trans ((ENNReal.ofReal_le_ofReal d).trans (ENNReal.ofReal_add_le.trans ?_))
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

end KeyMoves.OnEngine
