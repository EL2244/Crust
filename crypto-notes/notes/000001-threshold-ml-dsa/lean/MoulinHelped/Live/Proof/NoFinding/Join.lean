import MoulinHelped.Live.Proof.NoFinding.Key
import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.Blame.Join
import MoulinHelped.Proof.EndAll
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Proof.Soundness.All
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles} {D : Driver G} {z : St (later G g)} {s : FaithfulState G}

theorem via_support (p : X α) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (p.via fun x => call (Move.online (.ora x))) z).support,
    r.2 = z ∧ r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b r hr).1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b r hr).2⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [late_eq hy] at hr
    exact ih _ r hr
theorem toAsk_on (i) : (s.awaitRequest i).phase ≠ .first := by unfold FaithfulState.awaitRequest; split_ifs <;> nofun
theorem loaded_on (i) : (s.afterOpeningRound i).phase ≠ .first := by
  unfold FaithfulState.afterOpeningRound
  split_ifs
  · nofun
  split
  · split_ifs <;> nofun
  · exact toAsk_on _
  · nofun
theorem waved_on (i) : (s.afterSessionRound i).phase ≠ .first := by
  unfold FaithfulState.afterSessionRound
  split
  · split_ifs <;> nofun
  · nofun
theorem briefed_on (i) : (s.afterShortRound i).phase ≠ .first := by
  unfold FaithfulState.afterShortRound
  split
  · dsimp only; split <;> (try split) <;> nofun
  · nofun
theorem Says.on {v w s'} (h : Says g D s v w s') (hs : s.phase ≠ .first) : s'.phase ≠ .first := by
  unfold Says FaithfulState.step at h
  split at h
  · exact absurd ‹_› hs
  · rw [(Prod.mk.inj (says_pure h)).2]; split; exacts [nofun, hs]
  · split at h
    · rw [fixed_map, PMF.mem_support_map_iff] at h
      obtain ⟨T, -, e⟩ := h
      rw [← (Prod.mk.inj e).2]; exact hs
    · split_ifs at h
      · rw [(Prod.mk.inj (says_pure h)).2]; nofun
      · dsimp only at h
        split_ifs at h
        · have e := says_goOn h; rw [(Prod.mk.inj e).2]; exact loaded_on _
        · rw [(Prod.mk.inj (says_pure h)).2]; exact hs
  · have e := says_goOn h; rw [(Prod.mk.inj e).2]; exact loaded_on _
  · rw [(Prod.mk.inj (says_pure h)).2]
    cases s.pool
    · exact hs
    · dsimp only [Option.elim]; split <;> nofun
  · rcases e : s.pool with _ | p <;> rw [e] at h
    · rw [(Prod.mk.inj (says_pure h)).2]; exact hs
    · have e := says_goOn h
      cases f : D.fast <;> simp only [f, Bool.false_eq_true, if_false, if_true] at e <;> rw [(Prod.mk.inj e).2]
      exacts [waved_on _, briefed_on _]
  · have e := says_goOn h; rw [(Prod.mk.inj e).2]; exact waved_on _
  · have e := says_goOn h; rw [(Prod.mk.inj e).2]; exact briefed_on _
  · rw [(Prod.mk.inj (says_pure h)).2]; exact toAsk_on _
theorem WpF.sound {H : (x : Move G ⊕ CoordRuns G × View G) → FaithfulState G → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × FaithfulState G)}
    (hl : ∀ x s, H (.inl x) s = (·, s) <$> call x) (ha : ∀ x s, s.phase ≠ .first → H (.inr x) s = s.answer D x.2) {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {Q : α → St (later G g) → FaithfulState G → Prop} (h : WpF g D p z s Q) (hs : s.phase ≠ .first) : ∀ r ∈ (lawWith (step Task.plan (strict G g))
      (p.serve H s) z).support, Q r.1.1 r.2 r.1.2 := by
  induction p generalizing z s with
  | ret a => intro r hr; rw [Prog.serve, lawWith, PMF.support_pure] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) hs r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [hl] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y = ((u.1, s), u.2) := (PMF.mem_support_pure_iff ..).1 hy
      subst e
      exact ih _ (h u hu) hs r hr
    · rw [ha x s hs] at hy
      obtain ⟨e, hy⟩ := via_support _ y hy
      rw [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨⟨w, s'⟩, hw, e'⟩ := hy
      rw [e, ← e'] at hr
      exact ih _ (h w s' hw) (Says.on hw hs) r hr
theorem reached_law (p : Prog (Move G) Move.Reply α) (hz : Reached g z) :
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) p z).support, Reached g r.2 := fun r hr =>
  reached_steady.free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) p) r hr) hz
theorem lost_law (p : Prog (Move G) Move.Reply α) (hz : z.2.2 = true) :
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) p z).support, r.2.2.2 = true := fun r hr =>
  lost_steady.free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) p) r hr) hz

variable (early : EarlyRule) (load : LoadDoor) (door : KeyDoor) (a₁ : LoadAlike) (a₂ : SignAlike) (a₃ : KeyAlike) (hG : G.Ok)
  (hρ : Fitting (G := G) Task.plan)
include early door a₃ hG hρ in
theorem keyed_rule {i : Party G} (hi : i ∈ G.members D.committee) (n : ℕ) : ∀ {z s}, Reached g z →
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) (FaithfulState.keygenRuns D i n s) z).support,
      r.2.2.2 = true ∨ r.1.key.committee ≠ D.committee ∨ Keyed g D r.1.key r.2 r.1 := by
  induction n with
  | zero => intro z s _ r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .inr (.inl (Nat.succ_ne_self _))
  | succ n ih =>
    intro z s hz r hr
    rw [FaithfulState.keygenRuns] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases WpF.sound (fun _ _ => rfl) (fun _ _ _ => rfl)
      (making_rule (m := {}) (s₀ := { s with phase := .early i, t := .keygen D.committee, views := none }) early door a₃ hG hρ hi hz rfl rfl rfl)
      nofun y hy with lost | h
    · exact .inl (lost_law _ lost r hr)
    rcases e : y.1.1.1 with _ | key <;> rw [e] at hr
    · exact ih (reached_law _ hz y hy) r hr
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact .inr (.inr (h key e))
include early load door a₁ a₂ a₃ hG hρ in
theorem faithful_rule (hl : D.late = ∅) (six : D.fast = false) (n : ℕ) {r} (hr : r ∈ (faithful D n).ends n g) (kept : r.2.2.2 = false) (home : r.1.1.committee = D.committee) :
    (∃ j, (j, r.1.1) ∈ r.2.2.1.reports) ∧ (r.1.2.2.2 ⊆ G.corrupt → ∀ x ∈ r.1.2.2.1, ¬ x.2.Nonempty) := by
  rw [Cheaters.ends, Cheaters.withCoordinator, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  change y ∈ (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => ((fun l => (a.key, l)) <$> lifetime a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) {}) _) _).support at hy
  rw [Prog.serve, lawWith_bind] at hy
  obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map, hl, sort_empty] at hx
  obtain ⟨⟨s, z⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have first : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs
    · cases (PMF.mem_support_pure_iff ..).1 hs; exact .inr (.inl (Nat.succ_ne_self _))
    · exact keyed_rule early door a₃ hG hρ ((mem_sort _).1 (List.mem_of_mem_head? e)) _ start _ hs
  have sound {Q} (h : GivesF g D ((fun l => (s.key, l)) <$> lifetime s.key D.size n {}) {} z { s with phase := .pick, plan := {}, left := n } Q) :
      Q y.1.1.1 y.1.1.2 y.2 y.1.2 := by
    refine WpF.sound (fun _ _ => rfl) (fun x s hs => if_neg fun e => hs ?_) h nofun y hy
    rcases e' : s.phase <;> simp [e'] at e ⊢
  have key : y.1.1.1.1 = s.key := sound (Q := fun a _ _ _ => a.1 = s.key) (GivesF.map (GivesF.of (Gives.steady (I := fun _ => True)
    (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => rfl)))
  dsimp only at kept home ⊢
  rcases first with lost | ne | ⟨-, u, held, sh⟩
  · rw [lost_law _ lost y hy] at kept; cases kept
  · exact absurd (key ▸ home) ne
  obtain ⟨⟨hz', held'⟩, h⟩ := sound (Q := fun a m' z' _ => (Reached g z' ∧ Held g s.key u z') ∧ (Off g s.key u m' z' ∨ ∀ x ∈ a.2.2, ¬ x.2.Nonempty))
    (GivesF.map ((life_ruleF (p := {}) (s := { s with phase := .pick, plan := {}, left := n }) six early load a₁ a₂ hG hρ n hz ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩
      rfl rfl rfl rfl sh).both (I := fun z => Reached g z ∧ Held g s.key u z)
      (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩ fun _ _ _ _ h h' => ⟨h, h'⟩))
  refine ⟨key ▸ held'.2, fun sub => h.resolve_left ?_⟩
  rintro ((e | ⟨i, hi, x, hx, e⟩) | e)
  · rw [kept] at e; cases e
  · exact e ((glob hG hρ hz').single i _ _ _ hx (held'.1 i hi))
  · exact e sub

theorem chance_le (ok : G.Ok) {β : Type} (A : Adversary G β) (bad : β → State G → Prop) [∀ a s, Decidable (bad a s)]
    (out : ∀ a s runs, bad a { s with runs := runs } ↔ bad a s)
    (h : ∀ g, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (A ()) (.empty, GameState.init.2, false)).support, r.2.2.2 = false → ¬ bad r.1 r.2.2.1) :
    (game fun y s => pure (decide (bad y s))).chance A ≤ checkError G := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : β → State G → X Bool := fun y s => pure (decide (bad y s)) with hlast
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play A) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g (pure false : X Bool) true + d := by
    obtain ⟨hU, he⟩ := ends G _ g last A ok fun a s runs => congrArg pure (decide_eq_decide.2 (out a s runs))
    have zero : worth Task.plan (strict G g) (paid g last) (A ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [paid]
      split_ifs with h1
      · rfl
      · exact (congrArg (fun b => fixed g (pure b : X Bool) true) (decide_eq_false (h g r hr (by simpa using h1)))).trans
          ((PMF.pure_apply false true).trans (if_neg nofun))
    have stop := stops keeps shifts G _ Task.plan (later G g) (paid g last) (A ()) (GameState.init.2, false) ok (planned G ok) hU World.ideal
    rw [he]
    exact (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))).trans le_add_self
  have l := lazy_le Ora.law _ _ _ _ d fix
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have z0 : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by simp [lazy_pure]
  rw [z0, mul_zero, zero_add, zero_add] at l
  have := ENNReal.toReal_mono dt l
  rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  rw [chance_eq]
  refine this.trans ((mul_le_mul_of_nonneg_left half_le (Nat.cast_nonneg _)).trans ?_)
  simp only [checkError]
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith
include early load door a₁ a₂ a₃ in
theorem quiet_of : NoFinding := fun G D n ok hl six => chance_le ok ((faithful D n).withCoordinator n) (fun (y : RunSummary G) s => y.1.committee = D.committee ∧
    ((¬ ∃ j, (j, y.1) ∈ s.reports) ∨ y.2.2.2 ⊆ G.corrupt ∧ ∃ x ∈ y.2.2.1, x.2.Nonempty)) (fun _ _ _ => .rfl) fun g r hr kept ⟨home, h⟩ => by
  obtain ⟨h₁, h₂⟩ := faithful_rule early load door a₁ a₂ a₃ ok (planned G ok) hl six n hr kept home
  exact h.elim (· h₁) fun ⟨sub, x, hx, e⟩ => h₂ sub x hx e
end MoulinHelped.Live
