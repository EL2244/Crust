import Sylvanite.Proof.Impl.ReduceForgerCalls
import Sylvanite.Proof.Impl.ReduceForgerSessions
import Sylvanite.Proof.Impl.ReduceForgerHash
import Sylvanite.Proof.Impl.ReduceForgerCost
import Sylvanite.Proof.Impl.ReduceNotCoins
/-! The layer of forger.rs against `Scheme.forger`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Model Privacy _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε) (u : U128) {α : Type}

abbrev AQ := (timed.E ⊕ Bytes) ⊕ Srv
def wCall : AQ → ℕ := Sum.elim (fun _ => 0) grows

/-- An adversary that the layer can serve, with at most `qS` sessions. -/
structure Tame (B : timed.Adv Srv (Srv.Ans ℕ) (Option α)) (qS : ℕ) : Prop where
  small : B.Cost large 0
  calls : ∃ m < 2 ^ 100, B.Cost wCall m
  sessions : Calls B Srv.wSession qS
  out : B.Bound (fun _ => 0) 0 (·.isSome)

/-- The four parts of the simulation. -/
structure Parts : Prop where
  start : ∀ H, ∀ m < 2 ^ 100, Sim Good (fun made o => ∃ s r, o = some (s, r) ∧ Φ K u made m {} (some s)) 0
    (fix H (S.makeKeys (M := timed) L u.val))
    (fix H ((forgerLayer cx u Unit).env.go (forgerProgram cx u) Env.fuel .Fresh false (0#u8, []) []))
  answers : ∀ q, Answers K u q
  after : ∀ H made m f o (q : Bytes ⊕ Srv), Small q → Φ K u made m f o → f.forgery.isSome →
    Sim Good (fun a b => a.1 = b.1 ∧ Φ K u made m a.2 b.2) 0
      (match q with
        | .inl b => Pure.pure (H b, f)
        | .inr q => Pure.pure (q.idle, f) :
        Comp Srv (Srv.Ans ℕ) (SumR (fun _ => Block) (Srv.Ans ℕ) q × S.Forging X))
      (fix H ((layerEnv (forgerProgram cx u) srvBelow).answer (forgerProgram cx u) (srvCodec false) q o))
  finish : ∀ (α : Type) H made f s, Φ K u made 0 f (some s) → ∃ ms,
    Eqv (fix H ((forgerLayer cx u α).finish [] (2 ^ 128) s)) (Pure.pure (some ms)) ∧
      readForgery ms = f.forgery.getD (0, [], [])

theorem sim_some {Q σ σ' : Type} {R : Q → Type} {good : ∀ g : Srv, g.Ans ℕ → Prop} {Ψ ε}
    {k : ∀ q, σ → Comp Srv (Srv.Ans ℕ) (R q × σ)} {k' : ∀ q, σ' → Comp Srv (Srv.Ans ℕ) (R q × σ')}
    {B : Comp Q R (Option α)} (hB : B.Bound (fun _ => 0) 0 (·.isSome)) {s s'}
    (h : Sim good Ψ ε (B.sim k s) (B.sim k' s')) :
    Sim good (fun a b => Ψ a b ∧ b.1.isSome) ε (B.sim k s) (B.sim k' s') := fun τ g I hI t ht =>
  (h τ g I hI t ht).mono_support fun _ ha b hb x => ⟨⟨x.1, by
    clear h x ht ha
    induction B generalizing s' t with
    | pure a => cases (PMF.mem_support_pure_iff _ _).1 hb; exact hB
    | query q f ih =>
      rw [sim_query, run_bind] at hb
      obtain ⟨o, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      exact ih _ (hB.2 _) _ hb
    | sample p f ih =>
      obtain ⟨o, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      exact ih _ (hB _) _ hb⟩, x.2⟩

variable {K u}

theorem run_sim (h : Parts K u) {B : timed.Adv Srv (Srv.Ans ℕ) (Option α)} {qS} (hB : Tame B qS) (H) :
    Sim Good Eq ((32 * qS : ℕ) * ε) (fix H (S.forger L X E u.val B))
      (fix H ((·.getD (0, [], [])) <$> (forgerLayer cx u α).run (fun _ => B) ())) := by
  obtain ⟨m, hm, hc⟩ := hB.calls
  rw [forger, fix_map, Layer.run, Env.andThen, fix_bind, fix_bind, map_bind]
  refine (h.start H m hm).bind0 ?_
  rintro made _ ⟨s, r, rfl, h0⟩
  dsimp only [Option.elim]
  rw [fix_map, fix_bind, map_bind, fix_sim, fix_sim, ← bind_pure_comp]
  have main := Sim.sim (good := Good) (ε := ε) (w := Sum.elim (fun _ => 0) wBlind) (v := wCall) (u := large)
    (k := fun q s => fix H (S.forgeStep (M := timed) L X E made q s))
    (k' := fun q s => fix H ((forgerLayer cx u α).env.serve (forgerProgram cx u) (srvCodec false) q s))
    (Φ K u made) (fun _ _ _ _ e x => x.mono e) ?_
    ((hB.sessions.smul 32).mono_weight (v := wBlind) fun q => by cases q <;> simp [wBlind, Srv.wSession])
    hc hB.small h0
  · refine ((sim_some hB.out main).bind (ε' := 0) ?_).mono (fun _ _ x => x) (by simp)
    rintro ⟨a, f⟩ ⟨_, o⟩ ⟨⟨rfl, x⟩, y⟩
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 y
    obtain ⟨s, rfl⟩ : ∃ s, o = some s := x.elim fun _ x => x.elim fun _ x => ⟨_, x.1⟩
    obtain ⟨ms, e, r⟩ := h.finish α H made f s x
    exact Sim.congr (.refl _) ((congrArg (Eqv · _) (congrArg _ (fix_map ..))).mpr ((e.map _).map _))
      (Sim.pure r.symm)
  · rintro ((n | b) | q) m f o hq x
    · exact Sim.pure ⟨rfl, by simpa [wCall] using x⟩ _
    · have sm : Small (.inl b) := by by_contra c; simp [large, c] at hq
      have x : Φ K u made m f o := by simpa [wCall] using x
      simp only [forgeStep]
      split
      · exact (h.after H made m f o (.inl b) sm x ‹_›).mono (fun _ _ h => h) (by simp)
      · exact h.answers (.inl b) H made m f o sm (by simpa using x) (Option.not_isSome_iff_eq_none.1 ‹_›)
    · have sm : Small (.inr q) := by by_contra c; simp [large, c] at hq
      simp only [forgeStep]
      split
      · exact (h.after H made m f o (.inr q) sm (x.mono (by omega)) ‹_›).mono (fun _ _ h => h) (by simp)
      · exact h.answers (.inr q) H made m f o sm x (Option.not_isSome_iff_eq_none.1 ‹_›)

/-- The servers' answers are good, under every hash function. -/
def GoodServers (S : Scheme Bytes (fun _ => Block) ℕ) : Prop := ∀ H, ∃ I : S.Servers → Prop, I {} ∧
  ∀ g t, I t → ∀ o ∈ ((S.servers g t).eval H).support, Good g o.1 ∧ I o.2

theorem omu_le_of (h : Parts K u) (hS : GoodServers S.fresh) {B : timed.Adv Srv (Srv.Ans ℕ) (Option α)}
    {qS} (hB : Tame B qS) : S.fresh.omuAdv (S.forger L X E u.val B) ≤
      S.fresh.omuAdv ((·.getD (0, [], [])) <$> (forgerLayer cx u α).run (fun _ => B) ()) +
        (32 * qS : ℕ) * ε := by
  choose I h0 hI using hS
  exact omuAdv_le _ I h0 hI (run_sim h hB)

theorem keeps (s op) : Keeps K u s op := by
  cases s with
  | Ready s =>
    cases hf : s.forgery with
    | some f => exact keeps_forged hf op
    | none =>
      intro c m w O hc hs hi
      have : op = 1#u8 ∨ op = 255#u8 ∨ (2 ≤ op.val ∧ op.val ≤ 7) ∨ op = 8#u8 ∨ op = 9#u8 ∨ op = 10#u8 := by
        rcases hi with ⟨b | q, -, e⟩ | e
        · exact .inl (Prod.mk.inj e).1.symm
        · rw [← (Prod.mk.inj e).1]
          rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
        · exact .inr (.inl e)
      rcases this with rfl | rfl | ⟨a, b⟩ | rfl | rfl | rfl
      exacts [keeps_hash c m w O hc hs hi, keeps_end c m w O hc hs hi,
        Calls.keeps_ready hf a b c m w O hc hs hi, Sess.keeps_request (whole := true) hf c m w O hc hs hi,
        Sess.keeps_request (whole := false) hf c m w O hc hs hi, Sess.keeps_finish hf c m w O hc hs hi]
  | Fresh => exact Calls.keeps_fresh _
  | Making => exact Calls.keeps_making _ _ _
  | Relay => exact Calls.keeps_relay _
  | Checked => exact keeps_checked _ _
  | Patch => exact keeps_patch _ _ _
  | Evaluated => exact Calls.keeps_evaluated _ _
  | Valued => exact Calls.keeps_valued _ _
  | Tested => exact Calls.keeps_tested _ _
  | Trying => exact Sess.keeps_trying
  | Made => exact Sess.keeps_made
  | Picking => exact Sess.keeps_picking
  | Closing => exact Sess.keeps_closing
  | Outs => exact Sess.keeps_outs
  | Opening => exact Sess.keeps_opening
  | Finishing => exact Sess.keeps_finishing
  | Last => exact keeps_last _ _
  | Rest => exact keeps_rest _ _ _

theorem routes : (forgerProgram cx u).Routes notCoins 32 := routes_notCoins _ rfl rfl

theorem parts (hF : Few K u) (hu : u.val < 2 ^ 63) : Parts K u where
  start H m hm := (Calls.sim_start hF hu H hm).mono (fun _ _ ⟨p, e, x⟩ => ⟨p, _, e, x⟩) le_rfl
  answers
    | .inl b => answers_hash hF b
    | .inr q => by
      cases q
      exacts [Calls.answers_key hF _, Calls.answers_corrupt hF _, Calls.answers_upkeep hF _,
        Calls.answers_eval hF _ _ _, Calls.answers_value hF _ _ _, Calls.answers_check hF _ _ _ _,
        Sess.answers_session hF routes _ _ _ _, Sess.answers_start hF routes _ _ _,
        Sess.answers_finish hF routes _ _]
  after H made m f o q a b c := by cases q <;> exact answers_forged hF _ a b c
  finish _ _ _ _ _ h := finish_spec hF h

/-- **The forger as a program.** -/
theorem omu_le_forger (hF : Few K u) (hu : u.val < 2 ^ 63) (hS : GoodServers S.fresh)
    {B : timed.Adv Srv (Srv.Ans ℕ) (Option α)} {qS} (hB : Tame B qS) :
    S.fresh.omuAdv (S.forger L X E u.val B) ≤
      S.fresh.omuAdv ((·.getD (0, [], [])) <$> (forgerLayer cx u α).run (fun _ => B) ()) +
        (32 * qS : ℕ) * ε := omu_le_of (parts hF hu) hS hB

end Sylvanite.Impl.Forger
