import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.HardenSyncCall
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.EncRun
/-! The two modes of the raid under fixed functions: single calls. -/
open ENNReal
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α σ τ : Type} {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}

/-- Equal until the left side is lost or both sides are bad. -/
theorem run_until_three (Φ : σ → τ → Prop) (lost bad : σ → Prop) (bad' : τ → Prop)
    (hl : ∀ q s, lost s → ∀ o ∈ (h q s).support, lost o.2)
    (hb : ∀ q s, bad s → ∀ o ∈ (h q s).support, bad o.2) (hb' : ∀ q t, bad' t → ∀ o ∈ (h' q t).support, bad' o.2)
    (step : ∀ q s t, Φ s t →
      Lift (fun o o' => (lost o.2 ∨ bad o.2 ∧ bad' o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s t} (e : Φ s t) :
    Lift (fun o o' => (lost o.2 ∨ bad o.2 ∧ bad' o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (c.run h s) (c.run h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure (.inr ⟨rfl, e⟩)
  | sample p k ih => exact .bind_same p fun b _ => ih b e
  | query q k ih =>
    refine zero_add (0 : ℝ≥0∞) ▸ (step q s t e).bind ?_
    rintro ⟨a, s⟩ - ⟨b, t⟩ - ((x | ⟨x, y⟩) | ⟨rfl, x⟩)
    · exact .of_forall fun o ho o' _ => .inl (.inl (run_inv _ lost hl _ _ x o ho))
    · exact .of_forall fun o ho o' ho' =>
        .inl (.inr ⟨run_inv _ bad hb _ _ x o ho, run_inv _ bad' hb' _ _ y o' ho'⟩)
    · exact ih _ x
end Comp

namespace Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn)
open Harden.Sync (spend_fn)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par}

/-- What a step of the simulator may change. -/
structure ExtA (s s' : Uc.Fn × Aux) : Prop where
  fn : s'.1 = { s.1 with tickets := s'.1.tickets }
  aux : s'.2 = { s.2 with tested := s'.2.tested, spent := s'.2.spent }
  spent : s.2.spent → s'.2.spent

theorem ExtA.refl (s) : ExtA s s := ⟨rfl, rfl, id⟩
theorem ExtA.trans {a b c} (h : ExtA a b) (h' : ExtA b c) : ExtA a c :=
  ⟨by rw [h'.fn, h.fn], by rw [h'.aux, h.aux], fun e => h'.spent (h.spent e)⟩

theorem readOwn_ext (stop t f a) : (readOwn ef blank π stop t f a).All fun o => ExtA (f, a) o.2 := by
  unfold readOwn; dsimp only; split_ifs
  · exact .pure _ ⟨rfl, rfl, fun _ => rfl⟩
  · exact .map (.of_forall _ fun _ => ⟨rfl, rfl, fun e => by simp [Aux.recount, Aux.test, show a.spent = true from e]⟩)

theorem acc_ext (stop q s) : (acc ef ob blank π stop q s).All fun o => ExtA s o.2 := by
  rcases q with (e | b | p) | t
  · exact .map (.of_forall _ fun _ => .refl _)
  · exact .map (.of_forall _ fun _ => .refl _)
  · simp only [acc]; split_ifs
    · exact .pure _ (.refl _)
    · split
      · exact readOwn_ext ..
      · exact .map (.of_forall _ fun _ => .refl _)
  · simp only [acc]; split
    · rename_i g e
      exact .map ((readOwn_ext ..).mono fun o h => ExtA.trans (b := (g, s.2)) ⟨spend_fn e, rfl, id⟩ h)
    · exact .pure _ (.refl _)

theorem simA_ext (stop q t s) : (simA ef ob blank X π stop q t s).All fun o => ExtA s o.2.2 :=
  .map (All.sim (ExtA s) (fun q _ h => (acc_ext stop q _).mono fun _ h' => h.trans h') _ (.refl s))

variable (ef ob blank hard) (ω : Fns O fun _ : ℕ => Block)

/-- One call of a program on cells, under fixed functions. -/
noncomputable def hd (q : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ) (t : ef.τ) :
    PMF (SumR (SumR (ef.model blank).RE (RX O)) EnvR q × ef.τ) :=
  (via (realEnv ef ob blank hard) (Comp.ask q)).run (ef.stepAt blank ω) t
def fH (s : Bytes) : Block := ω (.inl (.inl (domain ++ s)))
def fP (p : Point) : O := ω (.inl (.inr p))

variable {ef ob blank hard ω}

theorem ev_via {α} (c : MA ef blank α) :
    ef.ev blank ω (via (realEnv ef ob blank hard) c) = (c.run (hd ef ob blank hard ω) ef.t₀).map Prod.fst := by
  rw [Effect.ev, via, run_subst]; congr 2; funext q t
  simp [hd, via]

theorem run_blk (s t) : (blk (ef.model blank) s : MA ef blank _).run (hd ef ob blank hard ω) t = PMF.pure (ω (.inl (.inl s)), t) := by
  simp [blk, alone, hon, hd, via, Effect.stepAt, Effect.lower, PMF.pure_map]
theorem run_rdP (p t) : (rdP ef blank p).run (hd ef ob blank hard ω) t = PMF.pure (fP ω p, t) := by
  simp [rdP, alone, hon, hd, via, Effect.stepAt, Effect.lower, PMF.pure_map, fP]
theorem run_cell (u n z t) : (Model.call (M := ef.model blank) (RG := EnvR) (.inl (u, n, z))).run (hd ef ob blank hard ω) t =
    PMF.pure (ω (.inl (.inl (ins₂ z (ω (.inl (.inl (ins₁ ob hard u.2 (fP ω (.own u.1.1, u.1.2))))))))), t) := by
  simp [Model.call, realEnv, blk, alone, hon, hd, via, Effect.stepAt, Effect.lower, PMF.pure_map, fP]

theorem run_nonce (k t) : (Model.call (M := ef.model blank) (RG := EnvR) (.inr k)).run (hd ef ob blank hard ω) t =
    PMF.pure (ω (.inr k), t) := by
  simp [Model.call, realEnv, hd, via, Effect.stepAt, Effect.lower, PMF.pure_map]

/-- The parts of the record in which the two modes differ. -/
abbrev Extra := List (Bytes × Block) × List (Point × Bytes) × List (Bytes × ℕ)
def _root_.Sylvanite.Pw.Raid.Aux.re (a : Aux) (e : Extra) : Aux := { a with hlog := e.1, plog := e.2.1, idx := e.2.2 }

theorem readOwn_re (stop t f a) (e : Extra) : readOwn ef blank π stop t f (a.re e) =
    (fun o => (o.1, o.2.1, o.2.2.re e)) <$> readOwn ef blank π stop t f a := by
  unfold readOwn; dsimp only
  by_cases c : (stop && ((a.test t).recount π f.corrupt).spent) = true
  · rw [if_pos c, if_pos (show (stop && (((a.re e).test t).recount π f.corrupt).spent) = true from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ (stop && (((a.re e).test t).recount π f.corrupt).spent) = true from c), Functor.map_map]; rfl

theorem acc_re (stop q f a) (e : Extra) : acc ef ob blank π stop q (f, a.re e) =
    (fun o => (o.1, o.2.1, o.2.2.re e)) <$> acc ef ob blank π stop q (f, a) := by
  rcases q with (x | b | p) | t
  · simp only [acc, Functor.map_map]; rfl
  · simp only [acc, Functor.map_map]
  · simp only [acc]; split_ifs
    · rfl
    · split
      · exact readOwn_re ..
      · simp only [Functor.map_map]
  · simp only [acc]; split
    · rw [readOwn_re, Functor.map_map, Functor.map_map]; rfl
    · rfl

theorem simA_re (stop q t f a) (e : Extra) : simA ef ob blank X π stop q t (f, a.re e) =
    (fun o => (o.1, o.2.1, o.2.2.1, o.2.2.2.re e)) <$> simA ef ob blank X π stop q t (f, a) := by
  have : ∀ {α} (c : Comp _ _ α) f a, c.sim (acc ef ob blank π stop) (f, a.re e) =
      (fun o => (o.1, o.2.1, o.2.2.re e)) <$> c.sim (acc ef ob blank π stop) (f, a) := fun c f a => by
    induction c generalizing f a with
    | pure _ => rfl
    | sample p k ih => simp only [sim_sample, ih]; rfl
    | query q k ih => simp only [sim_query, acc_re, map_bind, bind_map_left, ih]
  simp only [simA, this, Functor.map_map]

theorem acc_both (q) (s : (Uc.Fn × Aux) × ef.τ) :
    Lift (fun o o' => (o.2.1.2.spent ∧ o'.2.1.2.spent) ∨ o = o') 0
      (compose (acc ef ob blank π false) (hd ef ob blank hard ω) q s) (compose (acc ef ob blank π true) (hd ef ob blank hard ω) q s) := by
  have ro : ∀ t f a (u : ef.τ), Lift (fun o o' => (o.1.2.2.spent ∧ o'.1.2.2.spent) ∨ o = o') 0
      ((readOwn ef blank π false t f a).run (hd ef ob blank hard ω) u) ((readOwn ef blank π true t f a).run (hd ef ob blank hard ω) u) := fun t f a u => by
    unfold readOwn; dsimp only
    by_cases e : ((a.test t).recount π f.corrupt).spent
    · simp only [e, Bool.false_and, Bool.and_self, Bool.false_eq_true, if_false, if_true, run_map, run_rdP,
        PMF.pure_map]
      exact .pure (.inl ⟨e, rfl⟩)
    · simp only [e, Bool.and_false, Bool.false_eq_true, if_false]
      exact .refl _ fun _ _ => .inr rfl
  by_cases sp : s.1.2.spent
  · exact .of_forall fun o ho o' ho' => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho'
      exact .inl ⟨((acc_ext ..).run _ _ a ha).spent sp, ((acc_ext ..).run _ _ b hb).spent sp⟩
  refine .map_iff ?_
  rcases q with (e | b | p) | t
  · simp only [acc]
    rw [show (true && s.1.2.spent) = (false && s.1.2.spent) by simpa using sp]
    exact .refl _ fun _ _ => .inr rfl
  · exact .refl _ fun _ _ => .inr rfl
  · simp only [acc]; split_ifs
    · exact .refl _ fun _ _ => .inr rfl
    · split
      · exact (ro _ _ _ _).mono (fun _ _ e => e.imp_right fun e => by rw [e]) le_rfl
      · exact .refl _ fun _ _ => .inr rfl
  · simp only [acc]; split
    · simp only [run_map]
      exact .map_iff ((ro _ _ _ _).mono (fun _ _ e => e.imp_right fun e => by rw [e]) le_rfl)
    · exact .refl _ fun _ _ => .inr rfl

theorem simA_both (q t s) (u : ef.τ) :
    Lift (fun o o' => (o.1.2.2.2.spent ∧ o'.1.2.2.2.spent) ∨ o = o') 0
      ((simA ef ob blank X π false q t s).run (hd ef ob blank hard ω) u) ((simA ef ob blank X π true q t s).run (hd ef ob blank hard ω) u) := by
  have hb : ∀ stop q (s : (Uc.Fn × Aux) × ef.τ), s.1.2.spent →
      ∀ o ∈ (compose (acc ef ob blank π stop) (hd ef ob blank hard ω) q s).support, o.2.1.2.spent := fun stop q s sp o ho => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact ((acc_ext ..).run _ _ a ha).spent sp
  simp only [simA, run_map, run_sim, PMF.map_comp]
  refine .map_iff ((run_until_both Eq (·.1.2.spent) (·.1.2.spent) (hb false) (hb true) ?_ _ rfl).mono ?_ le_rfl)
  · rintro q s _ rfl
    exact (acc_both q s).mono (fun _ _ e => e.imp_right fun e => by rw [e]; exact ⟨rfl, rfl⟩) le_rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ (e | ⟨rfl, rfl⟩)
    exacts [.inl e, .inr rfl]

end Pw.Raid.Sync
end Sylvanite
