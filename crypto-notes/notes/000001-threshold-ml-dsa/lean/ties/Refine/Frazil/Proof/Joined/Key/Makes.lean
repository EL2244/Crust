import Refine.Frazil.Proof.Joined.Key.Host
/-! # The states of key generation that calls reach -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open seed_engine.keys (Keys)
open frazil.keygen (Host)
variable [X : Ext] {aes : Cipher} {k : Keys} {K : keygen.Keygen} {T : Profile → Prop}

section
variable (E : Engine) (A : Real X aes) (Al : Aligns X.toSeedEngine) (hk : Either k)
include E A Al hk
theorem makes_inv (h : Makes aes k K) : InvOn OnAllSets aes k K := by
  induction h with
  | new p kems fresh K out cv e =>
    obtain ⟨a, e', t⟩ := new_opens E larger A hk p fresh cv; exact (t K out (ok_eq (e'.symm.trans (Keygen.Proof.started_of_new e)))).1
  | firm fresh K out e => obtain ⟨a, e', t⟩ := firm_opens E larger A hk fresh; exact (t K out (ok_eq (e'.symm.trans e))).1
  | sealed p k₀ kems fresh K out cv h₀ e =>
    obtain ⟨a, k', e', -, t⟩ := sealed_opens E larger A h₀ p fresh (Keygen.Proof.listed_of_sealed e) cv; cases ok_eq (e'.symm.trans e); exact (t K out rfl).1
  | step K b r K' _ wet e ih =>
    obtain ⟨a, K'', e', t⟩ := ih.next E larger A Al hk ih.fixed.1.1.toLoose b wet; cases ok_eq (e'.symm.trans e); exact t.1
theorem makes_goes (h : Makes aes k K) :
    K.waiting = none ∧ K.run = none ∨ ∃ past, (Chained.Goes K.profile k K past ∧ ∀ x ∈ past, Engaged aes x) ∧ (K.waiting.isSome → past = []) := by
  induction h with
  | new p kems fresh K out cv e =>
    obtain ⟨a, e', t⟩ := new_opens E larger A hk p fresh cv
    obtain ⟨i, rfl, s, G, w, -, ex⟩ := t K out (ok_eq (e'.symm.trans (Keygen.Proof.started_of_new e)))
    exact .inr ⟨[], ⟨.new kems fresh _ _ _ ex (i.waiting _ w).2.2.1.rounds e, by simp⟩, fun _ => rfl⟩
  | firm fresh K out e =>
    obtain ⟨a, e', t⟩ := firm_opens E larger A hk fresh
    obtain ⟨i, f, s, G, w, -, ex⟩ := t K out (ok_eq (e'.symm.trans e))
    exact .inr ⟨[], ⟨.firm fresh _ _ _ f.1 f.2 ex (i.waiting _ w).2.2.1.rounds e, by simp⟩, fun _ => rfl⟩
  | sealed p k₀ kems fresh K out cv h₀ e =>
    obtain ⟨a, k', e', tm, t⟩ := sealed_opens E larger A h₀ p fresh (Keygen.Proof.listed_of_sealed e) cv
    cases ok_eq (e'.symm.trans e)
    obtain ⟨i, rfl, s, G, w, -, ex⟩ := t K out rfl
    exact .inr ⟨[], ⟨.sealed k₀ kems fresh _ _ (G, K.layout) h₀ (tm ▸ ex) (i.waiting _ w).2.2.1.rounds e, by simp⟩, fun _ => rfl⟩
  | step K b r K' h wet e ih =>
    obtain ⟨a, K'', e', -, t⟩ := (makes_inv E A Al hk h).next E larger A Al hk (makes_inv E A Al hk h).fixed.1.1.toLoose b wet
    cases ok_eq (e'.symm.trans e)
    rcases t with t | ⟨⟨out, rfl⟩, ep, ew, t⟩
    · exact .inl t
    rcases ih with ⟨a, d⟩ | ⟨past, ⟨g, en⟩, z⟩
    · rcases t with t | ⟨-, _, _, t, -⟩
      · simp [a] at t
      · cases d.symm.trans t
    rcases t with t | ⟨t, r₀, r, er, et, sv⟩
    · obtain rfl := z t
      exact .inr ⟨[], ⟨ep ▸ .join K b out _ g t e, by simp⟩, fun _ => rfl⟩
    · obtain ⟨x, o⟩ := (makes_inv E A Al hk h).run r₀ er
      obtain ⟨a, r', e', u⟩ := o.take E larger A Al hk b ((wet r₀ er).1 x o.reached o.runs)
      cases ok_eq (e'.symm.trans et)
      obtain ⟨y, hy, Ry, -⟩ := u rfl
      exact .inr ⟨r :: past, ⟨ep ▸ Chained.Goes.step K past b out _ r₀ r g t er et sv e, List.forall_mem_cons.2 ⟨⟨y, hy, Ry⟩, en⟩⟩, by simp [ew]⟩
theorem makes_follows (h : Makes aes k K) : (∀ y ∈ K.waiting, RunOk y.2 ∧ FlowOk y.2) ∧
    (K.waiting = none ∧ K.run = none ∨ ∃ past, Chained.Goes K.profile k K past ∧ ∀ x ∈ past, Engaged aes x) ∧
    ∀ r₀ ∈ K.run, Engaged aes r₀ ∧ ∀ b r, KeyWet aes k K b → Run.take r₀ k b = .ok (.Ok (), r) → Engaged aes r ∧
      ∀ σ h z, Keygen.Before aes K k r σ h → Keygen.between σ K.profile K.layout r h = .ok z →
        ∃ y, Reached aes y ∧ Runs z.2 y ∧ y.Complete := by
  have i := makes_inv E A Al hk h
  refine ⟨fun y hy => ⟨(i.waiting y hy).1, (i.waiting y hy).2.1⟩, (makes_goes E A Al hk h).imp_right fun ⟨x, g, _⟩ => ⟨x, g⟩, fun r₀ er => ?_⟩
  obtain ⟨x, o⟩ := i.run r₀ er
  refine ⟨⟨x, o.reached, o.runs⟩, fun b r wet e => ?_⟩
  obtain ⟨a, r', e', t⟩ := o.take E larger A Al hk b ((wet r₀ er).1 x o.reached o.runs)
  cases ok_eq (e'.symm.trans e)
  obtain ⟨x', h', R', e1, e3, sv, -⟩ := t rfl
  refine ⟨⟨x', h', R'⟩, fun σ g z bf eb => ?_⟩
  have lv : Level.At g.level (r.done.val - 1) := by
    unfold Keygen.Before at bf
    split at bf
    · rename_i c; rw [bf.2, c]; exact ⟨rfl, by simp⟩
    · obtain ⟨w, -, H⟩ := bf; exact ⟨H.level.2, H.level.1.width.2⟩
  obtain ⟨gs, eg, ok, cover⟩ := between_meets i.fixed.1.1.toLoose i.fixed.1.2.1 (fun c => by
    simpa [Keygen.points, Keygen.residues] using (sv.1 (K.layout.gamma.2, 128) (by simp [c, Keygen.reads])).1) lv eb
  have la : Lays K.profile K.layout x'.plan := e1 ▸ o.lays
  obtain ⟨y, hy, Ry, same, -, all⟩ := gifts larger gs h' R' la e3 (R'.view.2.2.1 ▸ ok)
  refine ⟨y, hy, eg ▸ Ry, fun w hw due => ?_⟩
  rw [same.1] at hw due ⊢
  rw [same.2.2] at due
  obtain ⟨lt, op⟩ := List.mem_filter.1 hw
  obtain ⟨kn, m⟩ := la.named w (List.mem_range.1 lt) (by simpa using op)
  refine ⟨fun _ => all w (.inr ?_), fun c => by simp [Knows, kn] at c⟩
  rw [due, ← R'.view.2.2.1] at m
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
  obtain ⟨v, hv, ev⟩ := List.mem_map.1 (cover u.1 (List.mem_map.2 ⟨u, hu, rfl⟩))
  exact List.mem_map.2 ⟨v, hv, by rw [ev]⟩
end

theorem makesOn (E : Engine) (L : Larger) : MakesOn := by
  intro aes A Al
  have W := A.words
  refine ⟨fun p t cv => let ⟨x, e, _⟩ := spec_imp_exists (plannedOn_ok E L W p t cv); ⟨x, e⟩, fun k hk => ⟨fun fresh => ⟨fun p kems cv cap =>
    starts_return E L A hk p kems fresh cv cap,
    let ⟨a, e, _⟩ := firm_opens E L A hk fresh; ⟨a, e⟩⟩, fun K b hK => ?_⟩,
    fun p t s cv => let ⟨a, e, _⟩ := host_new E W p t s cv; ⟨a, e⟩, fun H hH => ?_⟩
  · have h := makes_inv E A Al hk hK
    have row := h.fixed.1.1.toLoose
    have F := fun fresh => Keygen.Proof.finishing W K k b fresh row row (on := none) (.inr ⟨rfl, hk⟩)
    refine ⟨h.fixed, fun r₀ er r wet e => ?_, fun r₀ er g r e => ?_, fun wet => let ⟨a, K', e, _⟩ := h.next E L A Al hk row b wet; ⟨_, e⟩,
      fun fresh => ?_, ?_⟩
    · obtain ⟨x, o⟩ := h.run r₀ er
      obtain ⟨a, r', e', t⟩ := o.take E L A Al hk b ((wet r₀ er).1 x o.reached o.runs)
      cases ok_eq (e'.symm.trans e)
      obtain ⟨_, -, -, -, -, sv, σ, g, bf, -⟩ := t rfl
      exact ⟨sv, σ, g, bf⟩
    · obtain ⟨x, o⟩ := h.run r₀ er
      obtain ⟨a, r', e', t⟩ := o.finish E L A row b
      cases ok_eq (e'.symm.trans e)
      exact t g rfl
    · cases er : K.run with
      | none => exact let ⟨a, e, _⟩ := spec_imp_exists ((F fresh).2.2.1 (.inl er)); ⟨a, e⟩
      | some r₀ =>
        cases ew : K.work with
        | none => exact let ⟨a, e, _⟩ := spec_imp_exists ((F fresh).2.2.1 (.inr (.inl ew))); ⟨a, e⟩
        | some w =>
          obtain ⟨x, o⟩ := h.run r₀ er
          obtain ⟨a, r, e, t⟩ := o.finish E L A row b
          have S := (F fresh).2.2.2 r₀ w a r er ew h.fixed.2.1 e
          obtain g | _ := a
          swap
          · exact let ⟨a, e, _⟩ := spec_imp_exists S; ⟨a, e⟩
          obtain ⟨en, w', hw, σ, g', d, hd, H⟩ := t g rfl
          cases ew.symm.trans hw
          exact let ⟨a, e, _⟩ := spec_imp_exists (S σ d g' h.fixed.2.2 hd H en); ⟨a, e⟩
    · have F := F (Array.repeat 32#usize 0#u8)
      cases er : K.run with
      | none => exact ⟨_, F.1 er⟩
      | some r => exact ⟨_, (F.2.1 r er).trans (waits r)⟩
  · have h := hosted_leads E W hH
    have row := h.fixed.1.toLoose
    have S := Keygen.Proof.grouping H row
    refine ⟨fun m => let ⟨_, _, e, _⟩ := h.next E W row m; ⟨_, e⟩, ?_, fun v hv e => ?_⟩
    · cases ev : H.relay with
      | none => exact let ⟨a, e, _⟩ := spec_imp_exists (S.1 ev); ⟨a, e⟩
      | some v =>
        obtain ⟨c, e, t⟩ := h.ends E W row ev
        cases c
        · exact let ⟨a, e, _⟩ := spec_imp_exists ((S.2 v _ ev e).1 rfl); ⟨a, e⟩
        · exact let ⟨a, e, _⟩ := spec_imp_exists ((S.2 v _ ev e).2 rfl (t rfl).1 (t rfl).2); ⟨a, e⟩
    · obtain ⟨c, e', t⟩ := h.ends E W row hv
      exact t (ok_eq (e'.symm.trans e))

end Refine.Frazil.Joined.Key
