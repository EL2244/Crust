import Refine.Frazil.Proof.Joined.Key.Run
import Refine.Frazil.Proof.Chained.Keygens
/-! # Key generation runs on -/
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

theorem ok_eq {α : Type} {a b : α} (h : Result.ok a = .ok b) : a = b := by simpa using h
/-- The run of a holder after a message. -/
structure On (aes : Cipher) (k : Keys) (K : keygen.Keygen) (r : Run) (x : Party) : Prop where
  reached : Reached aes x
  runs : Runs r x
  lays : Lays K.profile K.layout x.plan
  phase : x.stage = .Joined ∧ x.done = 0 ∨ (x.stage = .Sent ∨ x.stage = .Verdict ∧ x.done = rounds x.plan) ∧
    ∃ w ∈ K.work, ∃ σ h, Keygen.Holds σ K.profile x.done w h
structure InvOn (T : Profile → Prop) (aes : Cipher) (k : Keys) (K : keygen.Keygen) : Prop where
  fixed : Keygen.FitsOn T K ∧ Keygen.Same K k ∧ Serves k.terms K.profile
  waiting : ∀ y ∈ K.waiting, RunOk y.2 ∧ FlowOk y.2 ∧ Lays K.profile K.layout y.2 ∧ K.run = none
  run : ∀ r ∈ K.run, ∃ x, On aes k K r x
abbrev Inv := InvOn Listed
omit X in
theorem InvOn.ended (h : InvOn T aes k K) : InvOn T aes k (Keygen.ended K) :=
  ⟨h.fixed, fun _ a => (Option.not_mem_none _ a).elim, fun _ a => (Option.not_mem_none _ a).elim⟩
/-- How a step ends: the holder is ended, or it has joined or taken a reply. -/
def After (k : Keys) (K : keygen.Keygen) (b : Slice U8) (a : core.result.Result (alloc.vec.Vec U8) seed_engine.Abort) (K' : keygen.Keygen) : Prop :=
  K'.waiting = none ∧ K'.run = none ∨ (∃ out, a = .Ok out) ∧ K'.profile = K.profile ∧ K'.waiting = none ∧ (K.waiting.isSome ∨ K.waiting = none ∧
    ∃ r₀ r, K.run = some r₀ ∧ Run.take r₀ k b = .ok (.Ok (), r) ∧ Keygen.Serves K.profile K.layout r)
theorem waits (r : Run) : Run.waits_for_verdict r = .ok (decide (r.stage = .Verdict)) := by
  unfold Run.waits_for_verdict seed_engine.run.Stage.Insts.CoreCmpPartialEqStage.eq
  cases r.stage <;> simp [read_discriminant, seed_engine.run.Stage.read_discriminant]

section
variable (E : Engine) (L : Larger) (A : Real X aes) (Al : Aligns X.toSeedEngine) (hk : Either k)
include E L A
theorem inv_new (hk : Fit k) (st : Keygen.Starts) (p fresh) (old : Keygen.Older p) : ∃ a, keygen.Keygen.started p k fresh = .ok a ∧ ∀ K out, a = .Ok (K, out) → Inv aes k K := by
  obtain ⟨x, e, t⟩ := spec_imp_exists (planned_ok E L A.words p k.terms)
  obtain ⟨a, ea, ta⟩ := spec_imp_exists (st A.words p k fresh x old hk e)
  refine ⟨a, ea, ?_⟩
  rintro K out rfl
  obtain ⟨G, l⟩ | _ := x
  swap
  · cases ta
  dsimp only at ta
  split at ta
  · cases ta
  obtain ⟨K', _, s, ⟨⟩, f, sa, rfl, rfl, w, r, -⟩ := ta
  obtain ⟨-, et, a, b, c⟩ := t _ _ rfl
  exact ⟨⟨f, sa, et ▸ c.parties.2.2⟩, fun y hy => by rw [w] at hy; cases hy; exact ⟨a, b, c, r⟩, fun y hy => by rw [r] at hy; cases hy⟩
omit E L A in
/-- What a holder holds when it waits on the plan of the script. -/
theorem inv_waits {p G l s out} (t : OnAllSets p ∧ G.terms = k.terms ∧ RunOk G ∧ FlowOk G ∧ Lays p l G) (e : Keygen.plannedOn p k.terms = .ok (.Ok (G, l)))
    (w : Keygen.Waits p k G l s K out) : InvOn OnAllSets aes k K ∧ K.profile = p ∧
      ∃ s G, K.waiting = some (s, G) ∧ K.run = none ∧ Keygen.plannedOn p k.terms = .ok (.Ok (G, K.layout)) := by
  obtain ⟨rfl, rfl, wt, r⟩ := Chained.waits_facts w
  obtain ⟨u, et, a, b, c⟩ := t
  exact ⟨⟨⟨⟨u, w.1, w.2.2.2.1⟩, w.2.1, et ▸ c.parties.2.2⟩, fun y hy => by rw [wt] at hy; cases hy; exact ⟨a, b, c, r⟩, fun y hy => by rw [r] at hy; cases hy⟩,
    rfl, s, G, wt, r, e⟩
/-- The start by started or firm, from what it gives on the plan of the script. -/
theorem inv_opens {p fresh} (cv : Covered p) {m : Result (Keygen.Outcome (keygen.Keygen × alloc.vec.Vec U8))}
    (h : ∀ x, Keygen.plannedOn p k.terms = .ok x → m ⦃ r => r = .Err .Order ∨ Keygen.Opens p k fresh x r ⦄) :
    ∃ a, m = .ok a ∧ ∀ K out, a = .Ok (K, out) → InvOn OnAllSets aes k K ∧ K.profile = p ∧
      ∃ s G, K.waiting = some (s, G) ∧ K.run = none ∧ Keygen.plannedOn p k.terms = .ok (.Ok (G, K.layout)) := by
  obtain ⟨x, e, t⟩ := spec_imp_exists (plannedOn_ok E L A.words p k.terms cv)
  obtain ⟨a, ea, ta⟩ := spec_imp_exists (h x e)
  refine ⟨a, ea, ?_⟩
  rintro K out rfl
  obtain ⟨G, l⟩ | _ := x
  swap
  · rcases ta with ta | ta <;> cases ta
  obtain ⟨s, w, -⟩ := Chained.opens_waits (ta.resolve_left nofun)
  exact inv_waits (t _ _ rfl) e w
include hk
theorem sealed_opens (p fresh) {kems} (el : keygen.listed k kems = .ok true) (cv : Covered p) : ∃ a k', keygen.Keygen.sealed p k kems fresh = .ok (a, k') ∧ k'.terms = k.terms ∧ ∀ K out, a = .Ok (K, out) →
    InvOn OnAllSets aes k' K ∧ K.profile = p ∧ ∃ s G, K.waiting = some (s, G) ∧ K.run = none ∧ Keygen.plannedOn p k'.terms = .ok (.Ok (G, K.layout)) := by
  obtain ⟨x, e, t⟩ := spec_imp_exists (plannedOn_ok E L A.words p k.terms cv)
  let kid : Std.Array U8 64#usize := arr 64#usize (fix 64 (Keygen.standIn p k.terms))
  obtain ⟨⟨y, k'⟩, es, u⟩ := spec_imp_exists (E.sealedSalts k kid kid fresh)
  have tm : k'.terms = k.terms := by
    simp only [uncurry'] at u
    split at u
    exacts [by rw [u.2], by obtain ⟨_, _, -, rfl, -⟩ := u; rfl]
  obtain ⟨⟨a, k''⟩, ea, ta⟩ := spec_imp_exists (Keygen.Proof.sealed_listed A.words p none k kems fresh kid x y k' el (.inr ⟨rfl, hk⟩) e
    ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [Keygen.standIn, digest, Refine.Mldsa.read]))) es)
  refine ⟨a, k'', ea, ?_⟩
  simp only [uncurry'] at ta
  split at ta
  · exact ⟨by rw [ta.2], fun _ _ q => by cases ta.1.symm.trans q⟩
  obtain ⟨G, l⟩ | _ := x
  swap
  · exact ⟨by rw [ta.2], fun _ _ q => by cases ta.1.symm.trans q⟩
  obtain s | _ := y
  swap
  · exact ⟨by rw [ta.2, tm], fun _ _ q => by cases ta.1.symm.trans q⟩
  obtain ⟨rfl, K, out, rfl, w⟩ := ta
  refine ⟨tm, ?_⟩
  rintro _ _ ⟨⟩
  exact inv_waits (tm.symm ▸ t _ _ rfl) (tm.symm ▸ e) w
theorem new_opens (p fresh) (cv : Covered p) : ∃ a, keygen.Keygen.started p k fresh = .ok a ∧ ∀ K out, a = .Ok (K, out) → InvOn OnAllSets aes k K ∧ K.profile = p ∧
      ∃ s G, K.waiting = some (s, G) ∧ K.run = none ∧ Keygen.plannedOn p k.terms = .ok (.Ok (G, K.layout)) :=
  inv_opens E L A cv fun x e => spec_mono ((Keygen.Proof.startsOn_holds A.words).1 p none k fresh x (.inr ⟨rfl, hk⟩) e) fun _ t => by
    split at t
    exacts [.inl t, .inr t]
theorem starts_return (p kems fresh) (cv : Covered p) (cap : Keygen.Capped kems) :
    (∃ x, keygen.Keygen.new p k kems fresh = .ok x) ∧ ∃ x, keygen.Keygen.sealed p k kems fresh = .ok x := by
  have el := Keygen.Proof.listed_eq A.words k cap
  rw [Keygen.Proof.lists_holds A.words p k kems fresh cap]
  by_cases c : Keygen.Among k (owned kems.val)
  · rw [if_pos c]
    exact ⟨let ⟨a, e, _⟩ := new_opens E L A hk p fresh cv; ⟨a, e⟩,
      let ⟨_, _, e, _⟩ := sealed_opens E L A hk p fresh (by rw [el, decide_eq_true c]) cv; ⟨_, e⟩⟩
  · rw [if_neg c, keygen.Keygen.sealed, el, decide_eq_false c, bind_tc_ok, if_neg Bool.false_ne_true]
    exact ⟨⟨_, rfl⟩, _, rfl⟩
theorem firm_opens (fresh) : ∃ a, keygen.Keygen.firm k fresh = .ok a ∧ ∀ K out, a = .Ok (K, out) → InvOn OnAllSets aes k K ∧
    (K.profile.firm ∧ K.profile.f = k.terms.f) ∧ ∃ s G, K.waiting = some (s, G) ∧ K.run = none ∧ Keygen.plannedOn K.profile k.terms = .ok (.Ok (G, K.layout)) := by
  have S := (Keygen.Proof.startsOn_holds A.words).2.1 none k fresh (.inr ⟨rfl, hk⟩)
  by_cases c : ∃ p, Tabled p ∧ p.firm ∧ p.f = k.terms.f
  swap
  · exact ⟨_, S.1 c, fun _ _ e => by cases e⟩
  obtain ⟨p, a, b, d⟩ := c
  obtain ⟨y, e, t⟩ := inv_opens E L A (fun _ => firm_onAllSets a b) fun x e => spec_mono (S.2 p x a b d e) fun _ => .inr
  exact ⟨y, e, fun K out q => let ⟨u, v, w⟩ := t K out q; ⟨u, v ▸ ⟨b, d⟩, v ▸ w⟩⟩
include Al
theorem On.take {r₀ x} (h : On aes k K r₀ x) (b : Slice U8) (wet : x.take aes k (bytes b.val) ≠ .error .dry) :
    ∃ a r, Run.take r₀ k b = .ok (a, r) ∧ (a = .Ok () → ∃ x', Reached aes x' ∧ Runs r x' ∧ x'.plan = x.plan ∧ x'.stage = .Ready ∧
      Keygen.Serves K.profile K.layout r ∧ ∃ σ g, Keygen.Before aes K k r σ g ∧ Level.At g.level (r.done.val - 1)) := by
  obtain ⟨a, r, e, x', c1, c2, h', R', m⟩ := run_take E A.words A.cipher Al h.reached h.runs hk b wet
  refine ⟨a, r, c1, ?_⟩
  rintro rfl
  obtain _ | ⟨⟨⟩⟩ := e
  · cases m
  obtain ⟨e1, -, e3, e4⟩ := take_ok c2
  have d := R'.view.2.2.1
  refine ⟨x', h', R', e1, e3, serves E L A.words h' R' (e1 ▸ h.lays) e3, ?_⟩
  unfold Keygen.Before
  rcases e4 with ⟨s, e⟩ | ⟨s, e⟩ <;> rcases h.phase with ⟨s', z⟩ | ⟨s', w, hw, σ, g, H⟩
  · exact ⟨_, ⟨0, [], ⟨9, []⟩⟩, by rw [if_pos (by omega)]; exact ⟨rfl, rfl⟩, by rw [d, e, z]; exact ⟨rfl, by simp⟩⟩
  · rcases s' with s' | ⟨s', -⟩ <;> cases s.symm.trans s'
  · cases s.symm.trans s'
  · rw [d, e]; exact ⟨σ, g, by rw [if_neg (by omega)]; exact ⟨w, hw, H⟩, H.level.2, H.level.1.width.2⟩
theorem InvOn.next (h : InvOn T aes k K) (row : Loose K.profile) (b : Slice U8) (wet : KeyWet aes k K b) :
    ∃ a K', keygen.Keygen.step K k b = .ok (a, K') ∧ InvOn T aes k K' ∧ After k K b a K' := by
  have S := (Keygen.Proof.stepping A K k b ⟨row, h.fixed.1.2⟩ (on := none) (.inr ⟨rfl, hk⟩) hk.seeded').2 h.fixed.2.1 h.fixed.2.2
  have refused {e} (t : keygen.Keygen.step K k b ⦃ r K' => r = .Err e ∧ K' = Keygen.ended K ⦄) :
      ∃ a K', keygen.Keygen.step K k b = .ok (a, K') ∧ InvOn T aes k K' ∧ After k K b a K' :=
    let ⟨⟨a, K'⟩, e, t⟩ := spec_imp_exists t; ⟨a, K', e, t.2 ▸ h.ended, .inl (t.2 ▸ ⟨rfl, rfl⟩)⟩
  cases ew : K.waiting with
  | some y =>
    obtain ⟨s, G⟩ := y
    have S := S.1 s G ew
    obtain ⟨ok, fl, la, -⟩ := h.waiting _ ew
    split at S
    · exact refused S
    rename_i q eq
    have body : q.body.val.length < 2 ^ 32 := by
      unfold Keygen.requestOf at eq
      split at eq
      · split at eq <;> cases eq
        rename_i c; rw [c]; norm_num
      · cases eq
    let nothing : Slice U8 := (alloc.vec.Vec.new U8).deref
    obtain ⟨x, ex, m⟩ := spec_imp_exists (E.joins A.words k s q nothing G hk ok body)
    have S := S nothing x rfl ex
    obtain ⟨r, out⟩ | e := x
    swap
    · exact refused S
    obtain ⟨⟨a, K'⟩, e, ea, rfl⟩ := spec_imp_exists S
    refine ⟨a, _, e, ⟨h.fixed, nofun, ?_⟩, .inr ⟨⟨_, ea⟩, rfl, rfl, .inl (by simp [ew])⟩⟩
    rintro _ ⟨⟩
    cases es : Batch.start k s q (bytes nothing.val) G with
    | error _ => rw [es] at m; cases m
    | ok z =>
      rw [es] at m
      obtain ⟨e1, -, e3, e4⟩ := start_ok (x := z.1) (out := z.2) es
      exact ⟨z.1, .start k s q nothing G z.1 z.2 hk ok fl body es, m.1, e1 ▸ la, .inl ⟨e3, e4⟩⟩
  | none =>
    cases er : K.run with
    | none => exact refused ((S.2 ew).1 er)
    | some r₀ =>
      obtain ⟨x, o⟩ := h.run r₀ er
      obtain ⟨a, r, e, t⟩ := o.take E L A Al hk b ((wet r₀ er).1 x o.reached o.runs)
      have et := e
      have S := (S.2 ew).2 r₀ a r er e
      obtain ⟨⟨⟩⟩ | _ := a
      swap
      · exact refused S
      obtain ⟨x', h', R', e1, e3, sv, σ, g, bf, lv⟩ := t rfl
      have S := S.2 σ g bf sv
      split at S
      · exact refused S
      rename_i g' r' eb
      have d := R'.view.2.2.1
      obtain ⟨gs, eg, ok, -⟩ := between_meets row h.fixed.1.2.1 (fun c => by
        simpa [Keygen.points, Keygen.residues] using (sv.1 (K.layout.gamma.2, 128) (by simp [c, Keygen.reads])).1) lv eb
      obtain ⟨y, hy, Ry, sa, sy, -⟩ := gifts L gs h' R' (e1 ▸ o.lays) e3 (d ▸ ok)
      rw [← show r' = _ from eg] at Ry
      obtain ⟨a, r'', c, y', c1, c2, hy', Ry', m⟩ := run_send E A.words A.cipher Al hy Ry hk ((wet r₀ er).2 r σ g _ y e bf eb hy Ry)
      have S := S a r'' c1
      obtain out | _ := a
      swap
      · exact refused S
      obtain ⟨⟨a, K'⟩, e, ea, w, rfl, H⟩ := spec_imp_exists S
      refine ⟨a, _, e, ⟨h.fixed, fun z hz => (Option.not_mem_none _ (ew ▸ hz)).elim, ?_⟩, .inr ⟨⟨_, ea⟩, rfl, ew, .inr ⟨ew, r₀, r, er, et, sv⟩⟩⟩
      rintro _ ⟨⟩
      obtain _ | c := c
      · cases m
      obtain ⟨s1, s2⟩ := send_ok c2
      have pl : y'.plan = x.plan := (s1.1.trans sa.1).trans e1
      have dn : y'.done = r.done.val := (s1.2.2.trans sa.2.2).trans d.symm
      exact ⟨y', hy', Ry', pl ▸ o.lays, .inr ⟨s2.imp_right fun t => ⟨t.1, by rw [s1.2.2, s1.1]; exact t.2⟩, w, rfl, σ, g', dn ▸ H⟩⟩
theorem Inv.step (_sp : Keygen.Steps) (h : Inv aes k K) (b : Slice U8) (wet : KeyWet aes k K b) :
    ∃ a K', keygen.Keygen.step K k b = .ok (a, K') ∧ Inv aes k K' ∧ After k K b a K' := InvOn.next E L A Al hk h h.fixed.1.1.toLoose b wet
omit Al hk
theorem On.finish {r₀ x} (h : On aes k K r₀ x) (hp : Loose K.profile) (b : Slice U8) : ∃ a r, Run.finish r₀ b = .ok (a, r) ∧ ∀ g, a = .Ok g →
    Keygen.Ends K.layout r ∧ ∃ w ∈ K.work, ∃ σ h, ∃ d ≥ 3, Keygen.Holds σ K.profile d w h := by
  obtain ⟨a, r, e, h', R', m⟩ := run_finish E A.words h.reached h.runs b
  refine ⟨a, r, e, ?_⟩
  rintro g rfl
  generalize ef : x.finish (bytes b.val) = z at *
  obtain ⟨_ | d, x'⟩ := z
  · cases m
  obtain ⟨s, s', e1, -, e3⟩ := finish_ok ef
  rcases h.phase with ⟨t, -⟩ | ⟨t | ⟨-, t⟩, w, hw, σ, g, H⟩
  · cases s.symm.trans t
  · cases s.symm.trans t
  exact ⟨ends E L A.words h' R' (e1 ▸ h.lays) hp s' (by rw [e3, e1, t]), w, hw, σ, g, _, by have := h.lays.rounds; omega, H⟩
end


end Refine.Frazil.Joined.Key
