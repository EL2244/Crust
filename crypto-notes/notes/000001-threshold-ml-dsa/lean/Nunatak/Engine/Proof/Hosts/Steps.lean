import Nunatak.Engine.Proof.Hosts.Good
/-! # The structural invariant along a step of the engine, proved once for all operations

`Ops.KeepsGood` is the contract that a host's operations meet: the forger's oracle call, the dealer and the taking of a part
or a body keep `Good` on live results; the read of seeds changes nothing but keys and slips; and the taking of a body is
given, when the other signer is honest, the body that the other run sent next. `engineWith_good` proves that the engine over
operations that meet the contract keeps `Good` on live results: the steps that start, join and adopt a run, route a body,
fail a run, show a name, sign and show a link key are proved here once. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section Steps
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- The state changes only in its keys and slips, and slips only grow. -/
def RState.Frame (z z' : RState F M) : Prop :=
  z'.runs = z.runs ∧ z'.names = z.names ∧ z'.read = z.read ∧ z'.kept = z.kept ∧ z'.settled = z.settled ∧
    z'.index = z.index ∧ z.slips <+: z'.slips

@[simp] theorem RState.named_runs (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).runs = z.runs := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
@[simp] theorem RState.named_kept (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).kept = z.kept := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem RState.named_names (z : RState F M) (rq : Request) (sd : Sid) : (rq, sd) ∈ (z.named rq sd).names := by
  unfold RState.named; split_ifs <;> simp
theorem RState.live_of_named {z : RState F M} {rq : Request} {sd : Sid} (h : (z.named rq sd).Live) : z.Live := by
  unfold RState.Live at *; have := RState.slips_named z rq sd; rw [h] at this; exact List.prefix_nil.1 this
theorem RState.Frame.good {c : Corruption} {z z' : RState F M} (h : z.Frame z') (hz : z.Good c) : z'.Good c :=
  hz.congr h.1 h.2.1 (h.2.2.1 ▸ fun _ x => x) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
theorem RState.Frame.live {z z' : RState F M} (h : z.Frame z') (hz : z'.Live) : z.Live := by
  unfold RState.Live at *; have := h.2.2.2.2.2.2; rw [hz] at this; exact List.prefix_nil.1 this

/-- **The contract on operations** for the structural invariant. -/
structure Ops.KeepsGood (c : Corruption) (o : Ops F M W Q R σ) : Prop where
  ora : ∀ y z s, z.Good c → Leaves (fun r => r.2.1.Live → r.2.1.Good c) (o.ora y (z, s))
  seeds : ∀ rq sd z s, Leaves (fun r => z.Frame r.2.1) (o.seeds rq sd (z, s))
  deal : ∀ rq t₁ t₂ z s, z.Good c → Leaves (fun r => r.2.1.Live → r.2.1.Good c) (o.deal rq t₁ t₂ (z, s))
  part : ∀ i r rq sd x mac z s, z.Good c → z.runs[i]? = some r → r.request = some rq → r.sid = some sd →
    r.st.part = none → r.st.failed = false →
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) (o.part i r rq sd x mac (z, s))
  take : ∀ i r b z s, z.Good c → z.runs[i]? = some r →
    (∀ rq, r.request = some rq → ¬ c.At rq.plan.roles (roleOf (1 - r.me)) →
      ∃ r' ∈ z.runs, r'.me = 1 - r.me ∧ r'.sid = r.sid ∧ r'.st.mine[r.st.theirs.length]? = some b) →
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) (o.take i r b (z, s))

/-- **The structural invariant along a step**, for operations that meet the contract. -/
theorem engineWith_good (c : Corruption) (o : Ops F M W Q R σ) (ho : o.KeepsGood c) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M)
    (z : RState F M) (s : σ) (hz : z.Good c) :
    Leaves (fun r => r.2.1.Live → r.2.1.Good c) (engineWith c o x (z, s)) := by
  rcases x with y | x
  · exact ho.ora y z s hz
  cases x with
  | start plan =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => leaves_pure fun hl => ?_
      have h1 := (hz.slip .fresh (∃ r ∈ z.runs, r.own = n)).congr rfl rfl (z' := (z.slip .fresh _).reads plan)
        (fun _ x => List.mem_append_left _ x) rfl rfl rfl
      have hfresh := (RState.live_of_slip (z := z) (k := .fresh) (b := ∃ r ∈ z.runs, r.own = n) hl).1
      refine h1.addRun _ ?_ ⟨rfl, hg.1, hg.2.1⟩ (fun o ho' => by simpa [RState.reads] using (hg.2.2 o ho').1) ⟨rfl, rfl, rfl, rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩
        (fun _ h => by simp at h)
      simp only [RState.reads, RState.slip_runs, List.mem_map, not_exists, not_and]
      exact fun r hr e => hfresh ⟨r, hr, e⟩
    · exact leaves_pure fun _ => hz
  | join plan n₁ =>
    show Leaves _ (if _ then _ else _)
    split_ifs with hg
    · refine leaves_bind_all _ fun n => leaves_bind_all _ fun p => ?_
      obtain ⟨sd, s'⟩ := p
      refine leaves_bind_of (ho.seeds _ _ _ s') fun q hq => ?_
      obtain ⟨seed, z', s''⟩ := q
      refine leaves_pure fun hl => ?_
      have hl' : z'.Live := hl
      have hl1 := hq.live hl'
      have hf := (RState.live_of_slip (RState.live_of_named hl1)).1
      have g' := hq.good ((hz.slip _ _).named _ _ hl1)
      refine g'.addRun _ ?_ ⟨rfl, hg.1, hg.2.1⟩ ?_ ⟨rfl, rfl, rfl, rfl⟩ ⟨fun h => by simp at h, fun h => by simp at h⟩ ?_
      · rw [hq.1]; simp only [RState.named_runs, RState.slip_runs, List.mem_map, not_exists, not_and]
        exact fun r hr e => hf ⟨r, hr, e⟩
      · intro o ho'; rw [hq.2.2.2.1]; simpa using (hg.2.2 o ho').1
      · intro sd' hsd'
        simp only [Option.some.injEq] at hsd'; subst hsd'
        refine ⟨⟨plan, n₁, n⟩, by simp [Run.request], ?_⟩
        rw [hq.2.1]; exact RState.named_names _ _ _
    · exact leaves_pure fun _ => hz
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs with hg
      · refine leaves_bind_all _ fun p => ?_
        obtain ⟨sd, s'⟩ := p
        refine leaves_bind_of (ho.seeds _ _ _ s') fun q hq => ?_
        obtain ⟨seed, z', s''⟩ := q
        refine leaves_pure fun hl => ?_
        have hl' : z'.Live := hl
        have hl1 := hq.live hl'
        have g' := hq.good (hz.named _ _ hl1)
        refine g'.nameRun (by rw [hq.1, RState.named_runs]; exact hr)
          (hz.otherName r (List.mem_of_getElem? hr) hg.2) n₂ sd ⟨⟨r.plan, r.own, n₂⟩, ?_, ?_⟩
        · simp [Run.request, hg.1]
        · rw [hq.2.1]; exact RState.named_names _ _ _
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs
    · exact ho.deal _ _ _ _ _ hz
    · exact leaves_pure fun _ => hz
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hg
        · exact ho.part _ _ _ _ _ _ _ _ hz hr hrq hsd hg.1 (by simpa using hg.2.1)
        · exact leaves_pure fun _ => hz
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
  | body i b =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq hrq
        split_ifs with hc
        · refine ho.take _ _ _ _ _ hz hr fun rq' hrq' hn => ?_
          rw [hrq] at hrq'; cases hrq'; exact absurd hc hn
        · exact leaves_pure fun _ => hz
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        split_ifs with hc
        · exact leaves_pure fun _ => hz
        · split
          · rename_i r' hr'
            split
            · rename_i b hb
              split_ifs with hgs
              · have hp := List.find?_some hr'
                simp only [decide_eq_true_eq] at hp
                exact ho.take _ _ _ _ _ hz hr fun _ _ _ =>
                  ⟨r', List.mem_of_find?_eq_some hr', hp.1, hp.2.trans hsd.symm, hb⟩
              · exact leaves_pure fun _ => hz.failRun hr
            · exact leaves_pure fun _ => hz
          · exact leaves_pure fun _ => hz
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
  | sign x =>
    cases x
    all_goals first
      | exact leaves_pure fun _ => hz
      | exact leaves_map _ (leaves_true (fun _ _ => hz) _)
  | spoil i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split_ifs
      · exact leaves_pure fun _ => hz.failRun hr
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
  | view i => exact leaves_pure fun _ => hz
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · refine leaves_bind_of (ho.seeds _ _ _ s) fun q hq => ?_
        obtain ⟨seed, z', s'⟩ := q
        exact leaves_pure fun _ => hq.good hz
      · exact leaves_pure fun _ => hz
    · exact leaves_pure fun _ => hz
end Steps
end Nunatak.Engine
