import Refine.MoulinMajorityFull.Proof.ClaimTieTask
import Refine.MoulinMajorityFull.Proof.RelayLayer
import MoulinMajority.Proof.Approvals.Plan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup}

section
variable {Q α β σ : Type} {R : Q → Type}
def Leafs (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Leafs P (k b)
  | .ask _ k => ∀ r, Leafs P (k r)
theorem leafs_pure {P : α → Prop} {a : α} (h : P a) : Leafs P (pure a : Prog Q R α) := h
theorem leafs_any (p : Prog Q R α) : Leafs (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask _ k ih => exact ih
theorem Leafs.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leafs P p)
    (hf : ∀ a, P a → Leafs P' (f a)) : Leafs P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask _ k ih => exact fun b => ih b (h b)
theorem leafs_bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leafs P' (f a)) :
    Leafs P' (p >>= f) := (leafs_any p).bind fun a _ => hf a
theorem Leafs.map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leafs P p)
    (hf : ∀ a, P a → P' (f a)) : Leafs P' (f <$> p) := by
  induction p with
  | ret a => exact hf a h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask _ k ih => exact fun b => ih b (h b)
theorem leafs_map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hf : ∀ a, P' (f a)) : Leafs P' (f <$> p) :=
  (leafs_any p).map fun a _ => hf a
theorem Leafs.path {P : α → Prop} {p : Prog Q R α} (h : Leafs P p) {act : (x : Q) → σ → R x → σ → Prop} {z z' : σ} {b : α}
    (hp : Approvals.Path act p z b z') : P b := by
  induction p generalizing z with
  | ret a => obtain ⟨rfl, -⟩ := hp; exact h
  | draw _ k ih => obtain ⟨c, hc⟩ := hp; exact ih c (h c) hc
  | ask _ k ih => obtain ⟨y, z1, -, hc⟩ := hp; exact ih y (h y) hc
end

def RunPack (s : St G) (e : RunOf G) : Prop :=
  (e.kind = 2 ∨ e.kind = 5 → (e.parts.getD 1 [] = [4] ↔ e.slots ≠ 0)) ∧ (e.kind ≠ 2 ∧ e.kind ≠ 5 → e.slots = 0) ∧
    (e.passed = true → e.slots ≠ 0) ∧ (e.kind = 2 → e.passed = true → packedPassAt ≤ e.round) ∧
    (e.kind = 2 → e.slots ≠ 0 → e.passed = false →
      e.round ≤ packedPassAt ∧ (e.round = packedPassAt → ∃ t ∈ e.task s, e.party ∈ t.signers)) ∧
    (e.kind = 5 → e.slots ≠ 0 → e.passed = true) ∧
    (e.slots ≠ 0 → (e.slots, e.w) = sizeOf e.parts ∧ PackFits (G := G) s.committees e.parts)
def ReadyPack (s : St G) (rd : ReadyOf G) : Prop :=
  (rd.parts.getD 1 [] = [4] ↔ rd.slots ≠ 0) ∧ (rd.passed = true ↔ rd.slots ≠ 0) ∧
    (rd.slots ≠ 0 → (rd.slots, rd.w) = sizeOf rd.parts ∧ PackFits (G := G) s.committees rd.parts)
def PacksKept (s : St G) : Prop :=
  ∀ h p, s.procs h = some p → (∀ e ∈ p.runs, RunPack s e.2) ∧ ∀ rd ∈ p.ready, ReadyPack s rd.2
theorem RunPack.wire_one {s : St G} {e : RunOf G} (h : RunPack s e) : e.wire = 1 ↔ e.round = 1 := by
  unfold RunOf.wire
  split_ifs with c
  · have := h.2.2.2.1 c.1 c.2
    unfold packedPassAt at this
    constructor <;> intro <;> omega
  · exact Iff.rfl

theorem RunOf.task_eq {r r' : RunOf G} (s : St G) (hp : r'.parts = r.parts) (hs : r'.slots = r.slots) (hw : r'.w = r.w)
    (hpa : r'.passed = r.passed) : r'.task s = r.task s := by
  unfold RunOf.task; rw [hp, hs, hw, hpa]
theorem RunPack.congr {s s' : St G} {e : RunOf G} (hr : s'.committees = s.committees) (h : RunPack s e) : RunPack s' e := by
  have e1 : e.task s' = e.task s := by unfold RunOf.task St.committeeBy; rw [hr]
  unfold RunPack at h ⊢
  rw [e1, hr]; exact h
theorem ReadyPack.congr {s s' : St G} {rd : ReadyOf G} (hr : s'.committees = s.committees) (h : ReadyPack s rd) : ReadyPack s' rd := by
  unfold ReadyPack at h ⊢
  rw [hr]; exact h
theorem RunPack.same {s : St G} {r r' : RunOf G} (h : RunPack s r) (hk : r'.kind = r.kind) (hse : r'.party = r.party)
    (hp : r'.parts = r.parts) (hs : r'.slots = r.slots) (hw : r'.w = r.w) (hpa : r'.passed = r.passed)
    (hf : r'.round = r.round) : RunPack s r' := by
  unfold RunPack at h ⊢
  rw [RunOf.task_eq s hp hs hw hpa, hk, hse, hp, hs, hw, hpa, hf]
  exact h
theorem RunPack.moved {s : St G} {r r' : RunOf G} (h : RunPack s r) (hk : r'.kind = r.kind) (hse : r'.party = r.party)
    (hp : r'.parts = r.parts) (hs : r'.slots = r.slots) (hw : r'.w = r.w) (hpa : r'.passed = r.passed)
    (hf : r.kind = 2 → (r.passed = true → packedPassAt ≤ r'.round) ∧ (r.slots ≠ 0 → r.passed = false →
      r'.round ≤ packedPassAt ∧ (r'.round = packedPassAt → ∃ t ∈ r.task s, r.party ∈ t.signers))) :
    RunPack s r' := by
  unfold RunPack at h ⊢
  rw [RunOf.task_eq s hp hs hw hpa, hk, hse, hp, hs, hw, hpa]
  exact ⟨h.1, h.2.1, h.2.2.1, fun k p => (hf k).1 p, fun k sl p => (hf k).2 sl p, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem RunPack.pass {s : St G} {r : RunOf G} (h : RunPack s r) (sl : r.slots ≠ 0) :
    RunPack s { r with round := packedPassAt, passed := true } :=
  ⟨h.1, h.2.1, fun _ => sl, fun _ _ => le_rfl, fun _ _ p => by simp at p, fun _ _ => rfl, h.2.2.2.2.2.2⟩
theorem RunPack.next {s : St G} {r r' : RunOf G} (h : RunPack s r) (hk : r'.kind = r.kind) (hse : r'.party = r.party)
    (hp : r'.parts = r.parts) (hs : r'.slots = r.slots) (hw : r'.w = r.w) (hpa : r'.passed = r.passed)
    (n1 : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed = true ∧ r.round = packedPassAt ∧ ∃ t ∈ r.task s, r.party ∈ t.signers))
    (n2 : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed = true ∧ r.round + 1 = packedPassAt ∧ ¬ ∃ t ∈ r.task s, r.party ∈ t.signers)) :
    RunPack s { r' with round := r.round + 1 } := by
  refine h.moved (r' := { r' with round := r.round + 1 }) hk hse hp hs hw hpa fun k2 => ⟨fun p => ?_, fun sl p => ?_⟩
  · have := h.2.2.2.1 k2 p; show packedPassAt ≤ r.round + 1; omega
  · obtain ⟨a1, a2⟩ := h.2.2.2.2.1 k2 sl p
    show r.round + 1 ≤ packedPassAt ∧ (r.round + 1 = packedPassAt → _)
    have n18 : r.round ≠ packedPassAt := fun e => n1 ⟨k2, sl, by simp [p], e, a2 e⟩
    refine ⟨by omega, fun e => by_contra fun nk => n2 ⟨k2, sl, by simp [p], e, nk⟩⟩
theorem ReadyPack.of_run {s : St G} {r : RunOf G} (h : RunPack s r) (k : r.kind = 2) (f : r.round = readyAt)
    {rd : ReadyOf G} (hp : rd.parts = r.parts) (hs : rd.slots = r.slots) (hw : rd.w = r.w) (hpa : rd.passed = r.passed) :
    ReadyPack s rd := by
  unfold ReadyPack; rw [hp, hs, hw, hpa]
  refine ⟨h.1 (.inl k), ⟨h.2.2.1, fun sl => ?_⟩, h.2.2.2.2.2.2⟩
  by_contra p
  have := (h.2.2.2.2.1 k sl (by simpa using p)).1
  unfold readyAt packedPassAt at *; omega
theorem RunPack.of_ready {s : St G} {rd : ReadyOf G} (h : ReadyPack s rd) {e : RunOf G} (k : e.kind = 5)
    (hp : e.parts = rd.parts) (hs : e.slots = rd.slots) (hw : e.w = rd.w) (hpa : e.passed = rd.passed) : RunPack s e := by
  unfold RunPack; rw [hp, hs, hw, hpa, k]
  exact ⟨fun _ => h.1, fun u => absurd rfl u.2, h.2.1.1, fun u => absurd u (by decide), fun u => absurd u (by decide),
    fun _ sl => h.2.1.2 sl, h.2.2⟩

def RunSame (s : St G) (e e' : ℕ × RunOf G) : Prop :=
  e'.1 = e.1 ∧ e'.2.kind = e.2.kind ∧ e'.2.party = e.2.party ∧ e'.2.parts = e.2.parts ∧ e'.2.storedUnder = e.2.storedUnder ∧
    e'.2.slots = e.2.slots ∧ (RunParts e.2 → RunParts e'.2) ∧ (e.2.slots = 0 → e'.2.passed = e.2.passed) ∧
    (RunPack s e.2 → RunPack s e'.2)
theorem RunSame.refl (s : St G) (e : ℕ × RunOf G) : RunSame s e e := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl, id⟩
def RunNew (s : St G) (h : Party G) (p : Proc G) (x : Public) (z : Shown) (e : ℕ × RunOf G) : Prop :=
  ∃ (d : Bytes) (new : Bool) (m : Option Bytes) (y : TaskOf), x = (if new then .join d else .start d) ∧
    z = .started (some (p.number, e.1)) m ∧ readTask d = some y ∧ s.partyFor h p new y = some e.2.party ∧
    e.2.kind = (if new then 4 else if y.kind = 4 then 2 else y.kind) ∧ e.2.parts = (decodeParts d).getD [] ∧ e.2.committee = y.committee ∧ e.2.new = y.new ∧
    (y.kind ≠ 4 → e.2.slots = 0) ∧ (e.2.origin = if new then y.keyShare else []) ∧ e.2.passed = false ∧
    RunPack s e.2
def ReadyFrom (s : St G) (p p' : Proc G) : Prop := ∀ rd ∈ p'.ready, rd ∈ p.ready ∨ ∃ e ∈ p.runs, rd.2.slots = e.2.slots ∧
  rd.2.passed = e.2.passed ∧ (RunPack s e.2 → ReadyPack s rd.2)
structure AskPost (s : St G) (h : Party G) (p : Proc G) (x : Public) (z : Shown) (s' : St G) : Prop where
  committees : s'.committees = s.committees
  others : ∀ h', h' ≠ h → s'.procs h' = s.procs h'
  stored : s'.stored = s.stored ∨ ∃ e ∈ p.runs, (e.2.kind = 1 ∨ e.2.kind = 4) ∧ ¬ s.Has h e.2.storedUnder ∧
    ∃ y : KeptShare G, y.host = h ∧ y.party = e.2.party ∧ y.committee = e.2.storedUnder ∧ s'.stored = y :: s.stored
  proc : ∃ p', s'.procs h = some p' ∧ p'.number = p.number ∧ p.started ≤ p'.started ∧
    (∀ e' ∈ p'.runs, (∃ e ∈ p.runs, RunSame s e e') ∨ e'.2.kind = 5 ∧ (∃ rd ∈ p.ready, e'.2.slots = rd.2.slots ∧
      e'.2.passed = rd.2.passed ∧ (ReadyPack s rd.2 → RunPack s e'.2)) ∨ RunNew s h p x z e') ∧
    ∀ d y m, x = .start d ∨ x = .join d → z = .started (some y) m → y.2 = p.started + 1 ∧ p'.started = p.started + 1
  ready : ∀ p', s'.procs h = some p' → ReadyFrom s p p'

variable {s : St G} {h : Party G} {p : Proc G}
def NoStart (x : Public) (z : Shown) : Prop := ∀ d y m, x = .start d ∨ x = .join d → z ≠ .started (some y) m
theorem askPost_put {x z} {p' : Proc G} (hz : NoStart x z) (hn : p'.number = p.number) (hs : p'.started = p.started)
    (hr : ∀ e' ∈ p'.runs, ∃ e ∈ p.runs, RunSame s e e')
    (hd : ReadyFrom s p p' := by first | exact fun _ a => .inl a | exact fun _ a => .inl (List.mem_filter.1 a).1 | exact fun _ a => absurd a List.not_mem_nil) :
    AskPost s h p x z (s.put h p') :=
  ⟨rfl, fun h' e => by simp [St.put, update_of_ne e], .inl rfl, ⟨p', by simp [St.put], hn, hs.ge, fun e' he => .inl (hr e' he),
    fun d y m a b => absurd b (hz d y m a)⟩, fun _ e => by simp only [St.put, update_self, Option.some.injEq] at e; exact e ▸ hd⟩
theorem askPost_same {x z} (hp : s.procs h = some p) (hz : NoStart x z) : AskPost s h p x z s :=
  ⟨rfl, fun _ _ => rfl, .inl rfl, ⟨p, hp, rfl, le_rfl, fun e he => .inl ⟨e, he, .refl s e⟩, fun d y m a b => absurd b (hz d y m a)⟩,
    fun _ e _ a => .inl (Option.some.inj (e.symm.trans hp) ▸ a)⟩
theorem askPost_drop {x z} (hz : NoStart x z) (o : ℕ) : AskPost s h p x z (s.put h (p.dropOwner o)) :=
  askPost_put hz rfl rfl fun e he => ⟨e, (List.mem_filter.1 he).1, .refl s e⟩
theorem noStart_step {b c q φ z} : NoStart (.step b c q φ) z := fun _ _ _ a => by rcases a with a | a <;> cases a
theorem noStart_no {x} : NoStart x no := fun _ _ _ _ a => by cases a

def Heard (r r' : RunOf G) : Prop := r'.kind = r.kind ∧ r'.party = r.party ∧ r'.parts = r.parts ∧ r'.committee = r.committee ∧
  r'.new = r.new ∧ r'.round = r.round ∧ r'.slots = r.slots ∧ r'.origin = r.origin ∧ r'.passed = r.passed ∧ r'.w = r.w
theorem Heard.parts {r r' : RunOf G} (a : Heard r r') (u : RunParts r) : RunParts r' := by
  unfold RunParts; rw [a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.2.2.1]; exact u
theorem Heard.home {r r' : RunOf G} (a : Heard r r') : r'.storedUnder = r.storedUnder := by
  unfold RunOf.storedUnder; rw [a.1, a.2.2.2.1, a.2.2.2.2.1]
theorem heard_keyed (r : RunOf G) (c q : Bytes) : Heard r (r.keyed c q) := by
  unfold RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem digest_ends (r : RunOf G) (c : Bytes) : Leafs (Heard r) (r.digest c) := by
  unfold RunOf.digest
  split_ifs <;> exact leafs_bind fun _ => leafs_bind fun _ => leafs_pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem RunPack.heard {s : St G} {r0 r : RunOf G} (h : RunPack s r0) (hh : Heard r0 r) : RunPack s r :=
  h.same hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.1

theorem ite_both {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : c → P a) (hb : ¬ c → P b) :
    P (if c then a else b) := by
  split
  exacts [ha ‹_›, hb ‹_›]
def Posted (s : St G) (h : Party G) (p : Proc G) (x : Public) (a : Shown × St G) : Prop := AskPost s h p x a.1 a.2
theorem after_post {n : ℕ} {r0 r : RunOf G} (he : (n, r0) ∈ p.runs) (hh : Heard r0 r)
    (hst : (r0.kind = 1 ∨ r0.kind = 4) ∧ r0.round = storesAt r0.kind → ¬ s.Has h r0.storedUnder) (f : Fault) (key c q : Bytes)
    (y : Option Bytes) (b : Handle) (φ : ℕ) :
    AskPost s h p (.step b c q φ) (s.after h p f n r key c q y).1 (s.after h p f n r key c q y).2 := by
  have hsub : ∀ e' ∈ drop' p.runs n, ∃ e ∈ p.runs, RunSame s e e' := fun e he => ⟨e, (List.mem_filter.1 he).1, .refl s e⟩
  have hassoc : ∀ r' : RunOf G, r'.kind = r.kind → r'.party = r.party → r'.parts = r.parts → r'.storedUnder = r.storedUnder → r'.slots = r.slots →
      (RunParts r → RunParts r') → (r.slots = 0 → r'.passed = r.passed) → (RunPack s r → RunPack s r') →
      ∀ e' ∈ assoc p.runs n r', ∃ e ∈ p.runs, RunSame s e e' := by
    intro r' a1 a2 a3 a4 a5 a6 a7 a8 e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨(n, r0), he, rfl, a1.trans hh.1, a2.trans hh.2.1, a3.trans hh.2.2.1, a4.trans hh.home, a5.trans hh.2.2.2.2.2.2.1,
        fun u => a6 (hh.parts u), fun u => (a7 (hh.2.2.2.2.2.2.1.trans u)).trans hh.2.2.2.2.2.2.2.2.1, fun u => a8 (u.heard hh)⟩
    · exact ⟨e', (List.mem_filter.1 he').1, .refl s e'⟩
  have hstore : ∀ {z} {p' : Proc G}, (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind →
      AskPost s h p (.step b c q φ) z (s.put h p') → AskPost s h p (.step b c q φ) z
        (({ s with stored := ⟨r.party, r.storedUnder, r.transcript, h, r.rho, r.t, key⟩ :: s.stored } : St G).put h p') := by
    intro z p' a u
    rw [hh.1, hh.2.2.2.2.2.1] at a
    exact ⟨rfl, u.others, .inr ⟨(n, r0), he, a.1, hst a, _, rfl, hh.2.1, hh.home, rfl⟩, u.proc, u.ready⟩
  cases y with
  | none => exact askPost_drop noStart_step _
  | some m =>
    show Posted s h p (.step b c q φ) (s.after h p f n r key c q (some m))
    unfold St.after
    dsimp only
    repeat' refine ite_both (P := Posted s h p (.step b c q φ)) (fun _ => ?_) fun _ => ?_
    all_goals first
      | exact askPost_drop noStart_step _
      | exact askPost_put noStart_step rfl rfl hsub
      | exact askPost_put noStart_step rfl rfl hsub fun rd a =>
          (List.mem_cons.1 a).elim (fun u => by
            subst u
            exact .inr ⟨(n, r0), he, hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1, fun v => ReadyPack.of_run (v.heard hh)
              ‹r.kind = 2 ∧ r.round = readyAt›.1 ‹r.kind = 2 ∧ r.round = readyAt›.2 rfl rfl rfl rfl⟩) .inl
      | exact askPost_put noStart_step rfl rfl (fun e he => absurd he List.not_mem_nil)
      | exact hstore ‹_› (askPost_drop noStart_step _)
      | exact hstore ‹_› (askPost_put noStart_step rfl rfl (hassoc _ rfl rfl rfl rfl rfl id (fun _ => rfl)
          fun u => u.moved rfl rfl rfl rfl rfl rfl fun k => absurd k (by
            rcases ‹(r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind›.1 with v | v <;> omega)))
      | exact askPost_put noStart_step rfl rfl (hassoc _ rfl rfl rfl rfl rfl id (fun z => absurd z ‹r.kind = 2 ∧ r.slots ≠ 0 ∧ _›.2.1)
          fun u => u.pass ‹r.kind = 2 ∧ r.slots ≠ 0 ∧ _›.2.1)
      | exact askPost_put noStart_step rfl rfl (hassoc _ (by dsimp only; split <;> rfl) (by dsimp only; split <;> rfl)
          (by dsimp only; split <;> rfl) (by unfold RunOf.storedUnder; dsimp only; split <;> rfl) (by dsimp only; split <;> rfl)
          (by unfold RunParts; dsimp only; split <;> exact id) (fun _ => by dsimp only; split <;> rfl)
          fun u => u.next (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
            (by split <;> rfl) ‹_› ‹_›)

theorem mem_of_lookup_side {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} {a : κ} {v : ν} (e : l.lookup a = some v) :
    (a, v) ∈ l := by
  induction l with
  | nil => simp at e
  | cons x l ih =>
    obtain ⟨b, w⟩ := x
    by_cases u : a = b
    · subst u; simp [List.lookup] at e; subst e; exact List.mem_cons_self
    · have hb : (a == b) = false := by simp [u]
      simp only [List.lookup, hb] at e
      exact List.mem_cons_of_mem _ (ih e)

theorem step_ends (hp : s.procs h = some p) (f : Fault) (c : ℕ) (b : Handle) (cm pr : Bytes) (φ : ℕ) :
    Leafs (fun a => AskPost s h p (.step b cm pr φ) a.1 a.2) (s.step h p f c b cm pr φ) := by
  unfold St.step
  split
  · exact leafs_pure (askPost_same hp noStart_step)
  · next r e =>
    have he : (b.2, r) ∈ p.runs := by
      split_ifs at e
      exact mem_of_lookup_side e
    by_cases a1 : r.wire ≠ φ
    · rw [if_pos a1]; exact leafs_pure (askPost_same hp noStart_step)
    rw [if_neg a1]
    by_cases a2 : (r.kind = 1 ∨ r.kind = 4) ∧ φ = storesAt r.kind ∧ (f.taken ∨ ¬ f.writes ∨ s.Has h r.storedUnder)
    · rw [if_pos a2]; exact leafs_pure (askPost_drop noStart_step _)
    rw [if_neg a2]
    have hst : (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind → ¬ s.Has h r.storedUnder := fun a u =>
      a2 ⟨a.1, by rw [← not_not.1 a1, RunOf.wire, if_neg (by omega)]; exact a.2, .inr (.inr u)⟩
    refine leafs_bind fun _ => leafs_bind fun y => ?_
    have tail : ∀ r', Heard r r' → ∀ (K : Dn G Bytes), Leafs (fun a => AskPost s h p (.step b cm pr φ) a.1 a.2)
        (K >>= fun key => pure (s.after h p f b.2 r' key cm pr y)) := fun r' hr K =>
      leafs_bind fun key => leafs_pure (after_post he hr hst f key cm pr y b φ)
    have hk : Leafs (Heard r) ((·.keyed cm pr) <$> r.digest cm) := (digest_ends r cm).map fun r1 u =>
      let v := heard_keyed r1 cm pr
      ⟨v.1.trans u.1, v.2.1.trans u.2.1, v.2.2.1.trans u.2.2.1, v.2.2.2.1.trans u.2.2.2.1, v.2.2.2.2.1.trans u.2.2.2.2.1,
        v.2.2.2.2.2.1.trans u.2.2.2.2.2.1, v.2.2.2.2.2.2.1.trans u.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1.trans u.2.2.2.2.2.2.2.1,
        v.2.2.2.2.2.2.2.2.1.trans u.2.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2.2.trans u.2.2.2.2.2.2.2.2.2⟩
    dsimp only
    split_ifs
    all_goals first
      | exact (leafs_pure (P := Heard r) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).bind fun r' hr => tail r' hr _
      | exact hk.bind fun r' hr => tail r' hr _

theorem runPack_start {d : Bytes} {x : TaskOf} {new : Bool} {j : Party G} (hy : readTask d = some x)
    (hj : s.partyFor h p new x = some j) (hpf : x.kind = 4 → PackFits (G := G) s.committees ((decodeParts d).getD []))
    {e : RunOf G} (k : e.kind = if new then 4 else if x.kind = 4 then 2 else x.kind) (pa : e.parts = (decodeParts d).getD [])
    (sl : e.slots = if x.kind = 4 then (sizeOf ((decodeParts d).getD [])).1 else 0)
    (hw : e.w = if x.kind = 4 then (sizeOf ((decodeParts d).getD [])).2 else 0) (fl : e.round = 1) (ps : e.passed = false) :
    RunPack s e := by
  have k3 : new = true → x.kind = 3 := fun hn => by
    subst hn
    unfold St.partyFor at hj
    dsimp only at hj
    rw [if_neg (by simp), if_neg (by simp)] at hj
    by_contra u
    rw [if_neg fun v => u v.1] at hj
    cases hj
  obtain ⟨q, hq, b, hb, hbk⟩ : ∃ q, decodeParts d = some q ∧ ∃ b : Fin 256, q.getD 1 [] = [b] ∧ b.val = x.kind := by
    unfold readTask at hy
    obtain ⟨q, hq, hy⟩ := Option.bind_eq_some_iff.1 hy
    refine ⟨q, hq, ?_⟩
    split at hy
    swap
    · cases hy
    next b eb =>
    split at hy
    swap
    · cases hy
    obtain rfl := Option.some_inj.1 hy
    exact ⟨b, eb, rfl⟩
  rw [hq, Option.getD_some] at pa sl hw hpf
  have i4 : q.getD 1 [] = [4] ↔ x.kind = 4 := by
    rw [hb]
    constructor
    · intro u
      simp only [List.cons.injEq, and_true] at u
      subst u
      rw [← hbk]; rfl
    · intro u
      rw [show b = 4 from Fin.ext (by rw [hbk, u]; rfl)]
  unfold RunPack
  rw [pa, fl, ps]
  by_cases x4 : x.kind = 4
  · have hn : new = false := by
      cases new
      · rfl
      · have := k3 rfl; omega
    have ek : e.kind = 2 := by rw [k, hn, if_neg Bool.false_ne_true, if_pos x4]
    have es : e.slots = (sizeOf q).1 := by rw [sl, if_pos x4]
    have ew : e.w = (sizeOf q).2 := by rw [hw, if_pos x4]
    obtain ⟨h0, -⟩ := hpf x4
    rw [ek, es, ew]
    exact ⟨fun _ => ⟨fun _ => h0, fun _ => i4.2 x4⟩, fun u => absurd rfl u.1, fun u => absurd u Bool.false_ne_true,
      fun _ u => absurd u Bool.false_ne_true,
      fun _ _ _ => ⟨by unfold packedPassAt; omega, fun u => absurd u (by unfold packedPassAt; omega)⟩,
      fun u => absurd u (by omega), fun _ => ⟨rfl, hpf x4⟩⟩
  · have es : e.slots = 0 := by rw [sl, if_neg x4]
    rw [es]
    exact ⟨fun _ => ⟨fun u => absurd (i4.1 u) x4, fun u => absurd rfl u⟩, fun _ => rfl, fun u => absurd u Bool.false_ne_true,
      fun _ u => absurd u Bool.false_ne_true, fun _ u => absurd rfl u, fun _ u => absurd rfl u, fun u => absurd rfl u⟩

theorem start_ends {flt : Fault} (hp : s.procs h = some p) (c : ℕ) (new : Bool) (d : Bytes) (x0 : Public)
    (hx : x0 = if new then .join d else .start d) : Leafs (fun a => AskPost s h p x0 a.1 a.2) (s.start h p flt c new d) := by
  unfold St.start
  split
  · next x j e1 e2 =>
    have hj : s.partyFor h p new x = some j := by
      split_ifs at e2
      rw [e1] at e2; exact e2
    by_cases a : (p.Approves new x ∧ s.Free h flt new x) ∧ (x.kind = 2 → ∃ t ∈ s.batchTask d, Carried' t) ∧
        (x.kind = 4 → ∃ t ∈ s.batchTask d, CarriedPacked t) ∧ (x.kind = 4 → PackFits (G := G) s.committees ((decodeParts d).getD []))
    · rw [if_pos a]
      refine leafs_bind fun _ => leafs_bind fun y => ?_
      cases y with
      | none => exact leafs_pure (askPost_same hp noStart_no)
      | some m =>
        have hsp : (p.spend new x).number = p.number := by unfold Proc.spend; split_ifs <;> rfl
        refine leafs_pure ⟨rfl, fun h' e => by simp [St.put, update_of_ne e], .inl rfl, ⟨_, update_self _ _ _, hsp,
          Nat.le_succ _, fun e' he => ?_, fun d' y m' _ b => ?_⟩, fun _ e _ a => .inl ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact .inr (.inr ⟨d, new, _, x, hx, rfl, e1, hj, rfl, rfl, rfl, rfl, fun z => if_neg z, rfl, rfl,
              runPack_start e1 hj a.2.2.2 rfl rfl rfl rfl rfl rfl⟩)
          · exact .inl ⟨e', he, .refl _ e'⟩
        · cases b; exact ⟨rfl, rfl⟩
        · simp only [St.put, update_self, Option.some.injEq] at e
          subst e
          have : (p.spend new x).ready = p.ready := by unfold Proc.spend; split_ifs <;> rfl
          exact this ▸ a
    · rw [if_neg a]; exact leafs_pure (askPost_same hp noStart_no)
  · exact leafs_pure (askPost_same hp noStart_no)

theorem noStart_of {x : Public} {z} (a : ∀ d, x ≠ .start d ∧ x ≠ .join d) : NoStart x z :=
  fun d _ _ b => absurd b (not_or.2 (a d))

theorem online_ends (hp : s.procs h = some p) (c : ℕ) (b : Handle) (o : Bytes) :
    Leafs (fun a => AskPost s h p (.openSigning b o) a.1 a.2) (s.sign h p c b o) := by
  have hz : ∀ {z}, NoStart (.openSigning b o) z := noStart_of fun _ => ⟨nofun, nofun⟩
  unfold St.sign
  split
  · next rd _ _ _ e1 _ =>
    have hrd : (b.2, rd) ∈ p.ready := by split_ifs at e1; exact mem_of_lookup_side e1
    refine leafs_bind fun _ => ?_
    split_ifs
    · refine leafs_bind fun _ => leafs_bind fun y => ?_
      cases y with
      | none => exact leafs_pure (askPost_same hp hz)
      | some m =>
        refine leafs_pure ⟨rfl, fun h' e => by simp [St.put, update_of_ne e], .inl rfl, ⟨_, update_self _ _ _, rfl,
          Nat.le_succ _, fun e' he => ?_, fun d' y m' a b => absurd b (hz d' y m' a)⟩,
          fun _ e _ a => .inl (by simp only [St.put, update_self, Option.some.injEq] at e; subst e; exact a)⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inr (.inl ⟨rfl, _, hrd, rfl, rfl, fun v => RunPack.of_ready v rfl rfl rfl rfl rfl⟩)
        · exact .inl ⟨e', he, .refl _ e'⟩
    · exact leafs_pure (askPost_same hp hz)
  · exact leafs_pure (askPost_same hp hz)

theorem show_ends (hp : s.procs h = some p) (b : Handle) :
    Leafs (fun a => AskPost s h p (.disclose b) a.1 a.2) (s.disclose h p b) := by
  have hz : ∀ {z}, NoStart (.disclose b) z := noStart_of fun _ => ⟨nofun, nofun⟩
  unfold St.disclose
  split
  · exact leafs_pure (askPost_same hp hz)
  · exact leafs_map fun _ => askPost_drop hz _

def Worded (p : Proc G) (y : Bool × Proc G) : Prop :=
  y.2.number = p.number ∧ y.2.started = p.started ∧ (∀ e ∈ y.2.runs, e ∈ p.runs) ∧ y.2.ready = p.ready
theorem worded_same (b : Bool) : Worded p (b, p) := ⟨rfl, rfl, fun _ a => a, rfl⟩
theorem worded_back (b : Bool) (marks : Bytes → Prop) : Worded p (b, p.takeBack marks) :=
  ⟨rfl, rfl, fun _ a => (List.mem_filter.1 a).1, rfl⟩
theorem passing_ends {f : Proc G → Dn G (Proc G)} (hf : Leafs (fun p' => Worded p (true, p')) (f p)) (r : Option Unit) :
    Leafs (Worded p) (passing p f r) := by
  unfold passing
  split_ifs
  · exact hf.map fun _ a => a
  · exact leafs_pure (worded_same _)
theorem reshare_ends (k : Kit G) (joins : Bool) (d new : Bytes) (n : ℕ) : Leafs (Worded p) (p.reshare k h joins d new n) := by
  unfold Proc.reshare
  refine leafs_bind fun y => ?_
  split
  · refine leafs_bind fun _ => ?_
    split_ifs
    all_goals first
      | exact leafs_pure (worded_same _)
      | exact leafs_bind fun r => passing_ends (leafs_map fun _ => ⟨rfl, rfl, fun _ a => a, rfl⟩) r
  · exact leafs_pure (worded_same _)
theorem word_ends (k : Kit G) (f : Fault) (x : Public) : Leafs (Worded p) (p.word k h f x) := by
  cases x with
  | approveKey =>
    simp only [Proc.word]; split_ifs
    · exact leafs_pure (worded_same _)
    · refine leafs_bind fun r => passing_ends ?_ r
      exact leafs_pure ⟨rfl, rfl, fun _ a => a, rfl⟩
  | approve d c m =>
    simp only [Proc.word]
    refine leafs_bind fun _ => ?_
    split_ifs
    · unfold Proc.approve
      refine leafs_bind fun y => ?_
      split
      · refine leafs_bind fun r => passing_ends ?_ r
        exact leafs_bind fun _ => leafs_pure ⟨rfl, rfl, fun _ a => a, rfl⟩
      · exact leafs_pure (worded_same _)
    · exact leafs_pure (worded_same _)
  | vouch rb =>
    simp only [Proc.word]
    by_cases mk : f.confirms = true
    swap; · rw [if_neg mk]; exact leafs_pure (worded_same _)
    rw [if_pos mk]
    unfold Proc.vouch
    split
    · split_ifs
      · refine leafs_bind fun r => passing_ends ?_ r
        exact leafs_bind fun _ => leafs_bind fun _ => leafs_pure ⟨rfl, rfl, fun _ a => a, rfl⟩
      · exact leafs_pure (worded_same _)
    · exact leafs_pure (worded_same _)
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    · exact leafs_bind fun _ => leafs_map fun _ => worded_back _ _
    · exact leafs_pure (worded_same _)
  | withdrawVouch rb => exact leafs_bind fun _ => leafs_bind fun _ => leafs_bind fun _ => leafs_pure (worded_back _ _)
  | withdrawVouches => exact leafs_map fun _ => worded_back _ _
  | approveResharing d new n => exact leafs_bind fun _ => reshare_ends k false d new n
  | approveJoining d new n =>
    simp only [Proc.word]
    refine leafs_bind fun _ => ?_
    split_ifs
    · exact leafs_pure (worded_same _)
    · exact reshare_ends k true d new n
  | _ => exact leafs_pure (worded_same _)

theorem AskPost.count {x z s'} (a : AskPost s h p x z s') (k : Kit G) (new : Bool) (d : Bytes) :
    AskPost s h p x z (St.count k h new d z s') := by
  unfold St.count
  repeat' split
  all_goals exact ⟨a.committees, a.others, a.stored, a.proc, a.ready⟩
theorem AskPost.called {x z s'} (a : AskPost (s.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } x z s') :
    AskPost s h p x z s' :=
  ⟨a.committees, fun h' e => (a.others h' e).trans (by simp [St.put, update_of_ne e]), a.stored, a.proc, a.ready⟩

theorem ask_ends (k : Kit G) (N : ℕ) (hp : s.procs h = some p) (x : Public) (f : Fault) (c : ℕ) :
    Leafs (fun a => AskPost s h p x a.1 a.2) (s.ask k N h x f c) := by
  unfold St.ask
  rw [hp]
  dsimp only
  split_ifs with a
  swap
  · exact leafs_pure (askPost_same hp fun _ _ _ _ => nofun)
  have hp1 : (s.put h { p with calls := p.calls + 1 }).procs h = some { p with calls := p.calls + 1 } := by simp [St.put]
  have id' : ∀ {P P' : Shown × St G → Prop} {q : Dn G (Shown × St G)}, Leafs P q → (∀ a, P a → P' a) → Leafs P' q := by
    intro P P' q u v
    have := u.map (f := id) v
    rwa [id_map] at this
  have wd : ∀ w : Public, Leafs (fun a => AskPost s h p w a.1 a.2)
      ((fun y => (Shown.word y.1, (s.put h { p with calls := p.calls + 1 }).put h y.2)) <$>
        Proc.word k h { p with calls := p.calls + 1 } f w) := fun w =>
    (word_ends k f w).map fun y u => AskPost.called (askPost_put (fun _ _ _ _ => nofun) u.1 u.2.1
      (fun e he => ⟨e, u.2.2.1 e he, .refl _ e⟩) fun _ a => .inl (u.2.2.2 ▸ a))
  have held : ∀ (w : Public) (q : Dn G Unit), Leafs (fun a => AskPost s h p w a.1 a.2)
      ((fun _ => (Shown.word false, s.put h { p with calls := p.calls + 1 })) <$> q) := fun w q =>
    leafs_map fun _ => AskPost.called (askPost_same hp1 fun _ _ _ _ => nofun)
  cases x with
  | start d => exact (start_ends hp1 c false d _ rfl).map fun y u => (u.count k false d).called
  | join d => exact (start_ends hp1 c true d _ rfl).map fun y u => (u.count k true d).called
  | openSigning b o => exact id' (online_ends hp1 c b o) fun _ u => u.called
  | step b cm pr φ => exact id' (step_ends hp1 f c b cm pr φ) fun _ u => u.called
  | disclose b => exact id' (show_ends hp1 b) fun _ u => u.called
  | abort b =>
    refine leafs_pure (AskPost.called ?_)
    have hz : ∀ {z}, NoStart (.abort b) z := noStart_of fun _ => ⟨nofun, nofun⟩
    unfold St.finish; dsimp only
    split_ifs
    · exact askPost_drop hz _
    · exact askPost_same hp1 hz
  | _ =>
    dsimp only
    split_ifs
    all_goals first | exact held _ _ | exact wd _
end Refine.MoulinMajorityFull
