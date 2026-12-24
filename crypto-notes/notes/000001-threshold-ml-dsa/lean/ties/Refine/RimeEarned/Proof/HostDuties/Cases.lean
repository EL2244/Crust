import Refine.RimeEarned.Proof.Host.Sound
/-! # The cases of a request -/
noncomputable section
namespace Refine.RimeEarned.Dutiful
open Classical Rust RimeCapped Host Hosting
open Fips204 (Bytes)
variable {φ : Fns} {h : Host} {account gid b fresh : Bytes} {a now : ℕ}
theorem map_runs {α : Type} {f : α → State} {n : Name} {p} {r : Except Why (α × Bytes × Process)} {x c}
    (e : (n.runs p account r).1.map f = .next x c) : ∃ y q, x = f y ∧ r = .ok (y, c, q) := by
  unfold Name.runs at e
  split_ifs at e
  · cases e
  rcases r with w | ⟨y, z, q⟩ <;> cases e
  exact ⟨y, q, rfl, rfl⟩
/-- What a step that passes has met, and what it keeps. -/
def Next (φ : Fns) (h : Host) (account gid : Bytes) (a : ℕ) (b : Bytes) (x : State) : State → Prop
  | .committed _ => ∃ o ρ, x = .opened o ∧ h.row gid = some ρ ∧ setNamed ρ b = some o.set ∧ (gid, o.set) ∈ h.sets ∧
      ∃ F ∈ h.callers[a]!.files, F.gid = gid ∧ F.fd = o.fd
  | .opened d => ∃ o, x = .refined o ∧ o.set = d.set
  | .refined d => ∃ v ρ ctx msg, x = .revealed v ∧ v.set = d.set ∧ h.row gid = some ρ ∧ messageNamed ρ b = some (ctx, msg) ∧
      (gid, ctx, msg) ∈ h.messages ∧ ∃ k ∈ h.proc.key gid, v.mu = k.a.g.mu φ ctx msg
  | .revealed d => ∃ f, x = .flagged f ∧ f.set = d.set
  | .flagged d => ∃ f, x = .flagged f ∧ f.set = d.set ∧
      ¬ (account = d.owner.account ∧ ¬ h.proc.Covers d.owner.gid account ((b.length - 73) / 2))
  | .ended => False
theorem bind_filter {α : Type} {o : Option Row} {f : Row → Option α} {q : α → Bool} {y} (e : (o.bind f).filter q = some y) :
    ∃ ρ, o = some ρ ∧ f ρ = some y ∧ q y = true := by
  obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨ρ, e3, e4⟩ := Option.bind_eq_some_iff.1 e1
  exact ⟨ρ, e3, e4, e2⟩
theorem step_next {st x c} (e : (h.step φ account gid a b st).1 = .next x c) : Next φ h account gid a b x st := by
  cases st with
  | committed d =>
    simp only [Host.step] at e
    split at e
    swap
    · cases e
    next set F e1 e2 =>
    obtain ⟨o, q, rfl, k⟩ := map_runs e
    iterate 7 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    obtain ⟨ρ, r1, r2, r3⟩ := bind_filter e1
    obtain ⟨fd, -, e3⟩ := Option.bind_eq_some_iff.1 e2
    unfold Host.file at e3
    have := of_decide_eq_true (List.find?_some e3 :)
    exact ⟨_, ρ, rfl, r1, r2, of_decide_eq_true r3, F, List.mem_of_find?_eq_some e3, this.1, rfl⟩
  | opened d =>
    simp only [Host.step] at e
    cases f : h.file a gid d.fd <;> rw [f] at e
    · cases e
    obtain ⟨o, q, rfl, k⟩ := map_runs e
    iterate 6 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    exact ⟨_, rfl, rfl⟩
  | refined d =>
    simp only [Host.step] at e
    generalize e1 : Option.filter _ _ = o at e
    rcases o with _ | ⟨ctx, msg⟩
    · cases e
    obtain ⟨o, q, rfl, k⟩ := map_runs e
    obtain ⟨s, hs, k⟩ := bind_ok k
    iterate 4 obtain ⟨_, -, k⟩ := bind_ok k
    obtain ⟨_, hn, k⟩ := bind_ok k
    cases k
    obtain ⟨ρ, r1, r2, r3⟩ := bind_filter e1
    obtain ⟨y, hy, hs⟩ := bind_ok hs
    iterate 3 obtain ⟨_, -, hs⟩ := bind_ok hs
    cases hs
    exact ⟨_, ρ, ctx, msg, rfl, rfl, r1, r2, of_decide_eq_true r3, y, (need_ok hn).1 ▸ must_ok hy, rfl⟩
  | revealed d =>
    obtain ⟨o, q, rfl, k⟩ := map_runs e
    iterate 4 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    exact ⟨_, rfl, rfl⟩
  | flagged d =>
    simp only [Host.step, Flagged.respond] at e
    split at e
    · cases e
    next c =>
    obtain ⟨o, q, rfl, k⟩ := map_runs e
    iterate 4 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    exact ⟨_, rfl, rfl, c⟩
  | ended => cases e
theorem note_keeps (step) (s : Slot) : (h.note φ step b s).gid = s.gid ∧ (h.note φ step b s).account = s.account := by
  unfold note
  cases h.row s.gid with
  | none => exact ⟨rfl, rfl⟩
  | some ρ => rw [Option.elim_some]; split_ifs <;> exact ⟨rfl, rfl⟩
theorem bind_fault {α β : Type} {x : Except Why α} {f : α → Except Why β} (hx : x ≠ .error .fault) (hf : ∀ y, f y ≠ .error .fault) :
    x >>= f ≠ .error .fault := by
  cases x with
  | error w => intro e; cases e; exact hx rfl
  | ok y => exact hf y
theorem need_fault {q : Prop} {w} (hw : w ≠ .fault) : need q w ≠ .error .fault := by
  unfold need; split <;> intro e <;> cases e; exact hw rfl
theorem must_fault {α : Type} {o : Option α} {w} (hw : w ≠ .fault) : must w o ≠ .error .fault := by
  cases o <;> intro e <;> cases e; exact hw rfl
theorem commit_fault {p} : (commit φ p account fresh b).1 ≠ .error .fault := by
  unfold commit
  split
  · next w e =>
    intro k; cases k
    refine bind_fault (need_fault ?_) (fun _ => bind_fault (need_fault ?_) fun _ => bind_fault (must_fault ?_) fun _ =>
      bind_fault (need_fault ?_) fun _ => ?_) e <;> nofun
  · refine bind_fault (must_fault ?_) fun _ => bind_fault (must_fault ?_) fun ⟨_, _⟩ => bind_fault (must_fault ?_)
      fun ⟨_, _, _⟩ => ?_ <;> nofun
/-- What a request does. The process q keeps the keys, and g keeps the files. -/
inductive Does (φ : Fns) (h : Host) (account b : Bytes) (now : ℕ) : Except Why Bytes × Host → Prop
  | stays (r) : r ≠ .error .fault → Does φ h account b now (r, h)
  | spends (w a q g) : w ≠ .fault → h.caller account = some a → q.keys = h.proc.keys → (∀ c, (g c).files = c.files) →
      Does φ h account b now (.error w, { h with proc := q, callers := h.callers.modify a g })
  | commits (reply a q g s d) : h.caller account = some a → q.keys = h.proc.keys → (∀ c, (g c).files = c.files) →
      h.sessions account < h.limits.sessions → s.account = account → s.state = .committed d →
      Does φ h account b now (.ok reply, { h with proc := q, callers := h.callers.modify a g, slots := h.slots ++ [s] })
  | passes (reply a q i x rs) (hi : i < h.slots.length) : h.caller account = some a → q.keys = h.proc.keys →
      Next φ h account h.slots[i].gid a b x h.slots[i].state → Does φ h account b now (.ok reply, { h with
        proc := q
        slots := h.slots.set i { h.note φ h.slots[i].state.waits b h.slots[i] with state := x, touched := now, replies := rs } })
  | rests (r a q i) (hi : i < h.slots.length) : r ≠ .error .fault → h.caller account = some a → q.keys = h.proc.keys →
      Does φ h account b now (r, { h with proc := q })
  | stops (w a q i) (hi : i < h.slots.length) : w ≠ .fault → h.caller account = some a → q.keys = h.proc.keys →
      (∀ f, h.slots[i].state = .flagged f → account = f.owner.account → h.proc.Covers f.owner.gid account ((b.length - 73) / 2)) →
      Does φ h account b now (.error w, { h with proc := q, slots := h.slots.set i { h.slots[i] with state := .ended } })
  | ends : Does φ h account b now (.error .fault, h.end)
theorem request_does : Does φ h account b now (h.request φ account fresh now b) := by
  unfold Host.request
  split
  · exact .stays _ nofun
  · exact .stays _ nofun
  next a step cm ha _ =>
  split
  · exact .stays _ nofun
  split
  · exact .stays _ nofun
  split
  · unfold Host.commit
    split
    · exact .stays _ nofun
    split
    · exact .stays _ nofun
    next c =>
    dsimp only
    have k := (commit_keeps (φ := φ) (p := h.proc) (account := account) (b := b) fresh).1
    have nf := commit_fault (φ := φ) (p := h.proc) (account := account) (b := b) (fresh := fresh)
    generalize commit φ h.proc account fresh b = z at k nf
    obtain ⟨w | ⟨d, reply⟩, q⟩ := z
    · exact .spends w a q _ (fun e => nf (e ▸ rfl)) ha k fun _ => rfl
    · exact .commits reply a q _ _ d ha k (fun _ => rfl) (not_le.1 fun l => c (.inl l)) rfl rfl
  · cases f : h.slots.findIdx? _ with
    | none => exact .stays _ nofun
    | some i =>
      obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 f
      obtain rfl := (of_decide_eq_true hp).2.2
      have k := (step_keeps (φ := φ) (h := h) (account := account) (gid := h.slots[i].gid) (b := b) a h.slots[i].state).1
      simp only [Option.elim, Host.advance, getElem!_pos h.slots i hi]
      split
      · next e => exact .passes _ a _ i _ _ hi ha k (step_next e)
      · rw [List.set_getElem_self]; exact .rests _ a _ i hi nofun ha k
      · rw [List.set_getElem_self]; exact .rests _ a _ i hi nofun ha k
      · next w e =>
        split
        · next c => rw [c]; exact .ends
        · next c =>
          refine .stops w a _ i hi c ha k fun f hf ho => by_contra fun n => ?_
          rw [hf] at e
          simp only [Host.step, Flagged.respond] at e
          rw [if_pos ⟨ho, n⟩] at e
          cases e
end Refine.RimeEarned.Dutiful
