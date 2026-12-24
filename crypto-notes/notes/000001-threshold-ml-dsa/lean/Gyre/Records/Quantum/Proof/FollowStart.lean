import Gyre.Records.Quantum.Proof.FollowMove
/-! # Follows: the move start -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The share and the process at a start. -/
def startShare (s : State p π) (i : Party p) : Typed.Job → Vec 5 Fq
  | .keygen _ => 0 | .sign name .. | .reshare name _ => ((s.stored i name).map (·.2)).getD 0
def started (i : Party p) (d : Duty p π × Slot π) (s1 : Vec 5 Fq) (v : Digest) (e : π.kem.EK × π.kem.DK) : Proc p π :=
  ⟨i, d.1, d.2, s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩
/-- The task runs on the stored share `k`. -/
def OnShare (d : Duty p π) (k : Held p π) : Prop := d.who = k.record ∧ d.key.1 = k.rho ∧ d.key.2.1 = k.t ∧ d.root = k.root ∧ d.fit = k.fit
/-- What the checks at a start give. -/
theorem enlisted {T : Table p π} {z : Seeds p.N π} {enc b σ disk i job c links d a} (h : enlistV T z enc b σ disk i job c links = some (d, a)) :
    d.job = job ∧ d.next = c ∧ d.who.com.Ok ∧ i ∈ d.who.com.members ∧ (∃ x ∈ σ, x.1 = i) ∧ match job with
      | .keygen _ => d.who = c ∧ 1 ≤ c.com.f
      | .sign name .. => ∃ k ∈ find disk i name, OnShare d k
      | .reshare name _ => c.com.Ok ∧ ∃ k ∈ find disk i name, OnShare d k := by
  obtain ⟨d', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  split at h₂
  swap; · cases h₂
  rename_i ok
  obtain ⟨a', h₃, e⟩ := Option.map_eq_some_iff.1 h₂
  cases e
  unfold Drawn.slot at h₃
  have h₄ := List.find?_some h₃
  simp only [decide_eq_true_eq] at h₄
  obtain ⟨x, hx, e, -⟩ := h₄
  have held {name next} (q : heldV T disk i job c name next = some d) : d.job = job ∧ d.next = c ∧ ∃ k ∈ find disk i name, OnShare d k := by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 q
    exact ⟨rfl, rfl, k, hk, rfl, rfl, rfl, rfl, rfl⟩
  have mem : ∃ x ∈ σ, x.1 = i := ⟨x, List.mem_of_getElem? hx, e⟩
  cases job with
  | sign => exact ⟨(held h₁).1, (held h₁).2.1, ok.1, ok.2, mem, (held h₁).2.2⟩
  | keygen =>
    simp only [dutyV] at h₁
    split at h₁
    swap; · cases h₁
    rename_i q
    cases h₁
    exact ⟨rfl, rfl, ok.1, ok.2, mem, rfl, q.2.2.2.1⟩
  | reshare =>
    simp only [dutyV] at h₁
    split at h₁
    swap; · cases h₁
    rename_i q
    exact ⟨(held h₁).1, (held h₁).2.1, ok.1, ok.2, mem, q.2.2.1, (held h₁).2.2⟩
theorem walk_start [Inhabited π.kem.EK] (T : Table p π) (z ν inlaid) (m : Mem p π) (b l enc mat Γ H E keys i job c links) (s : State p π)
    (hi : (∃ x ∈ s.seeds, x.1 = i) → i ∉ p.C) :
    ∃ l', l <:+ l' ∧ walk T z ν inlaid m (drive enc mat Γ H E keys (.start i job c links) s) b l =
      match enlistV T z enc b s.seeds (s.disk.map (·.1)) i job (c.seated keys) links with
      | none => pure (({}, s), b, l')
      | some d => if s.procs.length < p.procs then
          π.kem.keygen >>= fun e =>
            let x : Node p π := .hello d.1.task (num d.1.who.com i) (ν s.procs.length) e.1
            π.sig.sign (z.id i).2 (enc (.hello, T.hash x)) >>= fun σ =>
              pure (({ hello := some (ν s.procs.length, e.1), sigs := fun _ => σ },
                { s with procs := s.procs ++ [started i d (startShare s i job) (ν s.procs.length) e] }),
                { b with signed := (i, enc (.hello, T.hash x)) :: b.signed }, (x, T.hash x) :: l')
        else pure (({}, s), b, l') := by
  obtain ⟨l₁, a₁, e₁⟩ := (gives_enlist (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := b) enc s.seeds (s.disk.map (·.1)) i job
    (c.seated keys) links).walk l
  refine ⟨l₁, a₁.1, ?_⟩
  unfold drive; simp only [e₁]
  generalize hk : enlistV T z enc b s.seeds _ i job (c.seated keys) links = y
  rcases y with _ | ⟨d, a⟩
  · rfl
  dsimp only
  by_cases h : s.procs.length < p.procs
  · rw [if_pos h, if_neg (not_not.2 h)]
    erw [walk_closed]
    exact congrArg _ (funext fun e => (walk_signOn enc (hi (enlisted hk).2.2.2.2.1) _ _ _ _).trans (by cases job <;> rfl))
  · rw [if_neg h, if_pos h]; rfl
theorem step_start : Step.Start := by
  intro p π _ T z ω enc mat Γ G H E _ _ hω i job c links u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  rw [moveAt_plain _ trivial]
  have sd : v.1.state.seeds = u.1.state.seeds := by rw [R.state]
  have len := R.shadows.length_eq
  have hon : (∃ x ∈ u.1.state.seeds, x.1 = i) → i ∉ p.C := fun ⟨x, hx, e⟩ =>
    let ⟨k, hk⟩ := List.getElem?_of_mem hx; e ▸ (S.seeds k x hk).honest
  obtain ⟨l₁, s₁, e₁⟩ := walk_start T z (nth ω.2) True u.1 u.1.book u.2 enc mat Γ H E z.public i job c links u.1.state hon
  obtain ⟨l₂, -, e₂⟩ := walk_start (cut T v.2) z 0 True v.1 v.1.book [] enc mat Γ H E z.public i job c links v.1.state (sd ▸ hon)
  have ev : enlistV (cut T v.2) z enc v.1.book v.1.state.seeds (v.1.state.disk.map (·.1)) i job (c.seated z.public) links =
      enlistV T z enc u.1.book u.1.state.seeds (u.1.state.disk.map (·.1)) i job (c.seated z.public) links := by
    rw [R.book, sd, R.shares]; rfl
  unfold mimic; simp only [LawfulMonad.bind_assoc]
  rw [shadowed_plain _ trivial _ _ _ [], e₁, e₂, ev]
  simp only [cut_hash, R.book, ← len]
  have idle : v.1.state.procs[u.1.state.procs.length]? = none := List.getElem?_eq_none len.ge
  have same := R.flags (bk := u.1.book) (l₂ := v.2.log) s₁.subset
  generalize hk : enlistV T z enc u.1.book u.1.state.seeds _ i job (c.seated z.public) links = y
  rcases y with _ | ⟨d, a⟩
  · simp only [pure_bind, idle, map_pure]; exact Cp.pure fun _ => ⟨rfl, same⟩
  dsimp only
  split
  swap
  · simp only [pure_bind, idle, map_pure]; exact Cp.pure fun _ => ⟨rfl, same⟩
  rename_i room
  obtain ⟨dj, dn, ok, mem, hs, kind⟩ := enlisted hk
  have hi := hon hs
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
  refine Cp.same _ fun e => Cp.right _ fun _ => ?_
  have held {name} (h : ∃ k ∈ find (u.1.state.disk.map (·.1)) i name, OnShare d k) : Seated z.public d.who ∧ 1 ≤ d.who.com.f ∧
      ∃ k', v.2.stored i name = some k' ∧ k'.line.com = d.who.com ∧ k'.line.key = (d.key.1, d.key.2.1) ∧ k'.line.root.name = d.root ∧
        (k'.line.Fit ↔ d.fit) ∧ k'.s1 = ((u.1.state.stored i name).map (·.2)).getD 0 := by
    obtain ⟨k, hk, e₁, e₂, e₃, e₄, e₅⟩ := h
    rw [find_stored] at hk
    obtain ⟨k₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨k', h', r⟩ := R.late_stored h₀
    have N := (S.disk k₀ (List.mem_of_find?_eq_some h₀)).named
    rw [e₁, e₂, e₃, e₄, e₅, h₀]
    exact ⟨N.seated, N.one, k', h', r.com, r.key, r.root, r.fit, r.s1⟩
  have seat : Seated z.public (c.seated z.public) := rfl
  let line := ((job' d).name.bind (v.2.stored i)).map (·.line)
  have late : (format mat z.public).good (job' d) ∧ 1 ≤ d.who.com.f ∧
      (match job' d with | .reshare c _ => ((kinds p π).next c).Ok | _ => True) ∧ line.map (·.key) = keyOf d ∧
      (((job' d).name.bind (v.2.stored i)).map (·.s1)).getD 0 = startShare u.1.state i job ∧
      ∀ a ∈ (job' d).name, ∃ k ∈ v.2.stored i a, line = some k.line ∧ k.line.com = d.who.com ∧ k.line.root.name = d.root ∧
        (k.line.Fit ↔ d.fit) := by
    cases job with
    | keygen =>
      simp only [line, job', keyOf, dj]
      exact ⟨⟨kind.1 ▸ seat, rfl⟩, kind.1 ▸ kind.2, trivial, rfl, rfl, nofun⟩
    | sign name w B =>
      obtain ⟨h₁, h₂, k', h₃, h₄, h₅, h₆, h₇, h₈⟩ := held kind
      simp only [line, job', keyOf, dj, Late.Job.name, Option.bind_some, h₃, Option.map_some, Option.getD_some]
      exact ⟨⟨h₁, rfl⟩, h₂, trivial, congrArg some h₅, h₈, fun a ha => by cases ha; exact ⟨k', h₃, rfl, h₄, h₆, h₇⟩⟩
    | reshare name _ =>
      obtain ⟨h₁, h₂, k', h₃, h₄, h₅, h₆, h₇, h₈⟩ := held kind.2
      simp only [line, job', keyOf, dj, Late.Job.name, Option.bind_some, h₃, Option.map_some, Option.getD_some]
      exact ⟨⟨h₁, _, rfl, dn ▸ seat⟩, h₂, dn ▸ kind.1, congrArg some h₅, h₈, fun a ha => by cases ha; exact ⟨k', h₃, rfl, h₄, h₆, h₇⟩⟩
  rw [len, List.getElem?_concat_length, ← len]
  dsimp only
  rw [sim_bind, sim_ideal]
  simp only [Late.drive, R.length, started]
  erw [if_pos (And.intro hi ⟨room, late.1, (job_com d).symm ▸ ok, (job_com d).symm ▸ late.2.1, by
    have := late.2.2.1; revert this; cases job' d <;> exact id, (job_com d).symm ▸ mem, fun h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨k, -, h₁, h₂, -⟩ := late.2.2.2.2.2 a ha
    exact ⟨k.line, h₁, h₂.trans (job_com d).symm⟩⟩)]
  simp only [act_pure, map_pure, pure_bind, face, Late.Move.proc, List.getElem?_concat_length, Option.map_some, Option.elim_some]
  rw [sim_signOn hi]
  have nn : (if h : u.1.state.procs.length < p.procs then ω.2 ⟨_, h⟩ else default) = nth ω.2 u.1.state.procs.length := by
    simp only [nth, dif_pos room]
  simp only [nn, R.book]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, ?_⟩
  rw [len, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, ← len]
  have sub : ∀ a, u.2 ⊆ a :: l₁ := fun a => List.Subset.trans s₁.subset (List.subset_cons_self _ _)
  refine { R with
    state := by rw [R.state], shadows := List.rel_append R.shadows (.cons rfl .nil), book := rfl, streams := ?_
    length := by simp [R.length], procs := ?_, first := R.first_later (.append _ _)
    gifts := fun g hg => (R.gifts g hg).later (.append _ _) rfl, pads := ?_, backed := ?_, filled := ?_ }
  · intro n x hx
    rcases append_one hx with h | ⟨-, rfl⟩
    exacts [R.streams n x h, nofun]
  · intro n x hx
    rcases append_one hx with h | ⟨rfl, rfl⟩
    · obtain ⟨y, a, b⟩ := R.procs n x h
      exact ⟨y, append_old a, b.disk rfl rfl (sub _)⟩
    · refine ⟨_, by rw [← R.length]; exact List.getElem?_concat_length, rfl, rfl, ?_, ?_, ?_, ?_,
        rfl, rfl, rfl, rfl, rfl, .nil, by simp, fun _ _ => nofun⟩
      exacts [by rw [R.length], late.2.2.2.2.1, late.2.2.2.1, late.2.2.2.2.2]
  · intro n x y hx hy
    rcases append_one hx with h | ⟨-, rfl⟩
    swap; · nofun
    rcases append_one hy with h' | ⟨rfl, -⟩
    · exact fun b c V d j hj hC => (R.pads n x y h h' b c V d j hj hC).trans (padKey_congr ..)
    · rw [R.length, List.getElem?_eq_none le_rfl] at h; cases h
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    exacts [R.backed x h, by rw [List.mem_singleton.1 h]; nofun]
  · intro n x x' hx hx'
    rcases append_one hx with h | ⟨-, rfl⟩
    swap; · nofun
    rcases append_one hx' with h' | ⟨rfl, -⟩
    · exact R.filled n x x' h h'
    · rw [← len, List.getElem?_eq_none le_rfl] at h; cases h
end Gyre.Records.Typed.Lifted
