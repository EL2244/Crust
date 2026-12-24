import Gyre.Keyed.Quantum.Proof.FollowTools
/-! # Follows: the move start -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

def startKey (s : State p π) (i : Party p) : Typed.Job → Option (Share p) | .keygen => some ⟨i, 0, 0, 0, 0⟩ | .sign name .. => s.stored i name
def taskV (T : Table p π) (c : Record p π) (job : Typed.Job) (rho : Rho) (t : Vec 6 Fq) : Digest × Digest := match job with
  | .keygen => (T.hash (.task job c.name none), 0)
  | .sign .. => (T.hash (.task job c.name (some (T.hash (.key rho t)))), T.hash (.key rho t))
def fresh (i : Party p) (job : Typed.Job) (d : Digest × Digest) (k : Share p) (v : Digest) (e : π.kem.EK × π.kem.DK) : Proc p π :=
  ⟨i, job, d.1, (k.rho, k.t, d.2), k.s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩
theorem walk_start (T : Table p π) (z ν inlaid) (m : Mem p π) (b l enc mat Γ H E keys i job) (s : State p π) {c} (hc : s.record = some c) :
    let ok (j : Party p) := checkedV z enc b j .link (T.hash (.link c.purpose (c.keys j).2)) (c.sigs j)
    let s₁ := { s with record := some c, forged := s.forged ∨ ∃ j ∉ p.C, ok j ∧ (c.keys j).2 ≠ (keys j).2 }
    ∃ l', l <:+ l' ∧ walk T z ν inlaid m (drive enc mat Γ H E keys (.start i job) s) b l = match startKey s i job with
      | none => pure (({}, s₁), b, l')
      | some k => if i ∉ p.C ∧ s.procs.length < p.procs ∧ (∀ j, ok j) ∧ Function.Injective fun j => (c.keys j).1 then
          π.kem.keygen >>= fun e =>
            let d := taskV T c job k.rho k.t; let x : Node p π := .hello d.1 i (ν s.procs.length) e.1
            π.sig.sign (z.id i).2 (enc (.hello, T.hash x)) >>= fun σ =>
              pure (({ hello := some (ν s.procs.length, e.1), sigs := fun _ => σ }, { s₁ with procs := s.procs ++ [fresh i job d k (ν s.procs.length) e] }),
                { b with signed := (i, enc (.hello, T.hash x)) :: b.signed }, (x, T.hash x) :: l')
        else pure (({}, s₁), b, l') := by
  intro ok s₁
  obtain ⟨l₁, a₁, e₁⟩ := (gives_linksSigned (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := b) enc c).walk l
  have nm (k : Share p) : Gives T z ν inlaid m b (naming c job (k.rho, k.t)) (taskV T c job k.rho k.t) ∅ := by
    cases job
    exacts [((Gives.hash _).map _).mono rfl (by simp), ((Gives.hash _).bind ((Gives.hash _).map _)).mono rfl (by simp)]
  unfold drive; simp only [hc, e₁]
  cases hk : startKey s i job with
  | none => exact ⟨l₁, a₁.1, by cases job <;> simp only [startKey, reduceCtorEq] at hk; simp only [State.stored] at hk ⊢; rw [hk]; rfl⟩
  | some k =>
    obtain ⟨l₂, a₂, e₂⟩ := (nm k).walk l₁
    by_cases h : i ∉ p.C ∧ s.procs.length < p.procs ∧ (∀ j, ok j) ∧ Function.Injective fun j => (c.keys j).1
    · refine ⟨l₂, a₁.1.trans a₂.1, ?_⟩
      cases job <;> simp only [startKey, State.stored] at hk <;> simp only [State.stored, hk]
      all_goals
        try cases hk
        rw [if_pos h]; erw [if_neg (not_not.2 h), e₂, walk_closed]
        exact congrArg _ (funext fun e => walk_signOn enc h.1 _ _ _ _)
    · refine ⟨l₁, a₁.1, ?_⟩
      cases job <;> simp only [startKey, State.stored] at hk <;> simp only [State.stored, hk]
      all_goals (rw [if_neg h]; erw [if_pos h]; rfl)
theorem step_start : Step.Start := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hω i job u v hc S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ?_
  rw [moveAt_plain _ trivial]
  have rec₀ : v.1.state.record = u.1.state.record := by rw [R.state]
  have fg : v.1.state.forged = u.1.state.forged := by rw [R.state]
  have len := R.shadows.length_eq
  rcases hrec : u.1.state.record with _ | c
  · have e (s : State p π) (h : s.record = none) : drive enc mat Γ H E z.public (.start i job) s = pure ({}, s) := by
      unfold drive; simp only [h]
    unfold mimic; simp only [rec₀, hrec, LawfulMonad.bind_assoc]
    rw [shadowed_plain _ trivial _ _ _ [], e _ hrec, e _ (rec₀.trans hrec)]
    exact Cp.pure fun _ => ⟨rfl, R⟩
  obtain ⟨l₁, s₁, e₁⟩ := walk_start T z (nth ω.2) True u.1 u.1.book u.2 enc mat Γ H E z.public i job u.1.state hrec
  obtain ⟨l₂, -, e₂⟩ := walk_start (cut T v.2) z 0 True v.1 v.1.book [] enc mat Γ H E z.public i job v.1.state (rec₀.trans hrec)
  unfold mimic; simp only [rec₀, hrec, LawfulMonad.bind_assoc]
  rw [shadowed_plain _ trivial _ _ _ [], e₁, e₂]
  simp only [cut_hash, R.book, fg, ← len]
  have idle : v.1.state.procs[u.1.state.procs.length]? = none := List.getElem?_eq_none len.ge
  have same {f : Bool} : Rel T z ω ({ u.1 with state := { u.1.state with record := some c, forged := f }, book := u.1.book }, l₁)
      ({ v.1 with state := { v.1.state with record := some c, forged := f }, book := u.1.book }, v.2) := by
    have := R.flags (f := f) (bk := u.1.book) (l₂ := v.2.log) s₁.subset
    dsimp only at this
    rwa [rec₀, hrec] at this
  have keys : (startKey v.1.state i job).map (fun k => (k.rho, k.t)) = (startKey u.1.state i job).map fun k => (k.rho, k.t) := by
    cases job
    · rfl
    · have := congrArg (Option.map fun c : Party p × Digest × Rho × Vec 6 Fq => c.2.2) (R.stored i ‹_›)
      rw [Option.map_map, Option.map_map] at this; exact this
  rcases hk : startKey u.1.state i job with _ | k <;> rcases hk' : startKey v.1.state i job with _ | k' <;> simp only [hk, hk'] at keys
  · simp only [pure_bind, idle, map_pure]; exact Cp.pure fun _ => ⟨rfl, same⟩
  · cases keys
  · cases keys
  obtain ⟨e₃, e₄⟩ : k'.rho = k.rho ∧ k'.t = k.t := by simpa using keys
  dsimp only
  split
  swap
  · simp only [pure_bind, idle, map_pure]; exact Cp.pure fun _ => ⟨rfl, same⟩
  rename_i ok
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
  refine Cp.same _ fun e => Cp.right _ fun _ => ?_
  have late : (match job' (π := π) c.name job with | .keygen _ => True | .sign _ a .. => (v.2.stored i a).isSome = true) ∧
      ∀ y : Late.Proc (kinds p π), y.party = i → y.job = job' c.name job → v.2.key y = (k.rho, k.t, k.s1) := by
    cases job
    · cases hk; exact ⟨trivial, fun y _ h => by unfold Late.State.key; rw [h]; rfl⟩
    · rename_i a _ _
      have := R.late_stored i a
      rw [show u.1.state.stored i a = some k from hk] at this
      obtain ⟨k₂, h₂, h₃⟩ := Option.map_eq_some_iff.1 this
      simp only [Prod.mk.injEq] at h₃
      exact ⟨by simp [job', h₂], fun y h₄ h => by unfold Late.State.key; rw [h]; simp [job', h₄, h₂, h₃]⟩
  have ctx : u.1.context = c.name := by simp [Mem.context, hrec]
  have tv : taskV (cut T v.2) c job k'.rho k'.t = taskV T c job k.rho k.t := by rw [e₃, e₄]; cases job <;> rfl
  rw [len, List.getElem?_concat_length, tv, ← len]
  dsimp only
  rw [sim_bind, sim_ideal]
  simp only [Late.drive, R.length]
  erw [if_pos (And.intro ok.1 ⟨ok.2.1, by have := late.1; cases job <;> exact this⟩)]
  simp only [act_pure, map_pure, pure_bind, face, Late.Move.proc, List.getElem?_concat_length, Option.map_some, Option.elim_some]
  rw [sim_signOn ok.1]
  have nn : (if h : u.1.state.procs.length < p.procs then ω.2 ⟨_, h⟩ else default) = nth ω.2 u.1.state.procs.length := by
    simp only [nth, dif_pos ok.2.1]
  simp only [nn, fresh, R.book]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, ?_⟩
  rw [len, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, ← len]
  have sub : ∀ a, u.2 ⊆ a :: l₁ := fun a => List.Subset.trans s₁.subset (List.subset_cons_self _ _)
  refine { R with
    state := by rw [R.state], shadows := List.rel_append R.shadows (.cons (by rw [e₃, e₄]) .nil), book := rfl, streams := ?_
    length := by simp [R.length], procs := ?_, first := ?_, pads := ?_, backed := ?_
    names := fun k hk => (R.names k hk).imp fun _ => .imp fun _ a => ⟨sub _ a.1, sub _ a.2⟩, filled := ?_ }
  · intro n x hx
    rcases append_one hx with h | ⟨-, rfl⟩
    exacts [R.streams n x h, nofun]
  · intro n x hx
    rcases append_one hx with h | ⟨rfl, rfl⟩
    · obtain ⟨y, a, b⟩ := R.procs n x h
      rw [ctx] at b
      exact ⟨y, append_old a, b.disk rfl (sub _)⟩
    · refine ⟨_, by rw [← R.length]; exact List.getElem?_concat_length, rfl, rfl, ?_, late.2 _ rfl rfl, rfl, rfl, rfl, rfl, rfl, .nil, by simp⟩
      rw [R.length]
  · rw [R.first, ctx]; rfl
  · intro n x y hx hy
    rcases append_one hx with h | ⟨-, rfl⟩
    swap; · nofun
    rcases append_one hy with h' | ⟨rfl, -⟩
    · exact fun b c d j hj => (R.pads n x y h h' b c d j hj).trans (padKey_congr ..)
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
end Gyre.Keyed.Typed.Lifted
