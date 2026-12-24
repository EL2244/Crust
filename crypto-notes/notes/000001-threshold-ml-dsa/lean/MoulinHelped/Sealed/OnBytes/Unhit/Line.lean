import MoulinHelped.Sealed.OnBytes.Unhit.Statement
import MoulinHelped.Sealed.OnBytes.Forks.Proof
import MoulinHelped.Sealed.OnBytes.Tables.Atoms
/-! # Processes on different draws keep different identifiers, while no two hashes meet -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} (N : Setting G V)

def oct (x : Point G) : Octet G := (N.input x).elim (.inr (.inr x)) fun f => .inr (.inl f)
def heeded : Octet G → Bool
  | .inr (.inl _) | .inr (.inr (.hash _)) | .inr (.inr (.draw ..)) | .inr (.inr (.nonce ..)) => true | _ => false
def opening64 : (z : Octet G) → Octet.Ans G z → Dig
  | .inr (.inl f), y => fun k => bytesOf f y k
  | .inr (.inr (.hash _)), y | .inr (.inr (.draw ..)), y | .inr (.inr (.nonce ..)), y => y
  | _, _ => 0
abbrev Notes (G : Setup) := Hop.Seen (Octet.Ans G)
def Has (L : Notes G) (x : Point G) (v : Dig) : Prop := ∃ e ∈ L, e.1 = oct N x ∧ opening64 e.1 e.2 = v
variable {N}
theorem Has.mono {L L' : Notes G} {x v} (h : Has N L x v) (s : L ⊆ L') : Has N L' x v := let ⟨e, m, u⟩ := h; ⟨e, s m, u⟩
theorem Has.eq (hG : G.Ok) (hN : N.Apart) {L : Notes G} (a : Hop.Apart opening64 L) {x x' v} (h : Has N L x v) (h' : Has N L x' v) : x = x' := by
  obtain ⟨e, m, u, w⟩ := h; obtain ⟨e', m', u', w'⟩ := h'
  have o : oct N x = oct N x' := u.symm.trans ((a e m e' m' (w.trans w'.symm)).trans u')
  unfold oct at o
  cases i : N.input x <;> cases i' : N.input x' <;> rw [i, i'] at o <;> cases o
  · rfl
  · exact Atom.whole.inj (oneToOne G V N hG hN (.whole x) (.whole x') _ i i')

/-- Each end of the program meets P, beside the log of its heeded calls. -/
def Logs : Octets G β → Notes G → (β → Notes G → Prop) → Prop
  | .ret a, L, P => P a L
  | .draw _ k, L, P => ∀ b, Logs (k b) L P
  | .ask z k, L, P => ∀ y, Logs (k y) (if heeded z then ⟨z, y⟩ :: L else L) P
theorem Logs.leaves {p : Octets G β} {L P} (h : Logs p L P) : Leaves (fun r => P r.1 r.2) (p.serve (logger heeded) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.bind {p : Octets G α} {f : α → Octets G β} {L P Q} (h : Logs p L P) (h' : ∀ a L', P a L' → Logs (f a) L' Q) : Logs (p >>= f) L Q := by
  induction p generalizing L with
  | ret a => exact h' _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.mono {p : Octets G β} {L} {P Q : β → Notes G → Prop} (h : Logs p L P) (u : ∀ a L', P a L' → Q a L') : Logs p L Q := by
  induction p generalizing L with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.grow {p : Octets G β} {P} (h : Leaves P p) {L₀ L : Notes G} (s : L₀ ⊆ L) : Logs p L fun a L' => L₀ ⊆ L' ∧ P a := by
  induction p generalizing L with
  | ret a => exact ⟨s, h⟩
  | draw q k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact fun y => ih y (h y) (by split; exacts [List.subset_cons_of_subset _ s, s])
theorem logs_hash (x : Raw) (L : Notes G) : Logs (N.value (.hash x)) L fun v L' => L ⊆ L' ∧ Has N L' (.hash x) v := by
  show Logs ((N.input (.hash x)).elim (spare _) fun f => (fun y => Point.cut (.hash x) (bytesOf f y)) <$> fn f) L _
  cases e : N.input (.hash x) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩
theorem logs_draw (h s) (L : Notes G) : Logs (N.value (.draw h s)) L fun v L' => L ⊆ L' ∧ Has N L' (.draw h s) v := by
  show Logs ((N.input (.draw h s)).elim (spare _) fun f => (fun y => Point.cut (.draw h s) (bytesOf f y)) <$> fn f) L _
  cases e : N.input (.draw h s) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩
theorem logs_nonce (u i p) (L : Notes G) : Logs (N.value (.nonce u i p)) L fun v L' => L ⊆ L' ∧ Has N L' (.nonce u i p) v := by
  show Logs ((N.input (.nonce u i p)).elim (spare _) fun f => (fun y => Point.cut (.nonce u i p) (bytesOf f y)) <$> fn f) L _
  cases e : N.input (.nonce u i p) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩

/-! ## What a step keeps of a process -/
theorem batch_step (level) (i : Party G) (l v) (m : Memory G) (k) (x : Command (types G V) ⊕ In G) (hx : ∀ t, x ≠ .inl (.other (.task t))) :
    Leaves (fun y => y.2.batch.isSome = m.batch.isSome) (Sessions.step level i l v m k x) := by
  have any {α} (p : Code G α) {f : α → Code G (Out G × Memory G)} (h : ∀ a, Leaves (fun y => y.2.batch.isSome = m.batch.isSome) (f a)) :
      Leaves (fun y => y.2.batch.isSome = m.batch.isSome) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun a _ => h a
  unfold Sessions.step; split
  · exact (hx _ rfl).elim
  · cases e : m.phases 0
    · exact rfl
    show Leaves _ (Sessions.sign ..); unfold Sessions.sign; split
    · split_ifs
      exacts [any _ fun _ => rfl, rfl]
    · exact rfl
  · rename_i e
    split
    · exact rfl
    split
    · refine any _ fun y => ?_
      rcases y with _ | y | p
      exacts [rfl, rfl, any _ fun _ => rfl]
    split
    swap; · exact rfl
    refine any _ fun y => ?_
    rcases y with _ | y | p
    · exact rfl
    · exact (congrArg Option.isSome e).symm
    cases p with
    | done κ =>
      show Leaves _ (commit ..); unfold commit; dsimp only; split
      exacts [any _ fun _ => (congrArg Option.isSome e).symm, rfl]
    | _ => exact any _ fun _ => (congrArg Option.isSome e).symm
  · rename_i e; exact (congrArg Option.isSome e).symm
  · exact rfl
variable {D : Form G V} {i : Party G} {l : Shares G}
theorem batch_inner (b : Proc G) (v old new k x) (hx : ∀ t, x ≠ .inl (.other (.task t))) :
    Leaves (fun y => y.2.batch.isSome = b.memory.batch.isSome) (b.inner i D l v old new k x) :=
  Hop.leaves_bind (leaves_via (batch_step D.level i l v b.memory k x hx) _) fun _ h => by
    dsimp only; split
    · split_ifs
      exacts [Hop.leaves_bind (Hop.leaves_true _) fun _ _ => h, h]
    · exact h
def Same (a b : Proc G) : Prop := b.t = a.t ∧ b.source = a.source ∧ b.nonce = a.nonce ∧ b.parts = a.parts
def Later (a b : Proc G) : Prop := Same a b ∧ b.rid = a.rid ∧ b.memory.batch.isSome = a.memory.batch.isSome
theorem later_take (a : Proc G) (armed) (x : Input G V) (hx : ¬ x matches .first ..) :
    Leaves (fun y => ∀ z ∈ y, Later a z.2) (a.take i D l armed x) := by
  have no : Leaves (fun y => ∀ z ∈ y, Later a z.2) (pure none : Steps G (Option (Word G × Proc G))) := fun _ u => by cases u
  have any {α} (p : Steps G α) {f : α → Steps G (Option (Word G × Proc G))} (h : ∀ u, Leaves (fun y => ∀ z ∈ y, Later a z.2) (f u)) :
      Leaves (fun y => ∀ z ∈ y, Later a z.2) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun u _ => h u
  have yes {w} {b : Proc G} (h : Later a b) : Leaves (fun y => ∀ z ∈ y, Later a z.2) (pure (some (w, b)) : Steps G (Option (Word G × Proc G))) :=
    fun _ u => by cases u; exact h
  have still : Later a a := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  unfold Proc.take; split
  · exact no
  cases x with
  | first => exact (hx rfl).elim
  | reply r handed tags sum list own =>
    dsimp only; split_ifs
    swap; · exact no
    refine any _ fun _ => ?_
    beta_reduce; split
    · exact yes still
    have rest (z : Bool) : Leaves (fun y => ∀ z ∈ y, Later a z.2) (if ¬ z = true ∨ r.request.1 ≠ [] then a.drop Word.nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent x => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D x (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D) := by
      split
      · exact yes still
      refine any _ fun _ => any _ fun _ => Hop.leaves_bind (batch_inner _ _ _ _ _ _ nofun) fun y hy => ?_
      dsimp only; split
      · exact any _ fun _ => any _ fun _ => yes ⟨still.1, rfl, hy⟩
      · exact yes ⟨still.1, rfl, hy⟩
      · unfold Proc.deposit; split
        exacts [any _ fun _ => any _ fun _ => any _ fun _ => yes ⟨still.1, rfl, hy⟩, yes ⟨still.1, rfl, hy⟩]
    split
    · exact rest _
    · exact any _ fun z => rest z
  | handed marks =>
    dsimp only; split_ifs
    exacts [any _ fun _ => yes still, no]
  | stop =>
    dsimp only; split_ifs
    swap; · exact no
    unfold Proc.stop; split_ifs
    exacts [no, any _ fun _ => any _ fun _ => any _ fun _ => yes still]
  | sign j r =>
    dsimp only; split_ifs
    swap; · exact no
    unfold Proc.sign; split
    swap; · exact no
    refine any _ fun _ => Hop.leaves_bind (batch_inner _ _ _ _ _ _ nofun) fun y hy z m => ?_
    split_ifs at m <;> cases m
    exact ⟨still.1, rfl, hy⟩
  | online j x tags =>
    dsimp only; split_ifs
    swap; · exact no
    unfold Proc.online; split
    swap; · exact no
    split
    swap; · exact no
    exact any _ fun _ => Hop.leaves_bind (batch_inner _ _ _ _ _ _ nofun) fun y hy => yes ⟨still.1, rfl, hy⟩
  | drop => dsimp only; split_ifs; exacts [yes still, no]
  | spoil j =>
    intro z m
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 m
    exact still
  | pass => exact no
  | fast j r =>
    dsimp only; split_ifs
    swap; · exact no
    unfold Proc.fast; split
    swap; · exact no
    split_ifs
    swap; · exact no
    refine any _ fun _ => any _ fun _ => ?_
    beta_reduce; split
    exacts [any _ fun _ => yes still, no]
  | sum j y =>
    dsimp only; unfold Proc.sum; split
    swap; · exact no
    split
    swap; · exact no
    refine any _ fun _ => ?_
    beta_reduce; split
    swap; · exact yes still
    have rest (ok : Bool) {b : Proc G} {w} (hb : Later a b) {q : Steps G (Option (Word G × Proc G))} (hq : Leaves (fun y => ∀ z ∈ y, Later a z.2) q) :
        Leaves (fun y => ∀ z ∈ y, Later a z.2) (if ¬ ok = true then pure (some (w, b)) else q) := by
      split
      exacts [yes hb, hq]
    dsimp only; split
    all_goals exact any _ fun ok => rest ok (by exact still) (any _ fun _ => any _ fun _ => yes (by exact still))
end MoulinHelped.Sealed.OnBytes.NoHit
