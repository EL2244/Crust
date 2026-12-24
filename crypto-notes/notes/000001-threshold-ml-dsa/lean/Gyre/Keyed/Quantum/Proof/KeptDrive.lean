import Gyre.Keyed.Quantum.Proof.KeptStep
/-! # The invariant is kept -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}
theorem W.enrols {n : ℕ} (f : Fin n → Party p × π.sig.PK × π.kem.EK) (b l) :
    W T z ν inlaid m (each n fun i => use (.enrol (f i).1 (f i).2.1 (f i).2.2)) b l fun _ b' l' => l' = l ∧ b'.signed = b.signed := by
  induction n generalizing b with
  | zero => exact .pure ⟨rfl, rfl⟩
  | succ n ih =>
    have one : W T z ν inlaid m (use (.enrol (f 0).1 (f 0).2.1 (f 0).2.2)) b l fun _ b' l' => l' = l ∧ b'.signed = b.signed := by
      unfold W walk use; rw [serve_call]
      simp only [hostC, service, serveWith]
      split
      · rw [Functor.map_map]; exact leaves_bind_all _ fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    refine one.bind fun _ b₁ l₁ h₁ => ?_
    obtain ⟨rfl, s₁⟩ := h₁
    exact (ih (fun i => f i.succ) b₁).bind fun _ b₂ l₂ h₂ => .pure ⟨h₂.1, h₂.2.trans s₁⟩
variable (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hν : Apart p ν) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include S he hν
theorem w_start {c} (hr : m.state.record = some c) (i job) :
    W T z ν inlaid m (drive enc mat Γ H E z.public (.start i job) m.state) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  unfold drive
  simp only [hr]
  refine .gives (gives_linksSigned enc c) fun l₁ a₁ => W.or_clash fun hc => ?_
  have nf : decide (m.state.forged = true ∨ ∃ j ∉ p.C, checkedV z enc m.book j .link (T.hash (.link c.purpose (c.keys j).2)) (c.sigs j) ∧
      (c.keys j).2 ≠ (z.public j).2) = false := decide_eq_false <| by
    rintro (h | ⟨j, hj, h, ne⟩)
    · rw [S.forged] at h; cases h
    · exact ne (S.link he a₁ hc hj ⟨j, rfl⟩ h)
  have same {l' A} (af : After T l l' A) := Post.signs S af (s := { m.state with record := some c, forged := false }) (b := m.book)
    ⟨hr.symm, rfl, rfl, rfl, fun _ => id, rfl, rfl⟩ fun _ => .inl
  rw [nf]
  split
  swap
  · exact .pure (same a₁)
  rename_i k hk
  split
  · exact .pure (same a₁)
  rename_i ok
  obtain ⟨hi, hn, -, inj⟩ := not_not.1 ok
  have fin {l₂ A} (a₂ : After T l l₂ A) (task d : Digest) (ht : match job with
      | .keygen => .task .keygen c.name none ∈ A ∧ task = T.hash (.task .keygen c.name none) ∧ d = 0
      | .sign a w B => .task (.sign a w B) c.name (some d) ∈ A ∧ task = T.hash (.task (.sign a w B) c.name (some d)) ∧
          .key k.rho k.t ∈ A ∧ d = T.hash (.key k.rho k.t)) :
      W T z ν inlaid m (do
        let e ← closed π.kem.keygen
        let v : Digest ← ask (.nonce m.state.procs.length i task e.1)
        let σ ← Typed.signOn enc i .hello (.hello task i v e.1)
        pure (({ hello := some (v, e.1), sigs := fun _ => σ } : Sent p π), ({ m.state with record := some c, forged := false, procs := m.state.procs ++
          [⟨i, job, task, (k.rho, k.t, d), k.s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] } : State p π)))
        m.book l₂ fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
    refine (W.closed _ (Q := fun _ b' l' => b' = m.book ∧ l' = l₂) fun _ => ⟨rfl, rfl⟩).bind fun e _ _ ⟨e₁, e₂⟩ => ?_
    subst e₁ e₂
    refine .gives (.ask _) fun l₃ a₃ => (W.signOn enc hi _ _ (Q := fun σ b' l' => After T l₃ l' {.hello task i (ν m.state.procs.length) e.1} ∧
      b' = { m.book with signed := (i, enc (.hello, T.hash (.hello task i (ν m.state.procs.length) e.1))) :: m.book.signed })
      fun σ l' a => ⟨a, rfl⟩).bind fun σ _ l₄ ⟨a₄, e₄⟩ => .pure ?_
    subst e₄
    have af := (a₂.trans a₃).trans a₄
    refine .inr ((and_iff_left_of_imp fun G => ?_).2 ⟨fun c' h => hr.symm.trans h, fun _ => rfl,
      fun x h => ⟨x, List.mem_append_left _ h, .refl x⟩, List.prefix_refl _, fun _ => id, fun _ _ _ _ => rfl⟩)
    refine S.grow G af (fun n y h => ?_) (fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl) (fun _ _ => ⟨c, rfl, inj⟩) rfl (fun _ => .inl) nofun
    · rcases lt_or_ge n m.state.procs.length with a | a
      · exact .inl ((List.getElem?_append_left a).symm.trans h)
      · rw [List.getElem?_append_right a] at h
        obtain ⟨e₁, e₂⟩ := List.getElem?_eq_some_iff.1 h
        have : n = m.state.procs.length := by simp at e₁; omega
        subst this
        simp only [Nat.sub_self, List.getElem_cons_zero] at e₂
        subst e₂
        refine .inr ⟨⟨hi, hn, rfl⟩, ⟨c, rfl, ?_⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
        cases job with
        | keygen =>
          obtain ⟨h₁, rfl, rfl⟩ := ht
          cases hk
          exact ⟨af.2.1 _ (.inl (.inl h₁)), rfl, rfl⟩
        | sign a w B =>
          obtain ⟨h₁, rfl, h₂, rfl⟩ := ht
          exact ⟨af.2.1 _ (.inl (.inl h₁)), af.2.1 _ (.inl (.inl h₂)), k, hk, rfl, rfl, rfl⟩
    · subst e
      exact ⟨hi, _, _, rfl, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, af.2.1 _ (.inr rfl)⟩
  cases job with
  | keygen => exact .gives ((Gives.hash _).map _) fun l₂ a₂ => fin (a₁.trans a₂) _ _ ⟨.inr rfl, rfl, rfl⟩
  | sign a w B =>
    exact .gives ((Gives.hash _).bind ((Gives.hash _).map _)) fun l₂ a₂ => fin (a₁.trans a₂) _ _ ⟨.inr (.inr rfl), rfl, .inr (.inl rfl), rfl⟩
theorem w_drive (mv : Move p π) (hd : ∀ n M a o, mv = .deal n M a o → m.state.record = none ∨ m.state.procs[n]? = none) :
    W T z ν inlaid m (drive enc mat Γ H E z.public mv m.state) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  have r := After.refl (T := T) l
  have same (o : Sent p π) : W T z ν inlaid m (pure (o, m.state)) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := .pure (Post.same S r)
  by_cases hs : ∃ i job c, mv = .start i job ∧ m.state.record = some c
  · obtain ⟨i, job, c, rfl, hr⟩ := hs; exact w_start S he hν mat Γ H E hr i job
  unfold drive
  split
  · split
    · rename_i h
      refine .map (.signOn enc h.1 _ _ fun σ l' a => Post.signs S a ⟨rfl, rfl, rfl, S.forged, fun _ => id, rfl, rfl⟩ fun a' ha => ?_)
      refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
      subst e; exact ⟨h.1, _, _, rfl, _, a.2.1 _ rfl⟩
    · exact same _
  · split
    · rename_i c hr _
      have e : m.state.procs = [] := by
        by_contra h; obtain ⟨c, hc, -⟩ := S.record h; rw [hr] at hc; cases hc
      refine .map ((W.enrols (fun i => (i, (c.keys i).1, (c.keys i).2)) _ _).mono fun _ b' l' ⟨e₁, e₂⟩ => ?_)
      subst e₁
      refine .inr ((and_iff_left_of_imp fun G => ?_).2 ⟨fun c' h => (by rw [hr] at h; cases h), fun h => (h e).elim,
        fun x h => ⟨x, h, .refl x⟩, List.prefix_refl _, fun _ => id, fun _ _ _ _ => rfl⟩)
      exact S.grow G r (fun _ _ => .inl) (fun a ha => .inl (e₂ ▸ ha)) (fun a b => (b a).elim) S.forged (fun _ => .inl) nofun
    · exact same _
  · rename_i i d
    by_cases hi : i ∈ p.C
    · refine .map ?_
      unfold W walk use; rw [serve_call]
      simp only [hostC, service, serveWith, if_pos hi]
      exact Post.same S r
    · refine .map (.sign hi _ fun σ => Post.signs S r ⟨rfl, rfl, rfl, S.forged, fun _ => id, rfl, rfl⟩ fun a ha => ?_)
      refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
      subst e; exact ⟨hi, _, _, rfl, trivial⟩
  · rename_i i name t
    cases m.state.stored i name with
    | none => exact same _
    | some k =>
      refine .gives (.hash _) fun l₁ a₁ => ?_
      by_cases hi : i ∈ p.C
      · refine .bind (P := fun _ b' l' => b' = m.book ∧ After T l₁ l' ∅) (.gives (.hash _) fun l₂ a₂ => ?_) fun σ _ l₂ ⟨e, a₂⟩ => .pure
          (e ▸ Post.signs S (a₁.trans a₂) ⟨rfl, rfl, rfl, S.forged, List.subset_cons_self _ _, rfl, rfl⟩ fun _ => .inl)
        unfold W walk use; rw [serve_call]
        simp only [hostC, service, serveWith, if_pos hi]
        exact ⟨rfl, a₂.mono (by simp)⟩
      · refine (W.signOn enc hi _ _ (Q := fun σ b' l' => Post T z ν inlaid enc m { m.state with approved := (i, (k.rho, k.t), t) :: m.state.approved } b' l')
          fun σ l₂ a₂ => ?_).bind fun _ _ _ h => .pure h
        refine Post.signs S (a₁.trans a₂) ⟨rfl, rfl, rfl, S.forged, List.subset_cons_self _ _, rfl, rfl⟩ fun a ha => ?_
        refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
        subst e
        exact ⟨hi, _, _, rfl, k.rho, k.t, t, _, a₂.1.subset (a₁.2.1 _ rfl), a₂.2.1 _ rfl, List.mem_cons_self⟩
  · exact (hs ⟨_, _, _, rfl, ‹_›⟩).elim
  · exact same _
  · rename_i n t x hx
    split
    · refine .last ((Gives.hash _).map _) fun l₁ a₁ => ?_
      have F := S.procs n x hx
      exact Post.touch S a₁ hx ⟨rfl, rfl, List.prefix_refl _, S.forged, List.subset_cons_self _ _, rfl⟩ (fun _ => .inl)
        (by simp [*]) (fun h => (F.idle h).2) F.objected F.keys ⟨fun _ => id, fun _ _ _ => .inl⟩ id F.seen
        fun d hd => .inr ⟨t, Option.some.inj hd ▸ a₁.2.1 _ rfl, List.mem_cons_self⟩
    · exact same _
  · rename_i hr hx
    rcases hd _ _ _ _ rfl with h | h
    · rw [h] at hr; cases hr
    · exact absurd (h.symm.trans hx) (by simp)
  · rename_i c x _ _ _ _ _ _ _ hr hx
    cases hb : x.batch with
    | none => exact same _
    | some b => exact w_step S he hν mat Γ H E hr hx hb _
  · exact same _
omit S he hν in
theorem gives_sieve (b) (mv : Move p π) : ∃ mv' A, Gives T z ν inlaid m b (sieve Γ H E m mv) mv' A ∧ (∀ n M a o, mv' = .deal n M a o → mv' = mv) ∧
    ∀ n τ, mv = .disclose n τ → ∃ τ', mv' = .disclose n τ' := by
  unfold sieve
  split
  · split
    · split
      · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩⟩
      · split
        · exact ⟨_, _, (gives_vouching _ _ _).map _, by simp⟩
        · exact ⟨_, _, (Gives.each fun i => gives_sharing _ _ _ _ _).map _, by simp⟩
        · exact ⟨_, _, (Gives.hash _).map _, by simp⟩
        · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩⟩
    · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩⟩
  · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩⟩
omit he hν in
/-- A process discloses only after its vote, which halts it. -/
theorem w_disclose (n τ) : W T z ν inlaid m (drive enc mat Γ H E z.public (.disclose n τ) m.state) m.book l fun y _ l' =>
    Clash l' ∨ (y.1.keys ≠ [] → ∀ x ∈ m.state.procs[n]?, x.halted = true) := by
  unfold drive
  cases hx : m.state.procs[n]? with
  | none => simp only [Move.proc, hx]; split <;> first | exact .pure (.inr (by simp)) | simp_all
  | some x =>
    have F := S.procs n x hx
    obtain ⟨c, hc, -⟩ := F.task
    simp only [Move.proc, hx, Option.mem_def.1 hc]
    cases hb : x.batch with
    | none => exact .pure (.inr (by simp))
    | some b =>
      simp only [Option.elim_some, step]
      refine .gives (.hash _) fun l₁ a₁ => .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => .pure (or_iff_not_imp_left.2 fun hc k y hy => ?_)
      cases hy
      split at k
      · rename_i h
        obtain ⟨u, V, a, h₁, h₂⟩ := F.halts b hb _ h.1
        obtain ⟨e₁, -, -, e₂⟩ := Node.statement.inj (same hc (a₂.1.subset (a₁.1.subset h₁)) (a₂.1.subset (a₁.2.1 _ rfl)))
        exact h₂ e₁ e₂
      · exact (k rfl).elim
end Gyre.Keyed.Typed.Lifted
