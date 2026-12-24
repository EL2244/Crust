import Gyre.Keyed.Proof.TypedMoveAOuter
/-! # The move start -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem meaning_nonce {c : Core p π} {γ x n i j e} (h : c.meaning mat Γ H E γ x = some (.nonce n i j e)) : x = .nonce n i j e := by
  unfold Core.meaning at h
  split at h
  case h_9 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
  case h_12 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split_ifs at h
      simp [Option.bind_eq_some_iff] at h
    · cases h
  case h_13 =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    · cases h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split_ifs at h <;> simp [Option.bind_eq_some_iff] at h
  case h_14 => obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h; cases h; rfl
  all_goals simp [Option.bind_eq_some_iff] at h
/-- The nonce of a new process gets its meaning. -/
theorem nonce_get (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (i task ek) (nb : ¬ (r.next mat Γ H E g (.nonce s.procs.length i task ek)).2.bad) :
    (r.next mat Γ H E g (.nonce s.procs.length i task ek)).1.get (g.2 (.nonce s.procs.length i task ek)) = some (.nonce s.procs.length i task ek) := by
  have W := h.good.wf
  have new (i task ek) : In.nonce s.procs.length i task ek ∉ r.1.seen := fun e => lt_irrefl _ (h.asked _ _ _ _ e)
  have free : ∀ y ∈ r.1.means, ∀ i task ek, y.2 ≠ .nonce s.procs.length i task ek := by
    intro y hy i task ek e
    obtain ⟨hg, x, k, hx⟩ := W.source y hy
    have seen := (W.seen x).2 ⟨_, _, hx⟩
    rcases W.spec _ _ _ hx with ⟨γ, hm⟩ | ⟨n, i', task', ek', rfl, hm⟩
    · rw [hg, e] at hm
      exact new _ _ _ (meaning_nonce hm.symm ▸ seen)
    · have := hm _ hg
      rw [e] at this; cases this; exact new _ _ _ seen
  rw [next_plain id] at nb ⊢
  have fresh : r.1.means.find? (·.1 = g.2 (.nonce s.procs.length i task ek)) = none := by
    refine List.find?_eq_none.2 fun y hy e => nb ?_
    obtain ⟨-, x, k, hx⟩ := W.source y hy
    have := (W.lt _ _ _ hx).2.1
    rw [of_decide_eq_true e] at this
    simp only [Rec.after, Ghost.step, In.digest, new, if_false]
    exact .inr (.inr (mem_union_left _ this))
  have hm (γ) : r.1.meaning mat Γ H E γ (.nonce s.procs.length i task ek) = some (.nonce s.procs.length i task ek) := if_pos free
  simp only [Rec.after, Core.after, Core.before, In.digest, new, if_false, Core.get, hm, List.find?_append]
  erw [fresh]
  simp [val, Core.route]
/-- A new process on all sides. -/
theorem Rel.born (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (L : Later r r') (good : Good mat Γ H E g r')
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n ≤ s.procs.length) {a a' a₀} (B : Books g z enc enc₀ s.record s.approved r' a a' a₀)
    {x y f c} (T : Twins g s.approved r' s.procs.length x y f) (q : shareOf t y = some x.s1) (hc : s.record = some c)
    (inj : Function.Injective fun l => (c.keys l).1) :
    Rel mat Γ H E g z enc enc₀ { s with procs := s.procs ++ [x] } (a, r') { d with core := r'.1, book := a', faces := d.faces ++ [f] }
      { t with procs := t.procs ++ [y] } a₀ :=
  ⟨rfl, good, B, by simpa using h.length, fun n u hu => by
    rcases lt_or_ge n s.procs.length with e | e
    · rw [List.getElem?_append_left e] at hu
      obtain ⟨v, w, hv, hw, U, k⟩ := h.procs n u hu
      exact ⟨v, w, by rw [List.getElem?_append_left (h.length.1 ▸ e), hv], by rw [List.getElem?_append_left (h.length.2 ▸ e), hw],
        U.mono L, k⟩
    · rw [List.getElem?_append_right e, List.getElem?_singleton] at hu
      split_ifs at hu with e'
      cases hu
      obtain rfl : n = s.procs.length := by omega
      exact ⟨y, f, by rw [← h.length.1]; exact List.getElem?_concat_length, by rw [← h.length.2]; exact List.getElem?_concat_length, T, q⟩,
    fun n i j e hm => by simpa [Nat.lt_succ_iff] using hn n i j e hm, h.disk.imp fun _ _ k => ⟨k.1, L.grows.label k.2.1, k.2.2⟩,
    h.first.imp fun _ _ k => ⟨k.1.mono L.grows, L.grows.batch k.2.1, L.grows.script k.2.2.1, k.2.2.2⟩, h.desk,
    ⟨h.sound.1.1, fun e => by rw [hc] at e; cases e⟩, fun c' e _ => by cases hc.symm.trans e; exact inj⟩
theorem calm_linksSigned {o} (c : Record p π) : Calm o (linksSigned enc c) := .each fun _ => calm_signedBy ..
/-- A link key of an honest party that passes is its own. -/
theorem links_true (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {c ok d'} (e : ev mat Γ H E g z b (linksSigned enc c) r = (ok, r')) (nb : ¬ r'.2.bad)
    (h' : Rel mat Γ H E g z enc enc₀ s (b, r') d' t b₀) : ¬ ∃ l ∉ p.C, ok l ∧ (c.keys l).2 ≠ (z.public l).2 := by
  rintro ⟨l, hl, k, ne⟩
  have P := ev_each_post (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps F.ok
    (f := fun l => signedBy enc l .link (.link c.purpose (c.keys l).2) (c.sigs l)) (I := fun _ => True)
    (P := fun l v r => v → ∃ e σ, Logged r (.link c.purpose (c.keys l).2) e ∧ peek z b (.verify l (enc (.link, e)) σ))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ k L v => (k v).imp fun _ => .imp fun _ q => ⟨q.1.mono L, q.2⟩)
    (fun l r good _ nb => by
      rw [ev_signedBy] at nb ⊢
      exact fun ⟨σ, _, v⟩ => ⟨_, σ, hash_logged F good _ nb, v⟩) h.good trivial (by rw [← linksSigned, e]; exact nb) l
  rw [← linksSigned, e] at P
  obtain ⟨a, σ, lg, v⟩ := P k
  obtain ⟨u, lg'⟩ := h'.books.honest F.inj hl v
  exact ne (Node.link.inj (lg.eq h'.good.wf lg')).2
theorem calm_naming {o} (c : Record p π) (job k) : Calm o (naming c job k) := by
  cases job; exacts [.map _ (calm_hash _), (calm_hash _).bind fun _ => .map _ (calm_hash _)]
/-- The task of a job means the job below. -/
theorem naming_post (F : Fine Γ z z' enc enc₀) (good : Good mat Γ H E g r) {c : Record p π} {job job₀ k task e} (hj : Means r.1 job job₀)
    (hk : ∀ a w B, job₀ = .sign a w B → k = (a.rho, a.t)) (he : ev mat Γ H E g z b (naming c job k) r = ((task, e), r')) (nb : ¬ r'.2.bad) :
    r'.1.task task = some job₀ ∧ ∀ a w B, job₀ = .sign a w B → r'.1.get e = some (.key a.rho a.t) := by
  cases job with
  | keygen =>
    cases hj; cases he
    obtain ⟨_, _, q⟩ := (hash_logged F good _ nb).get (next_good F.keeps F.ok good _ nb)
    exact ⟨(congrArg (Option.bind · _) q).trans rfl, nofun⟩
  | sign name w B =>
    obtain ⟨a, ha, rfl⟩ := hj
    cases hk a w B rfl; cases he
    have L₂ := next_later (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps F.ok (r.next mat Γ H E g (.hash (.key a.rho a.t)))
      (.hash (.task (.sign name w B) c.name (some (g.2 (.hash (.key a.rho a.t))))))
    have n₁ := fun q => nb (L₂.bad q)
    have g₁ := next_good F.keeps F.ok good _ n₁
    have g₂ := next_good F.keeps F.ok g₁ _ nb
    have key := get_key g₂ ((hash_logged F good _ n₁).mono L₂)
    obtain ⟨n, _, q⟩ := (hash_logged F g₁ _ nb).get g₂
    have h₁ : (Core.sized _ n).label name = _ := L₂.grows.label ((next_later F.keeps F.ok r _).grows.label ha)
    have h₂ : (Core.sized _ n).get _ = _ := key
    refine ⟨?_, fun _ _ _ e => by cases e; exact key⟩
    simp only [Core.meaning, Option.bind_eq_bind, Option.pure_def] at q
    erw [h₁, Option.bind_some, if_pos h₂] at q
    exact (congrArg (Option.bind · _) q).trans rfl
theorem start_goes (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {c i job job₀ rho u s1} (hc : s.record = some c) (hi : i ∉ p.C)
    (hn : s.procs.length < p.procs) (inj : Function.Injective fun l => (c.keys l).1) (hj : Means r.1 job job₀)
    (key : ∀ a w B, job₀ = .sign a w B → (rho, u) = (a.rho, a.t) ∧ t.stored i a = some s1) (zero : job₀ = .keygen → s1 = 0) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (do
        let (task, k) ← naming c job (rho, u)
        let e ← closed π.kem.keygen
        let v : Digest ← ask (.nonce s.procs.length i task e.1)
        let σ ← signOn enc i .hello (.hello task i v e.1)
        pure (({ hello := some (v, e.1), sigs := fun _ => σ } : Sent p π), { s with procs := s.procs ++
          [⟨i, job, task, (rho, u, k), s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] })) (b, r))
      (law2 Γ H E g z enc₀ (do
        let (task, k) ← own z' mat Γ H E (naming c job (rho, u))
        let some job' := (← get).core.task task | pure {}
        let some e := (← move (.start i job')).ek | pure {}
        let v : Digest ← own z' mat Γ H E (ask (π := π) (.nonce s.procs.length i task e))
        let σ ← own z' mat Γ H E (signOn enc i .hello (.hello task i v e))
        modify fun s => { s with faces := s.faces ++ [⟨i, job, task, (rho, u, k), (v, e), none, none, 0, none⟩] }
        pure { hello := some (v, e), sigs := fun _ => σ }) d (t, b₀)) := by
  refine public_bind F h (calm_naming ..) fun ⟨task, k⟩ r₂ d₂ he nb L₂ h₂ _ => ?_
  obtain ⟨ht, hk⟩ := naming_post F h.good hj (fun a w B e => (key a w B e).1) he nb
  dsimp only
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [show d₂.core = r₂.1 from h₂.core, ht]
  rw [law2_bind, law2_move]
  simp only [Keyed.drive]
  rw [if_pos ⟨hi, h.length.1 ▸ hn, by cases job₀; exacts [trivial, by simp [(key _ _ _ rfl).2]]⟩, law1_closed, lawR_closed, PMF.map_bind,
    PMF.bind_bind]
  refine alike_bind _ fun e => ?_
  rw [lawR_then, lawR_sign hi, PMF.pure_bind, lawR, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [law2_bind, law2_ask (r := r₂) h₂.core, PMF.pure_bind, law1_bind, law1_ask, PMF.pure_bind]
  dsimp only
  generalize hv : val g r₂.1 (.nonce s.procs.length i task e.1) = v
  generalize h₃ : r₂.next mat Γ H E g (.nonce s.procs.length i task e.1) = r₃
  have L₃ : Later r₂ r₃ := h₃ ▸ next_later F.keeps F.ok _ _
  rw [signOn, own_bind, bind_assoc, bind_assoc, law1_step (o := false) (calm_hash _), ev_hash, law2_bind,
    law2_hash F (r := r₃) (by exact h₂.books) rfl, PMF.pure_bind]
  dsimp only
  have L₄ := next_later (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps F.ok r₃ (.hash (.hello task i v e.1))
  by_cases nb₄ : (r₃.next mat Γ H E g (.hash (.hello task i v e.1))).2.bad
  · exact bad_alike F nb₄ _ _
  have nb₃ := fun q => nb₄ (L₄.bad q)
  have g₃ : Good mat Γ H E g r₃ := h₃ ▸ next_good F.keeps F.ok h₂.good _ (h₃ ▸ nb₃)
  have gv : r₃.1.get v = some (.nonce s.procs.length i task e.1) := hv ▸ h₃ ▸ nonce_get h₂ i task e.1 (h₃ ▸ nb₃)
  have L := L₃.trans L₄
  refine sign_bind F hi fun σ => alike_pure fun _ => ⟨rfl, h₂.born L (next_good F.keeps F.ok g₃ _ nb₄) (fun n i' j e' hm => ?_)
    ((h₂.books.grow L).sign (m := (.hello, _)) (fun _ => List.mem_cons_of_mem _)
      ⟨task, v, e.1, _, job₀, hash_logged F g₃ _ nb₄, L₄.grows.get _ _ gv, L.grows.task ht, h.length.1 ▸ List.mem_cons_self⟩)
    ⟨hi, rfl, ⟨hj.mono (L₂.trans L).grows, L.grows.task ht⟩, fun a w B q => ⟨(Prod.mk.inj (key a w B q).1).1,
      (Prod.mk.inj (key a w B q).1).2, L.grows.get _ _ (hk a w B q)⟩, L₄.grows.get _ _ gv, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩ ?_ hc inj⟩
  · have := seen_next (by simp) hm
    rw [← h₃, next_plain id] at this
    rcases seen_after this with q | q
    · cases q; rfl
    · exact (h₂.asked _ _ _ _ q).le
  · cases job₀
    exacts [congrArg some (zero rfl).symm, (key _ _ _ rfl).2]
theorem mirrors_start (F : Fine Γ z z' enc enc₀) (i job) : Mirrors mat Γ H E g z z' enc enc₀ (.start i job) := by
  rintro s ⟨b, r⟩ d t b₀ h
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hc : s.record with _ | c
  · simp only [drive, h.desk.2.1, hc]; exact alike_pure fun _ => ⟨rfl, h⟩
  simp only [drive, h.desk.2.1, hc, names_stored h]
  rw [h.length.2]
  refine public_bind F h (calm_linksSigned c) fun ok r₁ d₁ he nb L₁ h₁ _ => ?_
  rw [show decide (s.forged = true ∨ ∃ l ∉ p.C, ok l ∧ (c.keys l).2 ≠ (z.public l).2) = s.forged by
    rw [h.sound.1.1]; exact decide_eq_false (not_or.2 ⟨nofun, links_true F h he nb h₁⟩), ← hc]
  cases job with
  | keygen =>
    dsimp only
    split_ifs with q
    · exact start_goes F h₁ hc q.1 q.2.1 q.2.2.2 rfl nofun fun _ => rfl
    · exact alike_pure fun _ => ⟨rfl, h₁⟩
  | sign name w B =>
    dsimp only
    rw [show State.stored _ i name = s.stored i name from rfl]
    rcases hk : s.stored i name with _ | k
    · exact alike_pure fun _ => ⟨rfl, h₁⟩
    obtain ⟨a, ha, e₁, e₂⟩ := stored_label h₁ hk
    dsimp only [Option.map_some]
    split_ifs with q
    · exact start_goes F h₁ hc q.1 q.2.1 q.2.2.2 ⟨a, ha, rfl⟩
        (fun _ _ _ e => by cases e; exact ⟨by rw [e₁, e₂], by rw [stored_eq h₁ ha, hk]; rfl⟩) nofun
    · exact alike_pure fun _ => ⟨rfl, h₁⟩
end Gyre.Keyed.Typed
