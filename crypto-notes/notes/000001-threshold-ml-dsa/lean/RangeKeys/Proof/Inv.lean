import RangeKeys.Proof.Next
/-! # What holds in every state that a run reaches -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function
variable {G : Setting} {a : Rho × Mat} {s s' : State G} {κ : Fin G.U} {l : Party G}

/-- Values that are set stay. -/
structure Process.Le (p p' : Process G) : Prop where
  got : ∀ i x, p.got i = some x → p'.got i = some x
  deal : ∀ x, p.deal = some x → p'.deal = some x
  plan : ∀ x, p.plan = some x → p'.plan = some x
  t : ∀ x, p.t = some x → p'.t = some x
  req : ∀ v x, p.req v = some x → p'.req v = some x
  known : ∀ v x, p.known v = some x → p'.known v = some x
structure State.Le (s s' : State G) : Prop where
  proc : ∀ κ l, (s.proc κ l).Le (s'.proc κ l)
  dealt : ∀ κ l, s.dealt κ l → s'.dealt κ l
  vouched : ∀ x ∈ s.vouched, x ∈ s'.vouched
theorem Process.Le.refl (p : Process G) : p.Le p :=
  ⟨fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
theorem State.Le.refl (s : State G) : s.Le s := ⟨fun _ _ => .refl _, fun _ _ => id, fun _ => id⟩
theorem update_stays {ι β : Type} [DecidableEq ι] {g : ι → Option β} {i : ι} (h : g i = none) (y : β) :
    ∀ j x, g j = some x → update g i (some y) j = some x := fun j x hj => by
  rw [update_of_ne (by rintro rfl; simp [h] at hj)]; exact hj
theorem put_le {p : Process G} (h : (s.proc κ l).Le p) (κ' l') : (s.proc κ' l').Le ((s.put κ l p).proc κ' l') := by
  rw [put_proc]; split
  · rename_i e; rw [e.1, e.2]; exact h
  · exact .refl _
theorem Next.le (h : Next a s κ l s') : s.Le s' := by
  have r := Process.Le.refl (s.proc κ l)
  cases h with
  | same => exact .refl _
  | dealt =>
    refine ⟨fun _ _ => .refl _, fun κ' l' h => ?_, fun _ => id⟩
    by_cases h1 : κ' = κ
    · subst h1
      by_cases h2 : l' = l
      · subst h2; simp
      · simpa [h2] using h
    · simpa [h1] using h
  | got i cm h _ => exact ⟨put_le { r with got := update_stays h _ }, fun _ _ => id, fun _ => id⟩
  | deal d h _ _ => exact ⟨put_le { r with deal := fun _ e => by simp [h] at e }, fun _ _ => id, fun _ => id⟩
  | plan π h _ _ => exact ⟨put_le { r with plan := fun _ e => by simp [h] at e }, fun _ _ => id, fun _ => id⟩
  | key π t terms _ h =>
    exact ⟨put_le { r with t := fun _ e => by simp [h] at e }, fun _ _ => id, fun _ => List.mem_cons_of_mem _⟩
  | req π v x _ _ _ h => exact ⟨put_le { r with req := update_stays h _ }, fun _ _ => id, fun _ => id⟩
  | known π v x c _ h => exact ⟨put_le { r with known := update_stays h _ }, fun _ _ => id, fun _ => id⟩
theorem State.Le.holdsDeal (h : s.Le s') {d} (x : s.HoldsDeal κ l d) : s'.HoldsDeal κ l d :=
  ⟨(h.proc ..).deal _ x.1, x.2.mono fun _ _ => (h.proc ..).deal _⟩
theorem State.Le.holdsPlan (h : s.Le s') {π} (x : s.HoldsPlan κ l π) : s'.HoldsPlan κ l π :=
  ⟨(h.proc ..).plan _ x.1, x.2.mono fun _ _ => (h.proc ..).plan _⟩
theorem State.Le.holdsRequest (h : s.Le s') {π v r} (x : s.HoldsRequest κ l π v r) : s'.HoldsRequest κ l π v r :=
  ⟨(h.proc ..).plan _ x.1, (h.proc ..).req _ _ x.2.1, x.2.2.mono fun _ _ ⟨e, r', hr, e'⟩ =>
    ⟨(h.proc ..).plan _ e, r', (h.proc ..).req _ _ hr, e'⟩⟩

/-- What the state says of one process. -/
structure Sound (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) : Prop where
  got : ∀ i ∉ G.C, p.got i ≠ none → s.dealt κ i
  deal : ∀ d, p.deal = some d → l ∉ G.C ∧ d.Ok ∧ ∀ i ∈ d.counted, p.got i = some (d.cm i)
  plan : ∀ π, p.plan = some π → π.Ok ∧ s.HoldsDeal κ l π.deal
  t : p.t ≠ none → ∃ π, s.HoldsPlan κ l π
  req : ∀ v, p.req v ≠ none → p.t ≠ none ∧ ∃ π, p.plan = some π ∧ v < π.size
  known : ∀ v, p.known v ≠ none → ∃ π r, s.HoldsRequest κ l π v r
structure Inv (a : Rho × Mat) (s : State G) : Prop where
  proc : ∀ κ l, Sound s κ l (s.proc κ l)
  vouched : ∀ x ∈ s.vouched, ∃ κ t terms, (s.proc κ x.1).t = some t ∧ x.2 = G.str (PK.of a t) terms
theorem Sound.lift {p : Process G} (h : Sound s κ l p) (le : s.Le s') : Sound s' κ l p :=
  ⟨fun i hi hp => le.dealt _ _ (h.got i hi hp), h.deal, fun π e => ⟨(h.plan π e).1, le.holdsDeal (h.plan π e).2⟩,
    fun e => (h.t e).imp fun _ => le.holdsPlan, h.req, fun v e => (h.known v e).imp fun _ x => x.imp fun _ => le.holdsRequest⟩
theorem inv_empty : Inv a (State.empty : State G) :=
  ⟨fun _ _ => ⟨fun _ _ h => (h rfl).elim, fun _ h => by simp [State.empty] at h, fun _ h => by simp [State.empty] at h,
    fun h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩, fun _ h => by simp [State.empty] at h⟩
theorem Inv.put (h : Inv a s) {p : Process G} (le : s.Le s') (e : s'.proc = (s.put κ l p).proc) (hp : Sound s' κ l p) :
    ∀ κ l, Sound s' κ l (s'.proc κ l) := fun κ' l' => by
  rw [e, put_proc]; split
  · rename_i x; rw [x.1, x.2]; exact hp
  · exact (h.proc κ' l').lift le
theorem Inv.next (h : Inv a s) (hl : l ∉ G.C) (n : Next a s κ l s') : Inv a s' := by
  have le := n.le
  have o := (h.proc κ l).lift le
  have old : ∀ x ∈ s.vouched, ∃ κ t terms, (s'.proc κ x.1).t = some t ∧ x.2 = G.str (PK.of a t) terms :=
    fun x hx => let ⟨κ, t, terms, e, e'⟩ := h.vouched x hx; ⟨κ, t, terms, (le.proc ..).t _ e, e'⟩
  cases n with
  | same => exact h
  | dealt => exact ⟨fun κ l => (h.proc κ l).lift le, old⟩
  | got i cm h1 h2 =>
    refine ⟨h.put le rfl { o with got := fun j hj hp => ?_, deal := fun d e => ?_ }, old⟩
    · by_cases x : j = i
      · subst x; exact h2 hj
      · exact o.got j hj (by simpa [x] using hp)
    · exact ⟨hl, (o.deal d e).2.1, fun j hj => update_stays h1 _ _ _ ((o.deal d e).2.2 j hj)⟩
  | deal d _ h2 h3 => exact ⟨h.put le rfl { o with deal := fun d' e => Option.some.inj e ▸ ⟨hl, h2, h3⟩ }, old⟩
  | plan π h1 h2 h3 =>
    refine ⟨h.put le rfl { o with plan := fun π' e => Option.some.inj e ▸ ⟨h3, le.holdsDeal h2⟩, req := fun v e => ?_ }, old⟩
    obtain ⟨-, π', e', -⟩ := o.req v e; simp [h1] at e'
  | key π t terms h1 _ =>
    refine ⟨h.put le rfl { o with t := fun _ => ⟨π, le.holdsPlan h1⟩, req := fun v e => ⟨by simp, (o.req v e).2⟩ },
      fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨κ, t, terms, by simp [State.put], rfl⟩
    · exact old x hx
  | req π v r h1 h2 h3 _ =>
    refine ⟨h.put le rfl { o with req := fun u e => ?_ }, old⟩
    by_cases x : u = v
    · subst x; exact ⟨h2, π, h1, h3⟩
    · exact o.req u (by simpa [x] using e)
  | known π v r c h1 _ =>
    refine ⟨h.put le rfl { o with known := fun u e => ?_ }, old⟩
    by_cases x : u = v
    · subst x; exact ⟨π, r, le.holdsRequest h1⟩
    · exact o.known u (by simpa [x] using e)
theorem host_inv (x : Move G) (h : Inv a s) : Leaves (fun r => Inv a r.2 ∧ s.Le r.2) (host a x s) :=
  leaves_mono (host_next a s x) fun _ hr => hr.elim (fun e => by rw [e]; exact ⟨h, .refl _⟩) fun ⟨_, _, hl, n⟩ => ⟨h.next hl n, n.le⟩
variable {E : Fin G.f ↪ Party G} {w : ℕ}
/-- An echoed plan is well formed, and its deal is the one that can be held. -/
theorem Inv.plan_ok (h : Inv a s) {π} (e : (s.proc κ l).plan = some π) : l ∉ G.C ∧ π.Ok ∧ π.deal.Ok ∧ s.HoldsDeal κ l π.deal :=
  let x := (h.proc κ l).plan π e; let y := (h.proc κ l).deal _ x.2.1; ⟨y.1, x.1, y.2.1, x.2⟩
theorem Inv.plan_deal (hG : G.Fit E w) (h : Inv a s) {π l' d} (e : (s.proc κ l).plan = some π) (x : s.HoldsDeal κ l' d) :
    d = π.deal := (agree G E w hG s κ l' l).1 _ _ x (h.plan_ok e).2.2.2
/-- A party that has echoed a request holds its plan. -/
theorem Inv.req_plan (h : Inv a s) {π v} (e : (s.proc κ l).plan = some π) (x : (s.proc κ l).req v ≠ none) :
    s.HoldsPlan κ l π ∧ v < π.size := by
  obtain ⟨h1, π', e', h2⟩ := (h.proc κ l).req v x
  obtain ⟨π'', h3⟩ := (h.proc κ l).t h1
  obtain rfl : π' = π := Option.some.inj (e'.symm.trans e)
  obtain rfl : π'' = π' := Option.some.inj (h3.1.symm.trans e)
  exact ⟨h3, h2⟩

theorem lazy_leaves {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (T) :
    ∀ x ∈ (lazy ν p T).support, P x := by
  induction p generalizing T with
  | ret a => intro x hx; simp only [lazy, PMF.support_pure, Set.mem_singleton_iff] at hx; exact hx ▸ h
  | draw p k ih => intro x hx; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx; exact ih b (h b) T x hb
  | ask z k ih =>
    intro x hx
    simp only [lazy] at hx
    split at hx
    · exact ih _ (h _) T x hx
    · obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx; exact ih b (h b) _ x hb
theorem play_inv (𝒜 : Adversary G) : Leaves (fun e => e.a = a ∧ Inv a e.s) (play a 𝒜) :=
  leaves_any _ fun _ => leaves_bind (leaves_via (leaves_serve_inv (I := Inv a)
    (fun x _ h => leaves_mono (host_inv x h) fun _ => And.left) _ inv_empty) _) fun _ h => leaves_any _ fun _ => ⟨rfl, h⟩
theorem chance_sure (𝒜 : Adversary G) {P : Ending G → Prop} (h : ∀ e : Ending G, Inv e.a e.s → P e) : chance 𝒜 P = 1 := by
  have : Leaves (· = True) (P <$> game 𝒜) := leaves_bind (P := P)
    (leaves_any _ fun a => leaves_mono (play_inv 𝒜) fun e he => h e (he.1 ▸ he.2)) fun e he => eq_true he
  have h1 := lazy_leaves Point.law this fun _ => none
  have h2 : lazy Point.law (P <$> game 𝒜) (fun _ => none) True = 1 :=
    (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm (fun x hx => h1 x hx) fun x hx => by
      obtain ⟨y, hy⟩ := PMF.support_nonempty (lazy Point.law (P <$> game 𝒜) fun _ => none)
      rw [Set.mem_singleton_iff.1 hx, ← h1 y hy]; exact hy)
  rw [chance, h2]; rfl
theorem apart_holds : Apart := fun G E w hG 𝒜 => chance_sure 𝒜 fun e h κ l π hp =>
  ⟨(h.plan_ok hp).2.1, (h.plan_ok hp).2.2.1, fun _ _ => h.plan_deal hG hp,
    fun x => by obtain ⟨π', y⟩ := (h.proc κ l).t x; exact Option.some.inj (y.1.symm.trans hp) ▸ y,
    fun v x => (h.req_plan hp x).2⟩
end RangeKeys
