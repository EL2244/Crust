import GyreHelped.Links.Proof.Follow.Face
/-! # Takes, shares and pads, for the three rounds of signing -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s t : State p L}

theorem find_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {P : α → Bool}
    {P' : β → Bool} (e : ∀ a b, R a b → P a = P' b) {a : α} (ha : l.find? P = some a) : ∃ b, l'.find? P' = some b ∧ R a b := by
  induction h with
  | nil => cases ha
  | @cons x y l l' r _ ih =>
    by_cases k : P x
    · rw [List.find?_cons_of_pos k] at ha; cases ha
      exact ⟨y, List.find?_cons_of_pos (e _ _ r ▸ k), r⟩
    · rw [List.find?_cons_of_neg k] at ha
      obtain ⟨b, hb, r'⟩ := ih ha
      exact ⟨b, by rw [List.find?_cons_of_neg (e _ _ r ▸ k)]; exact hb, r'⟩
theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) :
    ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, r'⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r'⟩
theorem label_get {c : Core p} {d : Digest} {lb : Label p} : c.label d = some lb ↔ c.get d = some (.label lb) := by
  unfold Core.label
  cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem Wire.label_inj (h : Wire X w) {d d' : Digest} {lb : Label p} (e : w.c.label d = some lb) (e' : w.c.label d' = some lb) :
    d = d' := h.apart d d' _ (label_get.1 e) (label_get.1 e') fun _ => by simp

/-- The shadow takes what the party takes. -/
theorem Shadow.took (h : Shadow s t) (a : Attempt p) : t.took a = (s.took a).map fun y => (y.1.face, y.2) := by
  unfold State.took
  rw [h.takes, List.find?_map, Option.bind_map, Option.map_bind]
  refine Option.bind_congr fun y _ => ?_
  simp only [Function.comp_def, Option.map_bind]
  refine Option.bind_congr fun P _ => ?_
  split <;> rfl
/-- What a live take of an attempt is, in the real and in the ideal game. -/
structure Took (X : Ctx p L κ) (w : St p L κ) (s : State p L) (a : Attempt p) (y : Take p L) (D : Vec 6 Fq) (lb : Label p) : Prop where
  mem : y ∈ s.takes
  i : y.i = a.1
  run : y.run = a.2.1
  lab : y.lab = a.2.2.1
  tie : TakeTie X w y lb
  took : w.I.took (lb, a.2.2.2) a.1 = some y.face.masks
  pub : Name.pub (lb, a.2.2.2) = some (false, D)
  group : a.2.2.2.1 ∈ y.rq.groups
  honest : a.1 ∉ p.Cs
  signer : a.1 ∈ y.rq.signers
  key : (s.holderKey X.E X.sl a.1 a.2.1).isSome
theorem Rel.took (F : Facts X) (h : Rel X w s t) {a : Attempt p} {y : Take p L} {D : Vec 6 Fq} (e : s.took a = some (y, D)) :
    ∃ lb, Took X w s a y D lb := by
  obtain ⟨y', hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨P, hP, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · cases e
  rename_i hv
  cases e
  have k := List.find?_some hy
  simp only [decide_eq_true_eq] at k
  obtain ⟨e₀, he₀, h0, tie0, -⟩ := forall₂_left h.takes (List.mem_of_find?_eq_some hy)
  obtain ⟨e, he, h1, tie, h3⟩ := find_forall₂ h.takes (P' := fun e => e.1 = a.1 ∧ e.2.1 = e₀.2.1) (fun z e ⟨r1, r2, _⟩ => by
    refine decide_eq_decide.2 ⟨fun ⟨a1, a2, a3⟩ => ⟨r1.trans a1, ?_⟩, fun ⟨a1, a2⟩ => ⟨r1.symm.trans a1, ?_, ?_⟩⟩
    · have := r2.label; rw [a3, ← k.2.2, tie0.label] at this; exact (Option.some.inj this).symm
    · rw [← r2.run, a2, tie0.run, k.2.1]
    · rw [← k.2.2]; exact h.wire.label_inj (a2 ▸ r2.label) tie0.label) hy
  have k' := List.find?_some he
  simp only [decide_eq_true_eq] at k'
  have hm : (e.1, e.2.1, e.2.2) ∈ w.I.takes := List.mem_of_find?_eq_some he
  obtain ⟨b1, b2, b3⟩ := (F.basic _ h.reached).2.takes _ _ _ hm
  obtain ⟨i, hi, hP⟩ := Option.bind_eq_some_iff.1 hP
  refine ⟨e.2.1, List.mem_of_find?_eq_some hy, k.1, k.2.1, k.2.2, tie, ?_, ?_, ?_, k'.1 ▸ b1, ?_, ?_⟩
  · simp only [Engine.State.took, k'.2]; rw [he]; exact congrArg some h3
  · simp only [Name.pub, tie.groups, tie.pub, hi, Option.bind_some, hP, Option.map_some]
    exact congrArg some (Prod.ext (by simpa using hv) rfl)
  · exact List.isSome_idxOf?.1 (by rw [hi]; rfl)
  · rw [← tie.signers, ← k'.1]; exact b2
  · refine (F.holderKey w s t a.1 a.2.1 h).2.2 ?_
    rw [← k'.1, ← k.2.1, ← tie.run]; exact b3

/-- The share that the ideal game computes is the one that the signer holds. -/
theorem Took.share {a : Attempt p} {y : Take p L} {D : Vec 6 Fq} {lb : Label p} (h : Took X w s a y D lb) :
    eval X.g ((shareOf (Q := Empty) (R := fun _ => Unit) (lb, a.2.2.2) a.1 y.face.masks).via oracleOf) = y.share a := by
  simp only [shareOf, via_bind, via_pure, eval_bind, eval_pure, eval_via, eval_each, Take.share, Deal.handoffHeld, h.tie.senders]
  refine sum_congr rfl fun b hb => ?_
  rw [if_pos hb]
  by_cases k : b ∈ p.Ch
  · simp [k, Take.face]
  · rw [if_neg k, h.tie.masks _ h.group b hb k, h.i]; rfl

/-- A signer's pad is the ideal game's pad and those with corrupt signers. -/
theorem pad_sim {Γ : Type} [AddCommGroup Γ] {j : Fin p.N} {S : Finset (Fin p.N)} {rd : Fin p.N → Bool → Code p L κ Γ}
    (P : Fin p.N × Fin p.N → Γ) (hw : Wire X w) (hj : j ∈ S \ p.Cs)
    (bad : ∀ w' i out, Wire X w' → i ∈ p.Cs → X.Sim (rd i out) (rd i out) w' fun a b w'' => a = b ∧ Wire X w'' ∧ Calm ∅ w' w'')
    (good : ∀ w' i (out : Bool), Wire X w' → Calm ∅ w w' → i ∉ p.Cs → X.Sim (rd i out) (pure ()) w' fun a _ w'' =>
      a = P (if out then (j, i) else (i, j)) ∧ Wire X w'' ∧ Calm ∅ w' w'') :
    X.Sim (pad (fun _ => True) j S rd) (pad Role.Bad j S rd) w fun z z' w' =>
      z = shareOut (S \ p.Cs) P j + z' ∧ Wire X w' ∧ Calm ∅ w w' := by
  refine Ctx.Sim.map ((Ctx.Sim.each (S := fun i a b => a = (if i ∈ (S \ p.Cs).erase j then
    (if j < i then P (min j i, max j i) else -P (min j i, max j i)) else 0) + b) hw fun i w' hw' k => ?_).mono
    fun v v' w' ⟨e, r⟩ => ⟨?_, r⟩)
  · by_cases hi : i ∈ S.erase j
    swap
    · have : i ∉ (S \ p.Cs).erase j := fun e => hi (mem_erase.2 ⟨(mem_erase.1 e).1, (mem_sdiff.1 (mem_erase.1 e).2).1⟩)
      rw [if_neg (show ¬ (i ∈ S.erase j ∧ True) from fun e => hi e.1),
        if_neg (show ¬ (i ∈ S.erase j ∧ Role.Bad (p := p) (.inr i)) from fun e => hi e.1)]
      exact .pure fun _ => ⟨by simp [this], hw', .refl ..⟩
    rw [if_pos (show i ∈ S.erase j ∧ True from ⟨hi, trivial⟩)]
    by_cases c : i ∈ p.Cs
    · have : i ∉ (S \ p.Cs).erase j := fun e => (mem_sdiff.1 (mem_erase.1 e).2).2 c
      rw [if_pos (show i ∈ S.erase j ∧ Role.Bad (p := p) (.inr i) from ⟨hi, c⟩)]
      refine .ite Iff.rfl (fun _ => (bad w' i true hw' c).mono fun a b _ e => ⟨by simp [this, e.1], e.2⟩) fun _ =>
        .map ((bad w' i false hw' c).mono fun a b _ e => ⟨by simp [this, e.1], e.2⟩)
    · have m : i ∈ (S \ p.Cs).erase j := mem_erase.2 ⟨(mem_erase.1 hi).1, mem_sdiff.2 ⟨(mem_erase.1 hi).2, c⟩⟩
      rw [if_neg (show ¬ (i ∈ S.erase j ∧ Role.Bad (p := p) (.inr i)) from fun e => c e.2)]
      have z : (pure 0 : Code p L κ Γ) = (fun _ => 0) <$> (pure () : Code p L κ Unit) := rfl
      by_cases lt : j < i
      · rw [if_pos lt, z, ← id_map (rd i true)]
        exact .map ((good w' i true hw' k c).mono fun a b _ e => ⟨by simp [m, lt, lt.le, e.1], e.2⟩)
      · have le : i ≤ j := not_lt.1 lt
        rw [if_neg lt, z]
        exact .map ((good w' i false hw' k c).mono fun a b _ e => ⟨by simp [m, lt, le, e.1], e.2⟩)
  · rw [funext e, sum_add_distrib, shareOut, if_pos hj, Pads.zs, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- A round changes the rounds' records alone. -/
theorem Rel.round (F : Facts X) (h : Rel X w s t) {m e v} {m' e' v' ch} (I' : Engine.State p L)
    (hI : I' = { w.I with msg1 := m, e2 := e, v3 := v }) (hr : Reached X.H X.E X.sl X.ω I') (hw : Wire X (w.at I'))
    (rounds : ∀ y ∈ s.takes, ∀ lb ∈ w.c.label y.lab, ∀ g l, m (lb, g, l) y.i = m' (y.i, y.run, y.lab, g, l) ∧
      e (lb, g, l) y.i = e' (y.i, y.run, y.lab, g, l) ∧ v (lb, g, l) y.i = v' (y.i, y.run, y.lab, g, l))
    (chain : ∀ a x, m' a = some x → ∃ lb ∈ w.c.label a.2.2.1, w.c.get (ch a) =
      some ((e' a).elim (.d1 ((lb, a.2.2.2), x)) fun e => .d2 ((lb, a.2.2.2), x, e)))
    (begun : ∀ a, (m' a).isSome → (s.took a).isSome)
    (order : (∀ a, (e' a).isSome ∨ (v' a).isSome → (m' a).isSome) ∧ ∀ a j, (e a j).isSome ∨ (v a j).isSome → (m a j).isSome) :
    Rel X (w.at I') { s with msg1 := m', e2 := e', v3 := v', chain := ch } { t with msg1 := m', e2 := e', v3 := v', chain := ch } := by
  subst hI
  have sh := h.shadow
  exact ⟨hw, ⟨sh.batches, sh.keys, sh.takes, sh.accepted, sh.born, sh.spent, sh.nonces, rfl, rfl, rfl, rfl⟩, hr,
    ⟨h.coins.batch, h.coins.key⟩, h.batches, h.keys, h.born, h.spent, h.nonces, h.accepted,
    h.takes.imp fun _ _ r => ⟨r.1, ⟨r.2.1.label, r.2.1.run, r.2.1.groups, r.2.1.signers, r.2.1.senders, r.2.1.pub, r.2.1.masks⟩, r.2.2⟩,
    h.starts, h.issued, h.caps,
    fun x hx => let k := h.batch x hx; ⟨k.kid, k.made, k.unjoined, k.joined⟩,
    fun x hx => let k := h.key x hx; ⟨k.rid, k.linked, k.dg, k.streams, k.own, k.made, k.said, k.kid, k.passed⟩,
    h.kids, h.stored, h.storedOnce, fun r a b z e => by
      obtain ⟨j, h1, h2, h3⟩ := h.made r a b z e
      exact ⟨j, h1, h2, by cases z <;> exact h3⟩,
    rounds, chain, begun, order, h.dealt⟩
/-- Two takes name one attempt of the ideal game just when they name one attempt of the parties. -/
theorem Rel.same (h : Rel X w s t) {a : Attempt p} {y : Take p L} {D : Vec 6 Fq} {lb : Label p} (k : Took X w s a y D lb)
    {y' : Take p L} (hy : y' ∈ s.takes) {lb' : Label p} (hl : w.c.label y'.lab = some lb') (g : ℕ) (l : Fin p.κ) :
    ((lb', g, l) = (lb, a.2.2.2) ∧ y'.i = a.1) ↔ (y'.i, y'.run, y'.lab, g, l) = a := by
  obtain ⟨e, -, -, tie, -⟩ := forall₂_left h.takes hy
  have e1 : e.2.1 = lb' := Option.some.inj (tie.label.symm.trans hl)
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h1
    have := h.wire.label_inj hl k.tie.label
    rw [h2, ← tie.run, e1, k.tie.run, k.run, this, k.lab, h3]
  · rintro rfl
    have := k.tie.label
    rw [k.lab, hl] at this
    exact ⟨by rw [Option.some.inj this], rfl⟩
end GyreHelped.Links
