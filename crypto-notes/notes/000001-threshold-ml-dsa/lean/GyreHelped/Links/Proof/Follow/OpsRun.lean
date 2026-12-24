import GyreHelped.Links.Proof.Follow.OpsWire
/-! # The calls of the links on whole tables -/
noncomputable section
namespace GyreHelped.Links.OpsProof
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ}

section Only
variable {Q α β : Type} {R : Q → Type} {P : Q → Prop}
/-- Each call of the program meets `P`. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.pure (a : α) : Only P (pure a : Prog Q R α) := trivial
theorem Only.bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Only P c) (hf : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {c : Prog Q R α} (f : α → β) (h : Only P c) : Only P (f <$> c) := h.bind fun _ => trivial
theorem Only.call {x : Q} (h : P x) : Only P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Only.ite {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : Only P a) (hb : Only P b) : Only P (if c then a else b) := by
  split <;> assumption
theorem Only.elim {o : Option β} {a : Prog Q R α} {f : β → Prog Q R α} (ha : Only P a) (hf : ∀ b, Only P (f b)) :
    Only P (o.elim a f) := by cases o; exacts [ha, hf _]
theorem Only.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Only.eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (eachOf f) :=
  (Only.each fun _ => h _).map _
theorem eval_eachOf {ι : Type} [Fintype ι] (g : (x : Q) → R x) (f : ι → Prog Q R α) : eval g (eachOf f) = fun i => eval g (f i) := by
  simp only [Links.eachOf, eval_map, eval_each, Equiv.symm_apply_apply]
end Only

section Generic
variable {N : Net} {S : ℕ} (z : Kem.Seeds κ (N.Pair S) (N.Link S)) (g : (x : N.Cell κ) → x.Out)
/-- A cell that is read at its own place and makes no nonce. -/
def Plain : N.Cell κ → Prop | .inr (.use ..) | .inr (.nonce ..) => False | _ => True
theorem only_pub (x : N.Raw κ) : Only Plain (Net.pub x) := Only.call (P := Plain) (x := .inl x) trivial
theorem only_tagged (r a b t) : Only Plain (Net.priv (.tag r a b t) : N.Tables κ _) := Only.call (P := Plain) (x := .inr (.tag ..)) trivial
theorem only_peers {β : Type} (a : N.P) {f : N.P → N.Tables κ β} (h : ∀ b, Only Plain (f b)) : Only Plain (Net.peers a f) :=
  Only.eachOf fun b => Only.ite ((h b).map _) (Only.pure _)
theorem only_keyWith (f r s a b k c) : Only Plain (Net.keyWith z f r s a b k c) :=
  Only.ite (Only.pure _) (Only.ite (Only.call (P := Plain) (x := .inr (.key ..)) trivial) (only_pub _))
theorem only_raw (x b) : Only Plain (Net.ideal z (.raw x) b) := (only_pub x).map _
theorem only_tag (r a p t b) : Only Plain (Net.ideal z (.tag r a p t) b) :=
  Only.elim (Only.pure _) fun _ => Only.ite ((only_tagged ..).map _) ((only_pub _).map _)
theorem only_test (r a S t τ b) : Only Plain (Net.ideal z (.test r a S t τ) b) := by
  simp only [Net.ideal]
  refine Only.ite (Only.bind (Only.eachOf fun _ => Only.ite (Only.elim (Only.pure _) fun _ => Only.ite ?_ ?_) (Only.pure _))
    fun _ => Only.pure _) (Only.pure _)
  exacts [Only.ite (only_tagged ..) (Only.pure _), only_pub _]
theorem only_use (r a p out y b) (h : p ∉ N.honest) : Only Plain (Net.ideal z (.use r a p out y) b) := by
  simp only [Net.ideal, if_neg h]
  refine Only.elim (Only.pure _) fun _ => Only.map _ ?_
  split <;> exact only_pub _
theorem only_third (r a cts tags b) : Only Plain (Net.ideal z (.third r a cts tags) b) := by
  simp only [Net.ideal]
  split
  · exact (only_peers _ fun _ => Only.ite (Only.ite ((Only.call (P := Plain) (x := .inr (.link ..)) trivial).map _) (Only.pure _))
      ((only_pub _).map _)).bind fun _ => Only.ite ((only_peers _ fun _ => only_keyWith ..).bind fun _ => Only.pure _) (Only.pure _)
  · exact Only.pure _
/-- The list of inputs used changes no answer. -/
theorem ideal_used (x : N.Ask κ) (b : N.Book κ) (u) : ∃ u', eval g (Net.ideal z x { b with used := u }) =
    ((eval g (Net.ideal z x b)).1, { (eval g (Net.ideal z x b)).2 with used := u' }) := by
  cases x <;> simp only [Net.ideal]
  · split
    · split
      · simp only [eval_bind, eval_pure]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · split
    · simp only [eval_bind, eval_pure]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · split
    · simp only [eval_bind]
      split
      · simp only [eval_bind, eval_pure]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · simp only [eval_map]; exact ⟨_, rfl⟩
  · cases b.ends.key .. with
    | none => exact ⟨_, rfl⟩
    | some k => simp only [Option.elim]; split_ifs <;> simp only [eval_map] <;> exact ⟨_, rfl⟩
  · cases b.ends.key .. with
    | none => exact ⟨_, rfl⟩
    | some k => simp only [Option.elim]; split_ifs <;> simp only [eval_map] <;> exact ⟨_, rfl⟩
  · cases b.ends _ _ <;> simp only [if_true, Bool.false_eq_true, if_false, eval_bind, eval_pure] <;> exact ⟨_, rfl⟩
  · cases b.ends _ _ <;> simp only [if_true, Bool.false_eq_true, if_false, eval_map, eval_pure] <;> exact ⟨_, rfl⟩
theorem eval_tag (r a p t) (b : N.Book κ) : let y := (eval g (Net.ideal z (.tag r a p t) b)).2
    y = b ∨ y = { b with made := .tag r a p t :: b.made, used := (r, a, p, .inr t) :: b.used } := by
  simp only [Net.ideal]
  cases b.ends.key .. with
  | none => exact .inl rfl
  | some k => simp only [Option.elim]; split_ifs <;> simp only [eval_map, or_true, true_or]
theorem eval_test (r a S t τ) (b : N.Book κ) : let y := eval g (Net.ideal z (.test r a S t τ) b)
    (y.1 → ∀ p ∈ S ∩ N.honest, .tag r p a (t p) ∈ b.made) ∧
      (y.2 = b ∨ y.2 = { b with used := (S ∩ N.honest).toList.map (fun p => (r, p, a, .inr (t p))) ++ b.used }) := by
  simp only [Net.ideal]
  cases b.ends _ _ <;> simp only [if_true, Bool.false_eq_true, if_false, eval_bind, eval_pure, or_true, true_or, and_true, false_imp_iff]
  exact fun h => h.1
theorem eval_use (r a p out y) (b : N.Book κ) (h : p ∉ N.honest) : (eval g (Net.ideal z (.use r a p out y) b)).2 = b := by
  simp only [Net.ideal, if_neg h]
  cases b.ends.key .. <;> simp only [Option.elim, eval_map, eval_pure]
theorem eval_third (r a cts tags) (b : N.Book κ) : let y := eval g (Net.ideal z (.third r a cts tags) b)
    y = (false, b) ∨ (b.ends r a matches .second ..) ∧ ∃ e, y.2 = { b with ends := b.ends.put r a e } ∧
      ¬ (e matches .idle) ∧ (y.1 = true → e matches .linked ..) := by
  simp only [Net.ideal]
  split
  · next e _ =>
    simp only [eval_bind, e]
    split
    · simp only [eval_bind, eval_pure]; exact .inr ⟨trivial, _, rfl, by simp, fun _ => rfl⟩
    · exact .inr ⟨trivial, _, rfl, by simp, fun h => by cases h⟩
  · exact .inl rfl
theorem ideal_good {r a p} (out : Bool) (y) {b : N.Book κ} (h1 : ∃ l k, b.ends r a = .linked l k) (h2 : p ∈ N.members)
    (h3 : p ∈ N.honest) :
    Net.ideal z (.use r a p out y) b = (·, { b with used := (r, if out then a else p, if out then p else a, .inl y) :: b.used }) <$>
      Net.priv (.use r (if out then a else p) (if out then p else a) y) := by
  obtain ⟨l, k, e⟩ := h1
  cases out <;> simp only [Net.ideal, Net.Ends.key, e, if_pos h2, Option.elim, if_pos h3] <;> rfl
theorem ideal_nonce {r a} (x) {b : N.Book κ} (h1 : ∃ l k, b.ends r a = .linked l k) :
    Net.ideal z (.nonce r a x) b = (·, { b with nonces := b.nonces + 1 }) <$> Net.priv (.nonce a b.nonces) := by
  obtain ⟨l, k, e⟩ := h1
  simp only [Net.ideal, e, if_true]
end Generic

variable (X) in
/-- The tables of the links. -/
def gc (x : (net p L).Cell κ) : x.Out := X.g (.inl (.inr x))
variable (X) in
def cellL (x : (net p L).Cell κ) (u : Ghost p L κ) : x.Out × Ghost p L κ := eval X.far (watch X.cap (.inr x) u)
theorem opL_links (x : (net p L).Ask κ) (b u) : X.opL (.inl x) (b, u) =
    ((exec (cellL X) (Net.ideal X.z x b) u).1.1, (exec (cellL X) (Net.ideal X.z x b) u).1.2, (exec (cellL X) (Net.ideal X.z x b) u).2) := by
  simp only [Ctx.opL, hostA, host₂, eval_map, eval_serve, exec_via, exec_call]; rfl
theorem exec_const {Q α σ : Type} {R : Q → Type} (g : (x : Q) → R x) (c : Prog Q R α) (s : σ) :
    exec (fun x s => (g x, s)) c s = (eval g c, s) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
theorem opR_links (x : (net p L).Ask κ) (b c I) : X.opR (.inl x) ((b, c), I) =
    ((eval (gc X) (Net.ideal X.z x b)).1, ((eval (gc X) (Net.ideal X.z x b)).2, c), I) := by
  simp only [Ctx.opR, hostI, respond, eval_map, eval_serve, exec_map, exec_via, table, exec_call, low, eval_call]
  rw [show (fun (x : (net p L).Cell κ) (s : Engine.State p L) => (X.g (.inl (.inr x)), s)) = fun x s => (gc X x, s) from rfl, exec_const]
theorem cellL_plain {x : (net p L).Cell κ} (h : Plain x) (u : Ghost p L κ) :
    cellL X x u = (gc X x, { u with seen := .inr x :: u.seen }) := by
  rcases x with x | x <;> cases x <;> first | rfl | exact h.elim
theorem Plain.inert {x : (net p L).Cell κ} (h : Plain x) : Inert (.inr x : Own p L κ) :=
  ⟨fun _ e => (by cases e), fun a n e => by cases e; exact h⟩
theorem plain_run {α : Type} {c : (net p L).Tables κ α} (h : Only Plain c) (u : Ghost p L κ) :
    ∃ l, (∀ x ∈ l, Inert x) ∧ exec (cellL X) c u = (eval (gc X) c, { u with seen := l ++ u.seen }) := by
  induction c generalizing u with
  | ret a => exact ⟨[], by simp, rfl⟩
  | draw l k ih => exact ih _ (h _) u
  | ask x k ih =>
    obtain ⟨l, h1, h2⟩ := ih (gc X x) (h.2 _) { u with seen := .inr x :: u.seen }
    refine ⟨l ++ [.inr x], fun y hy => (List.mem_append.1 hy).elim (h1 y) fun e => List.mem_singleton.1 e ▸ h.1.inert, ?_⟩
    show exec _ (k (cellL X x u).1) (cellL X x u).2 = _
    rw [cellL_plain h.1, h2, List.append_assoc]; rfl
/-- The simulator's book is the parties' but for the inputs used. -/
theorem book_eq (hw : Wire X w) : w.b' = { w.b with used := w.b'.used } := by
  have := hw.ends; have := hw.made; have := hw.count; have := hw.started
  cases e : w.b'; simp_all
/-- A call of the links that reads only plain cells. -/
theorem sim_links (hw : Wire X w) (x : (net p L).Ask κ) (ho : Only Plain (Net.ideal X.z x w.b)) {P : x.Reply → x.Reply → St p L κ → Prop}
    (h : ∀ l u a b, (∀ y ∈ l, Inert y) → eval (gc X) (Net.ideal X.z x w.b) = (a, b) →
      P a a ⟨b, { w.u with seen := l ++ w.u.seen }, { b with used := u }, w.c, w.I⟩) :
    X.Sim (links x) (links x) w P := fun _ => by
  obtain ⟨l, h1, h2⟩ := plain_run (X := X) ho w.u
  obtain ⟨u, h3⟩ := ideal_used X.z (gc X) x w.b w.b'.used
  rw [← book_eq hw] at h3
  simp only [links, exec_call, opL_links, opR_links, h2, h3]
  exact h l u _ _ h1 rfl
theorem calm_seen (w : St p L κ) (T) {b b' l} (e1 : b.ends = w.b.ends) (e2 : ∀ e ∈ b.made, e ∈ w.b.made ∨ e ∈ T)
    (e3 : ∀ e ∈ w.b.made, e ∈ b.made) : Calm T w ⟨b, { w.u with seen := l ++ w.u.seen }, b', w.c, w.I⟩ :=
  ⟨.refl _, rfl, rfl, rfl, e1, e2, e3, rfl⟩
theorem still (hw : Wire X w) (T) {l u} (hl : ∀ y ∈ l, Inert y) :
    let w' : St p L κ := ⟨w.b, { w.u with seen := l ++ w.u.seen }, { w.b with used := u }, w.c, w.I⟩
    Wire X w' ∧ Calm T w w' :=
  ⟨quiet hw _ hl rfl rfl rfl rfl le_rfl hw.honest fun _ => .inl, calm_seen w _ rfl (fun _ => .inl) fun _ => id⟩

theorem raw (w : St p L κ) (x) (hw : Wire X w) : X.Sim (links (.raw x)) (links (.raw x)) w fun a b w' =>
    a = b ∧ Wire X w' ∧ Calm ∅ w w' :=
  sim_links hw _ (only_raw ..) fun l u a b hl e => by
    obtain rfl : w.b = b := congrArg Prod.snd e
    exact ⟨rfl, still hw _ hl⟩
theorem tag (w : St p L κ) (r a b z) (hw : Wire X w) (hr : w.c.runIn (.inr z) = some r) :
    X.Sim (tag r a b z) (tag r a b z) w fun u v w' => u = v ∧ Wire X w' ∧ Calm {.tag r (party a) (party b) z} w w' := by
  refine sim_links hw (.tag r (party a) (party b) z) (only_tag ..) fun l u v b' hl e => ?_
  have := eval_tag X.z (gc X) r (party a) (party b) z w.b
  rw [e] at this
  rcases this with rfl | rfl
  · exact ⟨rfl, still hw _ hl⟩
  · refine ⟨rfl, quiet hw _ hl rfl rfl rfl rfl le_rfl hw.honest fun e he => ?_,
      calm_seen w _ rfl (fun e he => ?_) fun _ => List.mem_cons_of_mem _⟩
    · rcases List.mem_cons.1 he with rfl | he
      exacts [.inr hr, .inl he]
    · rcases List.mem_cons.1 he with rfl | he
      exacts [.inr rfl, .inl he]
theorem test (w : St p L κ) (r a S z τ) (hw : Wire X w) (hr : ∀ b ∈ S, w.c.runIn (.inr (z b)) = some r) :
    X.Sim (links (.test r a S z τ)) (links (.test r a S z τ)) w fun u v w' =>
      u = v ∧ (u → ∀ b ∈ S ∩ (net p L).honest, .tag r b a (z b) ∈ w.b.made) ∧ Wire X w' ∧ Calm ∅ w w' := by
  refine sim_links hw (.test r a S z τ) (only_test ..) fun l u v b' hl e => ?_
  have := eval_test X.z (gc X) r a S z τ w.b
  rw [e] at this
  obtain ⟨h1, rfl | rfl⟩ := this
  · exact ⟨rfl, h1, still hw _ hl⟩
  · refine ⟨rfl, h1, quiet hw _ hl rfl rfl rfl rfl le_rfl hw.honest fun e he => ?_, calm_seen w _ rfl (fun _ => .inl) fun _ => id⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      exact .inr (hr b (mem_inter.1 (mem_toList.1 hb)).1)
    · exact .inl he
theorem useBad (w : St p L κ) (r a b out y) (hw : Wire X w) (hb : Role.Bad b) :
    X.Sim (use r a b out y) (use r a b out y) w fun u v w' => u = v ∧ Wire X w' ∧ Calm ∅ w w' := by
  have nb : party b ∉ (net p L).honest := fun h => (honest_iff X.ok b).1 h hb
  refine sim_links hw (.use r (party a) (party b) out y) (only_use _ _ _ _ _ _ _ nb) fun l u v b' hl e => ?_
  obtain rfl : w.b = b' := (eval_use X.z (gc X) r (party a) (party b) out y w.b nb).symm.trans (congrArg Prod.snd e)
  exact ⟨rfl, still hw _ hl⟩
theorem third (w : St p L κ) (r a cts tags) (hw : Wire X w) :
    X.Sim (links (.third r a cts tags)) (links (.third r a cts tags)) w fun u v w' =>
    u = v ∧ Wire X w' ∧ w'.c = w.c ∧ w'.b.made = w.b.made ∧ w'.I = w.I ∧
      (∀ r' a', w.b.ends r' a' matches .linked .. → w'.b.ends r' a' matches .linked ..) ∧
      (u = true → a ∈ (net p L).honest ∧ ¬ (w.b.ends r a matches .linked ..) ∧ w'.b.ends r a matches .linked ..) := by
  refine sim_links hw (.third r a cts tags) (only_third ..) fun l u v b' hl e => ?_
  have := eval_third X.z (gc X) r a cts tags w.b
  rw [e] at this
  rcases this with h | ⟨h1, e', rfl, h2, h3⟩
  · cases h; exact ⟨rfl, (still hw ∅ hl).1, rfl, rfl, rfl, fun _ _ => id, fun h => by cases h⟩
  · have ha : a ∈ (net p L).honest := (hw.honest r a).resolve_left (by revert h1; cases w.b.ends r a <;> simp)
    have nl : ¬ (w.b.ends r a matches .linked ..) := by revert h1; cases w.b.ends r a <;> simp
    have put (r' a') : (w.b.ends.put r a e') r' a' = if r' = r ∧ a' = a then e' else w.b.ends r' a' := by
      unfold Net.Ends.put
      by_cases k : r' = r
      · subst k; by_cases k : a' = a
        · subst k; simp
        · simp [k]
      · simp [k]
    refine ⟨rfl, quiet hw _ hl rfl rfl rfl rfl le_rfl (fun r' a' => ?_) fun _ => .inl, rfl, rfl, rfl, fun r' a' k => ?_,
      fun k => ⟨ha, nl, ?_⟩⟩
    · dsimp only; rw [put]
      by_cases k : r' = r ∧ a' = a
      · exact .inr (k.2 ▸ ha)
      · rw [if_neg k]; exact hw.honest r' a'
    · dsimp only; rw [put, if_neg fun ⟨k1, k2⟩ => nl (by subst k1 k2; exact k)]; exact k
    · dsimp only; rw [put, if_pos ⟨rfl, rfl⟩]; have := h3 k; revert this; cases e' <;> simp
end GyreHelped.Links.OpsProof
