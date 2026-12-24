import Refine.Rime.Proof.Gated.GameSim
/-! # Bound sessions: key generation and recovery keep the relation -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → Links φ κ} {vk : Model.Keys ρ (φ.world κ)} {s : Tie.State φ κ} {l : ℕ → Dig → Fin ρ.n → Dig} {f : Front φ κ}
  {m : Table φ κ} (τ : Key × Seed)

theorem keeps_name (h : Sim O L vk s l f m) (p) : Keeps O L vk τ (.name p) s l f m := by
  by_cases c : m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
  · refine .pass τ (r := none) (s' := { s with description := p }) (f' := { f with description := p }) (m' := { m with description := p })
      (by simp only [Tie.serve, h.desc, h.vk1, if_pos c]) (by simp only [front, under_map, at_name, h.desc', h.vk2, if_pos c]) ?_
    have no {P : Description (G φ κ) → Prop} : ¬ ∃ q ∈ m.description, P q := fun ⟨_, a, _⟩ => by rw [c.1] at a; cases a
    exact { h with
      desc := rfl, desc' := rfl, names := fun q a => by cases a; exact c.2
      runs := h.runs.mono fun _ _ _ a => (no a.2.2).elim, processes := h.processes.mono fun _ _ _ a => (no a.2.2.2).elim
      kept := fun n => (h.kept n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a
      held := fun n => (h.held n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a }
  · exact .pass τ (r := none) (by simp only [Tie.serve, h.desc, h.vk1, if_neg c]) (by simp only [front, under_map, at_name, h.desc', h.vk2, if_neg c]) h
theorem Sim.lists (h : Sim O L vk s l f m) {p i} (hp : m.description = some p) (hi : i ∉ κ.C) : Lists O p i (key (arr 32#usize (s.seed i))) := by
  rw [key_arr, h.seed]
  exact ⟨(h.keys i hi).1, Option.some.inj (((h.names p hp).2 i hi).symm.trans (h.keys i hi).2)⟩
theorem Sim.add_run (h : Sim O L vk s l f m) {x y z} (r : RunIs L m x y z) :
    Sim O L vk { s with runs := s.runs ++ [x] } l { f with runs := f.runs ++ [z] } { m with runs := m.runs ++ [y] } :=
  { h with runs := h.runs.append r, kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a
           held := fun n => (h.held n).mono (fun _ a => a) fun _ a => a }
theorem Sim.set_run (h : Sim O L vk s l f m) (n) {x y z} (r : RunIs L m x y z) :
    Sim O L vk { s with runs := s.runs.set n x } l { f with runs := f.runs.set n z } { m with runs := m.runs.set n y } :=
  { h with runs := h.runs.set n r, kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a
           held := fun n => (h.held n).mono (fun _ a => a) fun _ a => a }
variable (M : Meets O D L)
include M
theorem keeps_start (h : Sim O L vk s l f m) (i) : Keeps O L vk τ (.start i) s l f m := by
  cases hp : m.description with
  | none =>
    exact .pass τ (r := none) (by simp only [Tie.serve, h.desc, hp, Option.elim_none])
      (by simp [front, under_map, at_start, h.desc', hp]) h
  | some p =>
    by_cases hi : i ∈ κ.C
    · exact .pass τ (r := none) (by simp only [Tie.serve, elim_eq (h.desc.trans hp), if_pos hi])
        (by simp [front, under_map, at_start, h.desc', hp, hi]) h
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (K.start i _ (arr 32#usize τ.1) (h.lists hp hi))
    rw [key_arr, key_arr, h.seed] at hr
    have e' : under O τ (front vk (.inr (.start i)) f) m = (((run O τ.1 (BoundSessions.Model.round1 p (m.seed i) i)).map (messageBytes ·.1),
        { f with runs := f.runs ++ [(i, 1)] }), { m with runs := m.runs ++ [(i, (run O τ.1 (BoundSessions.Model.round1 p (m.seed i) i)).map (·.2))] }) := by
      simp only [front, under_map, at_start, elim_eq hp, isSome_eq (h.desc'.trans hp), hi, not_false_iff, and_self, if_true, if_false,
        Option.map_map]; rfl
    have one : ∀ y ∈ run O τ.1 (BoundSessions.Model.round1 p (m.seed i) i), roundOf y.2 = 1 := by
      intro y hy
      simp only [BoundSessions.Model.round1, run_bind, Option.mem_def, Option.bind_eq_some_iff] at hy
      obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, hy⟩ := hy; cases hy; rfl
    cases ho : run O τ.1 (BoundSessions.Model.round1 p (m.seed i) i) with
    | none =>
      rw [ho] at hr e'; obtain ⟨a, rfl, -⟩ := hr
      exact .pass τ (by simp only [Tie.serve, elim_eq (h.desc.trans hp), if_neg hi, d, bind_tc_ok, e]; rfl) e'
        (h.add_run ⟨rfl, rfl, p, hp, trivial⟩)
    | some y =>
      rw [ho] at hr e'; obtain ⟨⟨a, out⟩, rfl, h1, h2⟩ := hr
      exact .pass τ (by simp only [Tie.serve, elim_eq (h.desc.trans hp), if_neg hi, d, bind_tc_ok, e]; rw [h1]; rfl) e'
        (h.add_run (x := (i, some a)) ⟨rfl, rfl, p, hp, h2, (one y ho).symm⟩)
omit M X in
theorem ends_bind {α β : Type} {P : β → Prop} {y : BoundSessions.Y (T φ κ) α} {k : α → BoundSessions.Y (T φ κ) β} (h : ∀ a, ∀ x ∈ run O () (k a), P x) :
    ∀ x ∈ run O () (y >>= k), P x := fun x hx => by
  rw [run_bind] at hx; obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hx; exact h a x ha
omit M X in
theorem round_next {p seed i a y e a'} (h : run O () (BoundSessions.Model.round tests p seed i a y) = some (e, some a')) : roundOf a' = roundOf a + 1 := by
  have : ∀ x ∈ run O () (BoundSessions.Model.round tests p seed i a y), ∀ b ∈ x.2, roundOf b = roundOf a + 1 := by
    unfold BoundSessions.Model.round
    repeat' with_reducible first | apply ends_bind | (intro _; apply ends_bind) | (intro _; split) | split
    all_goals first | (intro _ hx; cases hx; done) | (intro hx; cases hx; done) | (intro _ hx _ hb; cases hx; cases hb <;> rfl) | (intro _ _ hx _ hb; cases hx; cases hb <;> rfl)
  exact this _ h _ rfl
omit M X in
theorem round_junk (p seed i) (a : Run φ κ) : run O () (BoundSessions.Model.round tests p seed i a
    (if roundOf a = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => [])) = none := by
  cases a <;> simp only [roundOf] <;> rfl
theorem keeps_deliver (h : Sim O L vk s l f m) (n b) : Keeps O L vk τ (.deliver n b) s l f m := by
  obtain ⟨e1, e2, e3⟩ | ⟨⟨i, x⟩, ⟨i', y⟩, ⟨i'', k⟩, e1, e2, e3, rfl, rfl, p, hp, hr⟩ := h.runs.cases n
  · exact .pass τ (r := none) (by simp only [Tie.serve, e1]) (by simp only [front, e3, Option.elim_none, under_pure]) h
  dsimp only at hr e1 e2
  cases x <;> cases y <;> try exact hr.elim
  · refine .pass τ (r := none) (s' := s) (f' := { f with runs := f.runs.set n (i'', k + 1) }) (m' := m) (by simp only [Tie.serve, e1])
      (by simp only [front, e3, Option.elim_some, under_map]; rw [at_deliver_none O τ m n _ (by simp [e2])]; rfl) ?_
    have := h.runs.set_last n (z := (i'', k + 1)) fun x y a a' => by
      rw [e1] at a; rw [e2] at a'; cases a; cases a'; exact ⟨rfl, rfl, p, hp, trivial⟩
    exact { h with runs := this }
  rename_i a a'
  obtain ⟨hr, rfl⟩ := hr
  obtain ⟨-, K, -⟩ := M p (h.names p hp).1
  obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (K.reply i'' _ a a' b hr)
  have e' (y) (hy : (decode (ReadsReply i'' (roundOf a') (bytes b.val))).getD
      (if roundOf a' = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => []) = y) :
      under O τ (front vk (.inr (.deliver n b)) f) m = (((run O () (BoundSessions.Model.round tests p (m.seed i'') i'' a' y)).map (messageBytes ·.1),
        { f with runs := f.runs.set n (i'', roundOf a' + 1) }),
        { m with runs := m.runs.set n (i'', (run O () (BoundSessions.Model.round tests p (m.seed i'') i'' a' y)).bind (·.2)) }) := by
    simp only [front, e3, Option.elim_some, under_map]
    erw [hy]; rw [at_deliver O τ m n y p i'' a' hp e2]; simp only [Option.map_map]; rfl
  have dead (hr : ∃ w, Refuses r w) (y) (hy : (decode (ReadsReply i'' (roundOf a') (bytes b.val))).getD
      (if roundOf a' = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => []) = y) (ho : run O () (BoundSessions.Model.round tests p (m.seed i'') i'' a' y) = none) :
      Keeps O L vk τ (.deliver n b) s l f m := by
    obtain ⟨_, w, rfl, -⟩ := hr
    have := e' y hy; rw [ho] at this
    exact .pass τ (by simp only [Tie.serve, e1, bind_tc_ok, e]; rfl) this (h.set_run n ⟨rfl, rfl, p, hp, trivial⟩)
  cases hd : decode (ReadsReply i'' (roundOf a') (bytes b.val)) with
  | none => exact dead ⟨_, h1 (reply_none hd)⟩ _ (by rw [hd]; rfl) (round_junk ..)
  | some y =>
    have h3 := h2 y (decode_some hd).1
    cases ho : run O () (BoundSessions.Model.round tests p (m.seed i'') i'' a' y) with
    | none => rw [ho] at h3; exact dead ⟨_, h3⟩ y (by rw [hd]; rfl) ho
    | some z =>
      have := e' y (by rw [hd]; rfl)
      rw [ho] at h3 this
      obtain ⟨x, rfl, h4⟩ := h3
      obtain ⟨msg, _ | nx⟩ := z <;> cases x <;> try exact h4.elim
      · exact .pass τ (by simp only [Tie.serve, e1, bind_tc_ok, e]; rw [h4]; rfl) this (h.set_run n ⟨rfl, rfl, p, hp, trivial⟩)
      · exact .pass τ (by simp only [Tie.serve, e1, bind_tc_ok, e]; rw [h4.1]; rfl) this
          (h.set_run n (x := (i'', some _)) ⟨rfl, rfl, p, hp, h4.2, (round_next ho).symm⟩)
theorem keeps_recover (same : Same) (h : Sim O L vk s l f m) (i b) : Keeps O L vk τ (.recover i b) s l f m := by
  cases hp : m.description with
  | none =>
    exact .pass τ (r := none) (by simp only [Tie.serve, h.desc, hp, Option.elim_none])
      (by simp only [front, h.desc', hp, Option.bind_none, Option.elim_none, under_pure]) h
  | some p =>
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, h0, h1, h2⟩ := WP.spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    have dead (hr : ∃ w, Refuses r w) : Tie.serve O τ.1 τ.2 (.recover i b) s = ok (none, s) := by
      obtain ⟨_, w, rfl, -⟩ := hr
      simp only [Tie.serve, elim_eq (h.desc.trans hp), d, bind_tc_ok, e, ite_self]
    cases hd : decode (IsRecord p (bytes b.val)) with
    | none =>
      refine .pass τ (dead ?_) (by simp only [front, h.desc', hp, Option.bind_some, hd, Option.elim_none, under_pure]) h
      by_cases c : headBytes p <+: bytes b.val
      exacts [⟨_, h1 c (decode_none hd)⟩, ⟨_, h0 c⟩]
    | some y =>
      by_cases hi : i ∈ κ.C
      · exact .pass τ (r := none) (by simp only [Tie.serve, elim_eq (h.desc.trans hp), if_pos hi]) (by
          simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some, under_map, at_recover O τ m same i y p hp, if_pos hi]; rfl) h
      have h3 := (h2 y (decode_some hd)).2 i (h.lists hp hi)
      rw [key_arr, h.seed] at h3
      cases ho : Tie.run O () (recover p (m.seed i) i y) with
      | none =>
        rw [ho] at h3
        exact .pass τ (dead ⟨_, h3⟩) (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some, under_map,
          at_recover O τ m same i y p hp, if_neg hi, ho, Option.map_none, Option.toList_none, List.append_nil]; rfl) h
      | some z =>
        rw [ho] at h3; obtain ⟨x, rfl, h4, -⟩ := h3
        obtain ⟨c1, c2⟩ := recover_parts ho
        refine .pass τ (r := some []) (s' := { s with processes := s.processes ++ [(x, i, z.1)] })
          (f' := { f with processes := f.processes ++ [i] }) (m' := { m with processes := m.processes ++ [(z.1, holding z.2)] })
          (by simp only [Tie.serve, elim_eq (h.desc.trans hp), if_neg hi, d, bind_tc_ok, e, hd, Option.bind_some, c1, Option.elim_some])
          (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some, under_map, at_recover O τ m same i y p hp, if_neg hi, ho]; rfl) ?_
        have grown (n : ℕ) : ∀ y ∈ m.processes[n]?, y ∈ (m.processes ++ [(z.1, holding z.2)])[n]? := fun y a => by
          have l := (List.getElem?_eq_some_iff.1 a).1
          show (m.processes ++ [(z.1, holding z.2)])[n]? = some y
          rw [List.getElem?_append_left l]; exact a
        exact { h with
          processes := h.processes.append ⟨c2.symm, rfl, c2.symm, p, hp, h4⟩
          kept := fun n => (h.kept n).mono (fun _ a => a) (grown n)
          held := fun n => (h.held n).mono (fun _ a => a) (grown n) }
omit M in
theorem keeps_ack (A : Acknowledges O) (h : Sim O L vk s l f m) (i gid) : Keeps O L vk τ (.ack i gid) s l f m := by
  by_cases hi : i ∈ κ.C
  · exact .pass τ (r := none) (by simp only [Tie.serve, if_pos hi]) (by simp only [front, under_map, at_ack, if_pos hi]; rfl) h
  obtain ⟨c, c1, c2⟩ := slice_ok (ascii "ack") (by show 3 ≤ _; scalar_tac)
  obtain ⟨g, g1, g2⟩ := slice_ok gid.bytes (by simp only [B.bytes, List.length_ofFn]; scalar_tac)
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (A (arr 32#usize (s.seed i)) g (arr 32#usize τ.1) c
    (by simpa [B.bytes] using congrArg List.length g2) c2)
  rw [key_arr, key_arr, h.seed, show fixed 64 g.val = gid by rw [fixed, g2]; exact fix_ofFn _] at hr
  cases ho : Tie.run O () (Model.identitySign (m.seed i) "ack" gid τ.1) with
  | none =>
    rw [ho] at hr; obtain ⟨_, rfl, -⟩ := hr
    exact .pass τ (r := none) (by simp only [Tie.serve, if_neg hi, c1, g1, bind_tc_ok, e]) (by simp only [front, under_map, at_ack, if_neg hi, ho]; rfl) h
  | some z =>
    rw [ho] at hr; obtain ⟨out, rfl, h1⟩ := hr
    exact .pass τ (by simp only [Tie.serve, if_neg hi, c1, g1, bind_tc_ok, e]; rw [h1]) (by simp only [front, under_map, at_ack, if_neg hi, ho]; rfl) h
end Rime.Tie.Gated.Play
