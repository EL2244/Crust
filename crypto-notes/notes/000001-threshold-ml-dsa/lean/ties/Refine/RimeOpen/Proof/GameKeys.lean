import Refine.RimeOpen.Statement
import Refine.RimeOpen.Proof.GameSim
import Refine.RimeOpen.Proof.LoadModel
/-! # The calls of key generation and recovery keep the relation -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} [X : rime.Ext] {O : Oracles φ κ} {D : Description (G φ κ) → Slice U8}
  {L : Description (G φ κ) → KeyLinks φ κ × Links φ κ} {vk : Outer.Keys ℓ (φ.world κ)} {s : State φ κ} {f : Front φ κ} {m : Outer.State ℓ (φ.world κ)}
  (τ : Key × Seed)

/-- The code returns on the call, with the reply that the front gives, and the relation holds again; or the game is void. -/
def Keeps (O : Oracles φ κ) (L : Description (G φ κ) → KeyLinks φ κ × Links φ κ) (vk : Outer.Keys ℓ (φ.world κ)) (τ : Key × Seed) (y : Call φ κ)
    (s : State φ κ) (f : Front φ κ) (m : Outer.State ℓ (φ.world κ)) : Prop :=
  ∃ r s', serve O τ.1 τ.2 y s = ok (r, s') ∧ (r = (under O τ (front vk (.inr y) f) m).1.1 ∧
    Sim O L vk s' (under O τ (front vk (.inr y) f) m).1.2 (under O τ (front vk (.inr y) f) m).2 ∨
      s'.void = true ∧ s'.crashed = false ∧ ¬ ∀ x, φ.made x)
theorem Keeps.of {y r s' f' m'} (e : serve O τ.1 τ.2 y s = ok (r, s')) (e' : under O τ (front vk (.inr y) f) m = ((r, f'), m'))
    (h : Sim O L vk s' f' m') : Keeps O L vk τ y s f m := ⟨r, s', e, .inl (by rw [e']; exact ⟨rfl, h⟩)⟩

theorem keeps_name (h : Sim O L vk s f m) (p) : Keeps O L vk τ (.name p) s f m := by
  by_cases c : m.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
  · refine .of τ (r := none) (s' := { s with description := p }) (f' := { f with description := p }) (m' := { m with description := p })
      (by simp only [serve, h.desc, h.vk1, if_pos c]) (by simp only [front, under_map, at_name, h.desc', h.vk2, if_pos c]) ?_
    have no {P : Description (G φ κ) → Prop} : ¬ ∃ q ∈ m.description, P q := fun ⟨_, a, _⟩ => by rw [c.1] at a; cases a
    exact { h with
      desc := rfl, desc' := rfl, names := fun q a => by cases a; exact ⟨c.2.1, c.2.2⟩
      runs := h.runs.mono fun _ _ _ a => (no a.2.2).elim, processes := h.processes.mono fun _ _ _ a => (no a.2.2.2).elim
      kept := fun n => (h.kept n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a }
  · exact .of τ (r := none) (by simp only [serve, h.desc, h.vk1, if_neg c]) (by simp only [front, under_map, at_name, h.desc', h.vk2, if_neg c]) h
theorem Sim.lists (h : Sim O L vk s f m) {p i} (hp : m.description = some p) (hi : i ∉ κ.C) : Lists O p i (key (arr 32#usize (s.seed i))) := by
  rw [key_arr, h.seed]
  exact ⟨(h.keys i hi).1, Option.some.inj (((h.names p hp).2 i hi).symm.trans (h.keys i hi).2)⟩
theorem Sim.add_run (h : Sim O L vk s f m) {x y z} (r : RunIs O L m x y z) :
    Sim O L vk { s with runs := s.runs ++ [x] } { f with runs := f.runs ++ [z] } { m with runs := m.runs ++ [y] } :=
  { h with runs := h.runs.append r, kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a }
theorem Sim.set_run (h : Sim O L vk s f m) (n) {x y z} (r : RunIs O L m x y z) :
    Sim O L vk { s with runs := s.runs.set n x } { f with runs := f.runs.set n z } { m with runs := m.runs.set n y } :=
  { h with runs := h.runs.set n r, kept := fun n => (h.kept n).mono (fun _ a => a) fun _ a => a }
omit X in
theorem start_shape (p : Description (G φ κ)) (seed i r) (mk : φ.made (sessionSeed O p seed r) = true) :
    ∀ y ∈ run O r (Rime.start (T := T φ κ) p seed i), 1 = roundOf y.2 ∧ Dealt O y.2 := by
  intro y hy
  simp only [Rime.start, run_bind, run_H, Option.bind_some, run_lift, value_sample, Option.mem_def, Option.bind_eq_some_iff, run_pure,
    Option.some.injEq] at hy
  obtain ⟨_, -, rfl⟩ := hy
  exact ⟨rfl, mk⟩
variable (M : Meets O D L)
include M
theorem keeps_start (h : Sim O L vk s f m) (i) : Keeps O L vk τ (.start i) s f m := by
  cases hp : m.description with
  | none =>
    exact .of τ (r := none) (by simp only [serve, h.desc, hp, Option.elim_none])
      (by simp [front, under_map, at_start, h.desc', hp]) h
  | some p =>
    by_cases hi : i ∈ κ.C
    · exact .of τ (r := none) (by simp only [serve, elim_eq (h.desc.trans hp), if_pos hi])
        (by simp [front, under_map, at_start, h.desc', hp, hi]) h
    by_cases mk : ¬ φ.made (sessionSeed O p (s.seed i) τ.1)
    · exact ⟨none, { s with void := true }, by simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_pos mk], .inr ⟨rfl, h.alive, fun a => mk (a _)⟩⟩
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (K.start i _ (arr 32#usize τ.1) (h.lists hp hi))
    rw [key_arr, key_arr, h.seed] at hr
    have e' : under O τ (front vk (.inr (.start i)) f) m = (((run O τ.1 (Rime.start (T := T φ κ) p (m.seed i) i)).map (messageBytes ·.1),
        { f with runs := f.runs ++ [(i, 1)] }), { m with runs := m.runs ++ [(i, (run O τ.1 (Rime.start (T := T φ κ) p (m.seed i) i)).map (·.2))] }) := by
      simp only [front, under_map, at_start, elim_eq hp, isSome_eq (h.desc'.trans hp), hi, not_false_iff, and_self, if_true, if_false,
        Option.map_map]; rfl
    have one := start_shape p (m.seed i) i τ.1 (by rw [h.seed] at mk; exact not_not.1 mk)
    cases ho : run O τ.1 (Rime.start (T := T φ κ) p (m.seed i) i) with
    | none =>
      rw [ho] at hr e'; obtain ⟨a, rfl, -⟩ := hr
      exact .of τ (by simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_neg mk, d, bind_tc_ok, e]; rfl) e'
        (h.add_run ⟨rfl, rfl, p, hp, trivial⟩)
    | some y =>
      rw [ho] at hr e'; obtain ⟨⟨a, out⟩, rfl, h1, h2⟩ := hr
      exact .of τ (by simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_neg mk, d, bind_tc_ok, e]; rw [h1]; rfl) e'
        (h.add_run (x := (i, some a)) ⟨rfl, rfl, p, hp, h2, one y ho⟩)
omit M X in
theorem ends_bind {α β : Type} {P : β → Prop} {y : Y (T φ κ) α} {k : α → Y (T φ κ) β} (h : ∀ a, ∀ x ∈ run O () (k a), P x) :
    ∀ x ∈ run O () (y >>= k), P x := fun x hx => by
  rw [run_bind] at hx; obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hx; exact h a x ha
omit M X in
theorem round_next {p seed i a y e a'} (h : run O () (roundZ (T := T φ κ) p seed i false a y) = some (e, some a')) (d : Dealt O a) :
    roundOf a + 1 = roundOf a' ∧ Dealt O a' := by
  have : ∀ x ∈ run O () (roundZ (T := T φ κ) p seed i false a y), ∀ b ∈ x.2, roundOf a + 1 = roundOf b ∧ Dealt O b := by
    unfold roundZ
    repeat' with_reducible first | apply ends_bind | (intro _; apply ends_bind) | (intro _; split) | split
    all_goals first | (intro _ hx; cases hx; done) | (intro hx; cases hx; done) | (intro _ hx _ hb; cases hx; cases hb <;> exact ⟨rfl, by first | exact d | trivial⟩) | (intro _ _ hx _ hb; cases hx; cases hb <;> exact ⟨rfl, by first | exact d | trivial⟩)
  exact this _ h _ rfl
omit M X in
theorem round_junk (p seed i) (a : Run (G φ κ)) : run O () (roundZ (T := T φ κ) p seed i false a
    (if roundOf a = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => none)) = none := by
  cases a <;> simp only [roundOf] <;> rfl
theorem keeps_deliver (h : Sim O L vk s f m) (n b) : Keeps O L vk τ (.deliver n b) s f m := by
  obtain ⟨e1, e2, e3⟩ | ⟨⟨i, x⟩, ⟨i'', y⟩, ⟨i', k⟩, e1, e2, e3, rfl, rfl, p, hp, hr⟩ := h.runs.cases n
  · exact .of τ (r := none) (by simp only [serve, e1]) (by simp only [front, e3, Option.elim_none, under_pure]) h
  dsimp only at hr e1 e2
  cases x <;> cases y <;> try exact hr.elim
  · refine .of τ (r := none) (s' := s) (f' := { f with runs := f.runs.set n (i'', k + 1) }) (m' := m) (by simp only [serve, e1])
      (by simp only [front, e3, Option.elim_some, under_map]; rw [at_deliver_none O τ m n _ (by simp [e2])]; rfl) ?_
    have := h.runs.set_last n (z := (i'', k + 1)) fun x y a a' => by
      rw [e1] at a; rw [e2] at a'; cases a; cases a'; exact ⟨rfl, rfl, p, hp, trivial⟩
    exact { h with runs := this }
  rename_i a a'
  obtain ⟨hr, rfl, dl⟩ := hr
  obtain ⟨-, K, -⟩ := M p (h.names p hp).1
  obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (K.reply i'' _ a a' b hr (by cases a' <;> first | exact dl | trivial))
  have e' (y) (hy : (decode (ReadsReply i'' (roundOf a') (bytes b.val))).getD
      (if roundOf a' = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => none) = y) :
      under O τ (front vk (.inr (.deliver n b)) f) m = (((run O () (roundZ (T := T φ κ) p (m.seed i'') i'' false a' y)).map (messageBytes ·.1),
        { f with runs := f.runs.set n (i'', roundOf a' + 1) }),
        { m with runs := m.runs.set n (i'', (run O () (roundZ (T := T φ κ) p (m.seed i'') i'' false a' y)).bind (·.2)) }) := by
    simp only [front, e3, Option.elim_some, under_map]
    erw [hy]; rw [at_deliver O τ m n y p i'' a' hp e2]; simp only [Option.map_map]; rfl
  have dead (hr : ∃ w, Refuses r w) (y) (hy : (decode (ReadsReply i'' (roundOf a') (bytes b.val))).getD
      (if roundOf a' = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => none) = y) (ho : run O () (roundZ (T := T φ κ) p (m.seed i'') i'' false a' y) = none) :
      Keeps O L vk τ (.deliver n b) s f m := by
    obtain ⟨_, w, rfl, -⟩ := hr
    have := e' y hy; rw [ho] at this
    exact .of τ (by simp only [serve, e1, bind_tc_ok, e]; rfl) this (h.set_run n ⟨rfl, rfl, p, hp, trivial⟩)
  cases hd : decode (ReadsReply i'' (roundOf a') (bytes b.val)) with
  | none => exact dead ⟨_, h1 (reply_none hd)⟩ _ (by rw [hd]; rfl) (round_junk ..)
  | some y =>
    have h3 := h2 y (decode_some hd).1
    cases ho : run O () (roundZ (T := T φ κ) p (m.seed i'') i'' false a' y) with
    | none => rw [ho] at h3; exact dead ⟨_, h3⟩ y (by rw [hd]; rfl) ho
    | some z =>
      have := e' y (by rw [hd]; rfl)
      rw [ho] at h3 this
      obtain ⟨x, rfl, h4⟩ := h3
      obtain ⟨msg, _ | nx⟩ := z <;> cases x <;> try exact h4.elim
      · exact .of τ (by simp only [serve, e1, bind_tc_ok, e]; rw [h4]; rfl) this (h.set_run n ⟨rfl, rfl, p, hp, trivial⟩)
      · exact .of τ (by simp only [serve, e1, bind_tc_ok, e]; rw [h4.1]; rfl) this
          (h.set_run n (x := (i'', some _)) ⟨rfl, rfl, p, hp, h4.2, round_next ho dl⟩)
omit M X in
theorem recover_parts {p seed i y z} (h : run O () (recover p seed i y) = some z) : run O () (check p y) = some z.1 ∧ z.2.i = i := by
  simp only [recover, run_bind, run_load, Option.bind_eq_some_iff, run_pure, Option.some.injEq, Option.ite_none_right_eq_some] at h
  obtain ⟨g, h1, _, -, a, ⟨-, rfl⟩, rfl⟩ := h
  exact ⟨h1, rfl⟩
theorem keeps_recover (h : Sim O L vk s f m) (i b) : Keeps O L vk τ (.recover i b) s f m := by
  cases hp : m.description with
  | none =>
    exact .of τ (r := none) (by simp only [serve, h.desc, hp, Option.elim_none])
      (by simp only [front, h.desc', hp, Option.bind_none, Option.elim_none, under_pure]) h
  | some p =>
    obtain ⟨d, K, -⟩ := M p (h.names p hp).1
    obtain ⟨r, e, h0, h1, h2⟩ := WP.spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    by_cases hi : i ∈ κ.C
    · refine .of τ (r := none) (f' := f) (m' := m) (by simp only [serve, elim_eq (h.desc.trans hp), if_pos hi]) ?_ h
      simp only [front, bind_eq (h.desc'.trans hp)]
      cases decode (IsRecord p (bytes b.val)) with
      | none => rfl
      | some y => simp only [Option.elim_some, under_map, at_recover O τ m i y p hp, if_pos hi]; rfl
    by_cases mk : ∃ z ∈ (decode (IsRecord p (bytes b.val))).bind fun y => run O () (recover p (s.seed i) i y), ¬ φ.made z.2.ks
    · exact ⟨none, { s with void := true }, by simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_pos mk],
        .inr ⟨rfl, h.alive, fun a => mk.choose_spec.2 (a _)⟩⟩
    have dead (hr : ∃ w, Refuses r w) : serve O τ.1 τ.2 (.recover i b) s = ok (none, s) := by
      obtain ⟨_, w, rfl, -⟩ := hr
      simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_neg mk, d, bind_tc_ok, e]
    cases hd : decode (IsRecord p (bytes b.val)) with
    | none =>
      refine .of τ (dead ?_) (by simp only [front, h.desc', hp, Option.bind_some, hd, Option.elim_none, under_pure]) h
      by_cases c : headBytes p <+: bytes b.val
      exacts [⟨_, h1 c (decode_none hd)⟩, ⟨_, h0 c⟩]
    | some y =>
      have h3 := (h2 y (decode_some hd)).2 i (h.lists hp hi)
      rw [key_arr, h.seed] at h3
      cases ho : run O () (recover p (m.seed i) i y) with
      | none =>
        rw [ho] at h3
        exact .of τ (dead ⟨_, h3⟩) (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some, under_map,
          at_recover O τ m i y p hp, if_neg hi, ho, Option.toList_none, List.append_nil]; rfl) h
      | some z =>
        have made : φ.made z.2.ks = true := by by_contra a; exact mk ⟨z, by rw [hd, h.seed]; exact ho, a⟩
        rw [ho, Option.filter_some, if_pos made] at h3; obtain ⟨x, rfl, h4, -⟩ := h3
        obtain ⟨c1, c2⟩ := recover_parts ho
        refine .of τ (r := some []) (s' := { s with processes := s.processes ++ [(x, i, z.1)] })
          (f' := { f with processes := f.processes ++ [i] }) (m' := { m with processes := m.processes ++ [z] })
          (by simp only [serve, elim_eq (h.desc.trans hp), if_neg hi, if_neg mk, d, bind_tc_ok, e]
              simp only [hd, Option.bind_some, c1, Option.elim_some])
          (by simp only [front, bind_eq (h.desc'.trans hp), hd, Option.elim_some, under_map, at_recover O τ m i y p hp, if_neg hi, ho]; rfl) ?_
        have grown (n : ℕ) : ∀ y ∈ m.processes[n]?, y ∈ (m.processes ++ [z])[n]? := fun y a => by
          have l := (List.getElem?_eq_some_iff.1 a).1
          show (m.processes ++ [z])[n]? = some y
          rw [List.getElem?_append_left l]; exact a
        exact { h with
          processes := h.processes.append ⟨c2.symm, rfl, c2.symm, p, hp, h4⟩
          kept := fun n => (h.kept n).mono (fun _ a => a) (grown n) }
omit M in
theorem keeps_ack (A : Acknowledges O) (h : Sim O L vk s f m) (i gid) : Keeps O L vk τ (.ack i gid) s f m := by
  by_cases hi : i ∈ κ.C
  · exact .of τ (r := none) (by simp only [serve, if_pos hi]) (by simp only [front, under_map, at_ack, if_pos hi]; rfl) h
  obtain ⟨c, c1, c2⟩ := slice_ok (ascii "ack") (by show 3 ≤ _; scalar_tac)
  obtain ⟨g, g1, g2⟩ := slice_ok gid.bytes (by simp only [B.bytes, List.length_ofFn]; scalar_tac)
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (A (arr 32#usize (s.seed i)) g (arr 32#usize τ.1) c
    (by simpa [B.bytes] using congrArg List.length g2) c2)
  rw [key_arr, key_arr, h.seed, show fixed 64 g.val = gid by rw [fixed, g2]; exact fix_ofFn _] at hr
  cases ho : run O () (signAs (T := T φ κ) (m.seed i) "ack" gid τ.1) with
  | none =>
    rw [ho] at hr; obtain ⟨_, rfl, -⟩ := hr
    exact .of τ (r := none) (by simp only [serve, if_neg hi, c1, g1, bind_tc_ok, e]) (by simp only [front, under_map, at_ack, if_neg hi, ho]; rfl) h
  | some z =>
    rw [ho] at hr; obtain ⟨out, rfl, h1⟩ := hr
    exact .of τ (by simp only [serve, if_neg hi, c1, g1, bind_tc_ok, e]; rw [h1]) (by simp only [front, under_map, at_ack, if_neg hi, ho]; rfl) h
end Rime.Tie.OpenTie.Code
