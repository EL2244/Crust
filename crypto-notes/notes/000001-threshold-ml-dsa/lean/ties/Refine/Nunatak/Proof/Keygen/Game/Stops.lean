import Refine.Nunatak.Proof.Keygen.RoundsModel
import Refine.Nunatak.Proof.Keygen.Reads
/-! # What an input holds if the party takes its step -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable {H : Hashes} {own : Bytes} {st st' : State H} {box : Outbox field (kem H)} {α β : Type}
theorem bind_some {p : Program H α} {f : α → Program H β} {o} (e : run H own (p >>= f) = some o) :
    ∃ a, run H own p = some a ∧ run H own (f a) = some o := by
  rw [run_bind] at e; exact Option.bind_eq_some_iff.1 e
theorem need_some {b : Prop} {u} (e : run H own (need b) = some u) : b := by
  rw [run_need] at e; by_contra h; rw [if_neg h] at e; cases e
variable (own) in
/-- The message of j in round r is a body with the heads that the party expects. -/
def Wanted (st : State H) (box : Outbox field (kem H)) (r : ℕ) (j : Party) : Prop := ∃ hd b, box j = some (.body hd b) ∧
  heads own (st.keep r j b) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role) = some hd
theorem take_some {r j y} (e : run H own (st.take r j box) = some y) : Wanted own st box r j ∧ Agree r st y.2 := by
  unfold PState.take at e
  rcases m : box j with _ | _ | _ | ⟨hd, b⟩ <;> rw [m] at e
  · cases e
  · cases e
  · cases e
  obtain ⟨_, -, e⟩ := bind_some e
  have last {δ g} (e : run H own (need (hd = (δ, g)) >>= fun _ => pure (b, st.keep r j b)) = some y) :
      hd = (δ, g) ∧ Agree r st y.2 := by
    obtain ⟨_, n, e⟩ := bind_some e
    cases e
    exact ⟨need_some n, (Agree.refl r st).keep le_rfl j b⟩
  unfold Wanted heads
  by_cases a : st.roles.symm j = 0 <;> rcases f : finalOf r (st.roles.symm j) st.role with _ | p <;>
    simp only [f] at e ⊢ <;> simp only [a, if_true, if_false] at e ⊢
  · obtain ⟨_, d, e⟩ := bind_some e; cases d
    obtain ⟨_, d, e⟩ := bind_some e; cases d
    exact ⟨⟨hd, b, m, by simp [(last e).1]⟩, (last e).2⟩
  · obtain ⟨_, d, e⟩ := bind_some e; cases d
    obtain ⟨_, d, e⟩ := bind_some e
    rw [run_map, Option.map_eq_some_iff] at d; obtain ⟨g, d, rfl⟩ := d
    exact ⟨⟨hd, b, m, by simp [(last e).1, d]⟩, (last e).2⟩
  · obtain ⟨_, d, e⟩ := bind_some e
    rw [run_map, Option.map_eq_some_iff] at d; obtain ⟨δ, d, rfl⟩ := d
    obtain ⟨_, d', e⟩ := bind_some e; cases d'
    exact ⟨⟨hd, b, m, by simp [(last e).1, d]⟩, (last e).2⟩
  · obtain ⟨_, d, e⟩ := bind_some e
    rw [run_map, Option.map_eq_some_iff] at d; obtain ⟨δ, d, rfl⟩ := d
    obtain ⟨_, d', e⟩ := bind_some e
    rw [run_map, Option.map_eq_some_iff] at d'; obtain ⟨g, d', rfl⟩ := d'
    exact ⟨⟨hd, b, m, by simp [(last e).1, d, d']⟩, (last e).2⟩
theorem Wanted.back {r j} (h : Agree r st st') (w : Wanted own st' box r j) (z : j ≠ st.me) (two : 2 ≤ r)
    (three : j = st.roles 2 → 3 ≤ r) : Wanted own st box r j := by
  obtain ⟨hd, b, m, e⟩ := w
  rw [h.roles, h.role, heads_keep h z two three] at e
  exact ⟨hd, b, m, e⟩
theorem Agree.trans {r} {st'' : State H} (h : Agree r st st') (h' : Agree r st' st'') : Agree r st st'' :=
  ⟨h'.me.trans h.me, h'.roles.trans h.roles, h'.sid.trans h.sid, h'.keys.trans h.keys, fun k l => (h'.got k l).trans (h.got k l)⟩
theorem takes_some {r} (three : 3 ≤ r) (l : List Party) (z : ∀ j ∈ l, j ≠ st.me) (h : Agree r st st') {y}
    (e : run H own (l.foldlM (fun st j => do pure (← st.take r j box).2) st') = some y) : ∀ j ∈ l, Wanted own st box r j := by
  induction l generalizing st' with
  | nil => simp
  | cons k l ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨_, t, e⟩ := bind_some e
    obtain ⟨u, t', d⟩ := bind_some t
    cases d
    intro j m
    rcases List.mem_cons.1 m with rfl | m
    · exact (take_some t').1.back h (z _ m) (by omega) fun _ => three
    · exact ih (fun j m => z j (List.mem_cons_of_mem _ m)) (Agree.trans h (take_some t').2) e j m
variable (own) in
/-- From round 3 on: the input has a message exactly from each party that is due, and it is as wanted. -/
def Full (st : State H) (box : Outbox field (kem H)) (r : ℕ) : Prop := ∀ j ≠ st.me,
  ((box j).isSome ↔ bodyLength st.roles r j st.me ≠ 0) ∧ (bodyLength st.roles r j st.me ≠ 0 → Wanted own st box r j)
theorem full_of {r u} {l : List Party} (e : run H own (st.expect box l) = some u)
    (due : ∀ j ≠ st.me, bodyLength st.roles r j st.me ≠ 0 ↔ j ∈ l) (w : ∀ j ∈ l, Wanted own st box r j) : Full own st box r :=
  fun j z => ⟨(need_some e j z).trans (due j z).symm, fun d => w j ((due j z).1 d)⟩
theorem openedT_ne (i j : Party) : openedT i j ≠ 0 := by unfold openedT; split <;> simp
theorem due_of {k : Role} (h : st.role = k) {r} {l : List Party}
    (d : ∀ a : Role, a ≠ k → (bodyLength st.roles r (st.roles a) (st.roles k) ≠ 0 ↔ st.roles a ∈ l)) :
    ∀ j ≠ st.me, bodyLength st.roles r j st.me ≠ 0 ↔ j ∈ l := by
  intro j z
  obtain ⟨a, rfl⟩ := st.roles.surjective j
  rw [(role_iff _).1 h] at z ⊢
  exact d a fun e => z (e ▸ rfl)
theorem one_some {r j u y} (e : run H own (st.expect box [j]) = some u) (t : run H own (st.take r j box) = some y)
    (due : ∀ k ≠ st.me, bodyLength st.roles r k st.me ≠ 0 ↔ k ∈ [j]) : Full own st box r :=
  full_of e due fun k m => List.mem_singleton.1 m ▸ (take_some t).1
theorem two_some {r j k u y y'} (e : run H own (st.expect box [j, k]) = some u) (t : run H own (st.take r j box) = some y)
    (t' : run H own (y.2.take r k box) = some y') (z : k ≠ st.me) (two : 2 ≤ r) (three : k = st.roles 2 → 3 ≤ r)
    (due : ∀ i ≠ st.me, bodyLength st.roles r i st.me ≠ 0 ↔ i ∈ [j, k]) : Full own st box r :=
  full_of e due fun i m => by
    rcases List.mem_pair.1 m with rfl | rfl
    exacts [(take_some t).1, (take_some t').1.back (take_some t).2 z two three]
theorem none_some {r u} (e : run H own (st.expect box []) = some u)
    (due : ∀ k ≠ st.me, bodyLength st.roles r k st.me ≠ 0 ↔ k ∈ []) : Full own st box r := full_of e due (by simp)
theorem ne_me {a b : Role} (h : st.role = a) (z : b ≠ a) : st.roles b ≠ st.me := (role_iff _).1 h ▸ roles_ne z
theorem full₃ {o} (e : run H own (st.round₃ box) = some o) : Full own st box 2 := by
  unfold PState.round₃ at e
  rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
    obtain ⟨_, x, e⟩ := bind_some e <;> obtain ⟨_, t, e⟩ := bind_some e
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · obtain ⟨_, t', -⟩ := bind_some e
    exact two_some x t t' (ne_me h (by decide)) le_rfl (fun e => absurd e (roles_ne (by decide)))
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
theorem full₄ {o} (e : run H own (st.round₄ box) = some o) : Full own st box 3 := by
  unfold PState.round₄ at e
  rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
    obtain ⟨_, x, e⟩ := bind_some e <;> obtain ⟨_, t, e⟩ := bind_some e
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · obtain ⟨_, t', -⟩ := bind_some e
    exact two_some x t t' (ne_me h (by decide)) (by omega) (fun _ => le_rfl)
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
theorem full₅ {o} (e : run H own (st.round₅ noExt box) = some o) : Full own st box 4 := by
  unfold PState.round₅ at e
  rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
    obtain ⟨_, x, e⟩ := bind_some e
  · obtain ⟨_, t, -⟩ := bind_some e
    exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · obtain ⟨_, t, -⟩ := bind_some e
    exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · exact none_some x
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
theorem full₆ {o} (e : run H own (st.round₆ noExt expandA box) = some o) : Full own st box 5 := by
  unfold PState.round₆ at e
  rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
    obtain ⟨_, x, e⟩ := bind_some e <;> obtain ⟨_, t, e⟩ := bind_some e
  · obtain ⟨_, t', -⟩ := bind_some e
    exact two_some x t t' (ne_me h (by decide)) (by omega) (fun _ => by omega)
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
theorem full₇ {o} (e : run H own (st.round₇ noExt expandA box) = some o) : Full own st box 6 := by
  unfold PState.round₇ at e
  rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
    obtain ⟨_, x, e⟩ := bind_some e
  · exact none_some x
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · obtain ⟨_, t, -⟩ := bind_some e
    exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
  · obtain ⟨_, t, -⟩ := bind_some e
    exact one_some x t
      (due_of h fun a z => by fin_cases a <;> simp [bodyLength, openedT_ne] at z ⊢)
theorem full₈ {o} (e : run H own (st.round₈ noExt expandA box) = some o) : Full own st box 7 := by
  unfold PState.round₈ at e
  obtain ⟨_, x, e⟩ := bind_some e
  obtain ⟨_, t, -⟩ := bind_some e
  refine full_of x ?_ (takes_some (by omega) _ (by simp) (Agree.refl 7 st) t)
  rcases role_cases st with h | h | h <;> refine due_of h fun a z => ?_ <;> fin_cases a <;>
    simp [bodyLength, openedT_ne, (role_iff _).1 h] at z ⊢
theorem full₉ {o} (e : run H own (st.last noExt expandA box) = some o) : Full own st box 8 := by
  unfold PState.last at e
  obtain ⟨_, x, e⟩ := bind_some e
  obtain ⟨_, t, -⟩ := bind_some e
  refine full_of x (fun j z => ?_) (takes_some (by omega) _ (fun j => (ReadBack.mem_others st).1) (Agree.refl 8 st) t)
  simp [bodyLength, z, ReadBack.mem_others]
/-- **From round 3 on.** -/
theorem full_step {r o} (s : st.stage = r + 1) (two : 2 ≤ r) (e : run H own (st.step noExt expandA box) = some o) :
    Full own st box r := by
  unfold PState.step at e
  rw [s] at e
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | r := r
  · omega
  · omega
  exacts [full₃ e, full₄ e, full₅ e, full₆ e, full₇ e, full₈ e, full₉ e, by cases e]
theorem hello_step {o} (s : st.stage = 1) (e : run H own (st.step noExt expandA box) = some o) :
    ∀ j ≠ st.me, ∃ h, box j = some (.hello h) := by
  unfold PState.step at e
  rw [s] at e
  obtain ⟨_, -, e⟩ := bind_some (show run H own (st.round₁ box) = some o from e)
  obtain ⟨_, x, -⟩ := bind_some e
  intro j z
  obtain ⟨h, x, -⟩ := need_some x j
  simp only [if_neg z] at x
  split at x
  · exact ⟨_, ‹_›⟩
  · cases x
theorem cts_step {o} (s : st.stage = 2) (e : run H own (st.step noExt expandA box) = some o) :
    ∀ j ≠ st.me, ∃ h, box j = some (.cts h) := by
  unfold PState.step at e
  rw [s] at e
  obtain ⟨_, -, e⟩ := bind_some (show run H own (st.round₂ box) = some o from e)
  obtain ⟨_, x, -⟩ := bind_some e
  intro j z
  obtain ⟨h, x, -⟩ := need_some x j
  simp only [if_neg z] at x
  split at x
  · exact ⟨_, ‹_›⟩
  · cases x
theorem take_body {r j y} (e : run H own (st.take r j box) = some y) : ∃ hd, box j = some (.body hd y.1) ∧ y.2 = st.keep r j y.1 := by
  unfold PState.take at e
  rcases m : box j with _ | _ | _ | ⟨hd, b⟩ <;> rw [m] at e
  · cases e
  · cases e
  · cases e
  obtain ⟨_, -, e⟩ := bind_some e
  dsimp only at e
  split at e <;> obtain ⟨_, -, e⟩ := bind_some e <;> split at e <;> obtain ⟨_, -, e⟩ := bind_some e <;>
    obtain ⟨_, -, e⟩ := bind_some e <;> cases e <;> exact ⟨hd, rfl, rfl⟩
theorem take_is {r j y hd b} (e : run H own (st.take r j box) = some y) (m : box j = some (.body hd b)) : y = (b, st.keep r j b) := by
  obtain ⟨_, a, k⟩ := take_body e
  cases m.symm.trans a
  exact Prod.ext rfl k
theorem who₃ {ρ : Roles} {a k : Role} (d : bodyLength ρ 3 (ρ a) (ρ k) ≠ 0) : a = 2 ∨ k = 2 := by
  by_contra! x
  simp [bodyLength, x.1, x.2] at d
theorem who₄ {ρ : Roles} {a k : Role} (d : bodyLength ρ 4 (ρ a) (ρ k) ≠ 0) : a ≠ 2 ∧ k ≠ 2 := by
  by_contra x
  simp only [bodyLength, ne_eq, EmbeddingLike.apply_eq_iff_eq, if_neg x, ite_self, not_true_eq_false] at d
theorem low_role : ∀ a : Role, a ≠ 2 → a = 0 ∨ a = 1 := by decide
/-- A body that does not read back stops the party in the round in which it comes. -/
theorem junk_stops {r j hd} {x : Bytes} (s : st.stage = r + 1) (two : 2 ≤ r) (z : j ≠ st.me) (d : bodyLength st.roles r j st.me ≠ 0)
    (n : readBody st.roles r j st.me x = none) (m : box j = some (.body hd (.rho 0))) :
    run H own (st.step noExt expandA box) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun o e => ?_
  obtain ⟨a, rfl⟩ := st.roles.surjective j
  have ne : a ≠ st.role := fun k => z (k ▸ st.roles.apply_symm_apply _)
  unfold PState.step at e
  rw [s] at e
  obtain _ | _ | _ | _ | _ | _ | _ | _ | r := r
  · omega
  · omega
  · have h : st.role = 2 := by
      by_contra k
      simp [readBody, show st.me ≠ st.roles 2 from fun w => k ((role_iff _).2 w)] at n
    change run H own (st.round₃ box) = _ at e
    unfold PState.round₃ at e
    simp only [h, if_false, Fin.reduceEq] at e
    obtain ⟨_, -, e⟩ := bind_some e
    obtain ⟨_, t, e⟩ := bind_some e
    obtain ⟨_, t', e⟩ := bind_some e
    obtain ⟨_, f, e⟩ := bind_some e
    obtain ⟨_, f', -⟩ := bind_some e
    obtain ⟨_, -, k'⟩ := take_body t'
    obtain ⟨_, -, k⟩ := take_body t
    obtain rfl | rfl := low_role a (h ▸ ne)
    · cases take_is t m
      rw [k', PState.secondFinal₀, run_bind, run_body] at f
      simp [keep_got_ne _ (.inr (roles_ne (st := st) (show (0 : Role) ≠ 1 by decide)))] at f
    · cases take_is t' m
      rw [PState.secondFinal₁, run_bind, run_body, k] at f'
      simp at f'
  · change run H own (st.round₄ box) = _ at e
    unfold PState.round₄ at e
    rw [(role_iff _).1 rfl] at d
    rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e <;>
      obtain ⟨_, -, e⟩ := bind_some e <;> obtain ⟨_, t, e⟩ := bind_some e
    · obtain rfl := (who₃ d).resolve_right (by rw [h]; decide)
      cases take_is t m; cases e
    · obtain rfl := (who₃ d).resolve_right (by rw [h]; decide)
      cases take_is t m; cases e
    · obtain ⟨_, t', e⟩ := bind_some e
      obtain rfl | rfl := low_role a (h ▸ ne)
      · cases take_is t m; cases e
      · cases take_is t' m
        obtain ⟨_, k, e⟩ := bind_some e
        split at e <;> cases e
  · change run H own (st.round₅ noExt box) = _ at e
    unfold PState.round₅ at e
    rw [(role_iff _).1 rfl] at d
    rcases role_cases st with h | h | h <;> simp only [h, if_true, if_false, Fin.reduceEq] at e
    · obtain ⟨_, -, e⟩ := bind_some e; obtain ⟨_, t, e⟩ := bind_some e
      obtain rfl := (low_role a (who₄ d).1).resolve_left (h ▸ ne)
      cases take_is t m; cases e
    · obtain ⟨_, -, e⟩ := bind_some e; obtain ⟨_, t, e⟩ := bind_some e
      obtain rfl := (low_role a (who₄ d).1).resolve_right (h ▸ ne)
      cases take_is t m; cases e
    · exact (who₄ d).2 h
  all_goals cases n
theorem zero_step (s : st.stage = 0) (box' : Outbox field (kem H)) :
    st.step noExt expandA box = st.step noExt expandA box' := by unfold PState.step; rw [s]; rfl

end Refine.Nunatak.Keygen.Game
