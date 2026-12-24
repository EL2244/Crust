import Refine.Nunatak.Proof.Keygen.Bodies
/-! # Honest messages read back -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

namespace ReadBack
variable {H : Hashes} {own : Bytes} {α β : Type}
/-- Each result of the program meets Q. -/
def Post (own : Bytes) (prog : Program H α) (Q : α → Prop) : Prop := ∀ a, run H own prog = some a → Q a
theorem Post.bind {x : Program H α} {f : α → Program H β} {Q} (h : ∀ a, run H own x = some a → Post own (f a) Q) :
    Post own (x >>= f) Q := fun b e => by
  rw [run_bind, Option.bind_eq_some_iff] at e
  obtain ⟨a, ea, eb⟩ := e
  exact h a ea b eb
theorem Post.pure {a : α} {Q : α → Prop} (h : Q a) : Post (H := H) own (pure a) Q := fun _ e => Option.some.inj e ▸ h
theorem Post.failure {Q : α → Prop} : Post (H := H) own failure Q := fun _ e => by cases e
theorem Post.mapM {γ : Type} {f : γ → Program H β} {R : γ → β → Prop} (l : List γ) (h : ∀ c, Post own (f c) (R c)) :
    Post own (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons c l ih =>
    rw [List.mapM_cons]
    exact .bind fun b eb => .bind fun bs ebs => .pure (.cons (h c b eb) (ih bs ebs))
variable {st : State H}
/-- The party and the roles stay. -/
def Stays (st st' : State H) : Prop := st'.me = st.me ∧ st'.roles = st.roles
theorem take_post (r j box) : Post own (st.take r j box) fun y => Stays st y.2 := by
  unfold PState.take
  split
  · refine .bind fun _ _ => ?_
    dsimp only
    split <;> refine .bind fun _ _ => ?_ <;> split <;> exact .bind fun _ _ => .bind fun _ _ => .pure ⟨rfl, rfl⟩
  · exact .failure
theorem prove_post (p u l₁ v l₂ δ stmt) : Post own (st.prove p u l₁ v l₂ δ stmt) fun y => Trimmed p y.1 := by
  unfold PState.prove
  iterate 4 refine .bind fun _ _ => ?_
  refine .bind fun ⟨_, _, _⟩ _ => ?_
  iterate 9 refine .bind fun _ _ => ?_
  refine .pure fun k i h => ?_
  fin_cases k <;> exact if_neg (not_lt.2 h)
theorem tOpening_post (A j) : Post own (st.tOpening noExt A j) fun y => y.isLeft = decide (st.me = j + 1) := by
  unfold PState.tOpening
  refine .bind fun y _ => ?_
  split <;> rename_i e
  · exact .pure (by simp [e])
  · refine .bind fun _ _ a ea => ?_
    rw [run_map, run_ask] at ea
    cases ea; simp [e]
/-- The body has the length that its receiver expects, and reads back. -/
def Back (ρ : Roles) (r : ℕ) (i j : Party) (b : Body field) : Prop :=
  (bodyBytes b).length = bodyLength ρ r i j ∧ readBody ρ r i j (bodyBytes b) = some b
def Fine (ρ : Roles) (r : ℕ) (i : Party) (box : Outbox field (kem H)) : Prop := ∀ j ≠ i,
  ((box j).isSome ↔ 0 < bodyLength ρ r i j) ∧ ∀ m ∈ box j, ∃ hd b, m = .body hd b ∧ Back ρ r i j b
theorem sendWith_post {ρ r i} (ms : List (Party × Body field)) (back : ∀ m ∈ ms, Back ρ r i m.1 m.2)
    (all : ∀ j ≠ i, 0 < bodyLength ρ r i j → j ∈ ms.map (·.1)) : Post own (st.sendWith r ms) (Fine ρ r i) := by
  unfold PState.sendWith
  refine .bind fun hs e => .pure fun j hj => ?_
  have f := Post.mapM (R := fun m (y : Party × Msg field (kem H)) => y.1 = m.1 ∧ ∃ hd, y.2 = .body hd m.2) ms
    (fun m => .bind fun hd _ => .pure ⟨rfl, hd, rfl⟩) hs e
  have each : ∀ m ∈ (hs.find? (·.1 = j)).map (·.2), ∃ hd b, m = .body hd b ∧ Back ρ r i j b := by
    intro m hm
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some ey)
    obtain ⟨a, hd, b⟩ := (List.forall₂_iff_get.1 f).2 n (f.length_eq ▸ hn) hn
    have c : hs[n].1 = j := by simpa using List.find?_some ey
    exact ⟨hd, _, b, (a.symm.trans c) ▸ back _ (List.get_mem ..)⟩
  refine ⟨⟨fun s => ?_, fun l => ?_⟩, each⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨_, b, -, a, -⟩ := each m hm
    exact a ▸ List.length_pos_iff.2 (bodyBytes_small b).1
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (all j hj l)
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨a, -⟩ := (List.forall₂_iff_get.1 f).2 n hn (f.length_eq ▸ hn)
    rw [Option.isSome_map, List.find?_isSome]
    exact ⟨_, List.get_mem .., decide_eq_true a⟩
theorem fine_none {ρ r i} (h : ∀ j, bodyLength ρ r i j = 0) : Fine (H := H) ρ r i fun _ => none :=
  fun j _ => ⟨by simp [h j], fun _ e => by cases e⟩
theorem me_eq (st : State H) {k : Role} (h : st.role = k) : st.me = st.roles k := by
  rw [← h, PState.role, Equiv.apply_symm_apply]
theorem role_two (st : State H) (a : ¬ st.role = 0) (b : ¬ st.role = 1) : st.role = 2 := by
  revert a b; generalize st.role = k; revert k; decide
theorem mem_others (st : State H) {j : Party} : j ∈ st.others ↔ j ≠ st.me := by simp [PState.others]

section Roles
variable (ρ : Roles)
theorem apart : ρ 0 ≠ ρ 1 ∧ ρ 0 ≠ ρ 2 ∧ ρ 1 ≠ ρ 2 ∧ ρ 1 ≠ ρ 0 ∧ ρ 2 ≠ ρ 0 ∧ ρ 2 ≠ ρ 1 := by simp [ρ.injective.ne_iff]
theorem roles_three (j : Party) : j = ρ 0 ∨ j = ρ 1 ∨ j = ρ 2 := by
  obtain ⟨k, rfl⟩ := ρ.surjective j
  fin_cases k <;> simp
end Roles
theorem back_list {ρ r i} {l : List Party} {ms : List (Party × Body field)} {R : Party → Body field → Prop}
    (f : List.Forall₂ (fun j m => m.1 = j ∧ R j m.2) l ms) (h : ∀ j ∈ l, ∀ b, R j b → Back ρ r i j b) :
    (∀ m ∈ ms, Back ρ r i m.1 m.2) ∧ ms.map (·.1) = l := by
  induction f with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨x, y⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨fun m hm => ?_, by rw [List.map_cons, a.1, y]⟩
    rcases List.mem_cons.1 hm with rfl | hm
    exacts [a.1 ▸ h _ List.mem_cons_self _ a.2, x m hm]

theorem round₂_post (box) : Post own (st.round₂ box) fun o => Fine st.roles 2 st.me o.1 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₂
  iterate 7 refine .bind fun _ _ => ?_
  dsimp only
  split <;> rename_i e
  · rw [show st.me = st.roles 0 from me_eq _ e]
    iterate 3 refine .bind fun _ _ => ?_
    refine .bind fun ⟨lv, g⟩ z => .bind fun o eo => .pure (sendWith_post _ (fun m hm => ?_) (fun j hj _ => ?_) o eo)
    · rcases List.mem_pair.1 hm with rfl | rfl
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_digests n₃ g⟩
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_dealt _ (prove_post _ _ _ _ _ _ _ _ z)⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all
  split <;> rename_i e'
  · rw [show st.me = st.roles 1 from me_eq _ e']
    iterate 4 refine .bind fun _ _ => ?_
    refine .bind fun ⟨lv, g⟩ z => .bind fun o eo => .pure (sendWith_post _ (fun m hm => ?_) (fun j hj _ => ?_) o eo)
    · rcases List.mem_pair.1 hm with rfl | rfl
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_digests n₂ g⟩
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_signer _ _ (prove_post _ _ _ _ _ _ _ _ z)⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all
  · refine .pure (fine_none fun j => ?_)
    rw [show st.me = st.roles 2 from me_eq _ (role_two st e e')]
    simp [bodyLength]
theorem round₃_post (box) : Post own (st.round₃ box) fun o => Fine st.roles 3 st.me o.1 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₃
  dsimp only
  split <;> rename_i e
  · rw [me_eq _ e]
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun f _ => .bind fun o eo =>
      .pure (sendWith_post _ (fun m hm => ?_) (fun j hj l => ?_) o eo)
    · obtain rfl := List.mem_singleton.1 hm
      exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_final₃ n₂ f⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all [bodyLength]
  split <;> rename_i e'
  · rw [me_eq _ e']
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun f _ => .bind fun o eo =>
      .pure (sendWith_post _ (fun m hm => ?_) (fun j hj l => ?_) o eo)
    · obtain rfl := List.mem_singleton.1 hm
      exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_final₃ n₃ f⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all [bodyLength]
  · rw [me_eq _ (role_two st e e')]
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun ⟨_, _⟩ _ => ?_
    iterate 6 refine .bind fun _ _ => ?_
    refine .bind fun ⟨lv, g⟩ z => .bind fun o eo => .pure (sendWith_post _ (fun m hm => ?_) (fun j hj _ => ?_) o eo)
    · rcases List.mem_pair.1 hm with rfl | rfl
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_digestsFinal g _⟩
      · exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *],
          readBody_signerFinal _ _ (prove_post 2 _ _ _ _ _ _ _ z) _⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all
theorem round₄_post (box) : Post own (st.round₄ box) fun o => Fine st.roles 4 st.me o.1 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₄
  dsimp only
  split <;> rename_i e
  · rw [me_eq _ e]
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => ?_
    split
    swap; exact .failure
    refine .bind fun _ _ => .bind fun _ _ => .bind fun f _ => .bind fun o eo =>
      .pure (sendWith_post _ (fun m hm => ?_) (fun j hj l => ?_) o eo)
    · obtain rfl := List.mem_singleton.1 hm
      exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_final₄ f⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all [bodyLength]
  split <;> rename_i e'
  · rw [me_eq _ e']
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => ?_
    split
    swap; exact .failure
    refine .bind fun _ _ => .bind fun _ _ => .bind fun f _ => .bind fun o eo =>
      .pure (sendWith_post _ (fun m hm => ?_) (fun j hj l => ?_) o eo)
    · obtain rfl := List.mem_singleton.1 hm
      exact ⟨by simp [bodyBytes_length, Body.kind, bodyLength, *], readBody_final₄ f⟩
    · rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all [bodyLength]
  · rw [me_eq _ (role_two st e e')]
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => ?_
    split
    swap; exact .failure
    refine .bind fun _ _ => ?_
    split
    swap; exact .failure
    iterate 4 refine .bind fun _ _ => ?_
    exact .pure (fine_none fun j => by simp [bodyLength])
theorem rho_send {st' : State H} (s : Stays st st') (e : st.me ≠ st.roles 0) : Post own (do
    let ms ← st'.others.mapM fun j => do pure (j, Body.rho (← st'.rhoOpening noExt j))
    pure (← st'.sendWith 5 ms, { st' with stage := 6 })) fun o => Fine st.roles 5 st.me o.1 := by
  refine .bind fun ms em => .bind fun o eo => .pure ?_
  obtain ⟨a, b⟩ := back_list (ρ := st.roles) (r := 5) (i := st.me) (R := fun _ b => ∃ x, b = .rho x)
    (Post.mapM _ (fun j => .bind fun x _ => .pure ⟨rfl, x, rfl⟩) ms em) fun j hj _ ⟨x, hx⟩ => by
      have := (mem_others _).1 hj
      rw [s.1] at this
      exact hx ▸ ⟨by simp [bodyBytes_length, Body.kind, bodyLength, e, this.symm], readBody_rho x⟩
  exact sendWith_post _ a (fun j hj _ => b ▸ (mem_others _).2 (s.1 ▸ hj)) o eo
theorem round₅_post (box) : Post own (st.round₅ noExt box) fun o => Fine st.roles 5 st.me o.1 := by
  unfold PState.round₅
  dsimp only
  split <;> rename_i e
  · rw [me_eq _ e]
    refine .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => ?_
    split
    swap; exact .failure
    exact .bind fun _ _ => .bind fun _ _ => .pure (fine_none fun j => by simp [bodyLength])
  have n : st.me ≠ st.roles 0 := fun x => e (by rw [PState.role, x, Equiv.symm_apply_apply])
  split
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => ?_
    split
    · exact .bind fun _ _ => .bind fun _ _ => .bind fun _ x => Option.some.inj x ▸ rho_send (take_post _ _ _ _ t) n
    · exact .bind fun _ x => by cases x
  · exact .bind fun _ _ => .bind fun _ x => Option.some.inj x ▸ rho_send ⟨rfl, rfl⟩ n
theorem round₆_post (box) : Post own (st.round₆ noExt expandA box) fun o => Fine st.roles 6 st.me o.1 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₆
  dsimp only
  split <;> rename_i e
  · refine .bind fun _ _ => .bind fun ⟨_, s₁⟩ t₁ => .bind fun ⟨_, s₂⟩ t₂ => .bind fun _ _ => .bind fun ms em =>
      .bind fun o eo => .pure ?_
    have s : s₂.me = st.roles 0 := (take_post _ _ _ _ t₂).1.trans ((take_post _ _ _ _ t₁).1.trans (me_eq _ e))
    obtain ⟨a, b⟩ := back_list (ρ := st.roles) (r := 6) (i := st.roles 0)
      (R := fun j b => ∃ x y, b = .rhoT x y ∧ y.isLeft = decide (st.roles 0 = j + 1))
      (Post.mapM _ (fun j => .bind fun x _ => .bind fun y ey => .pure ⟨rfl, x, y, rfl, s ▸ tOpening_post _ _ _ ey⟩) ms em)
      fun j hj _ ⟨x, y, hx, hy⟩ => by
        have : st.roles 0 ≠ j := by rcases List.mem_pair.1 hj with rfl | rfl <;> assumption
        refine hx ▸ ⟨?_, readBody_rhoT x hy⟩
        simp only [bodyBytes_length, Body.kind, bodyLength, hy, if_neg this, openedT, if_true, decide_eq_true_eq]
        split <;> rfl
    rw [me_eq _ e]
    refine sendWith_post _ a (fun j hj _ => ?_) o eo
    rw [b]
    rcases roles_three st.roles j with rfl | rfl | rfl <;> simp_all
  · have n : st.me ≠ st.roles 0 := fun x => e (by rw [PState.role, x, Equiv.symm_apply_apply])
    exact .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .pure (fine_none fun j => by simp [bodyLength, n])
theorem round₇_post (box) : Post own (st.round₇ noExt expandA box) fun o => Fine st.roles 7 st.me o.1 := by
  unfold PState.round₇
  split <;> rename_i e
  · exact .bind fun _ _ => .pure (fine_none fun j => by simp [bodyLength, me_eq _ e])
  have n : st.me ≠ st.roles 0 := fun x => e (by rw [PState.role, x, Equiv.symm_apply_apply])
  refine .bind fun _ _ => .bind fun ⟨_, s₁⟩ t₁ => .bind fun _ _ => .bind fun ms em => .bind fun o eo => .pure ?_
  have s : s₁.me = st.me := (take_post _ _ _ _ t₁).1
  obtain ⟨a, b⟩ := back_list (ρ := st.roles) (r := 7) (i := st.me)
    (R := fun j b => ∃ y, b = .t y ∧ y.isLeft = decide (st.me = j + 1))
    (Post.mapM _ (fun j => .bind fun y ey => .pure ⟨rfl, y, rfl, s ▸ tOpening_post _ _ _ ey⟩) ms em)
    fun j hj _ ⟨y, hx, hy⟩ => by
      have : st.me ≠ j := s ▸ ((mem_others _).1 hj).symm
      refine hx ▸ ⟨?_, readBody_t hy⟩
      simp only [bodyBytes_length, Body.kind, bodyLength, hy, if_neg this, openedT, if_pos n, decide_eq_true_eq]
  exact sendWith_post _ a (fun j hj _ => b ▸ (mem_others _).2 (s ▸ hj)) o eo
theorem takes_post (r box) (l : List Party) (st : State H) :
    Post own (l.foldlM (fun st j => do pure (← st.take r j box).2) st) (Stays st) := by
  induction l generalizing st with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons j l ih =>
    rw [List.foldlM_cons]
    refine .bind fun s es a ea => ?_
    have x : Stays st s := Post.bind (fun y ey => .pure (take_post _ _ _ y ey)) s es
    have y := ih s a ea
    exact ⟨y.1.trans x.1, y.2.trans x.2⟩
theorem round₈_post (box) : Post own (st.round₈ noExt expandA box) fun o => Fine st.roles 8 st.me o.1 := by
  unfold PState.round₈
  refine .bind fun _ _ => .bind fun s₁ t₁ => .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => .bind fun ms em =>
    .bind fun o eo => .pure ?_
  have s : s₁.me = st.me := (takes_post _ _ _ _ _ t₁).1
  obtain ⟨a, b⟩ := back_list (ρ := st.roles) (r := 8) (i := st.me) (R := fun _ b => ∃ x y, b = .echo x y)
    (Post.mapM _ (fun j => .bind fun x _ => .bind fun y _ => .pure ⟨rfl, x, y, rfl⟩) ms em)
    fun j hj _ ⟨x, y, hx⟩ => by
      have : st.me ≠ j := s ▸ ((mem_others _).1 hj).symm
      exact hx ▸ ⟨by simp [bodyBytes_length, Body.kind, bodyLength, this], readBody_echo x y⟩
  exact sendWith_post _ a (fun j hj _ => b ▸ (mem_others _).2 (s ▸ hj)) o eo
theorem round₀_post : Post own st.round₀ fun o => ∃ h : Hello (kem H), h.2.length = 2 - st.me.val ∧
    o.1 = fun j => if j = st.me then none else some (.hello h) := by
  unfold PState.round₀
  refine .bind fun ks e => .pure ⟨_, ?_, rfl⟩
  rw [← (Post.mapM (R := fun _ _ => True) _ (fun _ _ _ => trivial) ks e).length_eq]
  generalize st.me = i
  revert i; decide
theorem round₁_post (box) : Post own (st.round₁ box) fun o => ∃ c : Cts (kem H), c.length = st.me.val ∧
    o.1 = fun j => if j = st.me then none else some (.cts c) := by
  unfold PState.round₁
  refine .bind fun _ _ => .bind fun _ _ => .bind fun cs e => .pure ⟨_, ?_, rfl⟩
  rw [← (Post.mapM (R := fun _ _ => True) _ (fun _ _ _ => trivial) cs e).length_eq]
  generalize st.me = i
  revert i; decide
/-- From round 2 on, the messages of a step are where a length is due, and read back. -/
theorem step_fine {box o} (e : run H own (st.step noExt expandA box) = some o) (a : 2 ≤ st.stage) (b : st.stage ≤ 8) :
    Fine st.roles st.stage st.me o.1 := by
  unfold PState.step at e
  generalize st.stage = k at *
  interval_cases k
  exacts [round₂_post _ o e, round₃_post _ o e, round₄_post _ o e, round₅_post _ o e, round₆_post _ o e, round₇_post _ o e,
    round₈_post _ o e]
end ReadBack
open ReadBack in
theorem reads (H : Hashes) : Reads H := by
  intro own st box o e top j hj
  by_cases two : 2 ≤ st.stage
  · obtain ⟨a, b⟩ := step_fine e two top j hj
    refine ⟨fun _ => a, fun m hm => ?_⟩
    obtain ⟨hd, y, rfl, u, v⟩ := b m hm
    exact ⟨u, two, v⟩
  refine ⟨fun x => absurd x two, fun m hm => ?_⟩
  unfold PState.step at e
  obtain k | k : st.stage = 0 ∨ st.stage = 1 := by omega
  · rw [k] at e ⊢
    obtain ⟨h, l, x⟩ := round₀_post o e
    rw [x] at hm
    cases (if_neg hj).symm.trans hm
    exact ⟨by simp [msgBytes, bodyLength, hj.symm, l, Nat.mul_comm], rfl, read_hello h l⟩
  · rw [k] at e ⊢
    obtain ⟨c, l, x⟩ := round₁_post _ o e
    rw [x] at hm
    cases (if_neg hj).symm.trans hm
    exact ⟨by simp [msgBytes, bodyLength, hj.symm, l, Nat.mul_comm], rfl, read_cts c l⟩

end Refine.Nunatak.Keygen
