import Ogive.Proof.Three.OrderRun
import Ogive.Proof.Three.OrderLists
import Ogive.Proof.Three.OrderCount
/-! # The clerk keeps the order of steps -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Common.Hop Three.Front Clerk MarksStep
variable {Γ : Setting} {α : Type} {g : Table Γ} {s : All Γ} {σ : Clerk.State Γ} {β β' : Books Γ} {e e' : Extra Γ}

/-- The key, the count of attempts and the pools in the making. -/
structure Top (σ : Clerk.State Γ) (β : Books Γ) : Prop where
  dealt : σ.dealt = false → β.key = none
  keyed : σ.keyed → β.key.isSome
  attempts : σ.attempts = β.tosses
  making : ∀ pid, β.pools pid = (σ.making pid).bind fun P => P.tossed.map fun y => ⟨P.S, 0, y.1, P.J, 0, 0, 0, y.2⟩
  sized : ∀ pid P, σ.making pid = some P → β.key.isSome ∧ Sized P.S P.J P.J'
def Link (σ : Clerk.State Γ) (s : All Γ) : Prop :=
  (extra s).Fine → Tidy (plain 1) (books s) (extra s) ∧ Top σ (books s) ∧ ∀ i, Kept (books s) (extra s) i (σ.keepers i)
/-- What holds within a step of the party i, for its keeper k. -/
def Mid (σ : Clerk.State Γ) (i : Γ.Party) (k : Desk Γ) (s : All Γ) : Prop := (extra s).Fine →
  Tidy (plain 1) (books s) (extra s) ∧ Top σ (books s) ∧ (∀ j, j ≠ i → Kept (books s) (extra s) j (σ.keepers j)) ∧ Kept (books s) (extra s) i k
theorem Top.next {v a x₀ x r i} (h : Top σ β) (o : party x = some i) (n : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Top σ β' := by
  have go {β' : Books Γ} (a : β'.key = β.key) (b : β'.tosses = β.tosses) (c : β'.pools = β.pools) : Top σ β' :=
    ⟨a ▸ h.dealt, a ▸ h.keyed, b ▸ h.attempts, c ▸ h.making, a ▸ h.sized⟩
  cases n with
  | dead d => exact absurd fine d
  | deal => cases o
  | toss => cases o
  | _ => exact go rfl rfl rfl
theorem obeys_at {i} {step : Desk Γ → Clerk.Code Γ (α × Desk Γ)} (h : Obeys g (step (σ.keepers i)) s fun r => Mid σ i r.2) :
    Obeys g (σ.at i step) s fun r => Link r.2 := by
  refine Obeys.bind h fun r s' m f => ?_
  obtain ⟨t, top, rest, own⟩ := m f
  refine ⟨t, ⟨top.dealt, top.keyed, top.attempts, top.making, top.sized⟩, fun j => ?_⟩
  by_cases c : j = i
  · subst c; simp only [update_self]; exact own
  · simp only [update_of_ne c]; exact rest j c
variable (td : Tidies) {i : Γ.Party} {k : Desk Γ}
include td
/-- A call of the party i. -/
theorem ask_own {x : Op Γ} {P : x.Reply → All Γ → Prop} (o : party x = some i) (m : Mid σ i k s) (f : (extra s).Fine) (p : Pre (books s) (extra s) x)
    (post : ∀ r s', ((extra s').Fine → Next (plain 1) s.1 s.2.1 (books s) (extra s) x r (books s') (extra s') ∧ Named g s x r s') →
      (∀ k', ((extra s').Fine → Kept (books s') (extra s') i k') → Mid σ i k' s') → P r s') : Obeys g (ask x) s P := by
  obtain ⟨t, top, rest, -⟩ := m f
  refine obeys_ask td t f p fun r s' h => post r s' (fun f' => ⟨(h f').1, (h f').2.2⟩) fun k' own f' => ⟨(h f').2.1, top.next o (h f').1 f', fun j c => ?_, own f'⟩
  exact (rest j c).other (by rw [o]; exact fun q => c (Option.some.inj q).symm) p (h f').1 f'
omit td in
theorem Mid.desk (m : Mid σ i k s) {k'} (h : Kept (books s) (extra s) i k → Kept (books s) (extra s) i k') : Mid σ i k' s :=
  fun f => ⟨(m f).1, (m f).2.1, (m f).2.2.1, h (m f).2.2.2⟩
variable (m : Mid σ i k s) (f : (extra s).Fine)
include m f
theorem obeys_commit (pid b K) : Obeys g (Clerk.commit i k pid b K) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  unfold Clerk.commit
  cases c : (k.pools pid).filter fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J with
  | none => exact m
  | some P =>
    obtain ⟨hP, room⟩ := Option.filter_eq_some_iff.1 c
    have room := of_decide_eq_true room
    refine Obeys.map (ask_own td rfl m f (commit_pre own hP room) fun r s' n done => ?_)
    have post f' := commit_post own t hP room (n f').1 f'
    rcases r with _ | _ | y
    exacts [done _ fun f' => (post f').1, done _ fun f' => (post f').1.drop _, done _ fun f' => (post f').1.setBlock fun _ q => by cases q; exact (post f').2 y rfl]
theorem obeys_open (pid b K cm sum) : Obeys g (Clerk.open i k pid b K cm sum) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  refine obeys_else (tries_test (m.desk (·.spend _)) fun c => Tries.bind (P := fun y => Mid σ i (k.setBlock (pid, b) (some (.opened K cm sum y.1)))) ?_ fun _ _ q => tries_pure (by dsimp only; exact q))
  refine ask_own td rfl m f (open_pre own c.2) fun r s' n done => ?_
  have post f' := open_post own t (open_pre own c.2) (n f').1 f'
  cases r <;> exact done _ post
theorem obeys_take (pid b K sd) : Obeys g (Clerk.take i k pid b K sd) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  refine obeys_else (tries_need (m.desk (·.spend _)) fun P hP => ?_)
  split
  · rename_i K' cm sum ct c
    refine tries_test (m.desk (·.spend _)) fun q => ?_
    subst q
    refine Tries.bind (P := fun w => Mid σ i ((k.setBlock (pid, b) none).release (blockAt P pid b K' w ct))) ?_ fun _ _ q => tries_pure (by dsimp only; exact q)
    refine ask_own td rfl m f (take_pre own c) fun r s' n done => ?_
    have post f' := take_post own hP c (n f').1 f'
    cases r <;> exact done _ post
  · exact m.desk (·.spend _)
theorem obeys_list (r) : Obeys g (Clerk.list i k r) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  refine obeys_else (tries_need m fun P hP => tries_test m fun c => tries_need m fun l hl => tries_test m fun c' => ?_)
  refine Tries.bind (P := fun y s' => (extra s').Fine → s' = s ∧ y = nameOn g s r l) (tries_lift (obeys_ask td t f trivial fun _ _ h f' => (h f').2.2)) ?_
  rintro ⟨mu, d₁⟩ s' h
  by_cases f' : (extra s').Fine
  swap; · exact Obeys.dead f' fun | none => fun q => absurd q f' | some _ => fun q => absurd q f'
  obtain ⟨rfl, name⟩ := h f'
  refine tries_test m fun _ => Tries.bind (P := fun _ => Mid σ i { k.setList d₁ (some ⟨r.pid, mu, l, .listed⟩) with
    free := fun x => if x ∈ r.places then none else k.free x }) (tries_lift ?_) fun _ _ q => tries_pure (by dsimp only; exact q)
  refine ask_own td rfl m f (list_pre own t hP ⟨c.1, c.2.1, c.2.2.1⟩ hl c') fun y s'' n done => done _ fun f'' => ?_
  have := (n f'').2
  simp only [Named] at this; rw [← name] at this
  exact list_post own t (n f'').1 f'' this.1 this.2
theorem obeys_score (d₁ rq) : Obeys g (Clerk.score i k d₁ rq) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  have shut := m.desk (·.close d₁)
  refine obeys_else (tries_need shut fun l hl => tries_need shut fun P hP => ?_)
  obtain ⟨l', ml, s1, s2, turn⟩ := own.lists _ _ hl
  refine Tries.bind (P := fun done s' => Mid σ i (k.setList d₁ none) s' ∧ ((extra s').Fine → books s' = books s ∧ done = covered' (books s) i d₁ ∧
    (1 ≤ rq.sizes.1 → done + rq.sizes.1 ≤ l'.places.length → (extra s').kits (i, l'.pid) ≤ rq.sizes.2 → Pre (books s) (extra s') (.score i d₁ rq)))) ?_ ?_
  · split
    · rename_i n kit coin ph
      rw [ph] at turn
      refine Tries.bind (P := fun (b : Bool) s' => Mid σ i (k.setList d₁ none) s' ∧ ((extra s').Fine → books s' = books s ∧ (b → (extra s').coined (i, d₁) = some coin)))
        (tries_lift (ask_own td (x := .coin i d₁ coin) rfl m f ⟨by rw [show (books s).lists (i, d₁) = some l' from ml]; rfl, turn.2.2⟩ fun r s' n done => ?_)) fun b s' q => ?_
      · have post f' := coin_post own (n f').1 f'
        exact ⟨done _ fun f' => (post f').2.2.1, fun f' => ⟨(post f').1, (post f').2.2.2⟩⟩
      · have zero : 0 = covered' (books s) i d₁ := by rw [covered', turn.1]; rfl
        exact tries_test q.1 fun c => ⟨q.1, fun f' => ⟨(q.2 f').1, zero, fun a b d => ⟨l', ml, turn.2.1, a, zero ▸ b, d, turn.1, (q.2 f').2 c⟩⟩⟩
    · rename_i n kit told done numbers ph
      rw [ph] at turn
      obtain ⟨gv, y, hy, dn, nums⟩ := turn
      have cov : done = covered' (books s) i d₁ := by rw [covered', show ((books s).stages (i, d₁)).getLast? = some y from hy]; exact dn.symm
      exact tries_test shut fun c => ⟨shut, fun _ => ⟨rfl, cov, fun a b d => ⟨l', ml, gv, a, cov ▸ b, d, y, hy, by rw [← nums, List.length_map] at c; exact c⟩⟩⟩
    · exact shut
  · rintro done s' ⟨mid, more⟩
    by_cases f' : (extra s').Fine
    swap; · exact Obeys.dead f' fun | none => fun q => absurd q f' | some _ => fun q => absurd q f'
    obtain ⟨same, rfl, pre⟩ := more f'
    obtain ⟨t', -, -, own'⟩ := mid f'
    have hP' : (k.setList d₁ none).pools l.pid = some P := by simp only [Keeper.setList]; exact hP
    refine tries_test mid fun c => ?_
    obtain ⟨-, -, -, -, -, -, -, kt⟩ := (own'.pools _ _ hP').2
    have p := pre c.1 (s2 ▸ c.2.1) (s1 ▸ kt.trans c.2.2.1)
    rw [← same] at p ml ⊢
    refine Tries.bind (P := fun y => Mid σ i ((k.setPool l.pid { P with more.next := rq.sizes.2 + y.1.length }).setList d₁
      (some { l with more := .scored (covered' (books s') i d₁ + rq.sizes.1) y.1 }))) (tries_lift ?_) fun _ _ q => tries_pure (by dsimp only; exact q)
    exact ask_own td rfl mid f' p fun r s'' n done => done _ fun f'' => close_set (k := k) .. ▸ score_post own' t' ml ⟨s1, s2⟩ hP' p (n f'').1 f''
theorem obeys_release (d₁ n told) : Obeys g (Clerk.release i k d₁ n told) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  have shut := m.desk (·.close d₁)
  refine obeys_else (tries_need shut fun l hl => tries_test shut fun _ => ?_)
  split
  · rename_i done numbers ph
    refine tries_test shut fun c => tries_need shut fun cl hc => Tries.bind (P := fun _ => Mid σ i (k.setList d₁ (some { l with more := .released cl })))
      (tries_lift ?_) fun _ _ q => tries_pure (by dsimp only; exact q)
    obtain ⟨l', ml, -, -, turn⟩ := own.lists _ _ hl
    rw [ph] at turn
    obtain ⟨gv, y, hy, -, nums⟩ := turn
    have len : numbers.length = y.st.places.length := by rw [← nums, List.length_map]
    have := (List.getElem?_eq_some_iff.1 hc).1
    exact ask_own td rfl m f ⟨by rw [show (books s).lists (i, d₁) = some l' from ml]; rfl, gv, y, hy, c.1, by omega, len ▸ c.2⟩
      fun r s' nx done => done _ fun f' => release_post own t hl ph hc (nx f').1 f'
  · exact shut
theorem obeys_reclaim (d₁ value) : Obeys g (Clerk.reclaim i k d₁ value) s fun r => Mid σ i r.2 := by
  obtain ⟨t, -, -, own⟩ := m f
  unfold Clerk.reclaim; split
  · rename_i pid mu places c hl
    obtain ⟨l', -, -, -, turn⟩ := own.lists _ _ hl
    refine Obeys.map (ask_own td rfl m f ⟨turn.1, turn.2.1⟩ fun r s' nx done => ?_)
    have post f' := shows_post own hl (nx f').1 f'
    cases r <;> exact done _ post
  · exact m.desk (·.close _)
end Ogive.Three.Proof.OrderStep
