import Refine.StatelessKeygen.Proof.OnceGuards
/-! # A party's own complaints, and the step behind a forward -/
noncomputable section
namespace Refine.StatelessKeygen.Once
open Common Rust Classical
open nunatak_stateless (Abort)

theorem own_complaint_proves (E : Setting) (sk σ : Bytes) (j d : ℕ) (L : Listed) (h : Hello) (vl : E.ValidList L)
    (eh : E.hello sk σ j d = .ok h) (vh : E.ValidHello h) (deals forwards prior) :
    ∀ c ∈ (E.gather σ j d L deals forwards prior).complaint, E.Proves h L c := by
  have hs : h.src = j ∧ h.keys = four fun i => if i = j then [] else E.kemKey (E.kemSeed σ i d) := by
    unfold Setting.hello at eh
    dsimp only at eh
    cases s : E.sig sk j "hello" (Hello.body ⟨j, d, four fun i => if i = j then [] else E.kemKey (E.kemSeed σ i d), []⟩) with
    | error a => rw [s] at eh; cases eh
    | ok z => rw [s] at eh; cases eh; exact ⟨rfl, rfl⟩
  have key (i : ℕ) (hi : i < 4) (ne : i ≠ j) : h.keys[i]! = E.kemKey (E.kemSeed σ i d) := by
    rw [hs.2]; interval_cases i <;> simp [four, List.range_succ, ne]
  have fold {α : Type} (g : Found → α → Found) (hg : ∀ f a, (∀ c ∈ f.complaint, E.Proves h L c) → ∀ c ∈ (g f a).complaint, E.Proves h L c) :
      ∀ (l : List α) f, (∀ c ∈ f.complaint, E.Proves h L c) → ∀ c ∈ (l.foldl g f).complaint, E.Proves h L c := by
    intro l; induction l with
    | nil => exact fun f x => x
    | cons a l ih => exact fun f x => ih _ (hg f a x)
  refine fold _ (fun f w x => ?_) _ _ (fold _ (fun f y x => ?_) _ _ nofun)
  · unfold Setting.takeForward
    cases o : E.openForward σ j d L w with
    | none => exact x
    | some b =>
      dsimp only
      split_ifs with t
      · exact x
      · intro c hc
        cases q : f.complaint with
        | some c0 => rw [q] at hc; exact x c (by rw [q]; exact hc)
        | none =>
          rw [q] at hc; cases hc
          unfold Setting.openForward at o
          split_ifs at o with g
          obtain ⟨⟨n1, n2, n3⟩, l, v⟩ := g
          have lt : w.src < 4 := v.1
          refine ⟨lt, n1, hs.1, vh, (key _ lt n1).symm, n2, by rw [key _ lt n1]; exact n3, vl, by rw [← l]; exact v, ?_⟩
          intro b' hb'; rw [o] at hb'; cases hb'; exact t
  · unfold Setting.takeDeal
    cases o : E.openDeal σ j d y.1 y.2 with
    | none => exact x
    | some b =>
      dsimp only
      by_cases u : Under L y.1
      · rw [if_neg (not_not.2 u)]
        by_cases t : E.TrueDeal y.1 j b
        · rw [if_pos t]; split_ifs <;> exact x
        · rw [if_neg t]
          intro c hc
          cases q : f.complaint with
          | some c0 => rw [q] at hc; exact x c (by rw [q]; exact hc)
          | none =>
            rw [q] at hc; cases hc
            unfold Setting.openDeal at o
            split_ifs at o with g
            obtain ⟨⟨n1, n2, n3⟩, v, m⟩ := g
            have lt : y.1.src < 4 := v.2.2.2.1
            refine ⟨lt, n1, hs.1, vh, (key _ lt n1).symm, n2, by rw [key _ lt n1]; exact n3, vl, rfl, u, v, m, ?_⟩
            intro b' hb'; rw [o] at hb'; cases hb'; exact t
      · rw [if_pos u]; split_ifs <;> exact x

variable {E : Setting}
theorem proved_step (p : Party) (s : Step) {c} (e : (E.step p s).1 = .ok (.complaint c)) {h}
    (eh : E.hello p.sk p.disk.σ p.disk.me p.disk.draw = .ok h) (vh : E.ValidHello h) : ∃ L ∈ s.listed, E.Proves h L c := by
  have st {L d f pr} (vl : E.ValidList L) (g : (E.gather p.disk.σ p.disk.me p.disk.draw L d f pr).stop L p.disk.me = some (.complaint c)) :
      ∃ L' ∈ some L, E.Proves h L' c := by
    rcases stop_cases g with ⟨x, hx, ⟨⟩⟩ | ⟨_, ⟨⟩⟩
    exact ⟨L, rfl, own_complaint_proves E _ _ _ _ L h vl eh vh _ _ _ c hx⟩
  have view {f : View → Out Reply} (g : (E.onView p f).1 = .ok (.complaint c)) : ∃ v, (f v).1 = .ok (.complaint c) := by
    unfold Setting.onView at g
    split at g
    · split_ifs at g; exact ⟨_, g⟩
    · cases g
  have en {q f r s} (g : (E.ending q f r s).1 = .ok (.complaint c)) : False := by
    obtain ⟨-, -, _, _, ⟨⟩⟩ := (ending E ..).2 _ g
  cases s with
  | start => obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | marks => cases e
  | hellos hs => obtain ⟨_, _, ⟨⟩⟩ := hellos_reply p hs _ e
  | list =>
    simp only [Setting.step, Setting.onList] at e
    split_ifs at e with c1
    · cases e
    · split at e
      · cases e; exact st c1 ‹_›
      · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | forward =>
    simp only [Setting.step, Setting.onForward] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e
      · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | commit x o ws =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    by_cases c1 : p.Banned ∨ ∃ y ∈ x, ¬ E.Certifies p.disk.named (E.lambda v.list) y
    · rw [if_pos c1] at e; cases e
    rw [if_neg c1] at e
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2] at e; cases e
    rw [if_neg c2] at e
    obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | prove o ws =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c] at e; cases e
    · rw [if_neg c] at e; cases e
  | ends =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    · cases e
    · split at e <;> cases e
  | signProof =>
    obtain ⟨v, e⟩ := view e
    cases g : v.proof <;> rw [g] at e
    · cases e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | cubes =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e <;> cases e
  | key =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    split at e <;> cases e
  | final =>
    obtain ⟨v, e⟩ := view e
    split_ifs at e
    split at e
    · cases e
    · exact (en e).elim
  | tags P W =>
    simp only [Setting.step, Setting.onTags] at e
    split at e
    · cases e
    · split_ifs at e
      cases g : E.gives p.disk _ P W true <;> rw [g] at e <;> cases e
  | repair =>
    simp only [Setting.step, Setting.onRepair] at e
    split_ifs at e with c1
    · cases e
    · split at e
      · cases e; exact st c1 ‹_›
      · cases e
      · exact (en e).elim
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith] at e
    split at e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
    · cases e
theorem forward_step {p : Party} {s w p'} (e : E.step p s = (.ok (.forward w), p')) : ∃ L k, s = .forward L k := by
  replace e : (E.step p s).1 = .ok (.forward w) := by rw [e]
  have st {f : Found} {L j} (g : f.stop L j = some (.forward w)) : False := by
    rcases stop_cases g with ⟨_, -, ⟨⟩⟩ | ⟨_, ⟨⟩⟩
  have view {f : View → Out Reply} (g : (E.onView p f).1 = .ok (.forward w)) : ∃ v, (f v).1 = .ok (.forward w) := by
    unfold Setting.onView at g
    split at g
    · split_ifs at g; exact ⟨_, g⟩
    · cases g
  have en {q f r s} (g : (E.ending q f r s).1 = .ok (.forward w)) : False := by
    obtain ⟨-, -, _, _, ⟨⟩⟩ := (ending E ..).2 _ g
  cases s with
  | start => obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | marks => cases e
  | hellos hs => obtain ⟨_, _, ⟨⟩⟩ := hellos_reply p hs _ e
  | list =>
    simp only [Setting.step, Setting.onList] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e; exact (st ‹_›).elim
      · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | forward => exact ⟨_, _, rfl⟩
  | commit x o ws =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    by_cases c1 : p.Banned ∨ ∃ y ∈ x, ¬ E.Certifies p.disk.named (E.lambda v.list) y
    · rw [if_pos c1] at e; cases e
    rw [if_neg c1] at e
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2] at e; cases e
    rw [if_neg c2] at e
    obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | prove o ws =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c] at e; cases e
    · rw [if_neg c] at e; cases e
  | ends =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    · cases e
    · split at e <;> cases e
  | signProof =>
    obtain ⟨v, e⟩ := view e
    cases g : v.proof <;> rw [g] at e
    · cases e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | cubes =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e <;> cases e
  | key =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    split at e <;> cases e
  | final =>
    obtain ⟨v, e⟩ := view e
    split_ifs at e
    split at e
    · cases e
    · exact (en e).elim
  | tags P W =>
    simp only [Setting.step, Setting.onTags] at e
    split at e
    · cases e
    · split_ifs at e
      cases g : E.gives p.disk _ P W true <;> rw [g] at e <;> cases e
  | repair =>
    simp only [Setting.step, Setting.onRepair] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e; exact (st ‹_›).elim
      · cases e
      · exact (en e).elim
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith] at e
    split at e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
    · cases e
theorem proved {p : Party} {rq : Request} {c p'} (e : E.request p rq = (.ok (.complaint c), p')) (h)
    (eh : E.hello p.sk p.disk.σ p.disk.me p.disk.draw = .ok h) (vh : E.ValidHello h) :
    ∃ s ∈ rq.stepList, ∃ L ∈ s.listed, E.Proves h L c := by
  obtain ⟨s, m, q, st, g⟩ := last_step (I := Stays p) (refl p) (fun _ _ _ _ _ a g _ => trans a (stays_of g)) e
  obtain ⟨a1, -, -, a4, a5, -, a7⟩ := st.head
  exact ⟨s, m, proved_step q s (by rw [g]) (by rw [a1, a4, a5, a7]; exact eh) vh⟩

end Refine.StatelessKeygen.Once
