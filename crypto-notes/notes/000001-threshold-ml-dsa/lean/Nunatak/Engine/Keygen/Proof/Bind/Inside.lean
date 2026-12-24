import Nunatak.Engine.Keygen.Proof.Bind.Twins
/-! # The two sides in step: a delivery to an instance of the pair -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}
theorem Tied.step {s : List (Run G κ Y)} {W W' : Keygen.Run G κ Y} (h : Tied c K w s W) {i : Party} {r u : Run G κ Y}
    (e : s[K i]? = some r) (ro : u.note.roles = r.note.roles)
    (rest : ∀ j ≠ i, u.run.party j = r.run.party j ∧ u.run.sent 1 j = r.run.sent 1 j ∧ W'.party j = W.party j ∧ W'.sent 1 j = W.sent 1 j)
    (cs : W'.coins = W.coins) (ro' : W'.roles = W.roles) (s₀ : W'.sent 0 = W.sent 0)
    (s₁ : W'.sent 1 i (third i c) = u.run.sent 1 i (third i c)) (p : W'.party i = u.run.party i) (z : (u.run.party i).stage ≠ 0) :
    Tied c K w (s.set (K i) u) W' := fun j hj => by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h j hj
  have here := List.getElem?_set_self (a := u) (List.getElem?_eq_some_iff.1 e).1
  rw [cs, ro', s₀]
  refine ⟨a₁, a₂, ?_⟩
  by_cases x : j = i
  · subst x
    rw [here]
    exact ⟨s₁, fun r' e' => by cases e'; exact ⟨ro.trans (a₄ r e).1, fun _ => p⟩, fun y => absurd (y u rfl) z⟩
  obtain ⟨b₁, b₂, b₃, b₄⟩ := rest j x
  rw [b₃, b₄]
  by_cases y : K i = K j
  · rw [← y] at a₃ a₄ a₅ ⊢
    rw [here]
    refine ⟨by rw [a₃, e, Option.bind_some, Option.bind_some, b₂], fun r' e' => ?_, fun z => a₅ fun r' e' => ?_⟩
    · cases e'; rw [ro, b₁]; exact a₄ r e
    · cases e.symm.trans e'; rw [← b₁]; exact z u rfl
  · rw [List.getElem?_set_ne y]; exact ⟨a₃, a₄, a₅⟩
theorem Alike.shadow {i : Party} (hi : i ≠ c) {r r' : Keygen.Run G κ Y} (h : Alike c K (K i) r r') {y}
    (hy : Acts c (r.party i) i y) : Alike c K (K i) (r.after i (r.party i).stage y.2) (shadow r' i y.1) := fun j hj => by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h j hj
  unfold Bind.shadow
  by_cases x : j = i
  swap
  · rw [after_sent_ne _ x, after_sent_ne _ x, after_party_ne _ x, after_party_ne _ x, after_coins, after_coins]
    exact ⟨a₁, a₂, a₃, a₄⟩
  subst x
  rw [a₂]
  rcases hy with rfl | ⟨z, out, st', rfl, f, k⟩
  · simp only [Option.map_none, Run.after, update_self]
    exact ⟨a₁, a₂, rfl, fun n => absurd rfl n⟩
  refine ⟨?_, ?_, ?_, fun n => absurd rfl n⟩
  · by_cases o : (r.party j).stage = 1
    · simp only [Option.map_some, Run.after, o, update_self, (k o.le).2]
      exact plain_left c hi (third_facts j c hi).2.1 out
    · rw [after_sent_other _ _ (Ne.symm o), after_sent_other _ _ (Ne.symm o), a₁]
  · simp only [Option.map_some, Run.after, update_self]; exact f.2.1.symm
  · simp only [Option.map_some, Run.after, update_self]; exact a₃.trans f.1.2.2.2.symm
theorem broken_set {s : List (Run G κ Y)} {i : Party} (hi : i ≠ c) {r u : Run G κ Y} (e : s[K i]? = some r)
    (h : (∃ h, u.note.peer i = some h ∧ h ≠ greeting w (third i c)) ∨ ∃ a, u.note.passed i = some a ∧ a ≠ K (third i c)) :
    Broken c K w ((s.set (K i) u).map Run.note) :=
  ⟨i, hi, u.note, at_note (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), .inr (h.imp_right .inl)⟩
/-- The ask breaks the pair: another broadcast in the other party's place, or a check that passes on a third instance. -/
def Breaks (c : Party) (K : Party → ℕ) (w : Draws κ) (round : ℕ) (ok : Prop) (i : Party) (peer : Option (Hello κ)) (src : Option ℕ) : Prop :=
  round = 1 ∧ (∃ h, peer = some h ∧ h ≠ greeting w (third i c)) ∨ round = 2 ∧ ok ∧ ∃ a, src = some a ∧ a ≠ K (third i c)
theorem Breaks.mark {s : List (Run G κ Y)} {i : Party} (hi : i ≠ c) {r : Run G κ Y} (e : s[K i]? = some r) {peer d src}
    (h : Breaks c K w (r.run.party i).stage (Checks c s r i d src) i peer src) (bad o u) :
    Leaves (fun y => Broken c K w ((s.set (K i) y.2).map Run.note)) (mark c dg s r i bad peer d src o u) := by
  rw [mark_eq]
  refine leaves_map _ (leaves_all (fun g => broken_set hi e ?_) _)
  unfold noteAfter
  rcases h with ⟨a, b⟩ | ⟨a, b, x⟩
  · rw [if_pos a]; exact .inl (by simpa using b)
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨a, b⟩]; exact .inr (by simpa using x)
variable [Fintype Yb] [Nonempty Yb] {s : Runs G κ Yb L} {u : Both G κ Yb L}
/-- Unless the ask breaks the pair, the byte game's instance takes the step of the game's. -/
theorem pass_eq {W : Keygen.Run G κ (Yb × Wire.Link L)} (t : Tied c K w s W) {i r} (hi : i ≠ c) (e : s[K i]? = some r)
    (cs : r.run.coins i = w.2.1 i) (live : ¬ (r.run.party i).done) (z : (r.run.party i).stage ≠ 0) (bad peer d src xs)
    (h : ¬ Breaks c K w (r.run.party i).stage (Checks c s r i d src) i peer src) :
    pass c C nm Mac F expandA i (if (r.run.party i).stage = 2 ∧ ¬ Checks c s r i d src then none else bad)
      (¬ ((r.run.party i).stage = 2 ∧ ¬ Checks c s r i d src) ∧ ((r.run.party i).stage = 1 → peer.isSome)) xs [W] =
      (fun y => (y.1, [W.after i (r.run.party i).stage y.2])) <$> moves c C nm Mac F expandA s r i bad peer d src xs := by
  obtain ⟨m₁, m₂, m₃⟩ := third_facts i c hi
  have p := ((t i hi).2.2.2.1 r e).2 z
  obtain ⟨-, b₀, b₁, -⟩ := t _ m₁
  rw [m₃] at b₀ b₁
  simp only [pass, wireOn, List.getElem?_cons_zero, moves]
  rw [p, (t i hi).1, ← cs, if_neg (not_or.2 ⟨hi, live⟩)]
  refine congrArg _ ?_
  by_cases one : (r.run.party i).stage = 1
  · rw [if_pos (show (r.run.party i).stage ≤ 2 by omega), if_pos (Or.inl one), given, if_pos one, if_neg (fun x => by omega)]
    congr 3
    funext j
    simp only [inboxOf, Wire.pairUp, p, one, b₀]
    rcases peer with _ | g
    · simp
    · obtain rfl : g = greeting w (third i c) := by_contra fun x => h (.inl ⟨one, g, rfl, x⟩)
      simp
  by_cases two : (r.run.party i).stage = 2
  · rw [if_pos two.le, if_pos (Or.inr two), given, if_neg one, pure_bind, pure_bind]
    by_cases ok : Checks c s r i d src
    · rw [if_pos ok, if_neg (fun x => x.2 ok)]
      obtain ⟨a, rfl⟩ : ∃ a, src = some a := by
        have := ok.2
        rcases src with _ | a
        exacts [(by cases this), ⟨a, rfl⟩]
      obtain rfl : a = K (third i c) := by_contra fun x => h (.inr ⟨two, ok, a, rfl, x⟩)
      congr 2
      funext j
      simp [inboxOf, Wire.pairUp, p, two, b₁, ok, named]
    · rw [if_neg ok, if_pos ⟨two, ok⟩, ← act_empty c C nm Mac F expandA _ two]
      congr 2
      funext j
      simp [inboxOf, two, ok]
  · have l : ¬ (r.run.party i).stage ≤ 2 := by omega
    simp only [if_neg l, if_neg (not_or.2 ⟨one, two⟩)]
theorem step_inside (l : Left c K w s) (ri : Right c K w u) (n : Near c K w s u) {i r} (hi : i ≠ c) (e : s[K i]? = some r)
    (live : ¬ (r.run.party i).done) (bad peer d src xs) :
    InStep c C nm Mac F expandA dg K w (.inr (.deliver (K i) i bad peer d src xs)) s u := by
  obtain ⟨r', e', nn, al⟩ := n.1.get e
  have lo : low c K < s.length := (low_le hi).trans_lt (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨W, eW, t⟩ := n.2 lo
  obtain ⟨-, st, sp, -⟩ := al i hi
  have live' : ¬ (r'.run.party i).done := by rwa [PState.done, st, sp]
  have ck := n.1.checks nn i d src
  unfold InStep
  simp only [hostOn, sideOn, e, e']
  rw [if_neg (not_or.2 ⟨hi, live⟩), if_neg (by simp [hi, live'])]
  by_cases b : Breaks c K w (r.run.party i).stage (Checks c s r i d src) i peer src
  · refine .inr ⟨leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => leaves_map _ (b.mark dg hi e ..),
      leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => leaves_map _ (Breaks.mark dg hi e' ?_ ..)⟩
    rwa [st, ck]
  left
  have fin (y) (hy : Acts c (r.run.party i) i y) (W') (h : ∀ n : Note κ, n.roles = r.note.roles →
      Tied c K w (s.set (K i) ⟨r.run.after i (r.run.party i).stage y.2, n⟩) W') :
      Lock (fun y y' => y.1 = y'.1 ∧ Near c K w y.2 y'.2) ((fun z => (z.1, s.set (K i) z.2)) <$>
        mark c dg s r i bad peer d src y.1 (r.run.after i (r.run.party i).stage y.2))
        ((fun z => (z.1, (u.1.1.set (K i) z.2, u.1.2), [W'])) <$> mark c dg u.1.1 r' i bad peer d src y.1 (shadow r'.run i y.1)) := by
    rw [mark_eq, mark_eq, st, ck, nn, Functor.map_map, Functor.map_map]
    exact Lock.all _ fun g => ⟨rfl, n.1.set _ rfl (al.shadow hi hy), fun _ => ⟨W', rfl, h _ (noteAfter_roles ..)⟩⟩
  have spec := moves_spec c C nm Mac F expandA s r i bad peer d src xs
  obtain ⟨cs, seed⟩ := l.seeded i hi r e
  rw [st, ck, eW]
  by_cases z : (r.run.party i).stage = 0
  · have mv : moves c C nm Mac F expandA s r i bad peer d src xs =
        pure (some (plain c i (ahead w r.note.roles i).1), some (ahead w r.note.roles i)) := by
      rw [moves, if_neg (by omega), if_pos (by omega), pure_bind, act_zero c C nm Mac F expandA _ z, seed z, cs]; rfl
    rw [mv] at spec
    rw [if_pos z, mv, pure_bind, pure_bind, ri.kept (n.1.1 ▸ lo) i hi r.note.roles]
    refine fin _ spec.1 W fun m hm => t.step e hm (fun j hj =>
      ⟨after_party_ne r.run hj (r.run.party i).stage (some (ahead w r.note.roles i)),
      after_sent_ne r.run hj (r.run.party i).stage 1 (some (ahead w r.note.roles i)), rfl, rfl⟩) rfl rfl rfl ?_ ?_ ?_
    · rw [(t i hi).2.2.1, e, Option.bind_some]
      rw [after_sent_other r.run i (show 1 ≠ (r.run.party i).stage by omega)]
    · rw [(t i hi).2.2.2.2 fun v ev => by cases e.symm.trans ev; exact z, ← ((t i hi).2.2.2.1 r e).1]
      simp only [Run.after, update_self]
    · simp only [Run.after, update_self]; exact one_ne_zero
  · rw [if_neg z, pass_eq C nm Mac F expandA t hi e cs live z bad peer d src xs b, bind_map_left]
    have p := ((t i hi).2.2.2.1 r e).2 z
    refine Lock.same spec fun y hy => fin y hy.1 _ fun m hm => t.step e hm (fun j hj => ⟨after_party_ne _ hj _ _,
      after_sent_ne _ hj _ _ _, after_party_ne _ hj _ _, after_sent_ne _ hj _ _ _⟩) (after_coins ..) (after_roles ..)
      (after_sent_other _ _ (Ne.symm z) _) ?_ ?_ ?_
    · have a := (t i hi).2.2.1
      rw [e, Option.bind_some] at a
      by_cases o : (r.run.party i).stage = 1
      · rcases y with ⟨_, _ | ⟨out, st'⟩⟩
        · exact a
        · simp only [Run.after, o, update_self]
      · rw [after_sent_other _ _ (Ne.symm o), after_sent_other _ _ (Ne.symm o), a]
    · rcases y with ⟨_, _ | ⟨out, st'⟩⟩ <;> simp only [Run.after, update_self, p]
    · rcases hy.1 with rfl | ⟨_, out, st', rfl, f, -⟩ <;> simp only [Run.after, update_self]
      · exact z
      · rw [f.2.1]; omega
end Nunatak.Engine.Keygen.Bind
