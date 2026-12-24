import LcReach
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem captured_counted (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) :
    ∀ x c, s.cap x c = true → s.cnt x c = true := (inv_reach W P h).c1

theorem captured_le_f (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) (c : D) (hfit : S.fit c = true)
    (L : List H) (hn : L.Nodup) (hm : ∀ x ∈ L, x ∈ S.mem c) (hc : ∀ x ∈ L, s.cap x c = true) : L.length ≤ S.f c := by
  have I := inv_reach W P h
  apply Classical.byContradiction; intro hl
  obtain ⟨w, hw, hp⟩ := exists_not_of_count L (S.mem c) (fun j => s.cnt j c) _ hn hm (I.c3 c hfit) (by omega)
  have := I.c1 _ _ (hc w hw); simp_all

theorem stored_means (P : o.Primary) {s : St H D K R} {a : Act H D K R} (g : guard S o s a) (x : H) (r : R)
    (h0 : s.npc x r < 3) (h1 : 3 ≤ (eff S o s a).npc x r) :
    (∃ Ws, a = .store x r Ws) ∧ (eff S o s a).share x (S.tgt r) = some r := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  cases a
  case store h' r' Ws =>
    have : x = h' ∧ r = r' := by simp only [eff, up2] at h1; grind
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨⟨Ws, rfl⟩, by simp [eff, up2]⟩
  all_goals (exfalso; simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind)

theorem keyfile_all_stored (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) (r : R)
    (hp : S.prot (S.key r) = true) (hk : s.kf r = true) :
    S.fit (S.tgt r) = true ∧ ∀ x ∈ S.mem (S.tgt r), s.cap x (S.tgt r) = false → 4 ≤ s.npc x r := by
  refine ⟨(inv_reach W P h).k2 r hp hk, ?_⟩
  intro x hx hc
  rcases (inv_reach W P h).k1 r hp hk x hx with h | h
  · exact h
  · simp_all

/-- Each party is corrupt and counted, or stored this share and lost it by a fault of the disk, or is honest and
has it on its disk (whether or not its hash holds just now). An erasure by the protocol is never excused. -/
def whole (S : Setting H D K R) (s : St H D K R) (r : R) : Prop :=
  ∀ x ∈ S.mem (S.tgt r), s.cnt x (S.tgt r) = true ∨ (s.lost x r = true ∧ 3 ≤ s.npc x r) ∨
    (s.adv x (S.tgt r) = false ∧ s.share x (S.tgt r) = some r)

/-- A whole sharing of a fit committee that every party without captured secrets stored and echoed. -/
def stands (S : Setting H D K R) (s : St H D K R) (r : R) : Prop :=
  whole S s r ∧ S.fit (S.tgt r) = true ∧ allNew S s r 4

theorem whole_or_higher {s : St H D K R} (I : Inv S o s) (r : R) (ha : allNew S s r 4) :
    whole S s r ∨ ∃ r', s.kf r' = true ∧ S.key r' = S.key r ∧ S.ord (S.tgt r) < S.ord (S.tgt r') := by
  apply Classical.byContradiction; intro hno
  apply hno; left
  intro x hx
  have h1 := ha x hx
  have h2 := I.c1 x (S.tgt r)
  have h3 := I.e2 x r
  have h4 := I.c4 x (S.tgt r)
  grind

theorem whole_above {s : St H D K R} (I : Inv S o s) (r : R) (hp : S.prot (S.key r) = true) (ha : allNew S s r 4) :
    ∃ r', S.key r' = S.key r ∧ S.ord (S.tgt r) ≤ S.ord (S.tgt r') ∧ whole S s r' ∧ (r' = r ∨ s.kf r' = true) := by
  obtain ⟨n, hn⟩ := I.bd
  have main : ∀ m r, S.prot (S.key r) = true → s.kf r = true → n - S.ord (S.tgt r) ≤ m →
      ∃ r', S.key r' = S.key r ∧ S.ord (S.tgt r) ≤ S.ord (S.tgt r') ∧ whole S s r' ∧ s.kf r' = true := by
    intro m
    induction m with
    | zero =>
      intro r hp hk hm
      rcases whole_or_higher I r (I.k1 r hp hk) with h | ⟨r', h1, _, h3⟩
      · exact ⟨r, rfl, Nat.le_refl _, h, hk⟩
      · have := hn r' h1; have := hn r hk; omega
    | succ m ih =>
      intro r hp hk hm
      rcases whole_or_higher I r (I.k1 r hp hk) with h | ⟨r', h1, h2, h3⟩
      · exact ⟨r, rfl, Nat.le_refl _, h, hk⟩
      · have := hn r' h1
        obtain ⟨r'', a1, a2, a3, a4⟩ := ih r' (by rw [h2]; exact hp) h1 (by omega)
        exact ⟨r'', by rw [a1, h2], by omega, a3, a4⟩
  rcases whole_or_higher I r ha with h | ⟨r', h1, h2, h3⟩
  · exact ⟨r, rfl, Nat.le_refl _, h, Or.inl rfl⟩
  · obtain ⟨r'', a1, a2, a3, a4⟩ := main _ r' (by rw [h2]; exact hp) h1 (Nat.le_refl _)
    exact ⟨r'', by rw [a1, h2], by omega, a3, Or.inr a4⟩

/-- specs/moulin-majority.md, section 11: "Without the mark, rule 3 can erase the last whole sharing." With it: once a sharing of a protected key
has a key file, or one party marked or reported it, a whole sharing of the same key stands at that order or
above, in every later state: it is this sharing or one with a key file, its committee is fit, and each party
without captured secrets stored it. Files that the adversary forges under keys of its own may occur.
Reading: an old party's approval names the sharing on its disk. Left out: that the stored values are shares of the key (engine and Agree). -/
theorem whole_stands (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) (r : R)
    (hp : S.prot (S.key r) = true) (he : s.kf r = true ∨ ∃ x, 5 ≤ s.npc x r) :
    ∃ r', S.key r' = S.key r ∧ S.ord (S.tgt r) ≤ S.ord (S.tgt r') ∧ stands S s r' ∧ (r' = r ∨ s.kf r' = true) := by
  have I := inv_reach W P h
  have ha : allNew S s r 4 ∧ S.fit (S.tgt r) = true := by
    rcases he with h | ⟨x, h⟩
    · exact ⟨I.k1 r hp h, I.k2 r hp h⟩
    · exact ⟨I.m2 x r h, I.f4 x r hp (by omega)⟩
  obtain ⟨r', a, b, c, d⟩ := whole_above I r hp ha.1
  have hp' : S.prot (S.key r') = true := by rw [a]; exact hp
  refine ⟨r', a, b, ⟨c, ?_⟩, d⟩
  rcases d with e | e
  · rw [e]; exact ⟨ha.2, ha.1⟩
  · exact ⟨I.k2 r' hp' e, I.k1 r' hp' e⟩

theorem erase_needs_newer (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) {a : Act H D K R}
    (g : guard S o s a) (x : H) (c : D) (r : R) (hp : S.prot (S.key r) = true)
    (h0 : s.share x c = some r)
    (h1 : (eff S o s a).share x c ≠ some r) :
    a = .lose x c ∨ ((∃ q, a = .ret3 x c q) ∧ ∃ r', S.key r' = S.key r ∧ S.ord c < S.ord (S.tgt r') ∧
      (eff S o s a).kf r' = true ∧ stands S (eff S o s a) r') := by
  have I := inv_reach W P h
  have I' := inv_step W P I g
  have key : a = .lose x c ∨ ((∃ q, a = .ret3 x c q) ∧ ∃ q, S.key q = S.key r ∧ S.ord c < S.ord (S.tgt q) ∧ (eff S o s a).kf q = true) := by
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
    have r0 := I.r0
    have fl := I.fl
    have sh1 := I.sh1
    have u2 := I.u2
    have r1 := W.rule1
    clear I I' h W
    cases a
    case ret3 h' c' q =>
      have : x = h' ∧ c = c' := by simp only [eff, up2, eraseShare, p4, Bool.false_eq_true, if_false] at h1; grind
      obtain ⟨rfl, rfl⟩ := this
      refine Or.inr ⟨⟨q, rfl⟩, ?_⟩
      simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, otherKey] at *; grind
    case lose h' c' =>
      have : x = h' ∧ c = c' := by simp only [eff, up2] at h1; grind
      obtain ⟨rfl, rfl⟩ := this
      exact Or.inl rfl
    all_goals (exfalso; simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, otherKey] at * <;> grind)
  rcases key with hl | ⟨ha, q, h1, h2, h3⟩
  · exact Or.inl hl
  · obtain ⟨r', a1, a2, a3, a4⟩ := whole_stands W P (Reach.step s a h g) q (by rw [h1]; exact hp) (Or.inl h3)
    refine Or.inr ⟨ha, r', by rw [a1, h1], by omega, ?_, a3⟩
    rcases a4 with e | e
    · rw [e]; exact h3
    · exact e

theorem whole_has_holders {s : St H D K R} (r : R) (n : Nat) (hw : whole S s r)
    (hc : (S.mem (S.tgt r)).countP (fun x => s.cnt x (S.tgt r) || s.lost x r || s.dmg x (S.tgt r)) + n ≤ (S.mem (S.tgt r)).length) :
    n ≤ (S.mem (S.tgt r)).countP
      (fun x => !s.adv x (S.tgt r) && decide (s.share x (S.tgt r) = some r) && !s.dmg x (S.tgt r)) := by
  have h1 := List.length_eq_countP_add_countP (fun x => s.cnt x (S.tgt r) || s.lost x r || s.dmg x (S.tgt r)) (l := S.mem (S.tgt r))
  have h2 : (S.mem (S.tgt r)).countP (fun x => ¬ ((s.cnt x (S.tgt r) || s.lost x r || s.dmg x (S.tgt r)) = true)) ≤
      (S.mem (S.tgt r)).countP (fun x => !s.adv x (S.tgt r) && decide (s.share x (S.tgt r) = some r) && !s.dmg x (S.tgt r)) := by
    apply List.countP_mono_left
    intro x hx hp
    have := hw x hx
    grind
  omega

#print axioms captured_counted
#print axioms captured_le_f
#print axioms stored_means
#print axioms keyfile_all_stored
#print axioms whole_stands
#print axioms erase_needs_newer
#print axioms whole_has_holders
end Lc
