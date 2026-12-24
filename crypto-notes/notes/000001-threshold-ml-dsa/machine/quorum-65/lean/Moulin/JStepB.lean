import Moulin.JStepA
/-! The relation after a step that adds no process, and after one that adds a process. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {E : Env} {Ω : Pt → Big} {t t' : RWorld K} {b b' : BK} {W : Num → Com} {Rep : Option SP → Lang.Store → Prop}
  {w w' : World Lang.Store} {s s' : Shadow} {gs : List (Option SP)} {fs : List (Id × File)} {u u' : Lim}

theorem st_getD_snoc {α : Type} (l : List (Option α)) (a : Option α) (h : Nat) :
    (l ++ [a]).getD h none = if h = l.length then a else l.getD h none := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy h l.length with c | c | c
  · rw [List.getElem?_append_left c, if_neg (by omega)]
  · subst c; simp
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem st_get_snoc {α : Type} {l : List α} {a x : α} {h : Nat} (e : (l ++ [a])[h]? = some x) :
    (h < l.length ∧ l[h]? = some x) ∨ (h = l.length ∧ x = a) := by
  rcases Nat.lt_trichotomy h l.length with c | c | c
  · exact .inl ⟨c, by rwa [List.getElem?_append_left c] at e⟩
  · subst c; exact .inr ⟨rfl, by simpa using e.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
theorem st_lt_of_get {α : Type} {l : List α} {x : α} {h : Nat} (e : l[h]? = some x) : h < l.length := (List.getElem?_eq_some_iff.1 e).1
theorem Rel.ix_lt (h : Rel U E W Ω Rep w s t b gs fs u) {n : Nat} {x : Nat × Face} (e : s.ix.getD n none = some x) :
    x.1 < t.procs.length := by
  have c : n < w.procs.length := by
    refine Nat.lt_of_not_le fun c => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.size.2.1]; exact c)] at e; cases e
  have k := (h.procs n _ (List.getElem?_eq_getElem c)).2
  split at k
  · rw [k.1] at e; cases e
  · obtain ⟨y, k1, k2⟩ := k
    obtain ⟨rp, k3, -⟩ := k2.box
    cases k1.symm.trans e; exact st_lt_of_get k3

theorem Rel.keep (h : Rel U E W Ω Rep w s t b gs fs u)
    (hw : w'.files = w.files ∧ w'.procs = w.procs ∧ w'.begun = w.begun ∧ w'.flag = false)
    (hs : s'.w.files = s.w.files ∧ s'.w.procs = s.w.procs ∧ s'.ix = s.ix ∧ s'.cnt = s.cnt ∧ s'.keys = s.keys)
    (sh : s'.w.ek = w'.ek ∧ ∀ p, s'.w.secret p = .replicate (w'.secret p).length 0)
    (ht : t'.procs = t.procs ∧ t'.disk = t.disk ∧ t'.log = t.log ∧ t'.appr = t.appr ∧ t'.rids = t.rids ∧ t'.blocks = t.blocks ∧ t'.kgs = t.kgs)
    (e : Ext b b') (g : Good Ω b')
    (made : ∀ p e, Honest W p → w'.ek p = some e → b'.2.keys (party p) = some (keysOf (Ω (.key (party p)))) ∧
      e = (keysOf (Ω (.key (party p)))).1 ∧ w'.secret p = secretOf (keysOf (Ω (.key (party p)))).2 (bytesOf (Ω (.hedge (party p))).y))
    (claimed : ∀ p, ¬ Honest W p → (∀ e, w'.ek p = some e → Octs 1184 e) ∧ (p.2 < (W p.1).N → t'.eks (party p) = (w'.ek p).filter Kem.checkKey))
    (c : u.n ≤ u'.n ∧ b'.2.nk ≤ u'.k ∧ (∀ p, b'.1.cnt p ≤ u'.r) ∧ u.g ≤ u'.g) : Rel U E W Ω Rep w' s' t' b' gs fs u' := by
  obtain ⟨w1, w2, w3, w4⟩ := hw
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.counts
  refine ⟨⟨sh.1, sh.2, by rw [s1, w1]; exact h.shadow.2.2.1, by rw [s2, w2]; exact h.shadow.2.2.2⟩, w4, g, made, claimed,
    w1 ▸ h.files, fun p hp => ⟨t2 ▸ (h.disk p hp).1, fun y hy => ((h.disk p hp).2 y (t2 ▸ hy)).stay e⟩, by rw [w2, s3, t1, s4]; exact h.size,
    fun n Q hQ => ?_, by rw [s3]; exact h.inj, fun k hk => ?_, by rw [t3, w2]; exact h.log,
    by rw [t1, t5, t6, t7, w2]; unfold past at c6 ⊢; rw [w2]; exact ⟨by omega, by omega, by omega, c.2.1, c.2.2.1, c6, by omega⟩⟩
  · have k := h.procs n Q (w2 ▸ hQ)
    refine ⟨k.1, ?_⟩
    have k2 := k.2
    rw [s3, s5]
    split at k2
    · exact k2
    · obtain ⟨x, k3, k4⟩ := k2
      exact ⟨x, k3, k4.stay e (by rw [t1]) (t4 ▸ fun _ a => a) (fun _ _ _ a => t3 ▸ a) (fun _ a => a) (w3 ▸ fun _ a => a)⟩
  · obtain ⟨hd, p, a, c⟩ := h.keys k (s5 ▸ hk)
    exact ⟨hd, p, t3 ▸ a, c⟩
/-- Nothing changes but the store, which grows. -/
theorem Rel.grows (h : Rel U E W Ω Rep w s t b gs fs u) (e : Grows b b') (g : Good Ω b') (c : u.le u') : Rel U E W Ω Rep w s t b' gs fs u' :=
  h.keep ⟨rfl, rfl, rfl, h.flag⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨h.shadow.1, h.shadow.2.1⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ e.ext g
    (fun p x a y => e.keys ▸ h.made p x a y) h.claimed
    ⟨c.1, e.keys ▸ Nat.le_trans h.counts.2.2.2.1 c.2.1, fun p => e.cnt ▸ Nat.le_trans (h.counts.2.2.2.2.1 p) c.2.2.1, c.2.2.2⟩
theorem Lim.le_add (u : Lim) (c : Cmd XQ) : u.le (u.add c) := ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩

theorem Rel.push (h : Rel U E W Ω Rep w s t b gs fs u) {Q : Proc Lang.Store} {g : Option SP} {x : Option (Nat × Face)} {l : List (RProc K)}
    (hw : w'.ek = w.ek ∧ w'.secret = w.secret ∧ w'.files = w.files ∧ w'.procs = w.procs ++ [Q] ∧ w.begun ⊆ w'.begun ∧ w'.flag = false)
    (hs : s'.w.ek = s.w.ek ∧ s'.w.secret = s.w.secret ∧ s'.w.files = s.w.files ∧ s'.w.procs = s.w.procs ++ [blankP Q] ∧
      s'.ix = s.ix ++ [x] ∧ s'.cnt = s.cnt + l.length ∧ s'.keys = s.keys)
    (ht : t'.procs = t.procs ++ l ∧ t'.eks = t.eks ∧ t'.disk = t.disk ∧ t'.log = t.log ∧ t'.appr = t.appr ∧ t'.rids = t.rids ∧
      t'.blocks = t.blocks ∧ t'.kgs = t.kgs)
    (e : Ext b b') (ek : b'.2 = b.2) (good : Good Ω b') (hon : Honest W Q.who) (at' : ∀ y, x = some y → y.1 = s.cnt)
    (new : match g with
      | none => x = none ∧ Rep none Q.store ∧ Q.store.1.head? ≠ some 5
      | some P => ∃ y, x = some y ∧ Linked U E W Ω Rep w' s.keys t' b' Q P y)
    (c : l.length ≤ 1 ∧ u.n + 1 ≤ u'.n ∧ u.k ≤ u'.k ∧ (∀ p, b'.1.cnt p ≤ u'.r) ∧ u.g + (if Q.task.e = .keygen then 1 else 0) ≤ u'.g) :
    Rel U E W Ω Rep w' s' t' b' (gs ++ [g]) fs u' := by
  obtain ⟨w0, w0', w1, w2, w3, w4⟩ := hw
  obtain ⟨s0, s0', s1, s2, s3, s4, s5⟩ := hs
  obtain ⟨t1, t0, t2, t3, t4, t5, t6, t7⟩ := ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.counts
  obtain ⟨z1, z2, z3⟩ := h.size
  refine ⟨⟨by rw [s0, w0]; exact h.shadow.1, by rw [s0', w0']; exact h.shadow.2.1, by rw [s1, w1]; exact h.shadow.2.2.1,
      by rw [s2, w2, List.map_append, h.shadow.2.2.2]; rfl⟩, w4, good, by rw [w0, w0', ek]; exact h.made, by rw [w0, t0]; exact h.claimed,
    w1 ▸ h.files, fun p hp => ⟨t2 ▸ (h.disk p hp).1, fun y hy => ((h.disk p hp).2 y (t2 ▸ hy)).stay e⟩,
    by rw [w2, s3, t1, s4]; simp only [List.length_append, List.length_singleton]; omega,
    fun n P hP => ?_, fun n n' y y' a a' q => ?_, fun k hk => ?_, fun v hv a a' => ?_, ?_⟩
  · rw [w2] at hP
    rw [s3, s5, st_getD_snoc, st_getD_snoc, z1, z2]
    rcases st_get_snoc hP with ⟨a, hP⟩ | ⟨a, rfl⟩
    · have k := h.procs n P hP
      refine ⟨k.1, ?_⟩
      have k2 := k.2
      rw [if_neg (by omega), if_neg (by omega)]
      split at k2
      · exact k2
      · obtain ⟨y, k3, k4⟩ := k2
        exact ⟨y, k3, k4.stay e (by rw [t1, List.getElem?_append_left (h.ix_lt k3)]) (t4 ▸ fun _ a => a) (fun _ _ _ a => t3 ▸ a)
          (fun _ a => a) w3⟩
    · rw [if_pos a, if_pos a]; exact ⟨hon, new⟩
  · rw [s3, st_getD_snoc] at a a'
    split at a <;> split at a'
    · omega
    · have := h.ix_lt a'; have := at' y a; omega
    · have := h.ix_lt a; have := at' y' a'; omega
    · exact h.inj n n' y y' a a' q
  · obtain ⟨hd, p, a, c⟩ := h.keys k (s5 ▸ hk)
    exact ⟨hd, p, t3 ▸ a, c⟩
  · obtain ⟨n, P, P', k1, k2, k3⟩ := h.log v (t3 ▸ hv) a a'
    have := st_lt_of_get k1
    exact ⟨n, P, P', by rw [w2, List.getElem?_append_left this]; exact k1, by rw [st_getD_snoc, if_neg (by omega)]; exact k2, k3⟩
  · rw [t1, t5, t6, t7, w2, ek, List.length_append, List.countP_append]
    unfold past at c6 ⊢
    rw [w2, List.zip_append z1.symm, List.countP_append]
    refine ⟨by omega, by omega, by omega, by omega, c.2.2.2.1, by omega, ?_⟩
    have := c.2.2.2.2
    by_cases k : Q.task.e = .keygen
    · rw [if_pos k] at this; have := List.countP_le_length (p := fun x : Proc Lang.Store => decide (x.task.e = .keygen)) (l := [Q])
      simp only [List.length_singleton] at this; omega
    · have : [Q].countP (fun x : Proc Lang.Store => decide (x.task.e = .keygen)) = 0 := by simp [k]
      omega
end Threshold.Moulin
