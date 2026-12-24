import Moulin.JStepC
/-! The relation after a call on a process. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {E : Env} {Ω : Pt → Big} {t t' : RWorld K} {b b' : BK} {W : Num → Com} {Rep : Option SP → Lang.Store → Prop}
  {w w' : World Lang.Store} {s s' : Shadow} {gs : List (Option SP)} {fs : List (Id × File)} {u u' : Lim}

theorem st_countP_zip_set {α β : Type} (p : α × β → Bool) (a' : α) : ∀ (l : List α) (m : List β) (n : Nat) {a : α} {g : β}, l[n]? = some a →
    m[n]? = some g → ((l.set n a').zip m).countP p + (if p (a, g) then 1 else 0) = (l.zip m).countP p + if p (a', g) then 1 else 0
  | _ :: _, _ :: _, 0, _, _, h, h' => by
    cases h; cases h'; simp only [List.set_cons_zero, List.zip_cons_cons, List.countP_cons]; omega
  | _ :: l, _ :: m, n + 1, _, _, h, h' => by
    have := st_countP_zip_set p a' l m n h h'
    simp only [List.set_cons_succ, List.zip_cons_cons, List.countP_cons]; omega
  | [], _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, h => by cases h
theorem st_countP_zip_le {α β : Type} {p : α × β → Bool} {q : α → Bool} : ∀ (l : List α) (m : List β),
    (∀ (i : Nat) a g, l[i]? = some a → m[i]? = some g → p (a, g) → q a) → (l.zip m).countP p ≤ l.countP q
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, g :: m, h => by
    have := st_countP_zip_le l m fun i => h (i + 1)
    have := h 0 a g rfl rfl
    simp only [List.zip_cons_cons, List.countP_cons]
    split <;> split <;> simp_all <;> omega
theorem st_countP_zip_lt {α β : Type} {p : α × β → Bool} {q : α → Bool} : ∀ (l : List α) (m : List β) (n : Nat) {a : α} {g : β},
    (∀ (i : Nat) a g, l[i]? = some a → m[i]? = some g → p (a, g) → q a) → l[n]? = some a → m[n]? = some g → q a → ¬ p (a, g) →
    (l.zip m).countP p < l.countP q
  | _ :: l, _ :: m, 0, _, _, k, h, h', c, c' => by
    cases h; cases h'
    have := st_countP_zip_le l m fun i => k (i + 1)
    simp only [List.zip_cons_cons, List.countP_cons, if_pos c, if_neg c']; omega
  | a :: l, g :: m, n + 1, _, _, k, h, h', c, c' => by
    have := st_countP_zip_lt l m n (fun i => k (i + 1)) h h' c c'
    have := k 0 a g rfl rfl
    simp only [List.zip_cons_cons, List.countP_cons]
    split <;> split <;> simp_all <;> omega
  | [], _, _, _, _, _, h, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by cases h
theorem st_get_getD {α : Type} {l : List (Option α)} {n : Nat} (h : n < l.length) : l[n]? = some (l.getD n none) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem st_getD_set {α : Type} {l : List (Option α)} {n : Nat} (h : n < l.length) (a : Option α) (m : Nat) :
    (l.set n a).getD m none = if m = n then a else l.getD m none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases c : m = n
  · subst c; simp [h]
  · rw [if_neg fun z => c z.symm, if_neg c]
/-- A key generation before its commit point leaves room under the cap. -/
theorem Rel.room (h : Rel U E W Ω Rep w s t b gs fs u) {n : Nat} {Q : Proc Lang.Store} {P : SP} (hQ : w.procs[n]? = some Q)
    (hP : gs.getD n none = some P) (k : P.hd.kind = .keygen) (c : (after U (opsOf Ω E) P Q.calls).cs = none) : t.kgs.length < u.g := by
  have kind : ∀ i Q P, w.procs[i]? = some Q → gs.getD i none = some P → P.hd.kind = .keygen → Q.task.e = .keygen := fun i Q P a a' a'' => by
    have z := (h.procs i Q a).2
    rw [a'] at z
    obtain ⟨_, -, z⟩ := z
    exact z.started.kind.1.1 a''
  refine Nat.lt_of_le_of_lt h.counts.2.2.2.2.2.1 (Nat.lt_of_lt_of_le (st_countP_zip_lt _ _ n (fun i Q g a a' z => ?_) hQ
    (hP ▸ st_get_getD (h.size.1 ▸ st_lt_of_get hQ)) (decide_eq_true (kind n Q P hQ hP k)) (by simp [c])) h.counts.2.2.2.2.2.2)
  obtain ⟨P, rfl, z⟩ := (Option.any_eq_true ..).1 z
  exact decide_eq_true (kind i Q P a (by rw [List.getD_eq_getElem?_getD, a']; rfl) (of_decide_eq_true z).1)

theorem Rel.set (hW : ∀ d, (W d).Fit) (h : Rel U E W Ω Rep w s t b gs fs u) {n : Nat} {Q : Proc Lang.Store} (hQ : w.procs[n]? = some Q)
    {c : Call} {sd : List Call} {st : Lang.Store} {x : Option (Nat × Face)} {fo : Option File}
    (hw : w'.ek = w.ek ∧ w'.secret = w.secret ∧
      w'.files = fo.toList.map (fun x => (Q.who, filePub W (party Q.who) x, fileSec W (party Q.who) x)) ++ w.files ∧
      w'.procs = w.procs.set n { Q with calls := Q.calls ++ [c], said := sd, store := st } ∧ w.begun ⊆ w'.begun ∧ w'.flag = false)
    (hs : s'.w.ek = s.w.ek ∧ s'.w.secret = s.w.secret ∧
      s'.w.files = fo.toList.map (fun x => (Q.who, filePub W (party Q.who) x, List.replicate 25280 0)) ++ s.w.files ∧
      s'.w.procs = s.w.procs.set n (blankP { Q with calls := Q.calls ++ [c], said := sd, store := st }) ∧ s'.ix = s.ix.set n x ∧ s'.cnt = s.cnt ∧
      s.keys ⊆ s'.keys)
    (hx : x.map (·.1) = (s.ix.getD n none).map (·.1))
    (ht : t'.procs.length = t.procs.length ∧ (∀ j, (∀ y, s.ix.getD n none = some y → j ≠ y.1) → t'.procs[j]? = t.procs[j]?) ∧
      t'.eks = t.eks ∧ t.appr ⊆ t'.appr ∧ ∀ hd p k, .wrote hd p k ∈ t.log → .wrote hd p k ∈ t'.log)
    (hd : match fo with
      | none => t'.disk = t.disk
      | some x => FileOk W (party Q.who) x ∧ ∃ d, t'.disk = E2E.upd t.disk (party Q.who) (d :: t.disk (party Q.who)) ∧ DiskBox U b' (party Q.who) d x)
    (e : Grows b b') (good : Good Ω b')
    (new : match gs.getD n none with
      | none => x = none ∧ Rep none st ∧ st.1.head? ≠ some 5
      | some P => ∃ y, x = some y ∧ Linked U E W Ω Rep w' s'.keys t' b' { Q with calls := Q.calls ++ [c], said := sd, store := st } P y)
    (keys : ∀ k ∈ s'.keys, RBorn t' k)
    (log : ∀ v ∈ t'.log, (∀ p a, v ≠ .approved p a) → v ∈ t.log ∨ ∃ P, gs.getD n none = some P ∧ v ∈ logged U (opsOf Ω E) P (Q.calls ++ [c]))
    (cs : t'.rids.length ≤ t.rids.length + 1 ∧ t'.blocks ≤ t.blocks + 8 ∧ t'.kgs.length ≤ past U E Ω w' gs ∧ u.n + 1 ≤ u'.n ∧ u.le u') :
    Rel U E W Ω Rep w' s' t' b' gs (fo.toList.map (Q.who, ·) ++ fs) u' := by
  obtain ⟨w0, w0', w1, w2, w3, w4⟩ := hw
  obtain ⟨s0, s0', s1, s2, s3, s4, s5⟩ := hs
  obtain ⟨t1, t2, t0, t4, t3⟩ := ht
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.counts
  obtain ⟨z1, z2, z3⟩ := h.size
  have nl := st_lt_of_get hQ
  have hon := (h.procs n Q hQ).1
  have fo' : ∀ y ∈ fo.toList, FileOk W (party Q.who) y := fun y hy => by
    cases fo with
    | none => cases hy
    | some z => cases List.mem_singleton.1 hy; exact hd.1
  have ix : ∀ m y, s'.ix.getD m none = some y → ∃ y', s.ix.getD m none = some y' ∧ y'.1 = y.1 := fun m y a => by
    rw [s3, st_getD_set (z2 ▸ nl)] at a
    split at a
    · next z => subst z; rw [a] at hx; exact Option.map_eq_some_iff.1 hx.symm
    · exact ⟨y, a, rfl⟩
  refine ⟨⟨by rw [s0, w0]; exact h.shadow.1, by rw [s0', w0']; exact h.shadow.2.1, ?_, by rw [s2, w2, List.map_set, h.shadow.2.2.2]⟩, w4, good,
    by rw [w0, w0', e.keys]; exact h.made, by rw [w0, t0]; exact h.claimed, ⟨by rw [w1, h.files.1, List.map_append, List.map_map]; rfl, fun y hy => ?_⟩,
    fun p hp => ?_, by rw [w2, s3, t1, s4, List.length_set, List.length_set]; exact h.size, fun m P hP => ?_, fun m m' y y' a a' q => ?_, keys,
    fun v hv a a' => ?_, ?_⟩
  · rw [s1, w1, List.map_append, h.shadow.2.2.1, List.map_map]
    exact congrArg (· ++ _) (List.map_congr_left fun y hy => by simp only [Function.comp, blankF, st_length_fileSec (fo' y hy)])
  · rcases List.mem_append.1 hy with a | a
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 a; exact ⟨hon, fo' z hz⟩
    · exact h.files.2 y a
  · have old := h.disk p hp
    cases fo with
    | none => exact ⟨hd ▸ old.1, fun y hy => (old.2 y (hd ▸ hy)).stay e.ext⟩
    | some z =>
      obtain ⟨-, d, d1, d2⟩ := hd
      simp only [Option.toList, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.filter_cons, d1]
      by_cases q : Q.who = p
      · subst q
        simp only [decide_true, if_true, st_upd_eq, List.length_cons, List.zip_cons_cons, List.mem_cons]
        exact ⟨by rw [old.1], fun y hy => hy.elim (fun a => a ▸ d2) fun a => (old.2 y a).stay e.ext⟩
      · rw [if_neg (by simpa using q), st_upd_ne _ _ fun a => q (st_party_inj hW hp.1 hon.1 a).symm]
        exact ⟨old.1, fun y hy => (old.2 y hy).stay e.ext⟩
  · rw [w2, List.getElem?_set] at hP
    rw [s3, st_getD_set (z2 ▸ nl)]
    by_cases q : n = m
    · subst q
      rw [if_pos rfl, if_pos nl] at hP; cases hP
      rw [if_pos rfl]; exact ⟨hon, new⟩
    · rw [if_neg q] at hP
      rw [if_neg fun z => q z.symm]
      have k := h.procs m P hP
      refine ⟨k.1, ?_⟩
      have k2 := k.2
      split at k2
      · exact k2
      · obtain ⟨y, k3, k4⟩ := k2
        exact ⟨y, k3, k4.stay e.ext (t2 _ fun y' a z => q (h.inj n m y' y a k3 z.symm)) t4 t3 s5 w3⟩
  · obtain ⟨y₁, a1, a2⟩ := ix m y a
    obtain ⟨y₂, a3, a4⟩ := ix m' y' a'
    exact h.inj m m' y₁ y₂ a1 a3 (a2.trans (q.trans a4.symm))
  · have at' : w'.procs[n]? = some { Q with calls := Q.calls ++ [c], said := sd, store := st } := by rw [w2, List.getElem?_set_self nl]
    rcases log v hv a with z | ⟨P, z1, z2⟩
    · obtain ⟨m, P, P', k1, k2, k3⟩ := h.log v z a a'
      by_cases q : n = m
      · subst q; cases hQ.symm.trans k1
        exact ⟨n, _, P', at', k2, by rw [logged_append]; exact List.mem_append_left _ k3⟩
      · exact ⟨m, P, P', by rw [w2, List.getElem?_set_ne q]; exact k1, k2, k3⟩
    · exact ⟨n, _, P, at', z1, z2⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := cs
    refine ⟨by omega, by omega, by omega, by rw [e.keys]; exact Nat.le_trans c4 a5.2.1, fun p => by rw [e.cnt]; exact Nat.le_trans (c5 p) a5.2.2.1,
      a3, Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans c7 a5.2.2.2)⟩
    rw [w2, List.countP_set nl, show w.procs[n] = Q from (List.getElem?_eq_some_iff.1 hQ).2]
    have := List.countP_pos_iff (p := fun x : Proc Lang.Store => decide (x.task.e = .keygen)) (l := w.procs)
    by_cases q : Q.task.e = .keygen
    · have := this.2 ⟨Q, List.mem_of_getElem? hQ, decide_eq_true q⟩
      simp only [q, decide_true, if_true]; omega
    · simp [q]
end Threshold.Moulin
