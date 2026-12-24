import Moulin.TPass
import Moulin.JBorne
/-! The time of the reduction and the clock of the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section

structure Sync (W : Num → Com) (s : Shadow) (T : Time) (c : CSt) : Prop where
  now : c.now = T.now ∧ T.now < 2 ^ 64
  len : T.procs.length = s.w.procs.length ∧ s.ix.length = s.w.procs.length ∧ c.procs.length = s.cnt
  procs : ∀ h j, s.ix.getD h none = some j → ∃ P x X, s.w.procs[h]? = some P ∧ T.procs[h]? = some x ∧ c.procs[j.1]? = some X ∧
    X.p = party P.who ∧ X.born = x.1 ∧ (X.second = true → x.2 = true) ∧ Honest W P.who
  draws : ∀ d ∈ c.draws, ∃ P ∈ s.w.procs, Honest W P.who ∧ party P.who = d.1 ∧ Octs 72 P.task.coins ∧
    num (P.task.coins.drop 64) = d.2.2.2.1 ∧ yAt P.task.coins 0 = d.2.2.2.2
  acts : ∀ a ∈ c.acts, ∃ p, Honest W p ∧ a.1 = party p ∧ (p, a.2) ∈ T.acts

variable {W : Num → Com} {C : Clock} {s s' : Shadow} {T : Time} {c c' : CSt}
theorem Sync.same (h : Sync W s T c) (e1 : s'.w.procs = s.w.procs) (e2 : s'.ix = s.ix) (e3 : s'.cnt = s.cnt) : Sync W s' T c :=
  ⟨h.now, e1 ▸ e2 ▸ e3 ▸ h.len, e1 ▸ e2 ▸ h.procs, e1 ▸ h.draws, h.acts⟩
theorem getD_snoc {α : Type} {l : List (Option α)} {x : Option α} {h : Nat} {j : α} (e : (l ++ [x]).getD h none = some j) :
    (h < l.length ∧ l.getD h none = some j) ∨ (h = l.length ∧ x = some j) := by
  rw [List.getD_eq_getElem?_getD] at e
  rcases Nat.lt_trichotomy h l.length with a | a | a
  · rw [List.getElem?_append_left a] at e; exact .inl ⟨a, by rw [List.getD_eq_getElem?_getD]; exact e⟩
  · subst a; rw [List.getElem?_concat_length] at e; exact .inr ⟨rfl, e⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
theorem snoc_old {α : Type} {l : List α} {x y : α} {h : Nat} (e : l[h]? = some y) : (l ++ [x])[h]? = some y := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
/-- A further process P, with the time x; the model has it (as X) or not. -/
theorem Sync.push (h : Sync W s T c) {T' : Time} {P x} {k : Option Face} {X : CProc} (e1 : s'.w.procs = s.w.procs ++ [P])
    (e2 : s'.ix = s.ix ++ [k.map (s.cnt, ·)]) (e3 : s'.cnt = s.cnt + k.toList.length) (t1 : T'.now = T.now) (t2 : T'.procs = T.procs ++ [x])
    (t3 : T.acts ⊆ T'.acts) (c1 : c'.now = c.now) (c2 : c'.procs = c.procs ++ k.toList.map fun _ => X)
    (c3 : ∀ d ∈ c'.draws, d ∈ c.draws ∨ (Honest W P.who ∧ party P.who = d.1 ∧ Octs 72 P.task.coins ∧
      num (P.task.coins.drop 64) = d.2.2.2.1 ∧ yAt P.task.coins 0 = d.2.2.2.2))
    (c4 : ∀ a ∈ c'.acts, a ∈ c.acts ∨ (Honest W P.who ∧ a.1 = party P.who ∧ (P.who, a.2) ∈ T'.acts))
    (hX : k.isSome → X.p = party P.who ∧ X.born = x.1 ∧ (X.second = true → x.2 = true) ∧ Honest W P.who) : Sync W s' T' c' where
  now := ⟨c1.trans (h.now.1.trans t1.symm), t1 ▸ h.now.2⟩
  len := by
    have := h.len
    rw [e1, e2, e3, t2, c2]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega
  procs := fun n j e => by
    rw [e2] at e; rw [e1, t2, c2]
    rcases getD_snoc e with ⟨-, a⟩ | ⟨a, b⟩
    · obtain ⟨P, x, X, a1, a2, a3, a4⟩ := h.procs n j a
      exact ⟨P, x, X, snoc_old a1, snoc_old a2, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a3).1]; exact a3, a4⟩
    · cases k with
      | none => cases b
      | some f =>
        cases b
        refine ⟨P, x, X, ?_, ?_, ?_, hX rfl⟩
        · rw [a, h.len.2.1]; exact List.getElem?_concat_length
        · rw [a, h.len.2.1, ← h.len.1]; exact List.getElem?_concat_length
        · show (c.procs ++ [X])[s.cnt]? = _
          rw [← h.len.2.2]; exact List.getElem?_concat_length
  draws := fun d m => by
    rw [e1]
    rcases c3 d m with a | a
    · obtain ⟨P, b, z⟩ := h.draws d a; exact ⟨P, List.mem_append_left _ b, z⟩
    · exact ⟨P, List.mem_append_right _ List.mem_cons_self, a⟩
  acts := fun a m => (c4 a m).elim (fun b => let ⟨p, b1, b2, b3⟩ := h.acts a b; ⟨p, b1, b2, t3 b3⟩) fun b => ⟨_, b⟩
/-- A call on process n. -/
theorem Sync.put (h : Sync W s T c) {T' : Time} {n P P'} {f : Nat × Face → Face} (hP : s.w.procs[n]? = some P)
    (e1 : s'.w.procs = s.w.procs.set n P') (w1 : P'.who = P.who) (w2 : P'.task = P.task) (e2 : s'.ix = s.ix.set n ((s.ix.getD n none).map fun j => (j.1, f j)))
    (e3 : s'.cnt = s.cnt) (t1 : T'.now = T.now) (t2 : T'.procs = T.procs) (t3 : T.acts ⊆ T'.acts) (c1 : c'.now = c.now)
    (c2 : c'.procs = c.procs) (c3 : c'.draws = c.draws)
    (c4 : ∀ a ∈ c'.acts, a ∈ c.acts ∨ (Honest W P.who ∧ a.1 = party P.who ∧ (P.who, a.2) ∈ T'.acts)) : Sync W s' T' c' where
  now := ⟨c1.trans (h.now.1.trans t1.symm), t1 ▸ h.now.2⟩
  len := by rw [e1, e2, e3, t2, c2, List.length_set, List.length_set]; exact h.len
  procs := fun m j e => by
    have lt := (List.getElem?_eq_some_iff.1 hP).1
    rw [e2, List.getD_eq_getElem?_getD] at e; rw [e1, t2, c2]
    by_cases z : n = m
    · subst z
      rw [List.getElem?_set_self (h.len.2.1 ▸ lt), Option.getD_some] at e
      obtain ⟨i, a, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨Q, x, X, a1, a2, a3, a4⟩ := h.procs n i a
      cases hP.symm.trans a1
      exact ⟨P', x, X, List.getElem?_set_self lt, a2, a3, w1 ▸ a4⟩
    · rw [List.getElem?_set_ne z, ← List.getD_eq_getElem?_getD] at e
      rw [List.getElem?_set_ne z]; exact h.procs m j e
  draws := fun d m => by
    obtain ⟨Q, b, z⟩ := h.draws d (c3 ▸ m)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem b
    rw [e1]
    by_cases y : n = i
    · subst y; cases hP.symm.trans hi
      exact ⟨P', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1), w1 ▸ w2 ▸ z⟩
    · exact ⟨Q, List.mem_of_getElem? ((List.getElem?_set_ne y).trans hi), z⟩
  acts := fun a m => (c4 a m).elim (fun b => let ⟨p, b1, b2, b3⟩ := h.acts a b; ⟨p, b1, b2, t3 b3⟩) fun b => ⟨_, b⟩

/-- Commands toward process j or none. -/
def Toward (j : Nat) (q : RCmd K) : Prop :=
  (q.target = none ∨ q.target = some j) ∧ (∀ p hd nm per sd, q ≠ .task p hd nm per sd) ∧ ∀ h, q ≠ .copy h
theorem cmds_toward (U : Setup) (f : Face) (p : Party) (h : Nat) (e : Entry) (inp msg : Bytes) : ∀ q ∈ cmds U f p h e inp msg, Toward h q := by
  unfold cmds
  dsimp only
  repeat' split
  all_goals simp [Toward, RCmd.target]
def Took (X : CProc) (c c' : CSt) : Prop :=
  c'.now = c.now ∧ c'.procs = c.procs ∧ c'.draws = c.draws ∧ ∀ a ∈ c'.acts, a ∈ c.acts ∨ (X.second = true ∧ a = (X.p, c.now))
theorem toward_obs {D : RO.Clock} {j X q} (h : Toward j q) (hX : c.procs[j]? = some X) (hl : c.now < X.born + D.life) :
    Timely D c q ∧ ∀ a, Took X c (obs D c q a) := by
  have t : Took X c (c.took j X) := ⟨rfl, rfl, rfl, fun a m => by
    simp only [CSt.took] at m; split at m
    · next z => exact (List.mem_cons.1 m).elim (fun e => .inr ⟨z, e⟩) .inl
    · exact .inl m⟩
  refine ⟨⟨fun _ _ _ _ _ e => absurd e (h.2.1 _ _ _ _ _), fun n e => ?_⟩, fun a => ?_⟩
  · rcases h.1 with z | z <;> rw [z] at e <;> cases e
    exact ⟨X, hX, hl⟩
  · have e : obs D c q a = match q.target with
        | some n => match c.procs[n]? with | some X => c.took n X | none => c
        | none => c := by
      cases q <;> first | rfl | exact absurd rfl (h.2.1 _ _ _ _ _) | exact absurd rfl (h.2.2 _)
    rw [e]
    rcases h.1 with z | z <;> simp only [z]
    · exact ⟨rfl, rfl, rfl, fun _ => .inl⟩
    · simp only [hX]; exact t
theorem thru_toward {D : RO.Clock} {j X} : ∀ (l : List (RCmd K)) {c : CSt}, (∀ q ∈ l, Toward j q) → c.procs[j]? = some X →
    c.now < X.born + D.life → Thru D (fun _ c' => Took X c c') (give l) c
  | [], _, _, _, _ => ⟨rfl, rfl, rfl, fun _ => .inl⟩
  | [q], _, h, hX, hl => toward_obs (h q List.mem_cons_self) hX hl
  | q :: y :: l, c, h, hX, hl => by
    have a := toward_obs (h q List.mem_cons_self) hX hl
    refine ⟨a.1, fun z => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := a.2 z
    refine Thru.mono (fun _ c' k => ?_) (thru_toward (y :: l) (fun q m => h q (List.mem_cons_of_mem _ m)) (b2 ▸ hX) (b1 ▸ hl))
    exact ⟨k.1.trans b1, k.2.1.trans b2, k.2.2.1.trans b3, fun v m => (k.2.2.2 v m).elim (b4 v) fun e => .inr (b1 ▸ e)⟩
theorem stamp_num {now : Nat} {seed : Octets} (h : now < 2 ^ 64) (l : (stamp C now seed).nat.length = 72) :
    num ((stamp C now seed).nat.drop 64) = now / C.per := by
  have e : seed.length = 64 := by simp [stamp, Octets.nat] at l; omega
  have b : now / C.per < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  simp only [stamp, Octets.nat, List.map_append]
  rw [List.drop_left' (by simp [e])]
  generalize now / C.per = x at b
  simp [List.range_succ, num]
  omega
theorem coins_eq {a b : Bytes} (ha : Octs 72 a) (hb : Octs 72 b) (h1 : num (a.drop 64) = num (b.drop 64)) (h2 : yAt a 0 = yAt b 0) : a = b := by
  rw [← List.take_append_drop 64 a, ← List.take_append_drop 64 b, ← bytes_yAt ha.2 (by rw [ha.1]; decide),
    ← bytes_yAt hb.2 (by rw [hb.1]; decide), h2, num_inj (fun y m => ha.2 y (List.mem_of_mem_drop m)) (fun y m => hb.2 y (List.mem_of_mem_drop m))
      (by simp only [List.length_drop, ha.1, hb.1]) h1]

theorem calm_window (hW : ∀ d, (W d).Fit) (h : Sync W s T c) (k : Calm W C T) (d : Nat) : Dated.holds .act C.model ((setup W hW).com d) d c := by
  intro u
  have n : ((((setup W hW).com d).parties.filter fun i => ((setup W hW).com d).cor i ∨
      ∃ v, u ≤ v ∧ v < u + max C.model.per C.model.life ∧ ((d, i), v) ∈ c.acts).map Fin.val).Nodup :=
    List.Pairwise.map _ (fun _ _ k e => k (Fin.ext e)) (((List.nodup_finRange 128).filter _).filter _)
  have := n.length_le_of_subset (l₂ := (List.range (comAt W d).N).filter fun i =>
      i ∈ (comAt W d).bad ∨ ∃ v, u ≤ v ∧ v < u + max C.per C.life ∧ ((Fin.ofNat _ d, i), v) ∈ T.acts) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b⟩ := List.mem_filter.1 hi
    refine List.mem_filter.2 ⟨List.mem_range.2 (of_decide_eq_true (List.mem_filter.1 a).2), decide_eq_true ?_⟩
    rcases of_decide_eq_true b with z | ⟨v, z1, z2, z3⟩
    · exact .inl (of_decide_eq_true z)
    · obtain ⟨p, p1, p2, p3⟩ := h.acts _ z3
      obtain ⟨e1, e2⟩ := Prod.mk.inj p2
      refine .inr ⟨v, z1, z2, ?_⟩
      rw [e1, e2, Fin.ofNat_val_eq_self]
      exact (st_party_val hW p1.1).symm ▸ p3
  rw [List.length_map] at this
  exact Nat.lt_succ_of_le (Nat.le_trans this (k (Fin.ofNat _ d) u))
end
end Threshold.Moulin
