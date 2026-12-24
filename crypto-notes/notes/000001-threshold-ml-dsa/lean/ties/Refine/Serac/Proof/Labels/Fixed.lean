import Refine.Serac.Statement.Labels
noncomputable section
namespace Refine.Serac.Proof.Trails
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

theorem digest_len (s : String) (x : Bytes) : (digest s x).length = 64 := by simp [digest, Mldsa.read]
theorem d_len (t : Trail) : t.d.length = 64 := by cases t <;> exact digest_len ..
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  simpa only [number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg number e
theorem _root_.Refine.Serac.Collide.cons {l l' : List Query} (h : Collide l l') (x y : Query) : Collide (x :: l) (y :: l') :=
  let ⟨a, ha, b, hb, e⟩ := h
  ⟨a, .tail _ ha, b, .tail _ hb, e⟩
/-- Equal digests come from equal queries, or these collide. -/
theorem heads {x y : Query} (l l' : List Query) (e : digest x.1 x.2 = digest y.1 y.2) : x = y ∨ Collide (x :: l) (y :: l') :=
  (Classical.em (x = y)).imp_right fun n => ⟨x, .head _, y, .head _, n, e⟩

theorem fixed_holds : Fixed := by
  intro t
  induction t with
  | start a M =>
    intro t' h h' e
    cases t' with
    | start a' M' =>
      refine (heads (x := ("serac/view", _)) (y := ("serac/view", _)) _ _ e).elim (fun q => ?_) .inr
      obtain ⟨q1, q2⟩ := List.append_inj' (Prod.mk.inj q).2 (by simp [digest_len])
      obtain ⟨q0, q1⟩ := List.append_inj' q1 (by simp)
      refine (heads (x := ("serac/message", M)) (y := ("serac/message", M')) [] [] q2).imp (fun q => ?_) (·.cons ..)
      rw [(Prod.mk.inj q).2, Prod.ext q0 (le_inj (n := 1) h.2 h'.2 q1)]
    | reply | kit => exact .inr ((heads (x := ("serac/view", _)) (y := (_, _)) _ _ e).resolve_left (by simp))
  | reply t b ih =>
    intro t' h h' e
    cases t' with
    | reply t' b' =>
      refine (heads (x := ("serac/reply", _)) (y := ("serac/reply", _)) _ _ e).elim (fun q => ?_) .inr
      obtain ⟨q1, rfl⟩ := List.append_inj (Prod.mk.inj q).2 (by simp [d_len])
      exact (ih t' h h' q1).imp (congrArg (Trail.reply · b)) (·.cons ..)
    | start | kit => exact .inr ((heads (x := ("serac/reply", _)) (y := (_, _)) _ _ e).resolve_left (by simp))
  | kit t κ ih =>
    intro t' h h' e
    cases t' with
    | kit t' κ' =>
      refine (heads (x := ("serac/kit", _)) (y := ("serac/kit", _)) _ _ e).elim (fun q => ?_) .inr
      obtain ⟨q1, q2⟩ := List.append_inj' (Prod.mk.inj q).2 (by simp)
      obtain ⟨q0, q1⟩ := List.append_inj q1 (by simp [d_len])
      obtain rfl : κ = κ' := Prod.ext q1 (le_inj (n := 2) h.2.2 h'.2.2 q2)
      exact (ih t' h.1 h'.1 q0).imp (congrArg (Trail.kit · κ)) (·.cons ..)
    | start | reply => exact .inr ((heads (x := ("serac/kit", _)) (y := (_, _)) _ _ e).resolve_left (by simp))

/-- The step that a label names: 0 the top, 1 a stage, 2 the first step of a release, 3 Answer. -/
def rank (label : String) : ℕ :=
  if label = "serac/top" then 0 else if label ∈ ["serac/stage", "serac/mask", "serac/tag"] then 1
  else if label ∈ ["serac/answer-p", "serac/answer-k", "serac/answer-mask"] then 3 else 2
theorem ends_inj {j l l' : ℕ} (hj : j < 32) (h : l < 32) (h' : l' < 32) (_ : l ≠ j) (_ : l' ≠ j) {x y : Bytes}
    (e : x ++ (le 1 (min j l) ++ le 1 (max j l)) = y ++ (le 1 (min j l') ++ le 1 (max j l'))) : x = y ∧ l = l' := by
  obtain ⟨e0, e⟩ := List.append_inj' e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have := le_inj (n := 1) (by omega) (by omega) e1
  have := le_inj (n := 1) (by omega) (by omega) e2
  exact ⟨e0, by omega⟩
/-- What a stream reads: the step by its label, and the digest with the two ends. -/
theorem uses_form {sh : key.Share} {S d n s e l} {u : Query} (hn : n ≤ lastStep sh.group.profile) (h : u ∈ padsUsed sh S d n s e l) :
    let k := stages sh.group.profile
    rank u.1 = (if n = 0 then 0 else if n ≤ k then 1 else if n = k + 1 then 2 else 3) ∧ ∃ mid : Bytes,
      u.2 = bytes sh.group.kid.val ++ (if k + 1 < n then second d e else d) ++ mid ++ (le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l)) := by
  unfold padsUsed numbered plain at h
  unfold lastStep at hn
  dsimp only at h ⊢
  split at h
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨by simp [rank, *], _, by rw [if_neg (by omega)]⟩
  rw [if_neg ‹_›]
  split at h
  · rw [if_pos ‹_›, if_neg (by omega)]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨by simp [rank], _, rfl⟩
    split at h
    · cases h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨by simp [rank], _, rfl⟩
    split at h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
      exact ⟨by simp [rank], _, rfl⟩
    · cases h
  rw [if_neg ‹_›]
  split at h
  · rename_i c
    rw [c, if_neg nofun] at hn
    rw [if_pos (by omega), if_neg (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by simp [rank], _, rfl⟩
  split at h
  · rw [if_pos ‹_›, if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by simp [rank], [], by simp⟩
  · rw [if_neg ‹_›, if_pos (by omega)]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨by simp [rank], [], by simp⟩
theorem pads_nodup (sh : key.Share) (hj : sh.me.val < 32) (S d n s e l) : (padsUsed sh S d n s e l).Nodup := by
  have tags : (((listed S).insert sh.me.val).map fun i => (("serac/tag", bytes sh.group.kid.val ++ d ++ le 1 i ++
      (le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l))) : Query)).Nodup := by
    have small : ∀ x ∈ (listed S).insert sh.me.val, x < 256 ^ 1 := fun x m => by
      rcases List.mem_insert_iff.1 m with rfl | m
      · omega
      · have := List.mem_range.1 (List.mem_filter.1 m).1; omega
    refine .map_on (fun a ha b hb q => ?_) (.insert (List.nodup_range.filter _))
    exact le_inj (small a ha) (small b hb) (List.append_cancel_left (List.append_cancel_right (Prod.mk.inj q).2))
  unfold padsUsed numbered plain
  dsimp only
  simp only [List.append_assoc] at tags
  split_ifs <;> simp [tags]
theorem pads_label {sh : key.Share} {S d n s e l} {u : Query} (h : u ∈ padsUsed sh S d n s e l) : u.1 ≠ "serac/seal-tag" := by
  unfold padsUsed numbered plain at h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h <;> intro c <;> aesop
theorem tag_inj {sh : key.Share} {d d' : Bytes} {n n' a a' b b' : ℕ} (ha : a < 32) (ha' : a' < 32) (hb : b < 32) (hb' : b' < 32)
    (e : tagInput sh d n a b = tagInput sh d' n' a' b') : d = d' ∧ a = a' ∧ b = b' := by
  obtain ⟨e, e2⟩ := List.append_inj' (Prod.mk.inj e).2 (by simp)
  obtain ⟨e, e1⟩ := List.append_inj' e (by simp)
  obtain ⟨e, -⟩ := List.append_inj' e (by simp)
  exact ⟨List.append_cancel_left e, le_inj (n := 1) (by omega) (by omega) e1, le_inj (n := 1) (by omega) (by omega) e2⟩
/-- A stream is one of the two tags of a sealed step, or a stream of pads. -/
theorem uses_cases {sh : key.Share} {S d n s e l} {u : Query} (h : u ∈ uses sh S d n s e l) :
    n ≤ stages sh.group.profile ∧ (u = tagInput sh d n l sh.me.val ∨ u = tagInput sh d n sh.me.val l) ∨ u ∈ padsUsed sh S d n s e l := by
  refine (List.mem_append.1 h).imp_left fun h => ?_
  split at h
  · exact ⟨‹SealsAt _ _›.2.2, by simpa using h⟩
  · cases h
theorem uses_nodup (sh : key.Share) (hj : sh.me.val < 32) (S d n s e) {l} (hl : l < 32) (ne : l ≠ sh.me.val) : (uses sh S d n s e l).Nodup := by
  refine List.nodup_append.2 ⟨?_, pads_nodup sh hj .., fun a ha b hb c => pads_label hb ?_⟩
  · split
    · exact List.nodup_cons.2 ⟨fun c => ne (tag_inj hl hj hj hl (List.mem_singleton.1 c)).2.1, List.nodup_singleton _⟩
    · exact .nil
  · subst c
    split at ha
    · rcases List.mem_pair.1 ha with rfl | rfl <;> rfl
    · cases ha

theorem unshared_holds : Unshared := by
  intro sh S S' t t' n n' s s' e e' l l' j hj hl hl' nl nl' h h'
  refine ⟨uses_nodup sh hj _ _ _ _ _ hl nl, fun u m m' => ?_⟩
  obtain ⟨a, m⟩ | m := uses_cases m <;> obtain ⟨a', m'⟩ | m' := uses_cases m'
  · have : t.d = t'.d ∧ l = l' := by
      rcases m with rfl | rfl <;> rcases m' with q | q
      · exact (tag_inj hl hl' hj hj q).imp_right (·.1)
      · exact absurd (tag_inj hl hj hj hl' q).2.1 nl
      · exact absurd (tag_inj hj hl' hl hj q).2.2 nl
      · exact (tag_inj hj hj hl hl' q).imp_right (·.2)
    have c := h.2.2
    have c' := h'.2.2
    exact ⟨this.2, (fixed_holds t t' h.1 h'.1 this.1).imp (fun z => ⟨z, by subst z; omega, by omega⟩) (·.cons ..)⟩
  · exact absurd (by rcases m with rfl | rfl <;> rfl) (pads_label m')
  · exact absurd (by rcases m' with rfl | rfl <;> rfl) (pads_label m)
  obtain ⟨r, mid, q⟩ := uses_form h.2.1 m
  obtain ⟨r', mid', q'⟩ := uses_form h'.2.1 m'
  obtain ⟨q, rfl⟩ := ends_inj hj hl hl' nl nl' (q.symm.trans q')
  refine ⟨rfl, ?_⟩
  have b := h.2.1
  have b' := h'.2.1
  have c := h.2.2
  have c' := h'.2.2
  have : lastStep sh.group.profile ≤ stages sh.group.profile + 2 := by unfold lastStep; split <;> omega
  rw [List.append_assoc, List.append_assoc] at q
  have q := (List.append_inj (List.append_cancel_left q) (by split_ifs <;> simp [second, digest_len, d_len])).1
  have same : stages sh.group.profile + 1 < n ↔ stages sh.group.profile + 1 < n' := by
    rw [r] at r'; split_ifs at r' <;> omega
  have close (w : t.d = t'.d) (x : stages sh.group.profile + 1 < n → e = e') :
      t = t' ∧ n = n' ∧ (stages sh.group.profile + 1 < n → e = e') ∨
        Collide (("serac/opened", t.d ++ e) :: t.queries) (("serac/opened", t'.d ++ e') :: t'.queries) :=
    (fixed_holds t t' h.1 h'.1 w).imp (fun z => ⟨z, by subst z; omega, x⟩) (·.cons ..)
  by_cases k : stages sh.group.profile + 1 < n
  · rw [if_pos k, if_pos (same.1 k)] at q
    refine (heads (x := ("serac/opened", _)) (y := ("serac/opened", _)) _ _ q).elim (fun z => ?_) .inr
    obtain ⟨z1, z2⟩ := List.append_inj (Prod.mk.inj z).2 (by simp [d_len])
    exact close z1 fun _ => z2
  · rw [if_neg k, if_neg (mt same.2 k)] at q
    exact close q (absurd · k)

end Refine.Serac.Proof.Trails
