import Honest.LJob
import Honest.BFollow
import Moulin.Blank
/-! Control: a blank line passes the tests of a start on task, room and keys. -/
namespace Threshold.Moulin.Hon
open E2E E2E.RO Spec Lang Classical

theorem task_any {e i d d' c c' file inp w t} (he : e ≠ .batch) (h : taskOf e i d d' c c' file inp w = some t) (w' : Nat) :
    ∃ t', taskOf e i d d' c c' file inp w' = some t' ∧ ∀ U a b, fits U t.1 a b → fits U t'.1 a b := by
  cases e <;> simp only [taskOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h ⊢
  · obtain ⟨x, h⟩ := h; cases h; exact ⟨_, ⟨x, rfl⟩, fun _ _ _ f => f⟩
  · exact absurd rfl he
  · obtain ⟨y, z, x, h⟩ := h; cases h; exact ⟨_, ⟨y, z, x, rfl⟩, fun _ _ _ f => f⟩
  · obtain ⟨y, z, x, h⟩ := h; cases h; exact ⟨_, ⟨y, z, x, rfl⟩, fun _ _ _ f => f⟩
/-- For each kind of key run and each value w for the hash of the description there is a start that reads a blank line, on the inputs of
OnBlank, whose task is taken at w, whose stores have room, and whose keys all pass the check of FIPS 203. -/
theorem blank_alone (O : Oracle) (o : Ops) (T : Tied O o) (e : Entry) (he : e ∈ [Entry.keygen, .leave, .join]) (w : Nat) :
    ∃ (W : Num → Com) (h : ∀ d, (W d).Fit) (d d' : Num) (i : Fin 128) (seed : Bytes) (ek ek' : Nat → Bytes) (file : Option File) (inp : Bytes)
      (t : E2E.Head × Option Y) (a b : Nat), i.val < (W d).N ∧ Octs 64 seed ∧ ek i.val = (Kem.keyGen seed).1 ∧
      (∀ k ∈ [ek, ek'], ∀ j, Octs (ek i.val).length (k j) ∧ Kem.checkKey (k j) = true) ∧
      (∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64) ∧ (given W (d, i) e d d' ek ek' file).isSome ∧ IsBytes inp ∧
      ReadsBlank e i (W d) (W d') ek ek' inp ∧ taskOf e i d d' (W d) (W d') file inp w = some t ∧ fits (setup W h) t.1 a b := by
  obtain ⟨W, h, J, p, S, m, rfl⟩ : ∃ W h J p, Set O W h o J ∧ p ∈ ((setup W h).par J.C.hd).places ∧ J.entry p = e := by
    obtain ⟨W, h, J, S, k⟩ := set_exists O o T
    obtain ⟨W', h', J', -, -, -, S', k', -⟩ := set_reshare O o T
    have ok := S'.2.1.1.1
    have n := ok.N_ok k'
    obtain ⟨p, m⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (by have := S.2.1.1.1.S_len; omega)
    obtain ⟨q, mq⟩ := List.exists_mem_of_length_pos (l := ((setup W' h').par J'.C.hd).S) (by have := ok.S_len; omega)
    obtain ⟨r, mr⟩ := List.exists_mem_of_length_pos (l := ((setup W' h').par J'.C.hd).N) (by have := n.2.2.2.1; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨W, h, J, p, S, List.mem_append_left _ m, by rw [Job.entry, k]⟩
    · exact ⟨W', h', J', q, S', List.mem_append_left _ mq, by rw [Job.entry, k']; exact if_neg (Nat.not_le.2 (ok.S_old q mq))⟩
    · exact ⟨W', h', J', r, S', List.mem_append_right _ mr, by rw [Job.entry, k']; exact if_pos (n.2.2.1 r mr)⟩
  obtain ⟨g1, g2, g3, g4⟩ := S.2.2.2.2 p m
  obtain ⟨t, t1, t2⟩ := task_any (fun c => by rw [c] at he; simp at he) g4 w
  have two : ∀ d, 1 < (W d).N := fun d => by have := h d; have := (setup W h).fit d; have := JPf.setup_f (h := h) d; omega
  generalize hs : J.C.kem p = s
  have z : (List.replicate (Kem.keyGen s).1.length 0 : Bytes) = .replicate _ 0 := congrArg (List.replicate · 0) (Kem.length_ek s)
  let i := Fin.ofNat 128 p.val
  refine ⟨W, h, J.own p, J.other p, i, s, fun j => if j = i.val then (Kem.keyGen s).1 else .replicate (Kem.keyGen s).1.length 0,
    fun _ => .replicate (Kem.keyGen s).1.length 0, J.C.file p, J.inp, t, J.a, J.b, g1, hs ▸ (S.2.1.2.2.1 p).1, if_pos rfl, fun k hk j => ?_, g3, ?_,
    S.2.2.1, ?_, t1, t2 _ _ _ S.2.2.2.1.1⟩
  · have y : Octs (Kem.keyGen s).1.length (.replicate (Kem.keyGen s).1.length 0) ∧ Kem.checkKey (.replicate (Kem.keyGen s).1.length 0) = true :=
      ⟨octs0 _, z ▸ blank_checks.2⟩
    dsimp only; rw [if_pos rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · dsimp only; split
      · exact ⟨⟨rfl, Kem.ek_bytes s⟩, Kem.check_keyGen s⟩
      · exact y
    · exact y
  · have any (ek ek' : Nat → Bytes) : (given W (J.own p, i) (J.entry p) (J.own p) (J.other p) ek ek' (J.C.file p)).isSome := by
      rw [Job.added] at g2
      generalize J.entry p = e at g2
      cases e <;> simp only [given, Option.isSome_map] at g2 ⊢ <;> first | rfl | exact g2
    exact any ..
  · have y : ∃ j, j < (W (J.own p)).N ∧ j ≠ i.val ∧ blankKey (if j = i.val then (Kem.keyGen s).1 else .replicate (Kem.keyGen s).1.length 0) = true := by
      have := two (J.own p)
      refine ⟨if i.val = 0 then 1 else 0, by split <;> omega, by split <;> omega, ?_⟩
      rw [if_neg (by split <;> omega), z]; exact blank_checks.1
    generalize J.entry p = e at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact y
    · exact ⟨0, Nat.lt_trans (by decide) (two _), z ▸ blank_checks.1⟩
    · exact .inl y
end Threshold.Moulin.Hon
