import MoulinMajority.Sealed.Identify.Proof.SureFrame
/-! # Opening a sealed round -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
/-- What honest party j said in a sealed round on the hash v among s, with the bytes y. If it waits for a reply, it takes handed tags. -/
def Said (w : World D) (l : Label) (v : Dig) (s S : Finset (Party G)) (last : Party G → Prop) (c : Party G → ℕ) (x : Party G → Word G) (y : Party G → Bytes)
    (m : Held G) (z : St D) (j : Party G) : Prop := x j = .nothing ∧ j ∈ m.missed ∨ Blames S j (x j) ∨
  x j = closed w l v s (decide (last j)) j (y j) ∧ 48 + (y j).length ≤ 2 ^ 25 ∧ (¬ last j → l = .view ∧ (j, c j) ∈ m.procs ∧
    ∃ a, proc z j (c j) = some a ∧ a.live ∧ a.waits ∧ 2 ≤ a.depth ∧ a.th = v ∧ taggers a.t a.depth = s)
theorem keyed : Seen.Keyed w.K w.st := fun _ _ => rfl
theorem mem_others {s : Finset (Party G)} {i j} : j ∈ others s i ↔ j ∈ s.erase i := mem_sort _
theorem closed_eq (l v s last j y) : closed w l v s last j y = .sealed ((others s j).map fun i => markAt w.o w.K l j i v,
    if last then (others s j).map fun i => w.o (.inr (.markHash v i j (markAt w.o w.K l i j v))) else [],
    under (w.o (.inr (.cover l (dueAt w.o w.K l v s j) v j))) (List.replicate 48 0 ++ y)) := by
  have a : eval w.o ((others s j).mapM fun i => at' (.keyed ((w.st j).2.1 i) (.mark l j i v))) = (others s j).map fun i => markAt w.o w.K l j i v :=
    Seen.eval_mapM ..
  have zip {γ} (f : Party G → Mark) (k : Party G × Mark → γ) : ((others s j).zip ((others s j).map f)).map k = (others s j).map fun i => k (i, f i) := by
    generalize others s j = o; induction o <;> simp_all
  unfold closed wants Want.real
  simp only [eval_bind, a, Seen.marks_in keyed]
  cases last
  · simp only [Bool.false_eq_true, if_false, eval_bind, eval_pure]
    exact congrArg Word.sealed (Prod.ext rfl (Prod.ext rfl (congrArg (fun u => under (w.o (.inr (.cover l (total u) v j))) _) (Seen.marks_in keyed l v _))))
  · simp only [if_true, eval_bind, eval_pure]
    refine congrArg Word.sealed (Prod.ext rfl (Prod.ext ?_ (congrArg (fun u => under (w.o (.inr (.cover l (total u) v j))) _) (Seen.marks_in keyed l v _))))
    exact (Seen.eval_mapM ..).trans (zip _ _)
theorem markIn_true {l v s last x y i j} (e : x j = closed w l v s last j y) (hi : i ∈ s.erase j) : markIn s x j i = markAt w.o w.K l j i v := by
  simp only [markIn, e, closed_eq, Word.closed]
  rw [Seen.lookup_zip _ (mem_others.2 hi)]; rfl
theorem same_start {a b : Stream} {y : Bytes} (e : (under a (under b (List.replicate 48 0 ++ y))).take 48 = List.replicate 48 0) (k : Fin (2 ^ 25)) (hk : k.1 < 48) :
    a k = b k := by
  have := congrArg (·[k.1]?) e
  simp only [under, List.getElem?_take, hk, if_true, List.getElem?_mapIdx, List.getElem?_append_left (show k.1 < (List.replicate 48 (0 : Fin 256)).length by simpa),
    List.getElem?_replicate, Option.map_some, Option.some.injEq, nth, k.2, dif_pos] at this
  have u := congrArg Fin.val this
  simp only [Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.zero_xor, Nat.xor_eq_zero_iff] at u
  exact Fin.ext u.symm
theorem Reading.filterMapM {o : Table G} {γ : Type} {f : γ → Coordinator D (Option α)} {v : γ → Option α} (l : List γ) (h : ∀ j ∈ l, Reading o (f j) (v j)) :
    Reading o (l.filterMapM f) (l.filterMap v) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.filterMapM_cons, List.filterMap_cons]
    refine (h a (.head _)).bind ?_
    cases v a
    exacts [ih fun j u => h j (.tail _ u), (ih fun j u => h j (.tail _ u)).bind (.pure _)]
theorem missing (f g : Party G → Dig) (L : List (Party G)) (j) :
    j ∈ (L.zip (L.map g)).filterMap (fun p => if f p.1 = p.2 then none else some p.1) ↔ j ∈ L ∧ f j ≠ g j := by
  have : L.zip (L.map g) = L.map fun k => (k, g k) := by induction L <;> simp_all
  simp only [this, List.filterMap_map, List.mem_filterMap, Function.comp_apply]
  exact ⟨fun ⟨k, a, q⟩ => by split_ifs at q with r; cases q; exact ⟨a, r⟩, fun q => ⟨j, q.1, if_neg q.2⟩⟩
/-- Handed tags: the process complains of the first party whose tag is false. -/
theorem took_handed {armed j} {a : Proc G} {marks} (live : a.live) (waits : a.waits) (two : 2 ≤ a.depth) :
    took w armed j a (.handed marks) = some ((((others (taggers a.t a.depth) j).find? fun i => marks i ≠ markAt w.o w.K .view i j a.th).elim .nothing .complaint),
      { a with live := false }) := by
  have ex (i y) : eval (α := Bool) (wants w.o j (w.st j)) (want (.expects a.th i y)) = decide (y = markAt w.o w.K .view i j a.th) := by
    show decide (y = (w.o (.inr (.keyed (w.K (pairOf j i)) (.mark .view i j a.th))) : Mark)) = _; rw [Seen.swap]; rfl
  simp only [took, Proc.take, live, waits, two, not_true, if_false, and_self, if_true, Proc.handed, eval_bind, Seen.eval_mapM, ex, Proc.drop, eval_pure]
  congr 2
  generalize others _ j = l
  induction l with
  | nil => rfl
  | cons i l ih => by_cases u : marks i = markAt w.o w.K .view i j a.th <;> simp [u, List.find?_cons] <;> simpa using ih
theorem unwrapped_rule {l v s S last x y ρ} (b : Base w z) (hs : s ⊆ S) (u : ∀ j ∈ s \ G.corrupt, Said w l v s S last c x y m z j) :
    Gives w.o (unwrapped (D := D) l v s S last c x) m z fun r m' z' => Clashed w m' ∨ match r with
      | .inl f => f.Sound ρ G.corrupt (G.corrupt ∪ m'.missed) (S.sort (· ≤ ·)) ∧ f.misfit = none
      | .inr f => z' = z ∧ m'.procs = m.procs ∧ ∀ j ∈ s \ G.corrupt, x j = closed w l v s (decide (last j)) j (y j) ∧ f j = (y j, dueAt w.o w.K l v s j) := by
  unfold unwrapped
  dsimp only
  split_ifs with hn
  · refine Gives.pure (.inr (sorted_sound hs fun j hj => (u j hj).imp_right (Or.imp_right fun v => ?_)))
    rw [v.1, closed_eq]
    refine ⟨⟨_, rfl, by simp, ?_, by simp [under]⟩, nofun, nofun⟩
    by_cases q : last j <;> simp [q]
  have cl (j) (hj : j ∈ s \ G.corrupt) := ((u j hj).resolve_left fun v => (sorted_none hn (mem_sdiff.1 hj).1).1 v.1).resolve_left
    fun ⟨i, a, v⟩ => (sorted_none hn (mem_sdiff.1 hj).1).2.1 i (mem_inter.1 a).1 v
  have tru {i j} (hi : i ∈ s) (hj : j ∈ s.erase i) (c : j ∉ G.corrupt) : markIn s x j i = markAt w.o w.K l j i v :=
    markIn_true (cl j (mem_sdiff.2 ⟨mem_of_mem_erase hj, c⟩)).1 (mem_erase.2 ⟨(mem_erase.1 hj).1.symm, hi⟩)
  refine Gives.bind (Gives.modify ?_)
  generalize hm : ({ m with read := _ ++ m.read } : Held G) = m₁
  have logged {i} (hi : i ∈ s \ G.corrupt) : Read.sum l v s i (total ((others s i).map (markIn s x · i))) ∈ m₁.read ∧
      ∀ j ∈ s.erase i, Read.tag l v j i (markIn s x j i) ∈ m₁.read := by
    subst hm
    exact ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨i, (mem_sort _).2 hi, .head _⟩), fun j hj => List.mem_append_left _
      (List.mem_flatMap.2 ⟨i, (mem_sort _).2 hi, .tail _ (List.mem_map.2 ⟨j, mem_others.2 hj, rfl⟩)⟩)⟩
  have e₁ : m₁.procs = m.procs := by subst hm; rfl
  have due (i) : total ((others s i).map fun j => w.o (.inr (.keyed (w.keys i j) (.mark l j i v)))) = dueAt w.o w.K l v s i :=
    congrArg total (List.map_congr_left fun j _ => by rw [World.keys, Seen.swap]; rfl)
  refine Gives.bind (Reading.each (v := fun i => if i ∈ s then under (w.o (.inr (.cover l (total ((others s i).map (markIn s x · i))) v i))) (Word.closed (x i)).2.2 else [])
    (fun i => by split_ifs; exacts [(Reading.point _).map _, .pure _]) _ _ _ ?_)
  generalize hM : (fun i => if i ∈ s then under (w.o (.inr (.cover l (total ((others s i).map (markIn s x · i))) v i))) (Word.closed (x i)).2.2 else []) = M
  have opens {i} (hi : i ∈ s \ G.corrupt) : M i = under (w.o (.inr (.cover l (total ((others s i).map (markIn s x · i))) v i)))
      (under (w.o (.inr (.cover l (dueAt w.o w.K l v s i) v i))) (List.replicate 48 0 ++ y i)) := by
    subst hM; simp only [if_pos (mem_sdiff.1 hi).1, (cl i hi).1, closed_eq, Word.closed]
  have false' {i} (hi : i ∈ s \ G.corrupt) (sh : (M i).take 48 ≠ List.replicate 48 0) : ∃ j ∈ s.erase i, markIn s x j i ≠ markAt w.o w.K l j i v := by
    by_contra! q
    rw [opens hi, show total _ = dueAt w.o w.K l v s i from congrArg total (List.map_congr_left fun j a => q j (mem_others.1 a)), Seen.under_under] at sh
    exact sh (by simp)
  generalize hS : ({i ∈ s | (M i).take 48 ≠ List.replicate 48 0} : Finset (Party G)) = shut
  have mem {i} : i ∈ shut ↔ i ∈ s ∧ (M i).take 48 ≠ List.replicate 48 0 := by subst hS; exact mem_filter
  refine Gives.bind (Reading.each (v := fun i => if i ∈ shut ∧ last i then ((others s i).zip (Word.closed (x i)).2.1).filterMap fun p =>
      if w.o (.inr (.markHash v p.1 i (markIn s x p.1 i))) = p.2 then none else some p.1 else [])
    (fun i => by split_ifs; exacts [Reading.filterMapM _ fun _ _ => (Reading.point _).map _, .pure _]) _ _ _ ?_)
  generalize hN : (fun i => if i ∈ shut ∧ last i then ((others s i).zip (Word.closed (x i)).2.1).filterMap fun p =>
      if w.o (.inr (.markHash v p.1 i (markIn s x p.1 i))) = p.2 then none else some p.1 else []) = N
  have inside {i j} (a : j ∈ N i) : j ∈ s.erase i := by
    subst hN; dsimp only at a; split_ifs at a
    · obtain ⟨p, q, r⟩ := List.mem_filterMap.1 a
      split_ifs at r; cases r; exact mem_others.1 (List.of_mem_zip q).1
    · cases a
  have miss {i} (hi : i ∈ s \ G.corrupt) (sh : i ∈ shut) (la : last i) (j) : j ∈ N i ↔ j ∈ s.erase i ∧
      w.o (.inr (.markHash v j i (markIn s x j i))) ≠ w.o (.inr (.markHash v j i (markAt w.o w.K l j i v))) := by
    subst hN
    dsimp only
    rw [if_pos ⟨sh, la⟩, (cl i hi).1, closed_eq, decide_eq_true la, ← mem_others]
    exact missing (fun k => w.o (.inr (.markHash v k i (markIn s x k i)))) (fun k => w.o (.inr (.markHash v k i (markAt w.o w.K l k i v)))) _ j
  split_ifs with he hz
  · by_cases hc : Clashed w m₁
    · exact Gives.pure (.inl hc)
    have ends {i} (a : i ∈ ({i ∈ shut | last i} : Finset (Party G)).sort (· ≤ ·)) : i ∈ shut ∧ last i := mem_filter.1 ((mem_sort _).1 a)
    refine Gives.pure (.inr ⟨⟨fun i a => ?_, fun p a => ?_, ⟨List.nodup_nil, nofun⟩, nofun⟩, rfl⟩)
    · obtain ⟨a, q⟩ := List.mem_filter.1 a
      obtain ⟨sh, la⟩ := ends a
      refine ⟨(mem_sort _).2 (hs (mem.1 sh).1), by_contra fun c => hc ?_⟩
      have hi := mem_sdiff.2 ⟨(mem.1 sh).1, c⟩
      obtain ⟨j, hj, ne⟩ := false' hi (mem.1 sh).2
      have eq : markAt w.o w.K l j i v = w.o (.inr (.keyed (w.keys i j) (.mark l j i v))) := by rw [World.keys, Seen.swap]; rfl
      refine ⟨_, (logged hi).2 j hj, eq ▸ ne, eq ▸ by_contra fun r => ?_⟩
      have := (miss hi sh la j).2 ⟨hj, r⟩
      rw [of_decide_eq_true q] at this; cases this
    · obtain ⟨i, a', q'⟩ := List.mem_flatMap.1 a
      obtain ⟨j, q, rfl⟩ := List.mem_map.1 q'
      obtain ⟨sh, la⟩ := ends a'
      have hj := inside q
      refine ⟨card_pair (mem_erase.1 hj).1.symm, fun k r => ?_, fun d => ?_⟩
      · rw [sort_toFinset]
        rcases mem_insert.1 r with rfl | r
        exacts [hs (mem.1 sh).1, mem_singleton.1 r ▸ hs (mem_of_mem_erase hj)]
      · have ci : i ∉ G.corrupt := disjoint_left.1 d (mem_insert_self ..)
        have cj : j ∉ G.corrupt := disjoint_left.1 d (mem_insert_of_mem (mem_singleton_self _))
        exact ((miss (mem_sdiff.2 ⟨(mem.1 sh).1, ci⟩) sh la j).1 q).2 (by rw [tru (mem.1 sh).1 hj cj])
  · by_cases hc : Clashed w m₁
    · exact Gives.pure (.inl hc)
    refine Gives.pure (.inr ⟨rfl, e₁, fun j hj => ⟨(cl j hj).1, ?_⟩⟩)
    have zero : (M j).take 48 = List.replicate 48 0 := by_contra fun q => by have := mem.2 ⟨(mem_sdiff.1 hj).1, q⟩; rw [hz] at this; cases this
    have eq : total ((others s j).map (markIn s x · j)) = dueAt w.o w.K l v s j := by_contra fun q =>
      hc ⟨_, (logged hj).1, due j ▸ q, due j ▸ same_start (opens hj ▸ zero)⟩
    dsimp only
    rw [opens hj, eq, Seen.under_under]; simp
  have late {i} (sh : i ∈ shut) : ¬ last i := fun la => he (List.ne_nil_of_mem ((mem_sort _).2 (mem_filter.2 ⟨sh, la⟩)))
  have has (j) (hj : j ∈ shut \ G.corrupt) := (cl j (mem_sdiff.2 ⟨(mem.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩)).2.2 (late (mem_sdiff.1 hj).1)
  have : Nonempty (Proc G) := ⟨{ t := .keygen 0, source := (0, 0), nonce := 0 }⟩
  choose! A hA using fun j hj => (has j hj).2.2
  refine Gives.bind ((give_rule (a := A) b fun j hj => ⟨e₁ ▸ (has j hj).2.1, (hA j hj).1⟩).mono fun r m' z' ⟨_, _, _, _, _, heard, _⟩ => Gives.pure (.inr ?_))
  refine sorted_sound (fun i a => hs (mem.1 a).1) fun j hj => (heard j hj).imp_right fun q => .inl ?_
  obtain ⟨-, live, waits, two, th, tg⟩ := hA j hj
  have hi := mem_sdiff.2 ⟨(mem.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩
  obtain ⟨k, hk, ne⟩ := false' hi (mem.1 (mem_sdiff.1 hj).1).2
  obtain rfl := (has j hj).1
  rw [q.1]; dsimp only
  rw [took_handed live waits two, th, tg]
  cases f : (others s j).find? fun i => markIn s x i j ≠ markAt w.o w.K .view i j v with
  | none => exact absurd (decide_eq_true ne) (List.find?_eq_none.1 f k (mem_others.2 hk))
  | some i =>
    have hi' := mem_others.1 (List.mem_of_find?_eq_some f)
    refine ⟨i, mem_inter.2 ⟨erase_subset_erase _ hs hi', by_contra fun c => ?_⟩, rfl⟩
    have ne' := List.find?_some f
    exact of_decide_eq_true ne' (tru (mem_sdiff.1 hi).1 hi' c)
/-- The same with the reader: honest messages come out whole, with their seeds, dithers and tags. -/
theorem opened_rule {s last x ρ} {b y : Party G → Inner G} (bz : Base w z) (hs : s ⊆ t.parties)
    (u : ∀ j ∈ s \ G.corrupt, Said w .view h.th s t.parties last c x (fun j => List.ofFn (D.wire.code t j h.past (b j))) m z j)
    (reads : ∀ j ∈ s \ G.corrupt, dec t j h.past (List.ofFn (D.wire.code t j h.past (b j))) = some (y j)) :
    Gives w.o (h.opened (D := D) dec t s last c x) m z fun r m' z' => Clashed w m' ∨ match r with
      | .inl f => f.Sound ρ G.corrupt (G.corrupt ∪ m'.missed) t.sortedParties ∧ f.misfit = none
      | .inr f => z' = z ∧ m'.procs = m.procs ∧ ∀ j ∈ s \ G.corrupt,
          x j = closed w .view h.th s (decide (last j)) j (List.ofFn (D.wire.code t j h.past (b j))) ∧
          f j = (({ (y j).1 with seeds := fun k => if u : k < 64 then ((y j).2.1 ⟨k, u⟩).map fun v => dithered w v h.rid h.salt j ⟨k, u⟩ else none }, (y j).2),
            some (dueAt w.o w.K .view h.th s j)) := by
  unfold Record.opened
  refine Gives.bind ((unwrapped_rule (ρ := ρ) bz hs u).mono fun r m' z' q => ?_)
  rcases r with f | f
  · exact Gives.pure q
  have val (j) : Reading w.o (do
      let z := if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)
      let d ← each 64 fun k => (z.2.1 k).elim (pure none) fun u => some <$> expand u h.rid h.salt j k
      pure (({ z.1 with seeds := fun k => if e : k < 64 then d ⟨k, e⟩ else none }, z.2), some (f j).2) : Coordinator D (Inner G × Option Mark))
      (let z := if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)
       (({ z.1 with seeds := fun k => if e : k < 64 then (z.2.1 ⟨k, e⟩).map fun y => dithered w y h.rid h.salt j ⟨k, e⟩ else none }, z.2), some (f j).2)) := by
    dsimp only
    generalize (if j ∈ s then (dec t j h.past (f j).1).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)) = y
    refine (Reading.each (v := fun k => (y.2.1 k).map fun u => dithered w u h.rid h.salt j k) fun k => ?_).bind (.pure _)
    cases y.2.1 k
    exacts [.pure _, Reading.map _ (reading_expand w _ _ _ _ _)]
  dsimp only
  split_ifs with hn
  · refine Gives.pure (q.imp_right fun q => ⟨⟨fun i a => ?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩, rfl⟩)
    obtain ⟨a, r⟩ := List.mem_filter.1 a
    have hi := (mem_sort _).1 a
    refine ⟨(mem_sort _).2 (hs hi), by_contra fun c => ?_⟩
    have hj := mem_sdiff.2 ⟨hi, c⟩
    have r' := of_decide_eq_true r
    rw [(q.2.2 i hj).2, reads i hj] at r'; cases r'
  refine Gives.map (Reading.each val _ _ _ (q.imp_right fun q => ⟨q.1, q.2.1, fun j hj => ⟨(q.2.2 j hj).1, ?_⟩⟩))
  simp only [if_pos (mem_sdiff.1 hj).1, (q.2.2 j hj).2, reads j hj, Option.getD_some]
end MoulinMajority.Sealed.Identify.Sure
