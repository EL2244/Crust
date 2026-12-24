import MoulinMajority.Sealed.Identify.Proof.SureEndFacts
/-! # End, the disclosures and the replay -/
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
/-- The true disclosure of party j. -/
def told (w : World D) (t : Task G) (h : Record G) (e : Seat G) (j : Party G) : Bytes :=
  disclosure ((places t j).map (seeds w j (e.source j) e.first)) ((partners t j).map fun i => runKey w j i h.rid)
theorem told_length (j) : (told w t h e j).length = 64 * ((places t j).length + (partners t j).length) := by
  rw [told, disclosure, flat_length]; simp
theorem told_le (hG : G.Ok) (hb : t.Batch) (j) : 48 + (told w t h e j).length ≤ 2 ^ 25 := by
  have a : (places t j).length ≤ 64 := by
    unfold places; split_ifs
    exacts [(List.length_filter_le ..).trans List.length_finRange.le, Nat.zero_le _]
  have b : (partners t j).length ≤ 128 := by
    refine (List.length_filter_le ..).trans ?_
    rw [others, length_sort]
    refine (card_le_card (erase_subset ..)).trans ?_
    calc #t.parties ≤ #(Icc 1 128) := card_le_card_of_injOn G.point (fun j _ => by simpa using hG.1 j) ((hG.2 t.committee).1.injOn.mono hb.1.1)
      _ = 128 := by simp
  rw [told_length]; omega
theorem took_stop (hb : t.Batch) {j a} (hj : j ∈ t.parties) (u : Waits w t h e j a) (few : h.log.rounds.length ≤ lock t) (two : 2 ≤ h.log.rounds.length) (armed) :
    took w armed j a .stop = some (closed w .failed h.rid t.parties true j (told w t h e j), { a with live := false }) := by
  obtain ⟨b, s, k, hm, -, -, -, hs, hw, y, -, hl⟩ := u.batch
  have waits : a.waits = true := by simp only [Proc.waits, u.phases, hm, hw, Option.isSome_some]
  have lk := (along_later (along_lock (by obtain ⟨-, _, _, _, rfl⟩ := hb; rfl) hb.1 hj) hs).2
  have no : ¬ ((a.memory.phases 0).isSome ∨ commits a.memory) := by
    simp only [u.phases, commits, hm, hl, Option.isSome_none, Option.isNone_none, Option.any_some, Bool.true_and, Bool.false_eq_true, false_or]
    refine fun c => absurd (lk.1 c) ?_
    simp [RoundLog.gots]; omega
  simp only [took, Proc.take, u.live, not_true, if_false, waits, if_true, Proc.stop, if_neg no, eval_bind, Proc.drop, eval_pure]
  rw [Seen.eval_mapM, closed, told, ← u.task, ← u.rid, ← u.source, ← u.first]
  rfl
theorem runKey_swap (i j : Party G) (rid) : runKey w i j rid = runKey w j i rid := by rw [runKey, runKey, Seen.swap]
theorem True'.of {y : Finding G} (u : y.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) (t.parties.sort (· ≤ ·))) (n : y.misfit = none) : True' t y m := by
  rw [True', n]; exact u
theorem disclose_rule (hG : G.Ok) (hb : t.Batch) (b : Base w z) (tied : Tied w t h e c m z) (three : 3 ≤ h.log.rounds.length) (few : h.log.rounds.length ≤ lock t) :
    Gives w.o (h.disclose (D := D) t c) m z fun y m' z' => Clashed w m' ∨ True' t y m' ∧ (Traced w m z → Traced w m' z') := by
  have tg : taggers t h.log.rounds.length = t.parties := if_neg (by unfold lock at few; split_ifs at few <;> omega)
  have pr := tied.procs; rw [tg] at pr
  let a (j : Party G) : Proc G := (proc z j (c j)).getD { t := t, source := (0, 0), nonce := 0 }
  have both (j) (hj : j ∈ t.parties \ G.corrupt) : proc z j (c j) = some (a j) ∧ Waits w t h e j (a j) := by
    obtain ⟨-, y, u, v⟩ := pr j hj
    simp only [a, u, Option.getD_some, true_and]; exact v
  have ha j hj := (both j hj).1
  have wa j hj := (both j hj).2
  clear_value a
  unfold Record.disclose
  refine Gives.bind ((give_rule (a := a) b fun j hj => ⟨(pr j hj).1, ha j hj⟩).mono fun x m₁ z₁ ⟨armed, b₁, _, e₁, tr₁, hd, _⟩ => Gives.bind ?_)
  have said : ∀ j ∈ t.parties \ G.corrupt, Said w .failed h.rid t.parties t.parties (fun _ => True) c x (told w t h e) m₁ z₁ j := fun j hj => by
    rcases hd j hj with u | ⟨u, -⟩
    · exact .inl u
    · simp only [took_stop hb (mem_sdiff.1 hj).1 (wa j hj) few (by omega)] at u
      exact .inr (.inr ⟨by simpa using u, told_le hG hb j, fun n => (n trivial).elim⟩)
  refine (((unwrapped_rule (ρ := t.committee) b₁ (Subset.refl _) said).and (spares_unwrapped (Subset.refl t.parties) m₁ z₁ b₁)).mono
    fun r m₂ z₂ ⟨u, b₂, _, _, q⟩ => ?_)
  obtain ⟨q₁, q₂⟩ := q rfl
  have tr : Traced w m z → Traced w m₂ z₂ := fun v => ⟨by rw [q₁, tr₁]; exact v.1, by rw [q₂, e₁]; exact v.2⟩
  rcases r with f | f
  · exact Gives.pure (u.imp_right fun u => ⟨.of u.1 u.2, tr⟩)
  dsimp only
  set seed : Party G → Fin 64 → Dig := fun i k => piece (f i).1 ((places t i).idxOf k) with hseed
  set key : Party G → Party G → Dig := fun i j => piece (f i).1 ((places t i).length + (partners t i).idxOf j) with hkey
  let bound (i : Party G) : Bool := if i ∈ t.parties then decide (((places t i).map fun k => (w.o (.inr (.bindSeed (seed i k) (h.nonces i) i k)) : Bind)) = h.seeds i ∧
    ((partners t i).map fun j => (w.o (.inr (.bindKey (key i j) h.rid (pairOf i j))) : Bind)) = h.keys i) else true
  let κ (i j : Party G) : PairStreams × PairStreams := if j ∈ partners t i then (w.o (.inr (.streams (key i j) i j)), w.o (.inr (.streams (key i j) j i))) else 0
  let d (i : Party G) (k : Fin 64) : Pair := if k ∈ places t i then dithered w (seed i k) h.rid h.salt i k else 0
  let o (i : Party G) : PartyState G := if i ∈ t.parties then ⟨κ i, h.log.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, nth (d i)⟩ else ⟨0, 0, 0⟩
  have good : Clashed w m₂ ∨ ∀ j ∈ t.parties \ G.corrupt, (f j).1 = told w t h e j ∧ (∀ k ∈ places t j, seed j k = seeds w j (e.source j) e.first k) ∧
      ∀ i ∈ partners t j, key j i = runKey w j i h.rid := u.imp_right fun u j hj => by
    have v : (f j).1 = told w t h e j := congrArg Prod.fst (u.2.2 j hj).2
    exact ⟨v, fun k hk => by rw [hseed]; dsimp only; rw [v]; exact piece_seed _ _ _ hk, fun i hi => by rw [hkey]; dsimp only; rw [v]; exact piece_key _ _ _ hi⟩
  have blame {l : List (Party G)} {m₃ : Held G} (p : Party G → Bool) (el : l = t.sortedParties.filter p) (no : ∀ j ∈ t.parties \ G.corrupt, p j = false) :
      ∀ i ∈ l, i ∈ t.parties.sort (· ≤ ·) ∧ i ∈ G.corrupt := fun i hi => by
    rw [el, List.mem_filter] at hi
    exact ⟨hi.1, by_contra fun n => by rw [no i (mem_sdiff.2 ⟨mem_list.1 hi.1, n⟩)] at hi; exact absurd hi.2 nofun⟩
  split_ifs with c₁
  · exact Gives.pure (good.imp_right fun g => ⟨.of ⟨blame (m₃ := m₂) _ rfl fun j hj => by simp [(g j hj).1, told_length], nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl, tr⟩)
  refine Gives.bind (Reading.each (v := bound) (fun i => ?_) _ _ _ ?_)
  · simp only [bound]; split_ifs
    swap; · exact .pure _
    refine (Reading.mapM (v := fun k => (w.o (.inr (.bindSeed (seed i k) (h.nonces i) i k)) : Bind)) _ fun k _ => .point (.bindSeed (seed i k) (h.nonces i) i k)).bind ?_
    refine (Reading.mapM (v := fun j => (w.o (.inr (.bindKey (key i j) h.rid (pairOf i j))) : Bind)) _ fun j _ => .point (.bindKey (key i j) h.rid (pairOf i j))).bind ?_
    exact .pure _
  split_ifs with c₂
  · refine Gives.pure (good.imp_right fun g => ⟨.of ⟨blame (m₃ := m₂) _ rfl fun j hj => ?_, fun p hq => ?_, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl, tr⟩)
    · simp only [bound, if_pos (mem_sdiff.1 hj).1, tied.seeds j hj, tied.keys j hj, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨List.map_congr_left fun k hk => by rw [(g j hj).2.1 k hk], List.map_congr_left fun k hk => by rw [(g j hj).2.2 k hk]⟩
    · obtain ⟨⟨i, j⟩, hm, he⟩ := List.mem_filterMap.1 hq
      dsimp only at he
      obtain ⟨hp, he⟩ := Option.ite_none_right_eq_some.1 he
      cases he
      obtain ⟨hi, hj⟩ := List.pair_mem_product.1 hm
      refine ⟨card_pair hp.1.ne, insert_subset (List.mem_toFinset.2 hi) (singleton_subset_iff.2 (List.mem_toFinset.2 hj)), fun hd => hp.2.2 ?_⟩
      rw [disjoint_insert_left, disjoint_singleton_left] at hd
      have back : i ∈ partners t j := mem_partners.2 ⟨⟨hp.1.ne, mem_list.1 hi⟩, (mem_partners.1 hp.2.1).2.imp_right Or.symm⟩
      exact ((g i (mem_sdiff.2 ⟨mem_list.1 hi, hd.1⟩)).2.2 j hp.2.1).trans ((runKey_swap ..).trans ((g j (mem_sdiff.2 ⟨mem_list.1 hj, hd.2⟩)).2.2 i back).symm)
  refine Gives.bind (Gives.modify (Gives.bind (Reading.each (v := o) (fun i => ?_) _ _ _ (Gives.pure (good.imp (fun ⟨x, a, b⟩ => ⟨x, a, b⟩) fun g => ⟨.of ⟨?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl, fun v => ⟨(tr v).1, fun x hx => ?_⟩⟩)))))
  · simp only [o]; split_ifs
    swap; · exact .pure _
    refine (Reading.each (v := κ i) fun j => ?_).bind ((Reading.each (v := d i) fun k => ?_).bind (.pure _))
    · simp only [κ]; split_ifs
      exacts [(Reading.point _).bind ((Reading.point _).bind (.pure _)), .pure _]
    · simp only [d]; split_ifs
      exacts [reading_expand w _ _ _ _ _, .pure _]
  · refine blame (m₃ := m₂) _ rfl fun j hj => decide_eq_false fun n => n.1.ne ?_
    obtain ⟨_, s, k, -, -, -, -, hs, -⟩ := (wa j hj).batch
    have := differs_honest hG hb tied three hj hs (κ := κ j) (d := d j) (fun i hi => by simp only [κ, if_pos hi, streams]; rw [(g j hj).2.2 i hi])
      fun k hk => by simp only [d, if_pos hk, (g j hj).2.1 k hk]
    simp only [o, if_pos (mem_sdiff.1 hj).1]
    exact this
  · rcases List.mem_cons.1 hx with rfl | hx
    exacts [⟨e, fun j hj => ⟨(g j hj).2.1, (g j hj).2.2, tied.seeds j hj⟩⟩, (tr v).2 x hx]
end MoulinMajority.Sealed.Identify.Sure
