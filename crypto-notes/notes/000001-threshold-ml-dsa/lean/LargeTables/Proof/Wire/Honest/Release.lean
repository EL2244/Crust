import LargeTables.Proof.Wire.Honest.Rounds

/-! # Honest runs on messages: requests of step 3 -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus Position)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Late Full viewAt numbers dAt cAt Frame Local marks split_toList only_call only_bind only_pure)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R}
  {G : Guide p} {sealed : Prop} {sums : List Sums} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K} {m : p.Party → Mine R} {l : Listing p} {s₀ s : St R}

theorem late_release (j k D c) : Only Late (do let _ ← ask (.release j k D c) : Adversary p Unit) :=
  only_bind (show Only Late (ask (.release j k D c)) from only_call trivial) fun _ => only_pure ()
/-- A request that all signers refuse changes nothing. -/
theorem release_idle {S : List p.Party} {k : Name} {D : List Long} {count : ℕ} (h : ∀ j ∈ S, s.2.desk.book.next j k D count = none) :
    All H g C C' Q key named G sealed sums (S.forM fun j => do let _ ← ask (.release j k D count)) s fun _ t => t = s := by
  refine All.forM (fun j => late_release ..) (Inv := fun _ t => t = s) S [] (fun d j rest t e i => ?_) rfl
  subst i
  refine All.bind (M := fun _ u => u = t) (.ask fun r hr _ => ?_) (fun _ => trivial) fun _ _ e => .pure e
  simp only [clerk] at hr
  rw [lawWith_seq, law_move, below_release, h j (by rw [List.nil_append] at e; simp [e]), Option.elim_none, PMF.pure_bind] at hr
  rw [mem_lawWith_pure.1 hr]
theorem viewAt_seen {c : List ℕ} (h : c ≠ []) : viewAt H key G V l c = seen H key G V l c := by simp [viewAt, seen, h]

/-- A request for one or more bodies. -/
theorem release_round (fit : Fits C C' key n V b m l) (hk : s₀.2.desk.book.key = some key.pub) (ne : (l.signers \ C).Nonempty)
    (most : l.positions.length ≤ p.most) {counts : List ℕ} {count asked : ℕ} (h : Phase H g C key G sealed sums V m l s₀ counts asked s)
    (ha : asked ≤ counts.sum) (h0 : 0 < count) (hm : counts.sum + count ≤ l.positions.length) :
    All H g C C' Q key named G sealed sums ((l.signers \ C).toList.forM fun j => do let _ ← ask (.release j l.coin (numbers H key G V l) count)) s fun _ t =>
      Phase H g C key G sealed sums V m l s₀ (counts ++ [count]) asked t := by
  let S := l.signers \ C; let v := seen H key G V l (counts ++ [count]); let c := chalsOf H key G V l
  have can : p.chain ∨ counts = [] := by
    by_contra no
    rw [not_or] at no
    have := h.le.2 no.2
    simp only [Profile.most, no.1] at most
    simp at most; omega
  have sum : (counts ++ [count]).sum = counts.sum + count := by simp
  have rel (i) : Released v i ↔ counts.sum ≤ i ∧ i < counts.sum + count := by simp [Released, View.sent, v, seen]
  refine (All.forM (fun j => late_release ..) (Inv := fun d t => Base C sealed sums V m l s₀ t ∧ t.2.desk.shifts = s.2.desk.shifts ∧
      (∀ j ∈ S, if j ∈ d then p.chain → Local H key G V l s₀.2.desk.book t.2.desk.book (counts ++ [count]) j
        else Local H key G V l s₀.2.desk.book t.2.desk.book counts j) ∧
      ((∀ u, t.1.who (.number u) = s.1.who (.number u)) ∧ t.1.wrap = s.1.wrap ∧ t.1.under = s.1.under ∧ t.1.asked = s.1.asked ∧ t.1.next = s.1.next) ∧
      (∀ u ≠ v, t.1.msg (.release u) = s.1.msg (.release u)) ∧ (∀ j ∈ d, t.1.msg (.release v) j = msgOf g C (m j) j c key.1.2 0 (.release v)) ∧
      ∀ i, t.1.released l.coin i = if d ≠ [] ∧ Released v i then some v else s.1.released l.coin i)
    S.toList [] (fun d j rest t e i => ?_) ⟨h.toBase, rfl, fun j hj => by simpa using h.loc can j hj, ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl,
      by simp, by simp⟩).mono fun _ t i => ?_
  swap
  · obtain ⟨ba, sh, lo, ⟨w1, w2, w3, w4, w5⟩, m1, m2, re⟩ := i
    have nn : [] ++ S.toList ≠ [] := by simpa [S] using ne.ne_empty
    have old {i} (hi : i < counts.sum) : home v i = home (seen H key G V l counts) i := home_snoc_old (v := v) hi
    refine ⟨ba, fun x j hj => ?_, ⟨sum ▸ hm, fun _ => by omega⟩, sh ▸ h.drawn, fun u e => (w1 u).trans (h.who u e), w2 ▸ w3 ▸ h.wrap, fun i hi => ?_,
      w4 ▸ h.asked, fun ch k hk j hj => by rw [w5, old (by omega)]; exact h.next ch k hk j hj⟩
    · have := lo j hj
      rw [if_pos (by simpa [S] using hj)] at this
      exact this (x.resolve_right (by simp))
    · by_cases lt : i < counts.sum
      · obtain ⟨a, b, c, d⟩ := h.bodies i lt
        have ne' : home (seen H key G V l counts) i ≠ v := fun e => by
          have := home_length (seen H key G V l counts) i
          rw [e] at this; simp [v, seen] at this
        dsimp only; rw [show home (seen H key G V l (counts ++ [count])) i = _ from old lt]
        exact ⟨by rw [re, if_neg fun x => by have := (rel i).1 x.2; omega]; exact a, b, fun k hk => (c k hk).trans (old (by omega)).symm,
          fun j hj => by rw [m1 _ ne']; exact d j hj⟩
      · have new : home (seen H key G V l (counts ++ [count])) i = v := home_snoc_new (v := v) (by omega) (sum ▸ hi)
        dsimp only; rw [new]
        have r := (rel i).2 ⟨by omega, sum ▸ hi⟩
        exact ⟨by rw [re, if_pos ⟨nn, r⟩], r, fun _ _ => rfl, fun j hj => m2 j (by simpa [S] using hj)⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨T, K⟩ := t
  obtain ⟨ba, sh, lo, ⟨w1, w2, w3, w4, w5⟩, m1, m2, re⟩ := i
  have lj := lo j hj
  rw [if_neg hd] at lj
  refine All.bind (.ask fun r hr _ => ?_) (fun _ => trivial) fun _ _ e => .pure e
  have nx : K.desk.book.next j l.coin (numbers H key G V l) count = some ⟨v, c⟩ := by
    have l1 : K.desk.book.lists j l.coin = _ := lj.1
    simp only [Book.next, l1, Option.bind_some]
    rw [if_pos ⟨by simp [viewAt], fun _ => by simp [viewAt, numbers], h0, hm⟩]
    simp only [v, seen, viewAt]; split_ifs <;> simp_all [c, chalsOf]
  have kk : K.desk.book.key = some key.pub := ba.frame.key.trans hk
  have ks : (univ.filter fun k => ∃ u : View p, k ∈ keepers u.list.signers ∧ u.list.coin = l.coin ∧ j ∈ T.who (.number u)) = keepers l.signers := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨u, a, b, c⟩ => ?_, fun a => ⟨viewAt H key G V l [], a, rfl, by rw [show T.who _ = _ from w1 _, h.who _ rfl, if_pos rfl]; exact hj⟩⟩
    rw [show T.who _ = _ from w1 _, h.who _ b] at c
    split_ifs at c with x
    · subst x; exact a
    · simp at c
  simp only [clerk] at hr
  rw [lawWith_seq, law_move, below_release, nx, Option.elim_some, ks, show T.under = _ from w3, h.wrap.2, show K.desk.mine = m from ba.mine, matrix_eq kk,
    PMF.pure_bind] at hr
  split_ifs at hr with ok
  swap; · exact (ok fun x => fit.holds c (v := v) rfl (fun i hi => (true_number (l := l) (v := v) rfl hi).symm) x.1 (mem_sdiff.1 hj).2).elim
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨s1, s2, s3, s4⟩ := still_release (C := C) (Q := Q) kk nx
  refine ⟨⟨ba.vault, ba.mine, ba.frame.marks hj s2 s3 fun i hi => (s4 i hi).1, fun k hk h => ?_, ba.safe⟩, sh, fun i hi => ?_,
    ⟨fun u => (update_of_ne (by simp) ..).trans (w1 u), w2, w3, w4, w5⟩, fun u hu => (update_of_ne (by simpa using hu) ..).trans (m1 u hu), fun i hi => ?_, fun i => ?_⟩
  · have := (ba.other k hk h).add j (.release v) (msgOf g C (m j) j c key.1.2 0 (.release v)) nofun nofun
    exact ⟨this.list, this.number, (update_of_ne hk ..).trans this.released, this.asked⟩
  · by_cases e : i = j
    · subst e
      rw [if_pos (by simp)]
      intro ch
      exact ⟨by rw [viewAt_seen (by simp)]; exact (congrFun (congrFun (s1 ch).lists i) _).trans (by simp [v, c, chalsOf]), (congrFun (s1 ch).mark i).trans lj.2⟩
    · have := lo i hi
      simpa only [List.mem_append, List.mem_singleton, e, or_false, Local, Stock.on, (s4 i e).1, (s4 i e).2] using this
  · simp only [Tally.add, update_self]
    rcases List.mem_append.1 hi with hi | hi
    · exact (update_of_ne (fun e : i = j => hd (e ▸ hi)) ..).trans (m2 i hi)
    · obtain rfl := List.mem_singleton.1 hi; exact update_self ..
  · simp only [update_self, show T.released l.coin i = _ from re i]
    by_cases x : Released v i <;> simp [x]

end LargeTables.Wire.Calm
