import Pingo.Game.Inner.Attempts.OpensForm
import Pingo.Game.Inner.Attempts.Keep

/-! # Pingo: the call opens keeps the relation -/
noncomputable section
namespace JointTest.Test.Clean
open Common Function Classical
variable {T : Test} (A : Mat) (z : T.Clean) {i i' : T.Member} (d : (Chal → PMF ℤ) × Pair)
theorem opened_self : (z.opened A i d).images i ≠ none ∧ (z.opened A i d).nonce i = d.2 ∧ (z.opened A i d).law i = d.1 := by
  simp [opened]
theorem opened_ne (h : i' ≠ i) : (z.opened A i d).images i' = z.images i' ∧ (z.opened A i d).nonce i' = z.nonce i' ∧
    (z.opened A i d).law i' = z.law i' := by simp [opened, h]
end JointTest.Test.Clean
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {L : Layout Γ} {pid : Dig} {b : Serial} {ct : Dig} {j : Place Γ}
  {last : Option (Bytes × Cells)} {W : Serial → Γ.tw.W} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {v : Drawn L}

theorem kept_get {X : Type} (get : St Γ → X) (h : ∀ s i a, get (s.keep pid b (up L i) j a) = get s) (v) :
    get (kept L pid b j s v) = get s := fold_miss _ (fun _ _ _ => h ..) s
theorem left_get {X : Type} (get : St Γ → X) (h : ∀ s i a, get (s.keep pid b (up L i) j a) = get s)
    (h' : ∀ (s : St Γ) p m, get { s with pick := p, msgs := m } = get s) : get (leftAfter G l L pid b j last W s v) = get s := by
  cases last
  · exact kept_get get h _
  · exact (h' ..).trans (kept_get get h _)
theorem left_hit (i) : (leftAfter G l L pid b j last W s v).late pid b (up L i) j = some (v i).1 := by
  cases last <;> exact kept_hit ..
theorem left_miss {pid' b' k j'} (n : (pid', b', j') ≠ (pid, b, j)) :
    (leftAfter G l L pid b j last W s v).late pid' b' k j' = s.late pid' b' k j' :=
  left_get (·.late pid' b' k j') (fun _ _ _ => if_neg fun q => n (by cases q; rfl)) fun _ _ _ => rfl
theorem left_pick : (leftAfter G l L pid b j last W s v).pick = if last.isSome then picks G l L pid b j W v s.pick else s.pick := by
  cases last
  · exact kept_get (·.pick) (fun _ _ _ => rfl) _
  · exact congrArg (picks G l L pid b j W v) (kept_get (·.pick) (fun _ _ _ => rfl) _)
theorem left_msgs : (leftAfter G l L pid b j last W s v).msgs = last.elim [] (fun y => [y.1]) ++ s.msgs := by
  cases last
  · exact kept_get (·.msgs) (fun _ _ _ => rfl) _
  · exact congrArg (_ :: ·) (kept_get (·.msgs) (fun _ _ _ => rfl) _)
theorem core_hit (i) : (coreAfter G L pid b j last u c v).1 (number u L pid b (up L i)) =
    some (slotAfter G last (L.S j) (c.slot (number u L pid b (up L i)) (G.team L b)) (v i)) :=
  fold_hit (get := fun c' : G.T.Core => c'.1 (number u L pid b (up L i))) (i := i) (fun _ => update_self ..)
    (fun _ e _ => update_of_ne (fun q => e (number_up u q).symm) ..) _ (List.mem_finRange i) c
theorem core_miss {n} (h : ∀ i, n ≠ number u L pid b (up L i)) : (coreAfter G L pid b j last u c v).1 n = c.1 n :=
  fold_miss (get := fun c' : G.T.Core => c'.1 n) _ (fun i _ _ => update_of_ne (h i) ..) c
theorem core_count : (coreAfter G L pid b j last u c v).2.1 = c.2.1 :=
  by unfold coreAfter; refine fold_miss (get := fun c' : G.T.Core => c'.2.1) _ ?_ c; exact fun _ _ _ => rfl
theorem core_msgs : ∀ m ∈ (coreAfter G L pid b j last u c v).2.2, m ∈ last.elim [] (fun y => [y.1]) ++ c.2.2 :=
  List.foldlRecOn (motive := fun c' : G.T.Core => ∀ m ∈ c'.2.2, m ∈ last.elim [] (fun y => [y.1]) ++ c.2.2) _ _
    (fun _ => List.mem_append_right _) fun _ h _ _ m hm => (List.mem_append.1 hm).elim (List.mem_append_left _) (h m)

/-- The attempts of the block in which `j` opens. -/
theorem Match.opens {T pick z y} {i : Fin L.size.val} (M : Match G l s L pid b (up L i) z) (h : l.Legal G.C)
    (ok : l.Allows G.C T pick (.opens ct j last)) (e : l.place ct = some (pid, b, L)) (ac : Γ.Active b j) (hj : L.S j ∉ G.C) :
    Match G (⟨.opens ct j last, y⟩ :: l) (leftAfter G l L pid b j last W s v) L pid b (up L i) (slotAfter G last (L.S j) z (v i)) := by
  obtain ⟨-, w, e', no, -, all⟩ := id ok
  cases e'.symm.trans e
  have op j' : Opened (⟨.opens ct j last, y⟩ :: l) pid b j' ↔ l.Opened pid b j' ∨ j' = j :=
    (ok.opened_iff h).trans (or_congr_right ⟨fun ⟨_, _, _, q, _⟩ => by cases q; rfl, fun q => ⟨ct, L, last, by rw [q], e⟩⟩)
  have un : l.scored pid b (up L i) j = none := by_contra fun q => no (scored_backed h q).2.1
  have nc : ¬ Closed l pid b := fun cl => no (cl.opened h (place_layout e) hj ac)
  have sc j' : Ledger.scored (⟨.opens ct j last, y⟩ :: l) pid b (up L i) j' = l.scored pid b (up L i) j' := rfl
  have tp : (leftAfter G l L pid b j last W s v).tapes = s.tapes := left_get (·.tapes) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have lk : (leftAfter G l L pid b j last W s v).locks = s.locks := left_get (·.locks) (fun _ _ _ => rfl) fun _ _ _ => rfl
  let z' := z.opened G.k.1.2 (L.S j) (heldAs G (L.S j) z.team.1 (v i).1)
  have same : let x := slotAfter G last (L.S j) z (v i)
      x.team = z.team ∧ x.tossed = z.tossed ∧ x.images = z'.images ∧ x.scored = z.scored ∧ x.nonce = z'.nonce ∧ x.law = z'.law ∧
        x.score = z.score ∧ x.released = z.released := by cases last <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := same
  have ne {j'} (q : j' ≠ j) := Test.Clean.opened_ne G.k.1.2 z (heldAs G (L.S j) z.team.1 (v i).1) (L.S.injective.ne q)
  have self := Test.Clean.opened_self G.k.1.2 z (i := L.S j) (heldAs G (L.S j) z.team.1 (v i).1)
  refine ⟨e₁.trans M.team, by rw [e₂, tp]; exact M.tossed, fun j' => ?_, ?_, fun j' => by rw [e₄, sc, M.scored], fun j' o => ?_,
    fun q => (q j ac hj un).elim, fun q => ?_⟩
  · rw [e₃, op]
    by_cases q : j' = j
    · subst q; exact iff_of_true self.1 (.inr rfl)
    · rw [(ne q).1, M.images, or_iff_left q]
  · rcases last with _ | m
    · rw [if_neg fun cl => ((closed_iff ok h).1 cl).elim nc fun ⟨_, _, _, _, q, _⟩ => by cases q]
      exact M.closed.trans (if_neg nc)
    · rw [if_pos ((closed_iff ok h).2 (.inr ⟨_, _, _, _, rfl, e⟩)), left_pick]
      refine congrArg some (Prod.ext ?_ (eq_true fun i' hi n => ?_))
      · simp only [Option.isSome_some, if_true, picks, update_self, spread, Fin.val_castLE, i.2, dif_pos]; rfl
      · rw [M.team] at hi
        obtain ⟨p, ap, rfl⟩ := mem_team.1 (mem_sdiff.1 hi).1
        exact (M.images p).2 (((all rfl).2 p (mem_sdiff.1 hi).2).2 ap fun q => n (q ▸ rfl))
  · rw [e₅, e₆, e₇, sc]
    by_cases q : j' = j
    · subst q
      refine ⟨_, left_hit i, self.2.1, fun _ x => ?_, fun q => (q un).elim⟩
      rw [self.2.2, M.team]; rfl
    · rw [(ne q).2.1, (ne q).2.2, left_miss fun f => q (by cases f; rfl)]
      exact M.late j' (((op j').1 o).resolve_right q)
  · obtain ⟨vw, x, f, g, n⟩ := M.released (e₈ ▸ q)
    exact ⟨vw, x, f, g, lk ▸ n⟩

theorem joined_opens (G : Setting Γ) (ct j last) : Joined G (.opens ct j last) := fun l s u c a r t K ok => by
  obtain ⟨⟨x, rep⟩, ⟨pid, b, L⟩, e, no, -, all⟩ := id ok
  have h := K.legal
  replace e : l.place ct = some (pid, b, L) := e
  have lay : l.layout pid = some L := place_layout e
  have hb : b < L.blocks := by
    obtain ⟨L', f, hb⟩ := h.backed (place_mem e); cases f.symm.trans e; exact hb
  have ac : Γ.Active b j := h.reply_active e rep
  have hj : L.S j ∉ G.C := h.bind_honest e (h.backed rep).1
  obtain ⟨W, hW⟩ : ∃ W : Serial → Γ.tw.W, ∀ k < L.size, l.twist pid b k j = some (W k) := by
    refine ⟨fun k => (l.twist pid b k j).getD (Classical.arbitrary _), fun k hk => ?_⟩
    obtain ⟨-, w, f, -, q, -⟩ := h.backed rep; cases f.symm.trans e
    obtain ⟨w, q⟩ := Option.ne_none_iff_exists'.1 (q k hk); simp only [q, Option.getD_some]
  have nc : ¬ Closed l pid b := fun cl => no (cl.opened h lay hj ac)
  rw [left_eq last e hW, right_eq last e hW u c t fun k hk => ?_]
  swap
  · have M := K.slots pid L b k lay hb hk
    have crew : L.S j ∈ G.T.crew (c.slot (number u L pid b k) (G.team L b)).team := by
      rw [M.team]; exact mem_sdiff.2 ⟨place_mem_team.2 ac, hj⟩
    have img : (c.slot (number u L pid b k) (G.team L b)).images (L.S j) = none := by_contra fun q => no ((M.images j).1 q)
    refine ⟨(K.number_lt lay hb hk).2, M.team, ?_⟩
    rcases last with _ | y
    · exact ⟨crew, img⟩
    · refine ⟨crew, img, ?_, M.closed.trans (if_neg nc)⟩
      rw [M.tossed]; simpa using (all rfl).1 k hk
  refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
  rintro ⟨v, t'⟩ _ rfl
  have get {X : Type} (get : St Γ → X) (q) (q') := left_get (G := G) (l := l) (L := L) (pid := pid) (b := b) (j := j) (last := last)
    (W := W) (s := s) (v := v) get q q'
  have tp := get (·.tapes) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have lk := get (·.locks) (fun _ _ _ => rfl) fun _ _ _ => rfl
  refine ⟨rfl, rfl, ?_⟩
  show Link G (⟨.opens ct j last, answer G l L pid b ct j W v⟩ :: l) (leftAfter G l L pid b j last W s v)
    (if last.isSome then { u with pick := picks G l L pid b j W v u.pick } else u) (coreAfter G L pid b j last u c v) a r
  refine Link.next (a := a) K ok nofun ⟨tp, by cases last <;> rfl⟩
    ⟨get (·.hid) (fun _ _ _ => rfl) fun _ _ _ => rfl, by cases last <;> rfl⟩ ?_ ?_ ?_ ?_ (fun m hm => ?_) (by cases last <;> exact ⟨rfl, rfl⟩)
    (fun n hn => ?_) (fun pid' L' b' k lay' hb' hk => ?_) (fun vw q => .inl (lk ▸ q)) ?_ (fun vw j' z pid' b' L' m f g => ⟨?_, ?_⟩) nofun
  · rw [left_pick, ← K.pick]; cases last <;> rfl
  · rw [get (·.key) (fun _ _ _ => rfl) fun _ _ _ => rfl, ← K.key]; cases last <;> rfl
  · rw [lk, ← K.lock]; cases last <;> rfl
  · rw [get (·.bad) (fun _ _ _ => rfl) fun _ _ _ => rfl]; exact K.good
  · rw [left_msgs]
    exact List.mem_append.2 ((List.mem_append.1 (core_msgs m hm)).imp_right (K.msgs m))
  · rw [core_miss fun i q => absurd (K.number_lt (k := up L i) lay hb i.2).1 (q ▸ not_lt.2 hn)]; exact K.fresh n hn
  · have M := K.slots pid' L' b' k lay' hb' hk
    by_cases q : pid' = pid ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := q; cases lay'.symm.trans lay
      have := M.opens (i := ⟨k, hk⟩) (W := W) (v := v) (y := answer G l L pid' b' ct j W v) h ok e ac hj
      have hit : Test.Core.slot (coreAfter G L pid' b' j last u c v) (number u L pid' b' k) (G.team L b') =
          slotAfter G last (L.S j) (c.slot (number u L pid' b' k) (G.team L b')) (v ⟨k, hk⟩) :=
        congrArg (fun o : Option G.T.Clean => o.getD { team := G.team L b' })
          (core_hit (G := G) (pid := pid') (b := b') (j := j) (last := last) (u := u) (c := c) (v := v) ⟨k, hk⟩)
      rwa [hit]
    · have same : Test.Core.slot (coreAfter G L pid b j last u c v) (number u L' pid' b' k) (G.team L' b') =
          c.slot (number u L' pid' b' k) (G.team L' b') := by
        rw [Test.Core.slot, core_miss fun i f => q ((K.number_inj lay' hb' hk lay hb (k' := up L i) i.2 f).imp_right (·.2.1))]; rfl
      rw [same]
      refine M.keep h ok ⟨nofun, fun _ _ _ _ f g => q ?_, nofun, fun _ => got_skip nofun, ?_, fun _ => left_miss fun f => q ?_⟩ tp
        fun vw n => lk ▸ n
      · cases f; cases g.symm.trans e; exact ⟨rfl, rfl⟩
      · rw [left_pick]; split_ifs
        · by_cases p : pid' = pid
          · subst p; rw [picks, update_self, update_of_ne fun f => q ⟨rfl, f⟩]
          · rw [picks, update_of_ne p]
        · rfl
      · cases f; exact ⟨rfl, rfl⟩
  · rw [core_count, lk]; exact K.count
  · exact congrFun₂ (get (·.value) (fun _ _ _ => rfl) fun _ _ _ => rfl) vw j'
  · simp only [St.nonce, Nat.reduceLT, if_false]
    rw [left_miss fun p => no (by cases p; exact (scored_backed h (respond_scored h m f g)).2.1)]
end Pingo.Game.Attempts
