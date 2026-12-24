import Refine.SeedEngineFirm.Proof.Honest.Gap.Seen
/-! # The steps of a dealer, read on the table -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Whole (Keys Joint Sends Blind)
open Refine.SeedEngineFirm.Desk (shownAt)
open LinkRun (sums_congr enterN_at enterK_at nu_apart leaves_congr rows_other rows_congr)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x y z : ℕ → Member} {r j : ℕ} {m : ℕ → Bytes} {d : Dealer} {a : Mem}
  {Y : Linked} {g : Bytes} {χ : ℕ → Expo}

/-! ## Places of one sender -/
theorem list_facts (F : Framed P) (D : DealerOk P d) : let n := d.depth.val * (d.depth.val + 1); let s := step P d.list.val
    IsWire P (listMask P d) .K n ∧ IsWire P (listWire P d) .K n ∧ (node P (listWire P d)).op = .Shown ∧ (∃ G i, (node P (listMask P d)).op = .Drawn G i) ∧
    d.owner.val < 32 ∧ s.senders.val = 2 ^ d.owner.val ∧ ∀ x : Party, x.plan = P →
      x.part d.list.val = (x.mem.values (listWire P d)).sub (x.mem.values (listMask P d)) := by
  obtain ⟨lt, kind, ring, count⟩ := D.list
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, ho, -, -, -, -, ok⟩ := F.steps _ lt
  simp only [kind] at ok
  obtain ⟨a1, a2, -, a, o, u, ea, eo, eu, op, -⟩ := ok
  have e1 : listMask P d = a.val := by rw [listMask, ea]; rfl
  have e2 : listWire P d = o.val := by rw [listWire, eo]; rfl
  rw [e1, e2, ← ring, ← count]
  refine ⟨(hm a ea).1, ho o eo, op, (hm a ea).2.resolve_right fun ⟨b, e⟩ => ?_, a1, a2, fun x e => by simp only [Party.part, e, kind, ea, eo, Option.elim]⟩
  have := (F.nodes _ (hm a ea).1.1).2.2.2.2
  rw [e] at this
  exact nomatch (ring.symm.trans (hm a ea).1.2.1.symm).trans this.1
theorem owner_in (F : Framed P) (D : DealerOk P d) : d.owner.val ∈ members (preparers P) :=
  let h := (list_facts F D).2.2.2.2
  SeedEngine.Proof.mem_members.2 ⟨h.1, F.sender_prepares D.list.1 (by simp [Batch.Sends, h.2.1])⟩
theorem as_owner (B : BatchOk P) (hd : d ∈ dealers P) (f : Mem → Dealer → Mem) (a : Mem) : asDealer P d.owner.val f a = f a d := by
  rw [asDealer, Joined.filter_one (fun d : Dealer => d.owner.val) (by
    simpa [List.map_map, Function.comp_def] using B.dealers.1.map (f := (·.val)) fun _ _ => UScalar.eq_of_val_eq) hd]
  rfl
theorem lone_shows (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Keys k P) (C : Joint aes k P x) (S : Sends aes k T P r x z y m)
    {p} (hp : p ∈ places P (r + 1)) (lp : p < P.steps.val.length) (kind : (step P p).kind ≠ .Kept ∧ (step P p).kind ≠ .Open) (hj : j < 32)
    (hs : (step P p).senders.val = 2 ^ j) (val : Values (step P p).ring (step P p).count.val ((z j).part p)) :
    decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) (r + 1) p) = some ((z j).part p) := by
  have F := C.firm.toFramed
  have one : listed (step P p).senders.val = [j] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (listed_nodup _) (List.nodup_singleton _)).2 fun l => ?_)
    rw [mem_listed, hs, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
    exact ⟨fun c => c.2.symm, fun c => ⟨c ▸ hj, c.symm⟩⟩
  refine Round.place_shows S.all hp (Relay.unpacked_of_kind F lp kind.1 kind.2) ?_ fun l hl => ?_
  · rw [Worth, if_neg (not_or.2 kind)]
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [← listed_toFinset, one, List.mem_toFinset, List.mem_singleton] at hl
      exact hl ▸ val
    · rw [partSum, one]
      exact ((Round.Values.told (m := deg P) val (F.sized lp).ring).has F.degree).zero_add.symm
  · have := (vector_length W A L (K.2 l hl) (C.each l hl).1 (S.all.state l hl).2.2.1 (S.all.sent l hl).1 (S.each l hl).1).2
    rwa [(C.each l hl).2.1, (C.each l hl).2.2, (S.all.state l hl).2.1] at this

/-! ## The four steps -/
theorem free {w r} (h : StandsBy P w r) : ¬ Blind P w := not_blind h.2.2.2
theorem leaf_of {u} (hu : u ∈ d.sums.val) : u.nu_bits.val ∈ leafWires P d ∧ u.quotients.val ∈ leafWires P d ∧ u.nu.val ∈ nuWires d :=
  ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, by simp⟩), List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, by simp⟩), List.mem_map_of_mem hu⟩
theorem start_at (D : DealerOk P d) (c : ∀ w, ((enterN a d).values w).There → (enterN a d).values w = T.values w)
    (n : ∀ w ∈ nuWires d, (a.values w).There) : ∀ u ∈ d.sums.val, T.values u.nu_bits.val = bitsOfN T.mem u := fun u hu => by
  obtain ⟨e1, e2⟩ := enterN_at D a u hu
  have := e1.symm.trans (c _ (e1 ▸ n _ (leaf_of (P := P) hu).2.2))
  rw [← c _ (by rw [e2]; nofun), e2, bitsOfN, bitsOfN]
  simp only [nuAt, this]
  rfl
variable {l : Link} (F : FirmOk P) (hl : l ∈ P.link) (R : Slotted P) (hd : d ∈ dealers P)
include F hl R hd
theorem sums_at (c : ∀ w, ¬ Blind P w → ((enterK P Y a d).values w).There → (enterK P Y a d).values w = T.values w)
    (n : ∀ w ∈ nuWires d ++ numberWires P d, (a.values w).There) : ∀ u ∈ d.sums.val,
      T.values u.quotients.val = bitsOfK P Y T.mem d u ∧ (enterK P Y a d).handed u.gaps.val = noteOf P Y T.mem d u := fun u hu => by
  have D := (link_ok F hl).dealers d hd
  obtain ⟨f1, f2, f3, -⟩ := ((batch_of F (in_batch F hl)).flow.link l hl).2.2.2.2 d hd
  obtain ⟨e1, e2⟩ := enterK_at D (R.link.2.2 d hd).1 Y a
  have old {w r} (s : StandsBy P w r) (ne : ∀ u ∈ d.sums.val, w ≠ u.quotients.val) (t : (a.values w).There) : a.values w = T.mem.values w :=
    (e1 w ne).symm.trans (c w (free s) (e1 w ne ▸ t))
  have nu := (leaf_of (P := P) hu).2.2
  have e := sums_congr (P := P) (d := d) (y := Y) (u := u) (old (f1 _ nu).1 (fun v hv => (nu_apart D hu hv).2) (n _ (List.mem_append_left _ nu)))
    fun w hw => old (f2 w hw) (fun v hv q => (R.link.2.2 d hd).1 v hv (q ▸ hw)) (n _ (List.mem_append_right _ hw))
  exact ⟨by rw [← c _ (free (f3 _ (leaf_of hu).2.1)) (by rw [(e2 u hu).1]; nofun), (e2 u hu).1, e.1], (e2 u hu).2.trans e.2⟩
omit R in
theorem list_at (c : ∀ w, ¬ Blind P w → ((enterList P Y g χ a d).values w).There → (enterList P Y g χ a d).values w = T.values w)
    (n : ∀ w ∈ listMask P d :: leafWires P d, (a.values w).There) : let b := enterList P Y g χ a d
      T.values (listWire P d) = (enterList P Y g χ T.mem d).values (listWire P d) ∧ (∀ w ∈ [listWire P d, listMask P d], (b.values w).There ∧
        b.values w = T.values w) := by
  have L := link_ok F hl
  have D := L.dealers d hd
  have B := batch_of F (in_batch F hl)
  obtain ⟨-, -, f3, -⟩ := (B.flow.link l hl).2.2.2.2 d hd
  obtain ⟨wm, ww, sh, ⟨G, i, dr⟩, -⟩ := list_facts F.toFramed D
  have old {w} (s : ¬ Blind P w) (ne : w ≠ listWire P d) (t : (a.values w).There) : ((enterList P Y g χ a d).values w).There ∧
      (enterList P Y g χ a d).values w = T.values w ∧ a.values w = T.mem.values w :=
    have e : (enterList P Y g χ a d).values w = a.values w := update_of_ne ne ..
    ⟨e ▸ t, c w s (e ▸ t), e.symm.trans (c w s (e ▸ t))⟩
  have mask := old (not_blind fun _ _ _ => by
    obtain ⟨a, o, ea, -⟩ := Safe.masked_of (F.steps _ D.list.1) (.inr ⟨_, D.list.2.1⟩)
    rw [listMask, ea] at dr ⊢
    exact .inr ((B.flow.masks _ D.list.1 a ea).1.resolve_right fun ⟨⟨_, e⟩, _⟩ => nomatch e.symm.trans dr))
    (fun e => by rw [e, sh] at dr; cases dr) (n _ List.mem_cons_self)
  have t : ((enterList P Y g χ a d).values (listWire P d)).There := by simp only [enterList, update_self]; nofun
  have e := c _ (not_blind fun _ _ e => by simp [sh] at e) t
  refine ⟨?_, List.forall_mem_cons.2 ⟨⟨t, e⟩, List.forall_mem_singleton.2 ⟨mask.1, mask.2.1⟩⟩⟩
  rw [← e]
  simp only [enterList, update_self, mask.2.2]
  rw [leaves_congr fun w hw => (old (free (f3 w hw)) (fun q => ?_) (n _ (List.mem_cons_of_mem _ hw))).2.2]
  obtain ⟨_, i⟩ := Link.leaf_is L D hw
  rw [q] at i
  exact nomatch i.2.1.symm.trans ww.2.1
theorem rows_at (c : Cover T P j (Batch.rowsOf P Y g χ a)) (n : (replyAt P a d.list.val).There ∧ (∀ u ∈ d.sums.val, (replyAt P a u.gaps.val).There) ∧
    ∀ w ∈ listWire P d :: leafWires P d, (a.points w).There) : ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val],
      T.points j w = (Batch.rowsOf P Y g χ (pointsOf T j)).points w := fun w hw => by
  have L := link_ok F hl
  have D := L.dealers d hd
  obtain ⟨-, -, f3, -⟩ := ((batch_of F (in_batch F hl)).flow.link l hl).2.2.2.2 d hd
  have row {e} (he : e ∈ dealers P) {w} (hw : w ∈ [e.left.val, e.right.val, e.claims.val, e.last.val]) : (node P w).op = .Given ∧ (node P w).ring = .K := by
    have D := (L.dealers e he).rows
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [⟨D.1.2, D.1.1.2.1⟩, ⟨D.2.1.2, D.2.1.1.2.1⟩, ⟨D.2.2.1.2, D.2.2.1.1.2.1⟩, ⟨D.2.2.2.2, D.2.2.2.1.2.1⟩]
  have sh := (list_facts F.toFramed D).2.2.1
  rw [← rows_congr R.link.1 hd (a := a) (b := pointsOf T j) (fun u hu => ?_) (fun u hu => c.shown (n.2.1 u hu)) (c.shown n.1) w hw]
  · refine (c.points w (not_blind fun _ _ e => by simp [(row hd hw).1] at e) ?_).symm
    obtain ⟨e1, e2, e3, e4⟩ := Joined.rows_at (y := Y) (g := g) (χ := χ) R.link.1 hd a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [e1 ▸ nofun, e2 ▸ nofun, e3 ▸ nofun, e4 ▸ nofun]
  have e : (Batch.rowsOf P Y g χ a).points u = a.points u := rows_other fun e he q => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact nomatch sh.symm.trans (row he q).1
    · obtain ⟨_, i⟩ := Link.leaf_is L D hu
      exact nomatch i.2.1.symm.trans (row he q).2
  refine e.symm.trans (c.points u ?_ (e ▸ n.2.2 u hu))
  rcases List.mem_cons.1 hu with rfl | hu
  exacts [not_blind fun _ _ e => by simp [sh] at e, free (f3 u hu)]

end Refine.SeedEngineFirm.Honest.Gap
