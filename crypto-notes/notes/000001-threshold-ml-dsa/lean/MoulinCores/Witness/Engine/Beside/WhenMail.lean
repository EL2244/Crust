import MoulinCores.Witness.Engine.Beside.WhenSides
import MoulinCores.Witness.Engine.Beside.WhenTruth
import MoulinCores.Proof.Engine.Rules

/-! # Three batches on both sides, on all paths -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Proof.Honest (msg_free mix_join)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {c : p.Crew} {write : ℕ → (F.setting C C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V}
  {hash : (z : (F.setting C C').Hash) → Hash.Ans _ z} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key}
  {M : F.Home ∅ C'} {s : F.Home C C'} {o u : (F.setting C C').Real} {k : Program} {n m : ℕ} {g : F.Dg} {hid : (F.setting C C').Table}

theorem all_game {β γ : Type} {S : Finset p.Party} (x : p.Party → F.Turn (F.Mail C C')) (hx : ∀ j, mover (.inr (x j)) = some j)
    (f : β → (j : p.Party) → Shows F C C' (.inr (x j)) → β) (l : List p.Party) (b : β) (q : β → F.MailPlayer C C' γ) (y : Own F C C') (z) {Ψ}
    (a : Meet true (lawWith (onMail X N hash H T key) ((S \ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b) z) fun r =>
      Meet true (lawWith (both X N hash H T key) (l.foldlM (fun t j => f t j <$> mail (.inr (x j))) r.1 >>= q) (y, r.2)) Ψ) :
    Meet true (lawWith (both X N hash H T key) (((S \ C).toList ++ l).foldlM (fun t j => f t j <$> mail (.inr (x j))) b >>= q) (y, z)) Ψ := by
  rw [List.foldlM_append, LawfulMonad.bind_assoc, lawWith_seq]
  erw [lift_fold (h := onMail X N hash H T key) (y, ·) _ (fun t j => f t j <$> mail (.inr (x j))) fun b j hj z => lift_ask (y, ·)
    (both_game fun i hi e => (mem_sdiff.1 (mem_toList.1 hj)).2 (Option.some.inj ((hx j).symm.trans e) ▸ hi)) _]
  exact .bind (.map a)
theorem all_own {β γ : Type} {S : Finset p.Party} (x : p.Party → F.Turn (F.Mail C C')) (hx : ∀ j, mover (.inr (x j)) = some j)
    (f : β → (j : p.Party) → Shows F C C' (.inr (x j)) → β) (b : β) (q : β → F.MailPlayer C C' γ) (y : Own F C C') {Ψ}
    (a : Meet true (lawWith (onOwn X N hash H T key s.desk) ((S ∩ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b) y) fun r =>
      Meet true (lawWith (both X N hash H T key) (q r.1) (r.2, s, u)) Ψ) :
    Meet true (lawWith (both X N hash H T key) ((S ∩ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b >>= q) (y, s, u)) Ψ := by
  rw [lawWith_seq]
  erw [lift_fold (h := onOwn X N hash H T key s.desk) (·, s, u) _ (fun t j => f t j <$> mail (.inr (x j))) fun b j hj z => lift_ask (·, s, u)
    (both_own (mem_inter.1 (mem_toList.1 hj)).2 (hx j)) _]
  exact .bind (.map a)
theorem all_both {γ : Type} {S : Finset p.Party} (a : γ) (y : Own F C C') (z) {Ψ}
    (h : Meet true (lawWith (onMail X N hash H T key) ((S \ C).toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) z) fun r =>
      Meet true (lawWith (onOwn X N hash H T key r.2.1.desk) ((S ∩ C).toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) y)
        fun r' => Ψ (a, r'.2, r.2)) :
    Meet true (lawWith (both X N hash H T key) (((inOrder C S).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) >>= fun _ => pure a) (y, z)) Ψ := by
  rw [inOrder, List.forM_eq_forM, List.forM_append, ← List.forM_eq_forM, LawfulMonad.bind_assoc, lawWith_seq]
  erw [lift_for (h := onMail X N hash H T key) (y, ·) _ _ fun j hj z => lift_drop (y, ·)
    (both_game fun i hi e => (mem_sdiff.1 (mem_toList.1 hj)).2 (Option.some.inj e ▸ hi))]
  refine .bind (.map (h.mono fun r _ h => ?_))
  rw [lawWith_seq]
  erw [lift_for (h := onOwn X N hash H T key r.2.1.desk) (·, r.2.1, r.2.2) _ _ fun j hj z => lift_drop (·, r.2.1, r.2.2)
    (both_own (mem_inter.1 (mem_toList.1 hj)).2 rfl)]
  exact .bind (.map (h.mono fun _ _ h => .ret h))

variable (X c write lead back hash key k n g hid) in
/-- All preparers have joined batch `n` under the name `t.1`, with the private values `w`. -/
def Mid (M : F.Home ∅ C') (o : (F.setting C C').Real) (s : F.Home C C') (u : (F.setting C C').Real) (w : p.Party → F.Index → Vec 6 Fq)
    (t : F.Dg × (p.Party → p.Party → F.Mac)) (z : Own F C C' × F.Home C C' × (F.setting C C').Real) : Prop :=
  ∃ salt b₁ b₁', (z.2.2.hid = u.hid ∧ z.2.2.known = u.known ∧ z.2.2.store = u.store) ∧ (z.1.2.hid = o.hid ∧ z.1.2.known = o.known ∧ z.1.2.store = o.store) ∧
    (∀ j ∈ F.preparers c \ C, b₁ j = n + 1 ∧ z.2.2.count j = n + 1) ∧ (∀ j ∈ F.preparers c ∩ C, b₁' j = n + 1 ∧ z.1.2.count j = n + 1) ∧
    (∀ j ∈ F.preparers c, (if j ∈ C then z.1.2 else z.2.2).runs j (n + 1) = .joining ((truePlan X c write lead back key k g w).live salt j ⟨t.1, []⟩) ∧
      ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = (hid.mix (blank F C C')).join t.1 j v) ∧
    Entered (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) { s with salts := b₁ } (F.preparers c \ C).toList z.2.1 ∧
    Entered (order c k g salt) n (reqOf F c k ((M.batch g).getD n)) { M with salts := b₁' } (F.preparers c ∩ C).toList z.1.1 ∧
    t.1 = hash (.name (.inl (order c k g salt)))
theorem joins {γ : Type} (J : Joined X m) (plain : F.tagged = false) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (h : Wait c key n hid M o s u)
    (new : (∀ x ∈ s.orders, x.program ≠ k) ∧ ∀ x ∈ M.orders, x.program ≠ k)
    (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries ∧ M.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → y.batch < n ∧ (∀ j ∈ p.signers c \ C, s.desk.book.Free j c y) ∧
      ∀ j ∈ p.signers c ∩ C, M.desk.book.Free j c y)
    {f : F.Dg × (p.Party → p.Party → F.Mac) → F.MailPlayer C C' γ} {Ψ}
    (next : ∀ w t z, Mid X c write lead back hash key k n g hid M o s u w t z → Meet true (lawWith (both X N hash H T key) (f t) z) Ψ) :
    Meet true (lawWith (both X N hash H T key) (do
      let salt ← (inOrder C (F.preparers c)).foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g
      let b ← (inOrder C (F.preparers c)).foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
        mail (.inr (.start j (.inl (order c k g salt))))) (g, 0)
      f b) ((M, o), s, u)) Ψ := by
  have roles := J.frame.roles c
  have hC : C ⊆ C'.1 := J.setting.within
  have ne := honest_signer (c := c) J
  obtain ⟨h, h', hb⟩ := h
  refine all_game .draw (fun _ => rfl) (fun t j (a : Option F.Dg) => update t j (a.getD g)) _ _ _ _ _
    ((drawsAll (g := g) (fun j hj u' e => draw_game (mem_sdiff.1 hj).2 (by rw [e, h.known.2.1]; rfl)) (by simp [h.keyed.1]) h.counts _).mono
      fun ⟨salt₁, x⟩ _ ⟨b₁, b₂, d, e, hx, _, hd⟩ => ?_)
  dsimp only at hx hd ⊢
  subst hx
  refine all_own .draw (fun _ => rfl) (fun t j (a : Option F.Dg) => update t j (a.getD g)) _ _ _
    ((drawsAll (g := g) (fun j _ u' _ => draw_own j) (by simp [h'.keyed.1]) h'.counts _).mono fun ⟨salt, x⟩ _ ⟨b₁', b₂', d', e', hx, out, hd'⟩ => ?_)
  dsimp only at hx hd' out ⊢
  subst hx
  have apart (j) (hj : j ∈ F.preparers c \ C) : j ∉ F.preparers c ∩ C := fun z => (mem_sdiff.1 hj).2 (mem_inter.1 z).2
  refine all_game (fun j => .start j (.inl (order c k g salt))) (fun _ => rfl)
    (fun (t : F.Dg × (p.Party → p.Party → F.Mac)) j (a : Option (F.Dg × (p.Party → F.Mac))) => a.elim t fun y => (y.1, update t.2 j y.2)) _ _ _ _ _
    ((all_starts (key := key) (write := write) (lead := lead) (back := back) plain most lay h sdiff_subset sdiff_disjoint new.1 room.1
      (fun j hj hj' y hy => ⟨(free y hy).2.1 j (mem_sdiff.2 ⟨hj', (mem_sdiff.1 hj).2⟩), (free y hy).1⟩) rfl (fun _ _ _ _ => lawWith_call ..)
      ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun j hj => by rw [out j (apart j hj)]; exact hd j hj) _ 0).mono
      fun ⟨t₁, s₂, u₂⟩ _ ⟨w₁, _, ⟨d₁, ru, hu, hru⟩, hr₁, mc, jn⟩ => ?_)
  dsimp only at hu hru mc jn ⊢
  refine all_own (fun j => .start j (.inl (order c k g salt))) (fun _ => rfl)
    (fun (t : F.Dg × (p.Party → p.Party → F.Mac)) j (a : Option (F.Dg × (p.Party → F.Mac))) => a.elim t fun y => (y.1, update t.2 j y.2)) _ _ _
    ((all_starts (key := key) (write := write) (lead := lead) (back := back) plain most lay h' inter_subset_left (disjoint_empty_right _) new.2 room.2
      (fun j hj hj' y hy => by rw [hb ⟨j, mem_inter.2 ⟨hj', (mem_inter.1 hj).2⟩⟩] at hy; exact ⟨(free y hy).2.2 j (mem_inter.2 ⟨hj', (mem_inter.1 hj).2⟩), (free y hy).1⟩) rfl
      (fun _ _ _ _ => lawWith_call ..) ⟨fun _ => rfl, fun j hj => (at_corrupt hC (mem_inter.1 hj).2).symm⟩ hd' _ w₁).mono
      fun ⟨t, M₂, o₂⟩ _ ⟨w, kept, ⟨d₂, ru', ho, hru'⟩, hr, mc', jn'⟩ => ?_)
  dsimp only at kept ho hru' hr mc' jn' ⊢
  replace hr := hr (.inr (hr₁ (.inl (ne.mono (sdiff_subset_sdiff roles.1 subset_rfl)))))
  refine next w t _ ⟨salt, b₁, b₁', by subst hu; exact ⟨rfl, rfl, rfl⟩, by subst ho; exact ⟨rfl, rfl, rfl⟩,
    fun j hj => ⟨(hd j hj).1, by subst hu; exact (hd j hj).2.1⟩, fun j hj => ⟨(hd' j hj).1, by subst ho; exact (hd' j hj).2.1⟩, fun j hj => ?_, jn, jn', hr⟩
  rw [hr]
  by_cases y : j ∈ C
  · refine ⟨by rw [if_pos y, ho]; exact hru' j (mem_inter.2 ⟨hj, y⟩), fun v hv z => ?_⟩
    rw [mc' j (mem_inter.2 ⟨hj, y⟩) v hv z, mix_self]; exact (mix_join (p := truePlan X c write lead back key k g w) y ..).symm
  · refine ⟨?_, fun v hv z => by rw [(kept j fun x => y (mem_inter.1 x).2).2]; exact mc j (mem_sdiff.2 ⟨hj, y⟩) v hv z⟩
    rw [if_neg y, hu]
    exact (hru j (mem_sdiff.2 ⟨hj, y⟩)).trans (congrArg _ (live_congr (kept j fun x => y (mem_inter.1 x).2).1.symm ..))

variable (X c write lead back hash key k n g hid) in
/-- The state after batch `n`, with the last digest and the replies `out`. -/
structure Over (w : p.Party → F.Index → Vec 6 Fq) (M : F.Home ∅ C') (s : F.Home C C') (out : F.Dg × F.Values)
    (z : Own F C C' × F.Home C C' × (F.setting C C').Real) : Prop where
  before : Wait c key n.succ hid z.1.1 z.1.2 z.2.1 z.2.2
  took : Took c k n g out.1 (p.signers c \ C) s z.2.1 ∧ Took c k n g out.1 (p.signers c ∩ C) M z.1.1
  named : (∀ r d e, (hash (.chain r d e)).1 = d) → ∃ salt, out.1 = hash (.name (.inl (order c k g salt)))
  run : ∃ a, ∃ y : (F.setting C C').Outs, let q := truePlan X c write lead back key k g w; let P := q.prog
    q.Follows (pick (G := F.setting C C') a fun _ => (default, 0)) out.2 P.depth ∧ Full P (handOf key a) w out.2 ∧
    ∀ j ∈ p.signers c, ∃ r, (merged z.1.1 z.2.1).results j n = some r ∧ r.shown = P.showing j out.2 (fun x => some (out.2 x)) ∧
      ∀ κ o z, (∀ v, P.out κ o = some v → v.wire.slot = z) → ((r.held κ o).map (·.point)).getD 0 =
        (F.kind κ).pts.fill ((F.kind κ).slot z) C'.1 (((P.out κ o).map fun z => P.wire z.wire none (handOf key a) out.2).getD 0) (y κ o) j
theorem closes {γ : Type} (J : Joined X m) (plain : F.tagged = false) (good : X.profile.Ok X.matching) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (off : ∀ d, Misses X c hash k g d) (h : Wait c key n hid M o s u) (two : k = .attempts → n = 2) {w t z}
    (md : Mid X c write lead back hash key k n g hid M o s u w t z) (f : F.Dg × F.Values → γ) :
    Meet true (lawWith (both X N hash H T key) (do
      let q := plan X c k g 0 (blank F C C') 0 write lead (back k)
      let r ← (Post.post q.prog q.gather write (n + 1) () t.1 t.2).via toMail
      (inOrder C (p.signers c)).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j (n + 1)))
      pure (f r)) z) fun x => ∃ r, x.1 = f r ∧ Over X c write lead back hash key k n g hid w M s r x.2 := by
  obtain ⟨⟨M₂, o₂⟩, s₂, u₂⟩ := z
  obtain ⟨rid, mac⟩ := t
  obtain ⟨salt, b₁, b₁', hu, ho, hd, hd', run, jw, jn', nm⟩ := md
  dsimp only at hu ho hd hd' run jw jn' nm ⊢
  have roles := J.frame.roles c
  have ne := honest_signer (c := c) J
  obtain ⟨h, h', hb⟩ := h
  let tb := hid.mix (blank F C C')
  let q := truePlan X c write lead back key k g w
  let a := hid.src rid C'
  have gd : q.prog.Good (X.matching q.prog) X.profile := (good.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have sr : tb.src rid = pick (G := F.setting C C') a fun _ => (default, 0) := rfl
  have tbl : u₂.table q.prog = tb := by simp only [Real.table, hu.1, hu.2.1, h.known.1, h.known.2.1]; rfl
  have tbl' : o₂.table q.prog = blank F C C' := by simp only [Real.table, ho.1, ho.2.1, h'.known.1, h'.known.2.1]; exact mix_self _
  have ps := Both.posts_both (p := q) (hid := hid) (ν := salt) (s₀ := (o₂, u₂)) (n := n + 1) (rid := rid) (mac := mac) 
    (Z := fun _ d _ => (∀ r d e, (hash (.chain r d e)).1 = d) → d = rid) tbl' tbl
    (fun _ _ _ _ => rfl) pair_acts J.setting gd (fits_plan plain most lay rd bk) (fun e => by erw [sr]; exact not_refused plain J.frame gd a e)
    (fun r d e _ _ => off d _ e) (fun _ _ _ _ _ _ _ z y => (y ..).trans (z y)) (untargeted plain) (fun _ => rfl) (fun j hj => (run j hj).2) fun j hj => (run j hj).1
  rw [lawWith_seq, law_toMail, post_plan (key := key) (w := w)]
  refine .bind (.map (.of_all fun ⟨r, o₃, u₃⟩ hr => ?_))
  obtain ⟨sm, dr, fo, y, out, sh, ou⟩ := ps _ hr
  dsimp only at sm dr fo sh ou ⊢
  have sides (j) (hj : j ∈ p.signers c) := ou j (roles.1 hj)
  refine all_both _ _ _ ((all_collects (out := out) (rid := r.1) h two (fun j => by simp only [mem_sdiff]; exact ⟨fun z => ⟨⟨roles.1 z.1, z.2⟩, z.1⟩, fun z => ⟨z.2, z.1.2⟩⟩)
    jw (fun j hj => ⟨(hd j hj).1, by rw [sm.2.2.2.2]; exact (hd j hj).2⟩) ⟨sm.2.1.trans hu.1, sm.2.2.1.trans hu.2.1, sm.2.2.2.1.trans hu.2.2⟩ fun j hj => ?_).mono
    fun ⟨_, s₄, u₄⟩ _ ⟨e₄, w₄, mv, rs⟩ => (all_collects (out := fun j => stripped (out j)) (rid := r.1) h' two
      (fun j => by simp only [mem_inter]; exact ⟨fun z => ⟨⟨roles.1 z.1, z.2⟩, z.1⟩, fun z => ⟨z.2, z.1.2⟩⟩) jn'
      (fun j hj => ⟨(hd' j hj).1, by rw [sm.1.2.2.2]; exact (hd' j hj).2⟩) ⟨sm.1.1.trans ho.1, sm.1.2.1.trans ho.2.1, sm.1.2.2.1.trans ho.2.2⟩ fun j hj => ?_).mono
      fun ⟨_, M₄, o₄⟩ _ ⟨e₄', w₄', mv', rs'⟩ => ?_)
  · have := sides j (mem_sdiff.1 hj).1
    rw [Both.side, if_neg (mem_sdiff.1 hj).2] at this
    exact ⟨by erw [lawWith_call]; exact congrArg (fun z => PMF.pure (Run.result z, u₃)) this.1, this.2.1⟩
  · have := sides j (mem_inter.1 hj).1
    rw [Both.side, if_pos (mem_inter.1 hj).2] at this
    refine ⟨?_, this.2.1⟩
    erw [lawWith_map, lawWith_call]
    exact (PMF.pure_map ..).trans (congrArg (fun z => PMF.pure (Option.map stripped (Run.result z), o₃)) this.1)
  dsimp only at e₄ w₄ mv rs e₄' w₄' mv' rs' ⊢
  subst e₄ e₄'
  erw [sr] at fo sh
  rw [show q.prog.span = q.prog.depth from congrArg (q.prog.depth + ·) (Depth.flat _ (.inl plain))] at fo
  rw [view_plan plain] at sh sides
  rw [hand_plan] at sh
  refine ⟨r, rfl, ⟨w₄, w₄', fun z => by rw [mv.kept.2 ne, mv'.kept.2 z, hb z]⟩, ⟨mv, mv'⟩, fun z => ⟨salt, (dr z).trans nm⟩, a, fun κ o => if (q.prog.out κ o).isSome then y κ o else 0,
    fo, true_of_follows plain J.frame gd fo, fun j hj => ⟨stripped (out j), ?_, (sides j hj).2.2.1, fun κ o sl hsl => ?_⟩⟩
  · by_cases z : j ∈ C
    · exact (congrFun (if_pos z) n).trans (rs' j (mem_inter.2 ⟨hj, z⟩))
    · exact (congrFun (if_neg z) n).trans (congrArg _ (rs j (mem_sdiff.2 ⟨hj, z⟩)))
  · rw [show ((stripped (out j)).held κ o).map (·.point) = ((out j).held κ o).map (·.point) from Option.map_map .., (sides j hj).2.2.2]
    cases z : q.prog.out κ o with
    | none => simp [z, Points.fill]
    | some v =>
      have := (Proof.fills _ _ (F.kind κ).pts _ ((F.kind κ).isSlot v.wire.slot) C'.1 _ (y κ o)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh κ o v z) j trivial
      simpa [z, ← hsl v z] using this

/-- Honest replies give the terms, their sum and the notes. -/
theorem termed (plain : F.tagged = false) {a₀ : F.Index} (ha : a₀.val = 0) {w a e} {M'}
    (gd : (truePlan X c write lead back key .attempts g w).prog.Good M' X.profile)
    (fo : (truePlan X c write lead back key .attempts g w).Follows (pick (G := F.setting C C') a fun _ => (default, 0)) e
      (truePlan X c write lead back key .attempts g w).prog.depth) {W} (hW : ∀ j ∈ p.signers c, W j = w j) :
    Termed c (order c .attempts g fun _ => g) (truePlan X c write lead back key .attempts g w).prog (handOf key a) a₀ W e := by
  have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  obtain ⟨d, -, fo⟩ := fo
  have ro : (truePlan X c write lead back key .attempts g w).prog.role (.terms a₀) = _ := role_terms has
  have t := fo (.terms a₀) (Depth.unloose gd.shape (not_loose plain _))
  rw [view_plan plain, hand_plan, ro] at t
  refine ⟨fun j => d j (.terms a₀), t.2, t.1.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_), fun j hj => ?_⟩
  · rw [hW j hj]; exact privately_terms has ..
  · exact (summed_terms _ _ has).trans (summed_terms _ _ has).symm
  · have rv : (truePlan X c write lead back key .attempts g w).prog.role (.void a₀ j) = _ := role_void ⟨has, hj⟩
    have v := fo (.void a₀ j) (Depth.unloose gd.shape (not_loose plain _))
    have rr : (truePlan X c write lead back key .attempts g w).prog.round (.terms a₀) = (truePlan X c write lead back key .attempts g w).prog.round (.void a₀ j) :=
      (round_uses (x := .terms a₀) has).trans (round_uses (x := .void a₀ j) ⟨has, hj⟩).symm
    rw [rv] at v
    simpa only [if_pos rr] using v
section Side
variable {C₀ D : Finset p.Party} {s₀ s₁ s₂ s₃ : F.Home C₀ C'} {r₀ r₁ r₂ : F.Dg} (q₀ : s₀.desk.book.requests = []) (a₀ : Took c .kits 0 g r₀ D s₀ s₁)
  (a₁ : Took c .nonces 1 g r₁ D s₁ s₂)
include q₀ a₀ a₁
theorem took_free {j} (hj : j ∈ D) : s₂.desk.book.Free j c (.nonce (1, 0)) := by
  refine ⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1 ⟨j, hj⟩, a₀.book.1 ⟨j, hj⟩, q₀]; rfl, rfl, nofun⟩
  simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
variable (a₂ : Took c .attempts 2 r₁ r₂ D s₂ s₃) (b₁ : s₂.batch r₁ = some 1)
include a₂ b₁
theorem took_listed (ne : D.Nonempty) : s₃.desk.book.requests = [reqOf F c .kits ((s₀.batch g).getD 0), reqOf F c .nonces ((s₁.batch g).getD 1), reqOf F c .attempts 1] := by
  rw [a₂.book.1 ne, a₁.book.1 ne, a₀.book.1 ne, q₀, b₁]; rfl
omit q₀ in
theorem took_holds (most : 0 < F.most) {j} (hj : j ∈ D) : s₃.desk.book.held j (.kit (0, 0)) = some .free ∧ s₃.desk.book.held j (.nonce (1, 0)) = some (.bound (2, 0)) ∧
    (∀ b, s₃.desk.book.held j (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ s₃.desk.book.phase j (2, 0) = some (.ready, { msg := [] }) := by
  have l₀ := a₀.book.2.2.2 j hj; have l₁ := a₁.book.2.2.2 j hj; have l₂ := a₂.book.2.2.2 j hj
  simp only [loc, Loc.mk.injEq, b₁, Option.getD_some] at l₀ l₁ l₂
  have k₀ : s₁.desk.book.held j (.kit (0, 0)) = some .free := by
    simp [l₀.2.1, Book.pass, new_kit, show (reqOf F c .kits _).program = .kits from rfl]
  have k₁ : s₂.desk.book.held j (.kit (0, 0)) = some .free := by
    simp [l₁.2.1, Book.pass, Book.setStatus, Book.mark, new_nonce, carries_of most, k₀, show (reqOf F c .nonces _).program = .nonces from rfl]
  let B := (s₂.desk.book.mark j (reqOf F c .attempts 1).Carries (.locked 2)).setStatus j 2 .joined
  have whole : ∀ y, (reqOf F c .attempts 1).Names 2 0 y → (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2) := fun y h => by
    rcases ((names_of most).1 h).2 with rfl | b
    exacts [.inr (by simp [B, Book.setStatus, Book.mark, carries_of most]), .inl (new_block.2 b)]
  have bound (y) (h : (reqOf F c .attempts 1).Names 2 0 y) : s₃.desk.book.held j y = some (.bound (2, 0)) := by
    rw [l₂.2.1]
    simp only [Book.pass, update_self]
    have ex : ∃ i, ((reqOf F c .attempts 1).program = .attempts ∧ i < (reqOf F c .attempts 1).size ∧ ∀ y, (reqOf F c .attempts 1).Names 2 i y →
        (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2)) ∧ (reqOf F c .attempts 1).Names 2 i y := ⟨0, ⟨rfl, Nat.one_pos, whole⟩, h⟩
    rw [dif_pos ex, ((names_of most).1 ex.choose_spec.2).1]
  refine ⟨?_, bound _ ((names_of most).2 ⟨rfl, .inl rfl⟩), fun b => bound _ ((names_of most).2 ⟨rfl, .inr ⟨b, rfl⟩⟩), ?_⟩
  · simp [l₂.2.1, Book.pass, Book.setStatus, Book.mark, new_block, carries_of most, names_of most, k₁]
  · rw [l₂.2.2]; simp only [Book.pass, update_self]; exact if_pos ⟨trivial, rfl, Nat.one_pos, whole⟩
end Side
theorem took_kept {M M' : F.Home ∅ C'} {s s' : F.Home C C'} {k n g rid D D'} (a : Took c k n g rid D s s' ∧ Took c k n g rid D' M M') (j i) (hi : i ≠ n) :
    (merged M' s').results j i = (merged M s).results j i := by
  simp only [merged]; split_ifs
  exacts [a.2.kept.1 j i hi, congrArg _ (a.1.kept.1 j i hi)]

variable (X c write lead back) in
/-- The batch of attempts from the reply to Join on. -/
def closing (g : F.Dg) (b : F.Dg × (p.Party → p.Party → F.Mac)) : F.MailPlayer C C' F.Values := do
  let u := plan X c .attempts g 0 (blank F C C') 0 write lead (back .attempts)
  let e ← (Post.post u.prog u.gather write 3 () b.1 b.2).via toMail
  (inOrder C (p.signers c)).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j 3))
  pure e.2
theorem ending_eq (a₀ msg k y) : ending X c write lead back a₀ k msg y = closing X c write lead back y.2.1 y.2.2 >>= fun e =>
    (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _) := by
  simp only [ending, closing, LawfulMonad.bind_assoc, pure_bind]
/-- The private value of a party that waits for the reply to Join. -/
def privOf : (F.setting C C').Run → F.Index → Vec 6 Fq | .joining L => L.priv | _ => 0

theorem both_closed (good : ProgramsGood) {k ε a₀} (g : F.Dg) (fit : Fit X k ε N key a₀)
    (lay : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (off : ∀ k g d, Misses X c hash k g d) :
    ∀ m ∈ (lawWith (both X N hash H T key) (opening X c write lead back g) (begun F C C' key hid)).support,
      (Named c hash → m.1.1 ≠ m.1.2.1) ∧ (m.1.1 ≠ m.1.2.1 → ∀ x ∈ (lawWith (both X N hash H T key) (closing X c write lead back m.1.2.1 m.1.2.2) m.2).support,
        (x.2.1.1.desk.book.key = x.2.2.1.desk.book.key ∧ ((p.signers c ∩ C).Nonempty → x.2.1.1.desk.book.requests = x.2.2.1.desk.book.requests) ∧
          x.2.1.1.named = x.2.2.1.named) ∧ Calm x.2.1.1.desk ∧ Calm x.2.2.1.desk ∧
        Closed X c key a₀ (fun j => privOf ((if j ∈ C then m.2.1.2 else m.2.2.2).runs j 3)) x.1 (merged x.2.1.1 x.2.2.1)) := by
  obtain ⟨J, plain, -, ha, hN, -, -, -, ht⟩ := fit
  have ok := (good p F C C' X J.profile J.frame J.rules J.setting.within).1
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  have hon := honest_signer (c := c) J
  change Meet true _ _
  generalize hz : begun F C C' key hid = z₀
  obtain ⟨⟨M₀, o₀⟩, s₀, u₀⟩ := z₀
  have first : Wait c key 0 hid M₀ o₀ s₀ u₀ ∧ (s₀.orders = [] ∧ M₀.orders = []) ∧ (s₀.desk.book.tries = 0 ∧ M₀.desk.book.tries = 0) ∧
      (s₀.desk.book.requests = [] ∧ M₀.desk.book.requests = []) ∧ s₀.batch = fun _ => none := by
    cases hz
    exact ⟨⟨⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩,
      ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩, fun _ => rfl⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  clear hz
  obtain ⟨bt, q₁, q₂, q₀, b₀⟩ := first
  have whole {k n M o s u} (h : Wait c key n hid M o s u) (two : k = .attempts → n = 2) (new) (room) (free) :
      Meet true (lawWith (both X N hash H T key) (mailBatch X c write lead back k n g) ((M, o), s, u))
      fun x => ∃ w, Over X c write lead back hash key k n g hid w M s x.1 x.2 :=
    joins J plain most (lay _ _) h new room free fun w t z md =>
      (closes J plain ok most (lay _ _) rd bk (off _ _) h two md id).mono fun x _ ⟨r, e, z⟩ => ⟨w, (show x.1 = r from e) ▸ z⟩
  refine (whole (k := .kits) bt nofun (by simp [q₁]) (by simp [q₂]) fun y h => nomatch ((carries_of most).1 h).1).seq fun ⟨e₀, ⟨M₁, o₁⟩, s₁, u₁⟩ ⟨w₀, a₀'⟩ => ?_
  dsimp only at a₀' ⊢
  have os₀ : (∀ x ∈ s₁.orders, x.program = .kits) ∧ ∀ x ∈ M₁.orders, x.program = .kits :=
    ⟨fun x z => (a₀'.took.1.orders x z).resolve_left (by simp [q₁]), fun x z => (a₀'.took.2.orders x z).resolve_left (by simp [q₁])⟩
  have t₀ : s₁.desk.book.tries ≤ 0 ∧ M₁.desk.book.tries ≤ 0 := ⟨a₀'.took.1.book.2.1.trans (by simp [q₂]), a₀'.took.2.book.2.1.trans (by simp [q₂])⟩
  refine (whole (k := .nonces) a₀'.before nofun ⟨fun x z => by simp [os₀.1 x z], fun x z => by simp [os₀.2 x z]⟩ (by simp only [reduceCtorEq, if_false]; omega)
    fun y h => nomatch ((carries_of most).1 h).1).seq fun ⟨e₁, ⟨M₂, o₂⟩, s₂, u₂⟩ ⟨w₁, a₁⟩ => ?_
  dsimp only at a₁ ⊢
  have dif (z : Named c hash) : e₀.1 ≠ e₁.1 := by
    obtain ⟨_, y₀⟩ := a₀'.named z.1; obtain ⟨_, y₁⟩ := a₁.named z.1
    rw [y₀, y₁]; exact z.2 _ _ _
  by_cases ne : e₀.1 = e₁.1
  · exact .seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun _ _ => .seq (Φ := fun _ => True) (.of_all fun _ _ => trivial)
      fun b _ => .ret ⟨dif, fun z => (z ne).elim⟩
  have b₁ : s₂.batch e₁.1 = some 1 := by
    erw [a₁.took.1.kept.2 hon, update_self, a₀'.took.1.kept.2 hon, update_of_ne (Ne.symm ne), b₀]; rfl
  have b₁' (z : (p.signers c ∩ C).Nonempty) : M₂.batch e₁.1 = some 1 := by erw [a₁.before.2.2 z]; exact b₁
  refine joins (k := .attempts) (write := write) (lead := lead) (back := back) J plain most (lay _ _) a₁.before
    ⟨fun x z => (a₁.took.1.orders x z).elim (fun y => by simp [os₀.1 x y]) (by simp [·]), fun x z => (a₁.took.2.orders x z).elim (fun y => by simp [os₀.2 x y]) (by simp [·])⟩
    (by have := a₁.took.1.book.2.1; have := a₁.took.2.book.2.1; simp only [reduceCtorEq, if_false, if_true] at *; omega) (fun y h => ?_)
    fun w₂ t z md => .ret ⟨dif, fun _ => ?_⟩
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    exact ⟨Nat.one_lt_two, fun j hj => took_free q₀.1 a₀'.took.1 a₁.took.1 hj, fun j hj => took_free q₀.2 a₀'.took.2 a₁.took.2 hj⟩
  have hW : ∀ j ∈ p.signers c, privOf ((if j ∈ C then z.1.2 else z.2.2).runs j 3) = w₂ j := fun j hj => by
    obtain ⟨salt, _, _, -, -, -, -, hd, -⟩ := md
    exact congrArg privOf (hd j (roles.1 hj)).1
  refine (closes (N := N) (H := H) (T := T) J plain ok most (lay _ _) rd bk (off _ _) a₁.before (fun _ => rfl) md Prod.snd).mono
    fun ⟨x, ⟨M₃, o₃⟩, s₃, u₃⟩ _ ⟨e₂, e, a₂⟩ => ?_
  dsimp only at e a₂ ⊢
  obtain ⟨c₀, z₀, -, tr₀, r₀⟩ := a₀'.run
  obtain ⟨c₁, z₁, -, tr₁, r₁⟩ := a₁.run
  obtain ⟨c₂, z₂, fo, tr₂, r₂⟩ := a₂.run
  have has : (order (F := F) c .attempts e₁.1 fun _ => e₁.1).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  have rq := took_listed q₀.1 a₀'.took.1 a₁.took.1 a₂.took.1 b₁ hon
  have st := a₂.before.1.calm
  refine ⟨⟨a₂.before.2.1.keyed.1.trans a₂.before.1.keyed.1.symm, fun z => ?_, a₂.before.2.1.keyed.2.trans a₂.before.1.keyed.2.symm⟩, a₂.before.2.1.calm, st,
    ⟨a₂.before.1.keyed, ⟨_, _, rq⟩, ⟨⟨st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩, a₂.took.1.book.2.2.1 hon rfl⟩, fun j hj => ?_⟩,
    (fun | .kits | .nonces => g | .attempts => e₁.1), (fun | .kits | .nonces => fun _ => g | .attempts => fun _ => e₁.1),
    (fun | .kits => c₀ | .nonces => c₁ | .attempts => c₂), (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂),
    (fun | .kits => e₀.2 | .nonces => e₁.2 | .attempts => e₂.2), (fun | .kits => z₀ | .nonces => z₁ | .attempts => z₂),
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂), congrFun e _,
    termed plain ha (ok.good (.inl (order c .attempts e₁.1 fun _ => e₁.1)) _ (if_pos most)).1 fo hW, fun j hj k => ?_⟩
  · erw [rq, took_listed q₀.2 a₀'.took.2 a₁.took.2 a₂.took.2 (b₁' z) z, bt.2.2 z, a₀'.before.2.2 z]
  · simp only [merged, Front.book]
    split_ifs with z
    exacts [took_holds a₀'.took.2 a₁.took.2 a₂.took.2 (b₁' ⟨j, mem_inter.2 ⟨hj, z⟩⟩) most (mem_inter.2 ⟨hj, z⟩),
      took_holds a₀'.took.1 a₁.took.1 a₂.took.1 b₁ most (mem_sdiff.2 ⟨hj, z⟩)]
  cases k with
  | kits =>
    obtain ⟨r, f₁, -, f₂⟩ := r₀ j hj
    exact ⟨r, (took_kept a₂.took j 0 (by decide)).trans ((took_kept a₁.took j 0 (by decide)).trans f₁), nofun, f₂⟩
  | nonces =>
    obtain ⟨r, f₁, -, f₂⟩ := r₁ j hj
    exact ⟨r, (took_kept a₂.took j 1 (by decide)).trans f₁, nofun, f₂⟩
  | attempts =>
    obtain ⟨r, f₁, sh, f₂⟩ := r₂ j hj
    refine ⟨r, f₁, fun _ => ⟨?_, fun l hl => ?_⟩, f₂⟩
    · have ro : (truePlan X c write lead back key .attempts e₁.1 w₂).prog.role _ = _ := role_terms has
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .terms a₀) has (by simp [cls]) _
    · have ro : (truePlan X c write lead back key .attempts e₁.1 w₂).prog.role _ = _ := role_void ⟨has, hl⟩
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .void a₀ l) ⟨has, hl⟩ (by simp [cls]) _

/-- **The run beside corrupt parties signs whenever the tests pass.** -/
theorem signsWhen : SignsWhenBeside := by
  intro p F C C' X c write lead back a₀ g msg
  refine ⟨fun k => by simp only [mailRun, opening, ending, mailBatch, LawfulMonad.bind_assoc, pure_bind],
    fun k ε N H T hash key hid fit lay rd bk off => ⟨?_, fun m hm ne r hr => ?_⟩⟩
  · rw [coordinator, lawWith_seq, mail, askOn, lawWith_call, mail_key fit.2.2.2.2.2.2.2.2 rfl, PMF.pure_bind]
    dsimp only
    erw [lawWith_seq, lawWith_call, game_engine, PMF.pure_map, PMF.pure_bind, lawWith_map, lawWith_serve, PMF.map_comp]
    rfl
  · rw [ending_eq] at hr
    obtain ⟨⟨x, ⟨M, o⟩, s, u⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨same, cm, cs, cl⟩ := (both_closed programsGood g fit lay rd bk off m hm).2 ne _ hx
    convert signs_true o u msg fit same cm cs cl r hr using 2 with j
    cases (if j ∈ C then m.2.1.2 else m.2.2.2).runs j 3 <;> rfl
/-- **Under a function that keeps digests and names the two requests apart, the pool and the nonces end with different digests on each path.** -/
theorem paths_differ {k ε a₀} (g : F.Dg) (fit : Fit X k ε N key a₀) (lay : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g))
    (rd : ∀ P r y, X.read P r (write r y) = some y) (bk : ReadsBack X c write lead back) (off : ∀ k g d, Misses X c hash k g d) (nm : Named c hash) :
    ∀ m ∈ (lawWith (both X N hash H T key) (opening X c write lead back g) (begun F C C' key hid)).support, m.1.1 ≠ m.1.2.1 :=
  fun m hm => (both_closed programsGood g fit lay rd bk off m hm).1 nm

/-- **The premise on coins of `SignsWhenBeside` can be met.** If the rules are in bounds with residue fields of 16 or more elements and all layouts read coins
alike, some function for the engine's hash gives coins that meet no node, for all three programs and all digests, and it meets `Named`. -/
theorem misses_met (J : Joined X m) (hm : 16 ≤ m) (most : 0 < F.most) (one : ∀ o o', (X.layout o).coins = (X.layout o').coins)
    {g₁ g₂ : F.Dg} (ne : g₁ ≠ g₂) : ∃ hash, (∀ k g d, Misses X c hash k g d) ∧ Named c hash := by
  let g₀ : F.Dg := Classical.arbitrary _
  let o := order c .kits g₀ fun _ => g₀
  have fair : (o.program' (X.layout o)).Fair := (J.rules o most).2.2.2.2.2.2.2.2.2.2
  have off (r : (F.setting C C').Rg) : ∃ x : ((F.setting C C').ring r).Λ, ¬ Meets ((F.setting C C').ring r).node x := by
    by_contra! all
    have := Proof.Honest.mean_meets fair 0 r
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have k : (16 : ENNReal) ≤ residues ((F.setting C C').ring r).Λ := by exact_mod_cast hm.trans (J.fields.2 r)
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (r) : ∃ u, (X.layout o).coins r u = fun r => (0, x r) := by
    have all : (fun r => (0, x r)) ∈ (unif (F.setting C C').Coins).support := PMF.mem_support_uniformOfFintype _
    rw [← fair.1 r] at all
    exact ((PMF.mem_support_map_iff ..).1 all).imp fun _ h => h.2
  choose u hu using onto
  exact ⟨fun | .name (.inl o) => if o.program = .kits then g₁ else g₂ | .chain r d _ => (d, u r) | z => (Setting.Hash.law _ z).support_nonempty.some,
    fun k g d r _ ⟨i, _, _, _, z⟩ => hx i (by
    dsimp only at z
    rwa [one _ o, hu] at z), fun _ _ _ => rfl, fun _ _ _ => by simpa [Honest.order] using ne⟩

end MoulinCores.Run.Mixed
