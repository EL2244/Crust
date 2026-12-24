import MoulinCores.Witness.Engine.Beside.Side

/-! # One batch on both sides -/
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

theorem fold_game {β γ : Type} {S : Finset p.Party} (x : p.Party → F.Turn (F.Mail C C')) (hx : ∀ j, mover (.inr (x j)) = some j)
    (f : β → (j : p.Party) → Shows F C C' (.inr (x j)) → β) (l : List p.Party) (b : β) (q : β → F.MailPlayer C C' γ) (y : Own F C C') (z) {Ψ}
    (a : Meet false (lawWith (onMail X N hash H T key) ((S \ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b) z) fun r =>
      Meet false (lawWith (both X N hash H T key) (l.foldlM (fun t j => f t j <$> mail (.inr (x j))) r.1 >>= q) (y, r.2)) Ψ) :
    Meet false (lawWith (both X N hash H T key) (((S \ C).toList ++ l).foldlM (fun t j => f t j <$> mail (.inr (x j))) b >>= q) (y, z)) Ψ := by
  rw [List.foldlM_append, LawfulMonad.bind_assoc, lawWith_seq]
  erw [lift_fold (h := onMail X N hash H T key) (y, ·) _ (fun t j => f t j <$> mail (.inr (x j))) fun b j hj z => lift_ask (y, ·)
    (both_game fun i hi e => (mem_sdiff.1 (mem_toList.1 hj)).2 (Option.some.inj ((hx j).symm.trans e) ▸ hi)) _]
  exact .bind (.map a)
theorem fold_own {β γ : Type} {S : Finset p.Party} (x : p.Party → F.Turn (F.Mail C C')) (hx : ∀ j, mover (.inr (x j)) = some j)
    (f : β → (j : p.Party) → Shows F C C' (.inr (x j)) → β) (b : β) (q : β → F.MailPlayer C C' γ) (y : Own F C C') {Ψ}
    (a : Meet false (lawWith (onOwn X N hash H T key s.desk) ((S ∩ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b) y) fun r =>
      Meet false (lawWith (both X N hash H T key) (q r.1) (r.2, s, u)) Ψ) :
    Meet false (lawWith (both X N hash H T key) ((S ∩ C).toList.foldlM (fun t j => f t j <$> mail (.inr (x j))) b >>= q) (y, s, u)) Ψ := by
  rw [lawWith_seq]
  erw [lift_fold (h := onOwn X N hash H T key s.desk) (·, s, u) _ (fun t j => f t j <$> mail (.inr (x j))) fun b j hj z => lift_ask (·, s, u)
    (both_own (mem_inter.1 (mem_toList.1 hj)).2 (hx j)) _]
  exact .bind (.map a)
theorem collects_both {γ : Type} {S : Finset p.Party} (a : γ) (y : Own F C C') (z) {Ψ}
    (h : Meet false (lawWith (onMail X N hash H T key) ((S \ C).toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) z) fun r =>
      Meet false (lawWith (onOwn X N hash H T key r.2.1.desk) ((S ∩ C).toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) y)
        fun r' => Ψ (a, r'.2, r.2)) :
    Meet false (lawWith (both X N hash H T key) (((inOrder C S).forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j n))) >>= fun _ => pure a) (y, z)) Ψ := by
  rw [inOrder, List.forM_eq_forM, List.forM_append, ← List.forM_eq_forM, LawfulMonad.bind_assoc, lawWith_seq]
  erw [lift_for (h := onMail X N hash H T key) (y, ·) _ _ fun j hj z => lift_drop (y, ·)
    (both_game fun i hi e => (mem_sdiff.1 (mem_toList.1 hj)).2 (Option.some.inj e ▸ hi))]
  refine .bind (.map (h.mono fun r _ h => ?_))
  rw [lawWith_seq]
  erw [lift_for (h := onOwn X N hash H T key r.2.1.desk) (·, r.2.1, r.2.2) _ _ fun j hj z => lift_drop (·, r.2.1, r.2.2)
    (both_own (mem_inter.1 (mem_toList.1 hj)).2 rfl)]
  exact .bind (.map (h.mono fun _ _ h => .ret h))

variable (c key n hid) in
/-- Both sides before batch `n`. -/
def Wait (M : F.Home ∅ C') (o : (F.setting C C').Real) (s : F.Home C C') (u : (F.setting C C').Real) : Prop :=
  Waiting c n hid (keyStore F C C' key) (F.preparers c \ C) key.pub s u ∧ Waiting c n (blank F C C') (keyStore F C C' (key.1, 0)) (F.preparers c ∩ C) key.pub M o ∧
  ((p.signers c ∩ C).Nonempty → M.batch = s.batch)
variable (X c write lead back key k n g hid) in
/-- The state after batch `n`, on the noises `y₀`. -/
structure After (a₀ : F.Index) (y₀ : p.Party → Pair) (a : F.Sources × F.Values) (rid : F.Dg) (M : F.Home ∅ C') (s : F.Home C C') (out : F.Dg × F.Values)
    (z : Own F C C' × F.Home C C' × (F.setting C C').Real) : Prop where
  before : Wait c key n.succ hid z.1.1 z.1.2 z.2.1 z.2.2
  moved : Moved c k n g rid (p.signers c \ C) s z.2.1 ∧ Moved c k n g rid (p.signers c ∩ C) M z.1.1
  run : ∃ w, ∃ y : (F.setting C C').Outs, let P := (truePlan X c write lead back key k g w).prog
    Full P (handOf key a) w out.2 ∧ out.1 = rid ∧
    (k = .attempts → out.2 (.terms a₀) = (fun _ => (Honest.flat p : Fq)) ∧ ∀ j ∈ p.signers c, (merged z.1.1 z.2.1).noise (n, 0) j = modq (y₀ j).1) ∧
    ∀ j ∈ p.signers c, ∃ r, (merged z.1.1 z.2.1).results j n = some r ∧ r.shown = P.showing j out.2 (fun x => some (out.2 x)) ∧
      ∀ κ o z, (∀ v, P.out κ o = some v → v.wire.slot = z) → ((r.held κ o).map (·.point)).getD 0 =
        (F.kind κ).pts.fill ((F.kind κ).slot z) C'.1 (((P.out κ o).map fun z => P.wire z.wire none (handOf key a) out.2).getD 0) (y κ o) j

theorem honest_signer (J : Joined X m) : (p.signers c \ C).Nonempty := by
  have := J.profile.sizes.2.2 c; have := card_le_card (show C ⊆ C'.1 from J.setting.within); have := C'.2; have := le_card_sdiff C (p.signers c)
  have := J.profile.sizes
  exact card_pos.1 (by omega)
theorem mail_batch (J : Joined X m) (plain : F.tagged = false) (good : X.profile.Ok X.matching) {a₀ : F.Index} (ha : a₀.val = 0)
    (y₀ : p.Party → Pair) {a rid} (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (h : Wait c key n hid M o s u) (two : k = .attempts → n = 2)
    (new : (∀ x ∈ s.orders, x.program ≠ k) ∧ ∀ x ∈ M.orders, x.program ≠ k)
    (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries ∧ M.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → y.batch < n ∧ (∀ j ∈ p.signers c \ C, s.desk.book.Free j c y) ∧
      ∀ j ∈ p.signers c ∩ C, M.desk.book.Free j c y)
    (name : ∀ salt, hash (.name (.inl (order c k g salt))) = rid) (src : hid.src rid C' = a) (dg : s.batch rid = none) (pad : hid.pad = 0)
    (chain : ∀ r d e, (hash (.chain r d e)).1 = d) (off : Misses X c hash k g rid)
    (zero : k = .attempts → ∀ j ∈ p.signers c, bare X c write lead back key g hid rid a₀ j + image key.1.2 (y₀ j) = 0) :
    Meet false (lawWith (both X N hash H T key) (mailBatch X c write lead back k n g) ((M, o), s, u)) fun x =>
      After X c write lead back key k n g hid a₀ y₀ a rid M s x.1 x.2 := by
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  have hC : C ⊆ C'.1 := J.setting.within
  have ne := honest_signer (c := c) J
  obtain ⟨h, h', hb⟩ := h
  rw [mailBatch]
  refine fold_game .draw (fun _ => rfl) (fun t j (a : Option F.Dg) => update t j (a.getD g)) _ _ _ _ _
    ((drawsIn (g := g) (fun j hj u' e => draw_game (mem_sdiff.1 hj).2 (by rw [e, h.known.2.1]; rfl)) (by simp [h.keyed.1]) h.counts _).mono
      fun ⟨salt₁, x⟩ _ ⟨b₁, b₂, d, e, hx, _, hd⟩ => ?_)
  dsimp only at hx hd ⊢
  subst hx
  refine fold_own .draw (fun _ => rfl) (fun t j (a : Option F.Dg) => update t j (a.getD g)) _ _ _
    ((drawsIn (g := g) (fun j _ u' _ => draw_own j) (by simp [h'.keyed.1]) h'.counts _).mono fun ⟨salt, x⟩ _ ⟨b₁', b₂', d', e', hx, out, hd'⟩ => ?_)
  dsimp only at hx hd' out ⊢
  subst hx
  have apart (j) (hj : j ∈ F.preparers c \ C) : j ∉ F.preparers c ∩ C := fun z => (mem_sdiff.1 hj).2 (mem_inter.1 z).2
  refine fold_game (fun j => .start j (.inl (order c k g salt))) (fun _ => rfl)
    (fun (t : F.Dg × (p.Party → p.Party → F.Mac)) j (a : Option (F.Dg × (p.Party → F.Mac))) => a.elim t fun y => (y.1, update t.2 j y.2)) _ _ _ _ _
    ((side_starts (key := key) (write := write) (lead := lead) (back := back) J.profile plain most y₀ lay h sdiff_subset sdiff_disjoint new.1 room.1
      (fun j hj hj' y hy => ⟨(free y hy).2.1 j (mem_sdiff.2 ⟨hj', (mem_sdiff.1 hj).2⟩), (free y hy).1⟩) (name salt) (fun _ _ _ _ => lawWith_call ..)
      ⟨fun _ => rfl, fun _ _ => rfl⟩ (fun j hj => by rw [out j (apart j hj)]; exact hd j hj) _ 0).mono
      fun ⟨t₁, s₂, u₂⟩ _ ⟨w₁, _, ⟨d₁, ru, hu, hru⟩, hr₁, mc, jn⟩ => ?_)
  dsimp only at hu hru mc jn ⊢
  refine fold_own (fun j => .start j (.inl (order c k g salt))) (fun _ => rfl)
    (fun (t : F.Dg × (p.Party → p.Party → F.Mac)) j (a : Option (F.Dg × (p.Party → F.Mac))) => a.elim t fun y => (y.1, update t.2 j y.2)) _ _ _
    ((side_starts (key := key) (write := write) (lead := lead) (back := back) J.profile plain most y₀ lay h' inter_subset_left (disjoint_empty_right _) new.2 room.2
      (fun j hj hj' y hy => by rw [hb ⟨j, mem_inter.2 ⟨hj', (mem_inter.1 hj).2⟩⟩] at hy; exact ⟨(free y hy).2.2 j (mem_inter.2 ⟨hj', (mem_inter.1 hj).2⟩), (free y hy).1⟩) (name salt)
      (fun _ _ _ _ => lawWith_call ..) ⟨fun _ => rfl, fun j hj => (at_corrupt hC (mem_inter.1 hj).2).symm⟩ hd' _ w₁).mono
      fun ⟨t, M₂, o₂⟩ _ ⟨w, kept, ⟨d₂, ru', ho, hru'⟩, hr, mc', jn'⟩ => ?_)
  dsimp only at kept ho hru' hr mc' jn' ⊢
  replace hr := hr (.inr (hr₁ (.inl (ne.mono (sdiff_subset_sdiff roles.1 subset_rfl)))))
  have jw : JoinedIn key (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b₁ } (F.preparers c \ C).toList s₂ w := by
    obtain ⟨B, os, r, no, e₁, e₂, e₃, e₄, e₅⟩ := jn
    exact ⟨B, os, r, no, e₁, e₂, e₃, e₄, fun j hj => by rw [(kept j (apart j (mem_toList.1 hj))).1]; exact e₅ j hj⟩
  have priv (hk : k = .attempts) (j) (hj : j ∈ p.signers c) : w j a₀ = image key.1.2 (y₀ j) := by
    obtain ⟨_, _, _, _, -, -, -, -, e⟩ := jw
    obtain ⟨_, _, _, _, -, -, -, -, e'⟩ := jn'
    by_cases z : j ∈ C
    exacts [((e' j (mem_toList.2 (mem_inter.2 ⟨roles.1 hj, z⟩)) hj).2 hk a₀ ha).1, ((e j (mem_toList.2 (mem_sdiff.2 ⟨roles.1 hj, z⟩)) hj).2 hk a₀ ha).1]
  let tb := hid.mix (blank F C C')
  let q := truePlan X c write lead back key k g w
  have gd : q.prog.Good (X.matching q.prog) X.profile := (good.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have sr : tb.src rid = pick (G := F.setting C C') a fun _ => (default, 0) := by rw [← src]; rfl
  have tbl : u₂.table q.prog = tb := by subst hu; simp only [Real.table, h.known.1, h.known.2.1]; rfl
  have tbl' : o₂.table q.prog = blank F C C' := by subst ho; simp only [Real.table, h'.known.1, h'.known.2.1]; exact mix_self _
  have ps := Both.posts_both (p := q) (hid := hid) (ν := salt) (s₀ := (o₂, u₂)) (n := n + 1) (rid := rid) (mac := t.2)
    (Z := fun l d e => d = rid ∧ (k = .attempts → (order (F := F) c k g fun _ => g).sends ≤ l → e (.terms a₀) = fun _ => (Honest.flat p : Fq))) tbl' tbl (fun _ _ _ _ => rfl)
    pair_acts J.setting gd (fits_plan plain most lay rd bk) (fun e => by erw [sr]; exact not_refused plain J.frame gd a e)
    (fun r d e _ z => by rw [z.1]; exact off _ e) (fun v e o z _ ev ho ⟨z₁, z₂⟩ => ⟨(chain ..).trans z₁, fun hk l => ?_⟩) (untargeted plain)
    ⟨rfl, fun _ l => absurd l (Nat.not_succ_le_zero _)⟩ (fun j hj v hv z => ?_) fun j hj => ?_
  rotate_left
  · subst hk
    have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
    have ro : q.prog.role (.terms a₀) = _ := role_terms has
    have r2 : q.prog.round (.terms a₀) = (order (F := F) c .attempts g fun _ => g).sends := round_uses (x := .terms a₀) has
    by_cases l₁ : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends
    · refine (if_pos (by rw [r2, l₁])).trans ((if_pos ⟨_, _, _, _, _, _, rfl, ro⟩).trans ?_)
      have c0 : Order.cells (p := p) 0 = 0 := by unfold Order.cells; split_ifs <;> simp; rfl
      have mz : ∀ j, (o j).msg (.prog (.terms a₀)) = 0 := fun j => by
        rw [msg_free ho gd.shape (by simp only [Program.when, ro, r2, l₁]) (by simp only [Program.owner, ro])]
        split_ifs with hj
        · simp only [Program.senders, ro] at hj
          erw [padded_terms pad ha hj salt e v l₁]
          rw [ev, priv rfl j hj]
          erw [zero rfl j hj]
          simp only [Program.cut, ro, c0]
        · rfl
      simp only [mz]
      exact rule_zero a₀
    · exact (if_neg (by rw [r2]; omega)).trans (z₂ rfl (by omega))
  · by_cases y : j ∈ C
    · rw [mc' j (mem_inter.2 ⟨hj, y⟩) v hv z, mix_self]; exact (mix_join (p := q) y ..).symm
    · rw [(kept j fun x => y (mem_inter.1 x).2).2]; exact mc j (mem_sdiff.2 ⟨hj, y⟩) v hv z
  · by_cases y : j ∈ C
    · rw [Both.side, if_pos y, ho]; exact hru' j (mem_inter.2 ⟨hj, y⟩)
    · rw [Both.side, if_neg y, hu]
      exact (hru j (mem_sdiff.2 ⟨hj, y⟩)).trans (congrArg _ (live_congr (kept j fun x => y (mem_inter.1 x).2).1.symm ..))
  rw [lawWith_seq, law_toMail, hr, post_plan (key := key) (w := w)]
  refine .bind (.map (.of_all fun ⟨r, o₃, u₃⟩ hr => ?_))
  obtain ⟨sm, ⟨dr, fl⟩, fo, y, out, sh, ou⟩ := ps _ hr
  dsimp only at sm dr fl fo sh ou ⊢
  have sides (j) (hj : j ∈ p.signers c) := ou j (roles.1 hj)
  refine collects_both _ _ _ ((side_collects (out := out) ha h two (fun j => by simp only [mem_sdiff]; exact ⟨fun z => ⟨⟨roles.1 z.1, z.2⟩, z.1⟩, fun z => ⟨z.2, z.1.2⟩⟩)
    (fun _ => dg) jw (fun j hj => ⟨(hd j hj).1, by rw [sm.2.2.2.2, hu]; exact (hd j hj).2.1⟩) (by subst hu; exact ⟨sm.2.1, sm.2.2.1, sm.2.2.2.1⟩) fun j hj => ?_).mono
    fun ⟨_, s₄, u₄⟩ _ ⟨e₄, w₄, mv, rs⟩ => (side_collects (out := fun j => stripped (out j)) ha h' two
      (fun j => by simp only [mem_inter]; exact ⟨fun z => ⟨⟨roles.1 z.1, z.2⟩, z.1⟩, fun z => ⟨z.2, z.1.2⟩⟩) (fun z => hb z ▸ dg) jn'
      (fun j hj => ⟨(hd' j hj).1, by rw [sm.1.2.2.2, ho]; exact (hd' j hj).2.1⟩) (by subst ho; exact ⟨sm.1.1, sm.1.2.1, sm.1.2.2.1⟩) fun j hj => ?_).mono
      fun ⟨_, M₄, o₄⟩ _ ⟨e₄', w₄', mv', rs'⟩ => ?_)
  · have := sides j (mem_sdiff.1 hj).1
    rw [Both.side, if_neg (mem_sdiff.1 hj).2] at this
    exact ⟨by erw [lawWith_call]; exact congrArg (fun z => PMF.pure (Run.result z, u₃)) this.1, this.2.1.trans dr⟩
  · have := sides j (mem_inter.1 hj).1
    rw [Both.side, if_pos (mem_inter.1 hj).2] at this
    refine ⟨?_, this.2.1.trans dr⟩
    erw [lawWith_map, lawWith_call]
    exact (PMF.pure_map ..).trans (congrArg (fun z => PMF.pure (Option.map stripped (Run.result z), o₃)) this.1)
  dsimp only at e₄ w₄ mv rs e₄' w₄' mv' rs' ⊢
  subst e₄ e₄'
  erw [sr] at fo sh
  rw [show q.prog.span = q.prog.depth from congrArg (q.prog.depth + ·) (Depth.flat _ (.inl plain))] at fo
  rw [view_plan plain] at sh sides
  rw [hand_plan] at sh
  refine ⟨⟨w₄, w₄', fun z => by rw [mv.kept.2 ne, mv'.kept.2 z, hb z]⟩, ⟨mv, mv'⟩, w, fun κ o => if (q.prog.out κ o).isSome then y κ o else 0,
    true_of_follows plain J.frame gd fo, dr, fun hk => ⟨fl hk ?_, fun j hj => ?_⟩, fun j hj => ⟨stripped (out j), ?_, (sides j hj).2.2.1, fun κ o sl hsl => ?_⟩⟩
  · subst hk
    exact le_trans (Depth.sends _ rfl) (Proof.Honest.depth_le_last q.prog)
  · by_cases z : j ∈ C
    exacts [(if_pos z).trans ((rs' j (mem_inter.2 ⟨hj, z⟩)).2 hk), (if_neg z).trans ((rs j (mem_sdiff.2 ⟨hj, z⟩)).2 hk)]
  · by_cases z : j ∈ C
    · exact (congrFun (if_pos z) n).trans (rs' j (mem_inter.2 ⟨hj, z⟩)).1
    · exact (congrFun (if_neg z) n).trans (congrArg _ (rs j (mem_sdiff.2 ⟨hj, z⟩)).1)
  · rw [show ((stripped (out j)).held κ o).map (·.point) = ((out j).held κ o).map (·.point) from Option.map_map .., (sides j hj).2.2.2]
    cases z : q.prog.out κ o with
    | none => simp [z, Points.fill]
    | some v =>
      have := (Proof.fills _ _ (F.kind κ).pts _ ((F.kind κ).isSlot v.wire.slot) C'.1 _ (y κ o)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh κ o v z) j trivial
      simpa [z, ← hsl v z] using this

end MoulinCores.Run.Mixed
