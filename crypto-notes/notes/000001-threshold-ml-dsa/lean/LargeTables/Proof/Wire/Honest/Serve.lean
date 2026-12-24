import LargeTables.Proof.Wire.Honest.Asks

/-! # Honest runs on messages: one list, and both lists -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus Position)
open MoulinCores (Chal Valid commitment)
open LargeTables.Signer.Honest (Guide Late Full numbers zAt PassAt plusAt Chosen Told Frame Ready Stocked after only_call only_bind only_mapM releases_late
  serveList_eq finish finish_late rest_late serve_late chosen_of law_digest law_each law_challenge law_via enter_apply ready_first ready_second sum_cut)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R}
  {G : Guide p} {sealed : Prop} {sums : List Sums} {n : ℕ} {V : Vault p} {b : Name → Fin p.T → R.K} {m : p.Party → Mine R} {l : Listing p} {s₀ s : St R}

/-- The vault with the table of H₊. -/
def whole (s : St R) : Vault p := { s.2.vault with shifts := s.2.desk.shifts }
theorem law_accepts {e} (pk : PK) (x : Bytes) (σ : Sig) (s : St R) : lawWith (host H g C Q C' key named e) (accepts LargeTables.hashed 55 pk x σ) s =
    PMF.pure (Valid H pk x σ, s) := by
  have e : (accepts LargeTables.hashed 55 pk x σ : Adversary p Prop) = (accepts call 55 pk x σ : Common.P Prop).via LargeTables.hashed := by simp [via_accepts']
  rw [e, law_via law_hashed]
  simp only [accepts, verify, recompute, digest]
  refine (PMF.pure_map _ _).trans (congrArg _ (Prod.ext (propext ?_) rfl))
  simp only [Valid, accepts, verify, recompute, digest, pure_bind]
  exact ⟨fun h => congrArg pure (eq_true h), fun h => of_eq_true (Prog.ret.inj h)⟩
theorem serve_run (fit : Fits C C' key n V b m l) (sz : Sizes H g C key G sums V b l sealed) (h : Ready key l C s₀.2.desk.book)
    (base : Base C sealed sums V m l s₀ s₀) (blank : Blank s₀.1 l.coin) (plan : List ℕ) (hp : plan.sum = l.positions.length) :
    All H g C C' Q key named G sealed sums (serveList C key.pub sums l plan) s₀ fun o t => l.msg ∈ t.2.desk.book.signed ∧ (sealed → Shut sums V t.1.log) ∧
      Told H key G V (whole t) l sums o ∧ ∀ x ∈ o, Base C sealed sums V m l s₀ t ∧
        (p.chain → ∀ j ∈ l.signers \ C, t.2.desk.book.mark j = after l x.position (s₀.2.desk.book.mark j)) := by
  rw [serveList_eq]
  refine (list_round fit h base blank).bind (fun _ => rest_late ..) fun o s ⟨ba, loc, sg, bl, toss⟩ => ?_
  refine (?_ : ∀ κ, κ = V.coins l.coin → All H g C C' Q key named G sealed sums (((l.signers \ C).toList.mapM fun j => ask (.number j l.coin κ)) >>= fun o =>
    releases (l.signers \ C).toList l.coin (((o.getLastD none).bind (·.2)).getD []) plan 0 >>= finish C key.pub sums l κ) s _) _ toss
  rintro _ rfl
  refine ((All.late (rest_late ..) s).mono fun _ _ k => k.signed sg).and ?_
  have loc' := fun j hj => And.intro (loc j hj).1 (loc j hj).2.1
  by_cases full : Full H key G V l
  swap
  · refine (number_closed h.key full ba loc' bl.2.1 h.some).bind (fun _ => only_bind (releases_late ..) (finish_late _ _ _ _)) fun o t ⟨c, dr⟩ =>
      (releases_closed c _ _ _).bind (finish_late _ _ _ _) fun r u ⟨e, e'⟩ => ?_
    subst e e'
    exact .pure ⟨c.2.2.2, .inl ⟨full, rfl, dr⟩, nofun⟩
  refine (number_round fit h.key h.some full ba loc' bl).bind (fun _ => only_bind (releases_late ..) (finish_late _ _ _ _)) fun o s ⟨ph, D⟩ => ?_
  rw [D]
  refine (releases_run fit sz h.key h.some h.form.2.2.1 plan (counts := []) ph (by simpa using hp) (by simp)).bind (finish_late _ _ _ _) fun r t x => ?_
  rcases x with ⟨rfl, x, sf⟩ | ⟨i, counts, rfl, pa, no, st⟩
  · exact .pure ⟨sf, .inr ⟨full, fun i hi => (x i hi).2, .inl ⟨rfl, fun i hi => (x i hi).1⟩⟩, nofun⟩
  have late := finish_late (C := C) key.pub sums l (V.coins l.coin) (some (i, zAt H key G V l i))
  obtain ⟨y, j, c⟩ := chosen_of (full i (by have := st.le; omega))
  have hs (x) : Only Late (LargeTables.hashed (p := p) x) := only_call trivial
  have tail (z : Plus) : Only Late (do
      let mu ← digest LargeTables.hashed key.pub.pk l.msg
      let h ← each 16 fun j => challengeOf LargeTables.hashed mu (p.base.candidate key.pub.1.2 y.commit z j)
      let some j := MoulinTables.firstRank fun j => (h j).2 | pure none
      let σ := p.base.assemble key.pub y z j (h j).1 (h j).2 (sums.getD y.attempt 0).1 (zAt H key G V l i)
      pure (some ⟨i, σ, if ← accepts LargeTables.hashed 55 key.pub.pk l.msg σ then some σ else none⟩) : Adversary p (Option Result)) := by
    simp only [challengeOf, digest, accepts, verify, recompute]
    refine only_bind (only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ =>
      only_bind (Signer.Honest.only_each fun _ => only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ => ?_
    split
    · repeat first | exact trivial | exact hs _ | refine only_bind ?_ fun _ => ?_
    · trivial
  rw [finish]
  simp only [c.1]
  refine (reclaim_round fit st).bind (fun _ => only_bind (only_call trivial) tail) fun _ u ⟨bu, a, mr⟩ => ?_
  refine All.bind (M := fun z w => z = plusAt G V l i ∧ w.1 = u.1 ∧ w.2.desk.book = u.2.desk.book ∧ Kept u.2 w.2) (.ask fun r hr good => ?_) tail
    fun z w ⟨e, b1, b2, kp⟩ => ?_
  · simp only [clerk] at hr
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    rw [law_move] at hz
    have kp := (below_step (.inr (.move (.late (.plus _ l i)))) u.2 trivial).1 z hz
    rw [below_plus] at hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    simp only [Book.step, bu.frame.key.trans h.key, Book.act] at hw
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hw
    rw [vault, lawWith_call] at hx
    exact ⟨(good.1 _ _ (by show x.2 _ = _; rw [(mem_lookUp.1 hx).2, enter_apply, if_pos rfl])).symm, rfl, rfl, kp⟩
  subst e
  refine .det (law_digest law_hashed ..) (.det (law_each (a := fun j => (hashAt H key l y (plusAt G V l i) j, chalAt H key l y (plusAt G V l i) j))
    fun j => by rw [law_challenge law_hashed]; simp only [chalAt, hashAt, commitment, Key.pub]) ?_)
  simp only [c.2]
  have z : zAt H key G V l i = V.masks y.attempt + modq (scale (chalAt H key l y (plusAt G V l i) j) key.2.1) := by simp only [zAt, c.1, c.c, Option.elim_some]
  rw [z]
  refine .det (law_accepts ..) (.pure ⟨b1 ▸ bu.safe, .inr ⟨full, fun k hk => ?_, .inr ⟨i, y, j, c, pa, no, rfl⟩⟩, fun x hx => ?_⟩)
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (a ▸ st.drawn k hk)
    exact fun e => by simp [whole, kp.grows _ _ hw] at e
  · cases hx
    exact ⟨⟨kp.vault.trans bu.vault, kp.mine.trans bu.mine, b2 ▸ bu.frame, b1 ▸ bu.other, b1 ▸ bu.safe⟩, b2 ▸ mr⟩

end LargeTables.Wire.Calm
