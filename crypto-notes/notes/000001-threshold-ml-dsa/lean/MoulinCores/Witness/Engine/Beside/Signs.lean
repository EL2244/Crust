import MoulinCores.Witness.Engine.Beside.Batch
import MoulinCores.Witness.Engine.Beside.Late
import MoulinCores.Proof.Engine.Rules

/-! # A run on the messages of the engine can sign beside corrupt parties -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open MoulinCores.Witness
variable {p : Profile} {F : Frame p} {C C₀ D : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {c : p.Crew} {write : ℕ → (F.setting C C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {m : ℕ}

section Side
variable {s₀ s₁ s₂ s₃ : F.Home C₀ C'} {g r₀ r₂ : F.Dg} (q₀ : s₀.desk.book.requests = []) (a₀ : Moved c .kits 0 g r₀ D s₀ s₁) (a₁ : Moved c .nonces 1 g g D s₁ s₂)
include q₀ a₀ a₁
theorem nonce_free {j} (hj : j ∈ D) : s₂.desk.book.Free j c (.nonce (1, 0)) := by
  refine ⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1 ⟨j, hj⟩, a₀.book.1 ⟨j, hj⟩, q₀]; rfl, rfl, nofun⟩
  simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
variable (a₂ : Moved c .attempts 2 g r₂ D s₂ s₃)
include a₂
theorem listed (ne : D.Nonempty) : s₃.desk.book.requests = [reqOf F c .kits ((s₀.batch g).getD 0), reqOf F c .nonces ((s₁.batch g).getD 1), reqOf F c .attempts 1] := by
  rw [a₂.book.1 ne, a₁.book.1 ne, a₀.book.1 ne, q₀, a₁.kept.2 ne, update_self]; rfl
omit q₀ in
theorem holds (most : 0 < F.most) {j} (hj : j ∈ D) : s₃.desk.book.held j (.kit (0, 0)) = some .free ∧ s₃.desk.book.held j (.nonce (1, 0)) = some (.bound (2, 0)) ∧
    (∀ b, s₃.desk.book.held j (.block ((2, 0), b)) = some (.bound (2, 0))) ∧ s₃.desk.book.phase j (2, 0) = some (.ready, { msg := [] }) := by
  have b₁ : s₂.batch g = some 1 := by rw [a₁.kept.2 ⟨j, hj⟩, update_self]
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
theorem merged_kept {M M' : F.Home ∅ C'} {s s' : F.Home C C'} {k n g rid D D'} (a : Moved c k n g rid D s s' ∧ Moved c k n g rid D' M M') (j i) (hi : i ≠ n) :
    (merged M' s').results j i = (merged M s).results j i := by
  simp only [merged]; split_ifs
  exacts [a.2.kept.1 j i hi, congrArg _ (a.1.kept.1 j i hi)]

/-- On some path the run ends with a valid signature. -/
theorem can_sign (J : Joined X m) (plain : F.tagged = false) (hm : 16 ≤ m) (good : X.profile.Ok X.matching) {ε}
    (hR : F.rings.Ok ε) {a₀ : F.Index} (ha : a₀.val = 0) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (gk : GoodKey key) (g : Fin 3 ↪ F.Dg) (msg : Bytes)
    (hw : ∀ i, ∃ x, p.Inside i x) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))))
    (lay : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) :
    ∃ hash hid, ∃ r ∈ (lawWith (onMail X N hash H T key) (coordinator X N c write lead back a₀ (g 1) msg) ({}, Real.first hid)).support,
      ∃ σ, r.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ msg ∈ r.2.1.desk.book.signed := by
  have most : 0 < F.most := ha ▸ a₀.2
  have hon := honest_signer (c := c) J
  have ne {i j : Fin 3} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  obtain ⟨a, y, V, pass, nonce, noise, -, pt⟩ := goodPoint X c m H key msg a₀ J ha gk.2.1 gk.2.2.1 gk.2.2.2 hw hc
  obtain ⟨hash, hid, num, n₀, n₁, n₂, nm, sr, pad, ch, off⟩ := exists_mail (c := c) J hm most g a
  let y₀ (j : p.Party) : Pair := ((y j).1, centred (-(bare X c write lead back key (g 1) hid (g 2) a₀ j + key.1.2.app (modq (y j).1))))
  refine ⟨hash, hid, show Meet false _ _ from ?_⟩
  rw [coordinator, lawWith_seq, mail, askOn, lawWith_call, mail_key gk.2.2.2 rfl, PMF.pure_bind]
  dsimp only
  erw [lawWith_seq, lawWith_call, game_engine, PMF.pure_map, PMF.pure_bind]
  refine .fmap ?_
  rw [lawWith_serve]
  refine .map (show Meet false (lawWith (both X N hash H T key) _ _) _ from ?_)
  rw [firstOwn]
  generalize hM : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = M₀
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home C C') = s₀
  generalize hu : ({ ({ Real.first hid with store := keyStore F C C' key } : (F.setting C C').Real) with known := some _ } : (F.setting C C').Real) = u₀
  generalize ho : ({ Real.first (blank F C C') with known := some fun _ => blank F C C', store := keyStore F C C' (key.pub.1, 0) } : (F.setting C C').Real) = o₀
  have first : Wait c key 0 hid M₀ o₀ s₀ u₀ ∧ (s₀.orders = [] ∧ M₀.orders = []) ∧ (s₀.desk.book.tries = 0 ∧ M₀.desk.book.tries = 0) ∧
      (s₀.desk.book.requests = [] ∧ M₀.desk.book.requests = []) ∧ s₀.batch = fun _ => none := by
    subst hs hu hM ho
    exact ⟨⟨⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩,
      ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩, fun _ => rfl⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  clear hs hu hM ho
  obtain ⟨bt, q₁, q₂, q₀, b₀⟩ := first
  refine (mail_batch (k := .kits) (rid := g 0) (a := a .kits) J plain good ha y₀ (lay _ _) rd bk bt nofun (by simp [q₁]) (by simp [q₂])
    (fun y h => nomatch ((carries_of most).1 h).1) (fun _ => n₀ ▸ nm ..) (n₀ ▸ sr _) (by rw [b₀]) pad ch (by simpa only [n₀] using off .kits) nofun).seq
    fun ⟨e₀, ⟨M₁, o₁⟩, s₁, u₁⟩ a₀' => ?_
  dsimp only at a₀' ⊢
  obtain ⟨w₀, z₀, tr₀, -, -, r₀⟩ := a₀'.run
  have os₀ : (∀ x ∈ s₁.orders, x.program = .kits) ∧ ∀ x ∈ M₁.orders, x.program = .kits :=
    ⟨fun x z => (a₀'.moved.1.orders x z).resolve_left (by simp [q₁]), fun x z => (a₀'.moved.2.orders x z).resolve_left (by simp [q₁])⟩
  have t₀ : s₁.desk.book.tries ≤ 0 ∧ M₁.desk.book.tries ≤ 0 := ⟨a₀'.moved.1.book.2.1.trans (by simp [q₂]), a₀'.moved.2.book.2.1.trans (by simp [q₂])⟩
  refine (mail_batch (k := .nonces) (rid := g 1) (a := a .nonces) J plain good ha y₀ (lay _ _) rd bk a₀'.before nofun
    ⟨fun x z => by simp [os₀.1 x z], fun x z => by simp [os₀.2 x z]⟩ (by simp only [reduceCtorEq, if_false]; omega)
    (fun y h => nomatch ((carries_of most).1 h).1) (fun _ => n₁ ▸ nm ..) (n₁ ▸ sr _)
    (by erw [a₀'.moved.1.kept.2 hon, update_of_ne (ne (by decide)), b₀]) pad ch (by simpa only [n₁] using off .nonces) nofun).seq
    fun ⟨e₁, ⟨M₂, o₂⟩, s₂, u₂⟩ a₁ => ?_
  dsimp only at a₁ ⊢
  obtain ⟨w₁, z₁, tr₁, d₁, -, r₁⟩ := a₁.run
  have b₁ : s₂.batch (g 1) = some 1 := a₁.moved.1.kept.2 hon ▸ update_self ..
  rw [d₁]
  refine (mail_batch (k := .attempts) (rid := g 2) (a := a .attempts) J plain good ha y₀ (lay _ _) rd bk a₁.before (fun _ => rfl)
    ⟨fun x z => (a₁.moved.1.orders x z).elim (fun y => by simp [os₀.1 x y]) (by simp [·]), fun x z => (a₁.moved.2.orders x z).elim (fun y => by simp [os₀.2 x y]) (by simp [·])⟩
    (by have := a₁.moved.1.book.2.1; have := a₁.moved.2.book.2.1; simp only [reduceCtorEq, if_false, if_true] at *; omega) (fun y h => ?_)
    (fun _ => n₂ ▸ nm ..) (n₂ ▸ sr _)
    (by erw [a₁.moved.1.kept.2 hon, update_of_ne (ne (by decide)), a₀'.moved.1.kept.2 hon, update_of_ne (ne (by decide)), b₀]) pad ch
    (by simpa only [n₂] using off .attempts) fun _ j _ => ?_).seq fun ⟨out, ⟨M₃, o₃⟩, s₃, u₃⟩ a₂ => ?_
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    exact ⟨Nat.one_lt_two, fun j hj => nonce_free q₀.1 a₀'.moved.1 a₁.moved.1 hj, fun j hj => nonce_free q₀.2 a₀'.moved.2 a₁.moved.2 hj⟩
  · rw [Common.image, modq_centred, ← add_assoc, add_neg_cancel]
  dsimp only at a₂ ⊢
  obtain ⟨w₂, z₂, tr₂, -, hy, r₂⟩ := a₂.run
  obtain ⟨tm, hy⟩ := hy rfl
  have has : (order (F := F) c .attempts (g 1) fun _ => g 1).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  have use (k) : (order (F := F) c k (g 1) fun _ => g 1).Has k a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
  have sz := J.frame.engine.1.sizes
  have lt : Honest.flat p < Common.q := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le ((Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by omega)).trans (by norm_num))
  have ld (e : F.Values) (he : e (.terms a₀) = out.2 (.terms a₀)) : (fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ) : High) =
      fun _ => ((Honest.flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) : ZMod 16) := by
    simp only [Order.sumOfCells, Order.reply, he, tm, ZMod.val_cast_of_lt lt]
  rw [ld out.2 rfl]
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := (pt (fun _ => g 1) (fun _ _ => g 1) (fun j _ => image key.1.2 (y j)) fun _ _ => rfl).2
    (fun | .kits => e₀.2 | .nonces => e₁.2 | .attempts => out.2) (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂)
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂) tm
  have rq := listed q₀.1 a₀'.moved.1 a₁.moved.1 a₂.moved.1 hon
  have rq' := listed q₀.2 a₀'.moved.2 a₁.moved.2 a₂.moved.2
  let hd : F.rings.Holds := { (default : F.rings.Holds) with
    top e := (F.groupSlot 0 (F.e.seat e.1).1, fun j => F.embE (z₂ .bit (.inr (.inl (a₀, e))) j)), point i := ((default : F.Position), fun j => F.embQ (z₂ .residue (true, a₀, i) j))
    product i := ((default : F.Position), fun j => F.embP (z₁ .wide (a₀, some i) j)), mask := ((default : F.Position), fun j => F.embP (z₀ .wide (a₀, none) j))
    cells i := (F.kitSlot 0, fun j => F.embE (z₀ .bit (.inr (.inr (a₀, i))) j)) }
  have ready : ReadyAt c key 2 none hd (merged M₃ s₃) V fun _ => (Honest.flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) := by
    have st := a₂.before.1.calm
    have nd : (merged M₃ s₃).named = default := a₂.before.1.keyed.2
    refine ⟨a₂.before.1.keyed.1, ⟨nd, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩,
      ⟨⟨_, congrArg (·[2]?) rq, rfl, if_pos most, fun _ => rfl⟩, _, congrArg (·[0]?) rq, rfl⟩,
      ⟨congrFun st.1 _, congrFun st.2.1 _, congrFun st.2.2.1 _, st.2.2.2.1, st.2.2.2.2.1, a₂.moved.1.book.2.2.1 hon rfl⟩,
      fun j hj => ?_, fun j hj => ?_, nonce, noise.trans (sum_congr rfl fun j hj => (hy j hj).symm)⟩
    · simp only [merged, Front.book, Option.getD_none]
      split_ifs with z
      exacts [holds a₀'.moved.2 a₁.moved.2 a₂.moved.2 most (mem_inter.2 ⟨hj, z⟩), holds a₀'.moved.1 a₁.moved.1 a₂.moved.1 most (mem_sdiff.2 ⟨hj, z⟩)]
    obtain ⟨x₀, f₀, -, p₀⟩ := r₀ j hj
    obtain ⟨x₁, f₁, -, p₁⟩ := r₁ j hj
    obtain ⟨x₂, f₂, sh, p₂⟩ := r₂ j hj
    replace f₀ := (merged_kept a₂.moved j 0 (by decide)).trans ((merged_kept a₁.moved j 0 (by decide)).trans f₀)
    replace f₁ := (merged_kept a₂.moved j 1 (by decide)).trans f₁
    refine ⟨funext fun i => ?_, ?_⟩
    · obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h']
      erw [f₂]
      refine congrFun (ld _ ?_) i
      have ro : (truePlan X c write lead back key .attempts (g 1) w₂).prog.role _ = _ := role_terms has
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .terms ⟨0, h'⟩) has (by simp [cls]) _
    · rw [Home.points, Rings.Outputs.zip, nd, Rings.Outputs.mk.injEq]
      refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, funext fun i => ?_, rfl, ?_, funext fun i => ?_⟩
      · rw [point_at ha f₂, p₂ _ _ (F.groupSlot 0 (F.e.seat x.1).1) fun u hu => by
          cases (if_pos has).symm.trans hu; exact congrArg (F.groupSlot · _) ha, v₁]
        exact map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
      · rw [point_at ha f₂, p₂ _ _ default fun u hu => by cases (if_pos has).symm.trans hu; exact slot_core .., v₂]
        exact map_fill' F.embQ J.frame.points.1 (F.isSlotQ _) (J.frame.slots.1 _) ..
      · rw [point_at ha f₁, p₁ _ _ default fun u hu => by cases (if_pos (use _)).symm.trans hu; rfl, v₃]
        exact map_fill' F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
      · rw [point_at ha f₀, p₀ _ _ default fun u hu => by cases (if_pos (use _)).symm.trans hu; rfl, v₄]
        exact map_fill' F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
      · rw [point_at ha f₀, p₀ _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (use _)).symm.trans hu; exact congrArg F.kitSlot ha, v₅]
        exact map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
  have rs (z : (p.signers c ∩ C).Nonempty) : M₃.desk.book.requests = s₃.desk.book.requests := by erw [rq, rq' z, bt.2.2 z, a₀'.before.2.2 z]
  exact .of_all fun r hr =>
    let ⟨u, v⟩ := signs_after J.profile hR J.setting.within hN hN' gk.2.2.2 ⟨a₂.before.2.1.keyed.1.trans a₂.before.1.keyed.1.symm, rs,
      a₂.before.2.1.keyed.2.trans a₂.before.1.keyed.2.symm⟩ a₂.before.2.1.calm a₂.before.1.calm ready r hr
    ⟨_, v pass, pass.2.2.2, u⟩

theorem signs_of (good : ProgramsGood) : SignsBeside := by
  intro p F C C' X c k ε N write lead back a₀ g msg J plain hk hR ha hN hN' hw lay rd bk
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  obtain ⟨hash, hid, r, hr, σ, e, hv, hs⟩ := can_sign (c := c) (lead := lead) (back := back) (H := fun _ => o)
    (T := fun _ => Classical.arbitrary _) J plain hk
    (good p F C C' X J.profile J.frame J.rules J.setting.within).1 hR ha hN hN' gk g msg hw ho lay rd bk
  exact real_of_fixed (mem_signing hkey hr e hv hs)
/-- **A run on the messages of the engine can sign beside corrupt parties that follow the steps.** -/
theorem signsBeside : SignsBeside := signs_of programsGood
theorem signsEach : SignsEach := fun p F C C' X _ _ _ _ _ _ _ _ g msg _ _ _ J plain hk hR ha hN hN' hw lay rd bk gk hc =>
  can_sign J plain hk (programsGood p F C C' X J.profile J.frame J.rules J.setting.within).1 hR ha hN hN' gk g msg hw hc lay rd bk

end MoulinCores.Run.Mixed
