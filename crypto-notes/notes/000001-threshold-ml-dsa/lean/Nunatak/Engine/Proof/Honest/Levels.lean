import Nunatak.Engine.Proof.Honest.Held
import Nunatak.Engine.Proof.Honest.Once
/-! # Two honest signers may run on shapes: the proof -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts Inputs
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

namespace Setup
variable [EarlyRule] {S : Setup F M} {Θ : SeedTable F M} {z : RState F M} {st : EagerState F M} {T : Table F M}
  {g : SlipKind → ℝ≥0∞} {r : Run F M} {rq : Request} {sd : Sid}
omit [EarlyRule] in
theorem trueCoin_of_pair {r' : Run F M} {P P' : Part F M} {gs} {b : Body F} (hm : r'.me = 1 - r.me)
    (h : Pair T (S.own Θ r rq sd) (S.own Θ r' rq sd) P P' gs r.st r'.st b) :
    Play.real.trueCoin (S.own Θ r rq sd) (r.otherInputs S.a.2 rq sd (S.seeds Θ rq sd)) r.st b := fun x hx => by
  rw [h.trueCoin x hx]; simp only [Run.inputs, Run.otherInputs, hm]

/-- **Levels and ends may be erased** under a corrupt dealer, with the test of a signer's proof on the gap of the dealer's pair. -/
theorem agrees_levels (hκ : S.κ.Reads S.c) (h : S.Held Θ ((z, st), T)) :
    S.Agrees eraseLevels True Θ Θ Play.real mid z st T g fun _ => False := by
  refine ⟨fun r _ r' _ _ _ _ _ _ => gs_kept rfl r r', fun _ _ _ => .inl rfl, ?_, ?_⟩
  · intro i r rq sd x mac hi hq hs _ _ _ hl Ψ hΨ
    have hp := (Run.request_some hq).1
    have hn := named_of_run h.good (List.mem_of_getElem? hi) hq hs
    by_cases hb : BothHonest S.c r.plan.roles
    swap; · exact other_part (alike_refl ..) hb hp (fun _ => rfl) (fetched_readZ rq sd) hl x mac hΨ
    have h' := held_fetch h hn hl
    have hk := key_held h'.good h'.keyed (fetched_readZ rq sd) ((S.readZ_frame Θ rq sd z st).1.2.1 ▸ hn) (hidden_of_both (hp ▸ hb))
    rw [pick_both _ hb, pick_both _ hb, partAfter_eq, partAfter_eq]
    have hI : Run.inputs F M S.a.2 (eraseLevels.run S.c r) rq sd (mid.view (S.seeds Θ rq sd)) = S.own Θ r rq sd := by
      simp only [Eraser.run, Eraser.pick_both _ hb]; rfl
    rw [hI, real_view]
    refine part_frame hp (not_end_partIn _) (by rfl) (by rfl) (fun _ => ?_) (fun _ P _ T₁ _ => ?_) (fun _ P _ _ T₁ _ => ?_) hΨ
    all_goals rw [Eraser.pick_both _ hb]
    · rw [show (eraseLevels : Eraser F M).part = id from rfl, Option.map_id_apply]
      simp only [mid, Play.shifted, Play.real]
    · exact Agree.of_avoids (avoids_end (plain_digests ..).2)
    · exact next_levels _ _ _ ⟨trivial, hk⟩ _ _
  · intro i r rq sd P b hi hq hs hP _ _ ho hl Ψ hΨ
    have hp := (Run.request_some hq).1
    have hn := named_of_run h.good (List.mem_of_getElem? hi) hq hs
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
    have h' := held_fetch h hn hl
    by_cases hb : BothHonest S.c r.plan.roles
    swap; · exact other_take hκ (fun _ => rfl) (alike_refl ..) h'.good (f.2.1 ▸ hn) hb hp (fun _ => rfl) (fetched_readZ rq sd) hl P b
    have hk := key_held h'.good h'.keyed (fetched_readZ rq sd) (f.2.1 ▸ hn) (hidden_of_both (hp ▸ hb))
    obtain ⟨r', P', gs, -, b₂, -, -, -, -, b₇, pr⟩ := pair_of h' (f.1 ▸ List.mem_of_getElem? hi) hb hq hs hP
      (by unfold Relayed; rw [f.1]; exact ho hb)
    rw [pick_both _ hb, pick_both _ hb, real_view]
    have hI : Run.inputs F M S.a.2 (eraseLevels.run S.c r) rq sd (mid.view (S.seeds Θ rq sd)) = S.own Θ r rq sd := by
      simp only [Eraser.run, Eraser.pick_both _ hb]; rfl
    refine take_frame hκ (alike_refl ..) (fun _ => rfl) hp (fun _ => by exact ⟨rfl, rfl⟩) (fun h => absurd hb h)
      (fun r' hr' hs' => (plan_eq h'.good hr' (f.2.1 ▸ hn) hs').2.trans hp) (take_agree _ ?_ fun y _ _ => ?_)
      ⟨fun _ => trueCoin_of_pair b₂ pr, fun _ => trivial⟩ fun s k => ?_
    all_goals rw [Eraser.pick_both _ hb, hI]
    · refine accepts_levels _ _ _ _ _ _ pr.mine.dig pr.fin fun a₁ a₂ a₃ w T' a₄ a₅ => ?_
      rw [show (eraseLevels : Eraser F M).part = id from rfl, id, b₇]
      exact pr.pass (by simp only [Run.otherInputs, Run.inputs, b₂]; rfl) a₁ a₂ a₃ w a₄ a₅
    · exact next_levels _ _ _ ⟨trivial, hk⟩ _ _
    · exact congrFun (gFresh_eq _ fun m => (halvesOf_levels s m).symm) k

omit [EarlyRule] in
theorem seedD_own (r : Run F M) :
    (S.own Θ r rq sd).seedD = if (S.own Θ r rq sd).me = 0 then S.seeds Θ rq sd 0 else S.seeds Θ rq sd 1 := by
  simp only [Run.inputs]
  rcases r.me with ⟨_ | _ | _, h⟩ <;> first | rfl | omega
omit [EarlyRule] in
/-- With no corrupt party, a run's part and digests are those of the dealer's message. -/
theorem clean_run {u : U F M} (h : S.Held Θ u) (hc : S.c.active = false) (hr : r ∈ u.1.1.runs) (hq : r.request = some rq)
    (hs : r.sid = some sd) {P : Part F M} (hP : r.st.part = some P) {out gs plain first w}
    (ho : replay u.2 (S.deal Θ rq sd) = some out)
    (hcl : Clean u.2 S.a.2 rq sd (S.seeds Θ rq sd 0) (S.seeds Θ rq sd 1) out gs plain first w) :
    P = plain r.me ∧ r.gs = some gs := by
  have no (x) : ¬ S.c.At r.plan.roles x := fun h => by simp [h.1] at hc
  obtain ⟨gs', a₁, a₂, a₃⟩ := (h.runs r hr ⟨no _, no _⟩).part rq sd P hq hs hP
  obtain ⟨out', b₁, b₂⟩ := a₃ fun h => by simp [h.1] at hc
  obtain rfl : out = out' := Option.some.inj (ho.symm.trans b₁)
  obtain ⟨c₁, c₂, -⟩ := hcl.run (S.own Θ r rq sd) rfl rfl rfl (seedD_own r)
  obtain rfl : P = plain r.me := Option.some.inj (b₂.symm.trans c₁)
  exact ⟨rfl, a₁.trans (congrArg some (Option.some.inj (a₂.dig.symm.trans c₂)))⟩
omit [EarlyRule] in
theorem clean_of_run {u : U F M} (h : S.Held Θ u) (hc : S.c.active = false) (hr : r ∈ u.1.1.runs) (hq : r.request = some rq)
    (hs : r.sid = some sd) {P : Part F M} (hP : r.st.part = some P) : ∃ out gs plain first w,
      replay u.2 (S.deal Θ rq sd) = some out ∧
      Clean u.2 S.a.2 rq sd (S.seeds Θ rq sd 0) (S.seeds Θ rq sd 1) out gs plain first w := by
  have no (x) : ¬ S.c.At r.plan.roles x := fun h => by simp [h.1] at hc
  obtain ⟨-, -, -, a₃⟩ := (h.runs r hr ⟨no _, no _⟩).part rq sd P hq hs hP
  obtain ⟨out, b₁, -⟩ := a₃ fun h => by simp [h.1] at hc
  obtain ⟨gs, plain, first, w, hcl⟩ := clean_of_replay ((Run.request_some hq).1 ▸ (h.good.honest r hr).2.2) b₁
  exact ⟨out, gs, plain, first, w, b₁, hcl⟩

/-- **All values may be erased** when no party is corrupt. -/
theorem agrees_all (hκ : S.κ.Reads S.c) (hc : S.c.active = false) (h : S.Held Θ ((z, st), T)) :
    S.Agrees eraseAll True Θ Θ Play.real Play.quiet z st T g fun _ => False := by
  have both (roles : Roles) : BothHonest S.c roles := ⟨fun h => by simp [h.1] at hc, fun h => by simp [h.1] at hc⟩
  have na : ¬ S.c.active := by simp [hc]
  refine ⟨fun r hr r' hr' sd hs hs' _ hm => ?_, fun _ _ _ => .inl rfl, ?_, ?_⟩
  · obtain ⟨rq, hq, hn⟩ := h.good.names.runs r hr sd hs
    have hq' := (plan_eq h.good hr' hn hs').1
    obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.1 (h.good.sentPart r' hr' hm)
    obtain ⟨out, gs, plain, first, w, ho, hcl⟩ := clean_of_run h hc hr' hq' hs' hP'
    simp only [Eraser.run, Eraser.pick_both _ (both _), (clean_run h hc hr' hq' hs' hP' ho hcl).2]
    rcases hP : r.st.part with _ | P
    · simp [(h.runs r hr (both _)).none hP]
    · simp [(clean_run h hc hr hq hs hP ho hcl).2]
  · intro i r rq sd x mac hi hq hs hP _ hx hl Ψ hΨ
    have hp := (Run.request_some hq).1
    have hm := List.mem_of_getElem? hi
    have hn := named_of_run h.good hm hq hs
    obtain ⟨f, fd, -⟩ := S.readZ_frame Θ rq sd z st
    have h' := held_fetch h hn hl
    have hk := key_held h'.good h'.keyed (fetched_readZ rq sd) (f.2.1 ▸ hn) (hidden_of_both (both _))
    rw [pick_both _ (both _), pick_both _ (both _), partAfter_eq, partAfter_eq, real_view]
    have key (hg : GivenAt S.c (S.readZ Θ rq sd z st).dealt rq sd (cutPart rq x) mac) : ∃ gs P,
        (S.own Θ r rq sd).unpad (cutPart rq x) = some P ∧ replay T ((S.own Θ r rq sd).digests P) = some gs ∧
        ∀ s, (replay T ((S.own Θ r rq sd).firstPart P s)).isSome := by
      obtain ⟨d, d₁, rfl, rfl, d₄⟩ := hg fun h => na h.1
      obtain ⟨gs, plain, first, w, hcl⟩ := clean_of_replay (hp ▸ (h.good.honest r hm).2.2) (h'.dealt d d₁)
      obtain ⟨c₁, c₂, c₃, -⟩ := hcl.run (S.own Θ r d.1 d.2.1) rfl rfl rfl (seedD_own r)
      have e : sideOf r.me d.2.2 = cutPart d.1 x := by
        unfold sideOf
        rcases x with p | p
        · rw [if_pos (hx.1 rfl)]; exact congrArg Sum.inl (congrArg Prod.fst d₄)
        · rw [if_neg fun e => by simpa using hx.2 e]; exact congrArg Sum.inr (congrArg Prod.fst d₄)
      exact ⟨gs, _, e ▸ c₁, c₂, fun s => by rw [c₃ s]; rfl⟩
    refine part_frame hp (not_end_partIn _) (by rfl) (by rfl) (fun hg => ?_) (fun hg P hP' T₁ hT => ?_)
      (fun hg P hP' _ T₁ hT => ?_) hΨ
    all_goals rw [Eraser.pick_both _ (both _)]; obtain ⟨gs, P₀, a₁, a₂, a₃⟩ := key hg
    · rw [real_plain, a₁]
      have : P₀.isLeft = (cutPart rq x).isLeft := by
        unfold unpad at a₁
        rcases x with p | p <;> dsimp only [cutPart, Sum.map_inl, Sum.map_inr] at a₁ <;> split_ifs at a₁ <;>
          rw [← Option.some.inj a₁] <;> rfl
      rcases x with p | p <;> rcases P₀ with q | q <;> first | rfl | cases this
    · rw [real_plain, a₁] at hP'
      obtain rfl := Option.some.inj hP'
      intro G
      simp only [Play.real, Play.quiet, lr, mean_replay _ (replayMono _ _ _ _ hT a₂), mean_lawWith_pure]; rfl
    · rw [real_plain, a₁] at hP'
      obtain rfl := Option.some.inj hP'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (a₃ { r.st with part := some P₀ })
      refine next_all _ _ _ _ _ rfl ⟨trivial, hk⟩ (by rw [replayMono _ _ _ _ hT a₂]; rfl)
        (by rw [replayMono _ _ _ _ hT hy]; rfl) fun hs => ?_
      have := hs.2
      simp [coinsIn, (h.good.noPart r hm hP).2.1] at this
  · intro i r rq sd P b hi hq hs hP _ _ ho hl Ψ hΨ
    have hp := (Run.request_some hq).1
    have hn := named_of_run h.good (List.mem_of_getElem? hi) hq hs
    obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
    have h' := held_fetch h hn hl
    have hm : r ∈ (S.readZ Θ rq sd z st).runs := f.1 ▸ List.mem_of_getElem? hi
    have hk := key_held h'.good h'.keyed (fetched_readZ rq sd) (f.2.1 ▸ hn) (hidden_of_both (both _))
    obtain ⟨r', P', gs, b₁, b₂, b₃, b₄, -, b₆, -, pr⟩ := pair_of h' hm (both _) hq hs hP
      (by unfold Relayed; rw [f.1]; exact ho (both _))
    obtain ⟨out, gs', plain, first, w, ho', hcl⟩ := clean_of_run h' hc hm hq hs hP
    obtain ⟨rfl, -⟩ := clean_run h' hc hm hq hs hP ho' hcl
    obtain ⟨rfl, -⟩ := clean_run h' hc b₁ b₄ b₃ b₆ ho' hcl
    obtain ⟨-, -, c₃, c₄, -, c₆⟩ := hcl.run (S.own Θ r rq sd) rfl rfl rfl (seedD_own r)
    obtain ⟨-, -, d₃, d₄, d₅, -⟩ := hcl.run (S.own Θ r' rq sd) rfl rfl rfl (seedD_own r')
    have hoo : (S.own Θ r' rq sd).other = r.me := other_other pr.me
    rw [pick_both _ (both _), pick_both _ (both _), real_view]
    refine take_frame hκ (alike_refl ..) (fun h => absurd h na) hp (fun h => absurd h na) (fun h => absurd (both _) h)
      (fun r' hr' hs' => (plan_eq h'.good hr' (f.2.1 ▸ hn) hs').2.trans hp) (take_agree _ ?_ fun y hy ha => ?_)
      ⟨fun _ => trueCoin_of_pair b₂ pr, fun _ => trivial⟩ fun s k => ?_
    all_goals rw [Eraser.pick_both _ (both _)]
    · refine accepts_all _ _ _ _ _ _ _ _ rfl pr.mine.dig (c₃ _) pr.fin (fun a₂ a₃ => ⟨_, ?_, fun a₁ =>
        (pr.pass (J := S.own Θ r' rq sd) rfl a₁ a₂ a₃ _ (extends_refl _) c₄).2 ?_⟩) fun a₁ => ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact replay_bind_some.2 ⟨_, c₄, rfl⟩
      · have e : (S.own Θ r rq sd).gap (plain r.me) r.st (S.own Θ r' rq sd) (plain r'.me) (w (S.own Θ r rq sd).other) = 0 :=
          c₆ (S.own Θ r' rq sd) rfl rfl rfl b₂ (seedD_own r') r.st
        rw [e]; simp
      · obtain rfl : first r'.me = x := Option.some.inj ((d₃ _).symm.trans ((pr.theirs.sent _ b pr.next).2.2 x hx))
        have ht := hcl.test
        show (first r'.me).1 = (first r.me).1 ∧ if r.me = 0 then Check.Field.test F (first r.me).2 (first r'.me).2
          else Check.Field.test F (first r'.me).2 (first r.me).2
        rw [b₂]
        rcases r.me with ⟨_ | _ | _, hlt⟩
        · exact ⟨ht.1.symm, ht.2⟩
        · exact ⟨ht.1, ht.2⟩
        · omega
      · have h5 := (a₁.2.2.2.1 (by rw [hx]; rfl)).1
        rw [pr.trueCoin x hx]
        refine ⟨fun h0 j => ?_, ?_⟩
        · have hne : (⟨(coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) ≠ 0 := fun e => by
            have := congrArg Fin.val e
            change (coinsIn r.st).length % 5 = 0 at this; omega
          simp only [shown, if_neg hne]
          exact (((((S.own Θ r' rq sd).seedD sd).coins r.me).2 _).2 : ∀ i, _ ≠ F.nd i) j
        · have e : (if (S.own Θ r' rq sd).me = 0 then S.seeds Θ rq sd 1 else S.seeds Θ rq sd 0) = (S.own Θ r rq sd).seedD := by
            simp only [Run.inputs, b₂]
            rcases r.me with ⟨_ | _ | _, h⟩ <;> first | rfl | omega
          rw [e, hoo] at d₅
          exact congrFun d₅ _
    · have hT := grows hy
      have s := (pr.mine.mono hT).took (shape_of_accepts hy ha) fun x hx => by rw [pr.trueCoin x hx]
      refine next_all _ _ _ _ _ rfl ⟨trivial, hk⟩ (by rw [s.dig]; rfl) (Option.isSome_iff_exists.2 ⟨_, replayMono _ _ _ _ hT (c₃ _)⟩) fun hs => ?_
      rw [s.coins 0 (by have := hs.2; omega)]
      rw [hoo] at d₄
      exact Option.isSome_iff_exists.2 ⟨_, replayMono _ _ _ _ hT d₄⟩
    · rfl

theorem held_step {x} {u : U F M} (hu : S.Held Θ u) {y} (hy : y ∈ (S.host Θ Play.real x u).support) (hl : first y.2 = none) :
    S.Held Θ y.2 := (moves_step x u hy).keeps (fun _ _ m hl h => held_move m hl h) (first_none.1 hl) hu
theorem run_honest (hκ : S.κ.Reads S.c) {α : Type} (p : Common.Prog (FCall S.W F M) (FReply S.W F M) α) (f : α × Log → ℝ≥0∞) :
    (mean (unif (SeedTable F M)) fun Θ => mean (lawWith (S.host Θ Play.real) p startEager) (final f g)) =
      mean (unif (SeedTable F M)) fun Θ =>
        mean (lawWith (S.host Θ (if S.c.active then Play.dealer else Play.quiet)) p startEager) (final f g) := by
  rcases hc : S.c.active with _ | _
  · exact mean_congr _ fun Θ _ => run_abs held_start (fun _ h => ⟨h.good, fun _ => h.keyed⟩)
      (fun _ _ hu _ hy hl => held_step hu hy hl) (fun _ _ _ h _ => agrees_all hκ hc h) p f
  · refine (mean_congr _ fun Θ _ => run_abs held_start (fun _ h => ⟨h.good, fun _ => h.keyed⟩)
      (fun _ _ hu _ hy hl => held_step hu hy hl) (fun _ _ _ h _ => agrees_levels hκ h) p f).trans ?_
    rw [run_fresh hκ hc]
    exact mean_congr _ fun Θ _ => run_halves hκ p f
end Setup
end Nunatak.Engine.Honest
namespace Nunatak.Engine
open Common Nunatak.Protocol
open scoped ENNReal

/-- **Two honest signers may run on shapes, up to the first slip.** -/
theorem honestFirst : HonestFirst := by
  intro _ H E F M Fpr c a s named keys pc κ hκ α p f g
  have := Honest.Setup.run_honest (S := ⟨H, E, Fpr, c, a, s, named, keys, pc, κ⟩) (g := g) hκ p f
  simp only [Honest.Setup.host, hostPlay, Honest.play_real] at this
  exact this
/-- **Two honest signers may run on shapes, on live runs.** -/
theorem honestAgree : HonestAgree := by
  intro _ H E F M Fpr c a s named keys pc κ hκ α p f hf
  have e (r : α × Honest.U F M) : f (r.1, seenEager r.2) =
      (firstEager r.2).2.elim ((fun x : α × Log => f (x.1, x.2, 0)) (r.1, (firstEager r.2).1)) fun _ => 0 := by
    unfold seenEager firstEager
    rcases r.2.1.1.slips with _ | ⟨k, l⟩
    · rfl
    · exact hf _ _ _ (Nat.succ_pos _)
  simp only [e]
  exact honestFirst H E F M Fpr c a s named keys pc κ hκ α p (fun x => f (x.1, x.2, 0)) fun _ => 0
end Nunatak.Engine
