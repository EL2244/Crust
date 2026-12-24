import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Lists
/-! # The values that a holder knows follow from seeds and table -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (Cover not_blind)
open Refine.SeedEngineFirm.Honest.Parts (passes shown' Quiet mem_moved)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y z : Member} {out reply : Bytes} {P : Plan} {u : Party} {ws : List Vec}
  {m m' s : Mem} {j w : ℕ}

/-- The input place p shows v, the value of its wire less the drawn value of its mask. -/
def Entry (T : Table) (P : Plan) (j : ℕ) (s : Mem) (p : ℕ) (v : Vec) : Prop := let c := step P p
  ∀ a ∈ c.mask, ∀ o ∈ c.out, (∃ G i, (node P a.val).op = .Drawn G i) ∧ Knows P a.val j ∧ T.values a.val = s.values a.val ∧
    Values c.ring c.count.val (T.values a.val) ∧ Values c.ring c.count.val (T.values o.val) ∧ v = (T.values o.val).sub (T.values a.val)
/-- The values of a wire that holder j knows. -/
inductive Worth (T : Table) (P : Plan) (j : ℕ) (s : Mem) : ℕ → Vec → Prop
  | drawn {w : ℕ} {G i} : (node P w).op = .Drawn G i → Knows P w j → Worth T P j s w (s.values w)
  | set {w : ℕ} {U} : (node P w).op = .OfSet U → Knows P w j → Worth T P j s w (T.values w)
  | sum {w : ℕ} (X : ℕ → Vec) : Local (node P w).op → (∀ U, (node P w).op ≠ .OfSet U) → Knows P w j →
      (∀ a ∈ operands (node P w).op, Worth T P j s a (X a)) → Worth T P j s w (Batch.linear (node P w) X T.publics)
  | input {w p a : ℕ} {u G i} : keptAs P w = some (p, a) → (step P p).public = some u → (node P a).op = .Drawn G i → Knows P a j →
      Values (node P w).ring (node P w).count.val (T.values w) → T.publics u.val = (T.values w).sub (s.values a) → Worth T P j s w (T.values w)
/-- A sum of bits. -/
def Summed (P : Plan) (w : ℕ) : Prop := Local (node P w).op ∧ ∀ U, (node P w).op ≠ .OfSet U
theorem kept_of (F : FirmOk P) (O : Bridge.Once P) {p} (hp : p < P.steps.val.length) {a} (ha : a ∈ moves (step P p)) :
    keptAs P a.2.val = some (p, a.1.val) := by
  have mem {b} := mem_moved (l := List.range P.steps.val.length) (b := b) F.toFramed fun _ => List.mem_range.1
  cases e : (((List.range P.steps.val.length).flatMap fun p => (keptBy (step P p)).map (p, ·)).filter (·.2.1 = a.2.val)).getLast? with
  | none => simpa using List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 e) (p, a.2.val, a.1.val) (mem.2 ⟨List.mem_range.2 hp, a, ha, rfl⟩)
  | some b =>
    obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? e)
    obtain ⟨hq, c, hc, ec⟩ := mem.1 m1
    have same := O _ (List.mem_range.1 hq) p hp c hc a ha (by simpa [ec] using m2)
    rw [keptAs, e, Option.map_some, (flows F).once _ (List.mem_range.1 hq) p hp c hc a ha same, ec, same]
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
include W A al K
theorem Pace.entries (h : Pace aes k T H x) (E : Entered x.plan) : ∀ p < x.plan.steps.val.length, (step x.plan p).round.val ≤ x.done →
    (∃ i, (step x.plan p).kind = .Input i ∧ i.val = x.me) → p < x.plan.steps.val.length → ∀ u ∈ (step x.plan p).public,
      Entry T x.plan x.me (seeded aes k x) p (T.publics u.val) := fun p hp r q lt =>
  (h.lists W A al K (rid := x.rid) (Q := fun p => (∃ i, (step x.plan p).kind = .Input i ∧ i.val = x.me) ∧ p < x.plan.steps.val.length)
    (Says := Entry T x.plan x.me (seeded aes k x)) (fun a u z y out ws g n S e1 e2 e3 p hp ⟨⟨i, q, ei⟩, lt⟩ => by
      have kz := S.knowing g.good n (e1 ▸ E) (g.knowing W A al K (e1 ▸ E)).1
      have F := h.firm
      have hm := F.toFramed.degree
      obtain ⟨b, o, eb, eo⟩ := Safe.masked_of (F.steps p lt) (.inr ⟨i, q⟩)
      have sd := (F.steps p lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [q] at sd
      obtain ⟨w1, w2, op, -, -⟩ := (flows F).wires p lt (b, o) (mem_moves.2 (.inl ⟨eb, eo⟩))
      obtain ⟨_, St⟩ := S.typed
      have c := S.cover
      have ow := (S.owed p (e1 ▸ hp)).2 (List.mem_filter.2 ⟨by rw [S.same.1, S.same.2.1, e1]; exact hp, decide_eq_true (by
        rw [S.same.1, S.same.2.2.1, e1, e2]
        refine ⟨by simp [Batch.Sends, sd.2.1, ei], Relay.unpacked_of_kind F.toFramed lt (by simp [q]) (by simp [q]), ?_⟩
        rw [if_pos ⟨i, .inl q⟩]
        rintro ⟨-, _, c⟩; cases q.symm.trans c)⟩)
      simp only [seeded, e1, e2, e3] at kz St c
      simp only [S.same.1, e1, q, eb, eo, Option.toList_some, List.mem_append, List.mem_singleton, forall_eq_or_imp, forall_eq] at ow
      have tell {w} (i : IsWire x.plan w (step x.plan p).ring (step x.plan p).count.val) (t : (z.mem.values w).There) :=
        i.2.1 ▸ i.2.2 ▸ Honest.Pair.told_of_vec hm (St.value i.1) t
      obtain ⟨kn, dv⟩ := kz _ w1.1 ow.2
      obtain ⟨G, n', dr⟩ : ∃ G i, (node x.plan b.val).op = .Drawn G i :=
        (Honest.Parts.mask_kind (F.steps p lt) (a := (b, o)) (mem_moves.2 (.inl ⟨eb, eo⟩))).resolve_right fun ⟨c, e⟩ => by
          have := (F.nodes _ w1.1).2.2.2.2
          rw [e] at this
          simp [Knows, this.2.2.2.2.2] at kn
      have v1 := c.values _ (not_blind fun _ _ _ => .inr (((batch_of F h.run).flow.masks p lt b eb).1.resolve_right
        fun ⟨⟨_, e⟩, _⟩ => nomatch e.symm.trans dr)) ow.2
      have v2 := c.values _ (not_blind fun _ _ e => by simp [op] at e) ow.1
      have part : z.part p = (z.mem.values o.val).sub (z.mem.values b.val) := by simp only [Party.part, S.same.1, e1, q, eb, eo, Option.elim]
      refine ⟨part ▸ (tell w2 ow.1).add hm (tell w1 ow.2).neg, fun b' h1 o' h2 => ?_⟩
      cases Option.mem_unique eb h1
      cases Option.mem_unique eo h2
      exact ⟨⟨G, n', dr⟩, kn, v1.symm.trans (dv G n' dr), v1 ▸ Honest.Round.values_of hm (tell w1 ow.2), v2 ▸ Honest.Round.values_of hm (tell w2 ow.1),
        by rw [part, v1, v2]⟩)
    (fun p ⟨⟨i, q, ei⟩, lt⟩ => ⟨⟨i, .inl q⟩, by
      have sd := (h.firm.steps p lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [q] at sd
      simp [Batch.Sends, sd.2.1, ei]⟩) rfl rfl rfl).1 p hp r ⟨q, lt⟩
/-- A shown wire that the holder knows. -/
theorem Pace.shown (h : Pace aes k T H x) (E : Entered x.plan) (O : Bridge.Once x.plan) (o : (node x.plan w).op = .Shown) (hw : w < x.plan.nodes.val.length)
    (r : (node x.plan w).ready.val ≤ x.done) (kn : Knows x.plan w x.me) : Worth T x.plan x.me (seeded aes k x) w (T.values w) := by
  have F := h.firm
  obtain ⟨c, hc, e, q'⟩ := (batch_of F h.run).flow.shown w hw o
  obtain ⟨i, q, ei⟩ := q' _ h.good.1.me_lt kn
  clear q'
  obtain ⟨p, lt, rfl⟩ := exists_step hc
  obtain ⟨a, b, ea, eb⟩ := Safe.masked_of (F.steps p lt) (.inr ⟨i, q⟩)
  obtain rfl : b.val = w := by
    rcases e with e | ⟨z, hz, -⟩
    · simpa [eb] using e
    · cases q.symm.trans ((F.steps p lt).2.2.2.2.2.2.2.2.2.2.2.1.2 z hz).1
  have mv := mem_moves.2 (.inl (show (step x.plan p).mask = some (a, b).1 ∧ (step x.plan p).out = some (a, b).2 from ⟨ea, eb⟩))
  obtain ⟨-, w2, -, ro, -⟩ := (flows F).wires p lt _ mv
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F lt)
  obtain ⟨⟨G, n, dr⟩, ka, v1, -, v2, v3⟩ := h.entries W A al K E p lt (ro ▸ r) ⟨i, q, ei⟩ lt u hu a ea b eb
  exact .input (kept_of F O lt mv) hu dr ka (w2.2.1 ▸ w2.2.2 ▸ v2) (v1 ▸ v3)
/-- The sums of bits that the memory holds. -/
def Sums (T : Table) (P : Plan) (j : ℕ) (s m : Mem) : Prop := ∀ w < P.nodes.val.length, Summed P w → (m.values w).There → Worth T P j s w (m.values w)
theorem Pace.forms (h : Pace aes k T H x) (R : Slotted x.plan) (O : Bridge.Once x.plan) (i : Sums T x.plan x.me (seeded aes k x) x.mem) :
    Sums T x.plan x.me (seeded aes k x) x.toParty.form.mem := by
  have F := h.firm
  have c := h.base.2.2
  have kn := (h.knowing W A al K R.link.2.1).1
  obtain ⟨-, ⟨_, r⟩, -⟩ := safeFirm_holds W X aes A al _ h.base.1
  refine (List.foldlRecOn (motive := fun b : Mem × List ℕ => Sums T x.plan x.me (seeded aes k x) b.1 ∧ b.1.publics = x.mem.publics ∧
    ∀ a, ¬ Summed x.plan a → b.1.values a = x.mem.values a) _ _ ⟨i, rfl, fun _ _ => rfl⟩ fun b ⟨i1, i2, i3⟩ w hw => ?_).1
  split
  swap
  · exact ⟨i1, i2, i3⟩
  next f =>
  obtain ⟨ready, lo⟩ := (reached_settled h.base.1 h.base.2.1).2.1 _ _ hw
  have lt := ((r.waiting.2.2.2 _ (Safe.bang_sub hw).2).2 w hw).1
  have N := F.nodes w lt
  unfold formed
  dsimp only
  split
  · exact ⟨i1, i2, i3⟩
  next no =>
  split
  swap
  · exact ⟨i1, i2, i3⟩
  next knows =>
  refine ⟨fun a ha sa => ?_, i2, fun a na => (update_of_ne (fun e : a = w => na (e ▸ ⟨lo, no⟩)) ..).trans (i3 a na)⟩
  by_cases e : a = w
  swap
  · dsimp only; rw [update_of_ne e]; exact i1 a ha sa
  subst e
  unfold Formable at f
  split at f
  · exact absurd ‹_› (no _)
  dsimp only
  rw [update_self, Honest.Rows.linear_congr (fun _ _ => rfl) fun p hp => (i2 ▸ rfl : b.1.publics p = x.mem.publics p).trans (c.publics p (i2 ▸ f.2 p hp))]
  refine fun _ => .sum _ lo no knows fun o ho => ?_
  have t := (f.1 o ho).2 knows
  have lo' := (Terms.before N o ho).trans ha
  by_cases so : Summed x.plan o
  · exact i1 o lo' so t
  rw [i3 o so] at t ⊢
  obtain ⟨ko, dv⟩ := kn o lo' t
  rcases Safe.op_cases x.plan o with e | e | ⟨G, n, e | e⟩ | e
  · rcases R.given o (by simp [givens, lo', e]) with q | ⟨d, hd, q⟩
    · simp [Knows, (((batch_of F h.run).search.plain.2.2 o q).1 e).2] at ko
    · have D := ((Honest.Parts.list_shown F hd).1.dealers d hd).rows
      have := ((Honest.Parts.feeds N).1 o ho).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at q
      rcases q with rfl | rfl | rfl | rfl
      exacts [absurd D.1.1.2.1 this, absurd D.2.1.1.2.1 this, absurd D.2.2.1.1.2.1 this, absurd D.2.2.2.1.2.1 this]
  · exact c.values o t ▸ h.shown W A al K R.link.2.1 O e lo' (((Honest.Parts.feeds N).1 o ho).1.trans ready.le) ko
  · exact dv G n e ▸ .drawn e ko
  · exact absurd e (Safe.no_second F lo' G n)
  · obtain ⟨U, q⟩ : ∃ U, (node x.plan o).op = .OfSet U := by by_contra q; exact so ⟨e, not_exists.1 q⟩
    exact c.values o t ▸ .set q ko
theorem Pace.sums (h : Pace aes k T H x) (R : Slotted x.plan) (O : Bridge.Once x.plan) : Sums T x.plan x.me (seeded aes k x) x.mem ∧
    ∀ w < x.plan.nodes.val.length, Summed x.plan w → (node x.plan w).ready.val < passes x → Knows x.plan w x.me →
      Worth T x.plan x.me (seeded aes k x) w (T.values w) := by
  have keep {P j s m m'} (i : Sums T P j s m) (e : ∀ w, Summed P w → (m'.values w).There → m'.values w = m.values w) : Sums T P j s m' :=
    fun w hw q t => e w q t ▸ i w hw q (e w q t ▸ t)
  have ns {P : Plan} {w} (q : Summed P w) : (node P w).op ≠ .Shown ∧ ∀ G i, (node P w).op ≠ .Drawn G i :=
    ⟨fun e => by simpa [e, Local] using q.1, fun _ _ e => by simpa [e, Local] using q.1⟩
  induction h with
  | join x G n e => exact ⟨fun _ _ _ t => absurd (by rw [e]; rfl) t, fun _ _ _ c => by rw [join_passes (reached_good G) n] at c; omega⟩
  | pass x y reply h n e n' _ c ih =>
    obtain ⟨-, -, v, rfl⟩ := pass_eq n e n'
    have d := (((h.good.2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.2.1)
    refine ⟨keep (ih R O).1 fun w q _ => ?_, fun _ _ _ c => by simp [passes, d] at c⟩
    have {m} : Quiet x.plan m (if x.plan.link.isSome then linkStart x.plan x.me m else m) := by
      split; exacts [Honest.Parts.quiet_start R.link.2.1, .refl]
    exact (this.2.2 w (ns q).1).trans ((Honest.Gap.drawn_values fun G i e => absurd e ((ns q).2 G i)).trans
      (Honest.Gap.drawn_values fun G i e => absurd e ((ns q).2 G i)))
  | send x y out h n e _ c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, l, ls, t, ey⟩ := S.shape
    have R' : Slotted x.plan := by rwa [ey] at R
    have O' : Bridge.Once x.plan := by rwa [ey] at O
    obtain ⟨i1, i2⟩ := ih R' O'
    obtain ⟨a, o, ea, q⟩ := Honest.Parts.quiet_link (x := x.toParty.form) h.firm S.link.1
    have sz : Sums T x.plan x.me (seeded aes k x) z.mem := keep (h.forms W A al K R' O' i1) fun w s _ => by
      rw [S.link.2.2.2.1, show u.mem = a from congrArg (·.mem) ea]; exact (q R'.link.2.1).2.2 w (ns s).1
    have : Sums T x.plan x.me (seeded aes k x) y.mem := by
      obtain ⟨hd, st, e | e⟩ := S.after <;> rw [e]
      exacts [sz, keep sz fun w s _ => Honest.Gap.drawn_values fun G i e => absurd e ((ns s).2 G i)]
    rw [ey] at this ⊢
    refine ⟨this, fun w hw s r kn => ?_⟩
    by_cases lt : (node x.plan w).ready.val < x.done
    · exact i2 w hw s (by simpa [passes, S.ready.1] using lt) kn
    obtain ⟨nb, -, there⟩ := S.formed h.good h.run n hw (by simp only [passes, if_true] at r; omega) (fun e => by simpa [e, Local] using s.1)
      fun G i e => absurd e ((ns s).2 G i)
    exact S.cover.values w nb (there s.1 kn) ▸ sz w hw s (there s.1 kn)
  | take x reply a h n e go b _ L c ih =>
    obtain ⟨s, hd, E', g, o, t, p, ph, l, more, q, -⟩ := h.took n e go b c
    rw [q] at R O ⊢
    refine ⟨keep (ih R O).1 fun w _ t => ?_, fun w hw q r => (ih R O).2 w hw q (by simpa [passes, s] using r)⟩
    exact (Honest.Parts.shown_values (P := x.plan) (E := E') (l := places x.plan (x.done + 1)) (m := x.mem) w).resolve_right fun e => t e.1
  | form x h s _ c ih => exact ⟨h.forms W A al K R O (ih R O).1, (ih R O).2⟩
  | gift x y h g _ c _ ih =>
    cases g with
    | enter u _ _ _ _ a => exact ⟨keep (ih R O).1 fun w q _ => update_of_ne (fun e : w = u => by
        have := a.2.2
        rw [← e] at this
        replace q : Summed x.plan w := q
        split at this
        · next c => exact (show Local .Given from c ▸ q.1)
        exacts [q.2 _ ‹_›, (ns q).1 ‹_›, this]) .., (ih R O).2⟩
    | _ => exact ih R O

end Refine.SeedEngineFirm.Dispute.Owner.Wires
