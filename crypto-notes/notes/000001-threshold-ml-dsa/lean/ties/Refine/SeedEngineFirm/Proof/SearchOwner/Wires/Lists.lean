import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Points
import Refine.SeedEngineFirm.Proof.Honest.Gap.Holds
/-! # Own lists come back, and drawn values are those of the seeds -/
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
open Refine.SeedEngineFirm.Honest.Gap (Cover drawn_values)
open Refine.SeedEngineFirm.Honest.Parts (passes shown' Quiet)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y z : Member} {out reply : Bytes} {P : Plan} {u : Party} {ws : List Vec}
  {m m' s : Mem} {j w : ℕ}

/-- Each list at a place in Q that x sends comes back as a vector with Says. -/
theorem Pace.lists (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k) {rid : Bytes} {Q : ℕ → Prop} {Says : ℕ → Vec → Prop}
    (hs : ∀ x u z y out ws, Pace aes k T H x → x.now = .Working → Sends aes k T x u z y out ws → x.plan = P → x.me = j → x.rid = rid →
      ∀ p ∈ places P (x.done + 1), Q p → Wide.Told (deg P) (step P p).ring (step P p).count.val (z.part p) ∧ Says p (z.part p))
    (hq : ∀ p, Q p → IsList (step P p) ∧ Batch.Sends (step P p) j) (h : Pace aes k T H x) : x.plan = P → x.me = j → x.rid = rid →
    (∀ p < P.steps.val.length, (step P p).round.val ≤ x.done → Q p → ∀ u ∈ (step P p).public, Says p (T.publics u.val)) ∧
    (x.stage = .Sent → ∀ p ∈ places P (x.done + 1), Q p → ∀ l < (loads P (x.done + 1)).length, (loads P (x.done + 1))[l]!.carry = .list p →
      (loads P (x.done + 1))[l]!.senders.testBit j → (loads P (x.done + 1))[l]!.ring = (step P p).ring →
        ∃ v, decode (step P p).ring (step P p).count.val (cutAt P (x.done + 1) j l x.sent[x.done + 1]!) = some v ∧ Says p v) := by
  have early {x : Member} (G : Good x) (n : x.now = .Joining) (e : x.plan = P) {p} (hp : p < P.steps.val.length) : ¬ (step P p).round.val ≤ x.done := by
    have := (Safe.round_in ((e ▸ G.1.1 : FirmOk P).steps p hp)).1
    have := ((G.2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.2.1
    omega
  induction h with
  | join x R n e =>
    exact fun e _ _ => ⟨fun p hp r => absurd r (early (reached_good R) n e hp),
      fun s => nomatch s.symm.trans (((reached_good R).2 (now_eq n nofun).1).1 (now_eq n nofun).2).1⟩
  | pass x y reply h n e n' R c ih =>
    obtain ⟨-, -, v, rfl⟩ := pass_eq n e n'
    exact fun e _ _ => ⟨fun p hp r => absurd r (early h.good n e hp), nofun⟩
  | send x y out h n e R c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, l, ls, t, rfl⟩ := S.shape
    rintro rfl rfl rfl
    refine ⟨(ih rfl rfl rfl).1, fun _ p hp q l hl c s r => ?_⟩
    obtain ⟨t1, t2⟩ := hs x u z _ out ws h n S rfl rfl rfl p hp q
    refine ⟨_, ?_, t2⟩
    dsimp only at hl c s r ⊢
    rw [show (x.sent ++ [out])[x.done + 1]! = out by simp [← S.ready.2.2.1], S.cut l hl s]
    simp only [Member.vector, S.same.1, S.same.2.2.1, s, if_true, c, r]
    exact t1.reads h.firm.toFramed.degree
  | take x reply a h n e go b R L c ih =>
    obtain ⟨s, hd, E', g, o, t, p, ph, l, more, q, -, rep⟩ := h.took n e go b c
    rw [q]
    rintro rfl rfl rfl
    obtain ⟨i1, i2⟩ := ih rfl rfl rfl
    refine ⟨fun p hp r q u hu => ?_, nofun⟩
    by_cases old : (step x.plan p).round.val ≤ x.done
    · exact i1 p hp old q u hu
    have pl := (h.firm.mem_places (r := x.done + 1) (by omega) hd).2 ⟨hp, by dsimp only at r; omega⟩
    obtain ⟨l, hl, c1, c2, c3⟩ := list_load h.firm (by omega) hd pl (hq p q).1 (hq p q).2
    obtain ⟨v, v1, v2⟩ := i2 s p pl q l hl c1 c2 c3
    obtain ⟨r1, -, r3⟩ := rep p pl u hu
    rwa [← r1, Option.some.inj ((r3 l hl c1 c2).symm.trans v1)]
  | form x h s R c ih => exact fun a b c => ⟨(ih a b c).1, fun t => nomatch s.symm.trans t⟩
  | gift x y h g R c _ ih =>
    obtain ⟨m, e, -⟩ := Bridge.gift_grows h.firm g
    rw [e]; exact ih

/-! ## Drawn values -/
/-- Values are there only where the holder knows them, and drawn ones are those of s. -/
def Knowing (P : Plan) (j : ℕ) (s m : Mem) : Prop := ∀ w < P.nodes.val.length, (m.values w).There →
  Knows P w j ∧ ∀ G i, (node P w).op = .Drawn G i → m.values w = s.values w
theorem Knowing.set (h : Knowing P j s m) {v} (a : Knows P w j) (b : ∀ G i, (node P w).op ≠ .Drawn G i) (e : m'.values = update m.values w v) :
    Knowing P j s m' := fun u hu t => by
  rw [e] at t ⊢
  by_cases c : u = w
  · subst c; exact ⟨a, fun G i o => absurd o (b G i)⟩
  · rw [update_of_ne c] at t ⊢; exact h u hu t
theorem Knowing.form {a : Party} (h : Knowing a.plan a.me s a.mem) (wait : ∀ l ∈ a.waiting, ∀ w ∈ l, Local (node a.plan w).op) :
    Knowing a.plan a.me s a.form.mem := by
  refine List.foldlRecOn (motive := fun b : Mem × List ℕ => Knowing a.plan a.me s b.1) _ _ h fun b h w hw => ?_
  split
  swap
  · exact h
  unfold formed
  dsimp only
  split
  · exact h
  split
  exacts [h.set ‹_› (fun G i e => by simpa [e, Local] using wait _ (Safe.bang_sub hw).2 w hw) rfl, h]
theorem Knowing.drawn (F : FirmOk P) (b : P.run = false) (hj : k.me.val < P.terms.n.val) {rid} (h : Knowing P k.me.val (allDrawn aes P k [rid]) m) (u : Use) :
    Knowing P k.me.val (allDrawn aes P k [rid]) (Batch.drawn aes P k u rid m) := fun w hw => by
  by_cases q : ∃ r a, (node P w).op = .Drawn r a ∧ (region P r.val).stream = u ∧ Owns (region P r.val).family k.me.val
  · obtain ⟨r, a, q, t, o⟩ := q
    have N := (F.nodes w hw).2.2.2.2
    rw [q] at N
    have zero := ((batch_of F b).draw.2.regions _ (region_eq N.1 ▸ List.getElem_mem N.1 : region P r.val ∈ _)).1
    exact fun _ => ⟨((batch_of F b).flow.drawn w hw r a q _ hj).2 o, fun _ _ _ => by simp [allDrawn, Batch.drawn, drawnOn, q, t, o, zero]⟩
  · have : (Batch.drawn aes P k u rid m).values w = m.values w := by
      simp only [Batch.drawn, drawnOn]
      split
      exacts [if_neg fun c => q ⟨_, _, ‹_›, c⟩, rfl]
    rw [this]; exact h w hw
theorem Knowing.dealt (F : FirmOk P) (E : Entered P) (h : Knowing P j s m) : Knowing P j s (linkStart P j m) ∧
    (∀ Y, Knowing P j s (asDealer P j (enterK P Y) m)) ∧ ∀ Y g χ, Knowing P j s (asDealer P j (enterList P Y g χ) m) := by
  have kn {d} (hd : d ∈ (dealers P).filter (·.owner.val = j)) {w} (hw : w ∈ listWire P d :: leafWires P d) : Knows P w j := by
    obtain ⟨hd, o⟩ := List.mem_filter.1 hd
    obtain ⟨l, hl⟩ := Honest.Gap.linked hd
    exact of_decide_eq_true o ▸ (((batch_of F (in_batch F hl)).flow.link l hl).2.2.2.2 d hd).2.2.2.1 w (by
      rcases List.mem_cons.1 hw with c | c <;> simp [c])
  have fold {α : Type} {f : Mem → α → Mem} {l : List α} (g : ∀ m, ∀ a ∈ l, Knowing P j s m → Knowing P j s (f m a)) {m} (h : Knowing P j s m) :
      Knowing P j s (l.foldl f m) := List.foldlRecOn (motive := Knowing P j s) l f h fun a q b hb => g a b hb q
  refine ⟨fold (fun m d hd => fold fun m u hu h => h.set (kn hd (.tail _ (Honest.Gap.leaf_of hu).1))
      (by simp [(E d (List.mem_of_mem_filter hd) u hu).1]) rfl) h,
    fun Y => fold (fun m d hd => fold fun m u hu h => h.set (kn hd (.tail _ (Honest.Gap.leaf_of hu).2.1))
      (by simp [(E d (List.mem_of_mem_filter hd) u hu).2]) rfl) h,
    fun Y g χ => fold (fun m d hd h => h.set (kn hd (.head _)) (by simp [(Honest.Parts.list_shown F (List.mem_of_mem_filter hd)).2]) rfl) h⟩
theorem Knowing.link {a b : Party} (F : FirmOk a.plan) (E : Entered a.plan) (e : a.linkStep = .ok (.ok (), b)) (h : Knowing a.plan a.me s a.mem) :
    Knowing a.plan a.me s b.mem := by
  unfold Party.linkStep at e
  split at e
  · cases halts_pure.1 e; exact h
  split at e
  · replace e := halts_pure.1 (need_bind.1 e).2
    unfold linkSums at e
    split at e <;> rename_i q <;> split at q <;> cases q <;> cases e
    exact (h.dealt F E).2.1 _
  split at e
  · obtain ⟨c, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    cases halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    exact (h.dealt F E).2.2 _ _ _
  split at e
  · cases halts_pure.1 (need_bind.1 e).2
    simp only [linkRows]
    cases (_ : Linked).coin <;> exact h
  · cases halts_pure.1 e; exact h
theorem Sends.knowing (S : Sends aes k T x u z y out ws) (G : Good x) (n : x.now = .Working) (E : Entered x.plan) (h : Knowing x.plan x.me s x.mem) :
    Knowing x.plan x.me s z.mem := by
  have := (Knowing.form (a := x.toParty) h fun l hl w hw => ((Honest.Whole.prepared G n S.pre).before.waits.1 l hl w hw).2).link
    (a := x.toParty.form) G.1.1 E S.link.1
  unfold Knowing at this ⊢
  rw [S.link.2.2.2.1]; exact this
theorem shown_back (b : P.run = false) (F : FirmOk P) {E l} (hl : ∀ p ∈ l, p < P.steps.val.length) (n : (node P w).op ≠ .Shown)
    (t : ((shown' P E l m).points w).There) : (m.points w).There := by
  revert t
  refine List.foldlRecOn (motive := fun a : Mem => (a.points w).There → (m.points w).There) _ _ id fun a h p hp t => h (by_contra fun c => t ?_)
  exact Bridge.shows_none b (flows F) (hl p hp) _ a n (.inl (not_not.1 c))
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
include W A al K
theorem Pace.knowing (h : Pace aes k T H x) (E : Entered x.plan) : Knowing x.plan x.me (seeded aes k x) x.mem ∧
    ∀ w < x.plan.nodes.val.length, ∀ G i, (node x.plan w).op = .Drawn G i → Knows x.plan w x.me →
      (x.now ≠ .Joining ∧ (DrawnFrom x.plan w .Source ∨ DrawnFrom x.plan w .Mask) ∨ (x.mem.points w).There) → T.values w = (seeded aes k x).values w := by
  induction h with
  | join x R n e => exact ⟨fun _ _ t => absurd (by rw [e]; rfl) t, fun _ _ _ _ _ _ c => c.elim (absurd n ·.1) (absurd (by rw [e]; rfl))⟩
  | pass x y reply h n e n' R c ih =>
    obtain ⟨fit, -, v, rfl⟩ := pass_eq n e n'
    have me := h.good.1.me_lt
    obtain ⟨i1, i2⟩ := ih E
    have B := batch_of h.firm h.run
    rw [← fit.1] at i1 me
    have one := (i1.drawn h.firm h.run me .Source).drawn h.firm h.run me .Mask
    rw [fit.1] at one
    generalize hm : Batch.drawn aes x.plan k .Mask x.rid (Batch.drawn aes x.plan k .Source x.rid x.mem) = m at one c
    have q : Quiet x.plan m (if x.plan.link.isSome then linkStart x.plan x.me m else m) := by split; exacts [Honest.Parts.quiet_start E, .refl]
    have two : Knowing x.plan x.me (seeded aes k x) (if x.plan.link.isSome then linkStart x.plan x.me m else m) := by
      split; exacts [(one.dealt h.firm E).1, one]
    refine ⟨two, fun w hw G i o kn t => ?_⟩
    by_cases d : DrawnFrom x.plan w .Source ∨ DrawnFrom x.plan w .Mask
    · have t : (m.values w).There := hm ▸ d.elim (fun d => (Safe.grows_drawn (σ := 0) aes k x.rid _).values w
        (Safe.drawn_known h.firm B.flow aes x.rid d hw me (fit.1 ▸ kn))) fun d => Safe.drawn_known h.firm B.flow aes x.rid d hw me (fit.1 ▸ kn)
      rw [← q.2.2 w (by simp [o])] at t
      exact (c.values w t).symm.trans ((two w hw t).2 G i o)
    · refine i2 w hw G i o kn (.inr ?_)
      replace t := t.resolve_left fun c => d c.2
      dsimp only at t
      rwa [q.2.1 w (by simp [o]), ← hm, Batch.drawn, Honest.Whole.drawn_other fun G i e s => d (.inr ⟨G, i, e, s⟩), Batch.drawn,
        Honest.Whole.drawn_other fun G i e s => d (.inl ⟨G, i, e, s⟩)] at t
  | send x y out h n e R c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, l, ls, t, ey⟩ := S.shape
    have E' : Entered x.plan := by rwa [ey] at E
    obtain ⟨i1, i2⟩ := ih E'
    have kz := S.knowing h.good n E' i1
    have fit := (Honest.Gap.round_of n e).1
    have me := fit.1 ▸ h.good.1.me_lt
    have back {w G i} (o : (node x.plan w).op = .Drawn G i) : z.mem.points w = x.mem.points w := by
      refine (Bridge.prepare_writes h.good.1 (h.track n).2.1 (Honest.Whole.prepared h.good n S.pre).before S.pre).1.1 w ?_
      rintro (c | c)
      · simpa [o, Local] using ((reached_settled h.base.1 h.base.2.1).2.1 _ _ c).2
      · cases o.symm.trans (Bridge.late_given h.firm c.1 c.2)
    suffices Knowing x.plan x.me (seeded aes k x) y.mem ∧ ∀ w < x.plan.nodes.val.length, ∀ G i, (node x.plan w).op = .Drawn G i → Knows x.plan w x.me →
        (y.mem.points w).There → T.values w = (seeded aes k x).values w by
      rw [ey] at this ⊢
      exact ⟨this.1, fun w hw G i o kn t => t.elim (fun t => i2 w hw G i o kn (.inl ⟨by rw [n]; nofun, t.2⟩)) (this.2 w hw G i o kn)⟩
    obtain ⟨hd, st, e | e⟩ := S.after <;> rw [e] at c ⊢
    · exact ⟨kz, fun w hw G i o kn t => i2 w hw G i o kn (.inr (back o ▸ t))⟩
    have two : Knowing x.plan x.me (seeded aes k x) (Batch.drawn aes x.plan k .Blind x.rid { z.mem with handed := hd, stars := st }) := by
      rw [← fit.1] at kz ⊢
      exact Knowing.drawn (m := { z.mem with handed := hd, stars := st }) h.firm h.run me kz _
    refine ⟨two, fun w hw G i o kn t => ?_⟩
    by_cases d : DrawnFrom x.plan w .Blind
    · have t := Safe.drawn_known (m := { z.mem with handed := hd, stars := st }) h.firm (batch_of h.firm h.run).flow aes x.rid d hw me (fit.1 ▸ kn)
      exact (c.values w t).symm.trans ((two w hw t).2 G i o)
    · rw [Batch.drawn, Honest.Whole.drawn_other fun G i e s => d ⟨G, i, e, s⟩] at t
      exact i2 w hw G i o kn (.inr (back o ▸ t))
  | take x reply a h n e go b R L c ih =>
    obtain ⟨s, hd, E', g, o, t, p, ph, l, more, q, -, rep⟩ := h.took n e go b c
    rw [q] at E ⊢
    obtain ⟨i1, i2⟩ := ih E
    refine ⟨fun w hw t => ?_, fun w hw G i o kn t => i2 w hw G i o kn (t.imp (fun t => ⟨by rw [n]; nofun, t.2⟩)
      (shown_back h.run h.firm (fun p hp => ((h.firm.mem_places (by omega) hd).1 hp).1) (by simp [o])))⟩
    rcases Honest.Parts.shown_values (P := x.plan) (E := E') (l := places x.plan (x.done + 1)) (m := x.mem) w with e | e
    · dsimp only at t ⊢; rw [e] at t ⊢; exact i1 w hw t
    · exact absurd e.1 t
  | form x h s R c ih =>
    obtain ⟨-, ⟨_, r⟩, -⟩ := safeFirm_holds W X aes A al _ h.base.1
    refine ⟨Knowing.form (a := x.toParty) (ih E).1 fun l hl w hw => ((r.waiting.2.2.2 l hl).2 w hw).2, fun w hw G i o kn t =>
      (ih E).2 w hw G i o kn (t.imp_right fun t => ?_)⟩
    rwa [← (Bridge.form_writes x.toParty).1.1 w fun c => by
      simpa [show (node x.plan w).op = _ from o, Local] using ((reached_settled h.base.1 h.base.2.1).2.1 _ _ c).2]
  | gift x y h g R c _ ih =>
    cases g with
    | give u _ _ _ _ a => exact ⟨(ih E).1, fun w hw G i o kn t => (ih E).2 w hw G i o kn (t.imp_right fun t => by
        rwa [show (x.on (x.toParty.give u _)).mem.points w = x.mem.points w from update_of_ne (fun e : w = u => by
          have := a.2.1; rw [← e] at this; cases o.symm.trans this) ..] at t)⟩
    | enter u _ _ _ _ a => exact ⟨(ih E).1.set a.2.1 (fun G i e => by have := a.2.2; simp only [e] at this) rfl, (ih E).2⟩
    | _ => exact ih E

end Refine.SeedEngineFirm.Dispute.Owner.Wires
