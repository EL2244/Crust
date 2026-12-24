import Refine.SeedEngineFirm.Statement.HonestWhole
import Refine.SeedEngineFirm.Proof.Honest.Rows.Kept
import Refine.SeedEngineFirm.Proof.Honest.Desk
/-! # The message of one party, step by step -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Rows (wholeIn Weighs)
variable {aes : Cipher} {k : keys.Keys} {x y z : Member} {P : Plan} {m m' : Mem}

/-! ## Before the message -/
/-- The weights of the ties. -/
def weightsOf (o : Option Linked) : Option (List (List (List ℕ))) := o.map (·.weights)
theorem engine_weights {y u : Party} (e : y.prepare = .ok (.ok (), u)) : weightsOf u.link = weightsOf y.link := by
  simp only [Party.prepare, ite_bind] at e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e
  obtain ⟨⟨o, a⟩, g1, e⟩ := halts_bind.1 e
  have a1 : weightsOf a.link = weightsOf y.form.link := by
    generalize y.form = y at g1
    split at g1
    swap
    · cases halts_pure.1 g1; rfl
    unfold Party.linkStep at g1
    split at g1
    · cases halts_pure.1 g1; rfl
    rename_i l el
    split at g1
    · have := halts_pure.1 (need_bind.1 g1).2
      split at this <;> cases this <;> rfl
    split at g1
    · obtain ⟨b, q, g⟩ := draws_bind.1 (need_bind.1 g1).2
      cases halts_pure.1 g
      simp only [linkProve] at q
      split at q <;> cases q
      rw [el]; rfl
    split at g1
    · cases halts_pure.1 (need_bind.1 g1).2
      rw [el]; rfl
    · cases halts_pure.1 g1; rfl
  split at e
  · rename_i c; cases halts_pure.1 e; exact absurd rfl c
  split at e
  · cases halts_pure.1 e
  obtain ⟨b, g2, e⟩ := halts_bind.1 e
  cases halts_pure.1 (need_bind.1 e).2
  refine Eq.trans ?_ a1
  unfold Party.weighRows at g2
  repeat' split at g2
  all_goals simp only [need_bind, draws_bind, halts_pure] at g2
  all_goals first
    | (subst g2; rfl)
    | (obtain ⟨-, _, -, rfl⟩ := g2; rfl)
/-- A loop whose turns set what is handed in at places of their own. -/
theorem sets_loop {α : Type} {f : Mem → α → Halts Mem} {own : α → List ℕ} {Q : α → Mem → (ℕ → Vec) → Prop}
    (keep : ∀ a m h hd hd', Q a { m with handed := h } hd → (∀ p ∈ own a, hd' p = hd p) → Q a m hd') : ∀ {l : List α},
    (∀ a ∈ l, ∀ m m', f m a = .ok m' → (∃ hd, m' = { m with handed := hd }) ∧ (∀ p ∉ own a, m'.handed p = m.handed p) ∧ Q a m m'.handed) →
    l.Pairwise (fun a b => (own a).Disjoint (own b)) → ∀ {m m'}, l.foldlM f m = .ok m' →
      (∃ hd, m' = { m with handed := hd }) ∧ (∀ p, (∀ a ∈ l, p ∉ own a) → m'.handed p = m.handed p) ∧ ∀ a ∈ l, Q a m m'.handed
  | [], _, _, _, _, e => halts_pure.1 e ▸ ⟨⟨_, rfl⟩, fun _ _ => rfl, nofun⟩
  | a :: l, one, apart, m, m', e => by
    obtain ⟨u, e1, e⟩ := halts_bind.1 (List.foldlM_cons (m := Halts) ▸ e)
    obtain ⟨⟨h, rfl⟩, a2, a3⟩ := one a (by simp) _ _ e1
    obtain ⟨new, apart⟩ := List.pairwise_cons.1 apart
    obtain ⟨⟨hd, rfl⟩, b2, b3⟩ := sets_loop keep (fun b hb => one b (by simp [hb])) apart e
    refine ⟨⟨_, rfl⟩, fun p n => (b2 p fun b hb => n b (by simp [hb])).trans (a2 p (n a (by simp))), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact keep _ _ m.handed _ _ a3 fun p hp => b2 p fun c hc q => new c hc hp q
    · exact keep _ _ _ _ _ (b3 b hb) fun _ _ => rfl
/-- What the claims u give on the points of m stands in hd. -/
def Handed (P : Plan) (d me : ℕ) (u : Work) (m : Mem) (hd : ℕ → Vec) : Prop := let t := testAt P u.check u.ring; let l := d - t.weighed.val
  (l < t.levels.val.length → Slots.GroupsThere P t m l ∧ hd (nats t.levels.val)[l]! = u.claims.values P t m l me) ∧
  ∀ a ∈ t.lasts.val, (step P a.place.val).round.val = d + 1 → Sends (step P a.place.val) me → hd a.place.val = u.claims.left P m a.slot.val
theorem values_handed (σ : Spread) (t h l j) : σ.values P t { m with handed := h } l j = σ.values P t m l j := by cases σ <;> rfl
theorem left_handed (σ : Spread) (h s) : σ.left P { m with handed := h } s = σ.left P m s := by cases σ <;> rfl
theorem handIn_one {u} (nd : (wholeIn (testAt x.plan u.check u.ring)).Nodup) (e : x.handIn m u = .ok m') : (∃ hd, m' = { m with handed := hd }) ∧
    (∀ p ∉ wholeIn (testAt x.plan u.check u.ring), m'.handed p = m.handed p) ∧ Handed x.plan x.done x.me u m m'.handed := by
  unfold Member.handIn at e
  replace e := (need_bind.1 e).2
  extract_lets rest at e
  obtain ⟨-, nd, apart⟩ := List.nodup_append.1 nd
  have last {m} (e : rest m = .ok m') := sets_loop (own := fun a : Last => [a.place.val])
    (Q := fun a m hd => (step x.plan a.place.val).round.val = x.done + 1 → Sends (step x.plan a.place.val) x.me →
      hd a.place.val = u.claims.left x.plan m a.slot.val)
    (fun a m h hd hd' q c r s => (c _ (by simp)).trans ((q r s).trans (left_handed ..))) (fun a _ m m' e => by
      split at e
      · cases halts_pure.1 (need_bind.1 e).2
        exact ⟨⟨_, rfl⟩, fun p n => update_of_ne (by simpa using n) .., fun _ _ => update_self ..⟩
      · cases halts_pure.1 e
        exact ⟨⟨_, rfl⟩, fun _ _ => rfl, fun r s => absurd (And.intro r s) ‹_›⟩)
    ((List.pairwise_map.1 nd).imp fun n => by simpa using n.symm) e
  have off {p} (n : p ∉ wholeIn (testAt x.plan u.check u.ring)) (a) (ha : a ∈ (testAt x.plan u.check u.ring).lasts.val) : p ∉ [a.place.val] :=
    fun c => n (List.mem_append_right _ (List.mem_singleton.1 c ▸ List.mem_map_of_mem ha))
  split at e
  · next lt =>
    obtain ⟨n, e⟩ := need_bind.1 e
    obtain ⟨⟨hd, rfl⟩, l1, l2⟩ := last e
    have mem := bang_mem (l := nats (testAt x.plan u.check u.ring).levels.val) (by simpa using lt)
    refine ⟨⟨_, rfl⟩, fun p n => (l1 p (off n)).trans (update_of_ne (fun c : p = _ => n (List.mem_append_left _ (c ▸ mem))) ..),
      fun _ => ⟨n.2, (l1 _ fun a ha c => apart _ mem _ (List.mem_map_of_mem ha) (List.mem_singleton.1 c)).trans (update_self ..)⟩,
      fun a ha r s => (l2 a ha r s).trans (left_handed ..)⟩
  · obtain ⟨a, l1, l2⟩ := last e
    exact ⟨a, fun p n => l1 p (off n), fun c => absurd c ‹_›, l2⟩
/-- Each place of a check serves once. -/
def Apart (P : Plan) : Prop := ∀ z, IsRing P z → (wholeIn (testAt P z.1 z.2)).Nodup ∧
  ∀ z', IsRing P z' → z ≠ z' → (wholeIn (testAt P z.1 z.2)).Disjoint (wholeIn (testAt P z'.1 z'.2))
theorem Handed.keep {d me u h hd hd'} (q : Handed P d me u { m with handed := h } hd) (c : ∀ p ∈ wholeIn (testAt P u.check u.ring), hd' p = hd p) :
    Handed P d me u m hd' :=
  ⟨fun lt => ⟨(q.1 lt).1, (c _ (List.mem_append_left _ (bang_mem (by simpa using lt)))).trans ((q.1 lt).2.trans (values_handed ..))⟩,
    fun a ha r s => (c _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.place.val)) ha))).trans ((q.2 a ha r s).trans (left_handed ..))⟩
theorem hands_all (ap : Apart x.plan) {d In} (D : Safe.Works x.plan x.works d In) {hd} (e : x.works.foldlM x.handIn x.mem = .ok { x.mem with handed := hd })
    (u) (hu : u ∈ x.works) : Handed x.plan x.done x.me u { x.mem with handed := hd } hd := by
  have apart : x.works.Pairwise fun a b => (wholeIn (testAt x.plan a.check a.ring)).Disjoint (wholeIn (testAt x.plan b.check b.ring)) :=
    (List.pairwise_map.1 D.nodup).imp_of_mem fun {u v} a b n => (ap (u.check, u.ring) (D.has a).1).2 (v.check, v.ring) (D.has b).1 n
  have := (sets_loop (own := fun u : Work => wholeIn (testAt x.plan u.check u.ring)) (Q := Handed x.plan x.done x.me) (f := x.handIn)
    (fun _ _ _ _ _ => Handed.keep) (fun u hu _ _ e => handIn_one (u := u) (ap (u.check, u.ring) (D.has hu).1).1 e) apart e).2.2 u hu
  exact Handed.keep (m := { x.mem with handed := hd }) (h := x.mem.handed) this fun _ _ => rfl
/-- z is the state before the vectors of the message that x sends. -/
structure Prepared (x z : Member) : Prop where
  same : ∃ m w o l, z = { x with mem := m, waiting := w, link := o, stage := .Prepared, works := l }
  before : At x x.done x.done
  after : At z (x.done + 1) x.done
  weights : weightsOf z.link = weightsOf x.link
  works : ∀ u ∈ z.works, u ∈ x.works ∨ Weighs z u
  hands : Apart x.plan → ∀ u ∈ z.works, Handed x.plan x.done x.me u z.mem z.mem.handed
theorem prepared (G : Good x) (n : x.now = .Working) (e : x.prepare = .ok (.ok (), z)) : Prepared x z := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1
  have D := ((Safe.prepare_fine G.1 A).2 _ e).2 rfl
  simp only [Member.prepare] at e
  obtain ⟨⟨o, u⟩, e1, e⟩ := halts_bind.1 e
  split at e
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 e)).1 c
  obtain rfl : o = .ok () := not_not.1 ‹_›
  obtain ⟨m, w, o, st, eu, q⟩ := (Safe.engine_fine G.1 fun s => ⟨(A s).mems, (A s).waits, (A s).links⟩).2 _ e1
  have st' := (prepare_keeps e1).2.2.2.2.1
  have ws := engine_weights e1
  dsimp only at eu
  subst eu
  obtain rfl : st = .Prepared := st'
  obtain ⟨v, e2, e⟩ := halts_bind.1 e
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨l, rfl, H⟩ := Rows.weighs_run (x := { x with mem := m, waiting := w, link := o, stage := .Prepared }) e2
  obtain ⟨hd, rfl, -⟩ := Rows.hands_run e3
  refine ⟨⟨_, _, _, _, rfl⟩, A (q rfl).1, D, ws, fun u hu => (H u hu).imp_right fun ⟨a, b, c, d, f⟩ => ⟨a, b, c, d, (Rows.first_handed ..).trans f⟩,
    fun ap u hu => ?_⟩
  exact hands_all (x := { x with mem := m, waiting := w, link := o, stage := .Prepared, works := l }) ap D.works e3 u hu

/-! ## The message -/
/-- Wire w is drawn as a blind. -/
def Blind (P : Plan) (w : ℕ) : Prop := DrawnFrom P w .Blind ∨ DrawnFrom P w .RunBlind
theorem drawn_other {rid D w} (h : ∀ G i, (node P w).op = .Drawn G i ∨ (node P w).op = .Second G i → ¬ D G.val) :
    (drawnOn aes P k rid D m).points w = m.points w := by
  simp only [drawnOn]
  split
  exacts [if_neg (h _ _ (.inl ‹_›)), if_neg (h _ _ (.inr ‹_›)), rfl]
/-- The memory with the blinds of check c. -/
def blinded (aes : Cipher) (k : keys.Keys) (x : Member) (c : ℕ) : Mem := let T := (tallies x.plan)[c]!
  if x.plan.run then drawnOn aes x.plan k x.names[T.«name».val]! (Batch.Among x.plan .RunBlind T.«name».val T.regions.1.val T.regions.2.val) x.mem
  else Batch.drawn aes x.plan k .Blind x.rid x.mem
theorem sums_is {c w s} (e : x.sums aes k c w = .ok (s, y)) : y = { x with mem := blinded aes k x c, works := x.works.filter (·.check ≠ c) } ∧
    ∀ i < (ringsOf x.plan c).length, let t := testAt x.plan c i
      (∃ u ∈ x.works, key u = (c, i) ∧ u.level = t.blocks.val.length) ∧ Slots.BlindsThere x.plan t y.mem ∧
        (t.gap.val ≠ [] → ∀ l ∈ x.link, GapNeeds x.plan l y.mem) := by
  simp only [Member.sums] at e
  obtain ⟨⟨-, n⟩, e⟩ := need_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  refine ⟨rfl, fun i hi => ⟨?_, (n i hi).2⟩⟩
  obtain ⟨u, eu, lv⟩ := (n i hi).1
  obtain ⟨hu, q⟩ := List.mem_filter.1 (eu ▸ List.mem_singleton_self u)
  exact ⟨u, hu, Prod.ext (of_decide_eq_true q).1 (of_decide_eq_true q).2, lv⟩
theorem blinded_other {c w} (n : ¬ Blind x.plan w) : (blinded aes k x c).points w = x.mem.points w ∧ (blinded aes k x c).publics = x.mem.publics := by
  unfold blinded
  dsimp only
  split
  exacts [⟨drawn_other fun G i e d => n (.inr ⟨G, i, e, d.2.2.1⟩), rfl⟩, ⟨drawn_other fun G i e d => n (.inl ⟨G, i, e, d⟩), rfl⟩]
/-- What a message, a reply and the calls between them keep. -/
def Keeps (x y : Member) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.names = x.names ∧ y.crew = x.crew ∧ y.rid = x.rid
/-- y is the state after the message that follows z, under the words w. -/
structure Posted (aes : Cipher) (k : keys.Keys) (w : List Vec) (z y : Member) : Prop where
  same : Keeps z y ∧ y.link = z.link ∧ y.done = z.done ∧ y.views = z.views
  works : y.works ⊆ z.works
  mem : y.mem.publics = z.mem.publics ∧ ∀ a, ¬ Blind z.plan a → y.mem.points a = z.mem.points a
  owed : ∀ p ∈ places z.plan (z.done + 1), let s := step z.plan p; z.Owed p ∧ (Sends s z.me →
    ∀ f ∈ s.form, ∀ a ∈ reads f ++ dotWires s ++ nats s.parts.val, (z.mem.points a).There)
  vectors : ∃ b v, z.vectors w = .ok (.ok b, v)
  commit : ∀ c ∈ commitIn z.plan (z.done + 1), ∃ (b : Member) (s : List Vec) (u : Member), Keeps z b ∧ b.works = z.works ∧ b.link = z.link ∧
    b.sums aes k c (w.drop (worded z.plan (z.done + 1)).length) = .ok (s, u) ∧ y.mem = u.mem ∧
      y.tally = (u.commit (Pair.labelAt z.plan z.rid c) c (ringsOf z.plan c) s).2.tally
theorem tail_posts (F : FirmOk x.plan) {r w rest} (e : x.tail aes k r w = .ok (.ok rest, y)) :
    (Keeps x y ∧ y.link = x.link ∧ y.done = x.done ∧ y.views = x.views) ∧ y.works ⊆ x.works ∧
    (y.mem.publics = x.mem.publics ∧ ∀ a, ¬ Blind x.plan a → y.mem.points a = x.mem.points a) ∧ ∀ c ∈ commitIn x.plan r, ∃ s u,
      x.sums aes k c (w.drop (worded x.plan r).length) = .ok (s, u) ∧ y.mem = u.mem ∧
        y.tally = (u.commit (Pair.labelAt x.plan x.rid c) c (ringsOf x.plan c) s).2.tally := by
  simp only [Member.tail] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  replace e := halts_pure.1 e
  cases ec : commitIn x.plan r with
  | none =>
    rw [ec] at e1
    cases halts_pure.1 e1
    obtain ⟨q, rfl⟩ : ∃ q, y = { x with tally := q } := by
      split at e
      exacts [⟨_, (Prod.mk.inj e).2 ▸ reveal_keeps⟩, ⟨_, (Prod.mk.inj e).2.symm⟩]
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, .refl _, ⟨rfl, fun _ _ => rfl⟩, nofun⟩
  | some c =>
    rw [ec] at e1
    obtain ⟨⟨s, u⟩, e2, e1⟩ := halts_bind.1 e1
    cases halts_pure.1 e1
    rw [if_neg fun q => by
      obtain ⟨d, q⟩ := Option.isSome_iff_exists.1 q
      rw [(Desk.revealIn_some F q).2.2] at ec; cases ec] at e
    cases e
    obtain rfl := (sums_is e2).1
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, List.filter_subset_self _, ⟨by unfold blinded; dsimp only [Member.commit]; split <;> rfl,
      fun a n => (blinded_other n).1⟩, by rintro _ ⟨⟩; exact ⟨s, _, e2, rfl, rfl⟩⟩
theorem sent_is (G : Good x) (n : x.now = .Working) {out} (e : x.send aes k = .ok (.ok out, y)) : x.done < rounds x.plan ∧
    ∃ z, x.prepare = .ok (.ok (), z) ∧ Posted aes k (x.words aes k (x.done + 1)) z y := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  unfold Member.send at e
  simp only [n, reduceCtorEq, false_and, if_false, if_true] at e
  split at e
  · cases halts_pure.1 e
  obtain ⟨a, e, f⟩ := halts_map.1 e
  obtain rfl := Pair.ends_ok f
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  refine ⟨by omega, ?_⟩
  rw [ite_bind, if_neg ((G.2 ns).2.2 ph).1] at e
  obtain ⟨⟨_ | _, z⟩, e1, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨-, ey⟩ := Prod.mk.inj (halts_pure.1 e)
  refine ⟨z, e1, ?_⟩
  obtain ⟨m, w, o, l, ez⟩ := (prepared G n e1).same
  have hp : x.plan = z.plan := by rw [ez]
  have hd : x.done = z.done := by rw [ez]
  have F : FirmOk z.plan := hp ▸ G.1.1
  generalize x.words aes k (x.done + 1) = ws at *
  rw [hp, hd] at ey
  rw [hd] at e3
  clear ez e e1
  have ev : ∃ b v, z.vectors ws = .ok (.ok b, v) := ⟨_, _, e2⟩
  obtain ⟨N, -, li, st, rfl⟩ := Rows.vectors_run e2
  obtain ⟨a1, a2, a3, a4⟩ := tail_posts (by exact F) e3
  have q : Posted aes k ws z { t with stage := .Sent, sent := t.sent ++ [body ++ rest] } := ⟨a1, a2, a3, N, ev, fun c hc => by
    obtain ⟨s, u, b1, b2⟩ := a4 c hc
    exact ⟨_, s, u, by exact ⟨rfl, rfl, rfl, rfl, rfl⟩, by rfl, by rfl, b1, b2⟩⟩
  rw [← ey]
  split
  swap
  · exact q
  obtain ⟨d, c⟩ := Option.isSome_iff_exists.1 ‹_ ∧ _›.1
  rcases Rows.close_eq { t with stage := .Sent, sent := t.sent ++ [body ++ rest] } with c | c <;> rw [c]
  exacts [q, ⟨q.same, List.nil_subset _, q.mem, q.owed, ev, by simp [(Desk.revealIn_some F ‹_›).2.2]⟩]

end Refine.SeedEngineFirm.Honest.Whole
