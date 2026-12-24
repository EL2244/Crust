import SeedEngine.Proof.Game.SwapUser
import SeedEngine.Proof.HonestPromise
/-! What the moves of the functionality keep, apart from its hidden streams. -/
noncomputable section
namespace SeedEngine.Proof.Game.Paper
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The true reply of a place on the run of a record. -/
def val (B : G.Record) (t : G.Sets → G.Stream) (x : G.Priv) (p : G.Place) : (G.kind (G.sort p)).V :=
  B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p

/-- What holds of a record. -/
structure Rec (X : G.Profile) (s : G.Func) (B : G.Record) : Prop where
  known : s.known.isSome
  parse : X.parse B.x = some B.req
  values : ∀ t, B.req.prog.Values (B.hand t)
  own : ∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p
  first : B.first.isSome → B.Joined ∧ B.req.prog.span ≤ B.stage
  priv : ∃ j x, B.priv j = some x

/-- What holds of a state. -/
structure Inv (X : G.Profile) (s : G.Func) : Prop where
  tables : Tables s
  each : ∀ rid B, s.records rid = some B → Rec X s B
  going : ∀ i n rid r, s.stand i n = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined

theorem Inv.hidF {s : G.Func} (h : Inv X s) (a) : Inv X (hidF s a) :=
  ⟨⟨h.tables.salt, h.tables.store, h.tables.made, h.tables.went⟩,
    fun rid B e => have r := h.each rid B e; ⟨r.known, r.parse, r.values, r.own, r.first, r.priv⟩, h.going⟩

/-- A record and a later one. -/
structure Ext (B B' : G.Record) : Prop where
  req : B'.req = B.req
  car : B'.car = B.car
  las : B'.las = B.las
  priv : B.Joined → B'.priv = B.priv
  stage : B.stage ≤ B'.stage
  named : ∀ p, B.req.prog.round p ≤ B.stage → B'.named p = B.named p

theorem Ext.refl (B : G.Record) : Ext B B := ⟨rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl⟩

theorem Ext.joined {B B' : G.Record} (h : Ext B B') (hj : B.Joined) : B'.Joined := by
  simpa only [Record.Joined, h.req, h.priv hj] using hj

theorem Ext.val {B B' : G.Record} (h : Ext B B') (hj : B.Joined) {p : G.Place} (hp : B.req.prog.round p ≤ B.stage + 1) (t x) :
    val B' t x p = val B t x p := by
  have a : B'.hand t = B.hand t := by simp only [Record.hand, h.req, h.car, h.las]
  have b : B'.privs x = B.privs x := by funext j; simp only [Record.privs, h.priv hj]
  simp only [Paper.val, Record.run, a, b, h.req]
  exact truth_before (run_before h.stage h.named hp _ _)

/-- What a move with the call `c` and the answer `a` keeps. -/
structure Next (X : G.Profile) (s : G.Func) (c : G.Both) (a : Both.Ans G c) (s' : G.Func) : Prop where
  inv : Inv X s'
  known : s.known.isSome → s'.known = s.known
  old : ∀ rid B, s.records rid = some B → ∃ B', s'.records rid = some B' ∧ Ext B B' ∧
    (B'.first.isSome → B.first.isSome ∨ ∃ i n o r x, c = .inr (.judge i n o) ∧ s.stand i n = .going rid r ∧ B.priv i = some x ∧
      B.req.prog.span ≤ B.stage)
  new : ∀ rid B', s.records rid = none → s'.records rid = some B' → B'.first = none
  start : ∀ i x priv rid n, (⟨c, a⟩ : (c : G.Both) × Both.Ans G c) = ⟨.inl (.start i x priv), some (rid, n)⟩ →
    ∃ B', s'.records rid = some B' ∧ B'.x = x ∧ B'.first = none ∧ s.known.isSome

theorem Next.same {s s' : G.Func} {c a} (h : Inv X s) (ht : Tables s') (hk : s.known.isSome → s'.known = s.known)
    (hr : s'.records = s.records) (hs : ∀ i n rid r, s'.stand i n = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined)
    (hc : ∀ i x priv rid n, (⟨c, a⟩ : (c : G.Both) × Both.Ans G c) ≠ ⟨.inl (.start i x priv), some (rid, n)⟩) : Next X s c a s' where
  inv := ⟨ht, fun rid B e => have r := h.each rid B (hr ▸ e); ⟨by rw [hk r.known]; exact r.known, r.parse, r.values, r.own, r.first, r.priv⟩,
    hr ▸ hs⟩
  known := hk
  old rid B e := ⟨B, hr ▸ e, .refl B, .inl⟩
  new rid B' e e' := by rw [hr, e] at e'; cases e'
  start i x priv rid n e := absurd e (hc i x priv rid n)

theorem Next.note {s s' : G.Func} {c a rid B'} (h : Inv X s) (ht : Tables s') (hk : s'.known = s.known)
    (hr : s'.records = update s.records rid (some B')) (hB : Rec X s B')
    (old : ∀ B, s.records rid = some B → Ext B B' ∧
      (B'.first.isSome → B.first.isSome ∨ ∃ i n o r x, c = .inr (.judge i n o) ∧ s.stand i n = .going rid r ∧ B.priv i = some x ∧
      B.req.prog.span ≤ B.stage))
    (new : s.records rid = none → B'.first = none)
    (hs : ∀ i n rid r, s'.stand i n = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined)
    (hc : ∀ i x priv rid' n, (⟨c, a⟩ : (c : G.Both) × Both.Ans G c) = ⟨.inl (.start i x priv), some (rid', n)⟩ →
      rid' = rid ∧ B'.x = x ∧ B'.first = none) : Next X s c a s' := by
  have keep : ∀ n B, s.records n = some B → ∃ C, s'.records n = some C ∧ Ext B C ∧
      (C.first.isSome → B.first.isSome ∨ ∃ i m o r x, c = .inr (.judge i m o) ∧ s.stand i m = .going n r ∧ B.priv i = some x ∧
      B.req.prog.span ≤ B.stage) :=
    fun n B e => by
      by_cases k : n = rid
      · subst k; exact ⟨B', by rw [hr, update_self], old B e⟩
      · exact ⟨B, by rw [hr, update_of_ne k, e], .refl B, .inl⟩
  refine ⟨⟨ht, fun n C e => ?_, fun i n m r e => ?_⟩, fun _ => hk, keep, fun n C e e' => ?_, fun i x priv n m e => ?_⟩
  · have r : Rec X s C := by
      by_cases k : n = rid
      · subst k; rw [hr, update_self] at e; cases e; exact hB
      · rw [hr, update_of_ne k] at e; exact h.each n C e
    exact ⟨hk ▸ r.known, r.parse, r.values, r.own, r.first, r.priv⟩
  · obtain ⟨B, a, b⟩ := hs i n m r e
    obtain ⟨C, d, k, -⟩ := keep _ _ a
    exact ⟨C, d, k.joined b⟩
  · by_cases k : n = rid
    · subst k; rw [hr, update_self] at e'; cases e'; exact new e
    · rw [hr, update_of_ne k, e] at e'; cases e'
  · obtain ⟨rfl, b⟩ := hc i x priv n m e
    exact ⟨B', by rw [hr, update_self], b.1, b.2, hB.known⟩

theorem going_put {s : G.Func} (h : Inv X s) {i n} {t : G.Stand} (ht : ∀ rid r, t = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined) :
    ∀ j m rid r, put s.stand i n t j m = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined := fun j m rid r e => by
  rcases Promise.put_cases s.stand i n t j m with ⟨-, -, k⟩ | ⟨-, k⟩
  · exact ht rid r (k ▸ e)
  · exact h.going j m rid r (k ▸ e)

theorem enter_own {B : G.Record} (h : ∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p) (t x i r e y offset u) (p : G.Place)
    (hp : ((B.enter t x i r e y offset u).2.own p).isSome) : ¬ B.req.prog.Formed p := by
  by_cases k : (B.own p).isSome
  · exact h p k
  · simp only [Record.enter, Option.isSome_or, Bool.or_eq_true, k, or_false, Bool.false_eq_true] at hp
    unfold Program.Formed
    split_ifs at hp
    · cases e : B.req.prog.role p with
      | input j value =>
        simp only [e] at hp ⊢
        split_ifs at hp with c
        · exact not_not.2 (c.1 ▸ c.2)
        · simp at hp
      | kept => simp [e] at hp
      | opened => simp [e] at hp
      | _ => exact id
    · simp at hp

theorem next {s s' : G.Func} {T c a} (h : Inv X s) (m : Promise.Move X M s T c a s') : Next X s c a s' := by
  have t := h.tables
  cases m with
  | store k l v y => exact .same h ⟨t.salt, put_mem t.store k l v y, t.made, t.went⟩ (fun _ => rfl) rfl h.going nofun
  | draw i a hi hk =>
    refine .same h ⟨fun j e => ?_, t.store, t.made, t.went⟩ (fun _ => rfl) rfl h.going nofun
    by_cases k : j = i
    · subst k; exact ⟨hi, hk⟩
    · exact t.salt j (by simpa only [update_of_ne k] using e)
  | again i x priv y rid B =>
    exact .same h ⟨fun j e => t.salt j (salt_less i j e), t.store, t.made, t.went⟩ (fun _ => rfl) rfl h.going nofun
  | start i x priv y rid B hy fits _ hB hx hp =>
    have hi := t.salt i (by rw [fits.2.1]; rfl)
    have R : X.parse B.x = some B.req ∧ (∀ t, B.req.prog.Values (B.hand t)) ∧ (∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p) ∧
        ¬ B.Joined ∧ B.first = none := by
      have nj (e : X.parse B.x = some B.req) : ¬ B.Joined := fun j => by
        obtain rfl : y = B.req := Option.some.inj ((hx ▸ hy).symm.trans e)
        simpa [hp] using j i fits.1 hi.1
      rcases hB with e | ⟨-, rfl⟩
      · have r := h.each _ _ e
        exact ⟨r.parse, r.values, r.own, nj r.parse, Option.not_isSome_iff_eq_none.1 fun k => nj r.parse (r.first k).1⟩
      · exact ⟨hy, fresh_values t x y, nofun, nj hy, rfl⟩
    refine .note h ⟨fun j e => t.salt j (salt_less i j e), t.store, t.made, fun j n w e => ?_⟩ rfl rfl
      ⟨hi.2, R.1, R.2.1, R.2.2.1, fun k => by simp [R.2.2.2.2] at k, i, priv, update_self ..⟩
      (fun C e => ?_) (fun _ => R.2.2.2.2) (going_put h nofun) fun _ _ _ _ _ e => by cases e; exact ⟨rfl, hx, R.2.2.2.2⟩
    · obtain ⟨C, a, b⟩ := t.went j n w e
      by_cases k : w.2 = rid
      · refine ⟨{ B with priv := update B.priv i (some priv) }, by rw [k]; exact update_self rid _ s.records, ?_⟩
        rcases hB with e | ⟨e, -⟩
        · obtain rfl : B = C := Option.some.inj (e.symm.trans (k ▸ a))
          exact b
        · rw [k, e] at a; cases a
      · exact ⟨C, (update_of_ne k ..).trans a, b⟩
    · obtain rfl : B = C := by
        rcases hB with k | ⟨k, -⟩
        · exact Option.some.inj (k.symm.trans e)
        · rw [k] at e; cases e
      exact ⟨⟨rfl, rfl, rfl, fun j => absurd j R.2.2.2.1, le_rfl, fun _ _ => rfl⟩, .inl⟩
  | give i n y => exact .same h ⟨t.salt, t.store, t.made, t.went⟩ (fun _ => rfl) rfl h.going nofun
  | fix k =>
    have e (hk : s.known.isSome) : some (s.known.getD k) = s.known := by
      obtain ⟨k', e⟩ := Option.isSome_iff_exists.1 hk
      rw [e]; rfl
    exact .same h ⟨fun j e => ⟨(t.salt j e).1, rfl⟩, t.store, t.made, t.went⟩ e rfl h.going nofun
  | go i n rid B _ hB hj =>
    refine .same h ⟨t.salt, t.store, t.made, fun j m w e => ?_⟩ (fun _ => rfl) rfl
      (going_put h fun _ _ e => by cases e; exact ⟨B, hB, hj⟩) nofun
    rcases Promise.put_cases s.went i n (some (B.req.prog, rid)) j m with ⟨-, -, k⟩ | ⟨-, k⟩
    · obtain rfl := Option.some.inj (k.symm.trans e)
      exact ⟨B, hB, rfl⟩
    · exact t.went j m w (k ▸ e)
  | name rid e B hB hj lt =>
    have r := h.each _ _ hB
    refine .note h (t.of_note hB (by rfl) rfl (fun _ => id) rfl rfl rfl t.made) rfl rfl
      ⟨r.known, r.parse, r.values, r.own, fun k => absurd (r.first k).2 (by omega), r.priv⟩ (fun C k => ?_)
      (fun k => by rw [k] at hB; cases hB) h.going nofun
    obtain rfl := Option.some.inj (hB.symm.trans k)
    exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, Nat.le_succ _, fun p hp => if_neg fun c => by omega⟩, .inl⟩
  | enter i n e offset rid r B x y u hs _ hB =>
    have R := h.each _ _ hB
    refine .note h (t.of_note hB (by rfl) rfl (fun _ => id) rfl rfl rfl t.made) rfl rfl
      ⟨R.known, R.parse, R.values, enter_own R.own _ _ _ _ _ _ _ _, R.first, R.priv⟩ (fun C k => ?_)
      (fun k => by rw [k] at hB; cases hB) (going_put h fun _ _ e => by cases e; exact h.going _ _ _ _ hs) nofun
    obtain rfl := Option.some.inj (hB.symm.trans k)
    exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl⟩, .inl⟩
  | spoil rid B hB =>
    have R := h.each _ _ hB
    refine .note h (t.of_note hB (by rfl) rfl (fun _ => id) rfl rfl rfl t.made) rfl rfl
      ⟨R.known, R.parse, R.values, R.own, R.first, R.priv⟩ (fun C k => ?_) (fun k => by rw [k] at hB; cases hB) h.going nofun
    obtain rfl := Option.some.inj (hB.symm.trans k)
    exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl⟩, .inl⟩
  | pass i n g e got y rid r B x hs hB hx al =>
    have R := h.each _ _ hB
    obtain ⟨C, hC, hj⟩ := h.going _ _ _ _ hs
    obtain rfl := Option.some.inj (hB.symm.trans hC)
    refine .note h (t.of_note hB (by rfl) rfl (fun _ => id) rfl rfl rfl fun g' o k u w a b => ?_) rfl rfl
      ⟨R.known, R.parse, R.values, R.own, fun _ => ⟨hj, al.2.1⟩, R.priv⟩ (fun C k => ?_)
      (fun k => by rw [k] at hB; cases hB) (going_put h nofun) nofun
    · by_cases k : g' = g
      · subst k
        obtain rfl := Option.some.inj ((update_self g' _ s.made).symm.trans a)
        obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 b
        exact wire_mem (R.values _) ..
      · exact t.made _ _ _ _ _ ((update_of_ne k ..).symm.trans a) b
    · obtain rfl := Option.some.inj (hB.symm.trans k)
      exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl⟩, fun _ => .inr ⟨i, n, _, r, x, rfl, hs, hx, al.2.1⟩⟩
  | fail i n o => exact .same h ⟨t.salt, t.store, t.made, t.went⟩ (fun _ => rfl) rfl (going_put h nofun) nofun
  | _ => exact .same h t (fun _ => rfl) rfl h.going nofun

end SeedEngine.Proof.Game.Paper
