import Refine.MoulinSealedBound.Witness.Once
/-! # A fork beside a signature, and beside a forgery -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Fork
open MoulinMajority.ByteMove.Run (Tri Sit zeros)

abbrev first (N : Setting G V) (y : (types G V).Pub × (Party G → (onBytes N).State) × Unit) : World N := ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩
theorem opens_seat (N : Setting G V) (X : Tables) i store (d d₁ : Bench G V) p task period seed u e (hp : d.procs p = none)
    (h : opens N X i store d p task period seed = some (u, d₁)) (he : d₁.procs p = some e) : e.rid = none ∧ e.age = 0 ∧ ∃ s, e.stands = .batch s := by
  unfold opens at h; dsimp only at h
  split at h
  · obtain ⟨a, h⟩ := after_some h; split at h
    · cases h
    · obtain ⟨b, h⟩ := after_some h; obtain ⟨c, h⟩ := after_some h
      split at h
      · split at h
        · cases h
        · obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
          simp only [update_self, Option.some.injEq] at he; subst he; exact ⟨rfl, rfl, _, rfl⟩
      · cases h; rw [hp] at he; cases he
  · cases h; rw [hp] at he; cases he
theorem after_ok {β γ : Type} {r : Result β} {f : β → Option γ} {w} (h : after r f = some w) : ∃ x, r = .ok x ∧ f x = some w := by
  unfold after at h; split at h
  · rename_i a; exact ⟨_, a.choose_spec, h⟩
  · cases h
/-- The marked call of DrawRepeats is a first reply that the code takes. -/
theorem is_reply (N : Setting G V) (X : Tables) store (d : Bench G V) p (e : Seat G) y z t rid n s (hr : e.rid = none) (ha : e.age = 0) (hs : e.stands = .batch s)
    (h : feeds N X store d p e y = some z) (m : z.1.2 = some (t, rid, n)) : n = 0 ∧ t = e.t ∧ ∃ b r s', y = .reply b ∧
      (letI := X.ext; sealed.party.Prepare.round prepare.Either.Insts.Moulin_majorityPrepareProgram s (slice b)) = .ok (.Ok r, s') := by
  unfold feeds at h; dsimp only at h; rw [hs, hr, ha] at h
  cases y <;> dsimp only at h
  · obtain ⟨⟨r, s'⟩, ok, h⟩ := after_ok h
    dsimp only at h
    split at h <;> cases h
    · cases m; exact ⟨rfl, rfl, _, _, _, rfl, ok⟩
    · cases m; exact ⟨rfl, rfl, _, _, _, rfl, ok⟩
    · cases m
  · obtain ⟨_, h⟩ := after_some h; cases h; cases m
  · obtain ⟨_, h⟩ := after_some h; cases h; cases m
  · cases h; cases m
  · cases h; cases m
theorem batch_mark (N : Setting G V) (X : Tables) store (d d' : Bench G V) p p' (e : Seat G) y s (h : e.stands = .batch s) :
    (feeds N X store d p e y).map (·.1) = (feeds N X store d' p' e y).map (·.1) := by
  unfold feeds; dsimp only; rw [h]
  cases y <;> dsimp only
  · rw [after_map, after_map]; congr 1; funext ⟨r, s⟩; dsimp only; split <;> rfl
  · rw [after_map, after_map]; rfl
  · rw [after_map, after_map]; rfl
  · rfl
  · rfl
theorem move_keeps {N : Setting G V} (X : Tables) (w : World N) x : (World.move X x w).2.store = w.store ∧ ∀ i, (World.move X x w).2.log.Corrupt i ↔ w.log.Corrupt i := by
  rcases x with z | f | ⟨i, run, x⟩
  · exact ⟨rfl, fun _ => Iff.rfl⟩
  · exact ⟨rfl, fun _ => Iff.rfl⟩
  · simp only [World.move]; split
    · split
      · exact ⟨rfl, fun _ => by simp [Log.Corrupt, Log.add]⟩
      · exact ⟨rfl, fun _ => Iff.rfl⟩
    · exact ⟨rfl, fun _ => Iff.rfl⟩
theorem Reach.keeps {N : Setting G V} {X : Tables} {w₀ w : World N} (h : Reach X w₀ w) : w.store = w₀.store ∧ ∀ i, w.log.Corrupt i ↔ w₀.log.Corrupt i := by
  obtain ⟨p, h⟩ := h
  induction p generalizing w₀ with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, fun _ => Iff.rfl⟩
  | draw q k ih => obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b m
  | ask y k ih =>
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; cases (PMF.mem_support_pure_iff ..).1 mb
    have a := ih _ m; have b := move_keeps X w₀ y
    exact ⟨a.1.trans b.1, fun i => (a.2 i).trans (b.2 i)⟩
/-- The conjuncts of DrawRepeats at the world w. -/
def At (N : Setting G Unit) (X : Tables) (w : World N) : Prop := ∃ i p p' task period seed u d e y z t rid n, p' ≠ p ∧ (w.bench i).procs p = none ∧ (w.bench i).procs p' = none ∧
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d) ∧ d.procs p = some e ∧ feeds N X (w.store i) d p e y = some z ∧
    z.1.2 = some (t, rid, n) ∧ ¬ w.log.Corrupt i ∧ i ∈ t.signers \ G.corrupt ∧ task.length < 2 ^ 60 ∧
    Short (G := G) (V := Unit) (.inr (.feed p y)) ∧ Short (G := G) (V := Unit) (.inr (.feed p' y))
theorem carry {N : Setting G Unit} {X : Tables} {w w' : World N} (h : At N X w) (st : w'.store = w.store) (co : ∀ i, w'.log.Corrupt i ↔ w.log.Corrupt i) (few : Few w') : At N X w' := by
  obtain ⟨i, p, p', task, period, seed, u, d, e, y, z, t, rid, n, ne, hp, hp', ho, he, hz, mark, honest, si, len, s, s'⟩ := h
  obtain ⟨b, free⟩ := few i
  obtain ⟨-, -, x, hx⟩ := opens_seat N X i _ _ _ p task period seed u e hp ho he
  obtain ⟨o, -, -⟩ := open_any N X i (w.store i) (w.bench i) d (w'.bench i) p b task period seed u e hp (free _ le_rfl) ho he
  have v := batch_mark N X (w.store i) { w'.bench i with procs := update (w'.bench i).procs b (some e) } d b p e y x hx
  rw [hz] at v
  obtain ⟨z', q, r'⟩ := Option.map_eq_some_iff.1 v
  refine ⟨i, b, b + 1, task, period, seed, u, _, e, y, z', t, rid, n, by omega, free _ le_rfl, free _ (by omega), by rw [st]; exact o, update_self .., by rw [st]; exact q,
    by rw [r']; exact mark, by rw [co]; exact honest, si, len, by cases y <;> exact s, by cases y <;> exact s⟩
theorem only_one {D : Form G V} {w : Log (layered D)} (i : Party G) (h : ∀ j run x u m notes, .step j run x (u, some m) notes ∈ w.events → j = i) : Forked D w fun _ => 1 := by
  intro j r y v t rid n notes _
  refine card_le_one.2 fun a ha b hb => ?_
  have sole (c : Party G) (hc : ¬ (ages w c rid).Nodup) : c = i := by
    by_contra ne; apply hc
    have : ages w c rid = [] := by
      unfold ages
      refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
      split
      · exact if_neg fun q => ne (q.1.symm.trans (h _ _ _ _ _ _ ha))
      · rfl
    rw [this]; exact List.nodup_nil
  exact (sole a (mem_filter.1 ha).2).trans (sole b (mem_filter.1 hb).2).symm
theorem late_logs (N : Setting G V) (X : Tables) (w : World N) (i : Party G) run p p' task period seed u d₁ e y z (ne : p' ≠ p)
    (hp : (w.bench i).procs p = none) (hp' : (w.bench i).procs p' = none)
    (ho : opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁)) (he : d₁.procs p = some e) (hz : feeds N X (w.store i) d₁ p e y = some z)
    (honest : ¬ w.log.Corrupt i)
    (o : Short (G := G) (V := V) (.inr (.open p task period seed))) (o' : Short (G := G) (V := V) (.inr (.open p' task period seed)))
    (s : Short (G := G) (V := V) (.inr (.feed p y))) (s' : Short (G := G) (V := V) (.inr (.feed p' y))) :
    let w₁ := (World.move X (.step i run (.inr (.open p task period seed))) w).2
    let w₂ := (World.move X (.step i run (.inr (.feed p y))) w₁).2
    let w₃ := (World.move X (.step i run (.inr (.open p' task period seed))) w₂).2
    let w₄ := (World.move X (.step i run (.inr (.feed p' y))) w₃).2
    w₄.log = (((w.log.add (.step i run (.inr (.copy 0 0)) u [])).add (.step i run (.inr (.copy 0 0)) z.1 [])).add (.step i run (.inr (.copy 0 0)) u [])).add (.step i run (.inr (.copy 0 0)) z.1 []) := by
  have st := others_stay N X (w.store i) d₁ p p' ne e y hz
  obtain ⟨-, ed, un⟩ := open_any N X i (w.store i) (w.bench i) d₁ (w.bench i) p p task period seed u e hp hp ho he
  have free : z.2.procs p' = none := by rw [st.2, ed]; exact (update_of_ne ne ..).trans hp'
  obtain ⟨o₃, -, -⟩ := open_any N X i (w.store i) (w.bench i) d₁ z.2 p p' task period seed u e hp free ho he
  let d₃ : Bench G V := { z.2 with procs := update z.2.procs p' (some e) }
  have v := same_mark N X (w.store i) d₃ d₁ st.1 p' p e y
  rw [hz] at v
  obtain ⟨⟨w', d₄⟩, q', r'⟩ := Option.map_eq_some_iff.1 v
  intro w₁ w₂ w₃ w₄
  have keep (v : Log (layered N.form)) x u (hv : ¬ v.Corrupt i) : ¬ (v.add (.step i run x u [])).Corrupt i := by
    simpa [Log.Corrupt, Log.add] using hv
  have e₁ : w₁ = { w with log := w.log.add (.step i run (.inr (.copy 0 0)) u []), bench := update w.bench i d₁ } := by
    simp only [w₁, World.move]; rw [if_pos ⟨o, honest, by simp⟩]; simp only [step]; rw [ho]; rfl
  have e₂ : w₂ = { w₁ with log := w₁.log.add (.step i run (.inr (.copy 0 0)) z.1 []), bench := update w₁.bench i z.2 } := by
    simp only [w₂, World.move]; rw [if_pos ⟨s, by rw [e₁]; exact keep _ _ _ honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed p y)) = some z := by rw [e₁]; simp [step, he, hz]
    rw [this]; rfl
  have e₃ : w₃ = { w₂ with log := w₂.log.add (.step i run (.inr (.copy 0 0)) u []), bench := update w₂.bench i d₃ } := by
    simp only [w₃, World.move]; rw [if_pos ⟨o', by rw [e₂, e₁]; exact keep _ _ _ (keep _ _ _ honest), by simp⟩]
    have : step N X i (w₂.store i) (w₂.bench i) (.inr (.open p' task period seed)) = some (u, d₃) := by rw [e₂, e₁]; simpa [step] using o₃
    rw [this]; rfl
  have e₄ : w₄.log = w₃.log.add (.step i run (.inr (.copy 0 0)) z.1 []) := by
    simp only [w₄, World.move]; rw [if_pos ⟨s', by rw [e₃, e₂, e₁]; exact keep _ _ _ (keep _ _ _ (keep _ _ _ honest)), by simp⟩]
    have b : d₃.procs p' = some e := update_self ..
    have : step N X i (w₃.store i) (w₃.bench i) (.inr (.feed p' y)) = some (z.1, d₄) := by
      rw [e₃, e₂, e₁]; simp only [step, update_self, b, Option.elim]; rw [q']; exact congrArg (fun x => some (x, d₄)) r'
    rw [this]; rfl
  rw [e₄, e₃, e₂, e₁]
theorem lone_at {N : Setting G Unit} {X : Tables} (hN : Suits N) (hK : Refine.Moulin.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) (c : At N X (first N y)) :
    ∃ w, Reach X (first N y) w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ (Forked N.form w.log fun _ => 1) ∧ w.log.pub = y.1 ∧
      w.log.events.length = 4 + #G.corrupt ∧ ∃ i, ∀ j run x u notes, .step j run x u notes ∈ w.log.events → j = i ∧ x.isRight := by
  obtain ⟨i, p, p', task, period, seed, u, d, e, y', z, t, rid, n, ne, hp, hp', ho, he, hz, mark, honest, si, len, s, s'⟩ := c
  have r : Reach X (first N y) (first N y) := ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩
  have r4 := (((r.next (.step i 0 (.inr (.open p task period seed)))).next (.step i 0 (.inr (.feed p y')))).next (.step i 0 (.inr (.open p' task period seed)))).next (.step i 0 (.inr (.feed p' y')))
  have L := late_logs N X (first N y) i 0 p p' task period seed u d e y' z ne hp hp' ho he hz honest len len s s'
  dsimp only at L
  have lone : ∀ j run x u notes, .step j run x u notes ∈ (World.move X (.step i 0 (.inr (.feed p' y'))) (World.move X (.step i 0 (.inr (.open p' task period seed)))
      (World.move X (.step i 0 (.inr (.feed p y'))) (World.move X (.step i 0 (.inr (.open p task period seed))) (first N y)).2).2).2).2.log.events → j = i ∧ x.isRight := by
    intro j run x u notes m; rw [L] at m; simp [Log.add] at m
    rcases m with m | m | m | m <;> (obtain ⟨rfl, -, rfl, -⟩ := m; exact ⟨rfl, rfl⟩)
  exact ⟨_, r4, Reach.whole (says_of onlinePart batch_holds) hN hK my r4,
    (Witness.replays G Unit N X i p p' ne).2 _ 0 task period seed u d e y' z t rid n hp hp' ho he hz mark honest si len s s',
    only_one i fun _ _ _ _ _ _ m => (lone _ _ _ _ _ m).1, by rw [L]; rfl, by rw [L]; simp [Log.add]; omega, i, lone⟩
theorem goal_moves {N : Setting G V} {X : Tables} {w w' : Log (layered N.form)} (f) (lv level : Fin 5) st (pub : w'.pub = w.pub) (co : ∀ i, w'.Corrupt i ↔ w.Corrupt i)
    (nn : ∀ i run k, ¬ w.Noted i run k) (ns : ∀ i run t, ¬ w'.Started i run t)
    (h : fixed (table X) (((model N.form).valid w lv f).via N.oracle) = .pure True) :
    True ∈ (fixed (table X) (((model N.form).unapproved level f ⟨w', st, ()⟩).via N.oracle)).support := by
  unfold Model.valid at h
  rw [Hop.via_bind, Hop.fixed_bind] at h
  obtain ⟨b, hb⟩ := (fixed (table X) (((layered N.form).verify w.pub f.origin.key f.msg f.sig).via N.oracle)).support_nonempty
  have ok : b ∧ (model N.form).Protects w (strictAt lv) f.origin := by
    have : (b ∧ (model N.form).Protects w (strictAt lv) f.origin) ∈ (PMF.pure True).support := h ▸ (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (PMF.mem_support_pure_iff ..).2 rfl⟩
    exact of_eq_true ((PMF.mem_support_pure_iff ..).1 this)
  have hon (h c) : (model N.form).Honest w' h c ↔ (model N.form).Honest w h c := by
    simp [Model.Honest, Log.Party, model, Model.static, co]
  have fit : (model N.form).Fit w' f.origin := by have := ok.2.2 _ .first; unfold Model.Fit at *; simpa only [hon] using this
  have few {P} (a : (model N.form).Enough w' f.origin P) : ∃ c, P c := by
    by_contra v
    exact absurd (le_trans a (card_le_card fun c m => mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.resolve_left fun u => v ⟨c, u⟩⟩)) (not_le.2 fit.1)
  have stays {strict new} (a : (model N.form).Agreed w' strict f.origin new) : False := by
    obtain ⟨aux, a⟩ := a
    obtain ⟨c, i, -, run, m⟩ : ∃ c, w'.Party c fun i => ∃ run, w'.Started i run (.reshare f.origin new aux) := by
      cases strict
      exacts [let ⟨c, _, u⟩ := a; ⟨c, u⟩, few a]
    exact ns _ _ _ m
  have prot (strict) : (model N.form).Protects w' strict f.origin := by
    refine ⟨.inl (by rw [pub]; exact ok.2.1.resolve_right fun ⟨c, _, i, _, run, aux, _, n⟩ => nn _ _ _ n), fun h' v => ?_⟩
    obtain rfl : h' = f.origin := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays a).elim
    exact fit
  have fresh {c r} (a : w'.Approved c r) : False := by obtain ⟨i, -, run, m⟩ := a; exact ns _ _ _ m
  have new : (model N.form).New w' w'.Approved false level f := fun h' v u => by
    obtain rfl : h' = f.origin := by
      clear u
      induction v with
      | first => rfl
      | next _ a _ _ ih => subst ih; exact (stays a).elim
    fin_cases level
    · obtain ⟨r, f, c, -, a⟩ := u; exact fresh a
    · obtain ⟨c, r, f, a⟩ := few u; exact fresh a
    · obtain ⟨r, f, a⟩ := u; obtain ⟨c, a⟩ := few a; exact fresh a
    · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := few a; exact fresh a
    · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := few a; exact fresh a
  unfold Model.unapproved Model.forged Model.valid
  dsimp only
  rw [Hop.via_bind, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨b ∧ (model N.form).Protects w' (strictAt level) f.origin, ?_, (PMF.mem_support_pure_iff ..).2 (eq_true ⟨⟨ok.1, prot _⟩, new⟩).symm⟩
  rw [Hop.via_bind, Hop.fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem law_inv {N : Setting G V} {X : Tables} (P : World N → Prop) (all : ∀ w x, P w → P (World.move X x w).2) (p : Prog (Call G V) Call.Reply α) :
    ∀ w, P w → ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, P z.2 := by
  induction p with
  | ret a => intro w h z m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro w r z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b w r z m
  | ask x k ih =>
    intro w r z m; obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ _ (all w x r) z m
theorem plain_move {N : Setting G V} (X : Tables) (pub) (w : World N) x (h : w.log.pub = pub ∧ (∀ i, ¬ w.log.Corrupt i) ∧ ∀ i run k, ¬ w.log.Noted i run k) :
    (World.move X x w).2.log.pub = pub ∧ (∀ i, ¬ (World.move X x w).2.log.Corrupt i) ∧ ∀ i run k, ¬ (World.move X x w).2.log.Noted i run k := by
  refine ⟨?_, fun i => by rw [(move_keeps X w x).2]; exact h.2.1 i, ?_⟩ <;> rcases x with z | f | ⟨i, run, x⟩
  · exact h.1
  · exact h.1
  · simp only [World.move]; split
    · split <;> exact h.1
    · exact h.1
  · exact h.2.2
  · exact h.2.2
  · simp only [World.move]; split
    · split
      · rintro j r k ⟨a, b, c, m, mk⟩
        rcases List.mem_cons.1 m with m | m
        · cases m; cases mk
        · exact h.2.2 j r k ⟨a, b, c, m, mk⟩
      · exact h.2.2
    · exact h.2.2

theorem draw_at (words' : Says) {N : Setting Tri Unit} {X : Tables} {key task B W r} (hN : Suits N) (hK : Refine.Moulin.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) {e}
    (me : e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support)
    (words : ∃ u, e.1.1.getD 0 0 ⟨0, by decide⟩ = .octets u) :
    ∃ w : World N, Reach X ⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w ∧ At N X w := by
  have c0 : (Tri.corrupt.toList.map .corrupt : List (Event (layered N.form))) = [] := by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  have bare₀ : Bare (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N).log := by
    intro i run x u m notes h; simp at h
  have fresh₀ : Fresh X (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) := fun i p e h => nomatch h
  rw [← c0] at me
  have OK := fun w => Reach.ok words' hN hK my (w := w)
  have few₀ : Few (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) := fun _ => ⟨0, fun _ _ => rfl⟩
  generalize hw₀ : (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) = w₀ at me OK few₀ bare₀ fresh₀ ⊢
  have start : Reach X w₀ w₀ := ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩
  have first : ∃ w, (Reach X w₀ w ∧ Bare w.log ∧ Fresh X w) ∧ ∃ i p y e z m, (∀ q, Short (G := Tri) (V := Unit) (.inr (.feed q y))) ∧ ¬ w.log.Corrupt i ∧ (w.bench i).procs p = some e ∧
      feeds N X (w.store i) (w.bench i) p e y = some z ∧ z.1.2 = some m := by
    by_contra no
    obtain ⟨u, h⟩ := words
    refine ends_inv (fun w => Reach X w₀ w ∧ Bare w.log ∧ Fresh X w) (fun w hw x =>
      have bb : Bare (World.move X x w).2.log := by_contra fun q => no ⟨w, hw, marking hw.2.1 x q⟩
      ⟨by_contra fun q => ?_, hw.1.next x, bb, fresh_move hw.2.2 x bb⟩) _
      (calls_quiet key task B W r) w₀ ⟨start, bare₀, fresh₀⟩ e me _ _ h
    obtain ⟨i, p, m, s, z, u, short, honest, hp, hz, hu⟩ := loud_call x q
    obtain ⟨rid, mark⟩ := octets_marked N X _ _ p s m u z hz hu
    exact no ⟨w, hw, i, p, .reply m, s, z, _, fun _ => short, honest, hp, hz, mark⟩
  obtain ⟨w, ⟨rw', bare, fresh⟩, i, p, m, s, z, ⟨t, rid, n⟩, short, honest, hp, hz, mark⟩ := first
  obtain ⟨b, free⟩ := rw'.few few₀ i
  have ok : t.Ok := by
    refine OK _ (rw'.next (.step i 0 (.inr (.feed p m)))) i 0 (.inr (.copy 0 0)) z.1.1 t rid n [] ?_
    have : step N X i (w.store i) (w.bench i) (.inr (.feed p m)) = some z := by simp only [step, hp, Option.elim]; exact hz
    simp only [World.move]; rw [if_pos ⟨short p, honest, by simp⟩, this]
    simp only [Log.add, ← mark]; exact .head _
  rcases fresh i p s hp with dr | ⟨-, tk, period, seed, u, len, op⟩
  · rw [feeds_dropped N X _ _ p s m z dr hz] at mark; cases mark
  have v := same_mark N X (w.store i) { w.bench i with procs := update (w.bench i).procs b (some s) } (w.bench i) rfl b p s m
  rw [hz] at v
  obtain ⟨z', q, r'⟩ := Option.map_eq_some_iff.1 v
  exact ⟨w, rw', i, b, b + 1, tk, period, seed, u, _, s, m, z', t, rid, n, by omega, free _ le_rfl, free _ (by omega), op _ b (free _ le_rfl), update_self .., q,
    by rw [r']; exact mark, honest, tri_signers _ ok i, len, short _, short _⟩
theorem forgedInside : ForgedInside := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, y, my, e, me, -, words, -, -, -, -, σ, -, valid⟩ := Witness.signs wide
  obtain ⟨w, rw', c⟩ := draw_at (says_of onlinePart batch_holds) hN hK my me (let ⟨u, h⟩ := words 0 (by norm_num) ⟨0, by decide⟩; ⟨_, h⟩)
  have k := Reach.keeps (X := X) (w₀ := first N y) (w := w) rw'
  obtain ⟨v, r4, a, b, d, pub, -, i, lone⟩ := lone_at hN hK my (carry c k.1.symm (fun i => (k.2 i).symm) fun _ => ⟨0, fun _ _ => rfl⟩)
  have inv := law_inv _ (fun w x => plain_move X y.1 w x) _ _ ⟨rfl, fun i m => (by cases m), fun i run k ⟨_, _, _, m, _⟩ => (by cases m)⟩ e me
  have none (j) : ¬ v.log.Corrupt j := by rw [r4.keeps.2]; simp [Log.Corrupt, show Tri.corrupt = ∅ from rfl]
  exact ⟨Tri, N, X, ⟨r.share, r.msg, σ⟩, hN, hK, v, ⟨y, my, r4⟩, a, b, d, fun level => goal_moves _ 4 level _ (pub.trans inv.1.symm)
    (fun j => iff_of_false (none j) (inv.2.1 j)) inv.2.2 (fun j run t ⟨_, _, m⟩ => by cases (lone _ _ _ _ _ m).2) valid⟩
section
variable {Q Q' β γ : Type} {R : Q → Type} {R' : Q' → Type}
def Only (ok : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask x k => ok x ∧ ∀ y, Only ok (k y)
variable {ok : Q → Prop}
theorem Only.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Only ok p) (k : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Only.each : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (∀ i, Only ok (f i)) → Only ok (each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => (h 0).bind fun a => (Only.each n _ fun i => h i.succ).bind fun v => trivial
theorem Only.mapM (f : γ → Prog Q R β) (h : ∀ a, Only ok (f a)) : ∀ l : List γ, Only ok (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun b => (Only.mapM f h l).bind fun v => trivial
theorem Only.via (h : (x : Q') → Prog Q R (R' x)) (k : ∀ x, Only ok (h x)) (p : Prog Q' R' β) : Only ok (p.via h) := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact ih
  | ask x g ih => exact (k x).bind ih
end
def atZero : Call G V → Prop
  | .step _ _ (.inr (.open p ..)) | .step _ _ (.inr (.feed p _)) => p = 0
  | .step _ _ (.inr (.copy ..)) => False
  | _ => True
theorem calls_zero key task B W r : Only atZero (calls key task B W r) := by
  have A (run) (x) (h : ∀ i, atZero (.step i run (x i) : Call Tri Unit)) : Only atZero (atAll run x) := Only.each _ _ fun i => ⟨h i, fun _ => trivial⟩
  unfold calls
  refine Only.bind (A _ _ ?_) fun _ => Only.bind (Only.mapM _ (fun n => A _ _ ?_) _) fun a => Only.bind (A _ _ ?_) fun _ =>
    Only.bind (A _ _ ?_) fun s => Only.bind (Only.mapM _ (fun n => A _ _ ?_) _) fun b => ?_
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => trivial
  · exact fun _ => rfl
  · exact fun _ => rfl
  rw [map_eq_pure_bind]
  refine Only.bind (Only.via _ (fun z => ?_) _) fun _ => trivial
  exact ⟨trivial, fun _ => trivial⟩
theorem law_only {N : Setting G V} {X : Tables} {ok} (P : World N → Prop) (all : ∀ w x, ok x → P w → P (World.move X x w).2) (p : Prog (Call G V) Call.Reply α) :
    Only ok p → ∀ w, P w → ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, P z.2 := by
  induction p with
  | ret a => intro _ w h z m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro o w r z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (o b) w r z m
  | ask x k ih =>
    intro o w r z m; obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ (o.2 _) _ (all w x o.1 r) z m
def Line {N : Setting G V} (w : World N) : Prop := ∀ j rid, (ages w.log j rid).Nodup ∧ ∀ n ∈ ages w.log j rid, ∃ e, (w.bench j).procs 0 = some e ∧ e.rid.isSome ∧ n < e.age
theorem feeds_shape (N : Setting G V) (X : Tables) store (d : Bench G V) p (e : Seat G) y z (hp : d.procs p = some e) (h : feeds N X store d p e y = some z) :
    ∃ e', z.2.procs p = some e' ∧ (z.1.2 = none ∧ (e.rid.isSome → e'.rid.isSome ∧ e'.age = e.age) ∨ (∃ t rid, z.1.2 = some (t, rid, e.age)) ∧ e'.rid.isSome ∧ e'.age = e.age + 1) := by
  have K (rid : Option Dig) (s) (hr : e.rid.isSome → rid.isSome) : ∃ e' : Seat G, update d.procs p (some ⟨e.t, rid, if rid.isSome then e.age + 1 else 0, s⟩) p = some e' ∧
      (rid.map (e.t, ·, e.age) = none ∧ (e.rid.isSome → e'.rid.isSome ∧ e'.age = e.age) ∨ (∃ t r, rid.map (e.t, ·, e.age) = some (t, r, e.age)) ∧ e'.rid.isSome ∧ e'.age = e.age + 1) := by
    cases rid with
    | none => exact ⟨_, update_self .., .inl ⟨rfl, fun h => absurd (hr h) (by simp)⟩⟩
    | some r => exact ⟨_, update_self .., .inr ⟨⟨_, _, rfl⟩, rfl, rfl⟩⟩
  have S : ∃ e', d.procs p = some e' ∧ ((none : Option (MoulinMajority.Task G × Dig × ℕ)) = none ∧ (e.rid.isSome → e'.rid.isSome ∧ e'.age = e.age) ∨
      (∃ t rid, (none : Option (MoulinMajority.Task G × Dig × ℕ)) = some (t, rid, e.age)) ∧ e'.rid.isSome ∧ e'.age = e.age + 1) := ⟨e, hp, .inl ⟨rfl, fun h => ⟨h, rfl⟩⟩⟩
  unfold feeds at h
  dsimp only at h
  split at h
  · obtain ⟨⟨r, s⟩, h⟩ := after_some h; dsimp only at h; split at h <;> cases h <;> first | exact K _ _ id | exact K _ _ fun _ => rfl
  · obtain ⟨_, h⟩ := after_some h; cases h; exact K _ _ id
  · obtain ⟨_, h⟩ := after_some h; cases h; exact K _ _ id
  · split at h
    · split at h
      · obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> first | exact K _ _ id | exact ⟨_, update_self .., .inl ⟨rfl, fun h => ⟨h, rfl⟩⟩⟩
      · cases h; exact S
    · cases h; exact S
  · rename_i b phases k y _
    cases c : (phases k).join with
    | none => rw [c] at h; cases h; exact S
    | some s => rw [c] at h; dsimp only [Option.elim] at h; obtain ⟨_, h⟩ := after_some h; split at h <;> cases h <;> exact K _ _ id
  · cases h; exact S
theorem ages_none {D : Form G V} (w : Log (layered D)) i run x u j rid : ages (w.add (.step i run x (u, none) [])) j rid = ages w j rid := by simp [ages, Log.add]
theorem ages_some {D : Form G V} (w : Log (layered D)) i run x u t r n j rid : ages (w.add (.step i run x (u, some (t, r, n)) [])) j rid = if i = j ∧ r = rid then n :: ages w j rid else ages w j rid := by
  by_cases c : i = j ∧ r = rid
  · rw [if_pos c]; simp [ages, Log.add, c]
  · rw [if_neg c]; simp only [ages, Log.add, List.filterMap_cons, if_neg c]
theorem line_move {N : Setting G V} {X : Tables} (w : World N) x (ok : atZero x) (h : Line w) : Line (World.move X x w).2 := by
  rcases x with z | g | ⟨i, run, x⟩
  · exact h
  · exact h
  simp only [World.move]; split
  swap; · exact h
  split
  swap; · exact h
  rename_i z hz
  have key : (z.1.2 = none ∧ ∀ e, (w.bench i).procs 0 = some e → e.rid.isSome → ∃ e', z.2.procs 0 = some e' ∧ e'.rid.isSome ∧ e'.age = e.age) ∨
      ∃ e e' t r, (w.bench i).procs 0 = some e ∧ z.1.2 = some (t, r, e.age) ∧ z.2.procs 0 = some e' ∧ e'.rid.isSome ∧ e'.age = e.age + 1 := by
    rcases x with k | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
    · cases k <;> (cases hz; exact .inl ⟨rfl, fun e a b => ⟨e, a, b, rfl⟩⟩)
    · cases (ok : p = 0)
      refine .inl ⟨opens_none N X i _ _ 0 task period seed z hz, fun e a b => ?_⟩
      rcases opens_cases N X i _ _ 0 task period seed z hz with same | ⟨hp, -⟩
      · exact ⟨e, same ▸ a, b, rfl⟩
      · rw [hp] at a; cases a
    · exact ok.elim
    · cases (ok : p = 0)
      simp only [step] at hz
      cases q : (w.bench i).procs 0 with
      | none => rw [q] at hz; cases hz; exact .inl ⟨rfl, fun e a => (by cases a)⟩
      | some e =>
        rw [q] at hz
        obtain ⟨e', a, ⟨b, c⟩ | ⟨⟨t, r, b⟩, c, d⟩⟩ := feeds_shape N X _ _ 0 e y z q hz
        · exact .inl ⟨b, fun e₂ a₂ k => by cases a₂; exact ⟨e', a, c k⟩⟩
        · exact .inr ⟨e, e', t, r, rfl, b, a, c, d⟩
  intro j rid
  obtain ⟨⟨u, m⟩, d⟩ := z
  have old := h j rid
  by_cases ji : j = i
  · subst ji
    simp only [update_self]
    rcases key with ⟨rfl, k⟩ | ⟨e, e', t, r, a, rfl, b, c, g⟩
    · rw [ages_none]; exact ⟨old.1, fun n hn => let ⟨e, a, b, c⟩ := old.2 n hn; let ⟨e', a', b', c'⟩ := k e a b; ⟨e', a', b', c' ▸ c⟩⟩
    · have lt (n) (hn : n ∈ ages w.log j rid) : n < e.age := by obtain ⟨e₂, a₂, -, c₂⟩ := old.2 n hn; rw [a] at a₂; cases a₂; exact c₂
      rw [ages_some]; split
      · refine ⟨List.nodup_cons.2 ⟨fun hn => lt_irrefl _ (lt _ hn), old.1⟩, fun n hn => ⟨e', b, c, ?_⟩⟩
        rcases List.mem_cons.1 hn with rfl | hn
        · omega
        · have := lt n hn; omega
      · exact ⟨old.1, fun n hn => ⟨e', b, c, by have := lt n hn; omega⟩⟩
  · simp only [update_of_ne ji]
    rcases m with _ | ⟨t, r, n⟩
    · rw [ages_none]; exact old
    · rw [ages_some, if_neg fun q => ji q.1.symm]; exact old
theorem marking' {N : Setting G V} {X : Tables} {w : World N} (b : Bare w.log) (x : Call G V) (h : ¬ Bare (World.move X x w).2.log) : ∃ i run p y e z m, x = .step i run (.inr (.feed p y)) ∧
    (∀ q, Short (G := G) (V := V) (.inr (.feed q y))) ∧ ¬ w.log.Corrupt i ∧ (w.bench i).procs p = some e ∧ feeds N X (w.store i) (w.bench i) p e y = some z ∧ z.1.2 = some m := by
  rcases x with z | f | ⟨i, run, x⟩
  · exact (h b).elim
  · exact (h b).elim
  simp only [World.move] at h
  split at h
  swap; · exact (h b).elim
  rename_i c
  split at h
  swap; · exact (h b).elim
  rename_i z hz
  have marked : ∃ m, z.1.2 = some m := by
    rcases e : z.1.2 with _ | m
    · exact (h (by rw [show z.1 = (z.1.1, none) from Prod.ext rfl e]; exact bare_add b i run _ _)).elim
    · exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := marked
  rcases x with k | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases k <;> (cases hz; cases hm)
  · rw [opens_none N X i _ _ p task period seed z hz] at hm; cases hm
  · cases hz; cases hm
  · simp only [step] at hz
    cases q : (w.bench i).procs p with
    | none => rw [q] at hz; cases hz; cases hm
    | some e => rw [q] at hz; exact ⟨i, run, p, y, e, z, m, rfl, fun _ => by have := c.1; cases y <;> exact this, c.2.1, q, hz, hm⟩
theorem quiet_of_bare {N : Setting G V} {X : Tables} {w : World N} (x : Call G V) (b : Bare (World.move X x w).2.log) : quiet x (World.move X x w).1 := by
  rcases x with z | f | ⟨i, run, c | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, m | _ | _ | _ | _⟩⟩
  all_goals first | exact trivial | skip
  intro u k h'
  simp only [World.move] at h' b
  split at h'
  swap; · cases h'
  rename_i c
  rw [if_pos c] at b
  split at h'
  swap; · cases h'
  rename_i z hz
  rw [hz] at b
  have ez : z.1 = (.octets u, k) := Option.some.inj h'
  simp only [step] at hz
  cases q : (w.bench i).procs p with
  | none => rw [q] at hz; cases hz; cases ez
  | some e =>
    rw [q] at hz
    obtain ⟨rid, mark⟩ := octets_marked N X _ _ p e m u z hz (congrArg Prod.fst ez)
    exact b i run (.inr (.copy 0 0)) z.1.1 _ [] (by rw [← mark]; exact .head _)
/-- A marked step in the record that a new process can repeat. -/
def Again {N : Setting G V} (X : Tables) (st : Party G → Store G) (w : World N) : Prop := ∃ i run task period seed u e s y a m, task.length < 2 ^ 60 ∧ (∀ q, Short (G := G) (V := V) (.inr (.feed q y))) ∧
  (∀ (d' : Bench G V) p', d'.procs p' = none → opens N X i (st i) d' p' task period seed = some (u, { d' with procs := update d'.procs p' (some e) })) ∧ e.stands = .batch s ∧
  (∃ d p, (feeds N X (st i) d p e y).map (·.1) = some (a, some m)) ∧ .step i run (.inr (.copy 0 0)) (a, some m) [] ∈ w.log.events
theorem again_move {N : Setting G V} {X : Tables} {st} (w : World N) x (h : Again X st w) : Again X st (World.move X x w).2 := by
  obtain ⟨i, run, task, period, seed, u, e, s, y, a, m, b, c, d, f, g, k⟩ := h
  refine ⟨i, run, task, period, seed, u, e, s, y, a, m, b, c, d, f, g, ?_⟩
  rcases x with z | g | ⟨i, run, x⟩
  · exact k
  · exact k
  simp only [World.move]; split
  · split
    · exact .tail _ k
    · exact k
  · exact k
theorem ends_again {N : Setting G V} {X : Tables} {st} {Φ : α → Prop} (p : Prog (Call G V) Call.Reply α) : Ends quiet Φ p → ∀ w : World N, Bare w.log → Fresh X w → w.store = st →
    ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Φ z.1 ∨ Again X st z.2 := by
  induction p with
  | ret a => intro h w _ _ _ z m; cases (PMF.mem_support_pure_iff ..).1 m; exact .inl h
  | draw q k ih => intro h w a b c z m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y (h y) w a b c z m
  | ask x k ih =>
    intro h w a b c z m; obtain ⟨y, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb
    by_cases bb : Bare (World.move X x w).2.log
    · exact ih _ (h _ (quiet_of_bare x bb)) _ bb (fresh_move b x bb) ((move_keeps X w x).1.trans c) z m
    refine .inr (law_inv (Again X st) again_move _ _ ?_ z m)
    obtain ⟨i, run, p, y, e, v, mk, rfl, short, honest, hp, hz, mark⟩ := marking' a x bb
    rcases b i p e hp with dr | ⟨⟨s, hs⟩, task, period, seed, u, len, op⟩
    · rw [feeds_dropped N X _ _ p e y v dr hz] at mark; cases mark
    subst c
    refine ⟨i, run, task, period, seed, u, e, s, y, v.1.1, mk, len, short, op, hs, ⟨_, p, by rw [hz, ← mark]; rfl⟩, ?_⟩
    have : step N X i (w.store i) (w.bench i) (.inr (.feed p y)) = some v := by simp only [step, hp, Option.elim]; exact hz
    simp only [World.move]; rw [if_pos ⟨short p, honest, by simp⟩, this]
    simp only [Log.add, ← mark]; exact .head _

theorem signedFork : SignedFork := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, y, my, e, me, -, words, said, -, -, -, sg⟩ := Witness.signs wide
  have line : Line e.2 := law_only Line line_move _ (calls_zero key task B W r) _ (fun j rid => by simp [ages]) e me
  refine ⟨N, X, key, task, B, W, r, hN, hK, y, my, e, me, fun n hn j => ⟨_, said n hn j⟩, sg,
    fun _ _ _ _ _ rid _ _ _ => Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => not_not.2 (line j rid).1)), ?_⟩
  have c0 : (Tri.corrupt.toList.map .corrupt : List (Event (layered N.form))) = [] := by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  rw [← c0] at me
  have reach : Reach X (first N y) e.2 := law_inv (Reach X (first N y)) (fun w x h => h.next x) _ _ ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩ e me
  obtain ⟨u₀, h₀⟩ := words 0 (by norm_num) ⟨0, by decide⟩
  obtain ⟨i, run, tk, period, seed, u, s, x, a, o, ⟨t, rid, n⟩, len, short, op, hs, ⟨d, p, fd⟩, mem⟩ :=
    (ends_again (st := (first N y).store) _ (calls_quiet key task B W r) (first N y) (fun i run x u m notes h => by simp at h) (fun i p e h => (by cases h)) rfl e me).resolve_left fun q => q _ _ h₀
  obtain ⟨b, free⟩ := reach.few (fun _ => ⟨0, fun _ _ => rfl⟩) i
  have honest : ¬ e.2.log.Corrupt i := by rw [reach.keeps.2]; simp [Log.Corrupt, show Tri.corrupt = ∅ from rfl]
  rw [← reach.keeps.1] at op fd
  have o₁ := op _ b (free _ le_rfl)
  have un : u = (u.1, none) := Prod.ext rfl (opens_none N X i _ _ b tk period seed _ o₁)
  have v := batch_mark N X (e.2.store i) { e.2.bench i with procs := update (e.2.bench i).procs b (some s) } d b p s a x hs
  rw [fd] at v
  obtain ⟨z, q, r'⟩ := Option.map_eq_some_iff.1 v
  have ok : t.Ok := Reach.ok (says_of onlinePart batch_holds) hN hK my reach _ _ _ _ _ _ _ _ mem
  refine ⟨i, b, tk, period, seed, a, ?_⟩
  have r2 := (reach.next (.step i 0 (.inr (.open b tk period seed)))).next (.step i 0 (.inr (.feed b a)))
  have L : (World.move X (.step i 0 (.inr (.feed b a))) (World.move X (.step i 0 (.inr (.open b tk period seed))) e.2).2).2.log =
      (e.2.log.add (.step i 0 (.inr (.copy 0 0)) (u.1, none) [])).add (.step i 0 (.inr (.copy 0 0)) (o, some (t, rid, n)) []) := by
    generalize h₁ : (World.move X (.step i 0 (.inr (.open b tk period seed))) e.2).2 = w₁
    have e₁ : w₁ = { e.2 with log := e.2.log.add (.step i 0 (.inr (.copy 0 0)) u []), bench := update e.2.bench i { e.2.bench i with procs := update (e.2.bench i).procs b (some s) } } := by
      rw [← h₁]; simp only [World.move]; rw [if_pos ⟨len, honest, by simp⟩]; simp only [step]; rw [o₁]; rfl
    simp only [World.move]; rw [if_pos ⟨short b, by rw [e₁]; simpa [Log.Corrupt, Log.add] using honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed b a)) = some z := by rw [e₁]; simp only [step, update_self, Option.elim]; exact q
    rw [this, ← r', ← un, e₁]; rfl
  intro w
  have L' : w.log = _ := L
  refine ⟨Reach.whole (says_of onlinePart batch_holds) hN hK my r2, fun F => ?_, ?_⟩
  · rw [L'] at F
    have := F i 0 (.inr (.copy 0 0)) o t rid n [] (.head _)
    have nd := by_contra fun u => (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 this)) (tri_signers _ ok i)) u
    rw [ages_some, if_pos ⟨rfl, rfl⟩, ages_none] at nd
    exact (List.nodup_cons.1 nd).1 (List.mem_filterMap.2 ⟨_, mem, by simp⟩)
  · rw [L']
    intro j _ _ _ t' rid' _ _ _
    refine card_le_one.2 fun a ha b hb => ?_
    have sole (c : Party Tri) (hc : ¬ (ages ((e.2.log.add (.step i 0 (.inr (.copy 0 0)) (u.1, none) [])).add (.step i 0 (.inr (.copy 0 0)) (o, some (t, rid, n)) [])) c rid').Nodup) : c = i := by
      by_contra ne; apply hc
      rw [ages_some, if_neg fun q => ne q.1.symm, ages_none]; exact (line c rid').1
    exact (sole a (mem_filter.1 ha).2).trans (sole b (mem_filter.1 hb).2).symm
end Fork
end Refine.MoulinSealedBound
