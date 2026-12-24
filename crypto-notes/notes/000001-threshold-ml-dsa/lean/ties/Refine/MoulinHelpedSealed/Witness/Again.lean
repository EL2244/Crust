import Refine.MoulinHelpedSealed.Witness.Forks
import Refine.MoulinHelpedSealed.Proof.Forks
/-! # A marked step that a new process can repeat -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Fork
/-- Some program of the attacker leads from w₀ to w. -/
def Reach {N : Setting G V} (X : Tables) (w₀ w : World N) : Prop := ∃ p : Prog (Call G V) Call.Reply Unit, ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p w₀).support
theorem Reach.next {N : Setting G V} {X : Tables} {w₀ w : World N} (h : Reach X w₀ w) (x) : Reach X w₀ (World.move X x w).2 := by
  obtain ⟨p, h⟩ := h
  refine ⟨p >>= fun _ => .ask x fun _ => .ret (), ?_⟩
  induction p generalizing w₀ with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, mb, ih b m⟩
  | ask y k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, mb, ih _ m⟩
/-- A step changes at most one process. -/
theorem step_one (N : Setting G V) (X : Tables) i store (d : Bench G V) x z (h : step N X i store d x = some z) : ∃ q, ∀ p ≠ q, z.2.procs p = d.procs p := by
  rcases x with c | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases c <;> (cases h; exact ⟨0, fun _ _ => rfl⟩)
  · refine ⟨p, fun q ne => ?_⟩
    unfold step opens at h; dsimp only at h
    split at h
    · obtain ⟨a, h⟩ := after_some h; split at h
      · cases h
      · obtain ⟨b, h⟩ := after_some h; obtain ⟨c, h⟩ := after_some h
        split at h
        · split at h
          · cases h
          · obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact update_of_ne ne ..
        · cases h; rfl
    · cases h; rfl
  · refine ⟨p', fun q ne => ?_⟩
    cases h; dsimp only; split
    · exact update_of_ne ne ..
    · rfl
  · refine ⟨p, fun q ne => ?_⟩
    simp only [step] at h
    cases c : d.procs p with
    | none => rw [c] at h; cases h; rfl
    | some e => rw [c] at h; exact (others_stay N X i store d p q ne e y h).2
def Few {N : Setting G V} (w : World N) : Prop := ∀ i, ∃ b, ∀ p ≥ b, (w.bench i).procs p = none
theorem few_move {N : Setting G V} (X : Tables) (w : World N) (h : Few w) (x) : Few (World.move X x w).2 := by
  rcases x with z | f | ⟨i, run, x⟩
  · exact h
  · exact h
  · simp only [World.move]; split
    · split
      · rename_i y e; obtain ⟨q, u⟩ := step_one N X i _ _ x y e
        intro j; obtain ⟨b, v⟩ := h j
        by_cases c : j = i
        · subst c; exact ⟨max b (q + 1), fun p m => by simp only [update_self]; rw [u p (by omega)]; exact v p (by omega)⟩
        · exact ⟨b, by simpa only [update_of_ne c] using v⟩
      · exact h
    · exact h
theorem Reach.few {N : Setting G V} {X : Tables} {w₀ w : World N} (h : Reach X w₀ w) (f : Few w₀) : Few w := by
  obtain ⟨p, h⟩ := h
  induction p generalizing w₀ with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 h; exact f
  | draw q k ih => obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b f m
  | ask y k ih => obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 h; cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ (few_move X _ f y) m
theorem Reach.whole (same_words : Says) {N : Setting G V} {X : Tables} (hN : Suits N) (hK : Refine.Helped.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) {w : World N}
    (h : Reach X ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w) : w.broke = false := by
  obtain ⟨p, mw⟩ := h
  have same := same_words G V Unit N X (fun x => x.law.support_nonempty.some) (fun _ => p) hN hK y my
  obtain ⟨z, mz, ez⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨((), w), mw, rfl⟩ :)
  exact (congrArg (·.2.2) ez).symm
def Bare {D : Form G V} (j : Party G) (w : Log (layered D)) : Prop := ∀ run x u m notes, .step j run x (u, some m) notes ∉ w.events
theorem opens_none (N : Setting G V) (X : Tables) i store (d : Bench G V) p task period seed z (h : opens N X i store d p task period seed = some z) : z.1.2 = none := by
  unfold opens at h; dsimp only at h
  split at h
  · obtain ⟨a, h⟩ := after_some h; split at h
    · cases h
    · obtain ⟨b, h⟩ := after_some h; obtain ⟨c, h⟩ := after_some h
      split at h
      · split at h
        · cases h
        · obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; rfl
      · cases h; rfl
  · cases h; rfl
theorem bare_add {D : Form G V} {w : Log (layered D)} {j} (h : Bare j w) i run x u m (e : m = none ∨ i ≠ j) : Bare j (w.add (.step i run x (u, m) [])) := by
  intro r y v k n hm
  simp only [Log.add, List.mem_cons] at hm
  rcases hm with hm | hm
  · cases hm; rcases e with e | e
    exacts [(nomatch e), e rfl]
  · exact h _ _ _ _ _ hm
def Fresh {N : Setting G V} (X : Tables) (i : Party G) (w : World N) : Prop := ∀ p e, (w.bench i).procs p = some e → e.stands = .dropped ∨
  (∃ s, e.stands = .batch s) ∧ ∃ task period seed u, task.length < 2 ^ 60 ∧ ∀ (d' : Bench G V) p', d'.procs p' = none →
    opens N X i (w.store i) d' p' task period seed = some (u, { d' with procs := update d'.procs p' (some e) })
theorem opens_cases (N : Setting G V) (X : Tables) i store (d : Bench G V) p task period seed z (h : opens N X i store d p task period seed = some z) :
    z.2 = d ∨ d.procs p = none ∧ ∃ e s, z.2.procs p = some e ∧ e.stands = .batch s := by
  unfold opens at h; dsimp only at h
  split at h
  · rename_i hp _
    obtain ⟨a, h⟩ := after_some h; split at h
    · cases h
    · obtain ⟨b, h⟩ := after_some h; obtain ⟨c, h⟩ := after_some h
      split at h
      · split at h
        · cases h
        · obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact .inr ⟨hp, _, _, update_self .., rfl⟩
      · cases h; exact .inl rfl
  · cases h; exact .inl rfl
theorem feeds_unmarked (N : Setting G V) (X : Tables) i store (d : Bench G V) p (e : Seat G) y z (he : e.stands = .dropped ∨ ∃ s, e.stands = .batch s)
    (h : feeds N X i store d p e y = some z) (m : z.1.2 = none) : z.2 = d ∨ ∃ e' : Seat G, e'.stands = .dropped ∧ z.2.procs = update d.procs p (some e') := by
  unfold feeds at h; dsimp only at h
  split at h
  · obtain ⟨⟨r, s⟩, h⟩ := after_some h; dsimp only at h
    split at h <;> cases h
    · simp at m
    · simp at m
    · exact .inr ⟨_, rfl, rfl⟩
  · obtain ⟨_, h⟩ := after_some h; cases h; exact .inr ⟨_, rfl, rfl⟩
  · obtain ⟨_, h⟩ := after_some h; cases h; exact .inr ⟨_, rfl, rfl⟩
  · exfalso; rcases he with he | ⟨s, he⟩ <;> simp_all
  · exfalso; rcases he with he | ⟨s, he⟩ <;> simp_all
  · cases h; exact .inl rfl
theorem feeds_dropped (N : Setting G V) (X : Tables) i store (d : Bench G V) p (e : Seat G) y z (he : e.stands = .dropped)
    (h : feeds N X i store d p e y = some z) : z.1.2 = none := by
  unfold feeds at h; dsimp only at h
  rw [he] at h; cases h; rfl
theorem fresh_move {N : Setting G V} {X : Tables} {w : World N} {j} (f : Fresh X j w) (x : Call G V) (b : Bare j (World.move X x w).2.log) : Fresh X j (World.move X x w).2 := by
  rcases x with z | g | ⟨i, run, x⟩
  · exact f
  · exact f
  simp only [World.move] at b ⊢
  split
  swap; · exact f
  rename_i c
  rw [if_pos c] at b
  split
  swap; · exact f
  rename_i z hz
  rw [hz] at b
  intro q e he
  by_cases ji : j = i
  swap; · exact f q e (by simpa only [update_of_ne ji] using he)
  subst ji
  have un : z.1.2 = none := by
    rcases q : z.1.2 with _ | m
    · rfl
    · exact (b run (x.map id fun _ => .copy 0 0) z.1.1 m [] (by rw [← q]; exact .head _)).elim
  simp only [update_self] at he
  show _ ∨ _ ∧ ∃ task period seed u, _ ∧ ∀ (d' : Bench G V) p', _ → opens N X j (w.store j) d' p' task period seed = _
  rcases x with k | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases k <;> (cases hz; exact f q e he)
  · rcases opens_cases N X j _ _ p task period seed z hz with same | ⟨hp, e', s, he', st⟩
    · rw [same] at he; exact f q e he
    · have A := fun (d' : Bench G V) p' hp' => open_any N X j (w.store j) (w.bench j) z.2 d' p p' task period seed z.1 e' hp hp' hz he'
      by_cases qp : q = p
      · subst qp; cases he.symm.trans he'
        exact .inr ⟨⟨s, st⟩, task, period, seed, z.1, c.1, fun d' p' hp' => (A d' p' hp').1⟩
      · rw [(A _ p hp).2.1] at he; exact f q e ((update_of_ne qp ..).symm.trans he)
  · cases hz; dsimp only at he; split at he
    · by_cases qp : q = p'
      · subst qp; exact f p e (by simpa using he)
      · exact f q e ((update_of_ne qp ..).symm.trans he)
    · exact f q e he
  · simp only [step] at hz
    cases k : (w.bench j).procs p with
    | none => rw [k] at hz; cases hz; exact f q e he
    | some s =>
      rw [k] at hz
      rcases feeds_unmarked N X j _ _ p s y z ((f p s k).imp id (·.1)) hz un with same | ⟨e', st, up⟩
      · rw [same] at he; exact f q e he
      · rw [up] at he
        by_cases qp : q = p
        · subst qp; rw [update_self] at he; cases he; exact .inl st
        · exact f q e ((update_of_ne qp ..).symm.trans he)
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
theorem batch_mark (N : Setting G V) (X : Tables) i store (d d' : Bench G V) p p' (e : Seat G) y s (h : e.stands = .batch s) :
    (feeds N X i store d p e y).map (·.1) = (feeds N X i store d' p' e y).map (·.1) := by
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
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d) ∧ d.procs p = some e ∧ feeds N X i (w.store i) d p e y = some z ∧
    z.1.2 = some (t, rid, n) ∧ ¬ w.log.Corrupt i ∧ i ∈ t.signers \ G.corrupt ∧ task.length < 2 ^ 60 ∧
    Short (G := G) (V := Unit) (.inr (.feed p y)) ∧ Short (G := G) (V := Unit) (.inr (.feed p' y))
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
    (ho : opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁)) (he : d₁.procs p = some e) (hz : feeds N X i (w.store i) d₁ p e y = some z)
    (honest : ¬ w.log.Corrupt i)
    (o : Short (G := G) (V := V) (.inr (.open p task period seed))) (o' : Short (G := G) (V := V) (.inr (.open p' task period seed)))
    (s : Short (G := G) (V := V) (.inr (.feed p y))) (s' : Short (G := G) (V := V) (.inr (.feed p' y))) :
    let w₁ := (World.move X (.step i run (.inr (.open p task period seed))) w).2
    let w₂ := (World.move X (.step i run (.inr (.feed p y))) w₁).2
    let w₃ := (World.move X (.step i run (.inr (.open p' task period seed))) w₂).2
    let w₄ := (World.move X (.step i run (.inr (.feed p' y))) w₃).2
    w₄.log = (((w.log.add (.step i run (.inr (.copy 0 0)) u [])).add (.step i run (.inr (.copy 0 0)) z.1 [])).add (.step i run (.inr (.copy 0 0)) u [])).add (.step i run (.inr (.copy 0 0)) z.1 []) := by
  have st := others_stay N X i (w.store i) d₁ p p' ne e y hz
  obtain ⟨-, ed, un⟩ := open_any N X i (w.store i) (w.bench i) d₁ (w.bench i) p p task period seed u e hp hp ho he
  have free : z.2.procs p' = none := by rw [st.2, ed]; exact (update_of_ne ne ..).trans hp'
  obtain ⟨o₃, -, -⟩ := open_any N X i (w.store i) (w.bench i) d₁ z.2 p p' task period seed u e hp free ho he
  let d₃ : Bench G V := { z.2 with procs := update z.2.procs p' (some e) }
  have v := same_mark N X i (w.store i) d₃ d₁ st.1 p' p e y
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
theorem lone_at (words : Says) {N : Setting G Unit} {X : Tables} (hN : Suits N) (hK : Refine.Helped.Sized X.K) {y} (my : y ∈ (fixed (table X) (onBytes N).setup).support) (c : At N X (first N y)) :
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
  exact ⟨_, r4, Reach.whole words hN hK my r4,
    (replays G Unit N X i p p' ne).2 _ 0 task period seed u d e y' z t rid n hp hp' ho he hz mark honest si len s s',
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

theorem marking' {N : Setting G V} {X : Tables} {w : World N} {i} (b : Bare i w.log) (x : Call G V) (h : ¬ Bare i (World.move X x w).2.log) : ∃ run p y e z m, x = .step i run (.inr (.feed p y)) ∧
    (∀ q, Short (G := G) (V := V) (.inr (.feed q y))) ∧ ¬ w.log.Corrupt i ∧ (w.bench i).procs p = some e ∧ feeds N X i (w.store i) (w.bench i) p e y = some z ∧ z.1.2 = some m := by
  rcases x with z | f | ⟨j, run, x⟩
  · exact (h b).elim
  · exact (h b).elim
  simp only [World.move] at h
  split at h
  swap; · exact (h b).elim
  rename_i c
  split at h
  swap; · exact (h b).elim
  rename_i z hz
  obtain rfl : j = i := by_contra fun ne => h (bare_add b j run _ z.1.1 z.1.2 (.inr ne))
  have marked : ∃ m, z.1.2 = some m := by
    rcases e : z.1.2 with _ | m
    · exact (h (bare_add b j run _ z.1.1 z.1.2 (.inl e))).elim
    · exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := marked
  rcases x with k | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases k <;> (cases hz; cases hm)
  · rw [opens_none N X j _ _ p task period seed z hz] at hm; cases hm
  · cases hz; cases hm
  · simp only [step] at hz
    cases q : (w.bench j).procs p with
    | none => rw [q] at hz; cases hz; cases hm
    | some e => rw [q] at hz; exact ⟨run, p, y, e, z, m, rfl, fun _ => by have := c.1; cases y <;> exact this, c.2.1, q, hz, hm⟩
/-- A marked step in the record that a new process can repeat. -/
def Again {N : Setting G V} (X : Tables) (st : Party G → Store G) (i : Party G) (w : World N) : Prop := ∃ run task period seed u e s y a m, task.length < 2 ^ 60 ∧ (∀ q, Short (G := G) (V := V) (.inr (.feed q y))) ∧
  (∀ (d' : Bench G V) p', d'.procs p' = none → opens N X i (st i) d' p' task period seed = some (u, { d' with procs := update d'.procs p' (some e) })) ∧ e.stands = .batch s ∧
  (∃ d p, (feeds N X i (st i) d p e y).map (·.1) = some (a, some m)) ∧ .step i run (.inr (.copy 0 0)) (a, some m) [] ∈ w.log.events
theorem again_move {N : Setting G V} {X : Tables} {st i} (w : World N) x (h : Again X st i w) : Again X st i (World.move X x w).2 := by
  obtain ⟨run, task, period, seed, u, e, s, y, a, m, b, c, d, f, g, k⟩ := h
  refine ⟨run, task, period, seed, u, e, s, y, a, m, b, c, d, f, g, ?_⟩
  rcases x with z | g | ⟨i, run, x⟩
  · exact k
  · exact k
  simp only [World.move]; split
  · split
    · exact .tail _ k
    · exact k
  · exact k
theorem ends_again {N : Setting G V} {X : Tables} {st i} (p : Prog (Call G V) Call.Reply α) : ∀ w : World N, Bare i w.log → Fresh X i w → w.store = st →
    ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Bare i z.2.log ∨ Again X st i z.2 := by
  induction p with
  | ret a => intro w h _ _ z m; cases (PMF.mem_support_pure_iff ..).1 m; exact .inl h
  | draw q k ih => intro w a b c z m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y w a b c z m
  | ask x k ih =>
    intro w a b c z m; obtain ⟨y, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb
    by_cases bb : Bare i (World.move X x w).2.log
    · exact ih _ _ bb (fresh_move b x bb) ((move_keeps X w x).1.trans c) z m
    refine .inr (law_inv (Again X st i) again_move _ _ ?_ z m)
    obtain ⟨run, p, y, e, v, mk, rfl, short, honest, hp, hz, mark⟩ := marking' a x bb
    rcases b p e hp with dr | ⟨⟨s, hs⟩, task, period, seed, u, len, op⟩
    · rw [feeds_dropped N X i _ _ p e y v dr hz] at mark; cases mark
    subst c
    refine ⟨run, task, period, seed, u, e, s, y, v.1.1, mk, len, short, op, hs, ⟨_, p, by rw [hz, ← mark]; rfl⟩, ?_⟩
    have : step N X i (w.store i) (w.bench i) (.inr (.feed p y)) = some v := by simp only [step, hp, Option.elim]; exact hz
    simp only [World.move]; rw [if_pos ⟨short p, honest, by simp⟩, this]
    simp only [Log.add, ← mark]; exact .head _
/-- A marked step of an honest signer can be taken from the first world on. -/
theorem at_first {N : Setting G Unit} {X : Tables} {y i} {w : World N} (h : Again X (first N y).store i w) (honest : i ∉ G.corrupt)
    (si : ∀ run x u t rid n l, .step i run x (u, some (t, rid, n)) l ∈ w.log.events → i ∈ t.signers) : At N X (first N y) := by
  obtain ⟨run, tk, period, seed, u, s, x, a, o, ⟨t, rid, n⟩, len, short, op, hs, ⟨d, p, fd⟩, mem⟩ := h
  have v := batch_mark N X i ((first N y).store i) { (first N y).bench i with procs := update ((first N y).bench i).procs 0 (some s) } d 0 p s a x hs
  rw [fd] at v
  obtain ⟨z, q, r'⟩ := Option.map_eq_some_iff.1 v
  exact ⟨i, 0, 1, tk, period, seed, u, _, s, a, z, t, rid, n, by omega, rfl, rfl, op _ 0 rfl, by simp, q, by rw [r'], by simpa [Log.Corrupt] using honest,
    mem_sdiff.2 ⟨si _ _ _ _ _ _ _ mem, honest⟩, len, short _, short _⟩
end Fork
end Refine.MoulinHelpedSealed
