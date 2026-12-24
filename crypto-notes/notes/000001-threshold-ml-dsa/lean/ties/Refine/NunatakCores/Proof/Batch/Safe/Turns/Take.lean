import Refine.NunatakCores.Proof.Batch.Safe.Base
/-! # Replies keep the invariants -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {x x' : Party} {P : Plan} {me : ℕ} {m m' : Mem} {aes : Cipher} {k : keys.Keys}

/-- Each result of a meets Q. -/
def Sat {α : Type} (a : Halts α) (Q : α → Prop) : Prop := ∀ r, a = .ok r → Q r
section
variable {α β : Type} {Q R : α → Prop} {S : β → Prop}
theorem Sat.pure {a : α} (h : Q a) : Sat (pure a) Q := fun _ e => by cases e; exact h
theorem Sat.bind {a : Halts β} {f : β → Halts α} (h : ∀ r, a = .ok r → Sat (f r) Q) : Sat (a >>= f) Q := by
  intro b e
  cases a with
  | error c => cases e
  | ok r => exact h r rfl b e
theorem Sat.ite {c : Prop} {_ : Decidable c} {a b : Halts α} (h : c → Sat a Q) (h' : ¬ c → Sat b Q) : Sat (if c then a else b) Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem Sat.dry : Sat (.error .dry) Q := fun _ e => nomatch e
theorem also {a : Halts α} (h : Fine a Q) (s : Sat a R) : Fine a fun r => Q r ∧ R r := ⟨h.1, fun r e => ⟨h.2 r e, s r e⟩⟩
theorem ends_ok {a : Halts (Move α)} {f : Move α → Move α} {u : α} {y : Party} (e : (fun b => Party.ends (f b)) <$> a = .ok (.ok u, y)) :
    ∃ b, a = .ok b ∧ f b = (.ok u, y) := by
  obtain ⟨b, e1, e2⟩ := map_ok.1 e
  refine ⟨b, e1, ?_⟩
  unfold Party.ends at e2
  split at e2
  · exact e2
  · rename_i c h; rw [h] at e2; cases e2
end
/-- The public vectors stay, and no private vector is lost. -/
def Calm (m m' : Mem) : Prop := m'.publics = m.publics ∧ ∀ p, (m.handed p).There → (m'.handed p).There
theorem calm_foldl {α : Type} (f : Mem → α → Mem) (h : ∀ m d, Calm m (f m d)) (l : List α) (m : Mem) : Calm m (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact ⟨rfl, fun _ t => t⟩
  | cons d l ih => exact ⟨(ih (f m d)).1.trans (h m d).1, fun p t => (ih (f m d)).2 p ((h m d).2 p t)⟩
theorem calm_asDealer (f : Mem → seed_engine.program.Dealer → Mem) (h : ∀ m d, Calm m (f m d)) : Calm m (asDealer P me f m) :=
  calm_foldl f h _ _

theorem start_extra {s q held P out} (R : RunOk P) (e : Batch.start k s q held P = .ok (x, out)) :
    Extra x ∧ x.plan = P ∧ x.me = k.me.val ∧ x.stage = .Joined ∧ x.done = 0 := by
  unfold Batch.start at e
  split at e
  swap
  · cases e
  cases e
  have late {p : ℕ} {c : Prop} (hp : p < P.steps.val.length) (t : (Batch.step P p).round.val ≤ 0) : c := by
    have := (R.plain.steps p hp).2.2.2.1; omega
  refine ⟨⟨fun l hl => ?_, fun p hp t => late hp t, fun p hp _ _ _ t => late hp t, fun s => by rcases s with s | s <;> cases s⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
  exact List.pairwise_lt_range.filter _

theorem shows_publics (p : ℕ) (e : Vec × Vec) : (Party.shows P p e m).publics = put (Batch.step P p).voids e.2 m.publics ∨
    (Party.shows P p e m).publics = put (Batch.step P p).public e.1 (put (Batch.step P p).voids e.2 m.publics) := by
  unfold Party.shows
  dsimp only
  split_ifs <;> generalize (Batch.step P p).mask = a <;> generalize (Batch.step P p).out = o <;> cases a <;> cases o <;>
    first | exact .inl rfl | exact .inr rfl
theorem shows_handed (p : ℕ) (e : Vec × Vec) :
    (Party.shows P p e m).handed = if (Batch.step P p).public = none then Function.update m.handed p e.1 else m.handed := by
  unfold Party.shows
  dsimp only
  split_ifs <;> generalize (Batch.step P p).mask = a <;> generalize (Batch.step P p).out = o <;> cases a <;> cases o <;> rfl
/-- One place of a reply. -/
theorem shows_facts (hp : Plain P) {p v b e} (hp' : p < P.steps.val.length) (o : Party.opened (Batch.step P p) v b = some e) :
    (∀ u, (m.publics u).There → ((Party.shows P p e m).publics u).There) ∧ (∀ u ∈ (Batch.step P p).voids, ((Party.shows P p e m).publics u.val).There) ∧
      (∀ q, q ≠ p → (Party.shows P p e m).handed q = m.handed q) ∧
      ∀ t, (Batch.step P p).kind = .Loose t → t.val = v → ((Party.shows P p e m).handed p).There := by
  have S := hp.steps p hp'
  obtain ⟨e1, e2⟩ := opened_facts S o
  have one {u} (h : (put (Batch.step P p).voids e.2 m.publics u).There) : ((Party.shows P p e m).publics u).There := by
    rcases shows_publics (P := P) (m := m) p e with c | c <;> rw [c]
    · exact h
    · exact there_put (fun t => (e1 t).there) h
  refine ⟨fun u t => one (there_put (fun t => (e2 t).there) t), fun u hu => one ?_, fun q hq => ?_, fun t kt ht => ?_⟩
  · have hu' : (Batch.step P p).voids = some u := hu
    simpa [hu', put] using (e2 (by simp [hu'])).there
  · rw [shows_handed]; split
    · exact Function.update_of_ne hq ..
    · rfl
  · obtain ⟨hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := S
    rw [kt] at S
    rw [shows_handed, if_pos S.2.2.2.2.2, Function.update_self]
    unfold Party.opened at o
    rw [kt] at o
    dsimp only at o
    rw [if_neg fun c => c.2 (by unfold Gets; rw [kt]; exact ht)] at o
    obtain ⟨y, d, rfl⟩ := Option.map_eq_some_iff.1 o
    exact (shape_decode (hr.imp_right (·.imp (·.1) (·.1))) d).there
/-- The places l of a reply, each read once. -/
theorem shows_all (hp : Plain P) (l : List ℕ) (hl : ∀ p ∈ l, p < P.steps.val.length) (nd : l.Nodup) (v : ℕ) (E : ℕ → Option (Vec × Vec))
    (hE : ∀ i < l.length, ∃ b, E i = Party.opened (Batch.step P l[i]!) v b) (n : ℕ) (hn : n ≤ l.length) (ok : ∀ i < n, (E i).isSome) :
    let r := (List.range n).foldl (init := m) fun m i => Party.shows P l[i]! ((E i).getD default) m
    (∀ u, (m.publics u).There → (r.publics u).There) ∧ (∀ q, q ∉ l → r.handed q = m.handed q) ∧ ∀ i < n,
      (∀ u ∈ (Batch.step P l[i]!).voids, (r.publics u.val).There) ∧ ∀ t, (Batch.step P l[i]!).kind = .Loose t → t.val = v → (r.handed l[i]!).There := by
  induction n with
  | zero => exact ⟨fun _ h => h, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    have lt : n < l.length := hn
    obtain ⟨h1, h2, h3⟩ := ih lt.le fun i t => ok i (by omega)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ok n (by omega))
    obtain ⟨b, o⟩ := hE n lt
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, he, Option.getD_some]
    generalize List.foldl _ m (List.range n) = r at *
    obtain ⟨g1, g2, g3, g4⟩ := shows_facts (m := r) hp (hl _ (bang_mem lt)) (o ▸ he)
    refine ⟨fun u t => g1 u (h1 u t), fun q hq => (g3 q fun c => hq (c ▸ bang_mem lt)).trans (h2 q hq), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · refine ⟨fun u hu => g1 _ ((h3 i c).1 u hu), fun t kt ht => ?_⟩
      rw [g3 _ fun e => by
        rw [bang (c.trans lt), bang lt] at e
        have := (List.Nodup.getElem_inj_iff nd).1 e; omega]
      exact (h3 i c).2 t kt ht
    · exact ⟨g2, g4⟩

/-- A reply that is taken follows Join or a round. -/
theorem take_extra (W : Words64) (G : Good x) (E : Extra x) {reply} (e : x.take aes k reply = .ok (.ok (), x')) :
    Extra x' ∧ x'.plan = x.plan ∧ x'.me = x.me ∧ x'.stage = .Ready ∧ (∀ u, (x.mem.publics u).There → (x'.mem.publics u).There) ∧
      (x.stage = .Joined ∧ x'.done = 0 ∨ x.stage = .Sent ∧ x'.done = x.done + 1) := by
  obtain ⟨⟨a, y⟩, e1, e2⟩ := ends_ok (f := fun a => (a.1, { a.2 with stage := .Ready })) e
  cases e2
  have hp := G.1.1.plain
  have no {c : Prop} (s : seed_engine.run.Stage.Ready = .Verdict ∨ seed_engine.run.Stage.Ready = .Passed) : c := by rcases s with s | s <;> cases s
  split at e1
  · rename_i c
    have d : x.done = 0 := by have := G.2; rw [c.2] at this; exact this.1
    have late {p : ℕ} {c : Prop} (t : p < x.plan.steps.val.length) (r : (Batch.step x.plan p).round.val ≤ x.done) : c := by
      have := (hp.steps p t).2.2.2.1; omega
    have : Sat (x.joined aes k reply) fun b => b.1 = .ok () → ∃ m o, b.2 = { x with mem := m, link := o } ∧ m.publics = x.mem.publics := by
      unfold Party.joined
      refine .ite (fun _ => .pure (by simp)) fun _ => .ite (fun _ => .pure (by simp)) fun _ =>
        .ite (fun _ => .bind fun _ _ => .pure fun _ => ⟨_, _, rfl, ?_⟩) fun _ => .pure fun _ => ⟨_, x.link, rfl, rfl⟩
      exact (calm_asDealer enterN fun m d => by unfold enterN; exact calm_foldl _ (fun _ _ => by exact ⟨rfl, fun _ t => t⟩) _ _).1
    obtain ⟨m, o, rfl, h⟩ := this _ e1 rfl
    exact ⟨⟨E.sorted, fun p t r => late t r, fun p t _ _ _ r => late t r, no⟩, rfl, rfl, rfl, fun u t => h ▸ t, .inl ⟨c.2, d⟩⟩
  split at e1
  swap
  · cases e1
  rename_i c
  have d : x.done < rounds x.plan := by have := G.2; rw [c.2] at this; exact this.1
  unfold Party.takenTagged at e1
  split at e1
  · cases e1
  clear e
  rename_i reply _
  have : Sat (x.taken reply) fun b => b.1 = .ok () → (∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome) ∧
      b.2.plan = x.plan ∧ b.2.me = x.me ∧ b.2.waiting = x.waiting ∧ b.2.mem = x.afterReply reply ∧ b.2.done = x.done + 1 := by
    unfold Party.taken
    exact .ite (fun _ => .pure (by simp)) fun _ => .ite (fun _ => .pure (by simp)) fun n => .bind fun _ _ => .bind fun _ _ => .pure fun _ =>
      ⟨fun i hi => Option.isSome_iff_ne_none.2 fun c => n ⟨i, hi, c⟩, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ok, h1, h2, h3, h4, h5⟩ := this _ e1 rfl
  dsimp only at h1 h2 h3 h4 h5
  have mem {p : ℕ} := hp.mem_places (r := x.done + 1) (by omega) d (p := p)
  obtain ⟨r1, r2, r3⟩ := shows_all (m := x.mem) hp (places x.plan (x.done + 1)) (fun p h => (mem.1 h).1)
    ((hp.places_sorted (by omega) d).imp Nat.ne_of_lt) x.me (x.openedAt reply) (fun i _ => ⟨_, rfl⟩) _ le_rfl ok
  have e : x.afterReply reply = (List.range (places x.plan (x.done + 1)).length).foldl (init := x.mem) fun m i =>
      Party.shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default) m := by
    rw [Party.afterReply, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
  rw [← e, ← h4] at r1 r2 r3
  have now {p : ℕ} (t : p < x.plan.steps.val.length) (r : (Batch.step x.plan p).round.val = x.done + 1) :
      ∃ i < (places x.plan (x.done + 1)).length, (places x.plan (x.done + 1))[i]! = p := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem.2 ⟨t, r⟩)
    exact ⟨i, hi, (bang hi).trans e⟩
  refine ⟨⟨h3 ▸ E.sorted, fun p t r u hu => ?_, fun p t j kj hj r => ?_, no⟩, h1, h2, rfl, r1, .inr ⟨c.2, h5⟩⟩
  · dsimp only at t r hu ⊢
    rw [h1] at t r hu
    by_cases s : (Batch.step x.plan p).round.val = x.done + 1
    · obtain ⟨i, hi, rfl⟩ := now t s
      exact (r3 i hi).1 u hu
    · exact r1 _ (E.voids p t (by omega) u hu)
  · dsimp only at t r kj hj ⊢
    rw [h1] at t r kj
    by_cases s : (Batch.step x.plan p).round.val = x.done + 1
    · obtain ⟨i, hi, rfl⟩ := now t s
      exact (r3 i hi).2 j kj (hj.trans h2)
    · rw [r2 p fun c => s (mem.1 c).2]
      exact E.loose p t j kj (hj.trans h2) (by omega)

theorem finish_extra (E : Extra x) {reply d} (e : x.finish reply = (.ok d, x')) :
    Extra x' ∧ x.stage = .Verdict ∧ x'.stage = .Passed ∧ x'.plan = x.plan ∧ x'.me = x.me ∧ x'.done = x.done ∧ x'.mem.publics = x.mem.publics := by
  unfold Party.finish Party.ends at e
  dsimp only at e
  split at e
  swap
  · rename_i c h; rw [h] at e; cases e
  rename_i u h
  have s : x.stage = .Verdict := by
    by_contra c; rw [if_pos c] at h; cases h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  refine ⟨⟨E.sorted, E.voids, E.loose, fun _ => ⟨(E.final (.inl s)).1, fun w a f o r => ?_⟩⟩, s, rfl, rfl, rfl, rfl, rfl⟩
  simpa only [if_neg (Nat.not_le.2 a)] using (E.final (.inl s)).2 w a f o r

end Refine.NunatakCores.Prep.Sound
