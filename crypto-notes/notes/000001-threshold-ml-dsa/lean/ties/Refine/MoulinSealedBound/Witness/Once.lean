import Refine.MoulinSealedBound.Witness.Main
import Refine.MoulinSealedBound.WitnessForks
/-! # A fork within the count, and a repeated draw -/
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
def Bare {D : Form G V} (w : Log (layered D)) : Prop := ∀ i run x u m notes, .step i run x (u, some m) notes ∉ w.events
theorem ends_inv {N : Setting G V} {X : Tables} {ok} {Φ : α → Prop} (P : World N → Prop) (all : ∀ w, P w → ∀ x, ok x (World.move X x w).1 ∧ P (World.move X x w).2)
    (p : Prog (Call G V) Call.Reply α) : Ends ok Φ p → ∀ w, P w → ∀ z ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support, Φ z.1 := by
  induction p with
  | ret a => intro h w _ z m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro h w r z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) w r z m
  | ask x k ih =>
    intro h w r z m; obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 mb; exact ih _ (h _ (all w r x).1) _ (all w r x).2 z m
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
theorem bare_add {D : Form G V} {w : Log (layered D)} (h : Bare w) i run x u : Bare (w.add (.step i run x (u, none) [])) := by
  intro j r y v m n hm
  simp only [Log.add, List.mem_cons] at hm
  rcases hm with hm | hm
  · cases hm
  · exact h _ _ _ _ _ _ hm
theorem marking {N : Setting G V} {X : Tables} {w : World N} (b : Bare w.log) (x : Call G V) (h : ¬ Bare (World.move X x w).2.log) : ∃ i p y e z m,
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
    | some e => rw [q] at hz; exact ⟨i, p, y, e, z, m, fun _ => by have := c.1; cases y <;> exact this, c.2.1, q, hz, hm⟩
theorem logs (N : Setting G V) (X : Tables) (w : World N) (i : Party G) run p p' e y z (ne : p' ≠ p)
    (hp : (w.bench i).procs p = some e) (hp' : (w.bench i).procs p' = none) (hz : feeds N X (w.store i) (w.bench i) p e y = some z)
    (honest : ¬ w.log.Corrupt i) (s : Short (G := G) (V := V) (.inr (.feed p y))) (s' : Short (G := G) (V := V) (.inr (.feed p' y))) :
    (World.move X (.step i run (.inr (.feed p' y))) (World.move X (.step i run (.inr (.feed p y))) (World.move X (.step i run (.inr (.copy p p'))) w).2).2).2.log =
      ((w.log.add (.step i run (.inr (.copy 0 0)) (.nothing, none) [])).add (.step i run (.inr (.copy 0 0)) z.1 [])).add (.step i run (.inr (.copy 0 0)) z.1 []) := by
  obtain ⟨d₁, d₂, d₃, a, b, c⟩ := replay_forks N X i (w.store i) (w.bench i) p p' ne e y hp hp' hz
  generalize h₁ : (World.move X (.step i run (.inr (.copy p p'))) w).2 = w₁
  generalize h₂ : (World.move X (.step i run (.inr (.feed p y))) w₁).2 = w₂
  have keep (v : Log (layered N.form)) x u (hv : ¬ v.Corrupt i) : ¬ (v.add (.step i run x u [])).Corrupt i := by
    simpa [Log.Corrupt, Log.add] using hv
  have e₁ : w₁ = { w with log := w.log.add (.step i run (.inr (.copy 0 0)) (.nothing, none) []), bench := update w.bench i d₁ } := by
    rw [← h₁]; simp only [World.move]; rw [if_pos ⟨trivial, honest, by simp⟩, a]; rfl
  have e₂ : w₂ = { w₁ with log := w₁.log.add (.step i run (.inr (.copy 0 0)) z.1 []), bench := update w₁.bench i d₂ } := by
    rw [← h₂]; simp only [World.move]; rw [if_pos ⟨s, by rw [e₁]; exact keep _ _ _ honest, by simp⟩]
    have : step N X i (w₁.store i) (w₁.bench i) (.inr (.feed p y)) = some (z.1, d₂) := by rw [e₁]; simpa using b
    rw [this]; rfl
  have e₃ : (World.move X (.step i run (.inr (.feed p' y))) w₂).2.log = w₂.log.add (.step i run (.inr (.copy 0 0)) z.1 []) := by
    simp only [World.move]; rw [if_pos ⟨s', by rw [e₂, e₁]; exact keep _ _ _ (keep _ _ _ honest), by simp⟩]
    have : step N X i (w₂.store i) (w₂.bench i) (.inr (.feed p' y)) = some (z.1, d₃) := by rw [e₂, e₁]; simpa using c
    rw [this]; rfl
  rw [e₃, e₂, e₁]
theorem ages_bare {D : Form G V} {w : Log (layered D)} (h : Bare w) j rid : ages w j rid = [] := by
  unfold ages
  refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
  split
  · exact (h _ _ _ _ _ _ ha).elim
  · rfl
theorem one_only {D : Form G V} {w : Log (layered D)} (h : Bare w) (i : Party G) run x u m :
    Forked D (((w.add (.step i run x (.nothing, none) [])).add (.step i run x (u, some m) [])).add (.step i run x (u, some m) [])) fun _ => 1 := by
  intro j r y v t rid n notes _
  refine card_le_one.2 fun a ha b hb => ?_
  have sole (c : Party G) (hc : ¬ (ages (((w.add (.step i run x (.nothing, none) [])).add (.step i run x (u, some m) [])).add (.step i run x (u, some m) [])) c rid).Nodup) : c = i := by
    by_contra ne
    have z := ages_bare (bare_add h i run x .nothing) c rid
    obtain ⟨t', rid', n'⟩ := m
    apply hc
    have : ages (((w.add (.step i run x (.nothing, none) [])).add (.step i run x (u, some (t', rid', n')) [])).add (.step i run x (u, some (t', rid', n')) [])) c rid = ages (w.add (.step i run x (.nothing, none) [])) c rid := by
      simp [ages, Log.add, Ne.symm ne]
    rw [this, z]; exact List.nodup_nil
  exact (sole a (mem_filter.1 ha).2).trans (sole b (mem_filter.1 hb).2).symm
/-- A run with a fork that the count at e = 1 takes. -/
def Within : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ (p : Prog (Call G Unit) Call.Reply Unit) (w : World N),
    ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).support ∧
    w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ Forked N.form w.log fun _ => 1
theorem within_of' (words' : Says) (signs : SignsOnCode) : Within := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, y, my, e, me, -, words, -⟩ := signs wide
  suffices ∃ w : World N, Reach X ⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ Forked N.form w.log fun _ => 1 from
    let ⟨w, ⟨p, a⟩, b⟩ := this; ⟨Tri, N, X, hN, hK, y, my, p, w, a, b⟩
  have c0 : (Tri.corrupt.toList.map .corrupt : List (Event (layered N.form))) = [] := by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
  have bare₀ : Bare (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N).log := by
    intro i run x u m notes h; simp at h
  rw [← c0] at me
  have OK := fun w => Reach.ok words' hN hK my (w := w)
  have WH := fun w => Reach.whole words' hN hK my (w := w)
  have few₀ : Few (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) := fun _ => ⟨0, fun _ _ => rfl⟩
  generalize hw₀ : (⟨⟨y.1, Tri.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N) = w₀ at me OK WH few₀ bare₀ ⊢
  have start : Reach X w₀ w₀ := ⟨.ret (), (PMF.mem_support_pure_iff ..).2 rfl⟩
  have first : ∃ w, Reach X w₀ w ∧ Bare w.log ∧ ∃ i p y e z m, (∀ q, Short (G := Tri) (V := Unit) (.inr (.feed q y))) ∧ ¬ w.log.Corrupt i ∧ (w.bench i).procs p = some e ∧
      feeds N X (w.store i) (w.bench i) p e y = some z ∧ z.1.2 = some m := by
    by_contra no
    obtain ⟨u, h⟩ := words 0 (by norm_num) ⟨0, by decide⟩
    refine ends_inv (fun w => Reach X w₀ w ∧ Bare w.log) (fun w hw x => ⟨by_contra fun q => ?_, hw.1.next x, by_contra fun q => no ⟨w, hw.1, hw.2, marking hw.2 x q⟩⟩) _
      (calls_quiet key task B W r) w₀ ⟨start, bare₀⟩ e me _ _ h
    obtain ⟨i, p, m, s, z, u, short, honest, hp, hz, hu⟩ := loud_call x q
    obtain ⟨rid, mark⟩ := octets_marked N X _ _ p s m u z hz hu
    exact no ⟨w, hw.1, hw.2, i, p, .reply m, s, z, _, fun _ => short, honest, hp, hz, mark⟩
  obtain ⟨w, rw', bare, i, p, m, s, z, ⟨t, rid, n⟩, short, honest, hp, hz, mark⟩ := first
  obtain ⟨b, free⟩ := rw'.few few₀ i
  have ez : z.1 = (z.1.1, some (t, rid, n)) := Prod.ext rfl mark
  have ok : t.Ok := by
    refine OK _ (rw'.next (.step i 0 (.inr (.feed p m)))) i 0 (.inr (.copy 0 0)) z.1.1 t rid n [] ?_
    have : step N X i (w.store i) (w.bench i) (.inr (.feed p m)) = some z := by simp only [step, hp, Option.elim]; exact hz
    simp only [World.move]; rw [if_pos ⟨short p, honest, by simp⟩, this]
    simp only [Log.add, ← mark]; exact .head _
  have reach := ((rw'.next (.step i 0 (.inr (.copy p (max b (p + 1)))))).next (.step i 0 (.inr (.feed p m)))).next (.step i 0 (.inr (.feed (max b (p + 1)) m)))
  refine ⟨_, reach, WH _ reach, (replays Tri Unit N X i p (max b (p + 1)) (by omega)).1 w 0 s m z t rid n hp (free _ (le_max_left ..)) hz mark honest
    (tri_signers _ ok i) (short _) (short _), ?_⟩
  rw [logs N X w i 0 p (max b (p + 1)) s m z (by omega) hp (free _ (le_max_left ..)) hz honest (short _) (short _), ez]
  exact one_only bare i 0 _ _ _
theorem within : Within := within_of' (says_of onlinePart batch_holds) Witness.signs

def Fresh {N : Setting G V} (X : Tables) (w : World N) : Prop := ∀ i p e, (w.bench i).procs p = some e → e.stands = .dropped ∨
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
theorem feeds_unmarked (N : Setting G V) (X : Tables) store (d : Bench G V) p (e : Seat G) y z (he : e.stands = .dropped ∨ ∃ s, e.stands = .batch s)
    (h : feeds N X store d p e y = some z) (m : z.1.2 = none) : z.2 = d ∨ ∃ e' : Seat G, e'.stands = .dropped ∧ z.2.procs = update d.procs p (some e') := by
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
theorem feeds_dropped (N : Setting G V) (X : Tables) store (d : Bench G V) p (e : Seat G) y z (he : e.stands = .dropped)
    (h : feeds N X store d p e y = some z) : z.1.2 = none := by
  unfold feeds at h; dsimp only at h
  rw [he] at h; cases h; rfl
theorem fresh_move {N : Setting G V} {X : Tables} {w : World N} (f : Fresh X w) (x : Call G V) (b : Bare (World.move X x w).2.log) : Fresh X (World.move X x w).2 := by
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
  have un : z.1.2 = none := by
    rcases q : z.1.2 with _ | m
    · rfl
    · exact (b i run (x.map id fun _ => .copy 0 0) z.1.1 m [] (by rw [← q]; exact .head _)).elim
  intro j q e he
  by_cases ji : j = i
  swap; · exact f j q e (by simpa only [update_of_ne ji] using he)
  subst ji
  simp only [update_self] at he
  show _ ∨ _ ∧ ∃ task period seed u, _ ∧ ∀ (d' : Bench G V) p', _ → opens N X j (w.store j) d' p' task period seed = _
  rcases x with k | ⟨p, task, period, seed⟩ | ⟨p, p'⟩ | ⟨p, y⟩
  · cases k <;> (cases hz; exact f j q e he)
  · rcases opens_cases N X j _ _ p task period seed z hz with same | ⟨hp, e', s, he', st⟩
    · rw [same] at he; exact f j q e he
    · have A := fun (d' : Bench G V) p' hp' => open_any N X j (w.store j) (w.bench j) z.2 d' p p' task period seed z.1 e' hp hp' hz he'
      by_cases qp : q = p
      · subst qp; cases he.symm.trans he'
        exact .inr ⟨⟨s, st⟩, task, period, seed, z.1, c.1, fun d' p' hp' => (A d' p' hp').1⟩
      · rw [(A _ p hp).2.1] at he; exact f j q e ((update_of_ne qp ..).symm.trans he)
  · cases hz; dsimp only at he; split at he
    · by_cases qp : q = p'
      · subst qp; exact f j p e (by simpa using he)
      · exact f j q e ((update_of_ne qp ..).symm.trans he)
    · exact f j q e he
  · simp only [step] at hz
    cases k : (w.bench j).procs p with
    | none => rw [k] at hz; cases hz; exact f j q e he
    | some s =>
      rw [k] at hz
      rcases feeds_unmarked N X _ _ p s y z ((f j p s k).imp id (·.1)) hz un with same | ⟨e', st, up⟩
      · rw [same] at he; exact f j q e he
      · rw [up] at he
        by_cases qp : q = p
        · subst qp; rw [update_self] at he; cases he; exact .inl st
        · exact f j q e ((update_of_ne qp ..).symm.trans he)
/-- The premises of the second half of ReplayForks are met in a world that an attacker reaches. -/
def DrawMet : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ y₀ ∈ (fixed (table X) (onBytes N).setup).support, ∃ w : World N, Reach X ⟨⟨y₀.1, G.corrupt.toList.map .corrupt⟩, fun i => (y₀.2.1 i).1, fun _ => {}, false⟩ w ∧ Bare w.log ∧
  ∃ i p p' task period seed u d₁ e y z t rid n, p' ≠ p ∧ (w.bench i).procs p = none ∧ (w.bench i).procs p' = none ∧
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁) ∧ d₁.procs p = some e ∧ feeds N X (w.store i) d₁ p e y = some z ∧
    z.1.2 = some (t, rid, n) ∧ ¬ w.log.Corrupt i ∧ i ∈ t.signers \ G.corrupt ∧ task.length < 2 ^ 60 ∧ Short (G := G) (V := Unit) (.inr (.feed p y)) ∧ Short (G := G) (V := Unit) (.inr (.feed p' y))
theorem draw_of (words' : Says) (signs : SignsOnCode) : DrawMet := fun wide => by
  obtain ⟨N, X, key, task, B, W, r, hN, hK, -, y, my, e, me, -, words, -⟩ := signs wide
  refine ⟨Tri, N, X, hN, hK, y, my, ?_⟩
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
    obtain ⟨u, h⟩ := words 0 (by norm_num) ⟨0, by decide⟩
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
  exact ⟨w, rw', bare, i, b, b + 1, tk, period, seed, u, _, s, m, z', t, rid, n, by omega, free _ le_rfl, free _ (by omega), op _ b (free _ le_rfl), update_self .., q,
    by rw [r']; exact mark, honest, tri_signers _ ok i, len, short _, short _⟩
theorem drawMet : DrawMet := draw_of (says_of onlinePart batch_holds) Witness.signs
theorem once : ForksOnce := fun wide => let ⟨G, N, X, a, b, y, my, p, w, m, c⟩ := within wide; ⟨G, N, X, a, b, w, ⟨y, my, p, m⟩, c⟩
theorem bare_whole {D : Form G V} {w : Log (layered D)} (h : Bare w) : Forked D w fun _ => 0 := fun _ _ _ _ _ _ _ _ m => (h _ _ _ _ _ _ m).elim
theorem repeats : DrawRepeats := fun wide => let ⟨G, N, X, a, b, y, my, w, ⟨p, m⟩, hb, c⟩ := drawMet wide; ⟨G, N, X, a, b, w, ⟨y, my, p, m⟩, bare_whole hb, c⟩
end Fork
end Refine.MoulinSealedBound
