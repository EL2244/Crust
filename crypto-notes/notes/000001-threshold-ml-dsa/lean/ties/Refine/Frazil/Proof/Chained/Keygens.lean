import Refine.Frazil.Proof.Chained.Counts
import Refine.Frazil.Proof.Keygen
import Refine.Frazil.Proof.Keygen.Sealed
import Refine.SeedEngine.Proof.Sealed.Process
import Refine.Frazil.Proof.Tables.Sim
/-! # The invariant of key generation -/
noncomputable section
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open seed_engine.program (Wire)
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open seed_engine.store (Data)
open frazil.profile (Profile)
open Refine.Frazil.Keygen hiding Same
variable {r : Run} {aes : Cipher} {p : Profile} {k : Keys} {K : keygen.Keygen} {past : List Run}

structure KeyInv (aes : Cipher) (p : Profile) (k : Keys) (K : keygen.Keygen) (past : List Run) : Prop where
  fits : FitsOn Loose K ∧ K.profile = p ∧ Keygen.Same K k ∧ Frazil.Serves k.terms p
  waiting : ∀ x ∈ K.waiting, 15 ≤ x.2.rounds.val.length ∧ K.run = none
  plain : ∀ r ∈ K.run, r.firm = none
  run : ∀ r ∈ K.run, 15 ≤ rounds r ∧ (r.stage = .Joined ∧ r.done.val = 0 ∨ (r.stage = .Sent ∨ r.stage = .Verdict ∧ r.done.val = rounds r) ∧
    (∃ w ∈ K.work, ∃ h, Holds (ofMove aes k (bytes r.rid.val)) p r.done.val w h ∧ (3 ≤ r.done.val → OpenedIn past K.layout h)) ∧
    (13 ≤ r.done.val → ∃ x ∈ past, x.done.val = 13 ∧ shown x K.layout.verdict.2 = [1]))
theorem planned_serves {t x} (e : plannedOn p t = ok (.Ok x)) : Frazil.Serves t p := by
  by_contra n
  rw [plannedOn, if_neg fun c => n c.2] at e; cases ok_eq e
/-- What a holder that waits holds. -/
theorem waits_facts {G l s out} (w : Waits p k G l s K out) : K.profile = p ∧ K.layout = l ∧ K.waiting = some (s, G) ∧ K.run = none := by
  rw [w.2.2.1]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem KeyInv.waits {G l s out} (row : Loose p) (sv : Frazil.Serves k.terms p) (long : 15 ≤ G.rounds.val.length) (w : Waits p k G l s K out) :
    KeyInv aes p k K [] := by
  obtain ⟨a, b, c, d⟩ := waits_facts w
  exact ⟨⟨⟨a ▸ row, a ▸ b ▸ w.1, w.2.2.2.1⟩, a, w.2.1, sv⟩, fun y hy => ⟨by cases c.symm.trans hy; exact long, d⟩, by simp [d], by simp [d]⟩
theorem opens_waits [Ext] {fresh G l out} (h : Keygen.Opens p k fresh (.Ok (G, l)) (.Ok (K, out))) :
    ∃ s, Waits p k G l s K out ∧ (s.setup = k.«name» ↔ fresh ≠ List.replicate 64 0) ∧ s.print = none := by
  unfold Keygen.Opens at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, _, s, ⟨⟩, w, -, a, b, -⟩ := h
  exact ⟨s, w, a, b⟩
theorem gives_frame (l : List (Wire × Data)) (r : Run) : Same r (l.foldl give r) ∧ (l.foldl give r).done = r.done := by
  induction l generalizing r with
  | nil => exact ⟨.refl r, rfl⟩
  | cons g l ih => exact ih (give r g)
theorem between_frame {σ l h x} (e : between σ p l r h = .ok x) :
    Same r x.2 ∧ x.2.done = r.done ∧ (r.done.val = 13 → shown r l.verdict.2 = [1]) ∧
    x.1.opened = if r.done.val = 3 then fun i => MoulinTables.unwrapped (l.moved.val.flatMap fun y => shown r y.2)[i]! else h.opened := by
  simp only [between] at e
  rcases ev : values σ p l r h r.done.val with a | y <;> rw [ev] at e
  · cases e
  cases e
  refine ⟨(gives_frame _ r).1, (gives_frame _ r).2, fun c => ?_, ?_⟩
  · rw [c] at ev
    by_contra n
    simp [values, need, n] at ev
  · generalize r.done.val = d at ev
    unfold values need at ev
    repeat' split at ev
    all_goals cases ev
    all_goals first | rfl | exact (if_neg ‹_›).symm

variable [X : Ext]
theorem KeyInv.take (h : KeyInv aes p k K past) {r₀ b} (hr : K.run = some r₀) (e : Run.take r₀ k b = ok (.Ok (), r)) : Same r₀ r ∧
    (∃ h, Before aes K k r (ofMove aes k (bytes r₀.rid.val)) h ∧ (3 < r.done.val → OpenedIn past K.layout h)) ∧
    (14 ≤ r.done.val → ∃ x ∈ past, x.done.val = 13 ∧ shown x K.layout.verdict.2 = [1]) := by
  obtain ⟨s, -, t⟩ := (take_if (h.plain r₀ hr) k b).out e
  dsimp only at s t
  refine ⟨s, ?_⟩
  unfold Before
  rcases t with ⟨a, d⟩ | ⟨a, d⟩ <;> rcases (h.run r₀ hr).2 with ⟨a', d'⟩ | ⟨a', ⟨w, hw, y, H, o⟩, v⟩
  · rw [d, d', s.2.1]; exact ⟨⟨_, (if_pos rfl).mpr ⟨rfl, rfl⟩, by omega⟩, by omega⟩
  · rcases a' with a' | ⟨a', -⟩ <;> cases a.symm.trans a'
  · cases a.symm.trans a'
  · exact ⟨⟨y, by rw [if_neg (by omega), d, h.fits.2.1]; exact ⟨w, hw, H⟩, fun c => o (by omega)⟩, fun c => v (by omega)⟩
/-- A step that is not refused has run join or round. -/
theorem step_inv {b out K'} (e : keygen.Keygen.step K k b = ok (.Ok out, K')) : (match K.waiting with
    | none => keygen.Keygen.round { K with waiting := none } k b
    | some x => keygen.Keygen.join { K with waiting := none } k x.1 x.2 b) = ok (.Ok out, K') := by
  have : If (keygen.Keygen.step K k b) fun y => y = (.Ok out, K') → (match K.waiting with
      | none => keygen.Keygen.round { K with waiting := none } k b
      | some x => keygen.Keygen.join { K with waiting := none } k x.1 x.2 b) = ok y := by
    unfold keygen.Keygen.step
    refine If.next (P := fun y => (∃ u, y.1 = .Ok u) → (match K.waiting with
      | none => keygen.Keygen.round { K with waiting := none } k b
      | some x => keygen.Keygen.join { K with waiting := none } k x.1 x.2 b) = ok y) ?_ ?_
    · unfold keygen.Keygen.next
      simp only [core.option.Option.take]
      refine If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => ?_
      split
      · cases K.waiting <;> exact If.intro fun _ e _ => e
      · exact If.done nofun
    · rintro ⟨u | u, y⟩ t
      · exact If.first (If.done fun _ => t ⟨_, rfl⟩)
      · exact If.first (If.done nofun)
  exact this.out e rfl
theorem goes_inv (A : Real X aes) {on} (row : Loose p) (hk : EitherBy on k) (sk : Seeded k) (h : Goes p k K past) : KeyInv aes p k K past := by
  induction h with
  | new kems fresh K out x ex long e =>
    have st := (If.of ((Keygen.Proof.startsOn_holds A.words).1 p on k fresh _ hk ex)).out (Keygen.Proof.started_of_new e)
    split at st
    · cases st
    obtain ⟨s, w, -⟩ := opens_waits st
    exact .waits row (planned_serves ex) long w
  | firm fresh K out x f ef ex long e =>
    obtain ⟨s, w, -⟩ := opens_waits ((If.of (((Keygen.Proof.startsOn_holds A.words).2.1 on k fresh hk).2 p _ row f ef ex)).out e)
    exact .waits row (planned_serves ex) long w
  | sealed k₀ kems fresh K out x h₀ ex long e =>
    let kid : Array U8 64#usize := arr 64#usize (fix 64 (standIn p k₀.terms))
    obtain ⟨⟨y, k'⟩, es, t⟩ := spec_imp_exists (SeedEngine.Proof.Sealed.salts_holds k₀ kid kid fresh)
    have st := (If.of (Keygen.Proof.sealed_listed A.words p none k₀ kems fresh kid _ y k' (Keygen.Proof.listed_of_sealed e) (.inr ⟨rfl, h₀⟩) ex
      ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [standIn, digest, Refine.Mldsa.read]))) es)).out e
    have tm : k'.terms = k₀.terms := by
      simp only [uncurry'] at t
      split at t
      exacts [by rw [t.2], by obtain ⟨_, _, -, rfl, -⟩ := t; rfl]
    simp only [uncurry'] at st
    split at st
    · cases st.1
    obtain s | _ := y
    swap
    · cases st.1
    obtain ⟨rfl, _, _, ⟨⟩, w⟩ := st
    exact .waits row (tm ▸ planned_serves ex) long w
  | join K b out K' _ hw e ih =>
    obtain ⟨⟨s, G⟩, hw⟩ := Option.isSome_iff_exists.1 hw
    have e := step_inv e
    rw [hw] at e
    have : If (keygen.Keygen.join { K with waiting := none } k s G b) fun y => (∃ u, y.1 = .Ok u) →
        ∃ r, y.2 = { K with waiting := none, run := some r } ∧ r.plan = G ∧ r.firm = none ∧ r.stage = .Joined ∧ r.done.val = 0 := by
      unfold keygen.Keygen.join
      refine If.skip fun _ => If.skip fun _ => ?_
      split
      · refine If.skip fun _ => ?_
        split
        · refine If.skip fun _ => If.next (start_if ..) fun y t => If.bind fun _ e => ?_
          split
          · rename_i z
            obtain ⟨a, -, c, d, f, -⟩ := t z.1 z.2 (branch_ok e)
            exact If.done fun _ => ⟨_, rfl, a, f, c, d⟩
          · exact If.next (passed_on _) (by rintro _ ⟨_, rfl⟩; exact If.done nofun)
        · exact If.done nofun
      · exact If.next (passed_on _) (by rintro _ ⟨_, rfl⟩; exact If.done nofun)
    obtain ⟨r, ⟨⟩, a, f, c⟩ := this.out e ⟨_, rfl⟩
    exact ⟨ih.fits, nofun, by rintro _ ⟨⟩; exact f, by rintro _ ⟨⟩; exact ⟨by rw [rounds, a]; exact (ih.waiting _ hw).1, .inl c⟩⟩
  | step K past b out K' r₀ r _ hw hr et serves e ih =>
    obtain ⟨s, ⟨h, B, op⟩, old⟩ := ih.take hr et
    have e := step_inv e
    rw [hw] at e
    obtain ⟨⟨y, K1, r1⟩, eb, hb⟩ := spec_imp_exists (Keygen.Proof.between_spec A { K with waiting := none, run := none } ih.fits.1 k sk
      (ih.fits.2.1 ▸ ih.fits.2.2.2) B serves)
    simp only [uncurry'_pair, uncurry_apply_pair] at hb
    simp only [keygen.Keygen.round, hr, core.option.Option.take, et, eb, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      uncurry_apply_pair] at e
    rcases ev : between (ofMove aes k (bytes r₀.rid.val)) K.profile K.layout r h with a | x <;> rw [ev] at hb
    · obtain ⟨rfl, -⟩ := hb
      simp [Keygen.Proof.passed_on] at e
    obtain ⟨rfl, rfl, w, rfl, H⟩ := hb
    obtain ⟨s1, d1, v, ox⟩ := between_frame ev
    simp only [bind_tc_ok] at e
    obtain ⟨⟨z, r'⟩, es, e⟩ := Tables.Proof.bind_inv e
    have f := s1.plain (s.plain (ih.plain r₀ hr))
    obtain ⟨s2, d2, st⟩ := (send_if f k).out es
    obtain u | u := z
    swap
    · simp [Keygen.Proof.passed_on] at e
    obtain ⟨-, rfl⟩ : u = out ∧ { K with waiting := none, run := some r', work := some w } = K' := by simpa using e
    dsimp only at s2 d2 st
    have pl : rounds r' = rounds r₀ := by rw [rounds, s2.1, s1.1, s.1, rounds]
    have dn : r'.done = r.done := d2.trans d1
    have f' : r'.firm = none := s2.plain f
    refine ⟨ih.fits, fun _ a => (Option.not_mem_none _ a).elim, fun _ q => Option.some.inj q ▸ f', ?_⟩
    rintro _ ⟨⟩
    refine ⟨pl ▸ (ih.run r₀ hr).1, .inr ⟨?_, ⟨w, rfl, _, by rw [s2.2.1, s1.2.1, s.2.1, dn, ← ih.fits.2.1]; exact H, fun c => ?_⟩, fun c => ?_⟩⟩
    · split at st
      · rename_i c; exact .inr ⟨st, by rw [d2, c, rounds, rounds, s2.1]⟩
      · exact .inl st
    · rw [dn] at c
      by_cases q : r.done.val = 3
      · exact ⟨r, by simp, q, ox.trans (if_pos q)⟩
      · exact (op (by omega)).imp fun _ t => ⟨by simp [t.1], t.2.1, (ox.trans (if_neg q)).trans t.2.2⟩
    · rw [dn] at c
      by_cases q : r.done.val = 13
      · exact ⟨r, by simp, q, v q⟩
      · exact (old (by omega)).imp fun _ t => ⟨by simp [t.1], t.2⟩
theorem keygens_holds : Keygens := by
  intro aes A p on k K past b row hk sk h
  have h := goes_inv A row hk sk h
  refine ⟨h.fits.1, h.fits.2.1, h.fits.2.2.1, h.fits.2.2.2, fun r₀ hr => ⟨fun r e => (h.take hr e).2.1, fun g r e => ?_⟩⟩
  obtain ⟨-, d, v, -⟩ := (finish_if (h.plain r₀ hr) b).out e
  dsimp only at d
  obtain ⟨long, ⟨t, -⟩ | ⟨t | ⟨-, c⟩, ⟨w, hw, y, H, o⟩, old⟩⟩ := h.run r₀ hr
  · cases v.symm.trans t
  · cases v.symm.trans t
  rw [d]
  exact ⟨by omega, ⟨w, hw, y, H, o (by omega)⟩, old (by omega)⟩

end Refine.Frazil.Chained
