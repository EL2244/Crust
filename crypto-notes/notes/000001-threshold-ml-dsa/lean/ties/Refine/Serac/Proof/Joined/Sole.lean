import Refine.SeedEngine.Proof.Relay.Codes
import Refine.Serac.Proof.Joined.Sim
/-! # The cells of a cut are short -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (keys.Keys)
open seed_engine.program (Plan Public)
open Refine.SeedEngine.Batch.Proof.Safe Refine.NunatakCores.Prep.Sound

variable {aes : Cipher} {k : keys.Keys} {x : Party}
/-- The reply of a cut place that no other place writes holds short cells. -/
def Short (P : Plan) (v : ℕ → Vec) : Prop := ∀ p < P.steps.val.length, ∀ c u, (step P p).kind = .Cut c → (step P p).public = some u →
  (∀ y < P.steps.val.length, (step P y).public = some u → y = p) → ∀ a ∈ (v u.val).qs, a.val < 2 ^ c.kept.val
theorem shows_short {P : Plan} (hp : Plain P) {m : Mem} (h : Short P m.publics) {p j b e} (a : p < P.steps.val.length)
    (o : Party.opened (step P p) j b = some e) : Short P (Party.shows P p e m).publics := by
  intro p' a' c u kc pu sole v hv
  have one : v ∈ (put (step P p).voids e.2 m.publics u.val).qs → v.val < 2 ^ c.kept.val := fun hv => by
    cases ev : (step P p).voids with
    | none => rw [ev] at hv; exact h p' a' c u kc pu sole v hv
    | some z =>
      rw [ev] at hv
      by_cases q : u.val = z.val
      · obtain ⟨l, el⟩ := (opened_facts (hp.steps p a) o).2 (by simp [ev])
        simp [put, q, el, Vec.qs] at hv
      · exact h p' a' c u kc pu sole v (by simpa [put, q] using hv)
  rcases shows_publics (P := P) (m := m) p e with t | t <;> rw [t] at hv
  · exact one hv
  cases eu : (step P p).public with
  | none => rw [eu] at hv; exact one hv
  | some z =>
    rw [eu] at hv
    by_cases q : u.val = z.val
    · obtain rfl := UScalar.eq_of_val_eq q
      obtain rfl := sole p a eu
      unfold Party.opened at o
      rw [kc] at o
      obtain ⟨_, -, o⟩ := Option.bind_eq_some_iff.1 o
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 o
      obtain ⟨n, hn, rfl⟩ : ∃ n ∈ l, v = (n : Fq) := by simpa [put, residuesOf, Vec.qs] using hv
      exact (ZMod.val_natCast .. ▸ Nat.mod_le ..).trans_lt ((Proof.Codes.unpack_some hl).2.2.1 n hn)
    · exact one (by simpa [put, q] using hv)
theorem after_short (hp : Plain x.plan) (d : x.done < rounds x.plan) (h : Short x.plan x.mem.publics) (reply) :
    Short x.plan (x.afterReply reply).publics := by
  unfold Party.afterReply
  have all : ∀ i ∈ (List.range (places x.plan (x.done + 1)).length).takeWhile fun i => (x.openedAt reply i).isSome,
      i < (places x.plan (x.done + 1)).length ∧ (x.openedAt reply i).isSome := fun i hi =>
    ⟨List.mem_range.1 (List.takeWhile_subset _ hi), List.mem_takeWhile_imp (p := fun i => (x.openedAt reply i).isSome) hi⟩
  generalize List.takeWhile _ _ = l at all ⊢
  generalize x.mem = m at h ⊢
  induction l generalizing m with
  | nil => exact h
  | cons i l ih =>
    obtain ⟨a, b⟩ := all i List.mem_cons_self
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 b
    refine ih (fun j hj => all j (List.mem_cons_of_mem _ hj)) _ ?_
    simp only [he]
    exact shows_short hp h ((hp.mem_places (r := x.done + 1) (by omega) d).1 (bang_mem a)).1 he
/-- The plan and the public vectors stay. -/
def Stay (x y : Party) : Prop := y.plan = x.plan ∧ y.mem.publics = x.mem.publics
theorem ends_stay {α : Type} (a : Move α) : Stay a.2 (Party.ends a).2 := by unfold Party.ends; split <;> exact ⟨rfl, rfl⟩
theorem form_stay (x : Party) : Stay x x.form := by
  refine ⟨rfl, ?_⟩
  rw [form_mem]
  generalize x.waiting[x.done]! = l
  suffices ∀ a : Mem × List ℕ, (NunatakCores.Prep.Sound.sweep x.plan x.me l a).1.publics = a.1.publics from this _
  induction l with
  | nil => exact fun _ => rfl
  | cons w l ih =>
    intro a
    rw [sweep_cons, ih]
    split
    · unfold formed; dsimp only; split <;> rfl
    · rfl
theorem send_stay (C : Core x) : Sat (x.send aes k) fun a => Stay x a.2 := by
  suffices Sat (x.message aes k) fun b => Stay x b.2 from fun a e => by
    obtain ⟨b, e', rfl⟩ := NunatakCores.Prep.map_ok.1 e
    exact ⟨(ends_stay b).1.trans (this b e').1, (ends_stay b).2.trans (this b e').2⟩
  unfold Party.message
  refine .ite (fun _ => .pure ⟨rfl, rfl⟩) fun _ => ?_
  have rest (a : Move Unit) (s : Stay x a.2) (d : a.2.done = x.done) : Sat (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
        pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                              mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }) : Halts (Move Common.Bytes))
      fun b => Stay x b.2 := by
    split
    · exact .pure s
    refine .ite (fun _ => .bind fun b e => .pure ?_) fun c => .bind fun b e => .pure ?_
    · have := (verdict_kept _ e).1; exact ⟨this.1.trans s.1, this.2.2.2.2.1.trans s.2⟩
    · have := sealed_kept (s.1 ▸ C.1.plain) (by rw [s.1, d]; have := C.2.2.2; omega) _ e
      exact ⟨this.1.trans s.1, this.2.2.2.2.1.trans s.2⟩
  refine .ite (fun _ => .bind fun a e => by cases e; exact rest (.ok (), x) ⟨rfl, rfl⟩ rfl) fun _ => .bind fun a e => ?_
  by_cases r : x.stage = .Ready
  · have := prepare_kept C.1 r _ e
    exact rest a ⟨this.1, this.2.2.2.2.1.trans (form_stay x).2⟩ this.2.2.1
  · rw [Party.prepare, if_pos r] at e
    cases e; exact rest (.error .Order, x) ⟨rfl, rfl⟩ rfl
theorem take_short (G : Good x) (h : Short x.plan x.mem.publics) (reply) : Sat (x.take aes k reply) fun a => Short a.2.plan a.2.mem.publics := by
  intro a e
  obtain ⟨b, e', rfl⟩ := NunatakCores.Prep.map_ok.1 e
  obtain ⟨s1, s2⟩ := ends_stay (b.1, { b.2 with stage := .Ready })
  rw [s1, s2]
  refine (show Sat _ fun b : Move Unit => Short b.2.plan b.2.mem.publics from ?_) b e'
  refine .ite (fun _ => ?_) fun _ => .ite (fun c => ?_) fun _ => .pure h
  · unfold Party.joined
    refine .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ => .ite (fun _ => .bind fun _ _ => .pure ?_) fun _ => .pure h
    show Short x.plan (linkStart _ _ _).publics
    rw [show ∀ m, (linkStart x.plan x.me m).publics = m.publics from fun _ => (calm_asDealer enterN fun m d => by
      unfold enterN; exact calm_foldl _ (fun _ _ => by exact ⟨rfl, fun _ t => t⟩) _ _).1]
    exact h
  · have d : x.done < rounds x.plan := by have := G.2; rw [c.2] at this; exact this.1
    unfold Party.takenTagged
    split
    · exact .pure h
    have := after_short G.1.1.plain d h ‹_›
    unfold Party.taken
    exact .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure this) fun _ => .bind fun _ _ => .bind fun _ _ => .pure this
theorem reached_short [seed_engine.Ext] (W : Words64) (h : Reached aes x) : Short x.plan x.mem.publics := by
  induction h with
  | start k s q held P x out _ _ _ _ e =>
    unfold Batch.start at e
    split at e <;> cases e
    exact fun _ _ _ _ _ _ _ _ m => by simp [Vec.qs] at m
  | take x k reply a h _ e ih => exact take_short (reached_good W h) ih _ a e
  | send x k a h _ e ih => obtain ⟨s1, s2⟩ := send_stay (reached_good W h).1 a e; rwa [s1, s2]
  | settle x h ih =>
    unfold Party.settle
    obtain ⟨s1, s2⟩ := ends_stay (if x.stage = .Ready then ((.ok (), x.form) : Move Unit) else (.error .Order, x))
    rw [s1, s2]
    split
    · exact (form_stay x).2 ▸ ih
    · exact ih
  | finish x reply h ih => unfold Party.finish Party.ends; dsimp only; split <;> exact ih
  | stop x h ih => exact ih
  | gift x x' h g ih =>
    cases g with
    | «show» p c d v m =>
      intro y a c u kc pu sole z hz
      have S := (reached_good W h).1.1.plain.steps y a
      have ring : (Batch.shown x.plan u.val).ring = .Residue := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, S⟩ := S
        rw [show (step x.plan y).kind = _ from kc] at S
        exact (S1 u pu).1.2.1.trans S.1
      refine ih y a c u kc pu sole z ?_
      have ne : u.val ≠ p := by rintro rfl; cases m.1.2.1.symm.trans ring
      simpa [Party.show, ne] using hz
    | picks p l m =>
      intro y a c u kc pu sole z hz
      by_cases e : u.val = p
      · subst e; simp [Party.show, Vec.qs] at hz
      · exact ih y a c u kc pu sole z (by simpa [Party.show, e] using hz)
    | _ => exact ih

end Refine.Serac.Proof.Joined
