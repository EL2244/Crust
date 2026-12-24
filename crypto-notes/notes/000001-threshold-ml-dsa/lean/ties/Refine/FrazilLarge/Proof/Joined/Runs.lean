import Refine.FrazilLarge.Statement.Joined
import Refine.LargeEngine.Proof.Run
import Refine.LargeEngine.Proof.Relay
/-! # Runs and relays in shape return -/
noncomputable section
namespace Refine.FrazilLarge.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.batch (Batch)
open large_engine.base (Ring Data)
open large_engine.program (Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)

/-! ## What a step keeps -/
theorem try_ok {α β : Type} {x : Try α} {f : α → Try β} {y} (h : (x >>= f).run = some (.ok y)) : ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok y) := by
  rcases x with _ | _ | a
  exacts [(nomatch h), (nomatch h), ⟨a, rfl, h⟩]
/-- s' has the plan, the rank, the keys and the round of s. -/
def Alike (s s' : LargeEngine.Party) : Prop := s'.plan = s.plan ∧ s'.me = s.me ∧ s'.keys = s.keys ∧ s'.round = s.round
theorem take_alike {s : LargeEngine.Party} {k b x} (h : (s.take k b).run = some (.ok x)) : Alike s x := by
  rw [Reply.take_eq] at h
  obtain ⟨_, -, h⟩ := try_ok h
  generalize stage s.plan s.round = σ at h
  have last {c : Prop} [Decidable c] {y : LargeEngine.Party} {e} (h : (sure (if c then .ok y else .error e)).run = some (.ok x)) : y = x := by
    split at h <;> cases h
    rfl
  cases σ <;> simp only [Reply.after] at h
  case Echo => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  case Over => cases h
  all_goals obtain ⟨_, -, h⟩ := try_ok h
  case Notes => obtain ⟨_, -, h⟩ := try_ok h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  case Level => obtain ⟨_, -, h⟩ := try_ok h; cases last h; exact ⟨rfl, rfl, rfl, rfl⟩
  case Last => cases last h; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals cases h; exact ⟨rfl, rfl, rfl, rfl⟩
theorem send_alike {s : LargeEngine.Party} {k fresh y} (h : s.send k fresh = some y) : Alike s y.2 ∧ (y.1 = none ↔ s.Passed) := by
  unfold LargeEngine.Party.send at h
  unfold LargeEngine.Party.Passed
  dsimp only at h
  generalize stage s.plan s.round = σ at h ⊢
  cases σ <;> dsimp only at h
  all_goals first
    | cases h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp⟩
    | obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, by simp⟩
theorem step_alike {s : LargeEngine.Party} {k b fresh y} (h : (s.step k b fresh).run = some (.ok y)) :
    y.2.plan = s.plan ∧ y.2.me = s.me ∧ y.2.keys = s.keys ∧ (y.1 = none ↔ y.2.Passed) := by
  obtain ⟨_, -, h⟩ := try_ok h
  obtain ⟨x, hx, h⟩ := try_ok h
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨a, c⟩ := send_alike hz
  have t := take_alike hx
  exact ⟨a.1.trans t.1, a.2.1.trans t.2.1, a.2.2.1.trans t.2.2.1, c.trans (by unfold LargeEngine.Party.Passed; rw [a.1, a.2.2.2])⟩
theorem start_alike {k P q salt G C fresh y} (h : (LargeEngine.Party.start k P q salt G C fresh).run = some (.ok y)) :
    y.1.plan = P ∧ y.1.me = k.me.val ∧ y.1.round = 1 ∧ k.terms = P.terms := by
  rw [LargeEngine.Party.start, Start.need_run] at h
  split at h
  swap; · cases h
  rename_i c
  obtain ⟨_, -, h⟩ := try_ok h
  obtain ⟨_, -, h⟩ := try_ok h
  cases h
  exact ⟨rfl, rfl, rfl, c.1.1⟩

/-! ## Runs -/
variable [W : Fact Words64] {r : Run} {k : Keys} {c : Plan → Prop}
omit W in
/-- The run has passed, on a plan that meets c. -/
def Done (r : Run) (c : Plan → Prop) : Prop := ∃ s, IsParty r s ∧ s.Ready ∧ s.Passed ∧ c s.plan
theorem start_runs {P q salt G C} (given chosen : alloc.vec.Vec Data) (fresh : Array U8 32#usize) (hk : LargeEngine.Fit k) (hP : LargeEngine.Formed P)
    (hq : q.body.val.length < 2 ^ 56) (hG : AreData given.val G) (hC : AreData chosen.val C) (wet : WetStart k P q salt (bytes fresh.val)) (hc : c P) :
    ∃ z, Run.start k P q salt (given, chosen) fresh = ok z ∧ ∀ x, z = .Ok x → Running x.1 k c := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (wet G C)
  obtain ⟨z, e, h⟩ := spec_imp_exists ((LargeEngine.starts_holds W.out k P q salt given chosen fresh hk hP hq).1 G C hG hC y hy)
  refine ⟨z, e, ?_⟩
  rintro x rfl
  rcases y with _ | y
  · exact h.elim
  obtain ⟨a1, a2, a3, a4⟩ := start_alike hy
  exact ⟨y.1, h.1, h.2.1, by simp [LargeEngine.Party.Passed, a3, stage], ⟨hk, fun _ => ⟨a1 ▸ a4, a2.symm⟩⟩, a1 ▸ hc⟩
theorem Running.step (h : Running r k c) (b : Slice U8) (fresh : Array U8 32#usize) (hb : b.val.length < 2 ^ 56)
    (wet : WetStep r k (bytes b.val) (bytes fresh.val)) : ∃ x r', Run.step r k b fresh = ok (x, r') ∧
      (∀ out, x = .Ok (some out) → Running r' k c) ∧ (x = .Ok none → Done r' c) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (wet s h1)
  obtain ⟨⟨x, r'⟩, e, h⟩ := spec_imp_exists (((steps_holds W.out r k b fresh hb).2 s h1 h2).2 h3 h4 y hy)
  refine ⟨x, r', e, ?_⟩
  rcases y with _ | y
  · obtain ⟨rfl, -⟩ : x = _ ∧ _ := h
    exact ⟨nofun, nofun⟩
  obtain ⟨⟨m, rfl, em⟩, g1, g2⟩ : (∃ m, x = _ ∧ _) ∧ _ := h
  obtain ⟨a1, a2, a3, a4⟩ := step_alike hy
  refine ⟨?_, ?_⟩
  · rintro out ⟨⟩
    exact ⟨y.2, g1, g2, fun p => by simp [a4.2 p] at em, ⟨h4.1, fun e => a1 ▸ a2 ▸ h4.2 (a3 ▸ e)⟩, a1 ▸ h5⟩
  · rintro ⟨⟩
    exact ⟨y.2, g1, g2, a4.1 em.symm, a1 ▸ h5⟩
theorem Done.digest (h : Done r c) : ∃ g, Run.digest r = ok (.Ok g) := by
  obtain ⟨s, h1, h2, h3, -⟩ := h
  obtain ⟨o, e, h⟩ := spec_imp_exists ((outputs_holds W.out r 0#usize).2 s h1 h2).2.2
  rw [if_pos h3] at h
  rcases o with g | _
  exacts [⟨g, e⟩, h.elim]
/-- Output number i stands with its ring and count. -/
theorem Done.shows (h : Done r c) {w l} (ho : ∀ P, c P → Outs P w l) (i : ℕ) {ρ n} (e : l[i]? = some (ρ, n)) {w' j} (e' : w'[j]? = w[i]?) :
    ∃ g, Script.Shows ρ r w' j (LargeEngine.coords ρ) n g := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 e
  have out := ho _ h4
  have hw : i < w.length := out.length_eq ▸ hi
  obtain ⟨lt, ring, count⟩ := out.get hw hi
  simp only [List.get_eq_getElem, e] at lt ring count
  obtain ⟨st, o, -⟩ := (outputs_holds W.out r w[i]).2 s h1 h2
  obtain ⟨len, st⟩ := st h3
  obtain ⟨g, eg, a, b⟩ := st _ (len ▸ lt.1)
  obtain ⟨x, ex, hx⟩ := spec_imp_exists o
  rw [if_pos ⟨h3, lt⟩, eg, ring] at hx
  rcases x with d | _
  exacts [⟨g, ring ▸ a, count ▸ b, w[i], e'.trans (List.getElem?_eq_getElem hw), d, ex, hx⟩, hx.elim]

/-! ## Relays -/
omit W in
theorem Relaying.formed {r : Relay} (h : Relaying r) : LargeEngine.Formed r.plan := h.elim (·.2.1) fun ⟨_, a, b⟩ => a.names.1 ▸ b.plan.1
theorem Relaying.round {r : Relay} (h : Relaying r) (m : Messages) (hm : ∀ x ∈ m.val, x.val.length < 2 ^ 48) :
    ∃ x r', Relay.impl.round r m = ok (x, r') ∧ Relaying r' := by
  have all := (relays_holds W.out).2 r m hm
  obtain h | ⟨d, a, b⟩ := id h
  · exact ⟨_, _, (all.1 h).1, .inl h⟩
  obtain ⟨-, -, c1, c2⟩ := all.2 d a b
  by_cases c : d.Ended ∨ m.val.length ≠ d.plan.terms.n.val
  · exact ⟨_, _, c1 c, h⟩
  obtain ⟨⟨x, r'⟩, e, g⟩ := spec_imp_exists (c2 (not_or.1 c).1 (not_not.1 (not_or.1 c).2))
  refine ⟨x, r', e, ?_⟩
  dsimp only [uncurry'] at g
  split at g
  exacts [.inr ⟨_, g.2⟩, .inl g.2.1]
theorem relay_new {G : Plan} (h : LargeEngine.Formed G) (q : Request) (hq : q.body.val.length < 2 ^ 56) :
    ∃ y, Relay.new G q = ok y ∧ ∀ r, y = .Ok r → Relaying r := by
  obtain ⟨y, e, g⟩ := spec_imp_exists ((relays_holds W.out).1 G q h hq)
  refine ⟨y, e, ?_⟩
  rintro r rfl
  split at g
  exacts [.inr ⟨_, g⟩, g.elim]

end Refine.FrazilLarge.Joined
