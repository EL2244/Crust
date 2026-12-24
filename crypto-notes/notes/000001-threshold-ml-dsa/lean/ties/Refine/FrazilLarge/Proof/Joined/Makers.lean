import Refine.FrazilLarge.Proof.Joined.Runs
import Refine.FrazilLarge.Proof.Keygen
/-! # Key generation returns -/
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
open frazil_large.keygen (Keygen Host First)
open Generation

/-! ## A holder -/
/-- The state is in shape. -/
def Good (k : Keys) (K : Keygen) : Prop := FitHolder K ∧ On K k ∧ Making K k
section
variable {call : Step} {K : Keygen} {k : Keys}
theorem fails (hK : FitHolder K) (ho : On K k) {e} (h : Fails call K e) : call ⦃ _ K' => Good k K' ⦄ :=
  spec_mono h fun ⟨_, K'⟩ ⟨_, s, _, _, p, c, y⟩ => ⟨⟨p ▸ c ▸ hK.row, by simp only [s]⟩, ⟨ho.1, y ▸ ho.2.1, p ▸ ho.2.2⟩, by simp only [Making, s]⟩
theorem sends {b c} (h : Sends call b c) (hc : ∀ K', c K' → On K' k ∧ Making K' k) : call ⦃ _ K' => Good k K' ⦄ :=
  spec_mono h fun ⟨_, K'⟩ h => ⟨h.2.1, hc K' h.2.2⟩
theorem after (hK : FitHolder K) (ho : On K k) {α : Type} {x : Except Abort α} {next} (h : After call K x next)
    (hn : ∀ a, x = .ok a → next a → call ⦃ _ K' => Good k K' ⦄) : call ⦃ _ K' => Good k K' ⦄ := by
  cases x
  exacts [fails hK ho h, hn _ rfl h]
theorem request_ok {p b q} (h : requestOf p b = .ok q) : q.body.val.length < 2 ^ 56 := by
  unfold requestOf at h
  split at h <;> cases h
  rename_i c
  exact c.choose_spec.2.1.trans (by norm_num)
end

variable [W : Fact Words64]
theorem passed {p r} {w : First} (h : Done r (firstOuts p w)) : ∃ y own, Passed₁ p r w y own := by
  have seven : w.masks.val.length = 7 := let ⟨_, _, _, _, c⟩ := h; c.2
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, em⟩ : ∃ a b c d e f g, w.masks.val = [a, b, c, d, e, f, g] := by
    rcases e : w.masks.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e', _ | ⟨f, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [e] at seven
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  have one := @Done.shows _ _ _ h _ _ fun _ c => c.1.2.2
  rw [em] at one
  obtain ⟨packed, g0⟩ := one 0 rfl (w' := [w.packed]) (j := 0) rfl
  obtain ⟨equal, g1⟩ := one 1 rfl (w' := [w.equal]) (j := 0) rfl
  obtain ⟨stored, g2⟩ := one 2 rfl (w' := [w.stored]) (j := 0) rfl
  obtain ⟨gamma, g3⟩ := one 3 rfl (w' := [w.gamma]) (j := 0) rfl
  obtain ⟨spread, g4⟩ := one 4 rfl (w' := [w.spread]) (j := 0) rfl
  obtain ⟨ρ, g5⟩ := one 5 rfl (w' := [w.rho]) (j := 0) rfl
  obtain ⟨seed, g6⟩ := one 6 rfl (w' := [w.seed]) (j := 0) rfl
  have mask (i) {ρ n} (e) := one (7 + i) (ρ := ρ) (n := n) e (w' := [m0, m1, m2, m3, m4, m5, m6]) (j := i)
  obtain ⟨mask₀, g7⟩ := mask 0 rfl rfl
  obtain ⟨tests, g8⟩ := mask 1 rfl rfl
  obtain ⟨a, ga⟩ := mask 2 rfl rfl
  obtain ⟨b, gb⟩ := mask 3 rfl rfl
  obtain ⟨c, gc⟩ := mask 4 rfl rfl
  obtain ⟨d, gd⟩ := mask 5 rfl rfl
  obtain ⟨e, ge⟩ := mask 6 rfl rfl
  have bits (i : ℕ) : ∃ g, i < 64 → Script.Shows .Bit r w.bits.val i 8 1 g := by
    by_cases hi : i < 64
    · exact (one (14 + i) (ρ := .Bit) (n := 1) (by rw [List.getElem?_append_right (by simp), List.getElem?_replicate, if_pos (by simp; omega)]) (w' := w.bits.val) (j := i)
        (by rw [List.getElem?_append_right (by simp)]; simp)).imp fun _ h _ => h
    · exact ⟨.zero 0 0, fun c => absurd c hi⟩
  choose bit hbit using bits
  refine ⟨⟨equal, stored, gamma, _, [a, b, c, d, e], tests, seed, .zero 1 0, .zero 1 0⟩, _, packed, spread, ρ, mask₀, bit, ?_, g0, g4, g5, em ▸ g7, hbit, g1,
    g2.2.1 ▸ g2, g3, em ▸ g8, g6, fun i hi g hg => ?_, rfl, rfl⟩
  · simp [Generation.Sizes, sizes, g1.1, g1.2.1, g2.1, g2.2.1, g3.1, g3.2.1, g8.1, g8.2.1, g6.1, g6.2.1, ga.1, ga.2.1, gb.1, gb.2.1, gc.1, gc.2.1, gd.1, gd.2.1,
      ge.1, ge.2.1, LargeEngine.coords, Grid.zero]
  · rw [em]
    interval_cases i <;> cases hg
    exacts [ga.2.1 ▸ ga, gb.2.1 ▸ gb, gc.2.1 ▸ gc, gd.2.1 ▸ gd, ge.2.1 ▸ ge]
theorem shown {p r} {w : List Wire} (h : Done r (secondOuts p w)) : ∃ key turns under, Script.Shows .Q r w 0 1 (valuesOf p * wiresOf p) key ∧
    Script.Shows .Q r w 1 1 1280 turns ∧ Script.Shows .Bit r w 2 8 2 under := by
  have one := @Done.shows _ _ _ h _ _ fun _ c => c.2.2
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := And.intro (one 0 rfl rfl) (And.intro (one 1 rfl rfl) (one 2 rfl rfl))
  exact ⟨a, b, c, ha, hb, hc⟩
theorem steps (plans : Plans) (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hK : FitHolder K) (ho : On K k) (run : Making K k)
    (hb : b.val.length < 2 ^ 56) (wet : WetCall K k b (half fresh)) : Keygen.step K k b fresh ⦃ _ K' => Good k K' ⦄ := by
  have claim := Generation.batches_holds W.out K k b fresh hK ho hb
  have fit := hK.stage
  have plans := (plans W.out).2 _ hK.row.1
  unfold Making at run
  unfold WetCall at wet
  rcases st : K.stage with s | ⟨r, w⟩ | s | ⟨r, w⟩ | i | _ <;> simp only [st] at claim fit run wet
  · refine after hK ho claim fun _ _ claim => after hK ho claim fun q eq claim => ?_
    obtain ⟨x, ex, hx⟩ := spec_imp_exists plans.1
    replace claim := claim x ex
    rcases x with ⟨w, G⟩ | _
    swap; · exact fails hK ho claim
    refine after hK ho claim fun _ _ ⟨C, hC, claim⟩ => ?_
    obtain ⟨z, ez, hz⟩ := start_runs (c := firstOuts K.profile w) (.new _) C (half fresh) ho.1 hx.1.1 (request_ok eq) .nil hC (wet q w G eq ex) hx
    replace claim := claim z ez
    rcases z with z | _
    · exact sends claim fun _ e => e ▸ ⟨ho, hz z rfl⟩
    · exact fails hK ho claim
  · obtain ⟨x, r', e, h1, h2⟩ := run.step b (half fresh) hb wet
    replace claim := claim x r' e
    rcases x with (_ | out) | _
    · obtain ⟨g, hg⟩ := (h2 rfl).digest
      obtain ⟨y, own, hy⟩ := passed (h2 rfl)
      exact sends (claim g hg y own hy) fun K' ⟨e, ⟨_, s, _⟩, _⟩ => ⟨e ▸ ho, by simp only [Making, s]⟩
    · exact sends claim fun _ e => e ▸ ⟨ho, h1 out rfl⟩
    · exact fails hK ho claim
  · refine after hK ho claim fun _ _ claim => after hK ho claim fun q eq claim => ?_
    obtain ⟨x, ex, hx⟩ := spec_imp_exists plans.2
    replace claim := claim x ex
    rcases x with ⟨w, G⟩ | _
    swap; · exact fails hK ho claim
    refine after hK ho claim fun _ _ claim => ?_
    obtain ⟨y, hy, -⟩ := fit.1
    obtain ⟨D, hD, claim⟩ := claim y hy
    obtain ⟨z, ez, hz⟩ := start_runs (c := secondOuts K.profile w.val) D (.new _) (half fresh) ho.1 hx.1 (request_ok eq) hD .nil (wet q w G eq ex) hx
    replace claim := claim z ez
    rcases z with z | _
    · exact sends claim fun _ e => e.1 ▸ ⟨ho, hz z rfl⟩
    · exact fails hK ho claim
  · obtain ⟨x, r', e, h1, h2⟩ := run.step b (half fresh) hb wet.1
    replace claim := claim x r' e
    rcases x with (_ | out) | _
    · obtain ⟨g, hg⟩ := (h2 rfl).digest
      obtain ⟨key, turns, under, a1, a2, a3⟩ := shown (h2 rfl)
      obtain ⟨y, hy, -⟩ := fit
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (wet.2 r' g e hg)
      exact sends (claim g hg y hy key turns under c a1 a2 a3 hc) fun K' e => e.1 ▸ ⟨ho, trivial⟩
    · exact sends claim fun _ e => e ▸ ⟨ho, h1 out rfl⟩
    · exact fails hK ho claim
  · by_cases four : i.val < 4
    · obtain ⟨-, -, ⟨y, hy, -⟩, -⟩ := fit
      exact after hK ho ((Generation.lists_holds W.out K k b hK ho y hy).1 fresh i st four) fun _ _ claim => after hK ho claim fun _ _ claim =>
        sends claim fun K' e => e.1 ▸ ⟨ho, trivial⟩
    · obtain rfl : i = 4#usize := by have := fit.2.1; scalar_tac
      exact fails hK ho (((Generation.starts_holds W.out).2 K k b fresh ho.1).2 (.inr (.inr st)))
  · exact fails hK ho (((Generation.starts_holds W.out).2 K k b fresh ho.1).2 (.inr (.inl st)))

/-! ## The host -/
omit W in
theorem halts {call H e} (hH : FitHost H) (h : Halts call H e) : call ⦃ _ H' => FitHost H' ∧ ∀ r ∈ H'.relay, Relaying r ⦄ :=
  spec_mono h fun ⟨_, _⟩ h => h.2 ▸ ⟨⟨hH.1, by simp, nofun⟩, nofun⟩
omit W in
theorem replies {call l c} (h : Replies call l c) (hc : ∀ H', c H' → ∀ r ∈ H'.relay, Relaying r) :
    call ⦃ _ H' => FitHost H' ∧ ∀ r ∈ H'.relay, Relaying r ⦄ := spec_mono h fun ⟨_, H'⟩ h => ⟨h.2.1, hc H' h.2.2⟩
theorem asks {α : Type} {call H body m l} {x : Result (core.result.Result (α × Plan) Abort)} (hH : FitHost H) (h : Asks call H x body m l)
    (hb : body.length ≤ 64) (hx : x ⦃ y => ∀ z, y = .Ok z → LargeEngine.Formed z.2 ⦄) : call ⦃ _ H' => FitHost H' ∧ ∀ r ∈ H'.relay, Relaying r ⦄ := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists hx
  replace h := h y e
  rcases y with y | _
  swap; · exact halts hH h
  obtain ⟨q, -, -, eb, -, h⟩ := h
  obtain ⟨z, ez, hz⟩ := relay_new (hy y rfl) q (by rw [← bytes_length, eb]; omega)
  replace h := h z ez
  rcases z with r | _
  · refine replies (h (hz r rfl).formed) ?_
    rintro _ rfl _ ⟨⟩
    exact hz r rfl
  · exact halts hH h
theorem rounds (plans : Plans) (H : Host) (m : Messages) (hH : FitHost H) (live : ∀ r ∈ H.relay, Relaying r) (hm : ∀ x ∈ m.val, x.val.length < 2 ^ 48) :
    Host.round H m ⦃ _ H' => FitHost H' ∧ ∀ r ∈ H'.relay, Relaying r ⦄ := by
  have claim := ((Generation.hosts_holds W.out).2 H m hH).2
  have plans := (plans W.out).2 _ hH.1
  rcases e : H.relay with _ | r <;> simp only [e] at claim
  · have same {H' : Host} (h : H'.relay = none) : ∀ r ∈ H'.relay, Relaying r := h ▸ nofun
    generalize (if H.number.val < 2 then 64 else 0) = n at claim
    split at claim; · exact halts hH claim
    split at claim; · exact halts hH claim
    split at claim
    · exact asks hH claim (by simp) (spec_mono plans.1 fun _ h z e => by subst e; exact h.1.1)
    split at claim; · exact halts hH claim
    split at claim
    · exact asks hH claim (Proof.Pairs.digest_length ..).le (spec_mono plans.2 fun _ h z e => by subst e; exact h.1)
    split at claim
    · split at claim
      · exact halts hH claim
      · exact replies claim fun _ h => same (h ▸ rfl)
    · exact replies claim fun _ h => same (h.1 ▸ rfl)
  · obtain ⟨x, r', er, hr⟩ := (live r e).round m hm
    replace claim := claim x r' er hr.formed
    rcases x with out | _
    · refine replies claim fun H' h => ?_
      split at h
      · rw [h.1]; nofun
      · rw [h]; rintro _ ⟨⟩; exact hr
    · exact halts hH claim

omit W in
theorem makers (plans : Plans) : Makers := by
  intro W
  have := Fact.mk W
  refine ⟨fun K k b fresh hK ho run hb wet => ⟨?_, steps plans K k b fresh hK ho run hb wet⟩, fun H m hH live hm =>
    ⟨fun r hr => let ⟨x, r', e, h⟩ := (live r hr).round m hm; ⟨x, r', e, h.formed⟩, rounds plans H m hH live hm⟩⟩
  unfold Making at run
  unfold WetCall at wet
  rcases st : K.stage with s | ⟨r, w⟩ | s | ⟨r, w⟩ | i | _ <;> simp only [st] at run wet ⊢
  · obtain ⟨x, r', e, -, h⟩ := run.step b (half fresh) hb wet
    exact ⟨x, r', e, fun c => ⟨(h c).digest, passed (h c)⟩⟩
  · obtain ⟨x, r', e, -, h⟩ := run.step b (half fresh) hb wet.1
    exact ⟨x, r', e, fun c => ⟨(h c).digest, shown (h c)⟩⟩

end Refine.FrazilLarge.Joined
