import Refine.Serac.Proof.Joined.Scripts
import Refine.Serac.Statement.Joined
import Refine.Serac.Proof.Blank
import Refine.NunatakCores.Proof.Layout.Tools
import Refine.SeedEngine.Proof.Program.Further
/-! # Programs with sums: the calls on bits return, and planned closes them -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring node step shown IsWire IsShown RunOk FlowOk)
open Refine.SeedEngine.Batch.Build (word vec Built Extends word_val set_val calls_holds closes_holds Keeps)
open Refine.NunatakCores (Build Build.call Build.turn latest word32 Serves)
open Refine.NunatakCores.Proof
open nunatak_cores.circuit (Builder)
attribute [local instance] anyRing

/-- New wires may take all public coefficients. -/
abbrev Any := ExtJ fun _ => True
theorem sumOf_ok (W : Words64) {M k n : ℕ} {c : Builder} {l : List Wire} {b : Bool} (h : St M c n) (hn : n + (l.length + 1) < 2 ^ 31) (h0 : l ≠ [])
    (hl : ∀ w ∈ l, Bits k c w) : Build.call (Program.sum_of · (vec l).slice b) c ⦃ w c' => St M c' (n + (l.length + 1)) ∧ Any c c' ∧ Bits k c' w ⦄ := by
  have v : (vec l).slice.val = l := slice_val (by omega)
  obtain ⟨j, a, bu⟩ := h.1.1
  have t := h.1.2
  have ok : (Batch.Build.Call.sumOf l b).Ok c.program := ⟨h0, fun x hx => (hl x hx).1.1⟩
  have m : Batch.Build.May c.program (.sumOf l b) := ⟨j, bu, ok, by simp only [Batch.Build.Call.cost]; omega⟩
  obtain ⟨r, known, u, h1, -, h3, x, -⟩ := Batch.Build.sumOf_effect m
  have e : Any c { c with program := (Batch.Build.sumOf l b c.program).2 } := ⟨m.extends, ⟨rfl, rfl⟩, fun _ _ => .inl fun _ _ => trivial⟩
  have e0 : l[0]! ∈ l := by cases l <;> simp_all
  have s := made_wired x
  have eq : Program.sum_of c.program (vec l).slice b = .ok (Batch.Build.sumOf l b c.program) :=
    (((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (vec l).slice b (v.symm ▸ m)).trans (by rw [v])
  have whole : NunatakCores.Proof.Whole (Batch.Build.sumOf l b c.program).2 (n + (l.length + 1)) := by
    refine ⟨⟨_, le_rfl, .call (.sumOf l b) bu ok (by simp only [Batch.Build.Call.cost]; omega) hn⟩, fun y hy => ?_⟩
    rcases mem_snoc hy with q | rfl
    · exact ⟨⟨(t y q).1.1, fun z hz => ((t y q).1.2 z hz).later m.extends⟩, False.elim⟩
    · refine ⟨⟨by simp [NunatakCores.Proof.Tidy], fun z hz => ?_⟩, False.elim⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact (hl w (mem_vec hw)).1.later m.extends
  have rd : r.val ≤ latest c.P := h1 ▸ Batch.Build.most_le fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact (hl w hw).2.2
  have cnt : (Batch.Build.wire c.program l[0]!).count.val = k := (hl _ e0).2.1.2.2
  exact spec_of_eq (call_eq eq) ⟨h.same whole m.steps (by omega), e, made_live x, cnt ▸ s.1, s.2.1.trans_le (rd.trans e.grows.latest)⟩
theorem sum_steady (W : Words64) {M k : ℕ} (hk : k ≤ M) (hM : 62 ≤ M) :
    Summed sums (St M) Any (Bits k) (fun c u => Pubs k c u ∧ True) (M + 8) :=
  ⟨steadyJ W _ hk, fun h hn h0 hl => sumOf_ok W h hn h0 hl, by omega⟩

theorem Any.trans {a b c} (x : Any a b) (y : Any b c) : Any a c := ExtJ.trans x y
theorem Any.terms {c c'} (e : Any c c') : c'.P.terms = c.P.terms := e.grows.terms
theorem inSlot_pos {p : profile.Profile} {count s : ℕ} (h : s ∈ filled p count) : 0 < inSlot p count s := by
  have := List.mem_range.1 h
  exact List.length_pos_of_mem (a := s) (by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩)
theorem inSlot_le (p : profile.Profile) (count s : ℕ) : inSlot p count s ≤ count := (List.length_filter_le ..).trans (by simp)

variable {α : Type} {M n : ℕ} {c : Builder} (W : Words64)
include W
/-- The calls of each slot cost K. -/
theorem bySlot_total {p : profile.Profile} {count K : ℕ} {x : ℕ → Build α} (R : ℕ → α → Builder → Prop) (h : St M c n)
    (hs : c.P.terms.slots.val = slots p) (hn : n + slots p * (K + 1) < 2 ^ 31) (lasts : ∀ a b c c', Any c c' → R a b c → R a b c')
    (hx : ∀ k, 0 < k → k ≤ count → ∀ d m, Any c d → St M d m → m + K < 2 ^ 31 → x k d ⦃ b d' => St M d' (m + K) ∧ Any d d' ∧ R k b d' ⦄) :
    bySlot p count x c ⦃ out c' => St M c' (n + slots p * (K + 1)) ∧ Any c c' ∧
      List.Forall₂ (fun s b => R (inSlot p count s) b c') (filled p count) out ⦄ := by
  have le : (filled p count).length * (K + 1) ≤ slots p * (K + 1) := Nat.mul_le_mul_right _ (by simp [filled])
  refine spec_mono ((countedJ M _).mapM (filled p count) _ (fun s => R (inSlot p count s)) (K + 1) h (by omega) (fun _ => lasts _) ?_) ?_
  · intro s m d k e u hk
    have := List.mem_range.1 m
    refine seq (turn_ok W u (by omega) (by rw [Any.terms e]; omega)) fun _ d1 ⟨u1, v1⟩ => ?_
    refine spec_mono (hx _ (inSlot_pos m) (inSlot_le ..) d1 _ (Any.trans e v1.any) u1 (by omega)) fun ⟨b, d2⟩ ⟨u2, v2, r⟩ => ?_
    exact ⟨u2.mono (by omega), Any.trans v1.any v2, r⟩
  · rintro ⟨out, d⟩ ⟨u, v, r⟩
    exact ⟨u.mono (by omega), v, r⟩
/-- The script returns on the empty program. So planned returns, and its plan keeps the rules and what the script has built. -/
theorem planned_total {p : profile.Profile} {t : seed_engine.keys.Terms} {K : ℕ} {S A : U32} {script : Build α} (R : α → Builder → Prop) (hv : Valid t)
    (sv : t.slots = p.cores.slots)
    (hx : ∀ c, St M c 1 → c.P.terms = t → c.wide = A → script c ⦃ a c' => St M c' K ∧ Any c c' ∧ R a c' ⦄) :
    ∃ r, planned p t S A script = .ok r ∧ ∀ a, r = .Ok a → RunOk a.2 ∧ FlowOk a.2 ∧ a.2.terms = t ∧ a.2.parties.preparers = A ∧
      a.2.parties.outsiders = 0#u32 ∧ Guarded p S.val a.2 ∧ ∃ c', R a.1 c' ∧ Keeps c'.program a.2 := by
  obtain ⟨⟨a, c'⟩, e, u, v, r⟩ := spec_imp_exists (hx ⟨begun p.sealed t (crew p A (word32 (narrow p S.val A.val)) S) S, A⟩
    ⟨⟨⟨1, le_rfl, begun_built hv (one_slot sv ..)⟩, by simp [begun, Batch.Build.new]⟩, by simp [latest, begun, Batch.Build.new]⟩ rfl rfl)
  obtain ⟨k, -, b⟩ := u.1.1
  obtain ⟨f, g⟩ := closes_holds W _ k b
  unfold planned
  simp only [blank_eq W p hv, bind_tc_ok, e]
  show ∃ r, (Program.finish c'.program >>= _) = _ ∧ _
  rw [f, bind_tc_ok]
  cases q : Batch.Build.finish c'.program with
  | none => exact ⟨.Err .Order, rfl, fun _ z => nomatch z⟩
  | some P =>
    refine ⟨.Ok (a, P), rfl, fun a z => ?_⟩
    cases z
    have g := g P q
    have keeps : Keeps c'.program P := by first | exact g.2.2.2 | exact g.2.2.2.1
    have := v.1.fixed
    exact ⟨g.1, g.2.1, keeps.fixed.1.trans this.1, by rw [keeps.fixed.2.1, this.2]; rfl, by rw [keeps.fixed.2.1, this.2]; rfl,
      begun_kept v.2.1.2 keeps g.1.plain, c', r, keeps⟩

end Refine.Serac.Proof.Joined
