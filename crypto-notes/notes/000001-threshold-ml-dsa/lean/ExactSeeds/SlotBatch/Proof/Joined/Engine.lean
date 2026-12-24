import ExactSeeds.SlotBatch.Proof.Joined.EngineReach
import Common.Tools.Calls
/-! # A call of the engine under the two backs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)
open SeedEngine.Setting (Call front acts)

namespace Backs
section Calls
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
/-- Starts and the reading of results. -/
def barred {β : Type} : J.E.User ⊕ β → Bool
  | .inl (.start ..) | .inl (.result ..) => true
  | _ => false
theorem calls_inr {β α : Type} {R₁ : J.E.User → Type} {R₂ : β → Type} (p : Prog β R₂ α) :
    (p.via fun c => call (R := Two R₁ R₂) (Sum.inr c)).Calls barred 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)
theorem layers_calls {c : J.E.Call} (ns : ∀ i x p, c ≠ .start i x p) (nr : ∀ i n, c ≠ .result i n) (w : J.Inner h) :
    (layers c w).Calls barred 0 := by
  refine Prog.Calls.serve (o := barred) (k := 1) (m := 0) (fun x pages => ?_) ?_ _
  · rcases x with x | x
    · rw [one_mul]
      cases x <;> exact .map (.call _)
    · exact (calls_inr _).mono (Nat.zero_le _)
  · cases c with
    | start => exact (ns _ _ _ rfl).elim
    | result => exact (nr _ _ rfl).elim
    | hash | store | draw | peek => exact .map (.call_zero rfl _)
    | fix | aside | verdict => exact calls_inr _
    | join | reply => exact .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => calls_inr _
end Calls

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k₀ : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k : Clerk J h a.2} {x : Ideal J h} {T : Tape G}
  {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)}

theorem agrees (F : (J a.2).Fits a.2 C k₀) {ends want c} (hc : barred c = false) :
    Agrees C cap k ends x T (below J h H E C cap a s hid) (k.back (.plain H E)) want c := by
  rcases c with c | c <;> cases c
  exacts [agrees_store, agrees_draw_salt, (nomatch hc), agrees_give, (nomatch hc), agrees_peek, agrees_hash, agrees_fix, agrees_points,
    agrees_go, agrees_look, agrees_take, agrees_draw F, agrees_spoil, agrees_judge]

theorem core_start (t : Tidy w φ) (e : Desks w k x) (r : Room C cap w k x) :
    Core C cap k (Ends w.desk.state.1 w.pages) w.desk k.inner.desk x where
  same := e.same.2.2
  held := e.held
  names := e.names
  request := e.request
  stage := e.stage
  blank := e.blank
  count := e.count
  known := ⟨e.known.1, e.known.2.2⟩
  offers := e.offers
  carried := e.carried
  values := e.values
  fixed rid := by rcases hollow_cases e.same.2.2.2.2.2 rid with ⟨p, q⟩ | ⟨B, car, p, q, -⟩ <;> simp only [p, q, Option.map_some]
  ends _ _ _ _ y := fun ⟨page, hp, _⟩ q => by
    obtain ⟨B, hB, -⟩ := t.pages y.rid (Option.ne_none_iff_exists'.2 ⟨page, hp⟩)
    rw [Option.mem_def, q] at hB; cases hB
  record rid B hB := by
    obtain ⟨n1, n2, n3, -⟩ := t.named rid B hB
    refine ⟨e.known.2.1 n3, n2, fun rid' B' hB' q => ?_⟩
    have := (t.named rid' B' hB').1
    rw [q, n1] at this
    exact (Option.some.inj this).symm
  going rid hv := by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 fun z => hv ((t.went rid).1.1 z)
    obtain ⟨y, hy, rfl⟩ := (t.went rid).2 g hg
    exact (t.offers g y hy).2
  joined := r.joined
  cap := r.cap
theorem Core.desks {ends sim pages d d' x'} (c : Core C cap k ends d d' x') (kn : d.state.1.known ≠ none → k.known ≠ none) :
    Desks ⟨sim, pages, d⟩ { k with inner := ⟨sim, pages, d'⟩ } x' :=
  { c with same := ⟨rfl, rfl, c.same⟩, known := ⟨c.known.1, kn, c.known.2⟩ }

theorem Still.refl (x : Ideal J h) : Still x x := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem twin_result (e : Desks w k x) (i n) : Twin (below J h H E C cap a s hid)
    (fun r b u => Alike (.result i n) r.1 b.1 ∧ r.2.1 = w ∧ b.2 = k ∧ u = (x, T, ()))
    (watch (.result i n) (w, φ)) (k.engine (.plain H E) (.result i n)) (x, T, ()) := by
  refine .pure ⟨?_, rfl, rfl, rfl⟩
  simp only [Alike]
  rcases stand_cases e.same.2.2.2.2.2 i n with ⟨p, -⟩ | ⟨o, o', p, q, z⟩
  · erw [p]
  · erw [p, q]; exact congrArg some z
theorem twin_engine (F : (J a.2).Fits a.2 C k₀) (t : Tidy w φ) (e : Desks w k x) (r : Room C cap w k x) {c : (J a.2).E.Call}
    (ns : ∀ i x p, c ≠ .start i x p) (nr : ∀ i n, c ≠ .result i n) :
    Twin (below J h H E C cap a s hid) (fun r b u => r.1 = b.1 ∧ ∃ d', b.2 = { k with inner := ⟨r.2.1.sim, r.2.1.pages, d'⟩ } ∧
      Mid C cap k (Ends w.desk.state.1 w.pages) x T r.2.1.desk d' u) (watch c (w, φ)) (k.engine (.plain H E) c) (x, T, ()) := by
  have el : layers c k.inner = layers c w := by unfold layers; rw [e.same.1, e.same.2.1]
  have ee : Ends k.inner.desk.state.1 k.inner.pages = Ends w.desk.state.1 w.pages := by
    have : k.inner.desk.state.1.streams = w.desk.state.1.streams :=
      show (hollow _).streams = (hollow _).streams from congrArg _ e.same.2.2.2.2.2
    funext T r g e' y
    simp only [Ends, this, e.same.2.1]
  have tw := Twin.serve (g := below J h H E C cap a s hid) (o := barred)
    (k := marked (Ends w.desk.state.1 w.pages) (wanted w.sim c))
    (k' := base (k.back (.plain H E)) (Ends w.desk.state.1 w.pages) (wanted w.sim c))
    (Inv := fun d d' u => Mid C cap k (Ends w.desk.state.1 w.pages) x T d.1 d' u)
    (fun y d d' u hy m => .left (agrees (h := h) F hy d.1 d' u m)) (layers_calls ns nr w)
    (s := (w.desk, φ)) (s' := k.inner.desk) (t := (x, T, ())) ⟨core_start t e r, Still.refl x, rfl⟩
  unfold watch Clerk.engine simulate
  rw [Functor.map_map, el, ee, e.same.1]
  refine .map (tw.mono ?_)
  rintro ⟨y, d⟩ ⟨_, d'⟩ u ⟨rfl, m⟩
  exact ⟨rfl, d', rfl, m⟩
end Backs
open Backs in
theorem engineStep_of (hT : TidyStays) : EngineStep := by
  rintro Γ G J h H E C cap a s hid k₀ F c ⟨w, φ⟩ k x T ns hf t e r
  by_cases hr : ∃ i n, c = .result i n
  · obtain ⟨i, n, rfl⟩ := hr
    refine Coupled.mono (twin_result e i n) ?_ le_rfl le_rfl
    rintro ⟨y, _, φ'⟩ ⟨⟨y', _⟩, _⟩ ⟨p, rfl, rfl, rfl⟩
    exact .inr (.inr ⟨p, e, Still.refl x, rfl, rfl⟩)
  refine (coupled_support (twin_engine F.batches t e r ns fun i n q => hr ⟨i, n, q⟩)
    (hT Γ G _ _ _ C k₀ F.batches c (w, φ))).mono ?_ le_rfl le_rfl
  rintro ⟨y, w', φ'⟩ ⟨⟨_, _⟩, u⟩ ⟨⟨rfl, d', rfl, m⟩, -, -, ts⟩
  rcases ts t with b | b | ⟨-, mv⟩
  · exact .inl b
  · exact .inr (.inl b)
  refine .inr (.inr ⟨by cases c <;> rfl, m.1.desks fun q => ?_, m.2.1, m.2.2, rfl⟩)
  by_cases z : ∃ t, c = .fix t
  · exact hf _ z.choose_spec
  · exact e.known.2.1 ((mv ns).known (fun t q => z ⟨t, q⟩) ▸ q)
end ExactSeeds.SlotBatch.Joined.Proof
