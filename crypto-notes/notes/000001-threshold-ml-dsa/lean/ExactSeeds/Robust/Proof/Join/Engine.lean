import ExactSeeds.Robust.Proof.Join.EngineReach
import ExactSeeds.Robust.Proof.Join.TidyCalls
import ExactSeeds.Robust.Proof.Join.RelRules
/-! # A call of the batches on both sides -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Setup
open Common hiding law
open RobustTools (Extra)
open SlotBatch.Joined.Proof (Safe)
open SlotBatch.Joined.Proof.Backs (Twin coupled_support)

namespace Backs
section Calls
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
/-- Starts and the reading of results. -/
def barred {β : Type} : J.E.User ⊕ β → Bool
  | .inl (.start ..) | .inl (.result ..) => true
  | _ => false
theorem safe_layers {c : J.extra.Call} (ns : ∀ i x p, c ≠ .inr (.start i x p)) (nr : ∀ i n, c ≠ .inr (.result i n)) (w : J.Inner' h) :
    Safe (barred · = false) (fun _ => True) (layers c w) := by
  refine ((safe_front J.X J.matching c w.sim).serve (I := fun _ => True) (fun x y hx _ => ?_) trivial).weaken fun _ _ => trivial
  rcases x with (x | x) | x
  · refine ⟨?_, fun _ => trivial⟩
    cases x
    exacts [rfl, rfl, (ns _ _ _ hx).elim, rfl, hx.elim fun _ q => q.elim fun _ q => (nr _ _ q).elim, rfl]
  · exact Safe.map ((Safe.trivial _).via fun _ _ => ⟨rfl, fun _ => trivial⟩)
  · refine Safe.map ?_
    simp only [keeps]
    split
    · trivial
    · exact fun _ _ => trivial
theorem top_clash (φ : Flags J) (c : J.extra.Call) (w w' : J.Inner' h) : (φ.top c w w').clash = φ.clash := by
  unfold Flags.top
  split
  · split
    · dsimp only; split <;> rfl
    · rfl
  · rfl
end Calls

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {bad : Prop} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k : Clerk J h a.2} {x : Ideal J h} {T : Tape G}
  {w : (J a.2).Inner' (h a.2)} {φ : Flags (J a.2)}

theorem reaches (F : (J a.2).Fits a.2) {ends want c} (hc : barred c = false) :
    Reaches bad cap k ends x T (below J h H E cap a s hid) (k.back (.plain H E)) want c := by
  rcases c with c | c <;> cases c
  exacts [agrees_store.reaches, agrees_draw_salt.reaches, (nomatch hc), agrees_give.reaches, (nomatch hc), agrees_peek.reaches, reaches_hash,
    agrees_fix.reaches, agrees_points.reaches, agrees_go.reaches, agrees_look.reaches, agrees_take.reaches, reaches_draw F,
    agrees_spoil.reaches, agrees_judge.reaches]

theorem core_start (t : Tidy w φ) (e : Desks w k x) (r : Room cap w k x) :
    Core bad cap k (Ends w.desk.state.1 w.pages) w.desk k.inner.desk x where
  same := e.same.2.2.2
  held := e.held
  names := e.names
  request := e.request
  stage := e.stage
  blank := e.blank
  count := e.count
  known := ⟨e.known.1, e.known.2.2⟩
  offers g := by
    have := e.offers g
    split <;> rename_i u <;> rw [u] at this
    · exact this
    · obtain ⟨-, B, hB, o, m⟩ := this
      exact ⟨B, hB, o, .inr m⟩
  carried := e.carried
  values := e.values
  fixed rid := by rcases hollow_cases e.same.2.2.2.2.2.2 rid with ⟨p, q⟩ | ⟨B, car, p, q, -⟩ <;> simp only [p, q, Option.map_some]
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
theorem Core.desks {ends sim pages tape d d' x'} (c : Core bad cap k ends d d' x') (nb : ¬ bad) (kn : d.state.1.known ≠ none → k.known ≠ none) :
    Desks ⟨sim, pages, d, tape⟩ { k with inner := ⟨sim, pages, d', tape⟩ } x' :=
  { c with
    same := ⟨rfl, rfl, rfl, c.same⟩, known := ⟨c.known.1, kn, c.known.2⟩
    offers := fun g => by
      have := c.offers g
      dsimp only
      split <;> rename_i u <;> rw [u] at this
      · exact this
      · obtain ⟨B, hB, o, m⟩ := this
        exact ⟨(c.record _ B hB).1, B, hB, o, m.resolve_left nb⟩ }

theorem Still.refl (x : Ideal J h) : Still x x := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem twin_result (e : Desks w k x) (i n) : Twin (below J h H E cap a s hid)
    (fun r b u => Alike (.inr (.result i n)) r.1 b.1 ∧ r.2.1 = w ∧ b.2 = k ∧ u = (x, T, ()))
    (watch (.inr (.result i n)) (w, φ)) (k.engine (.plain H E) (.inr (.result i n))) (x, T, ()) := by
  refine .pure ⟨⟨_, _, rfl, rfl, ?_⟩, rfl, rfl, rfl⟩
  rcases stand_cases e.same.2.2.2.2.2.2 i n with ⟨p, -⟩ | ⟨o, o', p, q, z⟩
  · erw [p]
  · erw [p, q]; exact congrArg some z
theorem twin_engine (F : (J a.2).Fits a.2) (t : Tidy w φ) (e : Desks w k x) (r : Room cap w k x) {c : (J a.2).extra.Call}
    (ns : ∀ i x p, c ≠ .inr (.start i x p)) (nr : ∀ i n, c ≠ .inr (.result i n)) :
    Twin (below J h H E cap a s hid) (fun r b u => r.1 = b.1 ∧ ∃ d', b.2 = { k with inner := ⟨r.2.1.sim, r.2.1.pages, d', r.2.1.tape⟩ } ∧
      Half r.2.2.clash cap k (Ends w.desk.state.1 w.pages) x T r.2.1.desk d' u) (watch c (w, φ)) (k.engine (.plain H E) c) (x, T, ()) := by
  have el : layers c k.inner = layers c w := by unfold layers; rw [e.same.1, e.same.2.1, e.same.2.2.1]
  have ee : Ends k.inner.desk.state.1 k.inner.pages = Ends w.desk.state.1 w.pages := by
    have : k.inner.desk.state.1.streams = w.desk.state.1.streams :=
      show (hollow _).streams = (hollow _).streams from congrArg _ e.same.2.2.2.2.2.2
    funext T r g e' y
    simp only [Ends, this, e.same.2.1]
  have tw := twin_serves (g := below J h H E cap a s hid)
    (k := marked (Ends w.desk.state.1 w.pages) (wanted w.sim.2 c))
    (k' := base (k.back (.plain H E)) (Ends w.desk.state.1 w.pages) (wanted w.sim.2 c))
    (Inv := fun d d' u => Mid d.2.clash cap k (Ends w.desk.state.1 w.pages) x T d.1 d' u)
    (fun y d d' u hy m => .left ((reaches (h := h) F hy d.1 d' u m).mono fun _ _ _ z =>
      ⟨z.1, z.2.mono (Or.imp_right (Or.imp_right .inl))⟩)) (safe_layers ns nr w)
    (s := (w.desk, φ)) (s' := k.inner.desk) (t := (x, T, ())) ⟨⟨core_start t e r, Still.refl x, rfl⟩, fun g q => by
      obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 q
      exact (t.offers g y q).1⟩
  unfold watch Clerk.engine simulate
  rw [Functor.map_map, el, ee, e.same.1]
  refine .map (tw.mono ?_)
  rintro ⟨y, d⟩ ⟨_, d'⟩ u ⟨rfl, m⟩
  exact ⟨rfl, d', rfl, by rw [top_clash]; exact m.1⟩
end Backs
open Backs in
theorem engineStep_of (tidy : TidyStays) : EngineStep := by
  rintro Γ G J h H E cap a s hid F - c ⟨w, φ⟩ k x T ns hf t e r
  by_cases hr : ∃ i n, c = .inr (.result i n)
  · obtain ⟨i, n, rfl⟩ := hr
    refine Coupled.mono (twin_result e i n) ?_ le_rfl le_rfl
    rintro ⟨y, _, φ'⟩ ⟨⟨y', _⟩, _⟩ ⟨p, rfl, rfl, rfl⟩
    exact .inr (.inr ⟨p, e, Still.refl x, rfl, rfl⟩)
  refine (coupled_support (twin_engine F t e r ns fun i n q => hr ⟨i, n, q⟩) (tidy Γ G _ _ _ F c (w, φ))).mono ?_ le_rfl le_rfl
  rintro ⟨y, w', φ'⟩ ⟨⟨_, _⟩, u⟩ ⟨⟨rfl, d', rfl, m⟩, -, -, ts⟩
  by_cases nb : φ'.clash
  · exact .inl nb
  rcases ts t with b | b | ⟨-, mv⟩
  · exact .inl b
  · exact .inr (.inl b)
  refine .inr (.inr ⟨?_, m.1.desks nb fun q => ?_, m.2.1, m.2.2, rfl⟩)
  · rcases c with c | c
    · rfl
    · cases c <;> first | rfl | exact (hr ⟨_, _, rfl⟩).elim
  by_cases z : ∃ t t', c = .inr (.fix t t')
  · obtain ⟨t, t', z⟩ := z
    exact hf t t' z
  · exact e.known.2.1 ((mv ns).known (fun t t' q => z ⟨t, t', q⟩) ▸ q)
end ExactSeeds.Robust.Join.Proof
