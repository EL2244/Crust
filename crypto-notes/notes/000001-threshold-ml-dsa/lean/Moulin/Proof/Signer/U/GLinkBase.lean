import Moulin.Proof.Signer.U.GPlan
import Moulin.Proof.Signer.U.UpBase
import MoulinUnaided.Proof.Box.AlgField
import MoulinUnaided.Proof.Box.AlgRead
import MoulinUnaided.Proof.Box.EndFound
open MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Function Shared.Games Common MoulinUnaided.Box Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem serve_listing {Q Q' σ L α : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → σ → Prog Q R (R' x × σ))
    (add : (x : Q') → R' x → σ → L → L) (p : Prog Q' R' α) (s : σ) (l : L) :
    (fun r => (r.1, r.2.1)) <$> p.serve (Firm.listing h add) (s, l) = p.serve h s := by
  induction p generalizing s l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c s l)
  | ask x k ih =>
    change _ <$> (Firm.listing h add x (s, l) >>= _) = h x s >>= _
    rw [Firm.listing, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2 _)
theorem lifted_under (O : Table) {x : MoulinUnaided.Box.Call G} (t : Trio G) (p : Boxed (x.Reply × Sim G)) :
    (fixed O (lifted t p)).map (fun r => (r.1, r.2.1)) = fixed O (t.1.under p) := by
  rw [← fixed_map, lifted, Duo.under, ← serve_listing _ (fun x v _ => Firm.logged x v) p t.1.2 t.2.2, Functor.map_map,
    Functor.map_map]
  rfl
theorem marginal : Marginal := fun _ O t _ => ⟨lifted_under O t _, lifted_under O t _⟩

theorem adds_post (x : MoulinUnaided.Box.Call G) (y : x.Reply) (s a b : State G) (l : Book) : adds x y s a l = adds x y s b l := by
  cases x <;> try rfl
  rename_i c z
  cases z <;> cases y <;> rfl
theorem lifted_book (O : Table) {x : MoulinUnaided.Box.Call G} (t : Trio G) (p : Boxed (x.Reply × Sim G)) :
    ∀ r ∈ (fixed O (lifted t p)).support, r.2.2.1 = adds x r.1 t.1.1.s t.1.1.s t.2.1 := by
  rw [lifted, fixed_map, PMF.support_map]
  rintro _ ⟨y, -, rfl⟩
  exact adds_post ..
theorem led_plus (O : Table) (D : Duo G) (n : Noises G) (c : ℕ) : (D.plus O n).led c =
    (D.1.s.led c).map fun p => (p.1, (D.known O n p.2.run p.1).wave (nth n p.2.run) p.2) := by
  simp only [State.led, Duo.plus, List.getElem?_map]
  cases D.1.s.requests[c]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some]
    cases e : D.1.s.runs[a.run]? with
    | none => simp [e]
    | some u => by_cases l : MoulinUnaided.Box.lead u.parties = some a.party <;> simp [e, l, Known.wave]
theorem plain : Plain := by
  intro G O D D' n n' x y l
  cases x <;> try rfl
  rename_i c z
  cases z <;> cases y <;> try rfl
  all_goals
    simp only [adds, led_plus]
    cases D.1.s.led c with
    | none => rfl
    | some p =>
      obtain ⟨u, a⟩ := p
      simp only [Option.map_some, Known.wave]
      cases a.attempts <;> simp only [taken, Option.map_map, Option.map_eq_none_iff, Option.isSome_map] <;> rfl

theorem untilU : UntilU := by
  intro G O D x _ F
  cases x
  any_goals exact .inr rfl
  next r j x =>
  suffices h : D.Found ∨ D.1.before D.Valid r j x = D.1.before (fun r d => d = (D.1.told r).d) r j x from
    h.imp_right fun e => by simp only [Sim.answer, Sim.judged, e]
  unfold Sim.before
  cases e : D.1.s.runs[r]? with
  | none => exact .inr rfl
  | some u =>
    simp only [Option.elim]
    split
    swap
    · exact .inr rfl
    next l =>
    suffices h : D.Found ∨ ((D.1.told r).Holds (D.Valid r) u (D.1.s.place r j).seen ↔
        (D.1.told r).Holds (· = (D.1.told r).d) u (D.1.s.place r j).seen) from h.imp_right fun e => by simp only [e]
    have ran := F.runs r u e
    have key {k d dw a} (x : D.Has O k) (of : u.of = k.of) (n) := F.found shifts reads n e l x of (d := d) (dw := dw) (a := a)
    generalize (D.1.s.place r j).seen = L at key
    unfold Told.Holds
    split
    · exact key (ran.batch _ _ rfl) rfl nofun rfl
    · exact .inr Iff.rfl
    · exact (key (ran.hand _ _ _ _ rfl).1 rfl nofun rfl).imp_right (and_congr_right' ·)
    all_goals exact .inr Iff.rfl
theorem foundWins : FoundWins := by
  rintro G O t o ⟨g, hg, k, hk, -, x⟩
  rw [Firm.Above.fixed_verdict, if_pos]
  refine ⟨g, ?_, k, hk, x⟩
  cases o
  · exact hg
  · exact List.mem_append_right _ hg
end Moulin.Proof.FirmUp
