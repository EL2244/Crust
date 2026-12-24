import Graupel.Keygen.Links.Proof.SplitMany
import MoulinUnaided.Proof.Active.Board
import MoulinUnaided.Proof.Active.EngineForgets
/-! # One table by side and input is two tables, for the engine's rounds and for the later rounds -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Channels Common.Threshold
open MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Top Crs Tossed)
open Program (rest rules)
open Cut (session)
namespace Split
section
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Γ : EngineWire.Suite G} (Φ : Wider Γ) (L : Limits) (ρ : Moulin.Engine.Rules G) (s : Crs G)
theorem lines_inner {x : F.Q} (hx : ¬ F.outer x) (w) : Named.lines Φ ρ L s (.inl (.base x)) w = pure (none, w) := by
  have g (h : EngineWire.Held Γ) : Named.ground ρ s (.inl (.inl (.base x))) h = pure (none, h) := by
    rw [Named.ground, parties, Moulin.Engine.answer, if_neg hx]; rfl
  show _ <$> ((_ <$> ((Named.ground ρ s (.inl (.inl (.base x))) _).bind _)).bind _) = _
  rw [g]; rfl
/-- Calls of the network that leave the later rounds alone and name a reader of the pair. -/
def Apart : Top F ⊕ Read G → Prop | .inl (.base _) => False | .inl _ => True | .inr y => ∃ i, y.1 = some i ∧ fitE y
theorem near_lines {y : Move F Γ ⊕ Small Γ} (hy : ∀ x, y ≠ .inl (.base x)) (w) : Near Apart (Named.lines Φ ρ L s y w) := by
  refine (Near.of_calls (Active.calls_lines Φ L ρ s (e := (· matches .base _)) (fun _ _ => rfl) (fun _ _ => rfl) hy w)).both
    (.of_calls (forgets _ _ _ Φ ρ L s y w).2.law) ?_
  rintro ((_ | _ | _) | ⟨o, x⟩) a b
  · cases a
  · trivial
  · trivial
  have e : (session x).2 = x.handle.2 := by rcases x with (_ | _) | _ <;> rfl
  obtain ⟨lt, ho⟩ : x.handle.2.1 < x.handle.2.2 ∧ (o = some x.handle.2.1 ∨ o = some x.handle.2.2) := not_not.1 (of_decide_eq_false b)
  rw [← e] at lt ho
  rcases ho with rfl | rfl
  exacts [⟨_, rfl, lt.ne, fun _ h => .inl (Option.some.inj h).symm⟩, ⟨_, rfl, lt.ne, fun _ h => .inr (Option.some.inj h).symm⟩]
end
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {c rd : Side J → Prop} (L : Limits) (n : ℕ) (s : Crs (Program.setup T N C R))

variable (J loads F Q) in
abbrev game := (rest (many J.late T N C loads F Q) T N C R).after Program.layout
variable (J F) in
abbrev Above := Runs J F × Tossed (Program.setup T N C R)
def Both (c rd : Side J → Prop) (k k' : Above J F) : Prop := Later c rd k.1 k'.1 ∧ k.2 = k'.2
abbrev host {X : Type} := Named.host (RX := fun _ : X => Unit) J.wider (rules T N C R n) L s (game J loads F Q)
theorem host_base {X : Type} (x : Among J.late T N F) (w) (k : Above J F) : host (X := X) (loads := loads) (Q := Q) L n s (.inl (.inl (.base (.inl x)))) (w, k) =
    (fun r => (some r.1, w, r.2, k.2)) <$> ((many J.late T N C loads F Q).answer x k.1).via fun y => .ask (.inl y) .ret := by
  show _ <$> (Named.lines _ _ L s _ w).serve _ k = _
  rw [Active.lines_base (F := J.face loads F Q) (x := .inl x) _ _ _ _ rfl]
  show _ <$> (Prog.via _ (_ <$> _) >>= _) = _
  erw [via_map, bind_map_left, _root_.map_bind]
  rfl
theorem host_inner {X : Type} (x) (w) (k : Above J F) : host (X := X) (loads := loads) (Q := Q) L n s (.inl (.inl (.base (.inr x)))) (w, k) =
    pure (none, w, k) := by
  show _ <$> (Named.lines _ _ L s _ w).serve _ k = _
  rw [lines_inner (F := J.face loads F Q) (x := .inr x) _ _ _ _ nofun]; rfl
theorem atop_high (x) (k k' : Above J F) (hx : Apart x) (h : Both c rd k k') : High c rd (fun r r' => r.1 = r'.1 ∧ Both c rd r.2 r'.2)
    (Named.atop (RX := fun _ => Unit) (game J loads F Q) x k) (Named.atop (RX := fun _ => Unit) (game J loads F Q) x k') := by
  rcases x with (_ | _ | ⟨v, e⟩) | ⟨o, x⟩
  · exact hx.elim
  · exact Low.high (Along.same (.sample _) fun _ => ⟨rfl, h⟩)
  · refine Low.high (.ite (fun _ => Along.map (P := fun r r' => r.1 = r'.1 ∧ Later c rd r.2 r'.2) ?_ fun _ _ q => ?_) fun _ => .pure ⟨rfl, h⟩)
    exacts [Along.map (enter_low _ h.1) fun _ _ q => ⟨rfl, q⟩, ⟨rfl, q.2, h.2⟩]
  · obtain ⟨i, rfl, f⟩ := hx
    exact Along.same (read_step f) fun _ => ⟨rfl, h⟩
def Plainly (y : Move (J.face loads F Q) J.engine ⊕ Small J.engine) : Prop := ∀ s x, y = .inl (.base (.inl (.within s x))) → ¬ IsBegin x
theorem move_high {y} (hy : Plainly y) (w) {k k' : Above J F} (h : Both c rd k k') :
    High c rd (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Both c rd r.2.2 r'.2.2)
      (host (loads := loads) (Q := Q) L n s (.inl y) (w, k)) (host (loads := loads) (Q := Q) L n s (.inl y) (w, k')) := by
  by_cases b : ∃ x, y = .inl (.base x)
  · obtain ⟨x | x, rfl⟩ := b
    · rw [host_base, host_base]
      exact (many_low (fun s y e => hy s y (e ▸ rfl)) h.1).high.map fun _ _ q => ⟨congrArg some q.1, rfl, q.2, h.2⟩
    · rw [host_inner, host_inner]; exact .pure ⟨rfl, rfl, h⟩
  · exact (Along.serve atop_high (near_lines _ L _ s (fun x e => b ⟨x, e⟩) w) h).map fun _ _ q => ⟨congrArg (·.1) q.1, congrArg (·.2) q.1, q.2⟩
theorem relabel_plain {y} (hy : Plainly (loads := loads) (F := F) (Q := Q) y) (c : Side J → Prop) :
    relabel (.inl y) c = .ask (.inl y) fun r => .ret (r, c) := by
  rcases y with ((((_ | _ | ⟨_, _ | _ | _ | ⟨_, _ | _⟩⟩) | _)) | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact (hy _ _ rfl trivial).elim

variable (J F) in
abbrev Net := EngineWire.Whole J.engine × Above J F
def Inv (t : Net J F) (u : Left J) (t' : (Side J → Prop) × Net J F) (v : Right J) : Prop :=
  t.1 = t'.2.1 ∧ ∃ rd, Both t'.1 rd t.2 t'.2.2 ∧ Tied t'.1 rd u v
def relabelled (x) (t : (Side J → Prop) × Net J F) := (fun r => (r.1.1, r.1.2, r.2)) <$> (relabel x t.1).serve (host (loads := loads) (Q := Q) L n s) t.2
theorem step (x) (t : Net J F) (u) (t' : (Side J → Prop) × Net J F) (v) (hx : foreign x = false) (i : Inv t u t' v) :
    Cp (fun r r' => r.2.1.late ∨ r.1.1 = r'.1.1 ∧ Inv r.1.2 r.2 r'.1.2 r'.2) (lawWith left (host (loads := loads) (Q := Q) L n s x t) u)
      (lawWith right (relabelled L n s x t') v) := by
  obtain ⟨w, k⟩ := t; obtain ⟨c, _, k'⟩ := t'; obtain ⟨rfl, rd, h, i⟩ := i
  rcases x with y | z
  swap
  · show Cp _ (PMF.bind (.pure _) _) (PMF.bind (.pure _) _)
    rw [PMF.pure_bind, PMF.pure_bind]
    refine Coupled.pure ?_
    exact (Classical.em (u.1.read z)).imp .inr fun q => ⟨rfl, rfl, rd, ⟨h.1.cuts fun a => q (i.grows z a), h.2⟩, i.cuts z⟩
  by_cases hy : Plainly y
  · have e : relabelled (loads := loads) (Q := Q) L n s (.inl y) (c, w, k') = (fun r => (r.1, c, r.2)) <$> host L n s (.inl y) (w, k') := by
      rw [relabelled, relabel_plain hy]; exact (_root_.map_bind ..).trans (bind_pure_comp ..)
    exact e ▸ cp_map_right ((move_high L n s hy w h u v i).imp fun _ _ q => .inr ⟨q.1.1, q.1.2.1, rd, q.1.2.2, q.2⟩)
  simp only [Plainly, not_forall, not_not] at hy
  obtain ⟨m, x, rfl, hy⟩ := hy
  rcases x with _ | _ | _ | ⟨j, ⟨name, past, names, keys⟩ | _⟩ <;> try exact hy.elim
  obtain rfl : names = fun _ => some j := not_not.1 (of_decide_eq_false hx)
  have e : relabelled (loads := loads) (Q := Q) L n s (.inl (.inl (ordered J loads F Q m j (.begin name past (fun _ => some j) keys)))) (c, w, k') =
      (fun r => (r.1, c, r.2)) <$> host L n s (.inl (.inl (ordered J loads F Q m j (.begin name past (mark c name j) keys)))) (w, k') :=
    (_root_.map_bind ..).trans (bind_pure_comp ..)
  have := many_grow (loads := loads) (Q := Q) m j name past keys h.1 u v i
  replace this := (law_left ..).symm ▸ (law_right ..).symm ▸ this
  refine e ▸ cp_map_right ((host_base ..).symm ▸ (host_base ..).symm ▸ cp_map_left (cp_map_right (this.imp ?_)))
  exact fun _ _ ⟨rd', _, q, i⟩ => .inr ⟨congrArg some q.1, rfl, rd', ⟨q.2, h.2⟩, i⟩
theorem constants_high : High c rd Eq (constants (G := Program.setup T N C R)) constants :=
  .seq (.via (fun | .hash _ => .pure rfl | .gauss .. => .sample _ | .pick _ => .sample _) _) fun _ => .seq (.sample _) fun _ => .pure rfl
attribute [local irreducible] constants
theorem opened_eq {X : Type} (A : Player J loads F Q fun _ : X => Unit) : Cut.opened J.wider (rules T N C R n) L (game J loads F Q) A =
    constants >>= fun s => (A ((), s)).serve (host L n s) (Program.Fixed.start L s, (J.late.neN.default, []), []) >>= fun r =>
      (· = true) <$> ((decide ·) <$> (many J.late T N C loads F Q).last r.1 r.2.2.1).via fun y => .ask (.inl y) .ret := rfl
theorem whole (B : Cutting J loads F Q) (hB : ∀ y, Law.Calls foreign (B y) 0) :
    Cp (fun r r' => r.2.1.late ∨ r.1 = r'.1 ∧ (r'.2.1.late → r.2.1.late))
      (lawWith left (Cut.opened J.wider (rules T N C R n) L (game J loads F Q) B) .init)
      (lawWith right (Cut.opened J.wider (rules T N C R n) L (game J loads F Q) fun y => Prod.fst <$> (B y).serve relabel fun _ => False) .init) := by
  rw [opened_eq, opened_eq]
  refine Cp.seq (constants_high _ _ tied_init) ?_
  rintro ⟨s, u⟩ ⟨_, v⟩ ⟨rfl, i⟩
  have stays (y) (u : Left J) (l : u.1.late) (r) (hr : r ∈ (left y u).support) : r.2.1.late := (left_grows y u r hr).1 l
  dsimp only
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  refine Cp.seq (serve_until (k' := relabelled L n s) (I := Inv) stays (step L n s) (.of_calls (hB _))
    ⟨rfl, _, ⟨⟨rfl, .nil⟩, rfl⟩, i⟩) ?_
  rintro ⟨⟨a, t⟩, u⟩ ⟨⟨_, t'⟩, v⟩ (l | ⟨rfl, -, rd, h, i⟩)
  · exact cp_left _ fun r hr _ => .inl (lawWith_inv stays _ l r hr)
  · exact (Along.same (P' := Eq) (Low.high (Along.same (P' := Eq) (last_low (Q := Q) a h.1) fun _ => rfl)) (fun _ => rfl) u v i).imp
      fun _ _ q => .inr ⟨q.1, q.2.late⟩
end Split

theorem splits : Splits := fun T N C R J loads E F Q L n B hB => by
  have e : sided L n B = (Cut.opened J.wider (rules T N C R n) L (Split.game J loads F Q) B).via Split.route :=
    congrArg (Prog.via · _) (funext fun y => by rcases y with (_ | _ | _) | _ | _ <;> rfl)
  have e' : (Split.game J loads F Q).ν = Split.Z.dist := funext fun z => by cases z <;> rfl
  rw [e, Cut.chance, e']
  refine (Split.left_pr _).trans_le ((ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_).trans_eq (Split.right_pr _).symm)
  refine (Split.whole L n B hB _ _ (fun _ => ind_le_one _) fun r r' q => ind_mono fun w => ?_).trans_eq (by rw [one_mul, add_zero])
  obtain ⟨a, b⟩ := q.resolve_left w.2
  exact ⟨a ▸ w.1, fun l => w.2 (b l)⟩
end Graupel.Keygen.Links
