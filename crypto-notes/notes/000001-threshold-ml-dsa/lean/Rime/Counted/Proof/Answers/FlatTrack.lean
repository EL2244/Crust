import Rime.Counted.Proof.Answers.Thin
import Rime.Counted.Proof.Library.Programs.LawSplit
import Rime.Proof.KeyGeneration.KemShape
open Common Cost Rime.Counted.Library.Programs
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Answers
open Classical Common Rime.Keygen
open Rime
open Common (Bytes Out Prog call)
open Rime.Counted.Library.Programs (split split_host)
section
variable {I Q α β γ I' Q' α' I'' Q'' α'' Z Z' T : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type} {RT : T → Type}
inductive Tracks (A : (x : Q') → Prog T RT (R' x) → Prop) (m : (z : Z) → Prog T RT (V z)) : Prog (Q' ⊕ Z) (Two R' V) β → Prog T RT β → Prop
  | ret {a} : Tracks A m (.ret a) (.ret a)
  | draw {δ : Type} {l : PMF δ} {k k'} : (∀ v, Tracks A m (k v) (k' v)) → Tracks A m (.draw l k) (.draw l k')
  | own {z k k'} : (∀ v, Tracks A m (k v) (k' v)) → Tracks A m (.ask (.inr z) k) ((m z).bind k')
  | down {x k k' q} : A x q → (∀ v, Tracks A m (k v) (k' v)) → Tracks A m (.ask (.inl x) k) (q.bind k')
variable {A : (x : Q') → Prog T RT (R' x) → Prop} {m : (z : Z) → Prog T RT (V z)} {p : Prog (Q' ⊕ Z) (Two R' V) β} {q : Prog T RT β}
theorem Tracks.bind {k : β → Prog (Q' ⊕ Z) (Two R' V) γ} {k'} (h : Tracks A m p q) (u : ∀ a, Tracks A m (k a) (k' a)) : Tracks A m (p.bind k) (q.bind k') := by
  induction h with
  | ret => exact u _
  | draw _ ih => exact .draw ih
  | own _ ih => rw [bind_bind]; exact .own ih
  | down e _ ih => rw [bind_bind]; exact .down e ih
theorem Tracks.side : ∀ p : Prog Z V β, Tracks A m (p.via fun y => Common.call (R := Two R' V) (Sum.inr y)) (p.via m)
  | .ret _ => .ret | .draw _ k => .draw fun v => side (k v) | .ask _ k => .own fun v => side (k v)
theorem Tracks.call {x : Q'} {q} (e : A x q) : Tracks A m (Common.call (R := Two R' V) (.inl x)) q := by
  have := Tracks.down (m := m) (k := .ret) (k' := .ret) e fun _ => .ret
  rwa [Sim.bind_ret] at this
theorem Tracks.above {g : (x : Q') → Prog T RT (R' x)} (e : ∀ x, A x (g x)) : ∀ p : Prog Q' R' β, Tracks A m (p.via fun y => Common.call (R := Two R' V) (Sum.inl y)) (p.via g)
  | .ret _ => .ret | .draw _ k => .draw fun v => above e (k v) | .ask x k => .down (e x) fun v => above e (k v)
theorem Tracks.through {route : (z : Z) → Prog Z' V' (V z)} {m' : (z : Z') → Prog T RT (V' z)} (h : Tracks A (fun z => (route z).via m') p q) :
    Tracks A m' (p.via (Library.Programs.through route)) q := by
  induction h with
  | ret => exact .ret
  | draw _ ih => exact .draw ih
  | own _ ih => exact (side _).bind ih
  | down c _ ih => exact .down c ih
theorem Tracks.right {m₂ : (z : Z' ⊕ Z) → Prog T RT (Two V' V z)} (h : Tracks A (fun z => m₂ (.inr z)) p q) : Tracks A m₂ (Common.right p) q := by
  induction h with
  | ret => exact .ret
  | draw _ ih => exact .draw ih
  | own _ ih => exact .own ih
  | down c _ ih => exact .down c ih
theorem Tracks.eq {p q : Prog (Q' ⊕ Z) (Two R' V) β} (h : Tracks (fun x q => q = Common.call (R := Two R' V) (.inl x)) (fun z => Common.call (.inr z)) p q) : p = q := by
  induction h with
  | ret => rfl
  | draw _ ih => exact congrArg _ (funext ih)
  | own _ ih => exact congrArg _ (funext ih)
  | down c _ ih => subst c; exact congrArg _ (funext ih)
theorem map_map (f : β → γ) (g : γ → α) (q : Prog T RT β) : g <$> f <$> q = (fun a => g (f a)) <$> q := bind_bind ..
theorem via_map' {Q₁ : Type} {R₁ : Q₁ → Type} (g : (x : Q₁) → Prog T RT (R₁ x)) (f : β → γ) : ∀ p : Prog Q₁ R₁ β, (f <$> p).via g = f <$> p.via g
  | .ret _ => rfl | .draw _ k => congrArg _ (funext fun v => via_map' g f (k v))
  | .ask x k => (congrArg _ (funext fun v => via_map' g f (k v))).trans (bind_bind ..).symm
theorem right_map {V₀ : Z' → Type} (f : β → γ) : ∀ p : Prog (Q' ⊕ Z) (Two R' V) β, right (V₀ := V₀) (f <$> p) = f <$> right p
  | .ret _ => rfl | .draw _ k | .ask (.inl _) k | .ask (.inr _) k => congrArg _ (funext fun v => right_map f (k v))
def Gives (L : Layer I R α I' R' α') (s : L.σ) (A : (x : Q') → Prog T RT (R' x) → Prop) (m : (z : L.Z) → Prog T RT (L.V z)) (x : Q) (q : Prog T RT (R x)) : Prop :=
  ∃ p, L.host x s = (·, s) <$> p ∧ Tracks A m p q
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {A'' : (x : Q'') → Prog T RT (R'' x) → Prop}
theorem Tracks.inner {m : (z : Z ⊕ L'.Z) → Prog T RT (Two V L'.V z)} {s : L'.σ} {p : Prog (Q' ⊕ Z) (Two R' V) β} {q}
    (h : Tracks (Gives L' s A'' fun z => m (.inr z)) (fun z => m (.inl z)) p q) : ∃ p', p.serve (L'.inner V) s = (·, s) <$> p' ∧ Tracks A'' m p' q := by
  induction h with
  | ret => exact ⟨_, rfl, .ret⟩
  | @draw δ l _ _ _ ih => choose f a b using ih; exact ⟨.draw l f, congrArg _ (funext a), .draw b⟩
  | @own z _ _ _ ih => choose f a b using ih; exact ⟨.ask (.inr (.inl z)) f, congrArg _ (funext a), .own b⟩
  | @down x k k' q c _ ih =>
    choose f a b using ih
    obtain ⟨p₀, e, t⟩ := c
    refine ⟨(Common.right p₀).bind f, ?_, (Tracks.right t).bind b⟩
    rw [Prog.serve]
    change (Common.right (L'.host x s)).bind _ = _
    rw [e, right_map]
    exact (bind_bind ..).trans ((congrArg _ (funext a)).trans (bind_bind ..).symm)
theorem Gives.comp {m : (z : L.Z ⊕ L'.Z) → Prog T RT (Two L.V L'.V z)} {s : L.σ × L'.σ} {x q}
    (h : Gives L s.1 (Gives L' s.2 A'' fun z => m (.inr z)) (fun z => m (.inl z)) x q) : Gives (L.comp L') s A'' m x q := by
  obtain ⟨p, e, t⟩ := h
  obtain ⟨p'', e'', t''⟩ := t.inner
  refine ⟨p'', ?_, t''⟩
  change (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = _
  have sm : ∀ (p : Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (u : L'.σ), ((·, s.1) <$> p).serve (L'.inner L.V) u =
      (fun r => ((r.1, s.1), r.2)) <$> p.serve (L'.inner L.V) u := fun p => by
    induction p with
    | ret => exact fun _ => rfl
    | draw l k ih => exact fun u => congrArg _ (funext fun v => ih v u)
    | ask y k ih => exact fun u => (congrArg (L'.inner L.V y u).bind (funext fun r => ih r.1 r.2)).trans (bind_bind ..).symm
  rw [e, sm, e'', map_map, map_map]; rfl
theorem Gives.limited {o N d} {m : (z : L.Z) → Prog T RT (L.V z)} {s : ℕ × L.σ} {x q} (e : o x) (h : Gives L s.2 A m x q) : Gives (_root_.Cost.limited L o N d) s A m x q := by
  obtain ⟨p, e', t⟩ := h
  exact ⟨p, by dsimp only; rw [if_pos e, e', map_map], t⟩
theorem Gives.split {ν : (z : Z') → PMF (V' z)} {route : (z : L.Z) → Prog Z' V' (L.V z)} {m' : (z : Z') → Prog T RT (V' z)} {s x q}
    (h : Gives L s A (fun z => (route z).via m') x q) : Gives (Library.Programs.split L ν route) s A m' x q :=
  let ⟨p, e, t⟩ := h; ⟨_, by rw [split_host, e, via_map'], t.through⟩
end

variable (x : Caps) {I' Q' α' : Type} {R' : Q' → Type}
abbrev piece (z : Piece) : Low x R' (z.Ans x.L) := call (R := Two R' (Piece.Ans x.L)) (.inr z)
abbrev Below' (y : Q') (q : Low x R' (R' y)) : Prop := q = call (R := Two R' (Piece.Ans x.L)) (.inl y)
variable {x}
theorem fat_of {X : Chain x I' R' α'} [m : Merges x X.V] {at₀ t y q}
    (h : Gives X t.1 (Below' x) (fun z => (m.get z <$> call (R := Piece.Ans x.L) (m.at' z)).via (piece x)) (.inl (x.C.sort y)) q) :
    fat x X at₀ t (.inr y) = .ask (.inr (.str y)) fun o => (fun r => x.C.fill (x.C.sort y) r o) <$> q := by
  obtain ⟨p, e, u⟩ := Gives.split (ν := Piece.law x.L) h
  rw [fat]; refine congrArg _ (funext fun o => ?_)
  rw [e, u.eq]; exact map_map ..
theorem up_gives {T : Type} {RT : T → Type} {r s z} {A : (y : Keygen.Op x.T) → Prog T RT y.Reply → Prop} {m q} (h : A (.pub z) q) : Gives (upChain x r) s A m (.inl z) q :=
  .comp (.limited rfl ⟨.ask (Sum.inl (Rime.Call.ora z)) .ret, rfl, Tracks.call (x := Rime.Call.ora z)
    (Gives.limited rfl ⟨.ask (Sum.inl (Keygen.Op.pub z)) .ret, rfl, Tracks.call (x := Keygen.Op.pub z) h⟩)⟩)
def prfSeen {r i} (t : (prfChain x r i).σ × Wide.Patch) : Seen x := ⟨t.1.1.2.2.data, none, fun _ => none, none, fun _ => none⟩
def latSeen {r} (t : ((latChain x r).σ × ℕ × Core.State) × Wide.Patch) : Seen x :=
  ⟨t.1.1.1.1.2.2.1.data, t.1.1.1.2.2.group.map (·.gid), t.1.1.1.2.2.cells, t.1.2.2.g, t.1.2.2.set⟩
theorem ask_low (b : Box' x.T) (below : Bytes → Low x R' Out) (s : Seen x) (e : s.d = b.data) (z : Ora x.T) :
    hostOf false s below z = own ((ask (G := x.G) x.U x.dl 10 (b.data.box x.T) z).via (boxWay x false)) := by
  rw [← e]; cases z; exacts [rfl, rfl, congrArg own (Sim.bind_ret _).symm, congrArg own (Sim.bind_ret _).symm]
theorem own_via {α : Type} {Z : Type} {V : Z → Type} (p : Prog Z V α) (g : (z : Z) → Own x (V z)) : p.via (fun z => own (R' := R') (g z)) = own (p.via g) := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    have vb : ∀ {β : Type} (q : Own x β) (k : β → Own x α), own (R' := R') (q.bind k) = (own q).bind fun a => own (k a) := fun q k => by
      induction q with
      | ret => rfl
      | draw l f ih => exact congrArg _ (funext ih)
      | ask y f ih => exact congrArg _ (funext ih)
    exact (congrArg _ (funext ih)).trans (vb ..).symm
theorem side_own {α Z Q₁ : Type} {V : Z → Type} {R₁ : Q₁ → Type} {A} (p : Prog Z V α) (g : (z : Z) → Own x (V z)) :
    Tracks (R' := R₁) A (fun z => own (R' := R') (g z)) (p.via fun y => call (R := Two R₁ V) (Sum.inr y)) (own (p.via g)) := own_via p g ▸ .side p
theorem fat_prf {r i} (at₀ t y) (below : Bytes → Low x Use.Ans Out) : fat x (prfChain x r i) at₀ t (.inr y) = fatOf false (prfSeen t) below y := by
  refine fat_of (.comp (.comp (up_gives (Gives.limited rfl (.split ⟨kemSide (ask (G := x.G) x.U x.dl 10 (t.1.1.2.2.data.box x.T) _), ?_, ?_⟩)))))
  · exact (via_map' ..).trans (congrArg _ (Kem.route_ten _ _))
  · rw [ask_low t.1.1.2.2 below _ rfl, ← own_via]; exact .side _
theorem fat_kem {r j m} (at₀ t y) : fat x (kemChain x r j m) at₀ t (.inr y) =
    .ask (.inr (.str y)) fun o => (fun a => x.C.fill (x.C.sort y) a o) <$> own (oraWay x false (x.C.sort y)) := by
  refine fat_of (.comp (.comp (up_gives (Gives.limited rfl (.split ⟨kemSide (call (R := Below x.T) (.inl (x.C.sort y))), ?_, ?_⟩)))))
  · exact congrArg (fun p => (kemSide ((·, t.1.1.2.2) <$> p)).via toPairing) (Kem.ask_three _ _)
  · have := Tracks.side (A := Gives (pairL x j m) t.1.2 (Below' x) fun z => piece x z) (m := fun z => own (boxWay x false z)) (call (R := Below x.T) (.inl (x.C.sort y)))
    change Tracks _ _ _ (Prog.bind (own (oraWay x false _)) .ret) at this
    rw [Sim.bind_ret] at this; exact this
theorem lat_gives {r} {s : (latChain x r).σ} {b : Core.State} {below : Bytes → Low x R' Out} {A : (y : Core.Call (.cells x.ρ.t)) → Low x R' y.Reply → Prop} {n P}
    (h : ∀ y, A (.f y) ((Core.read b.g b.set y).via below)) {m} (e : ∀ z, m (.inl (.inl (.inr z))) = piece x z) (e' : ∀ z, m (.inl (.inr z)) = piece x z) (z) :
    Gives (latChain x r) s A m (.inl z) (hostOf true (latSeen ((s, n, b), P)) below z) := by
  refine .comp (.comp (.comp (up_gives (Gives.limited rfl (.split ⟨answerOf (G := x.G) x.U x.dl s.1.1.2.2.1.data z, rfl, ?_⟩)))))
  simp only [e, e']
  cases z with
  | h p => exact side_own _ _
  | a p => exact side_own _ _
  | f y => exact Tracks.call (x := Dealt.Call.f y) (Gives.limited rfl (.split ⟨Share.fips y, rfl, Tracks.call (x := Sums.Call.f y)
      (Gives.limited rfl ⟨.ask (Sum.inl (Core.Call.f y)) .ret, rfl, Tracks.call (x := Core.Call.f y) (h y)⟩)⟩))
  | s p =>
    refine Tracks.call (x := Dealt.Call.s p) (Gives.limited rfl (.split ⟨Share.reads Share.side true s.1.2.2.cells p, rfl, ?_⟩))
    have : Share.reads Share.side true s.1.2.2.cells p = (Share.reads call true s.1.2.2.cells p).via Share.side := by
      cases p <;> try rfl
      simp only [Share.reads]; cases s.1.2.2.cells _ <;> rfl
    rw [this]; exact side_own _ _
theorem fat_key {r} (at₀ t y) : fat x (keyChain x r) at₀ t (.inr y) = fatOf true (latSeen t) (fun y => own (oraWay x false (.f y))) y :=
  fat_of (.comp (lat_gives (b := t.1.2.2) (n := t.1.2.1) (P := t.2) (fun y => Gives.limited rfl (.split ⟨Hop.lower (Core.read t.1.2.2.g t.1.2.2.set y), via_map' .., .side _⟩))
    (fun _ => rfl) (fun _ => rfl) _))
theorem fat_sis {r} (at₀ t y) : fat x (sisChain x r) at₀ t (.inr y) = fatOf true (latSeen t) (fun y => call (R := Two (fun _ : Bytes => Out) (Piece.Ans x.L)) (.inl y)) y :=
  fat_of (.comp (lat_gives (b := t.1.2.2) (n := t.1.2.1) (P := t.2) (fun y => Gives.limited rfl ⟨Core.upper (Core.read t.1.2.2.g t.1.2.2.set y), via_map' ..,
    Tracks.above (A := Below' x) (fun _ => rfl) _⟩) (fun _ => rfl) (fun _ => rfl) _))
end Rime.Counted.Answers
