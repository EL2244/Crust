import Moulin.Proof.Chain.GateInst
import MoulinUnaided.Proof.Shared.OneSideCarry
import MoulinUnaided.Proof.Whole.Committees.KemHost
import MoulinUnaided.Proof.Whole.Committees.MarkRingServe
import MoulinUnaided.Proof.Whole.Committees.MarkRingTop
import MoulinUnaided.Proof.Whole.Committees.MarkTake
import MoulinUnaided.Proof.Whole.Flat.MarkTake
open Common Common.Hop Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise.KemCode.Shut MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Real.Carry
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.Pairwise (Net Sight Kinds Prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Up Hosts Notes Public Drawn Above inside atopHost atop_host quiet_layer)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits refused inside_serve)
open MoulinUnaided.Whole.Pairwise.KemCode (via_eval via_via)
open MoulinUnaided.Whole.Pairwise.KemCode.Shut (shut shut_via serve_congr makes_less fixed_can can_fixed)
open MoulinUnaided.Whole.Pairwise.Ring (leaves_via)
open MoulinUnaided.Whole.Parts.Called.Carry (same_law)
open MoulinUnaided.Whole.Parts.Sizes.Side.Carry (atop_shut)
open MoulinUnaided.Whole.Real.Mark (over_host)
open MoulinUnaided.Whole.Committees.Ring (can_right)
open _root_.Common (Layer Nothing)
open Common.Hop (raise)
open Common.Hop (eval via_map via_serve)
open Moulin.Proof.Box (X)

variable {G : Box.Setup} {α β : Type} {l : Places} {k : Kit G} {last : α → Box.State G → X Bool}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing
theorem typed_plain (z) : NoDraw (typed l k last z) := by
  rcases z with (_ | _ | _) | _
  all_goals first | exact Real.Wide.noDraw_each fun _ => Real.Wide.noDraw_each fun _ _ => trivial | exact fun _ => trivial
variable (l k last) in
abbrev hostAt (K ora) := atopHost (R' := Nothing) K k.nb (through k.base) (digests l k last) (seen l k last) 0 ora
section
variable (g : (z : (linked l k last).Z) → (linked l k last).V z)
def read : (z : (digests l k last).Z ⊕ Ora k.N (chained (eng G) (Item G) Long (Vec 5 Common.Fq) Long)) →
    Two (digests l k last).V Ora.Reply z
  | .inl z => eval (fun y => g (.inl y)) (typed l k last z) | .inr y => g (.inr y)
def upper : (y : Empty ⊕ (linked l k last).Z) → Two Nothing (linked l k last).V y | .inl e => e.elim | .inr z => g z
def lower : (y : Empty ⊕ (digests l k last).Z ⊕ Ora k.N (chained (eng G) (Item G) Long (Vec 5 Common.Fq) Long)) →
    Two Nothing (Two (digests l k last).V Ora.Reply) y
  | .inl e => e.elim | .inr z => read g z
theorem shut_upper (q : Prog _ _ β) : Pairwise.KemCode.Shut.shut g (raise q) = Pairwise.KemCode.Shut.shut (upper g) q := shut_via (fun | .inl e => e.elim | .inr _ => rfl) q
theorem shut_lower (q : Prog _ _ β) : Pairwise.KemCode.Shut.shut (read g) (raise q) = Pairwise.KemCode.Shut.shut (lower g) q := shut_via (fun | .inl e => e.elim | .inr _ => rfl) q
theorem shut_code (q : Prog (Empty ⊕ (digests l k last).Z) (Two Nothing (digests l k last).V) β) :
    Pairwise.KemCode.Shut.shut (upper g) (inside (R' := Nothing) (closed (code l k last)) (Hop.lower ((raise q).via (typed l k last)))) =
      Pairwise.KemCode.Shut.shut (lower g) (inside (R' := Nothing) (digests l k last) q) :=
  (shut_via (g' := fun y => g (.inl y)) (fun _ => rfl) _).trans ((congrArg _ (raise_lower _)).trans
    ((shut_via (g' := fun z => read g (.inl z)) (fun z => via_eval _ (typed_plain z) fun _ => rfl) _).trans
      (shut_via (fun _ => rfl) _).symm))
theorem shut_host {x : Up (net l k last) k.N} (hx : ∀ y, x = .ora y → Plain l k last y) (K ora t) : ∃ ora',
    Pairwise.KemCode.Shut.shut g (raise (atopHost (R' := Nothing) K k.nb (through k.base) (closed (code l k last)) (seen l k last)
      0 ora x t)) = Pairwise.KemCode.Shut.shut (read g) (raise (hostAt l k last K ora' x t)) := by
  refine ⟨fun d z => (Pairwise.KemCode.Shut.shut (upper g) (ora d z)).via fun e => e.elim, (shut_upper g _).trans (Eq.trans ?_ (shut_lower g _).symm)⟩
  refine atop_shut (Λ := closed (code l k last)) (ok := Plain l k last) (B := net l k last) (S := seen l k last)
    (ν' := (digests l k last).ν) (f' := (digests l k last).first) (h' := (digests l k last).host)
    (l' := (digests l k last).last) (r := upper g) (r' := lower g) (fun c z hc => ?_) (fun y _ => ?_) (fun d z => ?_) hx t
  · exact (congrArg (fun p => Pairwise.KemCode.Shut.shut (upper g) (inside (closed (code l k last)) (Hop.lower p))) (if_pos hc)).trans (shut_code g _)
  · obtain ⟨_, _ | _⟩ := y
    exacts [⟨trivial, fun _ => ⟨nofun, fun _ => trivial⟩⟩, ⟨⟨nofun, fun _ => trivial⟩, fun _ => ⟨nofun, fun _ => trivial⟩⟩]
  · exact ((Pairwise.KemCode.via_via ..).trans ((congrArg (Prog.via · _) (funext fun e : Empty => e.elim)).trans (Mark.via_self _))).symm
end
theorem can_then {Z γ : Type} {V : Z → Type} {ν} {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {f : β → Prog _ _ γ} {a}
    (h : Can ν (raise (p >>= f)) a) : ∃ b, Can ν (raise (f b)) a :=
  let ⟨b, _, h⟩ := Can.bind (p := raise p) (f := fun b => raise (f b)) ((congrArg (Can ν · a) (Hop.via_bind ..)).mp h)
  ⟨b, h⟩
theorem can_plain {x : Up (net l k last) k.N} (hx : ∀ y, x = .ora y → Plain l k last y) {t y}
    (h : Can (linked l k last).ν (raise ((linked l k last).host (.inl x) t)) y) :
    y = (refused x, t) ∨ ∃ K ora, Can (Pairwise.OnHosts.sides (digests l k last)) (raise (hostAt l k last K ora x t)) y := by
  by_cases fits : Fits x
  swap
  · rw [show (linked l k last).host (.inl x) t = pure (refused x, t) from if_neg fits] at h
    exact .inl h.pure
  rw [show (linked l k last).host (.inl x) t = _ >>= _ from if_pos fits] at h
  obtain ⟨K, h⟩ := can_then h
  erw [atop_host] at h
  obtain ⟨g, h⟩ := can_fixed h
  obtain ⟨ora, e⟩ := shut_host g hx K _ t
  exact .inr ⟨K, ora, fixed_can (same_law e h)⟩
theorem can_linked {x t y} (h : Can (linked l k last).ν (raise ((linked l k last).host x t)) y) : y.2 = t ∨
    ∃ K ora x' r, Can (Pairwise.OnHosts.sides (digests l k last)) (raise (hostAt l k last K ora x' t)) r ∧ y.2 = r.2 := by
  rcases x with x | z
  swap; · exact .inl (h.leaves (P := (·.2 = t)) (leaves_via (Parts.Called.Carry.leaves_still _ t) _))
  by_cases hx : ∀ y, x = .ora y → Plain l k last y
  · exact (can_plain hx h).imp (congrArg Prod.snd) fun ⟨K, ora, h⟩ => ⟨K, ora, x, y, h, rfl⟩
  obtain ⟨c, hc⟩ := not_forall.1 hx
  obtain ⟨rfl, no⟩ := Classical.not_imp.1 hc
  rw [Setting.Answers.keyed_ora, show (code l k last).host c _ = _ from if_neg no] at h
  refine .inl (h.leaves (P := (·.2 = t)) (leaves_via ?_ _))
  split_ifs <;> exact rfl

theorem of_host {x t y} (h : Can (game l k last).ν (raise ((game l k last).host x t)) y) : y.2.2 = t.2 ∨
    ∃ K ora x' r, Can (Pairwise.OnHosts.sides (digests l k last)) (raise (hostAt l k last K ora x' t.2)) r ∧ y.2.2 = r.2 := by
  rcases over_host l k last (linked l k last) x t with ⟨a, u, e⟩ | ⟨x', f, -, e⟩ <;> erw [e] at h
  · cases h.pure; exact .inl rfl
  · obtain ⟨r, hr, rfl⟩ := (raise_map _ _ ▸ h).map
    exact can_linked (can_right hr)
theorem of_last {a t b} (h : Can (game l k last).ν (raise ((game l k last).last a t)) b) :
    ∃ b', Can (digests l k last).ν (raise ((digests l k last).last a t.2.2.2.2.1)) b' ∧ (b' || t.2.2.2.2.2.lost) = b := by
  have h' : Can (linked l k last).ν (raise ((linked l k last).last a t.2)) b := can_right h
  obtain ⟨b', h1, e⟩ := (raise_map _ _ ▸ h').map
  have h2 := Ring.can_inside (Λ := closed (code l k last)) h1
  exact ⟨b', Real.Wide.can_via typed_plain ((congrArg (Can _ · b') (raise_lower _)).mp h2), e⟩
variable (l k last) in
def opening (d : Pairwise.OnHosts.Drawn k.N) : (game l k last).σ :=
  ((d.pk, []), d, .init, d.pk, (d.pk, ⟨[], ∅, fun x => ((.empty, fun _ => []), (family l k last).Λ.init x)⟩), .empty)
theorem of_first {y} (h : Can (game l k last).ν (raise ((game l k last).first ())) y) : ∃ d, y.2 = opening l k last d := by
  refine h.leaves (P := fun y => ∃ d, y.2 = opening l k last d) (leaves_via (leaves_bind
    (P := fun y : _ × (linked l k last).σ => ∃ d, y = (((d.pk, ()), d.pk), (opening l k last d).2)) ?_ ?_) _)
  · erw [Committees.right_via]
    exact leaves_via (leaves_bind (leaves_true _) fun d _ => by exact ⟨d, rfl⟩) _
  · rintro _ ⟨d, rfl⟩
    exact ⟨d, rfl⟩
end MoulinUnaided.Whole.Real.Carry
