import MoulinUnaided.Proof.Whole.Committees.OnePathSim
import MoulinUnaided.Proof.Whole.Committees.OnePathSpec
import MoulinUnaided.Proof.Whole.Committees.PathGateTop
import MoulinUnaided.Proof.Whole.Committees.PathSeats
import MoulinUnaided.Proof.Whole.Kem.MeanBase
open Common Shared.Gauss Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Committees (world)
open MoulinUnaided.Whole.Committees.Wit (idle)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {α : Type} {k : Kit G} {last : α → State G → Moulin.Proof.FirmUp.Book → Moulin.Proof.Box.X Bool} {t : Pairwise.KemCode.Table}
  {ρ : ℕ}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

def Asking {Q β : Type} {R : Q → Type} (ok : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ g => ∀ b, Asking ok (g b) | .ask x g => ok x ∧ ∀ r, Asking ok (g r)
section
variable {Q β γ ι : Type} {R : Q → Type} {ok : Q → Prop}
theorem Asking.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Asking ok p) (hf : ∀ a, Asking ok (f a)) :
    Asking ok (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem asking_mapM {f : ι → Prog Q R β} (h : ∀ i, Asking ok (f i)) (l : List ι) : Asking ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem asking_fold {f : β → ι → Prog Q R β} (h : ∀ b i, Asking ok (f b i)) (l : List ι) (b) : Asking ok (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind ih
end
theorem pos_last {I Q β : Type} {R : Q → Type} (Γ : Game I R β) (P : Γ.σ → Prop) {O : Fixed Γ}
    (hO : ∀ z, O (.inr z) ∈ (Γ.ν z).support) {p i u₀ u} (start : Walk O (Γ.first ()) (i, u₀)) (run : Engine.Witness.Walk.Under O Γ.host p u₀ true u)
    (c : P u) : 0 < Game.chance { Γ with last := fun r z => pure (r && decide (P z)) } fun _ => p := by
  refine Wit.Gate.pos_of_walk { Γ with last := fun r z => pure (r && decide (P z)) } hO start run ?_
  show Walk _ (.ret (true && decide (P u))) true
  rw [decide_eq_true c]
  exact .ret _
variable (ok : k.Ok) (few : #(G.on ρ) ≤ 255)
include ok few
omit ok few
variable (t) in
def fromTable : (y : Moulin.Proof.Box.Ora) → y.Ans
  | .h y => (t.part (.inl y)).getD 0 | .a rho => matrix t rho | y => y.law.support_nonempty.some
theorem table_mem (y) : fromTable t y ∈ (Moulin.Proof.Box.Ora.law y).support := by
  cases y
  exacts [PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, Set.Nonempty.some_mem _]
theorem table_h (x : Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600) : fromTable t (.h (x.elim List.ofFn List.ofFn)) = t.1 x := by
  have h : ∃ y : Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600, y.elim List.ofFn List.ofFn = x.elim List.ofFn List.ofFn := ⟨x, rfl⟩
  rw [fromTable, Table.part, dif_pos h, strings_inj (by norm_num) h.choose_spec]; rfl
end MoulinUnaided.Whole.Parts.Sizes.Path

namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Committees.Wit (facts hosted passes_key covered apart hosts lead_mem readied toy)
def quiet : KemCode.Kem :=
  ⟨fun w => pure (toy.gen w), fun y m => pure (if y = [] then ([], 0) else toy.enc y m), fun y c => pure (toy.dec y c), toy.key, toy.ct⟩
def coded {G : Box.Setup} (k : Committees.Kit G) : Kit G := ⟨k.nb, k.N, quiet, 0, k.A, k.f, k.pk, k.width, k.count, k.index, k.number⟩
theorem coded_ok {G : Box.Setup} {k : Committees.Kit G} (h : k.Ok) : (coded k).Ok :=
  ⟨h, ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩,
    fun _ => rfl, fun _ => trivial⟩
theorem coded_drawn {G : Box.Setup} {k : Committees.Kit G} (hK : k.K = toy) (t w) :
    Drawn.of (N := k.N) ((coded k).K.at t) w 0 = .of k.K w 0 := by
  rw [hK]
  exact congrArg (Drawn.mk _ _) (funext fun c => ite_self (c := (toy.gen (w c.1)).1 = []) ([], 0))
theorem coded_primed {G : Box.Setup} {k : Committees.Kit G} (hK : k.K = toy) (t) {d b r} (h : Wit.Primed k d b r) :
    Wit.Primed (settled (coded k) t) d b r := by
  obtain ⟨nb, N, K, A, f, pk, width, count, index, number⟩ := k
  obtain rfl : K = toy := hK
  exact h
theorem primes : Primes := by
  obtain ⟨G, k, room, hR, hn, cap, hK, h⟩ := readied
  refine ⟨G, coded k, coded_ok room.2.1, fun t u hu => ?_⟩
  obtain ⟨w, b, r, pass, h1, h2, h3, -⟩ := h u hu
  refine ⟨w, 0, b, r, ?_⟩
  erw [coded_drawn hK]
  exact ⟨coded_primed hK t ⟨room, hR, pass, h2 ▸ hn, h2 ▸ cap, fun x => by simp only [Drawn.of, hK]; exact ⟨trivial, rfl⟩, [],
    by rw [hK]; trivial⟩, h1, h2, h3⟩
end MoulinUnaided.Whole.Parts.Sizes.Path
