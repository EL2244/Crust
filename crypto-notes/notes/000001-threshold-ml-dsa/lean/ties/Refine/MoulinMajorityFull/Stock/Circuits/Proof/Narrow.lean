import Refine.MoulinMajorityFull.Stock.Circuits.Proof.Bridge
import Refine.MoulinMajorityFull.Stock.Circuits.Proof.Layer
import Refine.MoulinMajorityFull.Stock.Proof.Size
/-! # The circuits for an attacker that also calls SHAKE128 -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Circuits
open Common Common.Hop Quantum Quantum.Lifting Moulin.Proof
variable {G : Setup} {k : Kit G} {N : ℕ} {α β I' Q' T : Type} {R' : Q' → Type}
  {L : Layer (Party G → Bytes) (Move.Reply (G := G)) α I' R' β} {o' : Q' → Bool}

/-- Registers for the layers below give registers for the whole, with one more cell for a stream. -/
def withStream (c : Coding L o') : Coding ((narrowing G α).comp L) o' where
  V := c.V × ExpandA.Stream
  code
    | .inl y, r => (c.code (.inl y) r, 0)
    | .inr (.inl _), u => (0, u.1)
    | .inr (.inr z), v => (c.code (.inr z) v, 0)
  apart
    | .inl y, hy => fun _ _ e => c.apart (.inl y) hy (Prod.mk.inj e).1
    | .inr (.inl _), _ => fun _ _ e => Subtype.ext (Prod.mk.inj e).2
    | .inr (.inr z), _ => fun _ _ e => c.apart (.inr z) rfl (Prod.mk.inj e).1
  cut := c.cut
theorem wider_of [Nonempty β] {data : L.σ → T} {fits own} (g : Algorithms.GrowsWithin L Move.isOra o' data fits own)
    (mine : ∀ A M, Sends Move.isOra A M → L.Own Move.isOra (Sum.elim o' fun _ => true) A (own M))
    {A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) α} {q d h M : ℕ}
    (hA : A.Caps (ExpandA.Ask.isOra Move.isOra) 1 q d h) (hs : Sends (ExpandA.Ask.isOra Move.isOra) A.shadow M) :
    Nonempty (Coding ((narrowing G α).comp L) o') ∧ ∀ c : Coding ((narrowing G α).comp L) o', WiderServes c A q d (own M + 3 * h) := by
  obtain ⟨ans, -, host, plain, u, -, ⟨M₁, h₁⟩, -⟩ := g
  obtain ⟨M₂, h₂⟩ := Widen.small_of_uniform u
  refine ⟨⟨withStream {
      V := Fin (M₁ + M₂ + 1), code := codes (fun y => Widen.tiny _ (R' y)) fun z => Widen.tiny _ (L.V z), cut := Classical.arbitrary β
      apart := fun | .inl y, hy => Widen.tiny_injective (h₁ y hy) (by omega) | .inr z, _ => Widen.tiny_injective (h₂ z rfl) (by omega) }⟩,
    fun c => ?_⟩
  have hp : Law.Pointwise _ _ 3 ((narrowing G α).comp L).host :=
    pointwise_narrow (o := Move.isOra) (fun _ => rfl) fun x t hx => ⟨_, plain _ x hx, host t x hx⟩
  obtain ⟨caps, law⟩ := core_meets ((narrowing G α).comp L) A (ok' := (Law.Plain (Sum.elim o' fun _ => true) · 3)) c.cut hp hA (fun _ u => u)
    (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le)
    (own_narrow (mine _ M fun i => calls_redrawn _ M (hs i)))
  have v := unrolls _ _ c.V _ _ _ (Sum.elim o' fun _ => true) _ c.code _ q d _ c.apart caps
  exact ⟨v.1, fun j => law j _ (v.2 j)⟩
theorem wider_ideal [Nonempty β] {fin : α → St G → Dn G Aim} {L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β} {F}
    {data : L.σ → T} {fits} (s : IdealSolver k N fin L o' F data fits)
    {A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) α} {q d h M : ℕ}
    (hA : A.Caps (ExpandA.Ask.isOra Move.isOra) 1 q d h) (hs : Sends (ExpandA.Ask.isOra Move.isOra) A.shadow M) :
    Nonempty (Coding ((narrowing G α).comp (overIdeal k N fin L)) o') ∧
      ∀ c : Coding ((narrowing G α).comp (overIdeal k N fin L)) o', WiderServes c A q d (ownIdeal M + 3 * h) :=
  wider_of s.2.1 s.2.2 hA hs
theorem same_wider {c : Coding ((narrowing G α).comp L) o'}
    {A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) α} {q d n : ℕ} (s : WiderServes c A q d n) (i : I') :
    SameOnTables o' (L.run (narrowed A.shadow) i) (widerPlayer c A n i) := by
  have e : ((narrowing G α).comp L).run A.shadow = L.run (narrowed A.shadow) := tools.composes ..
  exact e ▸ s.2 i

local instance : Nonempty (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := ⟨([], 0, 0)⟩
theorem atWiderCircuits (ok : k.Ok) {A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G)}
    {q d h M : ℕ} (hA : A.Caps (ExpandA.Ask.isOra Move.isOra) 1 q d h) (hs : Sends (ExpandA.Ask.isOra Move.isOra) A.shadow M)
    {claim : ℝ → ℝ → Prop} : AtWiderCircuits k N A q d h M claim ↔ ∀ Y Z, Solved k N (reading (narrowed A.shadow)) Y Z → claim Y Z := by
  obtain ⟨ideal, -, kem, -⟩ := Solvers.solvers_named.2 G k N _ decoding ok silent
  have c := wider_of kem.2.1 kem.2.2.1 hA hs
  have c₁ (κ) := wider_ideal (ideal κ).2.2.1 hA hs
  have c₂ (κ) := wider_ideal (ideal κ).2.2.2 hA hs
  have e (D) (D₁ : ∀ κ, _) (D₂ : ∀ κ, _) (Y Z) := solved_iff ok (same_wider (c.2 D)) (fun κ => same_wider ((c₁ κ).2 (D₁ κ)))
    (fun κ => same_wider ((c₂ κ).2 (D₂ κ))) (Y := Y) (Z := Z)
  exact ⟨fun b Y Z s => have t := (e c.1.some (fun κ => (c₁ κ).1.some) (fun κ => (c₂ κ).1.some) Y Z).1 s; (b.2 _ _ _).2.2 Y Z t.1 t.2,
    fun b => ⟨⟨c.1, fun κ => ⟨(c₁ κ).1, (c₂ κ).1⟩⟩, fun D D₁ D₂ => ⟨c.2 D, fun κ => ⟨(c₁ κ).2 _, (c₂ κ).2 _⟩, fun Y Z hZ hY =>
      b Y Z ((e D D₁ D₂ Y Z).2 ⟨hZ, hY⟩)⟩⟩⟩
theorem classicalReader (ok : k.Ok) {A : Reader G (Forgery G)} {h M : ℕ} (hA : ∀ i, Law.Calls (ExpandA.Ask.isOra Move.isOra) (A i) h)
    (hs : Sends (ExpandA.Ask.isOra Move.isOra) A M) {claim : ℝ → ℝ → Prop} :
    OverLayers k N (narrowed A) claim ∧ AtWiderCircuits k N (liftedReader A) 0 0 h M claim ↔
      ∀ Y Z, Solved k N (reading (narrowed A)) Y Z → claim Y Z := by
  have e : (liftedReader A).shadow = A := funext fun i => Solvers.shadow_after _ _
  have u : (liftedReader A).Caps (ExpandA.Ask.isOra Move.isOra) 1 0 0 h :=
    ⟨(Solvers.lifted_caps G Unit (fun _ => .ret ()) 0 fun _ => trivial).2.1, fun i => Solvers.caps_after _ _ _ _ (hA i)⟩
  exact ⟨fun b => (overLayers ok).1 b.1, fun b => ⟨(overLayers ok).2 b, (atWiderCircuits ok u (e.symm ▸ hs)).2 (e.symm ▸ b)⟩⟩
variable {P : (G : Setup) → Program G}
theorem onStreams_iff : OnStreams N P ↔ Stock.OnStreams N P := by
  refine ⟨fun b G k M ok tk caps reach r Y Z =>
    ⟨fun A q d h hA hq hd hh hs hS => ((atWiderCircuits ok hA hs).1 ((b G k M ok tk caps reach r).1 A q d h hA hq hd hh hs) Y Z hS).1,
      fun A h hA hh hs hS => ((classicalReader ok hA hs).1 ((b G k M ok tk caps reach r).2 A h hA hh hs) Y Z hS).1⟩,
    fun b G k M ok tk caps reach r => ⟨fun A q d h hA hq hd hh hs => (atWiderCircuits ok hA hs).2 fun Y Z hS => ?_,
      fun A h hA hh hs => (classicalReader ok hA hs).2 fun Y Z hS => ?_⟩⟩
  · have t := (b G k M ok tk caps reach r Y Z).1 A q d h hA hq hd hh hs hS
    refine ⟨t, fun clash => t.trans (add_le_add_left ?_ _)⟩
    rw [← plain_form]
    exact add_le_add_right (rest_mixed caps reach clash hq hd (by omega)) _
  · have t := (b G k M ok tk caps reach r Y Z).2 A h hA hh hs hS
    refine ⟨t, fun clash => t.trans (add_le_add_left ?_ _)⟩
    have e := plain_form 0 0 h M G.maxKeys Y Z
    rw [Nat.cast_zero] at e
    rw [← e, bound, Nat.cast_zero]
    exact add_le_add_right (rest_counted caps reach clash (by omega)) _
end Refine.MoulinMajorityFull.Stock.Circuits
