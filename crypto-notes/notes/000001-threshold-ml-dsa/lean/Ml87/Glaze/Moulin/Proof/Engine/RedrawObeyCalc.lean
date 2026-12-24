import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
import Ml87.Glaze.Moulin.Proof.Engine.RunShape
-- A copy of `Moulin.Proof.Engine.RedrawObeyCalc`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {S S' : Hist G → Sent G → Prop} {P P' : Hist G → α → Prop} {hs hs' : Hist G}

def Ob (S : Hist G → Sent G → Prop) (P : Hist G → α → Prop) (hs : Hist G) (p : Steps G α) : Prop :=
  Obeys S (fun hs o => ∀ a ∈ o, P hs a) hs p.run
theorem Obeys.sends {T : Hist G → α → Prop} {p : PartyProg G α} (h : Obeys S T hs p) (hS : ∀ hs m, S hs m → S' hs m) :
    Obeys S' T hs p := by
  induction h with
  | ret h => exact .ret h
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly (hS _ _ h) ih
theorem Ob.mono {p : Steps G α} (h : Ob S P hs p) (hP : ∀ hs' a, hs <+: hs' → P hs' a → P' hs' a) : Ob S P' hs p :=
  Obeys.mono h fun hs' _ hp ho a ha => hP hs' a hp (ho a ha)
theorem Ob.bind {p : Steps G β} {f : β → Steps G α} (h : Ob S (fun hs b => Ob S P hs (f b)) hs p) : Ob S P hs (p >>= f) :=
  Obeys.run_bind (fun _ _ h => nomatch h) h
theorem Ob.pure {a : α} (h : P hs a) : Ob S P hs (Pure.pure a) := .ret fun _ e => Option.some.inj e ▸ h
theorem Ob.failure : Ob S P hs Alternative.failure := .ret fun _ h => nomatch h
theorem Ob.quiet {p : Steps G β} {f : β → Steps G α} (hp : Quiet p.run) (hf : ∀ b, Ob S P hs (f b)) : Ob S P hs (p >>= f) :=
  Ob.bind (Obeys.still hp fun _ b _ => hf b)
theorem quiet_lift {q : PartyProg G α} (hq : Quiet q) : Quiet (OptionT.lift q : Steps G α).run := hq.bind fun _ => .pure _
theorem Ob.lift {q : PartyProg G β} {f : β → Steps G α} (hq : Quiet q) (hf : ∀ b, Ob S P hs (f b)) :
    Ob S P hs (OptionT.lift q >>= f) := Ob.quiet (quiet_lift hq) hf
theorem Ob.guard {c : Prop} {_ : Decidable c} {f : Unit → Steps G α} (hf : c → Ob S P hs (f ())) :
    Ob S P hs (_root_.guard c >>= f) := by
  by_cases hc : c
  · simp only [_root_.guard, hc, if_true]; exact hf hc
  · simp only [_root_.guard, hc, if_false]; exact Ob.failure
theorem Ob.call {m : Sent G} {f : Got G → Steps G α} (hm : S hs m) (hf : ∀ r, Ob S P (hs ++ [(m, r)]) (f r)) :
    Ob S P hs (OptionT.lift (Common.Coin.call (Port.send m)) >>= f) := .fly hm hf
theorem Ob.fly {D : Scene G} {j n} {m : Sent G} {f : Got G × Scene G → Steps G α} (hm : S hs m)
    (hf : ∀ r, Replied j n m r → Ob S P (hs ++ [(m, r)]) (f (r, D.took n r))) : Ob S P hs (D.exchange j n m >>= f) := by
  rw [fly_eq, bind_assoc]
  refine Ob.call hm fun r => ?_
  rw [bind_assoc]
  exact Ob.guard fun h => by rw [pure_bind]; exact hf r h
theorem Ob.opening {e c} {f : Coins G → Steps G α} (hm : S hs { echo := some e, coin := some c })
    (hf : ∀ r, Ob S P (hs ++ [({ echo := some e, coin := some c }, r)]) (f r.coin)) : Ob S P hs (Engine.opening e c >>= f) := by
  unfold Ob Engine.opening
  rw [run_lift_bind]
  exact Obeys.fly hm hf
theorem at_prefix (h : hs <+: hs') {n : ℕ} {y} (hy : hs[n]? = some y) : hs'[n]? = some y := by
  obtain ⟨l, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy]
theorem at_last {y} (h : hs ++ [y] <+: hs') {n} (hn : hs.length = n) : hs'[n]? = some y :=
  at_prefix h (hn ▸ List.getElem?_concat_length)

variable {t : Task G} {j : Party G}
def First (j : Party G) (hs : Hist G) : Prop :=
  ∀ y ∈ hs[0]?, ∀ e, y.2.body.ring (.line (.ua j e)) = y.1.body.ring (.line (.ua j e))
def Tells (t : Task G) (j : Party G) (hs : Hist G) (m : Sent G) : Prop :=
  (hs = [] → m.echo = none) ∧ (m.echo = some .one ↔ hs.length = 1) ∧
  (m.echo = some .four → t.to.isSome ∧ hs.length = before t) ∧ m.echo ≠ some .final ∧ First j hs
theorem Tells.sends {m : Sent G} (h : Tells t j hs m) : Sends t j hs m := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩
def Late (j : Party G) (hs : Hist G) : Prop := 2 ≤ hs.length ∧ First j hs
theorem Late.mono (h : Late j hs) (hp : hs <+: hs') : Late j hs' := ⟨h.1.trans hp.length_le, fun y hy => by
  obtain ⟨z, hz⟩ : ∃ z, hs[0]? = some z := ⟨_, List.getElem?_eq_getElem (by have := h.1; omega)⟩
  rw [at_prefix hp hz] at hy; cases hy; exact h.2 _ hz⟩
theorem Late.snoc (h : Late j hs) (y) : Late j (hs ++ [y]) := h.mono (List.prefix_append _ _)
theorem Late.tells (h : Late j hs) {m : Sent G} (h1 : m.echo ≠ some .one) (hg : m.echo ≠ some .final)
    (h4 : m.echo = some .four → t.to.isSome ∧ hs.length = before t) : Tells t j hs m :=
  have := h.1
  ⟨fun e => by simp [e] at this, ⟨fun e => (h1 e).elim, fun e => by omega⟩, h4, hg, h.2⟩
theorem tells_first {m : Sent G} (h : m.echo = none) : Tells t j [] m := by simp [Tells, First, h]
theorem first_of {m : Sent G} {r} (h : Replied j 1 m r) : First j [(m, r)] := fun y hy e => by
  cases hy; exact (h (.line (.ua j e)) rfl).2 rfl
theorem tells_second {y} {m : Sent G} (h : m.echo = some .one) (hf : First j [y]) : Tells t j [y] m := by
  simp [Tells, h, hf]
theorem late_of {y z} (hf : First j [y]) : Late j [y, z] := ⟨le_rfl, hf⟩

theorem ob_shows (D : Scene G) (σ : Var → Fq) (given : Dealt) (p : Rounds G (Option β)) :
    ∀ (say : Bool) h seen hs, Late j hs → p.Lists say → (say → hs.length = 3) →
    Ob (Tells D.t j) (fun hs' y => y.1.isSome → (∃ rest, y.2.2 = seen ++ rest ∧ p.Ran h rest y.1 y.2.1) ∧ y.2.1.g = h.g ∧
      (say → ∃ z ∈ hs'[3]?, y.2.1.y = z.2.body.y ∧ (j ∈ D.t.new → y.2.1.y j = said y.2.1.g given)) ∧
      (¬ say → y.2.1.y = h.y)) hs (D.shows j σ given p h seen) := by
  induction p with
  | done b =>
    intro say h seen hs _ hm _
    exact Ob.pure fun hg => ⟨⟨[], by simp, rfl, rfl, rfl⟩, rfl, fun e => by simp [hm hg] at e, fun _ => rfl⟩
  | step toss say' v k ih =>
    rintro say h seen hs hL ⟨rfl, rfl, hm⟩ hl
    refine Ob.call (hL.tells (by simp) (by simp) (by simp)) fun r =>
      Ob.guard fun hg => (ih _ false _ _ _ (hL.snoc _) (hm _) nofun).mono fun hs' y hp hy gd => ?_
    obtain ⟨⟨rest, e1, e2⟩, g2, -, y2⟩ := hy gd
    replace y2 := y2 nofun
    refine ⟨⟨_, by rw [e1, List.append_assoc], r.g, r.body.y, r.body.vals, rest, hg.1, rfl, e2⟩, g2, fun e => ?_,
      fun e => y2.trans (if_neg e)⟩
    refine ⟨_, at_last hp (hl e), y2.trans (if_pos e), fun hn => ?_⟩
    have := hg.2 ⟨e, hn⟩
    rw [if_pos ⟨e, hn⟩] at this
    rw [y2, g2, if_pos e]
    exact this
def Fourth (t : Task G) (j : Party G) (hs : Hist G) (κ : Kept G) : Prop :=
  t.to.isSome → ∃ y₄ ∈ hs[before t]?, ∃ y₅ ∈ hs[before t + 1]?, y₄.1.echo = some .four ∧ κ.h.g = y₄.2.g ∧
    κ.h.y = y₅.2.body.y ∧ (j ∈ t.new → κ.h.y j = said κ.h.g κ.given)
theorem Fourth.mono {κ : Kept G} (h : Fourth t j hs κ) (hp : hs <+: hs') : Fourth t j hs' κ := fun ht =>
  let ⟨y, hy, z, hz, e⟩ := h ht; ⟨y, at_prefix hp hy, z, at_prefix hp hz, e⟩
theorem ob_middle {D : Scene G} (hD : D.t = t) (ht : D.L.Fits t) {σ : Var → Fq} {given : Dealt} {lo : Inputs} {m : Sent G}
    {r : Got G} (hl : hs.length = 2) (hL : Late j hs) (hm : t.to.isSome → m.echo = some .four)
    {f : Kept G × Scene G → Steps G α} (hf : ∀ hs' κ D', hs ++ [(m, r)] <+: hs' → κ.σ = σ → κ.given = given → κ.lo = lo →
      Fourth t j hs' κ → Ran D.L κ r.g → Ob (Tells t j) P hs' (f (κ, D'))) :
    Ob (Tells t j) P (hs ++ [(m, r)]) (D.middle j σ given lo r >>= f) := by
  subst hD
  refine Ob.bind (Ob.mono (P := fun hs' y => y.1.σ = σ ∧ y.1.given = given ∧ y.1.lo = lo ∧ Fourth D.t j hs' y.1 ∧
    Ran D.L y.1 r.g) ?_ fun hs' y hp h => hf hs' y.1 y.2 hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  unfold Scene.middle
  refine Ob.bind ((ob_shows D σ given _ _ _ [] _ (hL.snoc _) (ht.lists _ r.g) fun _ => by simp [hl]).mono
    fun hs' ⟨o, h, seen⟩ hp hy => ?_)
  cases o with
  | none => exact Ob.failure
  | some out =>
    have hL' := (hL.snoc _).mono hp
    refine Ob.lift (.unif _) fun c => Ob.opening (hL'.tells (by simp) (by simp) (by simp)) fun r' => Ob.pure ?_
    obtain ⟨⟨rest, e1, e2⟩, g2, y1, -⟩ := hy rfl
    obtain rfl : seen = rest := e1
    refine ⟨rfl, rfl, rfl, Fourth.mono (fun hto => ?_) (List.prefix_append _ _), out, rfl, e2⟩
    obtain ⟨z, hz, y1⟩ := y1 hto
    exact ⟨(m, r), at_last hp hl, z, hz, hm hto, g2, y1⟩
theorem ob_products {D : Scene G} (hD : D.t = t) {y pr} (hl : hs.length = 2) (hL : Late j hs)
    {f : Got G × Scene G → Steps G α} (hf : ∀ m r, (t.to.isSome → m.echo = some .four) →
      Ob (Tells t j) P (hs ++ [(m, r)]) (f (r, D.took 3 r))) : Ob (Tells t j) P hs (D.products j y pr >>= f) := by
  subst hD
  unfold Scene.products
  simp only [bind_assoc, pure_bind]
  refine Ob.guard fun _ => Ob.fly (hL.tells (by dsimp only; split <;> simp) (by dsimp only; split <;> simp) fun e => ?_)
    fun r _ => Ob.guard fun _ => hf _ r fun h => if_pos h
  refine ⟨?_, hl⟩
  by_contra h; simp only [if_neg h] at e; cases e
theorem ob_finish {D : Scene G} {γ B z pr} {κ : Kept G} (hL : Late j hs) :
    Ob (Tells t j) (fun _ a => a = κ) hs (D.finish j γ B z pr >>= fun _ => pure κ) := by
  unfold Scene.finish
  simp only [bind_assoc]
  exact Ob.guard fun _ => Ob.fly (hL.tells (by simp) (by simp) (by simp)) fun r _ => Ob.guard fun _ => Ob.pure rfl
end Moulin.Engine.Redraw
