import MoulinUnaided.Proof.Shared.KeyCaughtGame
import MoulinUnaided.Proof.Whole.Flat.KeyPairPlan
open Common Common.Hop Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Shared.Redraw MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Caught
open Classical Moulin.Engine.Redraw MoulinUnaided.Engine.Shared.Redraw
open Common (ofCoins Two lazy)
open Common (Layer Game Nothing)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj (veils)
open Moulin.Engine.Maj.Marked (curved_off veils_congr mem_veils)
open Moulin.Engine.Bridge (served served_bind law_on fserve_bind)
open MoulinUnaided.Whole.BaseView (Can)
open Moulin.Proof.Tally (Tallies)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ δ N I Q I' Q' I'' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

section
variable {ρ : Moulin.Engine.Rules G} {S : Moulin.Engine.Task G → Moulin.Engine.Crs G} {π : Moulin.Engine.Task G → Moulin.Engine.Trapdoor G} {i : ℕ} {u : Moulin.Engine.Secrets} {w w' : Moulin.Engine.World G} {x : Moulin.Engine.Move F} {m m' : ℕ × List ℕ}
theorem passed_same {μ : Moulin.Engine.Mode F} (hm : Moves ρ S μ x w w') (hx : ∀ c v, x ≠ .pass c v) : w'.passed = w.passed := by
  cases hm with
  | stay | refuse | audit => rfl
  | @start _ j t x y =>
    obtain ⟨b, τ, e, -⟩ := Moulin.Engine.after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e]; rfl
  | @reply _ c a e k r held off g v y _ _ _ h4 =>
    obtain ⟨b, τ, e', -⟩ := Moulin.Engine.after_spec μ v c (v.heard μ a e r off) y
    rw [e']; exact (Moulin.Engine.fourth_if h4).2.2.1
  | four _ _ _ h4 => exact h4.frame.2.2.1
  | pass => exact absurd rfl (hx _ _)
variable (ρ S) in
def Struck (w : Moulin.Engine.World G) (r : ℕ) : Prop := ∃ c a, w.passed.reverse[r]? = some c ∧ w.runs[c]? = some a ∧ a.kept.isSome ∧
  HitOn ρ veils S w (upto a.dg 2).near
variable (ρ S) in
def Marks (m : ℕ × List ℕ) (w : Moulin.Engine.World G) : Prop := m.1 = w.passed.length ∧ ∀ r ∈ m.2, Struck ρ S w r
variable (ρ S) in
def Counts (x : Moulin.Engine.Move F) (w w' : Moulin.Engine.World G) (m m' : ℕ × List ℕ) : Prop := ((∀ c v, x ≠ .pass c v) ∨ w' = w) ∧ m' = m ∨
  ∃ c a κ out, AtGate w c a ∧ a.kept = some κ ∧ κ.out = some out ∧ w'.passed = c :: w.passed ∧
    m' = (m.1 + 1, if (w.past ρ (S a.dg.1) a κ).Off then m.1 :: m.2 else m.2)
variable (hG : G.Ok) (h : Reach ρ S (Redraw.mode (F := F) ρ S π i u false) w)
include hG h
theorem hitOn_stays (hm : Moves ρ S (Redraw.mode ρ S π i u false) x w w') {d} (hit : HitOn ρ veils S w d) : HitOn ρ veils S w' d := by
  obtain ⟨r, hr, g, hg, veil⟩ := hit
  obtain ⟨-, k1, k2⟩ := Redraw.points_stay h hm (Redraw.ready_of_four h hG hg)
  refine ⟨r, hr, g, four_stays hm hg, ?_⟩
  rwa [veils_congr k1 fun j hj => k2 j ?_]
  rw [Moulin.Engine.Task.new, Option.mem_def.1 hr]; exact hj
theorem hitOn_of_gate (hT : Tenth ρ) {c a κ out} (ha : AtGate w c a) (hk : a.kept = some κ) (ho : κ.out = some out)
    (off : (w.past ρ (S a.dg.1) a κ).Off) : HitOn ρ veils S w (upto a.dg 2).near := by
  rw [(boxed_eq h ha hk).1] at off
  obtain ⟨r, hr, off⟩ := off
  have hr' : a.dg.1.to = some r := hr
  have tenth := hT _ _ out rfl (Redraw.past_ok hG h ha hk ho) ha.2.1 rfl (Redraw.keeps_self hG h ha) r hr
  obtain ⟨hb, g, -⟩ := (Redraw.ended h ha.1 hk).four (by simp [hr'])
  have e1 : (upto a.dg 2).near.1 = a.dg.1 := Moulin.Engine.Digest.near_fst _
  have e2 : (upto a.dg 2).near.rid.near = a.dg.rid.near := by
    rw [Moulin.Engine.Digest.near_rid_near, rid_upto (n := 2) (by omega) hb.le]
  refine ⟨r, by rw [e1]; exact hr, κ.h.g, g, ?_⟩
  rw [Moulin.Engine.World.points_of_near e2, e1, ← Redraw.holds_eq h ha hk hr', ← past_last (ρ := ρ) (s := S a.dg.1) (w := w) hk]
  exact mem_veils (fun c => off (curved_off _ _ hr c)) tenth
theorem Marks.step (hT : Tenth ρ) (hm : Moves ρ S (Redraw.mode ρ S π i u false) x w w') (k : Marks ρ S m w) (c : Counts ρ S x w w' m m') :
    Marks ρ S m' w' := by
  have stay {c : ℕ} {b : Moulin.Engine.Run G} (hc : w.runs[c]? = some b) (hk : b.kept.isSome) : w'.runs[c]? = some b := by
    obtain ⟨b', hb', l⟩ := hm.grows.runs c b hc
    rw [hb', l.done (h.sane.kept b (List.mem_of_getElem? hc) hk)]
  have old (r) (hr : r ∈ m.2) : Struck ρ S w' r := by
    obtain ⟨c, a, h1, h2, h3, h4⟩ := k.2 r hr
    obtain ⟨l, e⟩ := hm.grows.passed
    refine ⟨c, a, ?_, stay h2 h3, h3, hitOn_stays hG h hm h4⟩
    rw [← e, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1]
  rcases c with ⟨hx | rfl, rfl⟩ | ⟨c, a, κ, out, ha, hk, ho, e, rfl⟩
  · exact ⟨passed_same hm hx ▸ k.1, old⟩
  · exact k
  refine ⟨by rw [e, List.length_cons, k.1], fun r hr => ?_⟩
  dsimp only at hr
  split_ifs at hr with off
  swap
  · exact old r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · refine ⟨c, a, ?_, stay ha.1 ha.2.2.1, ha.2.2.1, hitOn_stays hG h hm (hitOn_of_gate hG h hT ha hk ho off)⟩
    rw [e, k.1, List.reverse_cons, ← List.length_reverse, List.getElem?_concat_length]
  · exact old r hr
end

theorem ending_under (L : Layer I R α I' R' α) (h : ∀ a s, L.last a s = pure a) (L' : Layer I' R' α I'' R'' β) (e : α → L'.σ → δ) :
    ending (L.comp L') (fun a t => e a t.2) = L.comp (ending L' e) := by
  unfold Layer.comp
  rw [ending_inner]
  simp only [h]
  rfl
theorem run_tower {I₃ Q₃ I₄ Q₄ : Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type} (P : Layer I R α I' R' α) (h : ∀ a s, P.last a s = pure a)
    (L : Layer I' R' α I'' R'' α) (L' : Layer I'' R'' α I₃ R₃ α) (X : Layer I₃ R₃ α I₄ R₄ β) (e : α → L.σ → γ) (A) :
    (ending (P.comp (L.comp (L'.comp X))) fun a t => e a t.2.1).run A =
      (ending X fun b _ => b).run ((ending L' fun b _ => b).run ((ending L e).run (P.run A))) := by
  rw [ending_under P h (L.comp (L'.comp X)) fun a t => e a t.1, ending_above L (L'.comp X) e,
    ending_above L' X fun (b : γ) _ => b, composes, composes, composes]
variable (K : Moulin.Engine.After F α)
theorem chance_report (n : (x : F.Q) → F.R x → N → N) (m₀ : N) (f : N → γ) (e : β → γ → Bool) (C : F.I → Prog F.Q F.R β) :
    (Game.on K.ν K.init K.answer fun (b : β × γ) _ => pure (e b.1 b.2)).chance (fun y => (fun r => (r.1, f r.2)) <$>
      (C y).serve (fun x m => (fun r => (r, n x r m)) <$> call x) m₀) =
    (noting K n m₀ fun b s => e b (f s.2)).ideal.chance C := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((law_on _ _ _ _ _).trans (Eq.trans ?_ (law_on _ _ _ _ C).symm))
  refine congrArg (lazy K.ν · fun _ => none) (Eq.trans (congrArg (K.init >>= ·) (funext fun y => ?_)) (bind_map_left _ K.init _).symm)
  dsimp only
  rw [← bind_pure_comp, fserve_bind, serve_tally K n m₀ fun (b : β) s => e b (f s.2), LawfulMonad.bind_assoc, bind_map_left]
  rfl
variable (n : (x : F.Q) → F.R x → ℕ × List ℕ → ℕ × List ℕ) (ν : Naming G) (ρ : Moulin.Engine.Rules G)
def Numbers : Prop := (∀ β i m, Tallies (Tally.below (onHub n)) ((simulator (F := coordinator F) (α := β) ν ρ).first i) m
    fun z m' => z.2.2 = .empty ∧ m' = m) ∧
  ∀ x t m, Tallies (Tally.below (onHub n)) (Bridge.simHost (F := coordinator F) ν ρ x t) m fun r m' => Counts ρ (ν.str t.1.1) x t.2 r.2.2 m m'
variable {n ν ρ} (hG : G.Ok) (hρ : ρ.Ok) (hT : Tenth ρ) (hl : Numbers n ν ρ)
include hG hT hl in
theorem marked (last : β → K.σ × ℕ × List ℕ → Bool) (p : Prog (Moulin.Engine.Move (coordinator F)) Moulin.Engine.Move.Reply γ) {t s r}
    (h : Reach ρ (ν.str t.1.1) (Redraw.mode (F := coordinator F) ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb 0 false) t.2)
    (hs : Marks ρ (ν.str t.1.1) s.1.2 t.2)
    (hr : Can K.ν (Moulin.Engine.Bridge.served (coordinated (noting K n (0, []) last)) (p.serve (Bridge.simHost ν ρ) t) s) r) :
    Marks ρ (ν.str r.1.2.1.1) r.2.1.2 r.1.2.2 := by
  induction p generalizing t s with
  | ret b => cases hr.pure; exact hs
  | draw q k ih =>
    obtain ⟨T, T', hr⟩ := hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b h hs ⟨T, T', hr⟩
  | ask x k ih =>
    obtain ⟨z, hz, hr⟩ := Can.bind (served_bind _ _ _ ▸ hr)
    obtain ⟨e, m⟩ := moves_of_can (K := coordinated (noting K n (0, []) last)) hz
    have m := moves_sim (u := 0) m
    have a := hz.leaves (tallies_served (coordinated (noting K n (0, []) last)) (onHub n) (·.1.2) (hub_tally K _ last) (hl.2 x t _))
    exact ih _ (e ▸ h.step m) (e ▸ hs.step hG h hT m a) hr
attribute [local irreducible] Moulin.Engine.crs trapdoors answer Moulin.Engine.inIdeal Game.chance in
include hG hρ hT hl in
theorem missed_le (L : β → List ℕ) (A : F.I × Moulin.Engine.Crs ν.N → Prog (Moulin.Engine.Move (coordinator F)) Moulin.Engine.Move.Reply β) :
    (Game.on K.ν K.init K.answer fun (b : β × List ℕ) _ => pure (decide (∃ r ∈ b.2, r ∉ L b.1))).chance (fun y => (fun r => (r.1, r.2.2)) <$>
      ((keeping F β).run ((simulator (F := coordinator F) ν ρ).run A) y).serve (fun x m => (fun r => (r, n x r m)) <$> call x) (0, [])) ≤
    (Game.on K.ν K.init K.answer fun b _ => pure b).chance ((keeping F Bool).run
      ((ending (simulator (F := coordinator F) (α := β) ν ρ) fun a t => decide (Missed ρ veils (L a) (ν.str t.1.1) t.2)).run A)) := by
  rw [chance_report K n (0, []) (·.2) fun b l => decide (∃ r ∈ l, r ∉ L b), chance_forget K n (0, []), ← Moulin.Engine.Maj.Hub.boxed, ← Moulin.Engine.Maj.Hub.boxed]
  refine (chance_played (coordinated (noting K n (0, []) fun b s => decide (∃ r ∈ s.2.2, r ∉ L b))) ν ρ A fun b _ => b).trans_le (le_trans ?_
    (chance_played (coordinated (noting K n (0, []) fun b _ => b)) ν ρ A fun a t => decide (Missed ρ veils (L a) (ν.str t.1.1) t.2)).ge)
  rw [played_last K _ ν ρ _ fun (b : Bool) _ => b]
  refine chance_mono fun r hr ne => decide_eq_true ?_
  obtain ⟨y, hy, h₁⟩ := hr.bind
  obtain ⟨z, hz, h₂⟩ := Can.bind (served_bind _ _ _ ▸ h₁)
  obtain ⟨y₁, h₃, rfl⟩ := hy.map
  obtain ⟨y₂, -, rfl⟩ := h₃.map
  obtain ⟨e, e'⟩ := hz.leaves (tallies_served (coordinated (noting K n (0, []) fun (b : Bool) _ => b)) (onHub n) (·.1.2) (hub_tally K _ _) (hl.1 β _ _))
  have k := marked K hG hT hl (fun (b : Bool) _ => b) _ (by rw [e]; exact .empty hρ) (by rw [e, e']; exact ⟨rfl, nofun⟩) h₂
  obtain ⟨q, hq, out⟩ := of_decide_eq_true ne
  obtain ⟨c, a, h1, h2, -, h4⟩ := k.2 q hq
  exact ⟨q, c, a, h1, h2, out, h4⟩
open MoulinUnaided.Whole.SeedLayer (lower Taking pulled) in
open MoulinUnaided.Whole.KeyStore (Store) in
attribute [local irreducible] Moulin.Engine.crs trapdoors answer Moulin.Engine.inIdeal layer withTrapdoors Game.chance Layer.run in
theorem missing_eq (D name gate) (K : Taking F (Unit × List ℕ)) (ρ : Moulin.Engine.Rules G) (bad A) :
    let K' := pulled K Store.ring (withTrapdoors D); let E := SeedLayer.lower F (Slot G) (Store D G)
    missing D name gate K ρ bad A = (Game.on K'.ν K'.init K'.answer fun b _ => pure b).chance ((keeping E Bool).run
      ((ending (simulator (F := coordinator E) (α := Unit × List ℕ) (naming D G) ρ) fun a t =>
        decide (Missed ρ bad a.2 ((naming D G).str t.1.1) t.2)).run ((plain D name gate ρ.nb).run A))) := by
  intro K' E
  let X := boxedOn D K fun _ : Unit => withTrapdoors D
  have b : ending (keeping E (Unit × List ℕ)) (fun (b : Bool) _ => b) = keeping E Bool := rfl
  have c : ending X (fun (b : Bool) _ => b) = Game.on K'.ν K'.init K'.answer fun b _ => pure b := boxed_on D K _
  have d := run_tower (plain D name gate ρ.nb) (fun _ _ => rfl) (simulator (F := coordinator E) (naming D G) ρ) (keeping E (Unit × List ℕ)) X
    (fun a t => decide (Missed ρ bad a.2 ((naming D G).str t.1.1) t.2)) A
  rw [b, c] at d
  exact chance_congr d
end MoulinUnaided.Whole.CrsLayer.Caught
