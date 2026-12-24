import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.ConcealUntilTab
/-! # Honest code reads at the address of an honest dealer only where that dealer has dealt -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type} (enc : Text p π → Bytes) (A : Owned p π)

/-- A signed header has its dealer. -/
def Headed (i : Party p) (m : Bytes) : Prop := ∀ sid k, m = enc (.head sid k) → A sid i
def Allowed : Service p.N π ⊕ In p π → Prop
  | .inl (.sign i m) => Headed enc A i m
  | .inl _ => True
  | .inr x => Legit A x
def Replies : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inl (.verify i m _), r => r → i ∈ p.C ∨ Headed enc A i m
  | _, _ => True
abbrev Walks (post : α → Prop) (c : Code p π α) : Prop := Path (Allowed enc A) (Replies enc A) post c
abbrev Safe (c : Code p π α) : Prop := Walks enc A (fun _ => True) c
variable {enc A}
namespace Safe
theorem pure (a : α) : Safe enc A (pure a) := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Safe enc A c) (hf : ∀ a, Safe enc A (f a)) : Safe enc A (c >>= f) :=
  Path.bind h fun a _ => hf a
theorem map {c : Code p π α} (f : α → β) (h : Safe enc A c) : Safe enc A (f <$> c) := h.bind fun _ => trivial
theorem ask {x : In p π} (h : Legit A x) : Safe enc A (ask x) := ⟨h, fun _ _ => trivial⟩
theorem use {x : Service p.N π} (h : Allowed enc A (.inl x)) : Safe enc A (use x) := ⟨h, fun _ _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : c → Safe enc A a) (hb : ¬ c → Safe enc A b) :
    Safe enc A (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem elim {o : Option β} {a : Code p π α} {f : β → Code p π α} (ha : Safe enc A a) (hf : ∀ b, o = some b → Safe enc A (f b)) :
    Safe enc A (o.elim a f) := by cases o; exacts [ha, hf _ rfl]
theorem sign (inj : Injective enc) (i) {m : Text p π} (h : ∀ sid k, m = .head sid k → A sid i) :
    Safe enc A (Records.use (.sign i (enc m))) := use fun sid k e => h sid k (inj e)
theorem signedBy (i m s) : Walks enc A (fun r => r → i ∈ p.C ∨ Headed enc A i (enc m)) (signedBy enc i m s) := by
  cases s with
  | none => exact False.elim
  | some s => exact ⟨trivial, fun _ a => a⟩
theorem signedBy' (i m s) : Safe enc A (Records.signedBy enc i m s) := (signedBy i m s).imp fun _ _ => trivial
theorem tagsOn {x : Proc p π} {sid} (h : ∀ i ∉ p.C, (x.keys i).isSome → A sid i) (y) : Safe enc A (tagsOn x sid y) :=
  Path.each' fun l => elim (pure _) fun k e => (ask (x := .tagKey ..) fun hl => h l hl (by simp [e])).bind fun _ =>
    (ask (x := .tag ..) fun hl => h l hl (by simp [e])).map _
theorem valid {x : Proc p π} {sid} (h : A sid x.party) (y τ) : Safe enc A (valid enc x sid y τ) :=
  map _ (Path.each' fun i => by split; exacts [(ask (x := .tagKey ..) fun _ => h).bind fun _ => (ask (x := .tag ..) fun _ => h).map _, signedBy' .., pure _])
theorem part {x : Proc p π} {sid} (h : A sid x.party) (V G v a) (hG : ∀ i ∈ G, i ∉ p.C → A sid i) :
    Safe enc A (part x sid V G v a) :=
  Path.foldlM _ (fun _ i hi => by
    have hi := hG i (Finset.mem_of_mem_erase (Finset.mem_toList.1 hi))
    refine (ask (x := .half ..) fun _ => h).bind fun _ => (ask (x := .half ..) hi).bind fun _ => (ask (x := .pad ..) ?_).bind fun _ => pure _
    rcases le_total i x.party with e | e
    · rw [min_eq_left e, max_eq_right e]; exact fun a _ => ⟨hi a, h⟩
    · rw [min_eq_right e, max_eq_left e]; exact fun _ a => ⟨h, hi a⟩) _
theorem masked (b c) (sid : Batch p π) (i l κ k) : Safe enc A (masked b c sid i l κ k) := (ask (x := .mask ..) trivial).map _
theorem unmask (x : Proc p π) {sid i} (h : i ∉ p.C → A sid i) (w a) : Safe enc A (unmask x sid i w a) := by
  rw [unmask_eq, unmaskAt]
  exact ite (fun _ => (pure _).bind fun _ => (ask (x := .mask ..) trivial).bind fun _ => (ask (x := .kappa ..) h).bind fun _ => pure _)
    fun _ => (use (x := .decaps ..) trivial).bind fun _ => (ask (x := .mask ..) trivial).bind fun _ =>
      (ask (x := .kappa ..) h).bind fun _ => pure _
theorem test (inj : Injective enc) (x : Proc p π) (sid D h s a) : Safe enc A (test enc x sid D h s a) := by
  unfold Records.test
  refine Path.bind (Path.each (P := fun i (r : Prop) => r → ∀ k, h i = some k → i ∉ p.C → A sid i) fun i => ?_) fun v hv => ?_
  · cases h i with
    | none => exact fun _ => nofun
    | some k => exact (signedBy i _ _).imp fun r a b k' e hi => by cases e; exact (a b).resolve_left hi _ _ rfl
  refine ite (fun _ => pure _) fun hs => ?_
  have own (i w) (hw : (h i).bind (·.wires x.party) = some w) : i ∉ p.C → A sid i := by
    obtain ⟨k, hk, -⟩ := Option.bind_eq_some_iff.1 hw
    exact hv i (by simpa using not_exists.1 hs i) k hk
  refine bind (Path.each' fun i => elim (pure _) fun k _ => (ask (x := .deal ..) trivial).map _) fun _ => ?_
  refine ite (fun _ => pure _) fun _ => ?_
  refine ite (fun _ => pure _) fun _ => bind (Path.each' fun i => elim (pure _) fun w e => unmask x (own i w e) _ _) fun ks => ?_
  refine ite (fun _ => bind (Path.each' fun i => ite (fun _ => sign inj _ nofun) fun _ => pure _) fun _ => pure _) fun _ => ?_
  refine bind (Path.each' fun i => ?_) fun _ => pure _
  split
  · next e => exact (ask (x := .stream ..) (own i _ e)).map _
  · exact pure _
theorem linkTo (σ : Drawn p π) (a i u ek) : Safe enc A (linkTo σ a i u ek) :=
  linkTo_ind (P := Safe enc A) (pure _) (fun _ _ => use (x := .link ..) trivial) (fun _ _ => use (x := .wrap ..) trivial) ..
theorem checkRecord (u) (R : Record p π) (links) : Safe enc A (checkRecord enc u R links) := map _ (Path.each' fun _ => signedBy' ..)
theorem reach (σ : Drawn p π) (x R) : Safe enc A (reach σ x R) :=
  map _ (Path.each' fun _ => ite (fun _ => linkTo ..) fun _ => pure _)
theorem hand (inj : Injective enc) (x : Proc p π) (sid V links share) : Safe enc A (hand enc x sid V links share) :=
  bind (Path.each' fun _ => elim (pure _) fun _ _ => (ask (x := .give ..) trivial).map _) fun _ =>
    (sign inj _ nofun).bind fun _ => pure _
theorem gather (b : Slot π) (j : Party p) (sid V gifts) : Safe enc A (gather enc b j sid V gifts) :=
  Path.each' fun i => by
    split
    · refine (signedBy' ..).bind fun _ => ?_
      split
      · exact (use (x := .decaps ..) trivial).bind fun _ => (ask (x := .give ..) trivial).bind fun _ => pure _
      · exact pure _
    · exact pure _
theorem arrive (σ : Drawn p π) (j sid V links gifts) : Safe enc A (arrive enc σ j sid V links gifts) := by
  unfold Records.arrive
  split
  · dsimp only
    split
    · exact (checkRecord ..).bind fun _ => ite (fun _ => (gather ..).map _) fun _ => pure _
    · exact pure _
  · exact pure _
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem step (inj : Injective enc) (n : ℕ) {x : Proc p π} {sid} (h : A sid x.party) (hk : ∀ i ∉ p.C, (x.keys i).isSome → A sid i)
    (hs : ∀ V ∈ x.script, ∀ i ∈ V.D, (x.keys i).isSome ∨ i = x.party) (e mv s) : Safe enc A (step enc Γ H E n x sid e mv s) := by
  unfold Records.step
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · exact elim (pure _) fun w _ => (signedBy' ..).bind fun _ => ite (fun _ => pure _) fun _ =>
      (masked ..).bind fun _ => pure _
  · exact ite (fun _ => (sign inj _ nofun).map _) fun _ => pure _
  · exact ite (fun _ => pure _) fun _ => (tagsOn hk _).map _
  · exact (valid h ..).map _
  · exact ite (fun _ => pure _) fun _ => (test inj ..).map _
  · split
    · next V _ hV =>
      split
      · refine ite (fun hg => map _ (Path.mapM _ fun i hi => ?_)) fun _ => pure _
        split
        · next G hG => exact ite (fun _ => part h _ _ _ _ fun j hj hc =>
            (hs V hV j ((hg.2 i (List.mem_range.1 hi) G hG).1 hj)).elim (hk j hc) fun e => e ▸ h) fun _ => pure _
        · exact pure _
      · exact pure _
      · exact (ask (x := .coin ..) trivial).map _
      · exact (tagsOn hk _).map _
      · exact (valid h ..).map _
      · exact pure _
      · exact (tagsOn hk _).bind fun _ => pure _
      · split
        · refine (reach ..).bind fun _ => ?_
          split
          · exact (hand inj ..).bind fun _ => pure _
          · exact pure _
        · exact (pure _).bind fun _ => pure _
      · exact (valid h ..).bind fun _ => pure _
      · exact pure _
    · exact pure _
theorem checkList (σ n) (x : Proc p π) (M e a b c) : Safe enc A (checkList enc σ n x M e a b c) :=
  bind (Path.each' fun _ => elim (pure _) fun _ _ => signedBy' ..) fun _ => bind (Path.each' fun _ => signedBy' ..) fun _ =>
    bind (Path.each' fun _ => ite (fun _ => pure _) fun _ => ite (fun _ => linkTo ..) fun _ => pure _) fun _ => pure _
theorem rest (inj : Injective enc) (x : Proc p π) (M e links c k) (h : A (x.job, M) x.party) : Safe enc A (dealRest enc x M e links c k) :=
  bind (Path.each' fun _ => ask (x := .kappa ..) fun _ => h) fun _ =>
    bind (Path.each' fun _ => (ask (x := .stream ..) fun _ => h).map _) fun _ =>
      bind (Path.each' fun _ => elim (pure _) fun _ _ => (masked ..).map _) fun _ => (ask (x := .deal ..) trivial).bind fun _ =>
        (sign inj _ fun _ _ e => by cases e; exact h).bind fun _ => pure _
theorem drive (inj : Injective enc) {τ z} {ρ : Reader z τ} {s : State p π} {t} (g : Good ρ enc s t) {mv : Move p π}
    (hm : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none) :
    Safe enc (fun sid i => (s.dealer sid i).isSome) (drive enc Γ H E mv s) := by
  unfold Records.drive
  split
  · exact (use (x := .enrol ..) trivial).map _
  · split
    · exact (use (x := .key ..) trivial).bind fun _ => (sign inj _ nofun).bind fun _ => pure _
    · exact pure _
  · split
    · exact bind (elim (pure _) fun _ _ => checkRecord ..) fun _ =>
        ite (fun _ => bind (Path.closed _) fun _ => (sign inj _ nofun).bind fun _ => pure _) fun _ => pure _
    · exact pure _
  · refine (arrive ..).bind fun _ => ?_
    split <;> exact pure _
  · next e => simp [Move.kind, e] at hm
  · exact pure _
  · next x _ _ _ _ _ _ _ =>
    refine elim (pure _) fun M hM => ?_
    have hx : s.procs[_]? = some x := ‹_›
    have f := g.procs _ x hx
    refine step inj _ ?_ (fun i hi hk => ?_) f.script _ _ _
    · exact Option.isSome_iff_exists.2 ⟨_, State.dealer_iff.2 ⟨(f.dealt M hM).1, hx, rfl, rfl, by simp [hM]⟩⟩
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨y, hy, -⟩ := f.keys M hM i hi k hk
      exact Option.isSome_iff_exists.2 ⟨y, hy⟩
  · exact pure _
end Safe
end Gyre.Records
