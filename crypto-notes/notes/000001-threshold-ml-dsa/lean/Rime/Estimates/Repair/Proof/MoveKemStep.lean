import Rime.Estimates.Repair.Proof.MoveKemRel
import Rime.Estimates.Repair.Proof.MoveKemServe
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
def Couple (x : Call T) (u : (Over G × Still.State T) × Tab (V3 T)) (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) :
    Prop :=
  LC law3 law5 (Law.nest (moves 1 T).host down x u.1) u.2 (Law.nest (toLasting T c).host (U5 true T c) x v.1) v.2
    fun r A r' B => r.1 = r'.1 ∧ Rel (r.2, A) (r'.2, B)
def markShaped : Z3 T → Bool | .inl sp => (Shaped sp).isSome | .inr _ => false
def markSpot : Z3 T → Bool | .inl _ => true | .inr _ => false
theorem couple_lost (x : Call T) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (h : s.lost = true) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) : Couple c x ((s, t), A) (((s, t), b), B) := by
  unfold Couple; dsimp only
  erw [host_lost h, hostL_lost true c h]
  have calls : Law.Calls markSpot (((·, s) <$> refused x : Mid T _).serve down t) 0 := by
    refine calls_serve_down (fun _ => true) ?_ t
    refine calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    cases x <;> first | trivial | exact calls_call _ (Nat.zero_le _)
  have lv : Leaves (fun y => y.1.2 = s) (((·, s) <$> refused x : Mid T _).serve down t) :=
    leaves_serve (P := fun y : _ × Over G => y.2 = s) (leaves_map _ fun _ => rfl) t
  refine ((LC.left (μ := Lasting.law) markSpot _ A B calls fun z hz => ?_).leaves lv).map fun r A₁ r' B₁ ⟨⟨e, ha, _, _⟩, hs⟩ => ?_
  · rcases z with z | o
    · simp [markSpot] at hz
    · exact ag o
  · subst e
    refine ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun hl => ?_⟩
    simp only [hs, h] at hl; exact absurd hl (by simp)

omit M in
theorem leaves_checked {lv : ℕ} {s : Over G} {r : RecoveryData G} {no : β} {f : Dig → Over G → Mid T (β × Over G)}
    {Q : β × Over G → Prop} (hno : Q (no, s)) (hlost : ∀ s' : Over G, s'.lost = true → Q (no, s'))
    (hf : ∀ gid pub, gid ∉ s.far → Leaves Q (f gid { s with near := (gid, pub) :: s.near })) (hlv : 1 ≤ lv) :
    Leaves Q (checked lv s r no f) := by
  unfold checked
  refine leaves_bind (leaves_true _) fun o _ => ?_
  rcases o with _ | g
  · exact hno
  · dsimp only; split_ifs with hc
    · exact hlost _ rfl
    · exact hf _ _ fun h => hc ⟨hlv, .inl h⟩
omit M in
theorem calm_near (s : Over G) (gid : Dig) (pub : Public G) (hf : gid ∉ s.far) : Calm s { s with near := (gid, pub) :: s.near } :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun _ h => .inl h, fun g h h' => by
    rcases List.mem_cons.1 h with e | e
    · have e' : g = gid := e
      subst e'; exact absurd h' hf
    · exact ⟨e, h'⟩⟩
omit M in
theorem calm_join (s : Over G) (gid : Dig) (pub : Public G) (hf : gid ∉ s.far) (ok : Bool) (h : Home G) {i : Party G}
    (hi : Honest i) : Calm s (({ s with near := (gid, pub) :: s.near } : Over G).join ok h gid i) := by
  unfold Over.join; split
  · refine ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun y hy => ?_, (calm_near s gid pub hf).2.2.2.2.2.2⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact .inl hy
    · rw [List.mem_singleton] at hy; subst hy
      exact .inr ⟨hi, List.mem_map_of_mem (f := fun y : Dig × Public G => y.1) (List.mem_cons_self ..)⟩
  · exact calm_near s gid pub hf
theorem calm_act {x : Call T} (s : Over G) (h1 : ∀ k r q, x ≠ .publish k r q) (h2 : ∀ n q ek, x ≠ .give n q ek)
    (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) :
    Leaves (fun y => Calm s y.2 ∨ y.2.lost = true) (act 1 x s) := by
  have mp {γ : Type} {p : Mid T γ} {f : γ → x.Reply × Over G} (hf : ∀ a, Calm s (f a).2) :
      Leaves (fun y : x.Reply × Over G => Calm s y.2 ∨ y.2.lost = true) (f <$> p) := leaves_map _ fun a => .inl (hf a)
  have k : Calm s s := Calm.refl s
  cases x with
  | ora z => exact mp fun _ => k
  | name p =>
    show Leaves _ (if _ then _ else _); split
    exacts [mp fun _ => ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩, .inl k]
  | start i => exact mp fun _ => k
  | step m r => exact mp fun _ => k
  | recover i r =>
    show Leaves _ (if _ then _ else _); split
    · exact leaves_checked (.inl k) (fun _ h => .inr h) (fun gid pub hf => mp fun _ => calm_join s gid pub hf _ _ ‹Honest i›) le_rfl
    · exact .inl k
  | request n l y => exact mp fun _ => k
  | away i y => exact mp fun _ => by split <;> exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩
  | reload k' r q b =>
    show Leaves _ (if _ then _ else _); split
    · have hq : Honest q := ‹k' < M.devices ∧ Honest q›.2
      refine leaves_checked (.inl k) (fun _ h => .inr h) (fun gid pub hf => ?_) le_rfl
      split
      · exact .inl (calm_near s gid pub hf)
      · split
        · cases (({ s with near := (gid, pub) :: s.near } : Over G).lids.find? fun o => o.k = k' ∧ o.gid = gid ∧ o.q = q ∧ o.b = b) with
          | none => exact .inl (calm_near s gid pub hf)
          | some o => exact mp fun _ => calm_join s gid pub hf _ _ hq
        · refine leaves_bind (leaves_true _) fun o _ => ?_
          cases o with
          | none => exact .inl (calm_near s gid pub hf)
          | some y => exact mp fun _ => calm_join s gid pub hf _ _ hq
    · exact .inl k
  | bare k' y => exact mp fun _ => k
  | publish k' r q => exact (h1 k' r q rfl).elim
  | give n q ek => exact (h2 n q ek rfl).elim
  | take k' r q l => exact (h3 k' r q l rfl).elim
  | other h w y => exact (h4 h w y rfl).elim
theorem lastAct_up {x : Call T} (s : Over G) (h1 : ∀ k r q, x ≠ .publish k r q) (h2 : ∀ n q ek, x ≠ .give n q ek)
    (h3 : ∀ k r q l, x ≠ .take k r q l) : lastAct x s = up (act 1 x s) := by
  cases x <;> first | rfl | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ _ rfl).elim | exact (h3 _ _ _ _ rfl).elim
theorem couple_act {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false) (g : Good s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (h1 : ∀ k r q, x ≠ .publish k r q)
    (h2 : ∀ n q ek, x ≠ .give n q ek) (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) :
    Couple c x ((s, t), A) (((s, t), b), B) := by
  unfold Couple; dsimp only
  erw [host_live hl, hostL_live true c hl, lastAct_up s h1 h2 h3, serve_up, Functor.map_map]
  have calls : Law.Calls markShaped ((act 1 x s).serve down t) 0 :=
    calls_serve_down (fun sp => (Shaped sp).isSome) (calls_act s h1 h2 h3 h4) t
  have lv := leaves_serve (H := down) (P := fun y : x.Reply × Over G => Calm s y.2 ∨ y.2.lost = true) (calm_act s h1 h2 h3 h4) t
  refine ((LC.left (μ := Lasting.law) markShaped _ A B calls fun z hz => ?_).leaves lv).map
    fun r A₁ r' B₁ ⟨⟨e, ha, hb, hw⟩, hs⟩ => ?_
  · rcases z with sp | o
    · exact g.same sp fun hm => by obtain ⟨gid, e, -⟩ := g.moved hm; simp [markShaped, e] at hz
    · exact ag o
  · subst e
    refine ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun hl' => ?_⟩
    rcases hs with hs | hs
    · refine g.calm hs (fun sp gid e _ => hb (.inl sp) (by simp [markShaped, e])) (fun sp hm => ?_) (fun sp hm => ?_) hw
      · obtain ⟨gid, e, -⟩ := g.moved hm; exact (hb (.inl sp) (by simp [markShaped, e])).1
      · cases e : Shaped sp with
        | none => exact ha (.inl sp) (by simp [markShaped, e])
        | some gid =>
          show A₁ (.inl sp) = B₁ (.inl (.inl sp))
          rw [(hb (.inl sp) (by simp [markShaped, e])).1, (hb (.inl sp) (by simp [markShaped, e])).2]; exact g.same sp hm
    · simp [hs] at hl'
end Rime.Estimates.Repair.Moves.Kem
