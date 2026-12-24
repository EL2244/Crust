import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.BridgeTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # From a relay's run on a shadow to trees on calls with a bit -/
noncomputable section
namespace Quantum.Tagged
open Classical Function Common
variable {Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

theorem calls_tag_msg {c : G × Bool → Bool} (hc : ∀ g, c (g, true) = false) (f : Prog G RG β) :
    Law.Calls c (tag true f) 0 := by
  induction f with
  | ret b => trivial
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨by simp [hc], fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
theorem calls_tag_none {c : G × Bool → Bool} (b : Bool) (v : (z : Z) → V z) {p : Prog (G ⊕ Z) (Two RG V) β}
    (h : Law.Calls (fun _ => true) p 0) : Law.Calls c (tag b (fixSide v p)) 0 := by
  induction p with
  | ret b => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact absurd h.1 (by simp)
theorem calls_plain_none {a c : G → Bool} (hc : ∀ g, a g → c g = false) {f : Prog G RG β} {k : ℕ} (h : Law.Plain a f k) :
    Law.Calls c f 0 := by
  induction f generalizing k with
  | ret b => trivial
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨by simp [hc x h.1], fun r => Law.calls_mono (ih r (h.2.2 r)) (Nat.zero_le _)⟩
theorem plain_wider {a a' : G → Bool} (ha : ∀ g, a g → a' g) {f : Prog G RG β} {k : ℕ} (h : Law.Plain a f k) :
    Law.Plain a' f k := by
  induction f generalizing k with
  | ret b => trivial
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨ha x h.1, h.2.1, fun r => ih r (h.2.2 r)⟩

variable {W : Relay R RG} {o o' : Q → Bool} (v : (z : W.Z) → W.V z) {a : G → Bool} {k : ℕ}
  (hW : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer) {ok : Prog Q R S.V → Prop}
include hW
/-- Calls with the bit false come from classical calls that the second mark counts. -/
theorem caps_second (h0 : ∀ x s, o x → ¬ o' x → Law.Calls (fun _ => true) (W.answer x s) 0) {t : Tree S Q R α} {q d h : ℕ}
    (ht : t.Caps o' ok q d h) (s : W.σ) :
    (closed W o v t s).Caps (fun y => !y.2) (fun f' => ∃ f s, ok f ∧ f' = tag false (served W v f s)) q d (k * h) := by
  induction t generalizing q d h s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (ht b hb) s
  | ask x f ih =>
    refine caps_after.2 ?_
    have free (c : Law.Calls (fun y : G × Bool => !y.2) (tag (!o x) (fixSide v (W.answer x s))) 0) :
        Law.Spends (fun y : G × Bool => !y.2) (tag (!o x) (fixSide v (W.answer x s))) (k * h) fun r m =>
          (closed W o v (f r.1) r.2).Caps (fun y => !y.2)
            (fun f' => ∃ f s, ok f ∧ f' = tag false (served W v f s)) q d m :=
      Law.spends_of_calls c (Nat.zero_le _) fun r m hm => (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl
        ((Nat.mul_le_mul_left k (Nat.sub_le ..)).trans (by simpa using hm))
    cases hx : o x with
    | false => rw [hx] at free; exact free (calls_tag_true _)
    | true =>
      by_cases hx' : o' x = true
      · obtain ⟨g, pl, e⟩ := hW x s hx
        have h1 : 1 ≤ h := by simpa [hx'] using ht.1
        have c : Law.Calls (fun y : G × Bool => !y.2) (tag (!true) (fixSide v (W.answer x s))) k := by
          rw [e, Law.map_eq, fixSide_bind, tag_bind]
          exact Law.calls_map.2 ((plain_tag (plain_fixSide v pl)).calls_any _)
        refine Law.spends_of_calls c (Nat.le_mul_of_pos_right k h1) fun r m hm => ?_
        refine (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl (le_trans ?_ hm)
        rw [hx', Nat.mul_sub]; simp
      · rw [hx] at free; exact free (calls_tag_none _ v (h0 x s hx hx'))
  | act m op f ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f t ih => exact ⟨fun x => ⟨f x, s, ht.1 x, rfl⟩, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
/-- Each call with the bit false has the mark a. -/
theorem caps_only {t : Tree S Q R α} {q d h : ℕ} (ht : t.Caps o' ok q d h) (s : W.σ) :
    (closed W o v t s).Caps (fun y => !y.2 && !a y.1) (fun f' => ∃ f s, ok f ∧ f' = tag false (served W v f s)) q d 0 := by
  induction t generalizing q d h s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (ht b hb) s
  | ask x f ih =>
    refine caps_after.2 (Law.spends_of_calls (k := 0) ?_ le_rfl fun r m _ =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl (Nat.zero_le _))
    cases hx : o x with
    | false => exact calls_tag_msg (fun _ => rfl) _
    | true =>
      obtain ⟨g, pl, e⟩ := hW x s hx
      change Law.Calls _ (tag false (fixSide v (W.answer x s))) 0
      rw [e, Law.map_eq, fixSide_bind, tag_bind]
      refine Law.calls_map.2 (calls_plain_none (fun y hy => ?_) (plain_tag (plain_fixSide v pl)))
      revert hy; cases a y.1 <;> cases y.2 <;> simp
  | act m op f ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f t ih => exact ⟨fun x => ⟨f x, s, ht.1 x, rfl⟩, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
/-- shadow_closed, for counts under any mark. -/
theorem shadow_second (hok : ∀ f, ok f → ∃ j, Law.Plain o f j) {t : Tree S Q R α} {q d h : ℕ} (ht : t.Caps o' ok q d h) (ψ)
    (s : W.σ) : Alike ((closed W o v t s).shadow ψ) (marks W o v (t.shadow ψ) s) := by
  induction t generalizing q d h ψ s with
  | ret a => exact .ret a
  | draw p f ih => exact .draw p fun b hb => ih b (ht b hb) ψ s
  | ask x f ih =>
    rw [closed, shadow_after]
    exact .bind_right _ fun r => ih r.1 (ht.2 r.1) ψ r.2
  | act m op f ih => exact .draw _ fun i _ => ih i (ht.2 i) _ s
  | layer l f t ih =>
    change Alike ((every fun x => tag false (served W v (f x) s)).bind (fun u => (closed W o v t s).shadow (shift l u ψ)))
      (marks W o v ((every f).bind fun u => t.shadow (shift l u ψ)) s)
    unfold every
    rw [Law.map_bind, Law.map_bind, marks_each v hW _ fun i => hok _ (ht.1 _)]
    exact .bind_right _ fun u => ih ht.2.2.2 _ s
end Quantum.Tagged
end
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- o' marks the adversary's classical calls that h counts, and the relay answers its other calls of oracles by no call. -/
theorem marked_trees {Q : Type} {R : Q → Type} [Nonempty α] (A : Attacker Unit Q R α) (W : Relay R fun c : Probe X => Y c.point)
    (o o' : Q → Bool) (ok) (a : Probe X → Bool) (pt : X → Bool) (k J q d h n n' : ℕ) (ha : ∀ c, a c → c matches .ask _)
    (hA : A.Meets o' ok q d h) (hok : ∀ f, ok f → ∃ j, Law.Plain o f j)
    (h0 : ∀ x s, o x → ¬ o' x → Law.Calls (fun _ => true) (W.answer x s) 0)
    (hJ : ∀ f s v, ok f → Law.Plain a (fixSide v (Prod.fst <$> f.serve W.answer s)) J)
    (hn : W.Fits o a (fun _ => true) (A.shadow ()) k n) (hn' : W.Fits o a (fun c => pt c.point) (A.shadow ()) k n')
    (μ : (x : X) → PMF (Y x)) (E : Set ((x : X) × Y x) → Prop) (e : ℝ≥0∞)
    (he : ∀ T : Tree A.S (Bit X) (Bit.Reply Y) α, Counts T (fun c => a c.1) pt J q d (k * h) n n' →
      looked μ E (T.shadow A.start) ≤ e) :
    looked μ E ((W.marked o).run (A.shadow ())) ≤ e := by
  obtain ⟨Ω, mΩ, ν, prob, val, hval, hmean⟩ := sideMean W.Z W.V W.ν
  have hW := hn.1
  have caps (g : Ω) := Tagged.caps_second (val g) hW h0 (hA.2 ()) W.start
  have only (g : Ω) := Tagged.caps_only (val g) hW (hA.2 ()) W.start
  have cut (g : Ω) := prune _ _ _ A.S (Tagged.closed W o (val g) (A.tree ()) W.start) A.start (fun y => a y.1 && !y.2)
    ⟨_, _, _, _, _, caps g, by
      rintro _ ⟨f, s, hf, rfl⟩
      exact ⟨_, Tagged.plain_tag (hJ f s (val g) hf)⟩⟩
  choose T keeps paths alike using cut
  have same (g : Ω) := Tagged.shadow_second (val g) hW hok (hA.2 ()) A.start W.start
  have follow (g : Ω) : Paths (fun y : Bit X => a y.1 && !y.2) (T g).skel ((W.marked o).run (A.shadow ())) := by
    intro l e w
    obtain ⟨l', w', e'⟩ := paths g l e w
    have w₁ := (Tagged.walk_alike (same g)).1 w'
    rw [Tagged.marks_eq] at w₁
    exact ⟨l', sideWalk.1 _ _ _ _ _ W.ν _ _ _ _ (hval g) w₁, e'⟩
  have counts (g : Ω) : Counts (T g) (fun c => a c.1) pt J q d (k * h) n n' := by
    refine ⟨(keeps g _ _ _ _ _ (caps g)).unmark.mono ?_ le_rfl le_rfl le_rfl, fun c => ha c.1,
      (keeps g _ _ _ _ _ (only g)).skel, (keeps g _ _ _ _ _ (caps g)).skel, ?_, ?_⟩
    · rintro _ ⟨f, s, hf, rfl⟩
      refine Tagged.plain_wider (fun y hy => ?_) (Tagged.plain_tag (hJ f s (val g) hf))
      revert hy; cases a y.1 <;> simp
    · refine Tagged.calls_of_paths (follow g) (fun y hy => ?_) (by simpa using hn.2)
      revert hy; cases a y.1 <;> cases y.2 <;> simp
    · refine Tagged.calls_of_paths (follow g) (fun y hy => ?_) (by simpa [Bool.and_comm] using hn'.2)
      revert hy; cases a y.1 <;> cases y.2 <;> simp
  have key := (hmean (Bit X) α (Seen Y) (Bit.Reply Y) (Prod.fst <$> (A.shadow ()).serve (W.marked o).answer W.start)
    (seen μ) (fun _ => none, ∅) fun r => if E r.2.2 then 1 else 0).2
  refine (le_of_eq key).trans ((MeasureTheory.lintegral_mono fun g => ?_).trans_eq
    (b := ∫⁻ _, e ∂ν) (by simp))
  refine le_trans (le_of_eq ?_) (he (T g) (counts g))
  unfold looked Quantum.mean
  rw [((alike g).trans (same g)).lawWith_eq, Tagged.marks_eq]
  rfl
end Common.Walk
