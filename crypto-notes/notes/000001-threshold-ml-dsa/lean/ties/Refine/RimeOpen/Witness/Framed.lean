import Refine.RimeOpen.Proof.FramedTop
import Refine.RimeOpen.Witness.Forges
import Refine.RimeOpen.Witness.Reach
/-! # Controls for the game on the public calls of the signer -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Frames
attribute [local instance] plainForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open Reach (kind ends)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

/-- At some functions and counts that meet the premises of BoundedFramed, an adversary with no call of a hash and one message wins with a
chance above zero. It names the description and runs no call of OpenSigner. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ℓ ∈ lines, ∃ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) ∧
  ∃ (U : PieceSet (G φ κ)) (i : Fin ℓ.n) (y : Bound.Choice) (k : Model.Counts), Bound.Fit U i ∧ y.Ok ∧ Outer.Covers (φ.world κ) k ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ least win, 0 < chanceFramed code k least win A
/-- A message with its reply. -/
abbrev Said (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := (Call φ κ × Slice U8) × Option Bytes
/-- The network sends the messages in turn, and ends with them and their replies after those of r. -/
def script : List (Call φ κ × Slice U8) → List (Said φ κ) → Prog (Sent φ κ) (Heard φ κ) (List (Said φ κ))
  | [], r => .ret r | y :: l, r => .ask (.inr y) fun x => script l (r ++ [(y, x)])
/-- A reply in a session begins with the head on the key's name and the party of the process, the step and the request (stepOf). -/
def Under (O : Oracles φ κ) (s : State φ κ) (x : Said φ κ) : Prop := ∀ z ∈ stepOf x.1, ∀ v ∈ x.2,
  ∃ w ∈ s.processes[z.1]?, Host.head O w.2.2.gid (w.2.1.val + 1) z.2.1 (bytes z.2.2.val) <+: v
/-- The value behind the head. -/
def behind (x : Said φ κ) : Option Bytes := if (stepOf x.1).isSome then x.2.map (·.drop 64) else x.2
/-- The chance that the replies stand under their heads and that the values behind these end as in Reach.signs, on the tables g. -/
def signs (code : Tables φ κ → rime.Ext) (S : SignerSet (G φ κ)) (f : Forgery (G φ κ)) (calls : List (Call φ κ × Slice U8)) (g : Tables φ κ) :
    ENNReal := ((unif (Fin ℓ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (hostFramed code g) (script calls [])
      ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, false⟩).map fun z => !z.2.crashed &&
      !z.2.void && value (oracle g.oracles) () (ends S f (z.1.map behind) z.2.judged) && decide (∀ x ∈ z.1, Under g.oracles z.2 x)) true
/-- With no corrupt party, all parties make a key and recover, and each signer set then runs a session on the public calls to this end,
with a chance above zero over the tables. No request for two signers is sent. -/
def Reaches (ℓ : Line) : Prop := ∃ (φ : Fns) (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∀ S, ∃ f calls, calls.map (kind ·.1) = ([("name", 1), ("start", ℓ.n), ("deliver", 4 * ℓ.n),
    ("recover", ℓ.n), ("offer", ℓ.t), ("commit", ℓ.t), ("reveal", ℓ.t), ("sign", ℓ.t)].flatMap fun x => .replicate x.2 x.1) ∧
    Measurable (signs code S f calls) ∧ 0 < ∫⁻ g, signs code S f calls g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure

theorem wins (R : Refines) (I : Identifies) : Wins :=
  ⟨_, Forges.line, .head _, Forges.caps, fun g => Witness.outside _ g.oracles, fun g => Witness.outside_computes _ g.oracles, ⟨{1}, rfl⟩, (0 : Fin 2),
    ⟨1024, 2 ^ 18, 480⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨by show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)); decide, Finset.Subset.refl _,
      by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide, by simp [Forges.caps], fun _ _ _ _ _ _ => rfl⟩,
    by norm_num [Bound.Choice.Ok], by simp [Outer.Covers, Forges.caps],
    fun _ => .ask (.inr (.name Forges.desc, (alloc.vec.Vec.new U8).deref)) fun _ => .ret Forges.out,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun least win => Forges.forged R I least _ (fun g => Witness.outside_computes _ g.oracles) win⟩
section
variable [rime.Ext] {O : Oracles φ κ} {s s' : State φ κ} {c₁ c₂ r} {y : Call φ κ × Slice U8} (e : serve O c₁ c₂ y.1 s = ok (r, s'))
include e
theorem grows {n : ℕ} {w} (h : w ∈ s.processes[n]?) : w ∈ s'.processes[n]? := by
  by_cases c : ∃ p, y.1 = .name p
  · obtain ⟨p, c⟩ := c
    rw [c] at e
    cases Result.ok_injective e
    split <;> exact h
  by_cases c' : ∃ i b, y.1 = .recover i b
  · obtain ⟨i, b, c'⟩ := c'
    rw [c'] at e
    obtain ⟨-, -, ⟨-, a⟩ | ⟨-, _, _, _, _, -, -, -, a⟩⟩ := serve_recover e <;> rw [a]
    · exact h
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  rw [(serve_same (fun p a => c ⟨p, a⟩) (fun i b a => c' ⟨i, b, a⟩) e).1]; exact h
theorem nobody {m step q} (h : stepOf y = some (m, step, q)) (n : s.processes[m]? = none) : r = none := by
  obtain ⟨y, b⟩ := y
  cases y <;> cases h <;> simp only [serve, n, Option.elim_none] at e <;> cases Result.ok_injective e <;> rfl
theorem tagged : behind (y, tag O s y r) = r ∧ Under O s' (y, tag O s y r) := by
  cases h : stepOf y with
  | none => exact ⟨by simp only [behind, tag, h, Option.isSome_none, Bool.false_eq_true, if_false], fun _ a => by rw [h] at a; cases a⟩
  | some z =>
    obtain ⟨m, step, q⟩ := z
    rcases r with _ | v
    · simp only [behind, tag, h, Option.map_none, ite_self, true_and]; exact fun _ _ _ a => by cases a
    cases n : s.processes[m]? with
    | none => cases nobody e h n
    | some w =>
      simp only [behind, tag, h, n, Option.isSome_some, if_true, Option.map_some, List.drop_left' (head_length ..), true_and]
      intro _ a _ b
      rw [h] at a; cases a; cases b
      exact ⟨w, grows e n, List.prefix_append ..⟩
end
theorem script_same {D L} (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext) (g : Tables φ κ) (hc : Computes (X := code g) φ g.oracles)
    (M : Meets (X := code g) g.oracles D L) (A : @Acknowledges _ _ _ (code g) g.oracles) (vk) (F : List (Option Bytes) → State φ κ → Bool) :
    ∀ l r s, (∀ y ∈ l, Passes y) → Runs g.oracles L vk s → (∀ x ∈ r, Under g.oracles s x) →
      (lawWith (hostFramed code g) (script l r) s).map (fun z => F (z.1.map behind) z.2 && decide (∀ x ∈ z.1, Under g.oracles z.2 x)) =
        (lawWith (host code g) (Reach.script (l.map (·.1)) (r.map behind)) s).map fun z => F z.1 z.2
  | [], r, s, _, _, u => by simp only [script, List.map_nil, Reach.script, lawWith, PMF.pure_map, decide_eq_true u, Bool.and_true]
  | y :: l, r, s, hl, h, u => by
    let _ := code g
    have ih := fun r s => script_same hℓ code g hc M A vk F l r s fun y a => hl y (.tail _ a)
    have more {r : List (Said φ κ)} {x s} (a : ∀ x ∈ r, Under g.oracles s x) (b : Under g.oracles s x) : ∀ z ∈ r ++ [x], Under g.oracles s z :=
      fun z c => (List.mem_append.1 c).elim (a z) fun c => List.mem_singleton.1 c ▸ b
    simp only [script, List.map_cons, Reach.script, lawWith, PMF.map_bind, hostFramed, host]
    cases hv : s.void with
    | true =>
      simp only [if_true, PMF.pure_bind]
      simpa only [List.map_append, List.map_cons, List.map_nil, behind, Option.map_none, ite_self] using
        ih (r ++ [(y, none)]) s h (more u fun _ _ _ a => by cases a)
    | false =>
      obtain ⟨f, m, sim⟩ := h.resolve_left (by simp [hv])
      obtain ⟨w, hw⟩ := served M A sim y.1
      simp only [Bool.false_eq_true, if_false, PMF.monad_map_eq_map, PMF.bind_map]
      refine congrArg _ (funext fun τ => ?_)
      obtain ⟨t1, t2⟩ := tagged (hw τ).1
      simp only [comp_def, framed_call hℓ hc M sim (hl y (.head _)) (hw τ).1, (hw τ).1, returned_ok, Option.getD_some]
      simpa only [List.map_append, List.map_cons, List.map_nil, t1] using ih (r ++ [(y, tag g.oracles s y (w τ).1)]) _ (hw τ).2
        (more (fun x a z b v c => let ⟨p, d, e⟩ := u x a z b v c; ⟨p, grows (hw τ).1 d, e⟩) t2)
theorem reaches (R : Refines) (I : Identifies) : ∀ ℓ ∈ lines, Reaches ℓ := fun ℓ hℓ => by
  obtain ⟨φ, κ, code, all, a, hc, c⟩ := Reach.roomy (OpenTie.Witness.toy hℓ) R I
  refine ⟨φ, κ, code, a, hc, fun S => ?_⟩
  obtain ⟨f, calls, kinds, pos, room⟩ := c S
  obtain ⟨q, hq⟩ := Reach.small (List.replicate 32 0) (by decide)
  have lq : q.length = 32 := by simpa using congrArg List.length hq
  have same : signs code S f (calls.map (·, q)) = Reach.signs code S f calls := funext fun g => by
    let _ := code g
    obtain ⟨D, L, M⟩ := meets R hℓ (hc g)
    refine congrArg (fun p : PMF Bool => p true) (congrArg (unif _).bind (funext fun seed => ?_))
    have e := keys_made I (hc g) seed
    rw [e, returned_ok, Option.elim_some, Option.elim_some]
    have := script_same hℓ code g (hc g) M (I φ κ _ (hc g)).1 _
      (fun r s => !s.crashed && !s.void && value (oracle g.oracles) () (ends S f r s.judged)) (calls.map (·, q)) [] _
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have := room z hz
        cases z <;> first | trivial | exact lq | exact this | exact this.elim)
      (started I (hc g) e fun ⟨j, a, b⟩ => by simp [a, all] at b) nofun
    simpa only [List.map_map, comp_def, List.map_id', List.map_nil] using this
  exact ⟨f, calls.map (·, q), by rw [List.map_map]; exact kinds, same ▸ pos⟩
end Rime.Tie.OpenTie.Code.Frames
