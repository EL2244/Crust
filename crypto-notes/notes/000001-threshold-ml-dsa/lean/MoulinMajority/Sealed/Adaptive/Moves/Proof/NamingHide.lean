import MoulinMajority.Sealed.Adaptive.Moves.Proof.NamingBase
/-! # Names: the host of Hide, and shifts of its names -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ} {α : Type}

/-! ## The host -/
/-- A call of the oracle shows no name that is not released. -/
def probe (b : Bool) (s : Kept G M) : (x : Ser G) → Op (Wide G M) x.Ans
  | .aid (.showKey ..) | .aid (.showSeed ..) | .aid (.addSeeds ..) => .now 0
  | x => (veiled b x s).map Prod.fst
def Ser.split : Ser G → Option (Dig × Rest G)
  | .aid (.ask (.streams n a)) => some (n, .streams a) | .aid (.ask (.bindKey n rid p)) => some (n, .bindKey rid p)
  | .aid (.ask (.bindSeed n u i c)) => some (n, .bindSeed u i c) | .aid (.ask (.dither n rid salt i c)) => some (n, .dither rid salt i c)
  | _ => none
/-- The call names a handle that is not released. -/
def Waits (s : Kept G M) (x : Ser G) : Prop := ∃ z ∈ x.split, ∃ h, ¬ s.2.Out h ∧ s.1 h = z.1 ∧ may h z.2
def cloak (G : Setup) (M : ℕ) : Hide.Host (Ser.Ans (G := G)) (Ser.Ans (G := G)) (Wide G M) where
  σ := Kept G M
  ν := wideLaw G M
  start := .draw (unif (Names G M)) fun f => .ret (f, {})
  send x s := (veiled false x s).run
  read b s x := (probe b s x).run
  hit s x := .ret (decide (Waits s x))
theorem reader_same {s : Kept G M} {n r} (u : ¬ ∃ h, ¬ s.2.Out h ∧ s.1 h = n ∧ may h r) : reader true s n r = reader false s n r := by
  unfold reader
  split
  · rfl
  · next v =>
    rw [dif_neg fun w => ?_, dif_neg fun w => by cases w.1]
    obtain ⟨h, e⟩ := w.2
    by_cases o : s.2.Out h
    exacts [v ⟨h, o, e⟩, u ⟨h, o, e⟩]
theorem veiled_same {s : Kept G M} {x : Ser G} (u : ¬ Waits s x) : veiled true x s = veiled false x s := by
  cases x with
  | aid x =>
    cases x with
    | ask x =>
      cases x with
      | streams | bindKey | bindSeed | dither => exact congrArg (rd _ _ s) (reader_same fun w => u ⟨_, rfl, w⟩)
      | _ => rfl
    | _ => rfl
  | _ => rfl
theorem cloak_ok : (cloak G M).Ok := by
  refine ⟨fun b s p => ?_, fun _ _ => trivial, fun g s p e => ?_⟩
  · show NoDraw (probe b s p).run
    cases probe b s p
    exacts [trivial, fun _ => trivial]
  · have u : ¬ Waits s p := fun u => by
      have := congrArg (· true) e
      simp [cloak, fixed, u] at this
    show fixed g (probe true s p).run = fixed g (probe false s p).run
    have : probe true s p = probe false s p := by
      unfold probe; split <;> first | rfl | rw [veiled_same u]
    rw [this]
def face (b : Bool) : (c : Hide.Call (Ser G) (Ser G)) → Kept G M → Op (Wide G M) (c.Reply Ser.Ans Ser.Ans × Kept G M)
  | .send x, s => veiled false x s
  | .ask x, s | .look x, s => (probe b s x).map (·, s)
theorem cloak_chance (b : Bool) (D : Hide.Player (Ser.Ans (G := G)) (Ser.Ans (G := G)) α) (out : α → Kept G M → Bool) :
    Hide.chance (cloak G M) b D (fun a s => .ret (out a s)) = (avg (unif (Names G M)) fun f =>
      worth (wideLaw G M) (face b) (fun a s => indB (out a s)) D (f, {}) fun _ => none).toReal := by
  have e : (cloak G M).answer b = fun c s => (face b c s).run := by
    funext c s
    rcases c with c | p | p
    exacts [rfl, (Op.run_map ..).symm, (Op.run_map ..).symm]
  unfold Hide.chance
  rw [e]
  congr 1
  refine (PMF.bind_apply ..).trans (tsum_congr fun f => congrArg _ ?_)
  exact Key.lazy_end D out

/-! ## Shifts of names, group by group -/
abbrev Grp (G : Setup) (M : ℕ) := (Party G × Dig × Fin 64) ⊕ Handle G M
def Pub.grp (u : Pub G) : Handle G M → Grp G M
  | .inl h => .inr (.inl h)
  | .inr h => ((u.sown[h.1]?).filter (·.i = h.2.1)).elim (.inr (.inr h)) fun x => .inl (x.i, x.rid, h.2.2)
def mix (u : Pub G) (g : Names G M) (δ : Grp G M → Dig) : Names G M := fun h => if u.Out h then g h else plus (g h) (δ (u.grp h))
theorem out_grp (u : Pub G) {h h' : Handle G M} (e : u.grp h = u.grp h') (o : u.Out h) : u.Out h' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · cases e; exact o
  · simp only [Pub.grp] at e
    cases w : (u.sown[h'.1]?).filter (·.i = h'.2.1) <;> rw [w] at e <;> cases e
  · obtain ⟨x, m, i, -⟩ := o
    simp only [Pub.grp, Option.mem_def.1 m, Option.filter, i, decide_true, if_true, Option.elim] at e; cases e
  · obtain ⟨x, m, i, r⟩ := o
    simp only [Pub.grp, Option.mem_def.1 m, Option.filter, i, decide_true, if_true, Option.elim_some] at e
    cases w : (u.sown[h'.1]?).filter (·.i = h'.2.1) with
    | none => simp only [Option.filter] at w; rw [w] at e; cases e
    | some y =>
      obtain ⟨w₁, w₂⟩ := Option.filter_eq_some_iff.1 w
      simp only [Option.filter] at w; rw [w] at e
      have e := Sum.inl.inj e
      exact ⟨y, w₁, of_decide_eq_true w₂, r.imp (fun r => by rw [← e, ← i]; exact r) fun r => by rw [← (Prod.mk.inj e).1, ← i]; exact r⟩
structure Coarser (M : ℕ) (u u' : Pub G) : Prop where
  (grp : ∀ h h' : Handle G M, u.grp h = u.grp h' → u'.grp h = u'.grp h') (out : ∀ h : Handle G M, u.Out h → u'.Out h)
theorem regroup {u u' : Pub G} (C : Coarser M u u') (g : Names G M) (Φ : Names G M → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ g', avg (unif (Grp G M → Dig)) (fun δ => Φ (mix u' g' δ)) ≤ c) : avg (unif (Grp G M → Dig)) (fun δ => Φ (mix u g δ)) ≤ c := by
  let d (δ' : Grp G M → Dig) (γ : Grp G M) : Dig :=
    if e : ∃ h, u.grp h = γ then (if u'.Out e.choose then 0 else δ' (u'.grp e.choose)) else 0
  have key (δ δ') : mix u g (fun γ => plus (δ γ) (d δ' γ)) = mix u' (mix u g δ) δ' := funext fun h => by
    have e : ∃ h', u.grp h' = u.grp h := ⟨h, rfl⟩
    have e' := C.grp _ _ e.choose_spec
    by_cases o : u.Out h
    · simp only [mix, o, C.out h o, if_true]
    · simp only [mix, o, if_false, d, dif_pos e, e']
      by_cases o' : u'.Out h
      · rw [if_pos (out_grp u' e'.symm o'), if_pos o', plus_zero]
      · rw [if_neg fun w => o' (out_grp u' e' w), if_neg o', plus_assoc]
  refine avg_shifts (p := unif (Grp G M → Dig)) d (fun δ => Φ (mix u g δ)) fun δ => ?_
  simp only [key]
  exact h _
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
