import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NamingBase
/-! # Names: the host of Hide, and its set is hidden -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Common.Hop.Key (avg_comm avg_mono avg_cell avg_redraw avg_point)
variable {G : Setup} {M : ℕ} {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## The relay into Hide -/
def pass (o : Q → Bool) (x : Q) : Prog (Hide.Call Q Q) (Hide.Call.Reply R R) (R x) := if o x then .ask (.ask x) .ret else .ask (.send x) .ret
def passing (o : Q → Bool) : Relay (Frame.Reply (Q := Q) (α := Bool) R Unit) (Hide.Call.Reply R R) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  start := ()
  answer
    | .start, s => .ret ((), s)
    | .call x, s => if o x then .ask (.inl (.ask x)) fun y => .ret (y, s) else .ask (.inl (.send x)) fun y => .ret (y, s)
    | .finish b, s => .ret (b, s)
theorem passing_run (o : Q → Bool) (B : Caller R) : (passing o).run (framed B) = (B ()).via (pass o) := by
  rw [Relay.run_eq]
  show (passing o).go (((B ()).serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret) () (fun _ => none) = _
  induction B () with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask c k ih =>
    show (Common.down _ (if o c then _ else _) _).bind _ = (pass o c).bind _
    cases u : o c <;> simp only [pass, u, Bool.false_eq_true, if_true, if_false]
    exacts [congrArg (Prog.ask (Hide.Call.send c)) (funext ih), congrArg (Prog.ask (Hide.Call.ask c)) (funext ih)]
theorem passing_fits (o : Q → Bool) (B : Caller R) {a c : Hide.Call Q Q → Bool} (ha : ∀ p, a (.ask p) = true) (hc : ∀ m, c (.send m) = false) :
    (passing (R := R) o).Fits (Frame.mark o) a c (framed B) 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | x | _) s u <;> simp only [Frame.mark, Bool.false_eq_true] at u
    exact ⟨.ask (.inl (.ask x)) .ret, ⟨ha _, one_pos, fun _ => trivial⟩, by simp only [passing, u, if_true]; rfl⟩
  · induction framed B with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Law.Own
      rcases x with _ | x | _
      · exact ih _
      · cases u : o x <;> simp only [Frame.mark, u, Bool.false_eq_true, if_true, if_false]
        · simp only [passing, u, Bool.false_eq_true, if_false]
          exact ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩
        · exact ih
      · exact ih _
theorem resists (o : Q → Bool) (B : Caller R) (v : Gains) (h : v.Bounds o B) {μ : ℝ} (u : 0 ≤ μ) :
    Hide.Resists ((B ()).via (pass o)) μ (v.hideX 1 0 μ) (v.hideE 1 0 μ) := by
  have := ((h 1 0).1 μ u).1 _ _ _ _ (passing o) (passing_fits o B (fun _ => rfl) fun _ => rfl)
  rwa [passing_run] at this

/-! ## The host -/
def Op.map (f : α → β) : Op V α → Op V β | now a => now (f a) | one z g => one z fun y => f (g y)
theorem Op.run_map (f : α → β) (o : Op V α) : (o.map f).run = f <$> o.run := by cases o <;> rfl
theorem Op.val_map (μ : (z : Z) → PMF (V z)) (T : Tab V) (f : α → β) (F : β → Tab V → ℝ≥0∞) (o : Op V α) :
    (o.map f).val μ T F = o.val μ T fun a => F (f a) := by cases o <;> rfl
theorem Op.avg_val (μ : (z : Z) → PMF (V z)) (T : Tab V) (p : PMF β) (F : β → α → Tab V → ℝ≥0∞) (o : Op V α) :
    avg p (fun b => o.val μ T (F b)) = o.val μ T fun a T => avg p fun b => F b a T := by
  cases o with
  | now a => rfl
  | one z g => exact avg_cell p z fun b y T => F b (g y) T
def Op.All (P : α → Prop) : Op V α → Prop | now a => P a | one _ g => ∀ y, P (g y)
theorem Op.val_le (μ : (z : Z) → PMF (V z)) (T : Tab V) {P : α → Prop} {F F' : α → Tab V → ℝ≥0∞} {o : Op V α} (h : o.All P)
    (u : ∀ a T, P a → F a T ≤ F' a T) : o.val μ T F ≤ o.val μ T F' := by
  cases o with
  | now a => exact u _ _ h
  | one z g =>
    simp only [Op.val, Key.cell]
    cases T z
    exacts [avg_mono _ fun v => u _ _ (h v), u _ _ (h _)]
theorem Op.all_true (o : Op V α) : o.All fun _ => True := by cases o; exacts [trivial, fun _ => trivial]
theorem Op.val_const (μ : (z : Z) → PMF (V z)) (T : Tab V) (c : ℝ≥0∞) (o : Op V α) : o.val μ T (fun _ _ => c) = c := by
  cases o with
  | now a => rfl
  | one z g =>
    simp only [Op.val, Key.cell]
    cases T z
    exacts [Key.avg_const _ _, rfl]
/-- A call of the oracle shows no name. -/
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
  rcases x with (_ | x | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> try rfl
  cases x <;> first | rfl | exact congrArg (rd _ _ s) (reader_same fun w => u ⟨_, rfl, w⟩)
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
def plus (a b : Dig) : Dig := fun j => a j ^^^ b j
theorem xor_val (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := Fin.xor_val_of_two_pow (w := 8) a b
theorem plus_assoc (a b c : Dig) : plus (plus a b) c = plus a (plus b c) := funext fun j => Fin.ext (by simp only [plus, xor_val, Nat.xor_assoc])
theorem plus_comm (a b : Dig) : plus a b = plus b a := funext fun j => Fin.ext (by simp only [plus, xor_val, Nat.xor_comm])
theorem plus_zero (a : Dig) : plus a 0 = a := funext fun j => Fin.ext (by simp [plus, xor_val])
theorem plus_self (a : Dig) : plus a a = 0 := funext fun j => Fin.ext (by simp [plus, xor_val])
theorem plus_cancel (a b : Dig) : plus (plus a b) b = a := by rw [plus_assoc, plus_self, plus_zero]
theorem avg_shift {ι : Type} [Fintype (ι → Dig)] (d : ι → Dig) (Φ : (ι → Dig) → ℝ≥0∞) :
    avg (unif (ι → Dig)) Φ = avg (unif (ι → Dig)) fun δ => Φ fun γ => plus (δ γ) (d γ) := by
  let e : (ι → Dig) ≃ (ι → Dig) := Function.Involutive.toPerm (fun δ γ => plus (δ γ) (d γ)) fun δ => funext fun γ => plus_cancel ..
  simp only [avg, unif, PMF.uniformOfFintype_apply]
  exact (e.tsum_eq fun δ => _ * Φ δ).symm
theorem avg_name {ι : Type} [Fintype ι] [i : Fintype (ι → Dig)] (h : ι) (n : Dig) :
    avg (unif (ι → Dig)) (fun f => indB (decide (f h = n))) = (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  convert Key.avg_name h n
theorem avg_shifts {ι : Type} [Fintype (ι → Dig)] {p : PMF β} (d : β → ι → Dig) (Φ : (ι → Dig) → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ δ : ι → Dig, avg p (fun b => Φ fun γ => plus (δ γ) (d b γ)) ≤ c) : avg (unif (ι → Dig)) Φ ≤ c :=
  calc _ = avg p fun _ => avg (unif (ι → Dig)) Φ := (Key.avg_const ..).symm
    _ = avg p fun b => avg (unif (ι → Dig)) fun δ => Φ fun γ => plus (δ γ) (d b γ) := congrArg (avg p) (funext fun b => avg_shift (d b) Φ)
    _ = _ := avg_comm ..
    _ ≤ avg _ fun _ => c := avg_mono _ h
    _ = c := Key.avg_const ..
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
      exact ⟨y, w₁, of_decide_eq_true w₂, by rw [← Sum.inl.inj e, ← i]; exact r⟩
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
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Naming
