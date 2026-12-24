import SeedEngine.Specified.Witness.CipherEngineTools
import SeedEngine.Specified.Witness.JoinSetting
import SeedEngine.Keyed.Witness.Counter
/-! # The price of a cipher in the engine: a form with two blocks under each label of a seed

The setting has four holders. Each stream ends with 32 bytes, which time shows. Under a seed these are two blocks of 128 bits in counter mode, and
the cipher changes nothing. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common Setting Joining
open GyreHelped.Links (Key)
open Setup.Setting (Serves)
open Keyed (Parts Counter expanded expanding toLabel aroundLabel prf prp answering)
open scoped ENNReal

/-- The streams. Programs read the values before the last 32 bytes, and time shows these bytes. -/
@[reducible] def ends : Streaming Y where
  Key := Key
  Other := Unit
  reach _ := ⟨0, Fin.elim0, fun k => k.elim0⟩
  Plain := Two (fun u => Use.Ans G u × Key) fun _ => Key
  plain | .inl _ => inferInstance | .inr _ => inferInstance
  plain' | .inl _ => inferInstance | .inr _ => inferInstance
  read _ _ x := x.2.1
  seeds _ h := absurd rfl h
  Shown := Key
  shown _ _ x := x.2.2

/-- The set-up, with one run for each holder. -/
@[reducible] def up : Setup.Setting := Setup.Witness.Serving.under G ends.short (0 : Fin 4) Key (fun _ => 0) (fun _ => 0) fun _ => 0
/-- It serves the engine. -/
def served : Serves G ends.short up := Setup.Witness.Serving.serves (.refl _)

/-- Labels with the name of the set-up. -/
abbrev Lab := up.Dg × ends.short.Label
/-- An answer without its last 32 bytes. -/
@[reducible] def Front : ends.short.Label → Type
  | .inl u => (Fin 0 → G.Dg) × Use.Ans G u
  | .inr _ => Fin 0 → G.Dg
instance frontFin : (l : ends.short.Label) → Fintype (Front l) | .inl _ | .inr _ => inferInstance
instance frontSome : (l : ends.short.Label) → Nonempty (Front l) | .inl _ | .inr _ => inferInstance
/-- An answer from its two parts. -/
def glue : (l : ends.short.Label) → Front l × Key ≃ ends.short.Ans l
  | .inl _ => Equiv.prodAssoc ..
  | .inr _ => .refl _
/-- The last 32 bytes. -/
def tail : (l : ends.short.Label) → ends.short.Ans l → Key
  | .inl _, a => a.2.2
  | .inr _, a => a.2
theorem tail_glue (l a k) : tail l (glue l (a, k)) = k := by rcases l with _ | _ <;> rfl

/-- Each label has two parts. -/
abbrev Half := Lab ⊕ Lab
/-- Their answers. -/
abbrev Piece : Half → Type := Two (fun z : Lab => Front z.2) fun _ => Key
instance pieceFin : (b : Half) → Fintype (Piece b) | .inl _ | .inr _ => inferInstance
instance pieceSome : (b : Half) → Nonempty (Piece b) | .inl _ | .inr _ => inferInstance
@[inherit_doc Half, reducible] def halves : Parts Lab fun z => ends.short.Ans z.2 where
  B := Half
  Z := Piece
  count _ := 2
  part z := Fin.cons (.inl z) fun _ => .inr z
  apart := by
    rintro ⟨z, i⟩ ⟨z', i'⟩ h
    fin_cases i <;> fin_cases i' <;> cases h <;> rfl
  join z := (piFinTwoEquiv _).trans (glue z.2)

/-- A block. -/
abbrev Blk := Fin 128 → ZMod 2
/-- Two blocks are 32 bytes. -/
def blocks : (Fin 2 → Blk) ≃ Key := (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (.refl _))
/-- The two counters. -/
def ctr : Fin 2 ↪ Blk := ⟨fun i _ => (i.val : ZMod 2), fun i j h => by
  have := congrFun h 0
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd this (by decide)⟩
/-- The last part of a label of a seed is long. -/
def longPart : Half → Prop := Sum.elim (fun _ => False) fun z => ends.OfSeed z.2
/-- Its stream is the two counters. -/
def stretch : (b : Half) → Piece b → Piece b
  | .inl _, v => v
  | .inr z, v => if ends.OfSeed z.2 then (blocks ctr : Key) else v

/-- The keyed function is constant. -/
def still (_ : Key) (b : Half) : Piece b := Classical.arbitrary _

/-- **The form.** -/
@[reducible] def form : Form ends up where
  π := halves
  Y₀ := Piece
  F₀ := still
  gen := stretch
  long := longPart
  Blk := Blk
  κ := Unit
  enc _ := 1
  counter := ⟨fun _ => 2, fun _ => ctr, fun | ⟨.inr _, _⟩ => blocks | ⟨.inl _, h⟩ => h.elim⟩
  parts := 2
  blocks := 2
  seeds z i h := by fin_cases i; exacts [h.elim, h]
  count _ := le_rfl
  len _ := le_rfl
  plain := by
    rintro (z | z) h
    · exact PMF.map_id _
    · exact (congrArg (PMF.map · _) (funext fun _ => if_neg h)).trans (PMF.map_id _)
  cipher := by
    rintro ⟨z | z, h⟩
    · exact h.elim
    · exact (congrArg (PMF.map · _) (funext fun _ => if_pos h)).trans ((PMF.map_const ..).trans (PMF.map_const ..).symm)

/-- The two blocks are equal. -/
def twin (k : Key) : Prop := blocks.symm k 0 = blocks.symm k 1

theorem not_twin (π : Equiv.Perm Blk) : ¬ twin (blocks fun i => π (ctr i)) := fun h => by
  simp only [twin, Equiv.symm_apply_apply] at h
  exact absurd (ctr.injective (π.injective h)) (by decide)

theorem mean_twin : mean (unif Key) (fun k => ind (twin k)) = (2 ^ 128)⁻¹ := by
  rw [← unif_map_equiv blocks, mean_map]
  simp only [twin, Equiv.symm_apply_apply]
  rw [Keyed.Witness.mean_two (Y := fun _ : Fin 2 => Blk) (c := 0) (c' := 1) (by decide) fun a b => ind (a = b)]
  refine (mean_comm ..).trans ((mean_congr _ fun b _ => (mean_ind_eq _ b).trans (unif_apply _)).trans ((mean_const ..).trans ?_))
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- The last call asks for a label of the hidden seed, of the engine if `b` holds and else of another step. The result says that its two blocks are equal. -/
def Twin (b : Bool) : (c : Y.Raw ⊕ Lab) → (Two Y.Ans (fun z : Lab => ends.short.Ans z.2) c → Prop) → Prop
  | .inr z, φ => ends.short.keyOf z.2 = .inl G.plus ∧ z.2.isLeft = b ∧ ∀ v, φ v = twin (tail z.2 v)
  | .inl _, _ => False

/-- Asks for both parts of a label and tests the last. -/
def lastTwo (z : Lab) : Prog (Y.Raw ⊕ Half) (Two Y.Ans Piece) Prop := do
  let _ ← call (R := Two Y.Ans Piece) (.inr (.inl z))
  let k ← call (R := Two Y.Ans Piece) (.inr (.inr z))
  pure (twin k)

theorem fresh_of_ne {ι : Type} {β : ι → Type} {a b : ι} (h : a ≠ b) (v : β b) :
    update (fun i => (none : Option (β i))) b (some v) a = none := update_of_ne h ..

theorem stretch_seed {z : Lab} (h : ends.OfSeed z.2) (v) : ¬ twin (stretch (.inr z) v) := by
  rw [show stretch (.inr z) v = blocks ctr from if_pos h]; exact not_twin 1

theorem mean_part (z : Lab) : mean (@unif _ (pieceFin (.inr z)) (pieceSome (.inr z))) (fun k => ind (twin k)) = (2 ^ 128)⁻¹ :=
  (congrArg (mean · _) (Setup.Proof.Feed.unif_any _ _ _ _)).trans mean_twin

theorem twin_asking {b z φ} (h : Twin b (.inr z) φ) : φ <$> halves.asking (RO := Y.Ans) (.inr z) = lastTwo z :=
  congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun k => congrArg Prog.ret ((h.2.2 _).trans (congrArg twin (tail_glue _ a k)))))

variable {b : Bool} {D : Solving ends up Prop} (hD : Tests Sum.isRight (Twin b) id D)
include hD

theorem law_of {σ : Type} (H : (c : Y.Raw ⊕ Half) → σ → Prog Y.Raw Y.Ans (Two Y.Ans Piece c × σ)) (s : σ)
    (hH : ∀ y, H (.inl y) s = (·, s) <$> call y) {c : ℝ≥0∞} (last : ∀ z : Lab, ends.OfSeed z.2 → z.2.isLeft = b → ∀ t, mean (lawWith Y.oracle.answer
      ((lastTwo z).serve H s) t) (fun r => ind r.1.1) = c) :
    Y.oracle.law (Prod.fst <$> (D.via halves.asking).serve H s) True = c :=
  hD.pr halves.asking (fun _ => rfl) H s hH Y.oracle fun z φ h t => by rw [twin_asking h]; exact last z ⟨_, h.1⟩ h.2.1 t

theorem law_fixed (g : (b : Half) → Piece b) (hg : ∀ z : Lab, ends.OfSeed z.2 → ¬ twin (g (.inr z))) :
    Y.oracle.law ((D.via halves.asking).via (answering g)) True = 0 := by
  have := law_of hD (fun c (s : Unit) => (·, s) <$> answering g c) () (fun _ => rfl) (c := 0) fun z h _ t => (mean_pure ..).trans (ind_neg (hg z h))
  rwa [serve_still, Functor.map_map, id_map'] at this

/-- The term for the function on labels is `-2⁻¹²⁸`. -/
theorem term_labels : prf Y.oracle (fun k b => stretch b (still k b)) (D.via halves.asking) = -(2 ^ 128)⁻¹ := by
  have a (k) := law_fixed hD (fun b => stretch b (still k b)) fun z h => stretch_seed h _
  have b := law_of hD (keeps fun b => unif (Piece b)) (fun _ => none) (fun _ => rfl) (c := (2 ^ 128)⁻¹) fun z h _ t => by
    simp only [lastTwo, serve_seq, serve_pure, mean_lawWith_pure, serve_call, keeps, bind_map_left, mean_lawWith_sample_seq, fresh_of_ne (β := Piece) (Sum.inr_ne_inl (a := z) (b := z))]
    exact (mean_congr _ fun _ _ => mean_part z).trans (mean_const ..)
  rw [Keyed.prf, Env.Pr, Env.Pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, aside, b]
  simp only [mean_ind_true, a, mean_const]
  simp

/-- The term for `F₀` is zero. -/
theorem term_keys : prf Y.oracle still ((D.via halves.asking).via (expanding stretch)) = 0 := by
  have a (k) : Y.oracle.law (((D.via halves.asking).via (expanding stretch)).via (answering (still k))) True = 0 := by
    rw [via_via, show (fun x => (expanding stretch x).via (answering (still k))) = answering fun b => stretch b (still k b) from
      funext fun x => by rcases x with _ | _ <;> rfl]
    exact law_fixed hD _ fun z h => stretch_seed h _
  have b := law_of hD (fun c s => (expanding stretch c).serve (keeps fun b => unif (Piece b)) s) (fun _ => none)
    (fun _ => serve_call ..) (c := 0) fun z h _ t => by
      simp only [lastTwo, serve_seq, serve_pure, mean_lawWith_pure, serve_call, expanding, serve_map, keeps, bind_map_left, mean_lawWith_sample_seq,
        fresh_of_ne (β := Piece) (Sum.inr_ne_inl (a := z) (b := z))]
      refine (mean_congr _ fun _ _ => (mean_congr _ fun _ _ => ind_neg ?_).trans (mean_const ..)).trans (mean_const ..)
      exact stretch_seed h _
  rw [Keyed.prf, Env.Pr, Env.Pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, aside, serve_via, b]
  simp only [mean_ind_true, a, mean_const]
  simp

omit hD in
/-- The part belongs to a label of the engine. -/
def side : Half → Bool := Sum.elim (·.2.isLeft) (·.2.isLeft)
omit hD in
/-- One rule and cap for the long parts of labels of the engine, and one for those of other steps. -/
abbrev rules (p : Bool → Probe (Fin 2) Blk) (cap : Bool → ℕ) : Probes form.counter := ⟨fun l => p (side l), fun l => cap (side l), 0⟩

/-- Each term for the cipher is zero, if the test of the blocks that the rule leaves does not depend on the permutation. -/
theorem term_blocks (p : Bool → Probe (Fin 2) Blk) (cap : Bool → ℕ) {x : Prop}
    (hx : ∀ π : Equiv.Perm Blk, twin (blocks ((p b).trim fun i => π (ctr i))) ↔ x) (m : ℕ) :
    prp Y.oracle (fun _ : Unit => 1) ((toLabel stretch longPart m (D.via halves.asking)).via (rules p cap).asking) = 0 := by
  have a (π : Equiv.Perm Blk) : Y.oracle.law (((toLabel stretch longPart m (D.via halves.asking)).via (rules p cap).asking).via (answering π)) True =
      if m = 0 then ind x else (2 ^ 128)⁻¹ := by
    rw [toLabel, via_map, via_map, via_serve, via_serve]
    refine law_of hD _ _ (fun _ => rfl) fun z h e t => ?_
    subst e
    have n : ¬ longPart (.inl z) := id
    have l : longPart (.inr z) := h
    simp only [lastTwo, serve_seq, serve_pure, mean_lawWith_pure, serve_call, aroundLabel, n, not_false_eq_true, true_or, if_true, if_false, via_map, via_sample,
      bind_map_left, mean_lawWith_sample_seq, fresh_of_ne (β := Piece) (Sum.inr_ne_inl (a := z) (b := z)), l, not_true_eq_false, false_or]
    refine (mean_congr _ fun _ _ => ?_).trans (mean_const ..)
    rcases m with _ | m
    · simp only [lt_irrefl, if_false, if_true, via_call, Probes.asking, dif_pos l, via_map]
      rw [Probe.run_via (t := fun i => π (ctr i)) (fun _ => rfl) _ _ fun _ _ e => by cases e]
      refine (mean_lawWith_pure ..).trans (ind_congr (Iff.trans (iff_of_eq (congrArg (fun y => twin (blocks y)) (funext fun i => ?_))) (hx π)))
      by_cases k : i ∈ (p z.2.isLeft).asked fun i => π (ctr i)
      · exact (congrArg (Option.getD · _) (if_pos k)).trans (if_pos k).symm
      · exact (congrArg (Option.getD · _) (if_neg k)).trans (if_neg k).symm
    · simp only [Nat.succ_pos, if_true, via_sample, mean_lawWith_sample_seq, Nat.succ_ne_zero, if_false]
      simp only [mean_lawWith_pure]
      exact mean_part z
  rw [prp, Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  simp only [mean_ind_true, a, mean_const, sub_self]

end SeedEngine.Specified.Witness.Cipher
