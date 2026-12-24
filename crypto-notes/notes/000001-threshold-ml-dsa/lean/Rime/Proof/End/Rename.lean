import Common.Hops.Proof.BoxFactor
import Common.OracleGames.Proof.Move
import Rime.Proof.End.Spec
import Rime.Proof.End.Table
import Shared.Games.Base.MeanRime
/-! # Rime: the price of renaming μ -/
open Common.Hop Common.SmallRange
noncomputable section
set_option maxRecDepth 4000
set_option exponentiation.threshold 600
namespace Rime.End
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

section Box
variable {G Z Zb I Q α σ : Type} {RG : G → Type} {V : Z → Type} {Vb : Zb → Type} {R : Q → Type} (g : (x : G) → Prog Zb Vb (RG x))
def both : (c : G ⊕ Z) → Prog (Zb ⊕ Z) (Two Vb V) (Two RG V c)
  | .inl x => (g x).via fun z => call (Sum.inl z) | .inr z => call (Sum.inr z)
theorem serve_of_via {A B C : Type} {RA : A → Type} {RB : B → Type} {RC : C → Type} (b : (x : A) → Prog B RB (RA x))
    (k : (y : B) → σ → Prog C RC (RB y × σ)) (p : Prog A RA α) (s : σ) : (p.via b).serve k s = p.serve (fun x s => (b x).serve k s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun x => ih x s)
  | ask x f ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem left_keeps (ν : (z : Z) → PMF (V z)) (p : Prog Zb Vb α) (T) :
    (p.via fun z => (call (Sum.inl z) : Prog (Zb ⊕ Z) (Two Vb V) _)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem aside_via (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) : (aside ν p).via g = aside ν (p.via (both g)) := by
  unfold aside
  rw [Hop.via_map, Hop.via_serve, serve_of_via]
  congr 2
  funext c T
  rcases c with x | z
  · exact (Hop.via_map ..).trans ((congrArg _ (Rule.bind_ret (g x))).trans (left_keeps ν (g x) T).symm)
  · show _ = (keeps ν (.inr z) T).bind _
    simp only [keeps]
    cases T z <;> rfl
theorem box_route (ν : (z : Zb) → PMF (Vb z)) (L : Layer I R α Unit RG Bool) (A : I → Prog Q R α) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance (L.run A) =
      (lazy (laws ν L.ν) ((play (L.first ()) L.host L.last A).via (both g)) (fun _ => none) true).toReal := by
  rw [Hop.box, chance_on, Rule.play_route g _ _ (by simp)]
  erw [Rule.bind_ret]
  show (lazy ν ((aside L.ν (play (L.first ()) L.host L.last A)).via g) _ true).toReal = _
  rw [aside_via, aside, moved]
  congr 3 <;> funext z <;> cases z <;> rfl
theorem serve_keep (r : σ → (x : Q) → Prog Z V (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> r s x) s = (·, s) <$> p.via (r s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show ((·, s) <$> r s x) >>= _ = (·, s) <$> (r s x >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
end Box

/-- The input of a key-only forger: ρ, the matrix and t. -/
abbrev In := (Key × Mat) × Vec 6 Fq
def body (D : KeyOnly) (i : In) : P Bool := D i >>= fun r => (decide ·) <$> verifyMu call (keyOf i) r.1 r.2
theorem via_verifyMu {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) (k mu s) :
    (verifyMu call k mu s : P Prop).via h = verifyMu h k mu s := by
  have c (y : Bytes) : (call y : P Out).via h = h y := bind_pure (h y)
  simp only [verifyMu, Hop.via_bind, Hop.via_pure, c]
theorem map_decide (p : PMF Prop) : (p.map fun b => decide b) true = p True := by
  rw [PMF.map_apply]
  exact (tsum_eq_single True fun b hb => if_neg fun h => hb (eq_true (of_decide_eq_true h.symm))).trans (if_pos (by simp))
theorem pure_le {a b : Bool} (h : a → b) : (PMF.pure a : PMF Bool) true ≤ (PMF.pure b : PMF Bool) true := by
  cases a <;> cases b <;> simp at h ⊢
theorem pr_eq (p : P Prop) : Pr p = (lazy (fun _ => unif Out) ((decide ·) <$> p) (fun _ => none) true).toReal := by
  rw [Pr, older.1, lazy_map, map_decide]
theorem forgeMu_eq (D : KeyOnly) : forgeMu D = (((unif (Key × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t =>
    lazy (fun _ => unif Out) (body D (a, t)) fun _ => none) true).toReal := by
  rw [forgeMu, pr_eq]
  simp only [_root_.map_bind, body]; rfl
theorem forge_eq (key : Mat → PMF (Vec 6 Fq)) (D : KeyOnly) : forge key D = (((unif (Key × Mat)).bind fun a => (key a.2).bind fun t =>
    lazy (fun _ => unif Out) ((decide ·) <$> (D (a, t) >>= accepted (a, t))) fun _ => none) true).toReal := by
  rw [forge, pr_eq]
  simp only [_root_.map_bind]; rfl

abbrev Boxed : Pt → Type := fun _ => Dig × Rows
abbrev Side : Bytes ⊕ Pt → Type := Two (fun _ => Out) fun _ => B 192
def route (tr : Dig) : Sorted → Prog (Pt ⊕ Bytes ⊕ Pt) (Two Boxed Side) Out
  | .inr c => .ask (.inl (tr, c.1)) fun b => .ret (b.2 c.2)
  | .inl (.inr c) => .ask (.inl c) fun b => .ask (.inr (.inr c)) fun r => .ret (parts (b.1, r))
  | .inl (.inl y) => .ask (.inr (.inl y)) .ret
def hash (s : In × Out) (y : Bytes) : Prog (Pt ⊕ Bytes ⊕ Pt) (Two Boxed Side) Out :=
  (plant (keyOf s.1).encode s.2 y).via fun y => route (head s.2) (sort y)
def sideLaw : (z : Bytes ⊕ Pt) → PMF (Side z) := laws (fun _ => unif Out) fun _ => unif (B 192)
def toFactor : Layer In (fun _ : Bytes => Out) (Bytes × Sig) Unit Boxed Bool where
  σ := In × Out
  Z := Bytes ⊕ Pt
  V := Side
  ν := sideLaw
  first _ := do let a ← sample (unif (Key × Mat)); let t ← sample (unif (Vec 6 Fq)); let o ← sample (unif Out); pure ((a, t), (a, t), o)
  host y s := (·, s) <$> hash s y
  last r s := (decide ·) <$> verifyMu (hash s) (keyOf s.1) r.1 r.2
theorem play_toFactor (D : KeyOnly) : play (toFactor.first ()) toFactor.host toFactor.last D =
    .draw (unif (Key × Mat)) fun a => .draw (unif (Vec 6 Fq)) fun t => .draw (unif Out) fun o => (body D (a, t)).via (hash ((a, t), o)) := by
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => congrArg (Prog.draw _) (funext fun o => ?_)))
  show (D (a, t)).serve (fun y s => (·, s) <$> hash s y) ((a, t), o) >>=
    (fun r => (decide ·) <$> verifyMu (hash r.2) (keyOf r.2.1) r.1.1 r.1.2) = _
  rw [serve_keep hash, bind_map_left]
  exact ((Hop.via_bind ..).trans (congrArg _ (funext fun r => (Hop.via_map ..).trans (congrArg _ (via_verifyMu ..))))).symm
theorem noDraw_route (tr z) : NoDraw (route tr z) := by
  rcases z with (y | c) | c
  exacts [fun _ => trivial, fun _ _ => trivial, fun _ => trivial]
theorem noDraw_reading (z) : NoDraw (reading z) := by
  rcases z with (y | c) | c
  exacts [fun _ => trivial, fun _ _ => trivial, fun _ => trivial]
theorem noDraw_plant (z o y) : NoDraw (plant z o y) := by
  unfold plant; split_ifs
  exacts [trivial, noDraw_call _]
theorem noDraw_hash (s y) : NoDraw (hash s y) := by
  unfold hash; exact noDraw_via (noDraw_plant _ _ _) fun y => noDraw_route _ (sort y)
theorem via_call {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : Q) :
    (call x : Prog Q R (R x)).via h = h x := bind_pure (h x)
theorem noDraw_renamed (tr y) : NoDraw (renamed tr y) := by
  unfold renamed; split_ifs
  exacts [noDraw_bind (noDraw_call _) fun _ => noDraw_call _, noDraw_call _]
theorem weigh_hash (s y k) : Weigh (fun _ => true) k (hash s y) (k + 1) := by
  unfold hash plant; split_ifs
  · trivial
  · rw [via_call]; generalize sort y = z
    rcases z with (y | c) | c
    exacts [⟨by omega, fun _ => trivial⟩, ⟨rfl, by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩, ⟨rfl, by omega, fun _ => trivial⟩]
theorem calls_hash (s y) : Law.Calls (onBelow fun _ => true) (hash s y) 1 := by
  unfold hash plant; split_ifs
  · trivial
  · rw [via_call]; generalize sort y = z
    rcases z with (y | c) | c
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem own_toFactor (D : KeyOnly) : toFactor.Own (fun _ => true) (onBelow fun _ => true) D 2 := fun _ a _ t _ o _ => by
  show toFactor.Mine _ _ (D (a, t)) ((a, t), o) 2
  induction D (a, t) with
  | ret r =>
    exact Law.calls_map.2 (calls_add (n := 1) (m := 1) (calls_hash ..) fun _ => calls_add (m := 0) (calls_hash ..) fun _ => trivial)
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact (if_pos rfl).mpr ih

abbrev Apart := (Bytes ⊕ Pt) ⊕ Pt ⊕ Pt
abbrev Apart.Ans : Apart → Type := Two Side (Two (fun _ => Dig) fun _ => Rows)
instance : ∀ z, Countable (Apart.Ans z)
  | .inr (.inl _) => inferInstanceAs (Countable Dig) | .inr (.inr _) => inferInstanceAs (Countable Rows)
  | .inl (.inl _) => inferInstanceAs (Countable Out) | .inl (.inr _) => inferInstanceAs (Countable (B 192))
def fresh (tr : Dig) : Fine → Apart
  | .inl (.inl y) => .inl (.inl y) | .inl (.inr mu) => .inr (.inr (tr, mu)) | .inr (.inl c) => .inr (.inl c) | .inr (.inr c) => .inl (.inr c)
theorem fresh_inj (tr : Dig) : Injective (fresh tr) := by
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) e <;> simp only [fresh] at e <;> cases e <;> rfl
def freshly (tr : Dig) : (z : Fine) → (fresh tr z).Ans → z.Ans
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
def swapped : (z : Pt ⊕ Bytes ⊕ Pt) → Two Side Boxed z.swap → Two Boxed Side z | .inl _, v => v | .inr _, v => v
theorem before (T : Tools) (p : P Bool) (tr : Dig) : lazy (fun _ => unif Out) p (fun _ => none) true ≤
    lazy (laws (fun _ => unif (Dig × Rows)) sideLaw) ((p.via fun y => route tr (sort y)).via (both call)) (fun _ => none) true := by
  have a := T.tables.1 Fine Apart Bool Fine.Ans Apart.Ans Fine.law (laws sideLaw (laws (fun _ => unif Dig) fun _ => unif Rows))
    (fresh tr) (freshly tr) (p.via fun y => reading (sort y)) (fresh_inj tr)
    fun | .inl (.inl _) => PMF.map_id (unif Out) | .inl (.inr _) => PMF.map_id (unif Rows)
        | .inr (.inl _) => PMF.map_id (unif Dig) | .inr (.inr _) => PMF.map_id (unif (B 192))
  have b := T.tables.1 (Pt ⊕ Bytes ⊕ Pt) ((Bytes ⊕ Pt) ⊕ Pt) Bool (Two Boxed Side) (Two Side Boxed)
    (laws (fun _ => unif (Dig × Rows)) sideLaw) (laws sideLaw fun _ => pairLaw Dig Rows) Sum.swap swapped
    ((p.via fun y => route tr (sort y)).via (both call)) Sum.swap_leftInverse.injective
    fun | .inl _ => (PMF.map_id _).trans (pairLaw_eq ..) | .inr _ => PMF.map_id _
  have c := T.tables.2.2.1 (Bytes ⊕ Pt) Pt Bool Side sideLaw (fun _ => Dig) (fun _ => Rows) (fun _ => unif Dig) (fun _ => unif Rows)
    (((p.via fun y => route tr (sort y)).via (both call)).via fun z => swapped z <$> call z.swap)
  rw [← fine T, ← a, ← b]
  refine le_of_le_of_eq ?_ (congrArg (· true) c)
  rw [via_via, via_via, via_via, via_via]
  refine lazy_route _ (fun y => noDraw_via (noDraw_reading _) fun _ => noDraw_map _ (noDraw_call _)) (fun y => ?_) (fun g y => ?_) p
  all_goals generalize sort y = z; rcases z with (y | c) | c
  exacts [fun _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, rfl, rfl, rfl]

abbrev Cells := Cell Pt Dig fun _ : Unit => Rows
def cellLaw : (z : Pt ⊕ Unit × Dig) → PMF (Cells z) | .inl _ => unif Dig | .inr _ => unif Rows
abbrev factored : (x : Pt) → Prog (Pt ⊕ Unit × Dig) Cells (Boxed x) := SmallRange.factored (Z := fun _ : Unit => Rows) fun _ => ()
def named : Fine → (Pt ⊕ Unit × Dig) ⊕ Bytes ⊕ Pt
  | .inl (.inl y) => .inr (.inl y) | .inl (.inr d) => .inl (.inr ((), d)) | .inr (.inl c) => .inl (.inl c) | .inr (.inr c) => .inr (.inr c)
theorem named_inj : Injective named := by
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) e <;> simp only [named] at e <;> cases e <;> rfl
def naming : (z : Fine) → Two Cells Side (named z) → z.Ans
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
instance : ∀ z, Countable (Two Cells Side z)
  | .inl (.inl _) => inferInstanceAs (Countable Dig) | .inl (.inr _) => inferInstanceAs (Countable Rows)
  | .inr (.inl _) => inferInstanceAs (Countable Out) | .inr (.inr _) => inferInstanceAs (Countable (B 192))
theorem key_len (k : PK) : k.encode.length = 1952 := by
  simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn]
theorem behind (T : Tools) (p : P Bool) (s : In × Out) :
    lazy (laws cellLaw sideLaw) ((p.via (hash s)).via (both factored)) (fun _ => none) true ≤
      lazy (fun _ => unif Out) ((p.via (renamed (take 64 s.2))).via (plant (keyOf s.1).encode s.2)) (fun _ => none) true := by
  suffices ∀ k : Bytes, k.length = 1952 → lazy (laws cellLaw sideLaw)
      ((p.via fun y => (plant k s.2 y).via fun y => route (head s.2) (sort y)).via (both factored)) (fun _ => none) true ≤
      lazy (fun _ => unif Out) ((p.via (renamed (take 64 s.2))).via (plant k s.2)) (fun _ => none) true from this _ (key_len _)
  intro k hk
  have a := T.tables.1 Fine _ Bool Fine.Ans (Two Cells Side) Fine.law (laws cellLaw sideLaw) named naming
    (((p.via (renamed (take 64 s.2))).via (plant k s.2)).via fun y => reading (sort y)) named_inj
    fun | .inl (.inl _) => PMF.map_id _ | .inl (.inr _) => PMF.map_id _ | .inr (.inl _) => PMF.map_id _ | .inr (.inr _) => PMF.map_id _
  rw [← fine T, ← a, via_via, via_via, via_via, via_via]
  have nb (c : Pt ⊕ Bytes ⊕ Pt) : NoDraw (both (V := Side) factored c) := by
    rcases c with c | c
    exacts [fun _ _ => trivial, fun _ => trivial]
  have nn (z : Fine) : NoDraw (naming z <$> call (named z) : Prog _ (Two Cells Side) _) := noDraw_map _ (noDraw_call _)
  refine lazy_route _ (fun y => noDraw_via (noDraw_via (noDraw_plant ..) fun y => noDraw_route _ (sort y)) nb) (fun y => noDraw_via (noDraw_renamed ..) fun _ =>
    noDraw_via (noDraw_plant ..) fun _ => noDraw_via (noDraw_reading _) nn) (fun g y => ?_) p
  simp only [eval_via]
  have off {z : Bytes} (h : z.length ≠ 1952) (G : Bytes → Out) : Hop.eval G (plant k s.2 z) = G z := by
    rw [plant, if_neg fun e : z = _ => h (e ▸ hk)]; rfl
  by_cases h : y.length = 832
  · obtain ⟨c, rfl⟩ := row_of h
    have t : (rowAt c).take 64 = c.1.bytes := List.take_left' (len _)
    have d : (rowAt c).drop 64 = c.2.bytes := List.drop_left' (len _)
    rw [renamed, if_pos h, off (by omega), t, d, take_head]
    simp only [eval_bind, eval_call]
    rw [show (head s.2).bytes ++ format [] c.1.bytes = msgAt (head s.2, c.1) from rfl, off (z := msgAt _) (by rw [msg_len]; omega), sort_msg, take_head]
    have hp (d r) : head (Hop.eval (fun z => Hop.eval g (naming z <$> call (named z))) (reading (.inl (.inr (d, r))))) =
        g (.inl (.inl (d, r))) := head_parts ..
    rw [hp, show ∀ x : Dig, x.bytes ++ c.2.bytes = rowAt (x, c.2) from fun _ => rfl, off (z := rowAt _) (by rw [row_len]; omega), sort_row, sort_row]
    rfl
  · rw [renamed, if_neg h, eval_call, plant]
    split_ifs
    · rfl
    · obtain ⟨z, e⟩ := sort_off h
      simp only [eval_call, e]
      rcases z with y | c <;> rfl
theorem accepted_of (g : Bytes → Out) (i : In) (r : Bytes × Sig)
    (h : Hop.eval g (verifyMu (renamed (take 64 (g (keyOf i).encode))) (keyOf i) r.1 r.2)) : Hop.eval g (accepted i (format [] r.1, r.2)) := by
  simp only [verifyMu, accepted, verify, recompute, digest, eval_bind, eval_pure, eval_call] at h ⊢
  obtain ⟨l, z, e, w⟩ := h
  have c : r.2.ct.length ≠ 832 := by rw [e]; simp only [take, List.length_take, List.length_ofFn]; omega
  have u (x : Vec 6 (ZMod 16)) : (r.1 ++ w1Encode x).length = 832 := by
    simp only [w1Encode_form, bitPack, List.length_append, List.length_ofFn, l]
  rw [renamed, if_pos (u _), renamed, if_neg c, List.take_left' l, List.drop_left' l] at e
  exact ⟨⟨z, e⟩, w⟩
theorem after (D : KeyOnly) (i : In) :
    lazy (fun _ => unif Out) (.ask (keyOf i).encode fun o => (body D i).via (renamed (take 64 o)) : P Bool) (fun _ => none) true ≤
      lazy (fun _ => unif Out) ((decide ·) <$> (rename D i >>= accepted i)) (fun _ => none) true := by
  refine lazy_mono _ fun g => ?_
  show fixed g ((body D i).via (renamed (take 64 (g _)))) true ≤
    fixed g ((decide ·) <$> (((D i).via (renamed (take 64 (g _))) >>= fun r => pure (format [] r.1, r.2)) >>= accepted i)) true
  rw [body, Hop.via_bind, LawfulMonad.bind_assoc, _root_.map_bind, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r _ => ?_
  have n₁ (tr) : NoDraw (verifyMu (renamed tr) (keyOf i) r.1 r.2) :=
    noDraw_bind (noDraw_renamed ..) fun _ => noDraw_bind (noDraw_renamed ..) fun _ => noDraw_pure _
  have n₂ (x) : NoDraw (accepted i x) := noDraw_bind (noDraw_bind (noDraw_bind (noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
  rw [Hop.via_map, via_verifyMu, LawfulMonad.pure_bind, fixed_eval g (noDraw_map _ (n₁ _)), fixed_eval g (noDraw_map _ (n₂ _))]
  refine pure_le ?_
  simp only [eval_map, decide_eq_true_eq]
  exact accepted_of g i r
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem renames (T : Tools) : Renames := fun D v hv => by
  have pr : toFactor.Profile (fun _ => true) (fun _ => true) (· + 1) := fun y s _ => ⟨hash s y, rfl, weigh_hash s y⟩
  have h := T.factors Pt Unit Dig (fun _ => Rows) (fun _ => ()) (toFactor.run D) _ (2 ^ 512) false (Nat.two_pow_pos _) card_dig.ge
    ((T.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1 ⟨(((0, 0), 0), 0)⟩ D v _ (own_toFactor D) hv)
  have f0 : forgeMu D ≤ (factoring Dig (fun _ : Unit => Rows) (fun _ : Pt => ()) false).chance (toFactor.run D) := by
    refine le_of_le_of_eq ?_ (box_route call (fun _ => unif _) toFactor D).symm
    rw [forgeMu_eq, play_toFactor]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    show _ ≤ ((unif (Key × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t => (unif Out).bind fun o =>
      lazy (laws (fun _ => unif (Dig × Rows)) sideLaw) (((body D (a, t)).via (hash ((a, t), o))).via (both call)) fun _ => none) true
    simp only [bind_true]
    refine avg_le_avg fun a _ => avg_le_avg fun t _ => ?_
    rw [← fill (body D (a, t)) (z := (keyOf (a, t)).encode) rfl, bind_true]
    refine avg_le_avg fun o _ => ?_
    refine (congrArg (· true) (lazy_plant' ..)).trans_le ((before T _ (head o)).trans (le_of_eq ?_))
    rw [via_via (plant _ _)]; rfl
  have f1 : (factoring Dig (fun _ : Unit => Rows) (fun _ : Pt => ()) true).chance (toFactor.run D) ≤
      forge (fun _ => unif _) (rename D) := by
    have e : (factoring Dig (fun _ : Unit => Rows) (fun _ : Pt => ()) true).chance (toFactor.run D) = _ :=
      Eq.trans (by simp only [factoring]; congr 2; funext z; cases z <;> rfl)
        (box_route factored cellLaw toFactor D)
    rw [e, forge_eq, play_toFactor]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    show ((unif (Key × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t => (unif Out).bind fun o =>
      lazy (laws cellLaw sideLaw) (((body D (a, t)).via (hash ((a, t), o))).via (both factored)) fun _ => none) true ≤ _
    simp only [bind_true]
    refine avg_le_avg fun a _ => avg_le_avg fun t _ => le_trans ?_ (after D (a, t))
    rw [lazy_ask_none _ rfl, bind_true]
    exact avg_le_avg fun o _ => (behind T _ ((a, t), o)).trans (congrArg (· true) (lazy_plant' ..)).ge
  simp only [Gains.under, Bool.not_false, zero_add, one_mul] at h
  exact f0.trans (h.trans (add_le_add f1 le_rfl))
end Rime.End
