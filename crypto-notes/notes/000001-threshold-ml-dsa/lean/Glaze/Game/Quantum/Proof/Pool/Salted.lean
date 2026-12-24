import Glaze.Game.Quantum.Proof.Pool.Keyed
import Glaze.Game.Quantum.Proof.Pool.FoyerOrder
/-! # Secrets and salts stay hidden until they are shown -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open Sess (update_on update_off)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}
open Common.Hop Sessions.Desks
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)

/-! ## The box -/
abbrev Owns (h : Label Γ) (x : Label Γ × Ext) : Prop := x.1 = h
abbrev SaltCall (Γ : Setting) := Keyed.Call B32 (Owns (Γ := Γ))
abbrev SaltReply : SaltCall Γ → Type := Keyed.Call.Reply (fun _ => Dig) _
abbrev SaltCell (Γ : Setting) := Keyed.Cell B32 (Label Γ) (Label Γ × Ext)
abbrev SaltAns (V : Z → Type) : Spot Γ Z ⊕ SaltCell Γ → Type := Two (Spot.Ans V) (Keyed.Cell.Ans fun _ => Dig)
abbrev Sealed (V : Z → Type) : Spot Γ Z ⊕ Label Γ ⊕ Label Γ × Ext → Type := Two (Spot.Ans V) (Two (fun _ => B32) fun _ => Dig)
/-- The desk with a cell for each salt and for each commitment of an honest party. -/
def sealing : (x : Desk C Z) → Shelf C → Prog _ (Sealed (Γ := Γ) V) (x.Ans V × Shelf C)
  | .read (.inl y), t => (·, t) <$> call (R := Sealed V) (.inl (.inl y))
  | .read (.inr p), t => (·, t) <$> call (R := Sealed V) (.inl (.inr (p.1, p.2.1, some p.2.2)))
  | .veil h y, t => t.hidden h y
  | .make h x, t => (·, t) <$> call (R := Sealed V) (.inr (.inr (h, x)))
  | .show h, t => (·, t) <$> call (R := Sealed V) (.inr (.inl h))
def toSalts : (z : Spot Γ Z ⊕ Label Γ ⊕ Label Γ × Ext) → Prog (SaltCall Γ ⊕ Spot Γ Z) (Two SaltReply (Spot.Ans V)) (Sealed V z)
  | .inl (.inr (h, x, some s)) => call (R := Two SaltReply (Spot.Ans V)) (.inl (.ask s (h, x)))
  | .inl y => call (R := Two SaltReply (Spot.Ans V)) (.inr y)
  | .inr (.inl h) => call (R := Two SaltReply (Spot.Ans V)) (.inl (.show h))
  | .inr (.inr c) => call (R := Two SaltReply (Spot.Ans V)) (.inl (.eval c.1 c rfl))
/-- The cell of an honest commitment is the point under its salt. -/
def salting : (z : Spot Γ Z ⊕ Label Γ ⊕ Label Γ × Ext) → Prog (Spot Γ Z ⊕ Label Γ) (Two (Spot.Ans V) fun _ => B32) (Sealed V z)
  | .inl y => call (R := Two (Spot.Ans V) fun _ => B32) (.inl y)
  | .inr (.inl h) => call (R := Two (Spot.Ans V) fun _ => B32) (.inr h)
  | .inr (.inr c) => .ask (.inr c.1) fun s => call (R := Two (Spot.Ans V) fun _ => B32) (.inl (.inr (c.1, c.2, some s)))
def soon : Spot Γ Z ⊕ Label Γ → Spot Γ Z ⊕ SaltCell Γ
  | .inl (.inr (h, x, some s)) => .inr (.base s (h, x)) | .inl y => .inl y | .inr h => .inr (.name h)
def soon' : (z : Spot Γ Z ⊕ Label Γ) → SaltAns V (soon z) → Two (Spot.Ans V) (fun _ => B32) z
  | .inl (.inl _), v | .inl (.inr (_, _, some _)), v | .inl (.inr (_, _, none)), v | .inr _, v => v
def later : Spot Γ Z → Spot Γ Z ⊕ SaltCell Γ
  | .inl y => .inl (.inl y) | .inr (h, x, some s) => .inr (.base s (h, x)) | .inr (h, x, none) => .inr (.own h (h, x))
def later' : (z : Spot Γ Z) → SaltAns V (later z) → z.Ans V | .inl _, v | .inr (_, _, some _), v | .inr (_, _, none), v => v
variable (ν : (z : Z) → PMF (V z))
abbrev saltLaw : (z : Spot Γ Z ⊕ SaltCell Γ) → PMF (SaltAns V z) := Common.laws (Spot.law ν) (Keyed.Cell.law fun _ => Common.unif Dig)
theorem embeds_soon : Embeds (Common.laws (Spot.law (Γ := Γ) ν) fun _ => Common.unif B32) (saltLaw ν) soon soon' where
  inj := by rintro ((_ | ⟨_, _, _ | _⟩) | _) ((_ | ⟨_, _, _ | _⟩) | _) e <;> simp_all [soon]
  law := by rintro ((_ | ⟨_, _, _ | _⟩) | _) <;> exact PMF.map_id _
theorem embeds_later : Embeds (Spot.law (Γ := Γ) ν) (saltLaw ν) later later' where
  inj := by rintro (_ | ⟨_, _, _ | _⟩) (_ | ⟨_, _, _ | _⟩) e <;> simp_all [later]
  law := by rintro (_ | ⟨_, _, _ | _⟩) <;> exact PMF.map_id _

/-! ## Early salts -/
theorem soon_eq (D : At V C Bool) : deskly C 1 ν D = won (Common.laws (Spot.law ν) fun _ : Label Γ => Common.unif B32)
    (fun x s => (sealing x s).via salting) (fun _ => True) D {} := by
  refine Eq.trans (mean_congr _ fun f _ => ?_) (mean_const ..)
  refine won_aside (Rel := fun s (u : Shelf C) T => s = { u with salts := T } ∧ u.opened = fun _ => none) ?_ D ⟨rfl, rfl⟩
  rintro x _ ⟨_, _, _, _, w⟩ T ⟨rfl, rfl⟩
  rcases x with (y | p) | ⟨h, y⟩ | ⟨h, x⟩ | h
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · simp only [desk, le_refl, if_true, Shelf.hidden, sealing]
    cases w (h, y) with
    | some v => exact .pure ⟨rfl, rfl, rfl⟩
    | none => exact .draw _ fun _ _ => .ret ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [desk, Nat.reduceLeDiff, if_false, sealing, Common.via_map, via_call, salting, serve_map, Prog.ask_eq, serve_seq, serve_call, keeps, cell]
    cases T h
  · exact .draw _ fun _ _ => .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl⟩
  · exact .draw _ fun _ _ => .ret ⟨rfl, rfl, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl⟩

/-! ## Late salts -/
def isOwn : Spot Γ Z ⊕ SaltCell Γ → Prop | .inr (.own ..) => True | _ => False
abbrev own (h : Label Γ) (x : Ext) : Spot Γ Z ⊕ SaltCell Γ := .inr (.own h (h, x))
/-- The box after the commitments in S were made, against the desk of level 2. -/
structure Late (S : Set (Label Γ)) (a : (Shelf C × List (Label Γ × B32)) × Tab (SaltAns (Γ := Γ) V)) (b : Shelf C × Tab (SaltAns (Γ := Γ) V)) : Prop where
  veiled : a.1.1.veiled = b.1.veiled
  shown : ∀ h s, (h, s) ∈ a.1.2 ↔ b.1.salts h = some s
  made : ∀ h, h ∈ S ↔ b.1.made h ≠ none
  opened : ∀ h s, b.1.salts h = some s → ∃ v, b.1.made h = some v ∧ b.1.opened h = some (s, b.1.value h, v)
  closed : ∀ h, b.1.salts h = none → b.1.opened h = none ∧ ∀ x, b.2 (own h x) = none
  mine : ∀ h v, b.1.made h = some v → a.2 (own h (b.1.value h)) = some v
  cells : ∀ h x, b.1.value h ≠ x ∨ b.1.made h = none → a.2 (own h x) = b.2 (own h x)
variable {k : (c : SaltCall Γ) → List (Label Γ × B32) → Prog (SaltCell Γ) (Keyed.Cell.Ans fun _ => Dig) (SaltReply c × List (Label Γ × B32))}
theorem late_step (late : Lately k) (f : Hid C → B32) (x S a b) (pre : (duty V C).pre x S) (r : Late S a b) :
    Abreast (fun r r' => r.1 = r'.1 ∧ (duty V C).fair x r.1 ∧ Late ((duty V C).next x S) r.2 r'.2)
      (Law.nest (Law.nest sealing fun z l => (toSalts z).serve (Hop.under (Spot.Ans V) k) l) (keepOn isOwn (saltLaw ν)) x a)
      (Law.nest (fun x s => (desk 2 f x s).via (sent later later')) (keepOn isOwn (saltLaw ν)) x b) := by
  obtain ⟨⟨t, l⟩, T⟩ := a; obtain ⟨u, W⟩ := b
  have off (z) (c : ¬ isOwn z) (T) : keepOn isOwn (saltLaw (Γ := Γ) ν) z T = (·, T) <$> call z := if_neg c
  have kept (h x) (T) : keepOn isOwn (saltLaw (Γ := Γ) ν) (own h x) T = (T (own h x)).elim
    ((fun v => (v, @update _ _ (fun a b => propDecidable (a = b)) T (own h x) (some v))) <$> sample (Common.unif Dig)) fun v => pure (v, T) := by rw [keepOn, if_pos (by trivial)]; rfl
  rcases x with (y | ⟨h, x, s⟩) | ⟨h, y⟩ | ⟨h, x⟩ | h
  · show Abreast _ (_ <$> (keepOn isOwn (saltLaw ν) (.inl (.inl y)) T >>= _)) (_ <$> (keepOn isOwn (saltLaw ν) (.inl (.inl y)) W >>= _))
    rw [off _ id, off _ id]
    exact .ask _ fun _ => .ret ⟨rfl, trivial, r⟩
  · simp only [Law.nest, sealing, desk, serve_map, Common.via_map, serve_call, toSalts, Hop.under, Shelf.commit, Functor.map_map]
    rcases late.ask s (h, x) l with ⟨_, m, rfl, e⟩ | ⟨n, e⟩
    · obtain ⟨v, hv, ho⟩ := r.opened h s ((r.shown h s).1 m)
      dsimp only at hv ho
      rw [e, ho, Option.filter_some, if_pos (by simp), Option.elim_some]
      show Abreast _ (_ <$> (keepOn isOwn (saltLaw ν) (own h x) T >>= _)) _
      rw [kept]
      split_ifs with d
      · rw [show T (own h x) = some v from d ▸ r.mine h v hv]; exact .pure ⟨rfl, trivial, r⟩
      · have c : T (own h x) = W (own h x) := r.cells h x (.inl d)
        show Abreast _ _ (_ <$> (keepOn isOwn (saltLaw ν) (own h x) W >>= _))
        rw [kept, c]
        cases e' : W (own h x) with
        | some w => exact .pure ⟨rfl, trivial, r⟩
        | none =>
          refine .draw _ fun w _ => .ret ⟨rfl, trivial, { r with
            closed := fun h' q => ⟨(r.closed h' q).1, fun x' => ?_⟩, mine := fun h' v' q => ?_, cells := fun h' x' q => ?_ }⟩
          · dsimp only
            refine Eq.trans (update_off (t := W) fun z => ?_) ((r.closed h' q).2 x')
            cases z; cases q.symm.trans ((r.shown h s).1 m)
          · dsimp only
            refine Eq.trans (update_off (t := T) fun z => d ?_) (r.mine h' v' q)
            simp only [own, Sum.inr.injEq, Keyed.Cell.own.injEq, Prod.mk.injEq] at z
            exact z.1 ▸ z.2.2
          · dsimp only
            by_cases z : own (Z := Z) h' x' = own h x
            · cases z; rw [update_on, update_on]
            · rw [update_off z, update_off z]; exact r.cells h' x' q
    · have o : (u.opened h).filter (·.1 = s) = none := by
        rcases q : u.salts h with _ | s'
        · rw [(r.closed h q).1]; rfl
        · obtain ⟨v, -, ho⟩ := r.opened h s' q
          exact ho ▸ if_neg fun z => n h ((r.shown h s).2 (q.trans (congrArg some (of_decide_eq_true z)))) rfl
      rw [e, o, Option.elim_none]
      show Abreast _ (_ <$> (keepOn isOwn (saltLaw ν) (.inr (.base s (h, x))) T >>= _)) (_ <$> (keepOn isOwn (saltLaw ν) (.inr (.base s (h, x))) W >>= _))
      rw [off _ id, off _ id]
      exact .ask _ fun _ => .ret ⟨rfl, trivial, r⟩
  · simp only [Law.nest, sealing, desk, Nat.one_le_ofNat, if_true, Shelf.hidden, show t.veiled = u.veiled from r.veiled]
    cases u.veiled (h, y) with
    | some v => exact .pure ⟨rfl, trivial, r⟩
    | none => exact .draw _ fun _ _ => .ret ⟨rfl, trivial, { r with veiled := rfl }⟩
  · have new : u.made h = none := by_contra fun q => pre ((r.made h).2 q)
    have shut : u.salts h = none := Option.eq_none_iff_forall_ne_some.2 fun s q => by obtain ⟨v, hv, -⟩ := r.opened h s q; cases new.symm.trans hv
    have free (x) : T (own h x) = none := (r.cells h x (.inr new)).trans ((r.closed h shut).2 x)
    simp only [Law.nest, sealing, desk, le_refl, if_true, serve_map, serve_call, toSalts, Hop.under, late.eval, Functor.map_map]
    show Abreast _ (_ <$> (keepOn isOwn (saltLaw ν) (own h x) T >>= _)) _
    rw [kept, free]
    refine .draw _ fun v _ => .ret ⟨rfl, trivial, { r with
      made := fun h' => ?_, opened := fun h' s q => ?_, mine := fun h' v' q => ?_, cells := fun h' x' q => ?_ }⟩ <;> dsimp only [duty] at *
    · by_cases z : h' = h
      · subst z; simp
      · rw [update_off z, Set.mem_insert_iff, ← r.made]; simp [z]
    · have z : h' ≠ h := fun z => by subst z; cases shut.symm.trans q
      rw [update_off z, update_off z]; exact r.opened h' s q
    · by_cases z : h' = h
      · subst z; rw [update_on] at q; rw [update_on, update_on, q]
      · rw [update_off z] at q; rw [update_off z, update_off (by simp [z])]; exact r.mine h' v' q
    · by_cases z : h' = h
      · subst z; rw [update_on, update_on] at q
        rw [update_off (by simpa using (q.resolve_right nofun).symm), free]; exact ((r.closed h' shut).2 x').symm
      · rw [update_off z, update_off z] at q; rw [update_off (by simp [z])]; exact r.cells h' x' q
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((r.made h).1 pre)
    dsimp only at hv
    simp only [Law.nest, sealing, desk, le_refl, if_true, serve_map, Common.via_map, serve_call, toSalts, Hop.under, cell, hv, Option.map_some]
    rcases late.tell h l with ⟨s, m, e⟩ | ⟨n, e⟩
    · obtain ⟨v', hv', ho⟩ := r.opened h s ((r.shown h s).1 m)
      cases hv.symm.trans hv'
      rw [e, show u.salts h = some s from (r.shown h s).1 m]
      refine .pure ⟨rfl, trivial, ?_⟩
      dsimp only at ho ⊢
      rw [← ho, update_eq_self]; exact r
    · rw [e, show u.salts h = none from Option.eq_none_iff_forall_ne_some.2 fun s q => n s ((r.shown h s).2 q)]
      refine .draw _ fun s _ => .ret ⟨rfl, trivial, { r with shown := fun h' s' => ?_, opened := fun h' s' q => ?_, closed := fun h' q => ?_ }⟩ <;>
        dsimp only at * <;> by_cases z : h' = h
      · subst z; simp [update_on, n, eq_comm]
      · rw [update_off z, ← r.shown]; simp [z]
      · subst z; rw [update_on] at q ⊢; cases q; exact ⟨v, hv, rfl⟩
      · rw [update_off z] at q ⊢; exact r.opened h' s' q
      · subst z; rw [update_on] at q; cases q
      · rw [update_off z] at q ⊢; exact r.closed h' q
section General
variable {Q Q' G σ τ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}
theorem rest_true (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog Q R Bool) (s : σ) : rest h (fun _ => True) p s = Prod.fst <$> p.serve h s := by
  simp only [rest, decide_true, Bool.and_true]; rfl
theorem fst_nest (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → τ → Prog G RG (R' x × τ)) (p : Prog Q R α) (s : σ) (t : τ) :
    Prod.fst <$> (Prod.fst <$> p.serve g s).serve h t = Prod.fst <$> p.serve (Law.nest g h) (s, t) := by
  rw [serve_map, serve_serve_pair]; simp only [Functor.map_map]; rfl
theorem lazy_kept (c : G → Prop) (μ : (x : G) → PMF (RG x)) (p : Prog G RG α) :
    lazy μ (Prod.fst <$> p.serve (keepOn c μ) fun _ => none) (fun _ => none) = lazy μ p fun _ => none := by simp only [lazy_keepOn, ite_self]
end General
theorem late_level (late : Lately k) (D : At V C Bool) (ord : (duty V C).Tracks D ∅ fun _ _ => True) :
    won (saltLaw ν) (fun z l => (toSalts z).serve (Hop.under (Spot.Ans V) k) l) (fun _ => True) (rest sealing (fun _ => True) D {}) [] = deskly C 2 ν D := by
  refine Eq.trans (mean_const ..).symm (mean_congr _ fun f _ => ?_)
  rw [← (embeds_later ν).won, won, won, ← lazy_kept isOwn, ← lazy_kept isOwn _ (rest _ _ D _)]
  simp only [rest_true, fst_nest]
  refine Abreast.lazy_true (.map (Abreast.tracked (Rel := Late) (fun x S a b => late_step ν late f x S a b) ord ?_)) ..
  exact ⟨rfl, by simp, by simp, nofun, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun, fun _ _ _ => rfl⟩
theorem salts_near (D : Caller (Desk.Ans (C := C) V)) (v : Gains) (b : v.Bounds Desk.isRead D) (ord : (duty V C).Tracks (D ()) ∅ fun _ _ => True) :
    Near (deskly C 1 ν (D ())).toReal (deskly C 2 ν (D ())).toReal (v.hideX 1 0 (1 / 2 ^ 256)) (v.hideE 1 0 (1 / 2 ^ 256)) := by
  have := keysApart B32 (Label Γ) (Label Γ × Ext) (fun _ => Dig) Owns (fun _ => Common.unif Dig) _ _ (fun _ _ _ e e' => e.symm.trans e') <|
    bounds_layer (ν₀ := Spot.law ν) (s := {}) (ok := fun _ => True) (h := sealing) (r := toSalts) (a := Sum.isLeft) (k := Sum.isLeft) (cost := fun _ => 0)
    (by
      rintro ((y | p) | _ | _ | _) s hx <;> try cases hx
      exacts [.inr ⟨.inl (.inl y), id, rfl, rfl⟩, .inr ⟨.inl (.inr _), id, rfl, rfl⟩])
    (by
      rintro ((y | ⟨h, x, _ | s⟩) | _) hz
      exacts [⟨.inr _, id, nofun, rfl⟩, ⟨.inr _, id, nofun, rfl⟩, ⟨.inl (.ask s (h, x)), id, by simp, rfl⟩, by cases hz])
    (by
      rintro (_ | ⟨h, y⟩ | _ | _) s hx
      · cases hx rfl
      · simp only [sealing, Shelf.hidden]
        cases s.veiled (h, y); exacts [fun _ _ => trivial, trivial]
      all_goals exact ⟨le_rfl, fun _ => trivial⟩)
    (by rintro ((_ | ⟨_, _, _ | _⟩) | _ | _) <;> exact ⟨by first | exact le_rfl | exact Nat.zero_le _, fun _ => trivial⟩) (Sess.Costs.free _) b
  obtain ⟨k, late, e⟩ := late_box (N := B32) (may := Owns (Γ := Γ)) fun _ => Common.unif Dig
  rw [Keyed.early, e, through_still (embeds_soon ν) salting (by rintro ((_ | ⟨_, _, _ | _⟩) | _ | _) <;> rfl) trivial, Sessions.Desks.through,
    late_level ν late _ ord, ← soon_eq, card_B32] at this
  simpa only [Gains.under, max_self, add_zero, mul_zero] using this
end Glaze.Game.Quantum.Pool.Foyer
namespace Glaze.Game.Quantum.Pool
open Common Foyer
theorem salted : Salted := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  rw [truly_eq (by norm_num), truly_eq (by norm_num)]
  refine chains.2.2.1 _ _ _ _ _ _ _ (add_le_add le_rfl ?_) (le_of_eq ?_) (salts_near ν _ _ (gains row cnt) (orderly _))
  · simp only [Gains.under, Gains.quantum, poolReads, id]
    rw [mul_one_div]
    gcongr
    norm_cast; omega
  · simp only [Gains.under, Gains.quantum, id, Nat.cast_one, one_mul, mul_one_div]

end Glaze.Game.Quantum.Pool
