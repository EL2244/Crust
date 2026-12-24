import AllLive.Proof.Sessions.Tokens
/-! # Lasting keys and the keys of honest pairs are hidden names -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Rime (Key)
variable {G : Setting}

abbrev Honest (G : Setting) := {i : G.Party // i ∉ G.C}
theorem card_honest : Fintype.card (Honest G) = honest G := by
  rw [Fintype.card_subtype]; congr 1; ext i; simp
theorem card_key : (Fintype.card Key : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]

namespace PairKeys
abbrev Pairs (G : Setting) := {p : Honest G × Honest G // p.1 ≤ p.2}
theorem card_pairs : Fintype.card (Pairs G) = honest G * (honest G + 1) / 2 := by
  rw [← Fintype.card_congr Sym2.sortEquiv, Sym2.card, card_honest, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
abbrev X (G : Setting) := (Dig × G.Party × Seed) ⊕ Dig × Fin G.r.K
abbrev Y : X G → Type := Two (fun _ => Dig) fun _ => Vec 5 (Rime.B 10)
def law : (x : X G) → PMF (Y x) | .inl _ => unif _ | .inr _ => unif _
instance (x : X G) : Countable (Y x) := by cases x <;> infer_instance
abbrev U (G : Setting) := Ask Key (Pairs G) (X G) (Low G)
abbrev W (G : Setting) := Cells Key (Pairs G) (Y (G := G)) (Low.Ans (G := G))
def asks (a : U G) : Prog (U G) (Ask.Ans Y Low.Ans) (a.Ans Y Low.Ans) := call a
/-- The two parties are honest and in order. -/
def Both (i j : G.Party) : Prop := i ∉ G.C ∧ j ∉ G.C ∧ i ≤ j
def Both.pair {i j : G.Party} (h : Both i j) : Pairs G := ⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩
def lift : (z : Low G) → Prog (U G) (Ask.Ans Y Low.Ans) z.Ans
  | .s (.token gid i key fr) => asks (.pub key (.inl (gid, i, fr))) | .s (.mask key lb k) => asks (.pub key (.inr (lb, k)))
  | .lasting i gid fr => if h : Both i i then asks (.sec h.pair (.inl (gid, i, fr))) else asks (.other (.lasting i gid fr))
  | .mk i j lb k => if h : Both i j then maskOf <$> asks (.sec h.pair (.inr (lb, k))) else asks (.other (.mk i j lb k))
  | z => asks (.other z)
def place : (z : Low G) → (c : Keyed.Cell Key (Pairs G) (X G) ⊕ Low G) × (W G c → z.Ans)
  | .s (.token gid i key fr) => ⟨.inl (.base key (.inl (gid, i, fr))), id⟩ | .s (.mask key lb k) => ⟨.inl (.base key (.inr (lb, k))), id⟩
  | .lasting i gid fr => if h : Both i i then ⟨.inl (.own h.pair (.inl (gid, i, fr))), id⟩ else ⟨.inr (.lasting i gid fr), id⟩
  | .mk i j lb k => if h : Both i j then ⟨.inl (.own h.pair (.inr (lb, k))), maskOf⟩ else ⟨.inr (.mk i j lb k), id⟩
  | z => ⟨.inr z, id⟩
def back : Keyed.Cell Key (Pairs G) (X G) ⊕ Low G → Low G
  | .inl (.base key (.inl (gid, i, fr))) => .s (.token gid i key fr) | .inl (.base key (.inr (lb, k))) => .s (.mask key lb k)
  | .inl (.own _ (.inl (gid, i, fr))) => .lasting i gid fr | .inl (.own h (.inr (lb, k))) => .mk h.1.1 h.1.2 lb k
  | .inl (.name _) => .name 0 | .inr z => z
theorem back_place (z : Low G) : back (place z).1 = z := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals first | rfl | (simp only [place]; split_ifs <;> rfl)
def renamed (z : Low G) : Prog _ (W G) z.Ans := readAt (place z)
theorem lazy_renamed (p : L G Bool) : lazy (laws (Keyed.Cell.law law) (Low.law false)) (p.via renamed) (fun _ => none) =
    lazy (Low.law false) p fun _ => none := by
  refine lazy_rename _ _ _ _ (LeftInverse.injective back_place) (fun z => ?_) p
  let P (y : (c : _) × (W G c → z.Ans)) : Prop := (laws (Keyed.Cell.law law) (Low.law false) y.1).map y.2 = Low.law false z
  show P (place z)
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> exact PMF.map_id _
  all_goals first | exact PMF.map_id _ | (rw [place]; split_ifs <;> first | exact PMF.map_id _ | rfl)
theorem lift_late (z : Low G) : (lift z).via (route true) = renamed z := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals first | rfl | (rw [lift, renamed, place]; split_ifs <;> rfl)

/-- The table with the names at honest pairs. -/
def merge (k : Pairs G → Key) (t : G.Party → G.Party → Key) (i j : G.Party) : Key := if h : Both i j then k h.pair else t i j
theorem merge_on (k t) {i j : G.Party} (b : Both i j) : merge k t i j = k b.pair := dif_pos b
theorem merge_uniform {β : Type} (K : (G.Party → G.Party → Key) → PMF β) :
    ((unif (Pairs G → Key)).bind fun k => (unif _).bind fun t => K (merge k t)) = (unif _).bind K := by
  let e : (Pairs G → Key) × (G.Party → G.Party → Key) ≃ (Pairs G → Key) × (G.Party → G.Party → Key) :=
    Involutive.toPerm (fun u => (fun p => u.2 p.1.1 p.1.2, merge u.1 u.2)) fun u => by
      refine Prod.ext (funext fun p => dif_pos ⟨p.1.1.2, p.1.2.2, p.2⟩) (funext fun i => funext fun j => ?_)
      simp only [merge]; split_ifs <;> rfl
  rw [← Reprogram.unif_prod fun u : (Pairs G → Key) × (G.Party → G.Party → Key) => K (merge u.1 u.2)]
  refine (Reprogram.unif_equiv e fun u => K u.2).trans ?_
  rw [Reprogram.unif_prod]; exact PMF.bind_const _ ((unif _).bind K)
theorem merge_same {Q β : Type} {R : Q → Type} (K : (G.Party → G.Party → Key) → Prog Q R β) :
    (sample (unif (Pairs G → Key)) >>= fun k => sample (unif _) >>= fun t => K (merge k t)).Same (sample (unif _) >>= K) :=
  fun _ h u => by simp only [lawWith_sample_seq]; exact merge_uniform fun t => lawWith h (K t) u
theorem both_sorted {i j : G.Party} (hi : i ∉ G.C) (hj : j ∉ G.C) : Both (min i j) (max i j) := by
  rcases le_total i j with h | h <;> simp [Both, h, hi, hj]
theorem agree (k : Pairs G → Key) (s ek t) : Agree (((tokened byLasting false).via lift).via (named k))
    ((tokened byKey true).via renamed) (⟨s, ek, t⟩ : Fixed G) ⟨s, ek, merge k t⟩ := by
  have low (u : Under G.r) (tk) : ((u.at tk).via lift).via (named k) = (u.at tk).via renamed := by cases u <;> rfl
  have tok (gid i n fr u) (h : i ∉ G.C) : ((byLasting ⟨s, ek, t⟩ gid i n fr u).via lift).via (named k) =
      (byKey ⟨s, ek, merge k t⟩ gid i n fr u).via renamed := by
    have b : Both i i := ⟨h, h, le_rfl⟩
    have e : (⟨s, ek, merge k t⟩ : Fixed G).key i i = k b.pair := by
      rw [Fixed.key, min_self, max_self]; exact merge_on k t b
    simp only [byLasting, byKey, Common.via_call, Common.via_bind, lift, b, dif_pos, low]; rw [e]; rfl
  refine ⟨rfl, rfl, fun i j c => ?_, ?_, rfl, fun gid i n h _ => ?_, rfl, fun gid i a lb h _ => ?_, fun i h => ?_⟩
  · refine (dif_neg fun b : Both (min i j) (max i j) => ?_ : merge k t _ _ = t _ _).symm
    rcases le_total i j with l | l <;> simp only [l, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at b <;>
      exact c.elim (by first | exact b.1 | exact b.2.1) (by first | exact b.1 | exact b.2.1)
  · funext w x
    cases x with
    | expandA rho => simp only [Sim.via, tokened, planted]; split_ifs <;> rfl
    | _ => rfl
  · simp only [Sim.via, tokened, nonces, Common.via_bind, Common.via_map, Common.via_each, Common.via_sample, tok _ _ _ _ _ h]
    congr 1; funext fr; congr 1; funext o
    cases o with
    | none => rfl
    | some y => simp only [Option.elim, Common.via_bind, Common.via_each, Common.via_call, Common.via_pure, tok _ _ _ _ _ h]; rfl
  · simp only [Sim.via, tokened, Common.via_bind, Common.via_map, Common.via_each, Common.via_pure, tok _ _ _ _ _ h]
  · funext ss lb n v K
    simp only [Sim.via, tokened, inner, Common.via_map, Common.via_each]
    congr 2; funext j
    split_ifs with c
    · have b := both_sorted h c.2
      simp only [pairMask, Bool.false_eq_true, if_false, if_true, Common.via_call, Common.via_map, lift, b, dif_pos, Fixed.key]
      rw [merge_on k t b]; rfl
    · rfl
theorem early_eq (σ) (A : Adversary G) : world law (Low.law false) false ((wholeRun (tokened byLasting false) σ false A).via lift) =
    (stored σ false (tokened byKey true) false).chance A := by
  rw [world_named, chance_stored, ← lazy_renamed]
  congr 2
  refine Prog.Same.lazy_eq ?_ ..
  simp only [wholeRun_via]
  simp only [wholeRun, play, begin, LawfulMonad.bind_assoc, pure_bind,
    fun k s ek t p => (agree k s ek t).run (((numbers_tokened ..).via _).via _) false p .empty sane_start]
  refine (Prog.Same.sample_swap _ _ _).trans (.right _ fun s => (Prog.Same.sample_swap _ _ _).trans (.right _ fun seeds => ?_))
  have := merge_same fun t => (A (shown (eks seeds))).serve (reply ((tokened byKey true).via renamed))
    (⟨s, eks seeds, t⟩, ⟨false, none, fun _ => none, [], []⟩, .empty) >>= fun r => final ((tokened byKey true).via renamed) false r.1 r.2
  convert this using 6
theorem late_eq (σ) (A : Adversary G) : world law (Low.law false) true ((wholeRun (tokened byLasting false) σ false A).via lift) =
    (stored σ false (tokened byLasting false) false).chance A := by
  rw [world, Common.via_via, funext lift_late, lazy_renamed, chance_stored]
end PairKeys

theorem hidesKeys : HidesKeys := fun G A _ _ v M hv hs σ => by
  have := hide_stored (tok := byLasting) PairKeys.law (fun _ g i _ fr u => calls_add (p := call (Low.lasting i g fr)) (m := 1) (calls_one _) fun _ => by cases u <;> exact calls_one _)
    (r := PairKeys.lift (G := G)) (fun z => by
      rcases z with x | _ | _ | _ | _ | _ | _ | _
      · cases x <;> exact calls_one _
      all_goals first | exact calls_one _ | (simp only [PairKeys.lift]; split_ifs <;> first | exact calls_one _ | exact calls_map _ (calls_one _)))
    (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) (fun x => by cases x <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) σ hv hs
  simpa only [PairKeys.early_eq, PairKeys.late_eq, card_key, PairKeys.card_pairs, Hidden] using this
end AllLive.Proof
