import HelpedWhiteout.Proof.KeysLayer
/-! # Pair keys between honest parties stay hidden -/
noncomputable section
namespace HelpedWhiteout.Keys
open Common Common.Hop Classical Finset Function Plan
open scoped ENNReal
variable {G : Setting} {Z α : Type} {V : Z → Type}

/-! ## Points read at other places -/
/-- A place for each point, with the map from its value. -/
abbrev Spot (G : Setting) (V : Z → Type) := (z : Z) → (y : Point G ⊕ Held G) × (Values G y → V z)
def routed (spot : Spot G V) (p : Prog Z V α) : Below G α := p.via fun z => (spot z).2 <$> call (spot z).1
theorem lazy_routed {ν : (z : Z) → PMF (V z)} (spot : Spot G V) (inj : Injective fun z => (spot z).1)
    (law : ∀ z, (belowLaw G (spot z).1).map (spot z).2 = ν z) (p : Prog Z V α) :
    lazy (belowLaw G) (routed spot p) (fun _ => none) = lazy ν p fun _ => none := tables.1 _ _ _ _ _ _ _ _ _ p inj law
theorem fixed_routed (spot : Spot G V) (g) (p : Prog Z V α) : fixed g (routed spot p) = fixed (fun z => (spot z).2 (g (spot z).1)) p :=
  fixed_via g (fun _ => rfl) p
theorem fixed_deal (g : (z : Z) → V z) : fixed g (sample (deal G)) = deal G := PMF.bind_pure _

/-! ## From the game to names drawn early -/
def early : Spot G (Point.Ans (G := G))
  | .keyed k x => ⟨.inr (.base k x), id⟩
  | y => ⟨.inl y, id⟩
def isName : Point G ⊕ Held G → Bool | .inr (.name _) => true | _ => false
theorem to_early (B : Input G → Code G Bool) : (vault G).chance B ≤ (Keyed.early may Cell.law).chance ((layer G).run B) := by
  let W (key : Ends G → Key) : Prog (Point G) Point.Ans Bool := play (rekeyed key <$> sample (deal G)) real (fun b _ => pure b) B
  have w (g key) : fixed g (W key) true = mean (deal G) fun y =>
      val (fun x s => fixed g (real x s)) (fun b _ => indB b) (B (rekeyed key y).1) (rekeyed key y).2 := by
    rw [fixed_play, fixed_map, fixed_deal, mean_map]
  have all (key : Ends G → Key) : mask univ.toList key = key := funext fun e => by simp [mask]
  have one := lazy_gather (belowLaw G) (o := isName) (fun e : Ends G => .inr (.name e)) (fun _ => id) (fun _ _ e => by simpa using e)
    (fun _ => rfl) (fun _ => PMF.map_id _) (nodup_toList univ) (fun key => routed early (W key))
    (fun _ => free_via (fun y => by cases y <;> exact Law.calls_map.2 (calls_call _ le_rfl)) _) _ (fun _ _ => rfl) fun _ _ => rfl
  rw [Keyed.early, box_chance, vault, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_mono _ (p' := sample (unif _) >>= W) fun g => le_of_eq ?_).trans
    (le_trans (le_of_eq ?_) ((congrArg (· true) one).ge.trans (lazy_mono _ fun g => le_of_eq ?_))))
  · rw [fixed_play, fixed_deal, deal_rekeyed]
    exact ((bind_true _ _).trans (congrArg _ (funext fun key => w g key))).symm
  · refine congrArg (fun f => (unif _).bind f true) (funext fun key => ?_)
    rw [all]
    refine (lazy_routed early (fun y y' e => ?_) (fun y => ?_) _).symm
    · cases y <;> cases y' <;> simp_all [early]
    · cases y <;> exact PMF.map_id _
  · let key (e : Ends G) : Key := g (.inr (.name e))
    let own : (y : Point G) → y.Ans := fun | .keyed _ x => g (.inr (.base (key x.ends) x)) | y => g (.inl y)
    rw [fixed_bind, fixed_gather g (v := key) fun _ => rfl, PMF.pure_bind, all, fixed_routed, w, fixed_boxed,
      gather_read g (v := key) fun _ => rfl]
    refine mean_congr _ fun y _ => ?_
    rw [mean_pure]
    exact (vault_val (own := own) (fun z => by cases z <;> rfl) ..).trans
      (box_val _ g (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl) ..).symm

/-! ## From names drawn late to hidden keys -/
def Front (x : Cell G) : Prop := Known x.ends ∨ ∃ u, x = .word u
def late : Spot G (Both G)
  | .inl (.order r) => ⟨.inl (.order r), id⟩
  | .inl (.keyed k x) => ⟨.inr (.base k x), id⟩
  | .inl (.cell x) => if Front x then ⟨.inr (.own x.ends x), id⟩ else ⟨.inl (.keyed 0 x), id⟩
  | .inr (.h y) => ⟨.inl (.h y), id⟩
  | .inr (.com x sd) => ⟨.inl (.com x sd), id⟩
  | .inr (.cell x) => if Front x then ⟨.inl (.keyed 0 x), id⟩ else ⟨.inr (.own x.ends x), id⟩
theorem late_injective : Injective fun z => (late (G := G) z).1 := by
  rintro ((_ | _ | x) | _ | _ | x) ((_ | _ | x') | _ | _ | x') e <;> simp only [late] at e <;> (try split_ifs at e) <;> simp_all
theorem late_law (z) : (belowLaw G (late z).1).map (late z).2 = laws Side.law Sessions.Point.law z := by
  have two {V : Type} {ν : PMF V} (c : Prop) [Decidable c] {s s' : (y : Point G ⊕ Held G) × (Values G y → V)}
      (a : (belowLaw G s.1).map s.2 = ν) (b : (belowLaw G s'.1).map s'.2 = ν) :
      (belowLaw G (if c then s else s').1).map (if c then s else s').2 = ν := by by_cases h : c; rwa [if_pos h]; rwa [if_neg h]
  rcases z with (_ | _ | x) | _ | _ | x <;> first | exact PMF.map_id _ | exact two _ (PMF.map_id _) (PMF.map_id _)
theorem from_late (B : Input G → Code G Bool) : (Keyed.late may Cell.law).chance ((layer G).run B) ≤ (hidden G).chance B := by
  rw [Keyed.late, box_chance, Plan.hidden, chance_on, ← lazy_routed late late_injective late_law]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => le_of_eq ?_)
  let own : (y : Point G) → y.Ans := fun | .keyed _ x => g (.inr (.own x.ends x)) | y => g (.inl y)
  let ask (key : Ends G → Key) : (y : Point G) → y.Ans := fun
    | .keyed k x => if Known x.ends ∧ k = key x.ends then g (.inr (.own x.ends x)) else g (.inr (.base k x)) | y => g (.inl y)
  have front {x : Cell G} (h : Front x) : (late (.inl (.cell x))).2 (g (late (.inl (.cell x))).1) = g (.inr (.own x.ends x)) := by
    have e : late (.inl (.cell x)) = ⟨.inr (.own x.ends x), id⟩ := if_pos h
    rw [e]; rfl
  have back {x : Cell G} (h : ¬ Front x) : (late (.inr (.cell x))).2 (g (late (.inr (.cell x))).1) = g (.inr (.own x.ends x)) := by
    have e : late (.inr (.cell x)) = ⟨.inr (.own x.ends x), id⟩ := if_neg h
    rw [e]; rfl
  rw [fixed_boxed, fixed_routed, fixed_play, fixed_deal, deal_rekeyed fun y => val _ _ (B y.1) y.2, mean_comm (unif _),
    gather_new g (l := shown G) (fun e s hs => ?_) (nodup_toList _) [] (by simp)]
  · refine mean_congr _ fun y _ => (mean_map ..).trans (mean_congr _ fun key _ => ?_)
    refine (box_val (own := own) (ask := ask key) _ g (fun z => by cases z <;> rfl) (fun z => ?_) ..).trans
      (hidden_val _ (fun z => ?_) (fun z => ?_) ..).symm
    · cases z with
      | keyed k x =>
        simp only [askBox, serve_call, under, ask, List.nil_append]
        split
        · next p hp =>
          obtain ⟨e, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hp)
          obtain ⟨rfl, rfl⟩ : key e = k ∧ x.ends = e := by simpa using List.find?_some hp
          rw [if_pos ⟨by simpa [shown] using m, rfl⟩]; rfl
        · next hp =>
          rw [if_neg fun u => by simpa [u.2] using List.find?_eq_none.1 hp _ (List.mem_map.2 ⟨x.ends, by simpa [shown] using u.1, rfl⟩)]; rfl
      | _ => rfl
    · cases z with
      | keyed k x =>
        simp only [ownCall, cellOf]
        split_ifs with h
        exacts [congrArg PMF.pure (front h), congrArg PMF.pure (back h)]
      | _ => rfl
    · cases z with
      | keyed k x =>
        simp only [askCall, ask]
        split_ifs with h
        exacts [congrArg PMF.pure (front (.inl h.1)), rfl]
      | _ => rfl
  · simp only [showBox, serve_call, under]
    rw [List.find?_eq_none.2 fun p m => by simpa using hs p m]
    rfl
end HelpedWhiteout.Keys

namespace HelpedWhiteout.Plan
open Common Common.Hop Keys
theorem keys : Keys := fun G B v hv => by
  have k := keysApart Key (Ends G) (Cell G) Cell.Ans may Cell.law ((layer G).run B) (v.under (max · 1) 0)
    (fun _ _ _ a b => a.symm.trans b) (by convert layer_gains hv using 2; rename_i x; cases x <;> rfl)
  rw [show (Fintype.card Key : ℝ) = 2 ^ 256 by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num] at k
  exact (Real.sqrt_le_sqrt (to_early B)).trans (k.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (from_late B) le_rfl)) le_rfl))
end HelpedWhiteout.Plan
