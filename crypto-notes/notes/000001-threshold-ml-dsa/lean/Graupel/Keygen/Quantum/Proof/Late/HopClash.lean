import Graupel.Keygen.Quantum.Proof.Late.HopClashGame
import Graupel.Keygen.Links.Proof.Tidy
/-! # Two logged points under one label rarely have one first part -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late.Clash
open Classical Finset Function Common Common.Threshold Whole Links
open Links.Counts
open Graupel.Proof.Whole (Costs Costs.calls costs_map costs_then costs_ite)
open MoulinUnaided.Joined (serve_calls)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-- The points of G, and their marks: the label and the first part. -/
def isG : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist → Bool | .inl (.inr _) => true | _ => false
def print : (z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Two Links.Public.Ans (Tools.Secret.Ans Λ) z → Option (Digest × Party × Digest)
  | .inl (.inr x), y => some (x.1, x.2.1, y.1)
  | _, _ => none
def cells (_ : Forgery types) (u : Stage Λ T N F (List Spot)) : List (Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) := u.1.2.map fun x => .inl (.inr x)
theorem filter_cells (f) (u : Stage Λ T N F (List Spot)) : (cells f u).filter isG = cells f u :=
  List.filter_eq_self.2 fun z hz => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz; rfl
set_option exponentiation.threshold 600 in
theorem spread : Hop.Spread (game Λ T N C loads F) isG print (1 / 2 ^ 512) := by
  rintro ((_ | x) | _) ((_ | x') | _) y' a b - <;> first | (cases a; done) | (cases b; done) | skip
  change Vow at y'
  have small (S : Set Vow) (h : ∀ y ∈ S, y.1 = y'.1) : (unif Vow).toOuterMeasure S ≤ mean (unif Vow) fun y => ind (y.1 = y'.1) := by
    rw [PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases e : y ∈ S
    · exact (Set.indicator_le_self _ _ y).trans ((mul_one _).ge.trans (mul_le_mul_right (ind_pos (h y e)).ge _))
    · exact (Set.indicator_of_notMem e _).le.trans zero_le
  refine (small _ fun y c => ?_).trans ?_
  · have c : some (x.1, x.2.1, y.1) = some (x'.1, x'.2.1, y'.1) := c
    simp only [Option.some.injEq, Prod.mk.injEq] at c
    exact c.2.2
  rw [mean_unif_prod]
  simp only [mean_const]
  refine (mean_ind_mem_le _ (fun c => (unif_apply c).le) {y'.1} 1 (by simp)).trans_eq ?_
  rw [card_Dig, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp
theorem profile : (game Λ T N C loads F).Profile mark (fun _ => false) fun _ => 1 := by
  rintro (((z | _ | _ | _) | z | x | _) | _) ⟨⟨⟨b, s, g, l⟩, p⟩, w⟩ hx <;> first | (cases hx; done) | skip
  · refine ⟨.ask (.inr (.inl (.inl (.inl z)))) .ret, ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    simp only [game, Game.on, host, upper, front, if_true]; rfl
  · exact ⟨.ask (.inr (.inl (.inl (.inr z)))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨.ask (.inr (.inl (.inr x))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

/-! ## The game's own reads of G -/
def hashing : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool | .inr (.G _) | .inr (.vow ..) => true | _ => false
theorem calls_below (x) (w : Ring Λ) : Law.Calls isG (below Λ N C x w) (hashing x).toNat := by
  have st (i j y) : Law.Calls isG (w.stream C i j y) 0 := by
    unfold Ring.stream; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  have zero (i ι h) : Law.Calls isG (w.zeroShare N C i ι h) 0 := Law.calls_map.2 (Hop.calls_each (n := 0) fun j => by
    split_ifs; exacts [Law.calls_map.2 (st ..), trivial])
  rcases x with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact Law.calls_map.2 (zero ..)
  | tag | test | point | encrypt | decrypt | stored => exact Law.calls_map.2 (st ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow i h x =>
    simp only [Links.below, Ring.answer]; split
    · trivial
    · exact Hop.calls_le (m := 1) (zero ..) (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
theorem length_points (s p) : (points N C s p).length ≤ #(C.filter (·.val < N)) := by
  cases p <;> simp [points]
/-- A message reads G at most a times and lists at most 256 - a points. -/
theorem step_cost (x) (hx : ¬ mark x) (u : Bool × Floor Λ T N F) :
    ∃ a, Law.Calls hashing (upper Λ T N C loads F x u) a ∧ a + (listed T N C F x u.2.1).length ≤ 256 := by
  obtain ⟨b, s, g, e⟩ := u
  let W : Rates := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩
  have light (y) : (hashing (Λ := Λ) y).toNat ≤ W.weight y := by
    rcases y with y | y; · exact le_rfl
    cases y <;> exact le_rfl
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine ⟨0, Costs.calls ?_ light, Nat.zero_le _⟩
    exact costs_map (costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move 0 x g)) (by simp)) trivial)
  · cases hx rfl
  · cases hx rfl
  · have len : (listed T N C F (.inl (.inr (.inr (.inr (i, o))))) s).length ≤ #(C.filter (·.val < N)) := by
      cases o; exacts [Nat.zero_le _, length_points ..]
    by_cases hi : i ∈ honest N C
    · refine ⟨129, Costs.calls ?_ light, ?_⟩
      · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step (k := 1) (by simp [Rates.Fits, W]) o)))
      have : #(C.filter (·.val < N)) < 128 := by
        refine (card_lt_univ_of_notMem (x := i) fun c => ?_).trans_eq (Fintype.card_fin 128)
        exact (mem_filter.1 hi).2.2 (mem_filter.1 c).1
      dsimp only; omega
    · refine ⟨0, Law.calls_map.2 ?_, ?_⟩
      · rw [front, if_pos hi]; trivial
      · have := (card_le_univ (C.filter (·.val < N))).trans_eq (Fintype.card_fin 128)
        dsimp only; omega
  · refine ⟨0, Costs.calls ?_ light, Nat.zero_le _⟩
    exact costs_ite (fun _ => trivial) fun _ _ => trivial
theorem calls_lower {α : Type} {p : Base Λ α} {n} (h : Law.Calls isG p n) : Law.Calls (onSide isG) (Hop.lower p) n :=
  Law.calls_mono (Hop.calls_via (k := 1) h fun _ => ⟨(one_mul _).ge, fun _ => trivial⟩) (one_mul n).le
theorem calls_reads (l : List (Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist)) : Law.Calls isG (Hop.reads l : Base Λ _) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (Nat.le_add_left ..), fun _ => Law.calls_map.2 (Law.calls_mono ih (by
      have := Bool.toNat_le (isG z); simp only [List.length_cons]; omega))⟩
theorem budget (fin) (M : ℕ) : ((game Λ T N C loads F).ending isG cells fin).Budget mark (onSide isG)
    (fun u m => u.1.2.length + 256 * m) M (256 * M) := by
  refine ⟨fun _ => (zero_add _).le, fun x u m hx => ?_, fun f u m => ?_⟩
  · obtain ⟨a, ca, la⟩ := step_cost (C := C) (loads := loads) x hx u.1.1
    have : (game Λ T N C loads F).host x u = (fun r => (r.1.1, (r.1.2, listed T N C F x u.1.1.2.1 ++ u.1.2), r.2)) <$>
        Hop.lower ((upper Λ T N C loads F x u.1.1).serve (below Λ N C) u.2) := via_map ..
    refine this ▸ Law.spends_map.2 (Law.spends_of_calls (calls_lower (serve_calls calls_below ca u.2)) (by omega) fun r k l => ?_)
    simp only [List.length_append]; omega
  · refine Hop.calls_le (n := 0) (m := u.1.2.length) (calls_lower (Law.calls_map.2 (Law.calls_map.2 (serve_calls calls_below ?_ _))))
      (fun _ => Law.calls_map.2 (calls_lower ?_)) (by omega)
    · exact (costs_map (weighs_oracles (c := fun y => (hashing y).toNat) (fun _ => le_rfl) (weighs_goal 0 ..))).calls fun _ => le_rfl
    · erw [filter_cells]; exact Law.calls_mono (calls_reads _) (List.length_map ..).le

/-! ## The end of the game, at fixed tables -/
theorem ending_le (A : Player Λ T N F) :
    ((game Λ T N C loads F).ending isG cells fun b l => b ∧ Hop.Apart print l).chance A ≤ (Env.random (law Λ)).Pr (seen C loads A) := by
  have : ∀ z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist, Countable (Two Links.Public.Ans (Tools.Secret.Ans Λ) z) := by
    rintro (((z | z) | _) | z) <;> (try cases z) <;> infer_instance
  let p : Base Λ Bool := (A ()).serve (host T N C loads F) (start Λ T N C F Spot) >>= fun r => last T N C F r.1 r.2 >>= fun b =>
    (fun l => decide (b ∧ Hop.Apart print l)) <$> Hop.reads (cells r.1 r.2)
  have e : ((game Λ T N C loads F).ending isG cells fun b l => b ∧ Hop.Apart print l).play A = p := by
    simp only [Game.play, Hop.play, Game.ending, game, Game.on, (Hop.plays.1 _ _ _).1, p]
    refine (pure_bind ..).trans (congrArg _ (funext fun r => ?_))
    erw [filter_cells, Hop.raise, via_bind]
    refine (congrArg₂ (· >>= ·) ((Hop.plays.1 _ _ _).1 _) (funext fun b => (via_map ..).trans
      (congrArg (_ <$> ·) ((Hop.plays.1 _ _ _).1 _)))).trans ?_
    rw [bind_map_left]
    simp only [decide_eq_true_eq]
  have := (Hop.fixes Unit Empty Unit _ Unit Nothing _ (law Λ) (pure ((), ())) nofun (fun _ _ => pure false) fun _ => pure ()).2.2 p
    ((decide ·) <$> seen C loads A) (pure false) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun g => ?_
  · rw [Hop.plays.2, e, ← lazy_decide]
    refine this.trans_eq ?_
    simp [lazy, Prog.pure_eq, PMF.pure_apply]
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    rw [one_mul, ← fixed_fix, ← fixed_fix g (_ <$> _), fix, fix, via_map, via_bind]
    rw [show Prog.via _ (seen C loads A) = _ from fix_seen A g, _root_.map_bind, Hop.fixed_bind, Hop.fixed_bind, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
    rw [via_bind, Functor.map_map, Hop.fixed_map, Hop.fixed_bind, PMF.map, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => mul_le_mul_right ?_ _
    rw [via_map]
    rw [show Prog.via _ (Hop.reads _) = _ from fix_reads g _]
    simp only [map_pure, Hop.fixed_pure, comp_apply, PMF.pure_apply]
    split_ifs with u v
    · exact le_rfl
    · obtain ⟨hb, apart⟩ := of_decide_eq_true u.symm
      refine (v (@decide_eq_true _ (_) ⟨hb, ?_⟩).symm).elim
      rintro ⟨_, ha, _, hb, e₁, e₂, ne, e₃⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      have m (x) (hx : x ∈ r.2.1.2) : (⟨.inl (.inr x), g (.inl (.inr x))⟩ : (z : _) × Two Links.Public.Ans (Tools.Secret.Ans Λ) z) ∈
          (cells r.1 r.2).map fun z => ⟨z, g z⟩ :=
        List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
      have := apart _ (m x hx) _ (m y hy) (congrArg some (Prod.ext e₁ (Prod.ext e₂ e₃)))
      exact ne (congrArg (·.2.2) (Sum.inr.inj (Sum.inl.inj this)))
    all_goals exact zero_le
theorem replies (x : Links.Call Λ T N F ⊕ Names) : Nonempty (Tamper.Named (Links.Call.Ans Λ T N F) Names x) := by
  rcases x with ((z | _ | _ | ⟨_, x⟩) | z | _ | _) | _ <;> first | infer_instance | exact x.elim | (cases z <;> infer_instance)
attribute [local irreducible] Game.chance Layer.Own Law.Calls Gains.Bounds in
theorem _root_.Graupel.Keygen.Quantum.Late.clashes : Clashes := fun Λ T N C loads E F A q d h M acts sends => by
  have := replies (Λ := Λ) (T := T) (N := N) (F := F)
  obtain ⟨B, same, bounds⟩ := (acts.mono (h' := h + 9216 * M + 4) (by omega)).gains
  have sends' : Sends mark B M := fun i => @same_calls _ _ _ _ _ this _ _ (same i) (sends i)
  have own (fin) := (Hop.owns _ _ _ _ _ _ _ _ ((game Λ T N C loads F).ending isG cells fin) _ (onSide isG) B M sends').2.1 _ _ (budget fin M)
  have a := ((((Hop.collides _ _ _ _ (game Λ T N C loads F) mark isG B).2 _ 1 (256 * M) profile bounds).1 _ print _ (by positivity)
    spread).2 cells (own _)).2
  have e : (wire Λ T N C loads F).chance N C A = (wire Λ T N C loads F).chance N C B :=
    Prog.Same.pr (Prog.Same.left (Prog.Same.serve (same ()) ((wire Λ T N C loads F).ideal N C) _) _) _
  have e' : (Env.random (law Λ)).Pr (seen C loads B) = (Env.random (law Λ)).Pr (seen C loads A) :=
    Prog.Same.pr ((Prog.Same.serve (Prog.Same.symm (same ())) _ _).left _) _
  exact (e.trans (game_chance B).symm).trans_le (a.trans (add_le_add_left ((ending_le B).trans_eq (e'.trans (win_seen A).symm)) _))
end Graupel.Keygen.Quantum.Late.Clash
