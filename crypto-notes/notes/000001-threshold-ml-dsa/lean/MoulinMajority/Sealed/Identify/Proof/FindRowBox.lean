import MoulinMajority.Sealed.Identify.Proof.FindRowBase
import MoulinMajority.Sealed.Proof.World
import Common.Hops.Proof.ToolsHold
/-! # The game with all streams of one salt in one cell, under the box that sets values anew -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (mean_draw mean_ret)
open Shared.Games Moulin.Proof
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev Boxed := Redraw.Call Dig Dig
abbrev Code (G : Setup) := Prog (Boxed ⊕ Oracle G) (Two (Redraw.Call.Reply (Fn G)) (Oracle.Ans G))
def route : (z : Oracle G) → Code G (Oracle.Ans G z)
  | .inr (.dither u rid salt i k) => .ask (.inl (.ask salt)) fun F => .ret (conv u rid salt i k (F (u, rid, i, k)))
  | z => .ask (.inr z) .ret
def saltLaw : PMF (List Dig × Dig) := (unif Dig).map fun u => ([u], u)
abbrev Asks (D : Form G V) : Threshold.Move (layered D) ⊕ Shot G → Type := Two Threshold.Move.Reply fun _ => Dig
def salting (k : ℕ) : (x : Threshold.Move (layered D) ⊕ Shot G) → Config (layered D) → Code G (Asks D x × Config (layered D))
  | .inl x, c => ((model D).answer x c).via route
  | .inr s, c => if s.h.no = k then .ask (.inl (.set saltLaw)) fun r => (·, c) <$> Option.elim r (sample (unif Dig)) (pure ·.2) else (·, c) <$> sample (unif Dig)
def verdict (k : ℕ) (y : RunSummary G × Held G) (c : Config (layered D)) : Reading G Bool := (fun b => decide b) <$> row k y c
def toSalt (D : Form G V) (k : ℕ) : Common.Layer (Start D) (Asks D) (RunSummary G × Held G) Unit (Redraw.Call.Reply (X := Dig) (S := Dig) (Fn G)) Bool where
  σ := Config (layered D)
  Z := Oracle G
  V := Oracle.Ans G
  ν := Oracle.law G
  first _ := (start' D).via route
  host := salting k
  last y c := (verdict k y c).via route

abbrev Joint (G : Setup) : Oracle G ⊕ Dig → Type := Two (Oracle.Ans G) fun _ => Fn G
def jointLaw (G : Setup) : (z : Oracle G ⊕ Dig) → PMF (Joint G z) := laws (Oracle.law G) fun _ => unif (Fn G)
abbrev High (G : Setup) := Prog (Oracle G ⊕ Dig) (Joint G)
abbrev Written (G : Setup) := ℕ × (Dig → Option (Fn G))
def tuple (Y : Type) [Fintype Y] [Nonempty Y] (n : ℕ) : PMF (Fin n → Y) := unif _
theorem avg_tuple {Y : Type} [Fintype Y] [Nonempty Y] (Φ : Y → ℝ≥0∞) : avg (tuple Y 1) (fun y => Φ (y 0)) = avg (unif Y) Φ :=
  by
  have := Find.mean_unif_equiv (Equiv.funUnique (Fin 1) Y).symm Φ
  first | exact this | exact this.symm | exact (Find.mean_unif_equiv (Equiv.funUnique (Fin 1) Y) fun y : Fin 1 → Y => Φ (y 0))
theorem curry_any {O X W U β : Type} {VO : O → Type} (νO : (z : O) → PMF (VO z)) [Fintype W] [Fintype U] [Nonempty U] (a : Fintype (W → U))
    (b : Nonempty (W → U)) (p : Prog (O ⊕ (_ : X) × W) (Two VO fun _ => U) β) :
    lazy (laws νO fun _ : X => @unif (W → U) a b) (p.via (curried (W := fun _ => W) (U := fun _ _ => U))) (fun _ => none) = lazy (laws νO fun _ => unif U) p fun _ => none := by
  rw [← tools.tables.2.1 O X β VO νO (fun _ => W) (fun _ _ => U) p]
  exact congrArg (fun ν => lazy (laws νO ν) (p.via (curried (W := fun _ => W) (U := fun _ _ => U))) fun _ => none) (funext fun _ => Find.unif_inst ..)
def anyHost {X S : Type} (Y : Type) [Fintype Y] [Nonempty Y] (new : Bool) (m : ℕ) (ε : ℝ) :
    (x : Redraw.Call X S) → ℕ × (X → Option Y) → Prog X (fun _ => Y) (x.Reply Y × ℕ × (X → Option Y))
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (tuple Y z.1.length) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq {X S : Type} (Y : Type) [Fintype Y] [Nonempty Y] (new m ε) : Redraw.game (X := X) (S := S) Y new m ε =
    box (V := fun _ : X => Y) (fun _ => unif Y) (0, fun _ => none) (anyHost Y new m ε) fun _ => True := by
  unfold Redraw.game; congr 1
abbrev boxHost (new : Bool) := anyHost (X := Dig) (S := Dig) (Fn G) new 1 (1 / 2 ^ 512)
abbrev underBox (new : Bool) := Hop.under (Oracle.Ans G) (boxHost (G := G) new)
/-- A point of a dither reads the written cell of its salt, or else the table. -/
def up (w : Dig → Option (Fn G)) : (z : Oracle G) → High G (Oracle.Ans G z)
  | .inr (.dither u rid salt i k) => (fun F => conv u rid salt i k (F (u, rid, i, k))) <$> (w salt).elim (.ask (.inr salt) .ret) pure
  | z => .ask (.inl z) .ret
theorem serve_route (new) (t : Written G) (p : Reading G α) : (p.via route).serve (underBox new) t = (·, t) <$> p.via (up t.2) := by
  have one (z : Oracle G) : (route z).serve (underBox new) t = (·, t) <$> up t.2 z := by
    rcases z with z | x
    · rfl
    cases x with
    | dither u rid salt i k =>
      show second (boxHost new (.ask salt) t) >>= _ = _
      simp only [anyHost, up]; cases t.2 salt <;> rfl
    | _ => rfl
  rw [Common.serve_via, funext fun z => funext fun t' : Written G => show (route z).serve (underBox new) t' = _ from rfl]
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z κ ih =>
    show (route z).serve (underBox new) t >>= _ = _ <$> (up t.2 z >>= _)
    rw [one, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
def jointHost (new : Bool) (k : ℕ) := Law.nest (salting (D := D) k) (underBox new)
theorem joint_move (new k) (x : Threshold.Move (layered D)) (c) (t : Written G) :
    jointHost new k (.inl x) (c, t) = (fun r => (r.1, r.2, t)) <$> ((model D).answer x c).via (up t.2) := by
  simp only [jointHost, Law.nest, salting, serve_route, Functor.map_map]
theorem salt_mass (x : Dig) : (saltLaw.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  rw [saltLaw, PMF.map_comp, PMF.map_apply, tsum_eq_single x fun u h => by simp [Ne.symm h]]
  simp only [Function.comp, List.mem_singleton, eq_self, if_true]
  refine le_of_eq ?_
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [unif, PMF.uniformOfFintype_apply, ← card, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
theorem joint_salt (new k) (s : Shot G) (c : Config (layered D)) (t : Written G) : jointHost new k (.inr s) (c, t) =
    if s.h.no = k ∧ t.1 < 1 then .draw saltLaw fun z => .draw (tuple (Fn G) z.1.length) fun y =>
      .ret (z.2, c, t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .draw (unif Dig) fun u => .ret (u, c, t) := by
  simp only [jointHost, Law.nest, salting]
  by_cases e : s.h.no = k
  · rw [if_pos e]
    show _ <$> (second (boxHost new (.set saltLaw) t) >>= _) = _
    simp only [anyHost, e, true_and, salt_mass, implies_true, and_true]
    split_ifs <;> rfl
  · rw [if_neg e, if_neg fun h => e h.1]; rfl
theorem box_eq (new k) (A : Start D → Prog _ (Asks D) (RunSummary G × Held G)) :
    (Redraw.game (Fn G) new 1 (1 / 2 ^ 512)).chance ((toSalt D k).run A) = (Game.on (jointLaw G)
      ((fun r => (r.1, r.2, ((0, fun _ => none) : Written G))) <$> (start' D).via (up fun _ => none)) (jointHost new k)
      fun y s => (verdict k y s.1).via (up s.2.2)).chance A := by
  rw [game_eq, Hop.box, comp_on]
  refine congrArg (Game.chance · A) ?_
  congr 1
  · show (fun r => (r.1.1, r.1.2, r.2)) <$> ((start' D).via route).serve (underBox new) _ = _
    rw [serve_route, Functor.map_map]
  · funext y (s : Config (layered D) × Written G)
    refine (congrArg (· >>= _) (serve_route new s.2 (verdict k y s.1))).trans ((bind_map_left ..).trans ?_)
    simp only [decide_true, Bool.and_true]; exact bind_pure _

/-! ## No value is set anew -/
theorem curry (p : Reading G Bool) : lazy (jointLaw G) (p.via (up fun _ => none)) (fun _ => none) = lazy (Oracle.law G) p fun _ => none := by
  let W := Dig × Dig × Party G × Fin 64
  let e : Oracle G → Oracle G ⊕ (_ : Dig) × W := fun | .inr (.dither u rid salt i k) => .inr ⟨salt, u, rid, i, k⟩ | z => .inl z
  let m : (z : Oracle G) → Two (Oracle.Ans G) (fun _ : (_ : Dig) × W => Octet) (e z) → Oracle.Ans G z := fun
    | .inr (.dither u rid salt i k) => conv u rid salt i k
    | .inl _ | .inr (.hash _) | .inr (.keyed ..) | .inr (.draw ..) | .inr (.nonce ..) | .inr (.secret ..) | .inr (.seeds ..) | .inr (.streams ..)
    | .inr (.bindKey ..) | .inr (.bindSeed ..) | .inr (.markHash ..) | .inr (.cover ..) => id
  have inj : Injective e := by
    rintro (a | a) (b | b) h
    · cases h; rfl
    · cases b <;> cases h
    · cases a <;> cases h
    · cases a <;> cases b <;> first | (cases h; rfl) | cases h
  rw [← tools.tables.1 _ _ _ _ _ (Oracle.law G) (laws (Oracle.law G) fun _ => unif Octet) e m p inj ?_,
    ← curry_any (X := Dig) (W := W) (U := Octet) (Oracle.law G) (inferInstance : Fintype (Fn G)) (inferInstance : Nonempty (Fn G)), Common.via_via]
  · refine congrArg (fun q => lazy (jointLaw G) (p.via q) fun _ => none) (funext fun z => ?_)
    rcases z with z | x
    · rfl
    · cases x <;> rfl
  · rintro (z | x)
    · exact PMF.map_id _
    cases x <;> exact PMF.map_id _
def plainHost : (x : Threshold.Move (layered D) ⊕ Shot G) → Config (layered D) → Reading G (Asks D x × Config (layered D))
  | .inl x, c => (model D).answer x c
  | .inr _, c => (·, c) <$> sample (unif Dig)
theorem countable_joint : ∀ z, Countable (Joint G z) := by
  rintro (z | z)
  exacts [countable_oracle z, inferInstance]
theorem before (dec) (B : Cheaters D) (n k) :
    chanceOf dec B n (row k) ≤ (Redraw.game (Fn G) false 1 (1 / 2 ^ 512)).chance ((toSalt D k).run (B.opened dec n)) := by
  have := countable_joint (G := G)
  have e : Hop.play (start' D) (model D).answer (verdict k) (B.logged dec n) = Hop.play (start' D) plainHost (verdict k) (B.opened dec n) := by
    unfold Hop.play Cheaters.logged
    refine congrArg _ (funext fun y => congrArg (· >>= _) ?_)
    rw [Common.serve_via]
    refine congrArg (Prog.serve · _ _) (funext fun x => funext fun c => ?_)
    rcases x with x | x
    exacts [bind_pure ((model D).answer x c), rfl]
  rw [chanceOf, adv_eq', chance_on, box_eq]
  refine le_of_eq_of_le (congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) e) ?_
  rw [← curry, via_play, ← chance_on]
  refine Sessions.on_le_budget _ (fun _ => false) 0 (fun _ _ c s => s.1 = c ∧ s.2.2 = fun _ => none) (fun g F F' h => ?_)
    (fun g m x c s F F' r h => ?_) (fun g m a c s r => ?_) _ fun _ => Sessions.calls_none _
  · rw [Sessions.mean_map]; exact avg_le_avg fun a _ => h _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨c', j, w⟩ := s
    obtain ⟨rfl, rfl⟩ : c' = c ∧ w = fun _ => none := r
    rcases x with x | x
    · rw [joint_move, Sessions.mean_map]; exact avg_le_avg fun a _ => h _ _ _ ⟨rfl, rfl⟩
    · have l : avg (fixed g ((plainHost (.inr x) c').via (up fun _ => none))) F = avg (unif Dig) fun u => F (u, c') :=
        (mean_draw g _ _ F).trans (congrArg _ (funext fun _ => mean_ret ..))
      rw [l, joint_salt]
      by_cases a : x.h.no = k ∧ j < 1
      · rw [if_pos a, mean_draw, saltLaw, avg_map]
        refine avg_le_avg fun u _ => ?_
        simp only [Function.comp, mean_draw]
        exact (avg_const (tuple (Fn G) 1) _).symm.trans_le (avg_le_avg fun _ _ => (h u c' (c', j + 1, fun _ => none) ⟨rfl, rfl⟩).trans_eq (mean_ret g _ F').symm)
      · rw [if_neg a, mean_draw]; exact avg_le_avg fun u _ => (h u c' (c', j, fun _ => none) ⟨rfl, rfl⟩).trans_eq (mean_ret g _ F').symm
  · rw [r.1, r.2]

/-! ## The streams at the salt are set anew -/
variable (g : (z : Oracle G ⊕ Dig) → Joint G z)
def tab (w : Dig → Option (Fn G)) : Table G := fun z => Hop.eval g (up w z)
theorem fixed_up (w) (p : Reading G α) : fixed g (p.via (up w)) = fixed (tab g w) p := by
  induction p with
  | ret a => rfl
  | draw q κ ih => exact congrArg q.bind (funext ih)
  | ask z κ ih =>
    have one : fixed g (up w z) = .pure (tab g w z) := by
      rcases z with z | x
      · rfl
      cases x with
      | dither u rid salt i k => simp only [tab, up]; cases w salt <;> rfl
      | _ => rfl
    show fixed g (up w z >>= _) = fixed _ (κ _)
    rw [Hop.fixed_bind, one, PMF.pure_bind, ih]
theorem avg_below {p : PMF α} {F : α → ℝ≥0∞} {c} (h : ∀ a, F a ≤ c) : avg p F ≤ c := (avg_le_avg fun a _ => h a).trans_eq (avg_const ..)
variable {k : ℕ}
abbrev worth (k : ℕ) (p : Prog _ (Asks D) (RunSummary G × Held G)) (s : Config (layered D) × Written G) : ℝ≥0∞ :=
  val (fun x s => fixed g (jointHost true k x s)) (fun y s => fixed g ((verdict k y s.1).via (up s.2.2)) true) p s
theorem after_salt {Φ} {t : Written G} (one : ¬ t.1 < 1) (h : ∀ y c, fixed (tab g t.2) (verdict (D := D) k y c) true ≤ Φ y)
    (p : Prog _ (Asks D) (RunSummary G × Held G)) : ∀ c, worth g k p (c, t) ≤ top Φ p := by
  induction p with
  | ret a => intro c; rw [worth, val_ret, fixed_up]; exact h a c
  | draw q κ ih => intro c; rw [worth, val_draw]; exact avg_le_avg fun b _ => ih b c
  | ask x κ ih =>
    intro c; rw [worth, val_ask]
    rcases x with x | x
    · rw [joint_move, Sessions.mean_map]; exact avg_below fun a => (ih _ _).trans (le_iSup (fun r => top Φ (κ r)) a.1)
    · rw [joint_salt, if_neg fun e => one e.2, mean_draw]
      exact avg_below fun u => (mean_ret ..).trans_le ((ih _ _).trans (le_iSup (fun r => top Φ (κ r)) u))
theorem until_salt {Ψ Φ} (h₀ : ∀ y c, fixed (tab g fun _ => none) (verdict (D := D) k y c) true ≤ Φ y)
    (h : ∀ s u F y c, fixed (tab g (update (fun _ => none) u (some F))) (verdict (D := D) k y c) true ≤ Ψ s u F y)
    (p : Prog _ (Asks D) (RunSummary G × Held G)) : ∀ c, worth g k p (c, 0, fun _ => none) ≤ pre k Ψ Φ p := by
  induction p with
  | ret a => intro c; rw [worth, val_ret, fixed_up]; exact h₀ a c
  | draw q κ ih => intro c; rw [worth, val_draw]; exact avg_le_avg fun b _ => ih b c
  | ask x κ ih =>
    intro c; rw [worth, val_ask]
    rcases x with x | x
    · rw [joint_move, Sessions.mean_map]; exact avg_below fun a => (ih _ _).trans (le_iSup (fun r => pre k Ψ Φ (κ r)) a.1)
    rw [joint_salt, pre]
    by_cases e : x.h.no = k
    · rw [if_pos ⟨e, Nat.zero_lt_one⟩, if_pos e, mean_draw, saltLaw, avg_map]
      refine avg_le_avg fun u _ => ?_
      simp only [Function.comp, mean_draw, if_true]
      have w (y : Fin 1 → Fn G) : Redraw.write (fun _ => none) [u] y = update (fun _ => none) u (some (y 0)) := by unfold Redraw.write Redraw.write; congr!
      simp only [w]
      refine le_of_le_of_eq (avg_le_avg (F' := fun y : Fin 1 → Fn G => top (Ψ x u (y 0)) (κ u)) fun y _ => (mean_ret ..).trans_le
        (after_salt g (t := (1, update (fun _ => none) u (some (y 0)))) (by simp) (h x u (y 0)) (κ u) c)) ?_
      exact avg_tuple fun F => top (Ψ x u F) (κ u)
    · rw [if_neg fun a => e a.1, if_neg e, mean_draw]
      exact avg_below fun u => (mean_ret ..).trans_le ((ih _ _).trans (le_iSup (fun r => pre k Ψ Φ (κ r)) u))
theorem afterwards (walks : Walks) (spread : Spread) (judges : Judges) (hG : G.Ok) (dec) (B : Cheaters D) (n k) :
    (Redraw.game (Fn G) true 1 (1 / 2 ^ 512)).chance ((toSalt D k).run (B.opened dec n)) ≤ rowChance := by
  have := countable_joint (G := G)
  rw [box_eq, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold rowChance; positivity) ?_
  have := Hop.lazy_le (jointLaw G) _ (pure false) (pure false) 0 (.ofReal rowChance) fun g => by
    refine le_trans ?_ le_add_self
    show fixed g (Hop.play ((fun r => (r.1, r.2, ((0, fun _ => none) : Written G))) <$> (start' D).via (up fun _ => none)) (jointHost true k)
      (fun y s => (verdict k y s.1).via (up s.2.2)) (B.opened dec n)) true ≤ _
    rw [Hop.play, Hop.fixed_bind, bind_true, Sessions.mean_map]
    refine avg_below fun z => ?_
    refine (fixed_run g (jointHost true k) (fun y s => (verdict k y s.1).via (up s.2.2)) (B.opened dec n z.1) (z.2, 0, fun _ => none)).trans_le ?_
    refine (until_salt g (fun y c => (judges G V D _ k y c hG).1) (fun s u F y c => (judges G V D _ k y c hG).2 (fun z => g (.inl z)) s u F ?_ ?_) _ _).trans
      (walks G V D dec B n k _ _ (fun s b => spread G _ s hG b) _)
    · intro x a; cases x <;> first | rfl | exact (a rfl).elim
    · intro w rid i j; simp only [tab, up, update_self]; rfl
  simpa [lazy_pure] using this
end MoulinMajority.Sealed.Identify.Row
