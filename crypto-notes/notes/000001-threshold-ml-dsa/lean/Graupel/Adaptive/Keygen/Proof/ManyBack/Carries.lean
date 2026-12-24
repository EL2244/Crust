import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Carries
import Graupel.Adaptive.Keygen.Proof.NetBack.Ties
/-! # In the session of run m of h, the pads may carry the move of the rows and the offset -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Carry
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Graupel.Keygen.Whole (Padded Halves Public)
open Graupel.Keygen.Whole.Mirror (with_left)
open Net (Seat Base World)
open Many (Target)
open NetBack (mid)
open NetBack.Carry (Left Ghost Sane keeps_left keeps_right moves_left step_both)
open Back.Gather (Low low)
open Pads (Edge Cover)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {h : Seat N} {m : ℕ} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)}

/-! ## The two hosts -/
variable (T N D F) in
/-- The layer of the pads of the chosen session. -/
def layer : (x : Focus T N F) → Cover → Prog (Bare T N F ⊕ Edge) (Two (Bare.Ans T N D F) fun _ => Padded) (x.Ans T N D F × Cover)
  | .inl x, k => (Net.Padded.answer T N D F x k).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)
  | .inr x, k => (·, k) <$> call (Sum.inl (Sum.inr x))
variable (loads n h m U P d b o s π) in
abbrev below := under (under (mid U) (owned T N loads D F n h m P d b o s π)) (keeps fun _ : Edge => unif Padded)
variable (loads n h m U P d b o s π) in
def left : (x : Focus T N F) → Left D U → PMF (x.Ans T N D F × Left D U) := under (below loads n h m U P d b o s π) (layer T N D F)
variable (loads n h m P d b o s π) in
/-- The run in the cell, beside the values that the other run moves. -/
def marked : (x : Focus T N F) → Left D U × Ghost → PMF (x.Ans T N D F × Left D U × Ghost)
  | .inr x, u => .pure (side N s (fun _ => Target N h m) u.1.2.2.1.1 u.1.2.2.1.2.2.2.fallen x, u)
  | .inl (.inl (.pass y)), u => if Target N h m y then NetBack.Carry.marked loads n h P d b o s π (.inl (.pass y)) u else .pure ((), u)
  | .inl x, u => NetBack.Carry.marked loads n h P d b o s π x u
theorem marked_on {x : NetBack.Carry.Ask T N F} (a : ∀ y, x ≠ .inl (.pass y)) (u : Left D U × Ghost) :
    marked loads n h m P d b o s π (.inl x) u = NetBack.Carry.marked loads n h P d b o s π x u := by
  rcases x with (x | j | _ | _ | y | j) | z <;> first | rfl | exact (a _ rfl).elim
theorem left_lifted {α : Type} (p : Pads.Under T N D F α) (t) : lawWith (below loads n h m U P d b o s π)
    ((Net.Padded.lifted T N D F p).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)) t =
    lawWith (under (under (mid U) (NetBack.owned T N loads D F n h P d b o s π)) (keeps fun _ : Edge => unif Padded))
      (Net.Padded.lifted T N D F p) t := by
  rw [lawWith_via, Net.Padded.lifted, lawWith_via, lawWith_via]
  refine congrArg (lawWith · p t) (funext₂ ?_)
  rintro ((x | σ) | z) u
  · simp only [lawWith_call, keeps_left]; rfl
  · rfl
  · simp only [lawWith_call, keeps_right]
theorem left_move (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) (u : Left D U) : left loads n h m U P d b o s π (.inl (.inl x)) u =
    (under (mid U) (owned T N loads D F n h m P d b o s π) (.inl x) u.2.2).map fun r => (r.1, u.1, u.2.1, r.2) := by
  have e : Net.Padded.answer T N D F (.inl x) u.1 = (·, u.1) <$> call (Sum.inl x) := by cases x <;> first | rfl | exact (a _ rfl).elim
  rw [left, under, layer, e, via_map, via_call, lawWith_map, lawWith_call, below, keeps_left, PMF.map_comp, PMF.map_comp]; rfl
theorem forgets (x : Focus T N F) (u : Left D U × Ghost) :
    (marked loads n h m P d b o s π x u).map (fun r => (r.1, r.2.1)) = left loads n h m U P d b o s π x u.1 := by
  obtain ⟨⟨c, tb, ⟨w, f, g, k⟩, τ, l⟩, z⟩ := u
  have plain (x : NetBack.Carry.Ask T N F) : (NetBack.Carry.marked loads n h P d b o s π x ((c, tb, (w, f, g, k), τ, l), z)).map (fun r => (r.1, r.2.1)) =
      NetBack.Carry.left loads n h U P d b o s π x (c, tb, (w, f, g, k), τ, l) := (PMF.map_comp ..).trans (PMF.map_id _)
  have engine (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) (e : owned T N loads D F n h m P d b o s π (.inl x) (w, f, g, k) =
      NetBack.owned T N loads D F n h P d b o s π x (w, f, g, k)) : NetBack.Carry.left loads n h U P d b o s π (.inl x) (c, tb, (w, f, g, k), τ, l) =
      left loads n h m U P d b o s π (.inl (.inl x)) (c, tb, (w, f, g, k), τ, l) := by
    rw [NetBack.Carry.left_other _ _ _ _ _ _ _ _ x a, left_move x a, under, PMF.map_comp, e]; rfl
  rcases x with ((x | j | ⟨j, i, r, x⟩ | ⟨e, y⟩ | y | j) | y) | y
  · exact (plain _).trans (congrArg (PMF.map _) (left_lifted _ _).symm)
  · exact (plain _).trans (engine (.start j) nofun rfl)
  · exact (plain _).trans (engine (.reply j i r x) nofun rfl)
  · exact (plain _).trans (engine (.coin e y) nofun rfl)
  · rw [marked]
    split_ifs with q
    · exact (plain _).trans (engine (.pass y) nofun (if_pos q))
    · rw [left_move (.pass y) nofun, under, show owned T N loads D F n h m P d b o s π (.inl (.pass y)) _ = _ from if_neg q]
      simp only [lawWith_pure, PMF.pure_map]
  · exact (plain _).trans (engine (.tape j) nofun rfl)
  · exact (plain _).trans (congrArg (PMF.map _) (left_lifted _ _).symm)
  · rw [marked, left, under, layer, lawWith_map, lawWith_call, below, keeps_left]
    simp only [under, owned, widened, lawWith_pure, PMF.pure_map]
variable (D U) in
abbrev Right := (NetBack.Stage N D × Option (Net.Digest N)) × Tab (Two (fun _ : Edge => Padded) fun _ : Echo × Net.Digest N => Coins (Base N)) × Low U
variable (loads n h m U P d b o s π) in
def right : (x : Focus T N F) → Right D U → PMF (x.Ans T N D F × Right D U) :=
  under (NetBack.Carry.wide U) (answer T N loads D F n P d b o s π (· = h) fun _ => Target N h m)
variable (h o) in
def Linked (z : Ghost) (u : Left D U × Ghost) (v : Right D U) : Prop :=
  NetBack.Carry.Linked h o z u (v.1.1, v.2) ∧ (v.1.1.world.passed → v.1.2.isSome)
attribute [local irreducible] NetBack.begin in
/-- Only the move pass lets a session pass. -/
theorem answer_passed {x : NetBack.Carry.Ask T N F} (a : ∀ y, x ≠ .inl (.pass y)) (u : NetBack.Stage N D) (t) : ∀ r ∈ (lawWith (NetBack.Carry.wide U)
    (NetBack.answer T N loads D F n P d b o s π (· = h) x u) t).support, r.1.2.world.passed = u.world.passed := fun r hr => by
  have later {x} {u : NetBack.Stage N D} {r} (hr : r ∈ (lawWith (NetBack.Carry.wide U) (NetBack.later T N loads D F P d b o x u) t).support) : r.1.2.world = u.world := by
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  rcases x with ((x | z | ⟨i, x, O, u⟩ | i) | j | ⟨j, i, y, x⟩ | ⟨e, y⟩ | y | j) | z
  · exact congrArg _ (later hr)
  · exact congrArg _ (later hr)
  · exact congrArg _ (later hr)
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    dsimp only
    split_ifs
    · rw [later hy, NetBack.Stage.handed]; split_ifs <;> rfl
    · rfl
  · simp only [NetBack.answer] at hr
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; have := NetBack.begin_passed _ (mem_lawWith_sample.1 hy).1; exact this
    · rw [mem_lawWith_pure.1 hr]
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact NetBack.reply_passed _ hy
  · simp only [NetBack.answer] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · rw [mem_lawWith_pure.1 hr]
  · exact (a _ rfl).elim
  · rw [show r = _ from mem_lawWith_pure.1 hr]
  · exact congrArg _ (later hr)

/-! ## One answer -/
theorem moves (x : Focus T N F) {u} (ok : Sane u.1) : ∀ r ∈ (marked loads n h m P d b o s π x u).support,
    ∀ z, NetBack.Carry.Opened (U := U) (D := D) h o z r.2 → o.2.2.2 = 0 → NetBack.Carry.Opened h o z u := fun r hr => by
  rcases x with x | y
  · by_cases a : ∀ y, x ≠ .inl (.pass y)
    · exact (moves_left x ok r (marked_on (m := m) a u ▸ hr)).2
    obtain ⟨y, rfl⟩ : ∃ y, x = .inl (.pass y) := by simpa using a
    rw [marked] at hr
    split_ifs at hr
    · exact (moves_left (.inl (.pass y)) ok r hr).2
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact fun _ e _ => e
  · rw [show r = _ from (PMF.mem_support_pure_iff ..).1 hr]; exact fun _ e _ => e
theorem step (zero : o.2.2.2 = 0) (z : Ghost) (x : Focus T N F) {u v} (opens : NetBack.Carry.Opened h o z u) (e : Linked (D := D) (U := U) h o z u v) :
    Coupled (fun r r' => ¬ NetBack.Carry.Opened h o z r.2 ∨ r.1 = r'.1 ∧ Linked h o z r.2 r'.2) 1 0
      (marked loads n h m P d b o s π x u) (right loads n h m U P d b o s π x v) := by
  obtain ⟨⟨v, a⟩, t⟩ := v
  obtain ⟨e, some⟩ := e
  have lift (x : NetBack.Carry.Ask T N F) (f : x.Ans D × NetBack.Stage N D → Option (Net.Digest N)) (keep : ∀ r ∈ (lawWith (NetBack.Carry.wide U)
      (NetBack.answer T N loads D F n P d b o s π (· = h) x v) t).support, r.1.2.world.passed → (f r.1).isSome) :
      Coupled (fun (r : x.Ans D × _) (r' : x.Ans D × Right D U) => ¬ NetBack.Carry.Opened h o z r.2 ∨ r.1 = r'.1 ∧ Linked h o z r.2 r'.2) 1 0
        (NetBack.Carry.marked loads n h P d b o s π x u) ((lawWith (NetBack.Carry.wide U)
          (NetBack.answer T N loads D F n P d b o s π (· = h) x v) t).map fun r => (r.1.1, (r.1.2, f r.1), r.2)) := fun G G' one le => by
    refine (step_both zero z x opens e G (fun r => if r.2.1.world.passed → (f (r.1, r.2.1)).isSome then G' (r.1, (r.2.1, f (r.1, r.2.1)), r.2.2)
      else 1) one fun r r' c => ?_).trans (add_le_add_left (mul_le_mul_right ?_ _) _)
    · split_ifs with q
      exacts [le _ _ (c.imp_right fun c => ⟨c.1, c.2, q⟩), one _]
    · rw [NetBack.Carry.right, under, mean_map, mean_map]
      exact mean_mono _ fun r hr => (if_pos (keep r hr)).le
  rcases x with x | y
  · by_cases q : ∀ y, x ≠ .inl (.pass y)
    · have shape : answer T N loads D F n P d b o s π (· = h) (fun _ => Target N h m) (.inl x) (v, a) =
          (fun r => (r.1, r.2, a)) <$> NetBack.answer T N loads D F n P d b o s π (· = h) x v := by
        rcases x with (x | j | _ | _ | y | j) | z <;> first | rfl | exact (q _ rfl).elim
      rw [marked_on q, right, under, shape, lawWith_map, PMF.map_comp]
      exact lift x (fun _ => a) fun r hr p => some (answer_passed q v t r hr ▸ p)
    obtain ⟨y, rfl⟩ : ∃ y, x = .inl (.pass y) := by simpa using q
    rw [marked, right, under, answer]
    by_cases g : Target N h m y
    · rw [if_pos g, if_pos ⟨0, g⟩, lawWith_map, PMF.map_comp]
      refine lift (.inl (.pass y)) (fun r => if r.2.world.passed ∧ ¬ v.world.passed then .some y else a) fun r _ p => ?_
      split_ifs with c
      exacts [rfl, some (not_not.1 fun u => c ⟨p, u⟩)]
    · rw [if_neg g, if_neg fun ⟨_, u⟩ => g u, lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, e, some⟩)
  · rw [marked, right, under, answer, lawWith_pure, PMF.pure_map]
    refine Coupled.pure (.inr ⟨?_, e, some⟩)
    obtain ⟨-, -, -, world, -, -, -, -, tie, -⟩ := e
    obtain ⟨y', e', -⟩ := tie.desk
    dsimp only at world e' ⊢
    rw [world, e']
end Graupel.Adaptive.Keygen.ManyBack.Carry
namespace Graupel.Adaptive.Keygen.ManyBack
open Common Carry in
theorem carries : Carries := fun T N loads D E F _ n h U P d b o l room most lt zero start m s π y x X => by
  let u : NetBack.Carry.Left D U := (.start 0, fun _ => none, (NetBack.empty N, fun _ => [], false, Back.Gather.desk D y x), fun _ => none, l)
  have abs := lawWith_abs (h := Carry.marked loads n h m P d b o s π) Prod.fst (h' := Carry.left loads n h m U P d b o s π)
    forgets (X s) (u, 0, 0, 0)
  have := Adaptive.cells _ _ _ _ _ _ (Carry.marked loads n h m P d b o s π) (Carry.right loads n h m U P d b o s π) (.pure (u, 0, 0, 0))
    (.pure ((⟨NetBack.empty N, fun _ => [], .start (Back.carrier N o), 0, 0, Back.Gather.desk D y x, false⟩, none), fun _ => none, l)) (·.2)
    (fun v => (v.1.1.cover.moved, v.1.1.took, v.1.1.move)) (NetBack.Carry.Opened h o) (Carry.Linked h o)
    (fun r => ind (r.2.1.2.2.1.1.passed ∧ ¬ r.2.1.2.2.1.2.2.1) * Back.Gather.inCell h.party U r.1 r.2.1.2.2.1.2.2.2.fallen r.2.1.2.2.2.2.2)
    (fun r => ind (r.2.1.2.isSome ∧ ¬ r.2.1.1.lost) * Back.Gather.inCell h.party U r.1 r.2.1.1.desk.fallen r.2.2.2.2) ?_ ?_ ?_
    (fun z x u v => Carry.step zero z x) (fun _ => mul_le_one' (ind_le_one _) (mul_le_one' (ind_le_one _) (U.le_one ..))) ?_ (X s)
  · rw [PMF.pure_bind, PMF.pure_bind] at this
    rw [mean_lawWith_serve (NetBack.Carry.wide U)]
    refine le_trans (le_of_eq ?_) this
    refine (mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
      ((mean_lawWith_serve ..).trans ?_))))
    exact (congrArg (mean · _) abs.symm).trans (mean_map ..)
  · intro r ne sane
    have e : Keygen.Whole.lead N r.2.1.1.fallen = h.party := by_contra fun q =>
      ne (mul_eq_zero_of_right _ (mul_eq_zero_of_left (ind_neg (sane.1 ▸ q)) _))
    have safe := e ▸ (Plays.lead_mem room most sane.2.2).1
    refine ⟨.done safe e, ?_⟩
    split_ifs
    exacts [⟨.done safe e, rfl⟩, fun _ _ => rfl]
  · intro z x u shut r hr opens
    exact shut fun sane => Carry.moves x sane r hr z opens zero sane
  · refine fun z => Coupled.pure ((Classical.em _).symm.imp_right fun _ => ⟨⟨⟨rfl, start, (Nat.zero_le _).trans_lt lt⟩, fun _ => none,
      congrArg (·, l) Keygen.Whole.Start.merge_none.symm, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        ⟨_, rfl, fun a _ => ?_⟩, fun a _ l => absurd (show 30 ≤ 22 from l) (by decide), fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, nofun⟩, fun _ => rfl⟩, nofun⟩)
    exact ((congrArg (_ + ·) (zero_smul ..)).trans (add_zero _)).symm
  · rintro a u v ⟨⟨-, tb, e, world, -, lost, cell, -, tie, -⟩, some⟩ -
    obtain ⟨y', e', -⟩ := tie.desk
    refine ⟨cell, ?_⟩
    dsimp only at e world lost e' some ⊢
    rw [lost, e, e']
    exact mul_le_mul_left (ind_mono fun q => ⟨some (world ▸ q.1), q.2⟩) _
end Graupel.Adaptive.Keygen.ManyBack
