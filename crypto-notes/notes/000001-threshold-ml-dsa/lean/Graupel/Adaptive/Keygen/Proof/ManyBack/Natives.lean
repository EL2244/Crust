import Graupel.Adaptive.Keygen.Proof.ManyBack.Beside
import Graupel.Adaptive.Keygen.Proof.NetBack.Natives
/-! # Part (b) for many key generations: the engine's simulator gives way to the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Moulin.Engine.End (stringP plantP lawM_string)
open Graupel.Keygen.Whole (Names Padded Halves Public)
open Graupel.Keygen.Program (rules)
open Net (Seat Base World Opens Far string root rivals)
open Net.Exact (far state)
open Many (Target proj mem_proj proj_put_other proj_fresh_other not_target get_put)
open Many.Exact (Stopped farther law_up)
open NetBack (mid lo Long Tails settle begin goes begin_eq empty strings risk playing_safe refuses far_long risk_step mean_risk mean_more
  first_law trapdoors_law string_planted)
open Back.Gather (Low low)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}
  {U : Back.Under T N F} {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Far N h)} {π : Trapdoor (Far N h)}

/-! ## A lost cell stays lost -/
theorem stopped_put {w : World N} (e : Stopped h m w) {j i a x} (q : ¬ (j = h ∧ i = m)) (nonce : j = h → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i) :
    Stopped h m (w.put j i a x) := by
  refine ⟨?_, fun i' a' run => ?_⟩
  · rw [proj_put_other q fun l _ _ => not_target (fun f => q ⟨l, f⟩) (nonce l)]; exact e.1
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact f.2.1 ▸ nonce f.1.symm
    · exact e.2 i' a' run
theorem stopped_settle {w : World N} (e : Stopped h m w) {j i y} (q : ¬ (j = h ∧ i = m))
    (nonce : j = h → ∀ r ∈ List.getLast? y, r.nonces h = .inl i) (p) : ∀ r ∈ (settle w j i y p).support, Stopped h m r.2 := fun r u => by
  obtain ⟨⟨(_ | k) | ⟨v, k⟩, l⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u <;>
    exact stopped_put (w := { w with tape := update w.tape j l }) e q nonce
theorem Stopped.run {w : World N} (e : Stopped h m w) : ∃ a, (w.runs h)[m]? = some a ∧ a.wait = none := by
  rcases v : (w.runs h)[m]? with _ | a
  · have := e.1.2.1; simp [proj, v] at this
  · exact ⟨a, rfl, e.1.2.2.1 (Many.moved h m a) (by simp [proj, v])⟩
theorem stopped_engine {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {w : World N} (e : Stopped h m w) (C toss s y t)
    (u : Seat N → ℕ → World N → Prog Q R _) (u' : Seat N → ℕ → Net.Heard N → Moulin.Engine.Got (Base N) → Net.Run N → World N → Prog Q R _) :
    ∀ r ∈ (lawWith g (Net.engine N n C toss (fun j i w => if j = h ∧ i = m then u j i w else sample ((begin N s j i w).map (·.2)))
      (fun j i r x a w => if j = h ∧ i = m then u' j i r x a w else sample (goes N j i r x a w)) y w) t).support, Stopped h m r.1.2 := fun r hr => by
  obtain ⟨a₀, own, stop⟩ := Stopped.run e
  rcases y with j | ⟨j, i, x, held⟩ <;> simp only [Net.engine] at hr
  · split_ifs at hr with l q
    · obtain ⟨rfl, q⟩ := q; exact absurd (List.getElem?_eq_some_iff.1 own).1 (q ▸ lt_irrefl _)
    · rw [begin_eq] at hr
      refine stopped_settle (w := w.fresh j) ⟨(proj_fresh_other q).symm ▸ e.1, fun i a run => ?_⟩ (y := []) q (fun _ => nofun) _ _ (mem_lawWith_sample.1 hr).1
      simp only [Net.World.fresh] at run
      by_cases f : h = j
      · subst f
        rw [update_self, List.getElem?_append] at run
        split_ifs at run
        · exact e.2 i a run
        · cases List.mem_singleton.1 (List.mem_of_getElem? run); nofun
      · exact e.2 i a (by rwa [update_of_ne f] at run)
    · rw [mem_lawWith_pure.1 hr]; exact e
  rcases run : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [run] at hr
  · rw [mem_lawWith_pure.1 hr]; exact e
  have run := (Option.mem_filter_iff.1 run).1
  rw [Option.elim_some] at hr
  rcases wait : a.wait with _ | v <;> rw [wait] at hr
  · rw [mem_lawWith_pure.1 hr]; exact e
  have q : ¬ (j = h ∧ i = m) := by
    rintro ⟨rfl, rfl⟩
    cases own.symm.trans run
    cases wait.symm.trans stop
  rw [Option.elim_some] at hr
  simp only [if_neg q] at hr
  split_ifs at hr with l
  · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    exact stopped_settle e q (fun f => Net.nonce_last (e.2 i a (f ▸ run)) fun v => f ▸ (l.1 v).1) _ _ (mem_lawWith_sample.1 hr).1
  · rw [mem_lawWith_pure.1 hr]; exact stopped_put (a := ⟨a.dg, none, none⟩) e q fun f => e.2 i a (f ▸ run)
abbrev Outer' (h : Seat N) (U : Back.Under T N F) := Net.Tosses N × Net.Exact.Stat h (Back.Lone × Low U)
theorem farther_cases (x) (t : Outer' h U) : (∃ y, ∃ f : y.Reply → _, farther c h (lo h U P d b o) x t =
    (far c 1 h (lo h U P d b o) y t.2).map fun r => (f r.1, t.1, r.2)) ∨ ∀ r ∈ (farther c h (lo h U P d b o) x t).support, r.2.2 = t.2 := by
  obtain ⟨τ, t⟩ := t
  rcases x with x | z
  · have := law_up (τ' := τ) (lo := lo h U P d b o) (call x : Net.Caller T N F c h _) t
    rw [Many.up, via_call, lawWith_call, lawWith_call] at this
    exact .inl ⟨x, id, this⟩
  · refine .inr fun r u => ?_
    rw [← lawWith_call (farther c h (lo h U P d b o))] at u
    rcases v : τ z with _ | y
    · rw [Many.Exact.private_none v] at u; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; rfl
    · rw [Many.Exact.private_some v] at u; rw [(PMF.mem_support_pure_iff ..).1 u]
theorem farther_mean (φ : Net.Exact.Stat h (Back.Lone × Low U) → ℝ≥0∞)
    (one : ∀ x t, mean (far c 1 h (lo h U P d b o) x t) (fun r => φ r.2) ≤ φ t) (x) (t : Outer' h U) :
    mean (farther c h (lo h U P d b o) x t) (fun r => φ r.2.2) ≤ φ t.2 := by
  rcases farther_cases (c := c) (P := P) (d := d) (b := b) (o := o) x t with ⟨y, f, e⟩ | e
  · rw [e, mean_map]; exact one y t.2
  · exact mean_le _ fun r u => (congrArg φ (e r u)).le
theorem farther_long (x) (t : Outer' h U) (e : Long t.2.1.2) : ∀ r ∈ (farther c h (lo h U P d b o) x t).support, Long r.2.2.1.2 := fun r u => by
  rcases farther_cases (c := c) (P := P) (d := d) (b := b) (o := o) x t with ⟨y, f, v⟩ | v
  · rw [v] at u
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact far_long y t.2 e z hz
  · rw [v r u]; exact e
theorem stays (x : Bare T N F) (u : Left D h U) (e : Lost m u) : ∀ r ∈ (left loads c n m U P d b o s x u).support, Lost m r.2 := fun r hr => by
  obtain ⟨⟨lost, w, k⟩, t⟩ := u
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases e with e | ⟨e, safe⟩ | e
  rotate_right
  · exact .inr (.inr (lawWith_inv (Inv := fun t : Outer' h U => Long t.2.1.2) farther_long _ e y hy))
  · refine .inl ?_
    rcases x with (x | j | ⟨j, i, r, held⟩ | ⟨x, v⟩ | v | j) | x <;> simp only [serving] at hy <;> (try split_ifs at hy) <;>
      first | (obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; first | exact e | exact .inl e) | (rw [mem_lawWith_pure.1 hy]; exact e)
  refine .inr (.inl ?_)
  dsimp only at e safe
  rcases x with (x | j | ⟨j, i, r, held⟩ | ⟨x, v⟩ | v | j) | x <;> simp only [serving] at hy
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨τ, t⟩ := t
    rw [Many.solo', law_up] at h₁
    obtain ⟨y₂, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    refine ⟨e, playing_safe (Net.onward T N F c h) (fun t r u => ?_) x safe t y₂ h₂⟩
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 u
    erw [Net.static, lawWith_call] at hz
    obtain ⟨v, hv, q⟩ := Net.Exact.base_any (c := c) (n := 1) (.move (.corrupt h.party)) t z hz
    dsimp only
    rw [q, refuses _ v hv]; rfl
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨stopped_engine e _ _ _ _ _ _ _ y₁ h₁, safe⟩
  · obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨stopped_engine e _ _ _ _ _ _ _ y₁ h₁, safe⟩
  · split_ifs at hy
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨e, safe⟩
    · rw [mem_lawWith_pure.1 hy]; exact ⟨e, safe⟩
  · rw [if_neg fun q => e.1.2.2.2 _ ((mem_proj q.1).2 (q.2.2 h safe))] at hy
    rw [mem_lawWith_pure.1 hy]; exact ⟨e, safe⟩
  · rw [mem_lawWith_pure.1 hy]; exact ⟨e, safe⟩
  · rw [mem_lawWith_pure.1 hy]; exact ⟨e, safe⟩

/-! ## One string -/
theorem long_le (tails : Tails) {α : Type} (X : Prog (Bare T N F) (Bare.Ans T N D F) α) (u τ z) :
    mean (lawWith (left loads c n m U P d b o s) X (u, τ, state s π ⟨[], [], [], []⟩ z)) (fun r => ind (Long r.2.2.2.1.2)) ≤
      .ofReal (2 ^ (-200 : ℝ)) := by
  have one (x) (t : Net.Exact.Stat h (Back.Lone × Low U)) : mean (far c 1 h (lo h U P d b o) x t) (fun r => risk 1 r.2.1.2) ≤ risk 1 t.1.2 := by
    rw [Net.Exact.far_any, mean_map]; exact risk_step (ρ := rules N N (rivals N h) 0 1) tails x
  have two (x) (u : Left D h U) : mean (left loads c n m U P d b o s x u) (fun r => risk 1 r.2.2.2.1.2) ≤ risk 1 u.2.2.1.2 := by
    rw [left, under, mean_map]
    exact mean_risk _ (fun t : Outer' h U => risk 1 t.2.1.2) (farther_mean (fun t => risk 1 t.1.2) one) _ _
  have three := mean_risk (left loads c n m U P d b o s) (fun u : Left D h U => risk 1 u.2.2.1.2) two X (u, τ, state s π ⟨[], [], [], []⟩ z)
  refine le_trans (mean_mono _ fun r _ => by rw [risk]; exact le_self_add) (three.trans ?_)
  simp [risk, state, NetBack.marks, Long, ind_neg]
theorem string_le (tails : Tails) (hN : N ≤ 128) (X : Prog (Bare T N F) (Bare.Ans T N D F) (Forgery types)) {k : Desk D}
    (none : k.fallen = ∅) (z) (l : Low U) :
    (mean (lawWith (left loads c n m U P d b o s) X ((False, empty N, k), fun _ => .none, state s π ⟨[], [], [], []⟩ ((false, z, ∅), l))) fun r =>
      U.wins (NetBack.ending N D h r.1 (r.2.1.1, r.2.1.2.1, r.2.1.2.2, fun _ => .none)) r.2.2.2.2.2.2.2.2) ≤
    (mean (lawWith (mid U) (X.serve (guessed T N loads D F n h m P d b o (string s) π) (empty N, fun _ => [], (False, k), false, z, ∅))
      (fun _ => .none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 ∨ ¬ r.1.2.1.passed then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) +
      .ofReal (2 ^ (-200 : ℝ)) := by
  have more := mean_more (g := low U) (ν := unif (Coins (Base N))) (guessed T N loads D F n h m P d b o (string s) π)
    (fun u => (u.1.tags.head?.filter fun x => x.1 = h ∧ Target N h m x.2.2 ∧ Opens x.2.1).map fun x => (x.2.1, root x.2.2)) X
    (empty N, fun _ => [], (False, k), false, z, ∅) (fun _ => .none, l) fun r v => let u := r.2.2.2.1
      U.wins (if u.1 ∨ ¬ r.2.1.passed then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1) v.2
  simp only [Option.elim_map] at more
  refine le_trans ?_ (add_le_add (more.trans (mean_lawWith_serve ..)).ge (long_le (loads := loads) (c := c) (n := n) (m := m) (P := P) (d := d)
    (b := b) (o := o) (s := s) (π := π) tails X (False, empty N, k) (fun _ => .none) ((false, z, ∅), l)))
  have blank : proj h m false (empty N) = empty N := by simp only [proj, empty]; congr; funext j; simp
  have seen : Many.seen h m (fun _ => .none) = fun _ => .none := funext fun _ => ite_self _
  have run := Keygen.Whole.Mirror.run (stays (loads := loads) (c := c) (n := n) (m := m) (P := P) (d := d) (b := b) (o := o) (s := s))
    (step (π := π) hN) X (s := ((False, empty N, k), fun _ => .none, state s π ⟨[], [], [], []⟩ ((false, z, ∅), l)))
    (t := ((empty N, fun _ => [], (False, k), false, z, ∅), fun _ => .none, l))
    ⟨_, rfl, ⟨by
        erw [blank, seen]
        exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩,
      rfl, fun _ _ _ => rfl, fun _ => rfl, nofun, fun _ _ => rfl, rfl, rfl⟩, ⟨nofun, rfl, nofun⟩, rfl, rfl, rfl,
      fun u => notMem_empty _ (none ▸ u :), fun _ => rfl⟩
  refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add ..).trans_le (add_le_add_left ((run (fun r => ind (¬ Long r.2.2.2.1.2) *
    U.wins (NetBack.ending N D h r.1 (r.2.1.1, r.2.1.2.1, r.2.1.2.2, fun _ => .none)) r.2.2.2.2.2.2.2.2) _
      (fun _ => mul_le_one' (ind_le_one _) (U.le_one ..)) ?_).trans_eq ((add_zero _).trans (one_mul _))) _))
  · by_cases q : Long r.2.2.2.1.2
    · exact le_add_left ((U.le_one ..).trans_eq (ind_pos q).symm)
    · rw [ind_pos q, one_mul]; exact le_self_add
  rintro ⟨f, ⟨lost, w', k⟩, τ', t⟩ ⟨f', ⟨w, g, ⟨lost', k'⟩, z⟩, τ, l⟩ ((e | ⟨e, -⟩ | e) | ⟨e, W, e₀, near, -, -, e₁, e₂, -⟩)
  · exact (congrArg (_ * U.wins · _) (if_pos (.inl e))).trans_le ((congrArg _ (U.spoilt ..)).trans_le (by simp))
  · exact (congrArg (_ * U.wins · _) (if_pos (.inr (by rw [show w'.passed = false from e.1.1]; nofun)))).trans_le
      ((congrArg _ (U.spoilt ..)).trans_le (by simp))
  · exact (mul_eq_zero_of_left (ind_neg (not_not.2 e)) _).le.trans zero_le
  · dsimp only at e e₀ e₁ e₂ near ⊢
    subst e e₀ lost' k'
    refine (mul_le_of_le_one_left' (ind_le_one _)).trans (le_of_eq ?_)
    unfold NetBack.ending
    simp only [near.passed.2]
    rfl
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.trapdoor stringP plantP in
theorem natives_of (tails : Tails) : Natives := fun T N loads D E F c n h U P d b o l _ most _ _ _ m X k z none => by
  refine ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans
    ((mean_lawWith_serve ..).trans (mean_lawWith_seq ..)))))).trans_le ?_
  refine (congrArg (mean · _) (first_law (X := Net.Exact.face c h) (Net.Exact.below c h (lo h U P d b o)) (fun s π => (((), s.withTrapdoor π),
    (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : Moulin.Engine.World _))) (fun _ => .none, [], (false, z, ∅), l))).trans_le ?_
  rw [strings, lawM_string, ← Net.string_law (rivals N h) ∅, trapdoors_law (h := h)]
  refine ((mean_map ..).trans ((mean_bind ..).trans (congrArg _ (funext fun s => (mean_bind ..).trans
    (congrArg _ (funext fun π => mean_pure ..)))))).trans_le ?_
  simp only [mean_map, mean_bind, ← mean_add_const]
  refine mean_mono _ fun s _ => mean_mono _ fun π _ => ?_
  rw [← string_planted most, mean_add_const]
  refine le_trans (le_of_eq ?_) (string_le (c := c) (n := n) (m := m) (s := s.withTrapdoor π) (π := π) tails most (X (string (s.withTrapdoor π))) none z l)
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_seq ..).trans ((mean_lawWith_map ..).trans
    ((mean_lawWith_serve ..).trans ((mean_lawWith_serve ..).trans ?_)))))
  exact congrArg _ (funext fun r => (mean_pure ..).trans (mean_pure ..))
end Graupel.Adaptive.Keygen.ManyBack
