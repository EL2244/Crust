import Glaze.Game.Quantum.Proof.Pool.PartedSteps
/-! # Points under seeds: the late box is the world of level 6 -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

variable {ν : (z : Z) → PMF (V z)} {a a' : Box V Γ m} {t : Tab (Ground (Γ := Γ) V)} {e : ℝ≥0∞} {top n c : ℕ} {w w' : Scene Γ} {b b' b₁ : Bureau Γ}
  {s : Bureau Γ × ℕ} {k : Bool} {id : B32} {i : Party Γ.ρ} {p : Sheet Γ} {P : Set (Party Γ.ρ)}
/-- More values are written under seeds. -/
structure Grew (b b' : Bureau Γ) : Prop where
  same : b' = { b with written := b'.written }
  keep : ∀ z, b.written z ≠ none → b'.written z = b.written z
  root : ∀ z, seedOf z = none → b'.written z = b.written z
theorem sim_fill (x : α) (zs : List (Ora₂ Γ)) (h : Tabs c b.written b.seeds a t)
    (new : ∀ z ∈ zs, b.written z ≠ none ∨ ∃ (y : Leg Γ) (n : Dig), z = y.point n ∧ n ∈ b.seeds ∧ t (two z) = none) : (hosts ν m).Sim
    (fun e' r r' => r.1 = x ∧ r'.2 = t ∧ e' = e ∧ Grew b r'.1 ∧ Tabs c r'.1.written b.seeds r.2 t ∧ ∀ z ∈ zs, r'.1.written z ≠ none) e
    (pure x : On Γ _ _) a (b.fill 6 zs) t := by
  rw [Bureau.fill, if_pos le_rfl]
  induction zs generalizing a b with
  | nil => exact .pure ⟨rfl, rfl, rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, h, nofun⟩
  | cons z zs ih =>
    rw [List.foldlM_cons]
    split_ifs with u
    · obtain ⟨y, n, rfl, m, v⟩ := (new z List.mem_cons_self).resolve_left fun d => d u
      obtain ⟨j, m⟩ := (h.seeds n).1 m
      have o : a.2.2 (.own j y) = none := by simpa only [u, v, Option.or_none, Option.map_eq_none_iff] using h.own j n y m
      rw [← y.law_val n]
      refine .both (μ := y.law) (s := fun v => (a.1, a.2.1, filed a.2.2 (.own j y) v)) (.early fun G g => g a.1 a.2.1 a.2.2 (.own j y) o)
        (.through (.draw _ _)) fun v _ => ?_
      have keep (z) (d : b.written z ≠ none) : update b.written (y.point n) (some (y.val n v)) z = b.written z := update_of_ne (by rintro rfl; exact d u) ..
      refine (ih (b := { b with toLists := b.write _ (y.val n v) }) (h.filled m v) fun z d => (new z (List.mem_cons_of_mem _ d)).imp_left
        fun d' u => d' ((keep z d').symm.trans u)).mono fun _ _ _ ⟨r₁, r₂, r₃, g, r₅, r₆⟩ => ⟨r₁, r₂, r₃, ⟨g.same, fun z d => ?_, fun z d => ?_⟩, r₅, fun z d => ?_⟩
      · exact (g.keep z fun u => d ((keep z d).symm.trans u)).trans (keep z d)
      · exact (g.root z d).trans (update_of_ne (show z ≠ y.point n by rintro rfl; exact nomatch (y.seed n).symm.trans d) _ b.written)
      · rcases List.mem_cons.1 d with rfl | d
        · have : update b.written (y.point n) (some (y.val n v)) (y.point n) ≠ none := by simp
          exact fun u => this ((g.keep _ this).symm.trans u)
        · exact r₆ z d
    · refine (ih h fun z d => new z (List.mem_cons_of_mem _ d)).mono fun _ _ _ ⟨r₁, r₂, r₃, g, r₅, r₆⟩ => ⟨r₁, r₂, r₃, g, r₅, fun y d => ?_⟩
      rcases List.mem_cons.1 d with rfl | d
      exacts [(g.keep _ u).symm ▸ u, r₆ y d]
theorem Done.keep {L L' : Lists Γ} {z} (d : Done L k p z) (u : ∀ y, L.written y ≠ none → L'.written y = L.written y) : Done L' k p z :=
  let ⟨v, x, y⟩ := d
  ⟨v, (u _ (by simp [x])).trans x, fun g m => (u g (y g m)).symm ▸ y g m⟩
/-- While seeds are drawn after a secret has opened in the state b₁. The parties of P are done. -/
structure Loop (n : ℕ) (w : Scene Γ) (k : Bool) (id : B32) (b₁ : Bureau Γ) (t : Tab (Ground (Γ := Γ) V)) (P : Set (Party Γ.ρ)) (e : ℝ≥0∞)
    (r : (Bureau Γ × ℕ) × Box V Γ m) (r' : Bureau Γ × Tab (Ground (Γ := Γ) V)) : Prop where
  still : r'.2 = t
  same : r.1.1 = strip r'.1
  lists : r'.1 = { b₁ with written := r'.1.written, seeds := r'.1.seeds }
  tabs : Tabs r.1.2 r'.1.written r'.1.seeds r.2 t
  keep : ∀ z, b₁.written z ≠ none → r'.1.written z = b₁.written z
  fresh : ∀ (z : {z : Ora₂ Γ // z.Ans = Dig}) v, seedOf z.1 = none → b₁.written z.1 = none → r'.1.written z.1 = some v →
    cast z.2 v ∈ r'.1.seeds ∧ ∀ x : Leg Γ, t (two (x.point (cast z.2 v))) = none
  owned : Owned w r'.1.toLists
  count : r.1.2 ≤ (roots r'.1.toLists).encard
  done : ∀ i ∈ P, ∀ p z, w.sheet k id i = some p → target b₁.toLists k id p = some z → Done r'.1.toLists k p z
  pays : n / 2 ^ 248 + rest m r.1.2 ≤ e
theorem Loop.target (l : Loop n w k id b₁ t P e (s, a) (b, t)) (k' id' p) : target b.toLists k' id' p = target b₁.toLists k' id' p := by
  have := l.lists; dsimp only at this; rw [this]; rfl
theorem Loop.grew (l : Loop n w k id b₁ t P e (s, a) (b, t)) (g : Grew b b') (h : Tabs s.2 b'.written b.seeds a' t) : Loop n w k id b₁ t P e (s, a') (b', t) := by
  obtain ⟨W, rfl⟩ : ∃ W, b' = { b with written := W } := ⟨_, g.same⟩
  have r : roots ({ b with written := W } : Bureau Γ).toLists = roots b.toLists := Set.ext fun z => and_congr_right fun u => by rw [g.root z u]
  refine ⟨rfl, l.same.trans ?_, ?_, h, fun z u => (g.keep z ((l.keep z u).symm ▸ u)).trans (l.keep z u), fun z v u d x => l.fresh z v u d ((g.root _ u).symm.trans x),
    fun z u => l.owned z (r ▸ u), r ▸ l.count, fun i u p z d x => (l.done i u p z d x).keep g.keep, l.pays⟩
  · simp only [strip]; congr 2; funext z; split_ifs with u; exacts [(g.root z u).symm, rfl]
  · have := l.lists; dsimp only at this ⊢; rw [this]
theorem under_leg (p : Sheet Γ) (k n) : ∀ z ∈ p.under k n, ∃ y : Leg Γ, z = y.point n := by
  cases k <;> simp only [Sheet.under, List.mem_cons, List.mem_flatMap, List.mem_map]
  · rintro z (rfl | ⟨l, -, j, -, rfl⟩); exacts [⟨.link, rfl⟩, ⟨.tossOut l j, rfl⟩]
  · rintro z ⟨j, -, rfl⟩; exact ⟨.weights j, rfl⟩
theorem views_leg (p : Sheet Γ) (k n) : ∀ z ∈ p.views k n, ∃ y : Leg Γ, z = y.point n := by
  cases k <;> simp only [Sheet.views, List.mem_singleton, List.not_mem_nil, false_imp_iff, implies_true]
  rintro z rfl; exact ⟨.view _ _, rfl⟩
variable {a : Box V Γ (2 * Qr)}
theorem Loop.draw (f : w.Fine Qr) (l : Loop n w k id b₁ t P e (s, a) (b, t)) {z} (sheet : w.sheet k id i = some p) (at' : Seeds.target b₁.toLists k id p = some z) :
    (hosts ν (2 * Qr)).Sim (fun e r r' => Loop n w k id b₁ t P e r r' ∧ r'.1.written z.1 ≠ none) e (drawn z s) a (b.draw 6 z (p.under k)) t := by
  obtain ⟨s, c⟩ := s
  obtain rfl : s = strip b := l.same
  have root := seedOf_target at'
  simp only [drawn, Bureau.draw, show 5 ≤ 6 by norm_num, true_and, show (strip b).written z.1 = b.written z.1 from if_pos root, le_refl, if_true]
  split_ifs with u
  swap; · exact .pure ⟨l, u⟩
  have off (y) (d : y ≠ z.1) (v) : update b.written z.1 (some v) y = b.written y := update_of_ne d ..
  have more (v) (S) : roots ({ b.write z.1 v with seeds := S } : Lists Γ) = insert z.1 (roots b.toLists) := Set.ext fun y => by
    by_cases d : y = z.1
    · subst d; simp [roots, Lists.write, root]
    · simp [roots, Lists.write, d]
  have owned (v) (S) : Owned w ({ b.write z.1 v with seeds := S } : Lists Γ) := fun y d => by
    rcases more v S ▸ d with rfl | d
    exacts [⟨k, id, i, p, z, sheet, (l.target ..).trans at', rfl⟩, l.owned y d]
  have count (v) (S) : ((c + 1 : ℕ) : ℕ∞) ≤ (roots ({ b.write z.1 v with seeds := S } : Lists Γ)).encard := by
    rw [more, Set.encard_insert_of_notMem fun d => d.2 u]; push_cast; exact add_le_add l.count le_rfl
  have lt : c < 2 * Qr := by exact_mod_cast (count (cast z.2.symm 0) ∅).trans ((owned _ _).few f)
  rw [pick, dif_pos lt]
  refine .unless (· ∈ b.seeds) (left_call (x := .inl (.show ⟨c, lt⟩)) (r := _root_.id) (host_show (l.tabs.later ⟨c, lt⟩ le_rfl).2) _) (.draw _ _)
    (e' := n / 2 ^ 248 + rest (2 * Qr) (c + 1)) (fun v _ d => ?_) ((mean_unif_set _ c l.tabs.few).trans_eq (by rw [card_Dig]))
    (by rw [add_assoc, rest_step lt]; exact l.pays)
  have tabs := (l.tabs.named lt d).congr (W' := update b.written z.1 (some (cast z.2.symm v))) fun x n => off _ (fun d => by rw [← d, x.seed] at root; cases root) _
  have next : Loop n w k id b₁ t P (n / 2 ^ 248 + rest (2 * Qr) (c + 1))
      (({ strip b with toLists := (strip b).write z.1 (cast z.2.symm v), bad := (strip b).bad ∨ v ∈ (strip b).seeds }, c + 1), a.1, a.2.1 ++ [(⟨c, lt⟩, v)], a.2.2)
      ({ b with toLists := { b.write z.1 (cast z.2.symm v) with seeds := insert v b.seeds }, bad := b.bad ∨ v ∈ b.seeds }, t) := by
    have keep (y) (d : b.written y ≠ none) := off y (by rintro rfl; exact d u) (cast z.2.symm v)
    refine ⟨rfl, ?_, ?_, tabs, fun y d => (keep y ((l.keep y d).symm ▸ d)).trans (l.keep y d), fun y x r o g => ?_, owned _ _, count _ _,
      fun i u p z d x => (l.done i u p z d x).keep keep, le_rfl⟩
    · simp only [strip, Lists.write, d, Set.mem_empty_iff_false]
      congr 2; funext y
      by_cases g : y = z.1
      · subst g; simp only [update_self, root, if_true]
      · simp only [update_of_ne g]
    · have := l.lists; dsimp only at this ⊢
      simp only [d, or_false, Lists.write]; rw [this]
    · by_cases o' : y.1 = z.1
      · obtain rfl := Subtype.ext o'
        obtain rfl : cast y.2.symm v = x := Option.some.inj ((update_self y.1 _ b.written).symm.trans g)
        rw [show cast y.2 (cast y.2.symm v) = v by simp]
        exact ⟨.inl rfl, fun x => (l.tabs.free x v d).2.1⟩
      · exact (l.fresh y x r o ((off _ o' _).symm.trans g)).imp_left .inr
  refine (sim_fill _ _ tabs fun y g => .inr ?_).mono ?_
  · obtain ⟨x, rfl⟩ := under_leg p k v y g
    exact ⟨x, v, rfl, .inl rfl, (l.tabs.free x v d).2.1⟩
  · rintro _ ⟨_, a'⟩ ⟨b', _⟩ ⟨rfl, rfl, rfl, g, h, -⟩
    exact ⟨next.grew g h, (g.root _ root).symm ▸ by simp [Lists.write]⟩
theorem Loop.step (f : w.Fine Qr) (l : Loop n w k id b₁ t P e (s, a) (b, t))
    (old : ∀ p z, w.sheet k id i = some p → Seeds.target b₁.toLists k id p = some z → Done b₁.toLists k p z ∨ b₁.written z.1 = none) :
    (hosts ν (2 * Qr)).Sim (Loop n w k id b₁ t (insert i P)) e ((ready s.1.toLists k w id i).elim (pure s) fun y => drawn y.2 s) a
      ((ready b.toLists k w id i).elim (pure b) fun y => do
        let s ← b.draw 6 y.2 (y.1.under k); s.fill 6 (y.1.views k (cast y.2.2 <$> s.written y.2.1 |>.getD 0))) t := by
  have r' : ready b.toLists k w id i = ready b₁.toLists k w id i := by simp only [ready, l.target]
  have r : ready s.1.toLists k w id i = ready b.toLists k w id i := by have := l.same; dsimp only at this; rw [this]; rfl
  rw [r, r']
  rcases u : ready b₁.toLists k w id i with _ | ⟨p, z⟩
  · refine .pure { l with done := fun j m p z d x => m.elim (fun m => ?_) fun m => l.done j m p z d x }
    subst m; rw [ready_some.2 ⟨d, x⟩] at u; cases u
  obtain ⟨sheet, at'⟩ := ready_some.1 u
  rw [Option.elim_some, Option.elim_some, ← bind_pure (drawn z s)]
  refine (l.draw f sheet at').bind fun e s a b t' ⟨l, d⟩ => ?_
  obtain rfl : t' = t := l.still
  obtain ⟨v, d⟩ := Option.ne_none_iff_exists'.1 d
  simp only [show b.written z.1 = some v from d, Option.map_eq_map, Option.map_some, Option.getD_some]
  refine (sim_fill _ _ l.tabs fun y g => ?_).mono ?_
  · rcases old p z sheet at' with o | o
    · obtain ⟨v', x, o⟩ := o.keep l.keep
      obtain rfl : v' = v := Option.some.inj (x.symm.trans d)
      exact .inl (o y g)
    · obtain ⟨x, rfl⟩ := views_leg p k _ y g
      have := l.fresh z v (seedOf_target at') o d
      exact .inr ⟨x, _, rfl, this.1, this.2 x⟩
  · rintro _ ⟨_, a'⟩ ⟨b', _⟩ ⟨rfl, rfl, rfl, g, h, all⟩
    have l' := l.grew g h
    refine { l' with done := fun j m p' z' o x => m.elim (fun m => ?_) fun m => l'.done j m p' z' o x }
    subst m
    obtain rfl := Option.some.inj (o.symm.trans sheet)
    obtain rfl := Option.some.inj (x.symm.trans at')
    exact ⟨v, (g.root _ (seedOf_target at')).trans d, all⟩
theorem settled_eq (k w id) (s : Bureau Γ × ℕ) : settled (V := V) (m := m) k w id s = (List.finRange Γ.ρ.N).foldlM (fun s i =>
    (ready s.1.toLists k w id i).elim (pure s) fun y => drawn y.2 s) s := by
  refine congrArg (List.foldlM · s _) (funext fun s => funext fun i => ?_)
  simp only [ready, target]
  cases w.sheet k id i with
  | none => rfl
  | some p => dsimp only [bind, Option.bind]; cases s.1.secrets (kind k) id p.set (p.cms k) <;> rfl
theorem Loop.settle (f : w.Fine Qr) (l : Loop n w k id b₁ t ∅ e (s, a) (b, t))
    (old : ∀ i p z, w.sheet k id i = some p → Seeds.target b₁.toLists k id p = some z → Done b₁.toLists k p z ∨ b₁.written z.1 = none) :
    (hosts ν (2 * Qr)).Sim (Loop n w k id b₁ t Set.univ) e (settled k w id s) a (settle 6 k w id b) t := by
  rw [settled_eq, settle_eq]
  have all (L : List (Party Γ.ρ)) {P e s a b} (l : Loop n w k id b₁ t P e (s, a) (b, t)) : (hosts ν (2 * Qr)).Sim (Loop n w k id b₁ t (P ∪ {i | i ∈ L})) e
      (L.foldlM (fun s i => (ready s.1.toLists k w id i).elim (pure s) fun y => drawn y.2 s) s) a (L.foldlM (fun b i => (ready b.toLists k w id i).elim (pure b) fun y => do
        let s ← b.draw 6 y.2 (y.1.under k); s.fill 6 (y.1.views k (cast y.2.2 <$> s.written y.2.1 |>.getD 0))) b) t := by
    induction L generalizing P e s a b with
    | nil => exact .pure ((show P ∪ {i | i ∈ []} = P by simp).symm ▸ l)
    | cons i L ih =>
      refine (l.step f (old i)).bind fun e s a b t' l => ?_
      obtain rfl : t' = t := l.still
      exact (show insert i P ∪ {j | j ∈ L} = P ∪ {j | j ∈ i :: L} by ext; simp; tauto) ▸ ih l
  exact (show ∅ ∪ {i | i ∈ List.finRange Γ.ρ.N} = Set.univ by ext; simp) ▸ all (List.finRange _) l
/-- A secret opens, and the seeds of the lists that it completes are drawn. -/
theorem Step.opening (o : w.Opens Qr w' k id i p) (j : Step top e (n + 1) w (s, a) (b, t)) (held : ∀ k', ∀ l ∈ p.set, Held b.toLists (kind k', id, l) (p.cms k' l)) :
    (hosts ν (2 * Qr)).Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Step top e n w' (r.1.2, r.2) (r'.1.2, r'.2)) e
      ((named C (2 * Qr)).opening k w' id i s) a ((desk C 6).opening k w' id i b) t := by
  refine (j.show o.fresh le_rfl).bind ?_
  rintro e _ _ _ _ ⟨x, ⟨⟩, ⟨⟩, pays⟩
  refine .map ((Loop.settle o.after (b₁ := showing 6 b (kind k, id, i) x) (b := showing 6 b (kind k, id, i) x)
    (s := (strip (showing 6 b (kind k, id, i) x), s.2)) (t := t) (n := n) ⟨rfl, rfl, rfl, j.tabs, fun _ _ => rfl, fun _ _ _ u v => (nomatch u.symm.trans v),
    j.sound.owned_opened o x, j.sound.count, fun _ u => u.elim, pays⟩ fun i' p' z u v => (j.sound.opened o u v).imp_right (·.2)).mono ?_)
  rintro e ⟨s', a'⟩ ⟨b', t'⟩ l
  obtain rfl : t' = t := l.still
  have u := j.sound.knows.opening (level := 6) o held x
  have same := l.lists
  dsimp only at same
  refine ⟨rfl, l.same, l.tabs, ⟨?_, ?_, fun k' id' i' p' z d v => ?_, l.owned, l.count, ?_⟩, l.pays⟩
  · rw [same]; exact ⟨u.made, u.salts, u.opened, u.held⟩
  · rw [same]; exact j.sound.found
  · rw [l.target] at v
    rcases j.sound.opened o d v with g | ⟨⟨⟩, -⟩
    exacts [g.keep l.keep, l.done i' trivial p' z d v]
  · rw [same]; exact (j.sound.down (Nat.le_succ n)).listed
theorem Step.down (j : Step top e n w (s, a) (b, t)) {n'} (l : n' ≤ n) : Step top e n' w (s, a) (b, t) :=
  ⟨j.same, j.tabs, j.sound.down l, le_trans (by gcongr) j.pays⟩
theorem match_late (hN : Γ.ρ.N ≤ 20) (small : top ≤ 2 ^ 264) : Match Qr (hosts ν (2 * Qr)) (named C (2 * Qr)) (desk C 6) (Step top) where
  down _ _ _ _ _ _ j l := j.down l
  read z _ _ _ s _ _ _ j := by
    obtain ⟨s, c⟩ := s
    obtain rfl : s = strip _ := j.same
    exact j.twins (twins_read j.tabs z)
  hash _ _ _ _ _ _ _ _ j := j.twins (j.tabs.ground trivial nofun)
  session z _ _ _ _ _ _ _ j := j.twins (twins_session j.tabs z)
  own _ _ _ _ _ _ _ _ j := j.twins (j.tabs.ground trivial nofun)
  serve x _ _ _ _ _ _ _ ok j := j.serve small x ok
  accept id i p e n w w' s a b t o j := by
    refine ((j.down (n' := n + 1 + 20 + 20) (by omega)).hold hN _ _ _ _).bind ?_
    rintro e s a _ t ⟨j, f, u, rfl⟩
    refine (j.hold hN _ _ _ _).bind ?_
    rintro e s a _ t ⟨j, f', u', rfl⟩
    exact j.opening o (held_accept u u')
  opening _ _ _ _ _ _ _ _ _ _ _ o j := (j.down (by omega)).opening o (j.sound.knows.late o)
  hold _ _ _ _ n _ _ _ _ _ j := ((j.down (n' := n + 20) (by omega)).hold hN _ _ _ _).mono fun _ _ _ u => u.1
theorem late_le {ν : (z : Z) → PMF (V z)} {𝒜 : Quantal (scheme₂ Γ) V} {q d h M : ℕ} (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) (small : 2 ^ 10 * M ≤ 2 ^ 264)
    {u : Setup Γ} (lone : Lone C u.2.2) :
    (named C (2 * Qr)).odds C Qa Qs Qr (opens C 5 u, 0) verdict u 𝒜 (boxed (laws ν) (cells Γ (2 * Qr)) late) (fun _ => none, [], fun _ => none) ≤
      (desk C 6).odds C Qa Qs Qr (opens C 6 u) clean u 𝒜 (ro (laws ν)) (fun _ => none) + ((2 ^ 10 * M : ℕ) / 2 ^ 248 + (2 * Qr ^ 2 : ℕ) / 2 ^ 512) := by
  refine (match_late (ν := ν) (Hybrid.Count.rows_le row).1 small).le row cnt (fun r _ _ _ s _ _ _ j v => ?_) ⟨?_, tabs_start, sound_start .., ?_⟩ u
  · obtain ⟨s, c⟩ := s
    obtain rfl : s = strip _ := j.same
    exact v
  · simp only [opens, strip, lone, not_true, and_false, ite_self]
  · refine add_le_add le_rfl (ENNReal.div_le_div_right ?_ _)
    have := sum_range_id_mul_two (2 * Qr)
    rw [← range_eq_Ico]
    have : (2 * Qr) * (2 * Qr - 1) ≤ 2 * Qr ^ 2 * 2 := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_eq (by ring)
    exact_mod_cast (by omega : ∑ i ∈ range (2 * Qr), i ≤ 2 * Qr ^ 2)

end Glaze.Game.Quantum.Pool.Seeds.Apart
