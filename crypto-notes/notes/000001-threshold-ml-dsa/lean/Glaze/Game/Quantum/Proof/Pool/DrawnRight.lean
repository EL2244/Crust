import Glaze.Game.Quantum.Proof.Pool.DrawnLeft
/-! # Seeds are drawn: the box that writes new values is level five -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Redrawn
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (PadOp Rest Paid)
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qr : ℕ}

/-! ## New values at a list of points -/
def writes (W : Spot Γ → Option Dig) (l : List (Spot Γ)) : PMF (Spot Γ → Option Dig) := (Common.unif (Fin l.length → Dig)).map (Redraw.write W l)
theorem writes_nil (W : Spot Γ → Option Dig) : writes W [] = .pure W := PMF.map_const ..
theorem writes_cons (W : Spot Γ → Option Dig) (z l) : writes W (z :: l) = (Common.unif Dig).bind fun a => writes (put (R := fun _ => Dig) W z a) l := by
  simp only [writes, List.length_cons, unif_pi]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun a => (PMF.map_bind ..).trans (congrArg _ (funext fun v => PMF.pure_map ..))))
theorem write_ne (l : List (Spot Γ)) (W y z) : Redraw.write (Y := Dig) W l y z ≠ none ↔ W z ≠ none ∨ z ∈ l := by
  induction l generalizing W with
  | nil => simp [Redraw.write]
  | cons x l ih =>
    refine (ih (put (R := fun _ => Dig) W x (y 0)) _).trans ?_
    by_cases c : z = x
    · subst c; simp [put_self]
    · simp [put_ne _ _ c, c]
theorem mem_fresh {A : Set (Spot Γ)} {l z} : z ∈ fresh A l ↔ z ∈ l ∧ z ∉ A := by
  induction l generalizing A with
  | nil => simp [fresh]
  | cons x l ih =>
    rw [fresh]
    by_cases d : z = x
    · subst d; split_ifs with c <;> simp [ih, c]
    · split_ifs with c <;> simp [ih, d]
theorem seedy_point (p : Sheet Γ) (k id x) : Seedy (p.point k id x) := by cases k; exacts [.inl ⟨_, _, _, rfl⟩, .inr ⟨_, _, _, rfl⟩]
theorem spread_seedy {z : Spot Γ} (h : Seedy z) (W) : spread W z.1 = (W z).map (cast z.2.symm) := by
  rcases h with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ <;> exact Option.map_id'.symm
theorem spread_put {z : Spot Γ} (h : Seedy z) (W v) : update (spread W) z.1 (some (cast z.2.symm v)) = spread (put (R := fun _ => Dig) W z v) := by
  funext y
  by_cases c : y = z.1
  · subst c; rw [update_self, spread_seedy h, put_self]; rfl
  · rw [update_of_ne c]
    cases y <;> first | rfl | exact (put_ne (R := fun _ => Dig) W v fun e => c (congrArg Subtype.val e)).symm
variable {b : Bureau Γ}
theorem draw_dress (h : Bare b) {z : Spot Γ} (s : Seedy z) (W under) : (dress W b).draw (V := V) 5 z under =
    if W z ≠ none then pure (dress W b) else .draw (Common.unif Dig) fun v => pure (dress (put (R := fun _ => Dig) W z v) b) := by
  have e : (dress W b).written z.1 = none ↔ W z = none := by simp only [dress, spread_seedy s, Option.map_eq_none_iff]
  simp only [Bureau.draw, e, le_refl, true_and, Bureau.fill, Nat.reduceLeDiff, if_false, ne_eq, ite_not]
  split_ifs
  · refine congrArg (Prog.draw _) (funext fun v => ?_)
    simp only [dress, Lists.write, h.2, Set.mem_empty_iff_false, or_false, ← spread_put s]; rfl
  · rfl
theorem law_settle (h : Bare b) (W k w id) {τ : Type} (g : (x : Call _ _ _) → τ → PMF (x.Reply Dig (Ground V) × τ)) (u F) :
    Common.mean (lawWith g (settle 5 k w id (dress W b)) u) F =
      Common.mean (writes W (fresh {z | W z ≠ none} (points b.toLists k w id))) fun W' => F (dress W' b, u) := by
  rw [settle_eq, points]
  induction List.finRange Γ.ρ.N generalizing W with
  | nil => simp [fresh, writes_nil]
  | cons i l ih =>
    rw [List.foldlM_cons, List.filterMap_cons, show ready (dress W b).toLists k w id i = ready b.toLists k w id i from rfl]
    rcases e : ready b.toLists k w id i with _ | ⟨p, z⟩
    · exact ih W
    obtain ⟨x, -, rfl⟩ := target_some.1 (ready_some.1 e).2
    simp only [Option.elim_some, Option.map_some, fresh, Bureau.fill, Nat.reduceLeDiff, if_false, bind_pure, draw_dress h (seedy_point ..),
      Set.mem_setOf_eq] at ih ⊢
    split_ifs with c
    · exact ih W
    · rw [writes_cons, Common.mean_bind]
      refine (Common.mean_bind ..).trans (congrArg _ (funext fun v => (ih _).trans ?_))
      congr 3
      ext y
      by_cases d : y = p.point k id x
      · subst d; simp [put_self]
      · simp [put_ne _ _ d, d]

/-! ## The two desks -/
variable (ν : (z : Z) → PMF (V z))
abbrev after (Qr : ℕ) : Hosts (Boxed (Γ := Γ) V) (Ground (Γ := Γ) V) := .plain (inBox ν true Qr) (ro (laws ν))
/-- The bureau of level five holds the values of the box. All known points of lists are written, and the box has counted the opened secrets. -/
structure Written (w : Scene Γ) (s : Bureau Γ × Set (Spot Γ)) (c : ℕ × (Spot Γ → Option Dig)) (b : Bureau Γ) : Prop where
  (same : b = dress c.2 s.1) (bare : Bare s.1) (knows : Knows w s.1) (set : s.2 = {z | c.2 z ≠ none}) (count : c.1 ≤ (sheets w).ncard)
  done : ∀ k id i p z, w.sheet k id i = some p → target s.1.toLists k id p = some z → z ∈ s.2
def Anew (_ : ℝ≥0∞) (_ : ℕ) (w : Scene Γ) (a : (Bureau Γ × Set (Spot Γ)) × Held V Γ) (a' : Bureau Γ × Tab (Ground (Γ := Γ) V)) : Prop :=
  Written w a.1 a.2.2.1 a'.1 ∧ Tabs a.2 a'.2
theorem call_anew (K : ℕ × (Spot Γ → Option Dig) → Prop) (W) (hW : ∀ c, K c → c.2 = W) (x : Floor Γ Z) (e s t) (j : K s.2.1 ∧ Tabs s t) :
    (after ν Qr).Sim (fun _ a b => a.1 = b.1 ∧ K a.2.2.1 ∧ Tabs a.2 b.2) e (lift (route x) : On Γ _ _) s (lift (patch W x)) t := by
  obtain ⟨γ, μ, f, τ, a, b, c⟩ := law_route ν true Qr x j.2
  rw [hW _ j.1] at b
  exact sim_lift a b fun y _ => ⟨rfl, (c y).1 ▸ j.1, (c y).2⟩
theorem hold_anew (k id S cms) (s : Bureau Γ × Set (Spot Γ)) (W e t t') : (after ν Qr).Sim (fun _ r r' => ∃ f, Took s.1.made (entries k id S cms) s.1.found f ∧
    r = ((took s.1 (entries k id S cms) f, s.2), t) ∧ r' = (dress W (took s.1 (entries k id S cms) f), t')) e ((boxDesk C).hold k id S cms s) t
      ((desk C 5).hold k id S cms (dress W s.1)) t' := by
  simp only [desk, boxDesk, hold_eq (show 3 ≤ 4 by omega), hold_eq (show 3 ≤ 5 by omega), via_map, finds_via extract_route, Functor.map_map]
  exact .map ((sim_finds _ _ _ _ _ _).mono fun _ _ _ u => ⟨_, u.2.1, by rw [u.2.2.2.1], by rw [u.2.2.2.2, ← u.1]; rfl⟩)
theorem Written.took {w s c b l f} (j : Written (Γ := Γ) w s c b) (t : Took s.1.made l s.1.found f) : Written w (took s.1 l f, s.2) c (dress c.2 (took s.1 l f)) :=
  ⟨rfl, j.bare, j.knows.took t, j.set, j.count, fun k id i p z e u => j.done k id i p z e ((j.knows.target_took t e).symm.trans u)⟩
theorem rare_listing (k w id i) (s : Bureau Γ × Set (Spot Γ)) (x) :
    (((Common.unif B32).map fun r => (listing k w id i s r, r)).map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 256) := by
  rw [← mean_ind_true, Common.mean_map, Common.mean_map]
  refine (mean_ind_mono _ (E' := fun r => r ∈ {r | secretAt i x.1 = some r}) fun r _ m => by simpa using (List.mem_filter.1 m).2).trans
    ((mean_unif_set _ 1 (Set.encard_le_one_iff.2 fun a b u v => Option.some.inj (Eq.trans (Eq.symm u) v))).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp only [B32, Fintype.card_fun, Fintype.card_fin]
  norm_num
theorem opening_anew {k id i p e n m w w' s t b t'} (o : w.Opens Qr w' k id i p) (j : Anew e n w (s, t) (b, t'))
    (held : ∀ k', ∀ l ∈ p.set, Seeds.Held s.1.toLists (kind k', id, l) (p.cms k' l)) :
    (after ν Qr).Sim (fun e r r' => r.1.1 = r'.1.1 ∧ Anew e m w' (r.1.2, r.2) (r'.1.2, r'.2)) e ((boxDesk C).opening k w' id i s) t
      ((desk C 5).opening k w' id i b) t' := by
  obtain ⟨j, tabs⟩ : Written w s t.2.1 b ∧ Tabs t t' := j
  obtain rfl := j.same
  have made : s.1.made (kind k, id, i) = some (p.cms k i) := j.knows.made ▸ o.own.2
  have shut := j.knows.opened _ o.fresh
  have all (r) : listing k w' id i s r = fresh s.2 (points (showing 4 s.1 (kind k, id, i) r).toLists k w' id) := by
    refine List.filter_eq_self.2 fun z m₀ => decide_eq_true ?_
    obtain ⟨m₁, new⟩ := mem_fresh.1 m₀
    obtain ⟨i', -, m₂⟩ := List.mem_filterMap.1 m₁
    obtain ⟨⟨p', z'⟩, m₃, e₃⟩ := Option.map_eq_some_iff.1 m₂
    obtain ⟨sheet, known⟩ := ready_some.1 m₃
    rw [show z' = z from e₃] at known
    clear m₀ m₁ m₂ m₃ e₃
    rcases target_showing (by simp [made]) shut known with old | ⟨m, -, x, rfl, rfl, -⟩
    · rcases o.sheet sheet with e | ⟨-, rfl⟩
      · exact absurd (j.done _ _ _ _ _ e old) new
      · obtain ⟨x, u, -⟩ := target_some.1 old
        exact absurd ((u i o.own.1).symm.trans (secret_own (level := 4) made shut r).1) (Option.some_ne_none _)
    · cases k <;> simp [Sheet.point, secretAt, onSet, m]
  have e₀ := inBox_set (Qr := Qr) ν true ((Common.unif B32).map fun r => (listing k w' id i s r, r)) t
  rw [if_pos ⟨j.count.trans_lt o.count.2, rare_listing _ _ _ _ _⟩] at e₀
  refine .both (μ := (Common.unif B32).bind fun r => (writes t.2.1.2 (listing k w' id i s r)).map (r, ·))
    (.call (r := fun y => some (listing k w' id i s y.1, y.1)) (s := fun y => (t.1, (t.2.1.1 + 1, y.2), t.2.2)) (e₀.trans ?_) _)
    (k' := fun y => pure (y.1, dress y.2 (showing 4 s.1 (kind k, id, i) y.1))) (s' := fun _ => t') (fun D d F => le_of_eq ?_) fun y m => .pure ⟨rfl, ?_, ⟨tabs.1, tabs.2⟩⟩
  · rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => by simp only [writes, PMF.map_comp]; rfl)
  · have e (r) : showing 5 (dress t.2.1.2 s.1) (kind k, id, i) r = dress t.2.1.2 (showing 4 s.1 (kind k, id, i) r) := by
      simp only [showing, dress, Nat.reduceLeDiff]
    simp only [desk, show_eq (s := dress t.2.1.2 s.1) (show 2 ≤ 5 by omega) (j.knows.salts _ o.fresh), Prog.draw_seq, pure_bind, e, lawWith, Common.mean_bind,
      Common.mean_map, lawWith_pure, Common.mean_pure, mean_lawWith_map]
    refine .trans (congrArg _ (funext fun r => ?_)) (Common.mean_bind ..).symm
    refine .trans ?_ (mean_lawWith_map ..).symm
    rw [law_settle (b := showing 4 s.1 _ r) j.bare, all, j.set]
    exact congrArg _ (funext fun _ => Common.mean_pure ..)
  · obtain ⟨r, -, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨W, m₂, e₂⟩ := (PMF.mem_support_map_iff ..).1 m₁
    obtain ⟨v, -, e₃⟩ := (PMF.mem_support_map_iff ..).1 m₂
    clear m m₁ m₂
    subst e₃ e₂
    refine ⟨rfl, j.bare, j.knows.opening o held r, Set.ext fun z => ?_, o.count.1 ▸ Nat.succ_le_succ j.count, fun k' id' i' p' z sheet known => ?_⟩
    · simp only [j.set, Set.mem_union, Set.mem_setOf_eq, write_ne]
    by_cases c : k' = k ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := c
      refine or_iff_not_imp_left.2 fun new => ?_
      show z ∈ listing k' w' id' i s r
      rw [all]
      exact mem_fresh.2 ⟨List.mem_filterMap.2 ⟨i', List.mem_finRange _, by rw [ready_some.2 ⟨sheet, known⟩]; rfl⟩, new⟩
    · have inj : kind k = kind k' → k' = k := by cases k <;> cases k' <;> decide
      replace known := (target_showing_other fun l u => c ⟨inj (congrArg (·.1) u), (congrArg (·.2.1) u).symm⟩).symm.trans known
      exact .inl (j.done _ _ _ _ _ ((o.sheet sheet).resolve_right fun u => c ⟨congrArg (·.1) u.1, congrArg (·.2.1) u.1⟩) known)
theorem match_anew : Match Qr (after ν Qr) (boxDesk C) (desk C 5) Anew := by
  have twin {α : Type} {f : Work V Γ α} (u : Slot (fun _ => true) 1 f) {w s b e} {t : Held V Γ} {t'} (j : Written w s t.2.1 b ∧ Tabs t t') :
      (after ν Qr).Twins (fun _ t t' => Written w s t.2.1 b ∧ Tabs t t') e (f.via (up route)) t (f.via (up (patch t.2.1.2))) t' := by
    rcases twins_up (H := after ν Qr) (J := fun _ t₁ t' => t₁.2.1 = t.2.1 ∧ Tabs t₁ t') (call_anew ν (· = t.2.1) _ fun _ u => congrArg _ u) u (e := e)
      ⟨rfl, j.2⟩ with ⟨u, -⟩ | ⟨g, g', u, u', v⟩
    exacts [.inl ⟨u, j⟩, .inr ⟨g, g', u, u', v.mono fun _ _ _ v => ⟨v.1, v.2.1 ▸ j.1, v.2.2⟩⟩]
  refine ⟨fun _ _ _ _ _ _ j _ => j, fun z e n w s t b t' j => ?_, fun _ _ _ _ _ _ _ _ j => twin (slot_ground _) j,
    fun z e _ _ _ _ _ _ j => by have := twin (slot_session z) j (e := e); cases z <;> exact this, fun _ _ _ _ _ _ _ _ j => twin (slot_ground _) j,
    fun x e n w s t b t' a j => ?_, fun id i p e n w w' s t b t' o j => ?_, fun id i p e n w w' s t b t' o j => opening_anew ν o j (j.1.knows.late o),
    fun id S cms e n w s t b t' j => ?_⟩
  · have := twin (slot_read s.1.toLists z) j (e := e)
    rw [← read_patch _ j.1.bare, ← show b = _ from j.1.same] at this
    exact this
  · obtain rfl : b = _ := j.1.same
    have := sim_up (H := after ν Qr) (J := fun _ t₁ t' => t₁.2.1 = t.2.1 ∧ Tabs t₁ t') (call_anew ν (· = t.2.1) _ fun _ u => congrArg _ u)
      (ends_serve (V := V) (C := C) (show 2 ≤ 4 by omega) a j.1.knows) (e := e) ⟨rfl, j.2⟩
    refine (congrArg (fun p => (after ν Qr).Sim _ e _ t p t') (serve_patch _ j.1.bare x)).mpr (.map (this.mono ?_))
    rintro _ ⟨r, t₁⟩ ⟨_, t₂⟩ ⟨⟨⟩, ⟨u, v, calm⟩, c, tabs⟩
    refine ⟨rfl, ⟨congrArg (dress ·.2 _) c.symm, ⟨calm.written.trans j.1.bare.1, calm.seeds.trans j.1.bare.2⟩, u, c ▸ j.1.set, ?_,
      fun k id i p z e h => j.1.done k id i p z (v ▸ e) (calm.target _ _ _ _ h)⟩, tabs⟩
    simp only [sheets, v]; exact c ▸ j.1.count
  · obtain rfl : b = _ := j.1.same
    refine (hold_anew ν 0 id _ _ s _ e t t').bind ?_
    rintro e _ _ _ _ ⟨f, u, ⟨⟩, ⟨⟩⟩
    refine (hold_anew ν 1 id _ _ (_, s.2) _ e t t').bind ?_
    rintro e _ _ _ _ ⟨f', u', ⟨⟩, ⟨⟩⟩
    exact opening_anew (n := 0) ν o ⟨(j.1.took u).took u', j.2⟩ (held_accept u u')
  · obtain rfl : b = _ := j.1.same
    refine (hold_anew ν 2 id S cms s _ e t t').mono ?_
    rintro e _ _ ⟨f, u, rfl, rfl⟩
    exact ⟨j.1.took u, j.2⟩

end Glaze.Game.Quantum.Pool.Seeds.Redrawn
