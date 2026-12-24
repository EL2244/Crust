import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Late
import Common.Hops.Proof.ToolsHold
/-! # The real ring is the real game of the box -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Common.Hop Function Shared.Games Moulin.Proof
namespace RealRing
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open Common.Hop.Key (avg_bind' avg_comm avg_mono avg_redraw)
open MoulinHelped.Adaptive.OnBytes.Linking (RingFair Rg.fair Rg.got Rg.sized)
open MoulinHelped.Adaptive.OnBytes.Superposed.Late
open scoped ENNReal
variable {G : Setup} {k : Kit G}

abbrev Pt (k : Kit G) := (Fin 1 → MoulinMajority.Coins) × (box k).X
/-- The coins w at the places in use, and z elsewhere. -/
def onMade (made : List (Spot k)) (w z : Spot k → MoulinMajority.Coins) : Spot k → MoulinMajority.Coins := fun e => if e ∈ made then w e else z e
def state (x : Party G → Dig) (seen : Set (Spot k)) (c : Spot k → MoulinMajority.Coins) : (box k).State :=
  { (box k).deal (fun b => (k.K.gen (x b)).1) (x, c) with seen := seen }
def emb (x : Party G → Dig) (made : List (Spot k)) (down : List (Party G)) (seen : Set (Spot k)) (c : Spot k → MoulinMajority.Coins) : Eager k :=
  (⟨(state x seen c).pub, made, down⟩, state x seen c)
def capsule (x : Party G → Dig) (w : Spot k → MoulinMajority.Coins) (e : Spot k) : Capsule G := let y := k.K.enc (k.K.gen (x e.1.1.2)).1 (w e)
  ⟨e.1.1.1, e.1.1.2, y.1, List.ofFn y.2, List.ofFn (w e)⟩
def Rel (k : Kit G) (l : List (Bytes × ℕ)) (s : Ring G) (μ : PMF (Eager k)) : Prop := ∃ made w seen,
  μ = (unif (Spot k → MoulinMajority.Coins)).map (fun z => emb s.seeds made s.down seen (onMade made w z)) ∧ s.made = made.map (capsule s.seeds w) ∧
  (∀ pub, Late.Counted (⟨pub, made, s.down⟩ : Book k)) ∧ ∀ y ∈ l, ∃ c ∈ s.made[y.2]?, c.ct = y.1
theorem point_false (s : Ring G) (key y : Bytes) : s.point false key y = (.inl key, y) := by
  have : (s.shown.find? fun n => false = true ∧ ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y) = none := by simp
  simp only [Ring.point, this, Option.map_none, Option.getD_none]
theorem ofFn_getD {key : Bytes} (h : key.length = 32) : List.ofFn (fun i : Fin 32 => key.getD i 0) = key := by
  refine List.ext_getElem (by simp [h]) fun i a b => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b, Option.getD_some]
theorem onMade_update {made : List (Spot k)} {e : Spot k} (h : e ∉ made) (w z) (m : MoulinMajority.Coins) :
    onMade made w (update z e m) = onMade (made ++ [e]) (update w e m) z := by
  funext x; by_cases c : x = e
  · subst c; simp [onMade, h]
  · simp [onMade, c]
theorem next_iff {s : Ring G} {made : List (Spot k)} {w} (hm : s.made = made.map (capsule s.seeds w)) (pub) (g h : Party G) :
    s.May k g h ↔ ((⟨pub, made, s.down⟩ : Book k).next g h).isSome := by
  have c : s.made.countP (fun c => c.sender = g ∧ c.host = h) = made.countP (·.1.1 = (g, h)) := by
    rw [hm, List.countP_map]; exact List.countP_congr fun e _ => by simp [capsule, Prod.ext_iff]
  unfold Ring.May Book.next; rw [c]; dsimp only
  split_ifs with u
  · simp only [Option.isSome_some, iff_true]; exact ⟨u.1.1, u.2.1, u.2.2.1, u.2.2.2, u.1.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, iff_false]; exact fun v => u ⟨⟨v.1, v.2.2.2.2⟩, v.2.1, v.2.2.1, v.2.2.2.1⟩

variable {g₁ : PairPoint → Stream} {g₂ : Pt k → Stream} (short : ∀ K y, g₂ (fun _ => K, y, none) = g₁ (.inl (List.ofFn K), y))
  (odd : ∀ key y, key.length ≠ 32 → g₂ (fun _ => 0, y, some key) = g₁ (.inl key, y))
abbrev realPt : Eager k → (box k).Place × (box k).X → Pt k := fun s x => s.2.point (fun _ => x.1) x.2
theorem fixed_read (t : Eager k) (x : (box k).Place × (box k).X) (a : t.2.Allows (fun _ => x.1) x.2) :
    fixed (V := fun _ => Stream) g₂ ((·, t) <$> (if t.2.Allows (fun _ => x.1) x.2 then call (realPt t x) else pure 0)) =
      .pure (g₂ (fun _ => t.2.value x.1, x.2), t) := by
  rw [if_pos a]; rfl
include short odd in
theorem fixed_open (t : Eager k) (key y : Bytes) : fixed (V := fun _ => Stream) g₂ ((·, t) <$>
    (if t.2.Allows (fun _ => (inOpen key y).1) (inOpen key y).2 then call (realPt t (inOpen key y)) else pure 0)) = .pure (g₁ (.inl key, y), t) := by
  rw [fixed_read t (inOpen key y)]
  · unfold inOpen; split_ifs with c
    · exact congrArg (fun v => PMF.pure (v, t)) ((short _ y).trans (congrArg (fun b => g₁ (.inl b, y)) (ofFn_getD c)))
    · exact congrArg (fun v => PMF.pure (v, t)) (odd key y c)
  · unfold inOpen; split_ifs <;> exact fun _ _ h => by simp at h
include short odd in
theorem step (len : ∀ y m, (k.K.enc y m).1.length = 1568) (x : RingCall G) (l : List (Bytes × ℕ)) (s : Ring G) (μ : PMF (Eager k))
    (F : x.Reply × Ring G → ℝ≥0∞) (F' : x.Reply × Eager k → ℝ≥0∞) (r : Rel k l s μ) (f : Rg.fair l x)
    (c : ∀ r s' μ', Rg.sized x r → Rel k (Rg.got l x r) s' μ' → F (r, s') ≤ avg μ' fun t => F' (r, t)) :
    avg (fixed g₁ (Ring.answer k false x s)) F ≤ avg μ fun t => avg (fixed (V := fun _ => Stream) g₂ (direct realPt (fun _ _ => True) x t)) F' := by
  obtain ⟨made, w, seen, rfl, hm, cn, hl⟩ := r
  have same {x : RingCall G} {v : x.Reply} {s' : Ring G} {F : x.Reply × Ring G → ℝ≥0∞} {F' : x.Reply × Eager k → ℝ≥0∞}
      {p : Eager k → PMF (x.Reply × Eager k)} (e₁ : s'.seeds = s.seeds) (e₂ : s'.made = s.made) (e₃ : s'.down = s.down)
      (c : ∀ μ', Rel k l s' μ' → F (v, s') ≤ avg μ' fun t => F' (v, t))
      (e : ∀ z, p (emb s.seeds made s.down seen (onMade made w z)) = .pure (v, emb s.seeds made s.down seen (onMade made w z))) :
      avg (PMF.pure (v, s')) F ≤ avg ((unif (Spot k → MoulinMajority.Coins)).map fun z => emb s.seeds made s.down seen (onMade made w z)) fun t => avg (p t) F' := by
    rw [avg_pure]
    refine (c _ ⟨made, w, seen, rfl, by rw [e₁, e₂, hm], by rwa [e₃], by rwa [e₂]⟩).trans_eq ?_
    rw [e₁, e₃, Key.avg_map, Key.avg_map]
    exact congrArg _ (funext fun z => by rw [e, avg_pure])
  cases x with
  | ask key y =>
    refine (le_of_eq ?_).trans (same (x := .ask key y) (v := g₁ (.inl key, y)) (s' := s) rfl rfl rfl (fun μ' r => c _ _ _ trivial r) fun z => fixed_open short odd ..)
    show avg (PMF.pure (g₁ (s.point false key y), s)) F = _
    rw [point_false]
  | mine n y =>
    obtain ⟨ct, m, t⟩ := f
    obtain ⟨cap, hc, rfl⟩ := hl _ m
    rw [hm, Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at hc
    obtain ⟨e, he, rfl⟩ := hc
    have me : e ∈ made := List.mem_of_getElem? he
    refine (le_of_eq ?_).trans (same (x := .mine n y) (v := g₁ (.inl (capsule s.seeds w e).key, y)) (s' := s) rfl rfl rfl
      (fun μ' r => c _ _ _ trivial r) fun z => ?_)
    · show avg (PMF.pure (g₁ (s.under false n y), s)) F = _
      simp only [Ring.under, Bool.false_eq_true, false_and, if_false, point_false, hm, List.getElem?_map, he, Option.map_some, Option.elim_some]
    · have u : (emb s.seeds made s.down seen (onMade made w z)).1.under n y = (.sent e, y, none) := by simp only [Book.under, emb, he, Option.elim_some]
      have o : onMade made w z e = w e := if_pos me
      show fixed (V := fun _ => Stream) g₂ ((·, _) <$> (if _ then _ else _)) = _
      rw [u, fixed_read]
      · refine congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ (short _ y))
        show g₂ (fun _ => (k.K.enc _ (onMade made w z e)).2, _) = _
        rw [o]
      · rintro _ e' (q | q) <;> cases q
        refine ⟨rfl, ?_⟩
        show (k.K.enc _ (onMade made w z e)).1 ∈ _
        rw [o]; exact t
  | theirs h ct y =>
    refine (le_of_eq ?_).trans (same (x := .theirs h ct y) (v := g₁ (.inl (s.decaps k h ct), y)) (s' := { s with tried := s.tried ++ [(h, ct)] })
      rfl rfl rfl (fun μ' r => c _ _ _ trivial r) fun z => ?_)
    · have n : (s.made.findIdx? fun c => false = true ∧ c.host = h ∧ c.ct = ct) = none := by simp
      simp only [Ring.answer, Ring.step, n, point_false]; rfl
    · show fixed (V := fun _ => Stream) g₂ ((·, _) <$> (if _ then _ else _)) = _
      unfold pickOne
      split
      next q =>
        obtain ⟨-, q₁, q₂⟩ := q.choose_spec
        generalize q.choose = e at q₁ q₂
        refine (fixed_read _ (.got e, y, none) ?_).trans ?_
        swap
        · refine congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ (short _ y))
          show g₂ (fun _ => k.K.dec (k.K.gen (s.seeds e.1.1.2)).2 _, _) = _
          rw [q₁, q₂]
        · rintro _ e' (u | u) <;> cases u
          exact ⟨rfl, q₂ ▸ f⟩
      next q =>
        refine (fixed_read _ (.str _, y, none) ?_).trans ?_
        swap
        · exact congrArg (fun v => PMF.pure (v, _)) (short _ y)
        · rintro _ e' (u | u) <;> cases u
  | enc g h co =>
    obtain rfl : co = none := f
    have nx (z) : (emb s.seeds made s.down seen (onMade made w z)).1.next g h = (⟨(fun _ => [], fun _ => []), made, s.down⟩ : Book k).next g h := rfl
    rcases q : (⟨(fun _ => [], fun _ => []), made, s.down⟩ : Book k).next g h with _ | e
    · have n : ¬ s.May k g h := by rw [next_iff hm, q]; simp
      refine (le_of_eq ?_).trans (same (x := .enc g h none) (v := none) (s' := s) rfl rfl rfl (fun μ' r => c _ _ _ (fun _ => nofun) r) fun z => ?_)
      · simp only [Ring.answer, Ring.step, if_neg n]; rfl
      · simp only [direct, nx, q]; rfl
    · have y : s.May k g h := by rw [next_iff hm, q]; rfl
      obtain ⟨e₁, new, cn'⟩ := (cn _).next q
      have e₂ : e.1.1.1 = g := congrArg Prod.fst e₁
      have e₃ : e.1.1.2 = h := congrArg Prod.snd e₁
      rw [Key.avg_map, redraw e]
      simp only [Ring.answer, Ring.step, if_pos y, Ring.encaps, Option.elim_none, fixed_map]
      rw [show fixed (V := fun _ => Stream) g₁ (sample (unif MoulinMajority.Coins)) = unif MoulinMajority.Coins from PMF.bind_pure _, Key.avg_map, Key.avg_map]
      refine avg_mono _ fun m => ?_
      have old : made.map (capsule s.seeds (update w e m)) = made.map (capsule s.seeds w) :=
        List.map_congr_left fun x mx => by simp only [capsule, update_of_ne (show x ≠ e from fun u => new (u ▸ mx))]
      refine LE.le.trans_eq (c _ _ _ (fun _ u => by cases u; exact len ..) ⟨made ++ [e], update w e m, seen, rfl, ?_, fun _ => cn', ?_⟩) ?_
      · simp only [List.map_append, old, hm, List.map_singleton, capsule, update_self, e₂, e₃]
      · rintro z (_ | ⟨_, u⟩)
        · exact ⟨_, List.getElem?_concat_length .., rfl⟩
        · obtain ⟨cap, hc, u⟩ := hl z u
          exact ⟨cap, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1).trans hc, u⟩
      · rw [Key.avg_map]
        refine congrArg _ (funext fun z => ?_)
        simp only [direct, nx, q, Option.elim_some, fixed_pure, avg_pure]
        rw [← onMade_update new]
        refine congrArg F' (Prod.ext (congrArg some (Prod.ext ?_ ?_)) rfl)
        · show _ = (k.K.enc (k.K.gen (s.seeds e.1.1.2)).1 (onMade made w (update z e m) e)).1
          rw [e₃, show onMade made w (update z e m) e = m by simp [onMade, new]]
        · show s.made.length = made.length
          rw [hm, List.length_map]
  | fall h =>
    show avg (PMF.pure _) F ≤ _
    rw [avg_pure]
    refine LE.le.trans_eq (c _ _ _ trivial ⟨made, w, seen ∪ {e | e.1.1.2 = h} ∪ {e | e ∈ made ∧ e.1.1.1 = h}, rfl, hm, fun p => cn p, hl⟩) ?_
    rw [Key.avg_map, Key.avg_map]
    refine congrArg _ (funext fun z => ?_)
    simp only [direct, fixed_pure, avg_pure]
    refine congrArg F' (Prod.ext (Prod.ext rfl (funext fun n => ?_)) rfl)
    show (s.made[n]?.filter (·.sender = h)).elim [] (·.coins) = (made.map fun e => if e.1.1.1 = h then List.ofFn (onMade made w z e) else []).getD n []
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    rcases he : made[n]? with _ | e
    · rfl
    · have o : onMade made w z e = w e := if_pos (List.mem_of_getElem? he)
      by_cases u : e.1.1.1 = h <;> simp [capsule, Option.filter, u, o]

/-- Both sets of points lie in one table. -/
def place (z : Pt k) : PairPoint ⊕ Pt k := match z.2.2 with
  | none => .inl (.inl (List.ofFn (z.1 0)), z.2.1)
  | some key => if key.length ≠ 32 ∧ z.1 = fun _ => 0 then .inl (.inl key, z.2.1) else .inr z
theorem place_inj : Injective (place (k := k)) := by
  rintro ⟨K, y, _ | key⟩ ⟨K', y', _ | key'⟩ h <;> simp only [place] at h
  · simp only [Sum.inl.injEq, Prod.mk.injEq, List.ofFn_inj] at h
    obtain ⟨a, rfl⟩ := h
    rw [show K = K' from funext fun i => by rw [Subsingleton.elim i 0, a]]
  · split_ifs at h with c
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact absurd (by rw [← h.1, List.length_ofFn]) c.1
  · split_ifs at h with c
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact absurd (by rw [h.1, List.length_ofFn]) c.1
  · split_ifs at h with c c' c'
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rw [c.2, c'.2]
    · exact Sum.inr.inj h
theorem fixed_via {Z Z' β : Type} (e : Z → Z') (g : Z' → Stream) (p : Prog Z (fun _ => Stream) β) :
    fixed (V := fun _ => Stream) g (p.via fun z => id <$> call (e z)) = fixed (fun z => g (e z)) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact ih _
end RealRing
open RealRing Late in
theorem realBox_le : RealBox := fun G k B len fair => by
  have t {Z : Type} (e : Z → PairPoint ⊕ Pt k) (i : Function.Injective e) (p : Prog Z (fun _ => Stream) Bool) :=
    tools.tables.1 Z _ Bool (fun _ => Stream) (fun _ => Stream) (fun _ => unif _) (fun _ => unif _) e (fun _ => id) p i fun _ => PMF.map_id _
  unfold ring realBox eager
  rw [chance_on, chance_on, ← t Sum.inl Sum.inl_injective, ← t place place_inj]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine LE.le.trans_eq (lazy_le _ _ ((play (deal k) (direct realPt fun _ _ => True) (fun b _ => pure b) B).via fun z => id <$> call (place z))
    (pure false) 1 0 fun g => ?_) (by simp [lazy_pure])
  rw [fixed_via, fixed_via, play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [one_mul, add_zero]
  refine le_trans ?_ le_self_add
  rw [Ring.first, fixed_map, show fixed (V := fun _ => Stream) (fun z => g (.inl z)) (sample (unif (Party G → Dig))) = unif _ from PMF.bind_pure _,
    Key.avg_map, show fixed (V := fun _ => Stream) (fun z => g (place z)) (deal k) = (unif (box k).Coins).map fun z =>
      (fun b => (k.K.gen (z.1 b)).1, emb z.1 [] [] ∅ z.2) from rfl, Key.avg_map, avg_pair]
  refine Key.avg_mono _ fun x => ?_
  refine (fixed_run _ (Ring.answer k false) (fun b s => pure (b && (!false || decide ((s.made.map (·.ct)).Nodup ∧ ∀ c ∈ s.made, (c.host, c.ct) ∉ s.tried))))
    (B _) _).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun b => (fixed_run _ _ (fun b _ => pure b) (B _) (emb x [] [] ∅ b)).symm)))
  refine LE.le.trans_eq (fair_le (RealRing.Rel k) (fun a l s μ _ => ?_) (RealRing.step (g₁ := fun z => g (.inl z)) (g₂ := fun z => g (place z)) (fun _ _ => rfl) (fun key y c => ?_) len) _ [] _ _ (fair _)
    ⟨[], fun _ => 0, ∅, rfl, rfl, fun _ _ => nofun, fun _ => nofun⟩) (Key.avg_map ..)
  · rw [Key.avg_const]; simp only [Bool.not_false, Bool.true_or, Bool.and_true, fixed_pure, le_refl]
  · simp only [place, c, ne_eq, not_false_eq_true, and_self, if_true]
end MoulinHelped.Adaptive.OnBytes.Superposed
