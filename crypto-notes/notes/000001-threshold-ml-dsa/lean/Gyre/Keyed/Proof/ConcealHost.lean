import Gyre.Keyed.Proof.ConcealStep
import Gyre.Keyed.Proof.Walk
/-! # Shifting hidden keys: game 1 with a log of the adversary's guesses -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The adversary may read the private table at this input. -/
def Mem.Opens (m : Mem p π) : In p π → Prop
  | .kappa _ sid i l | .half _ sid i l | .tagKey _ sid i l | .tag _ sid i l _ | .stream _ sid i l => m.Shown sid i l
  | .pad _ sid _ _ _ i l => m.Shown sid i l ∧ m.Shown sid l i
  | _ => False
def Mem.First (m : Mem p π) : In p π → Prop | .pad _ sid _ _ _ i l => m.Shown sid i l | _ => False
abbrev Log (p : Setup) (π : Primitives) := List (In p π × Prop)
def Mem.note (m : Mem p π) : In p π ⊕ Move p π → Log p π → Log p π
  | .inl x, L => if m.Opens x then L else (x, m.First x) :: L
  | _, L => L
abbrev Run (p : Setup) (π : Primitives) := (Mem p π × Tab₂ p π) × Log p π
def logged (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out)
    (E : Rho → Mat) (x : In p π ⊕ Move p π) (u : Run p π) :
    PMF (Two In.Out (fun _ => Sent p π) x × Run p π) := (hostAt z keys ω enc Γ H E 1 x u.1).map fun r => (r.1, r.2, u.1.1.note x u.2)
def Mem.Revealed (m : Mem p π) (n : ℕ) (l : Party p) : Prop := ∃ x ∈ m.state.procs[n]?, x.members.isSome ∧ (l ∈ p.C ∨ n ∈ m.opened)
def Shift.Live (δ : Shift p π) (m : Mem p π) : Prop :=
  (∀ n l, m.Revealed n l → δ.dk n l = 0) ∧ ∀ sid i l, m.Shown sid i l → δ.dh sid i l = 0 ∧ δ.dt sid i l = 0
def Shift.Ok (δ : Shift p π) : Prop := (∀ sid i l, i ∈ p.C ∨ l ∈ p.C → δ.dh sid i l = 0) ∧ ∀ sid i l, i ∈ p.C → δ.dt sid i l = 0
def Shift.mem (δ : Shift p π) (m : Mem p π) : Mem p π := { m with state := δ.state m.state }

theorem proc_fields (x : Proc p π) : (δ.proc x).party = x.party ∧ (δ.proc x).job = x.job ∧ (δ.proc x).members = x.members := by
  unfold Shift.proc; cases h : x.members <;> simp [Shift.at, h]
theorem shown_shift (m : Mem p π) (sid i l) : (δ.mem m).Shown sid i l ↔ m.Shown sid i l := by
  constructor
  · rintro ⟨⟨n, x⟩, h, c⟩
    obtain ⟨a, b, d⟩ := State.dealer_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans b)
    simp only [proc_fields] at d
    exact ⟨(n, y), State.dealer_iff.2 ⟨a, hy, d⟩, c⟩
  · rintro ⟨⟨n, x⟩, h, c⟩
    obtain ⟨a, b, d⟩ := State.dealer_iff.1 h
    exact ⟨(n, δ.proc x), State.dealer_iff.2 ⟨a, List.getElem?_map.trans (by rw [b]; rfl), by simpa only [proc_fields] using d⟩, c⟩
theorem note_shift (m : Mem p π) (x L) : (δ.mem m).note x L = m.note x L := by
  rcases x with x | x
  · have a : (δ.mem m).Opens x = m.Opens x := by cases x <;> simp only [Mem.Opens, shown_shift]
    have b : (δ.mem m).First x = m.First x := by cases x <;> simp only [Mem.First, shown_shift]
    simp only [Mem.note, a, b]
  · rfl
theorem Shift.Live.D {m : Mem p π} (h : δ.Live m) {sid i l} (s : m.Shown sid i l) : δ.D sid i l = 0 := by
  obtain ⟨⟨n, x⟩, a, c⟩ := s
  obtain ⟨a, b, -, -, d⟩ := State.dealer_iff.1 a
  unfold Shift.D
  split
  · rfl
  · rw [a]; exact h.1 n l ⟨x, b, by cases e : x.members <;> simp_all, c⟩
/-- A program whose calls the shift leaves in place. -/
theorem still (c : Tabs p π α) (h : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) c)
    (T : Tab₂ p π) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = back δ z r'.2) 1 0 (lawWith (ro law₂) c (back δ z T)) (lawWith (ro law₂) c T) := by
  induction c generalizing T with
  | ret a => exact Coupled.pure ⟨rfl, rfl⟩
  | draw l k ih => simpa [lawWith] using (Coupled.refl l).bind fun b _ e => e ▸ ih b (h b) T
  | ask y k ih =>
    have : (ro law₂ y T).map (fun r => (r.1, back δ z r.2)) = ro law₂ y (back δ z T) := by
      cases h0 : T y with
      | some v => rw [ro_some _ h0, ro_some _ ((h.1.2 T).trans h0), PMF.pure_map]
      | none =>
        rw [ro_none _ h0, ro_none _ ((h.1.2 T).trans h0), PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun w => ?_))
        have a := Adds.update h0 v
        dsimp only [comp]
        by_cases hw : w = y
        · subst hw; rw [h.1.2, a.here]; simp
        · rw [back_congr δ z (a.off _ fun e => hw (moved_inj δ z (e.trans h.1.1.symm)))]; simp [hw]
    simpa [lawWith] using (coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _ this fun _ _ => rfl).bind
      fun _ r' e => e ▸ ih r'.1 (h.2 _ trivial) r'.2
theorem read_shift {m : Mem p π} (h : δ.Live m) (x : In p π) (T : Tab₂ p π) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = back δ z r'.2) 1 0 (lawWith (ro law₂) (look 1 z keys False m x) (back δ z T))
      (lawWith (ro law₂) (look 1 (δ.seeds z) (δ.drawn keys) False (δ.mem m) x) T) := by
  have pb (x : In p π) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) (pub x) :=
    ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => trivial⟩
  have dr {sid i l} (s : m.Shown sid i l) : drawn (δ.drawn keys) sid i l = drawn keys sid i l := by simp [drawn_shift, h.D s]
  have hf {sid i l} (s : m.Shown sid i l) (k) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True)
      (fun _ => True) (priv (.half k sid i l)) :=
    ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, (h.2 _ _ _ s).1, add_zero]; simp⟩, fun _ _ => trivial⟩
  have ht {sid i l} (s : m.Shown sid i l) (k) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True)
      (fun _ => True) (priv (.tagKey k sid i l)) :=
    ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, (h.2 _ _ _ s).2, add_zero]; simp⟩, fun _ _ => trivial⟩
  suffices e : look 1 (δ.seeds z) (δ.drawn keys) False (δ.mem m) x = look 1 z keys False m x ∧ Path (fun y => moved δ z y = y ∧
      ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) (look 1 z keys False m x) by rw [e.1]; exact still _ e.2 T
  cases x with
  | mask => simpa [look] using pb _
  | deal => exact ⟨rfl, pb _⟩
  | coin => exact ⟨rfl, pb _⟩
  | pad k sid V G v i l =>
    by_cases s : m.Shown sid i l ∧ m.Shown sid l i
    · simp only [look, shown_shift, dr s.1, dr s.2, s, true_and, and_self, or_true, if_true]
      split
      · exact pb _
      split
      · refine (hf s.1 _).bind fun _ _ => (hf s.2 _).bind fun _ _ => ?_
        split
        · exact ⟨⟨by simp [moved, (h.2 _ _ _ s.1).1, (h.2 _ _ _ s.2).1], fun T => by
            simp only [back]; rw [(h.2 _ _ _ s.1).1, (h.2 _ _ _ s.2).1, add_zero, add_zero]⟩, fun _ _ => trivial⟩
        · exact pb _
      · exact pb _
    · have e (z keys) (m' : Mem p π) (s : ¬ (m'.Shown sid i l ∧ m'.Shown sid l i)) :
          look 1 z keys False m' (.pad k sid V G v i l) = pub _ := by
        simp only [look, false_or, show (1 : Stage) ≠ 0 by decide, s, if_false]
        split; rfl; split <;> rfl
      rw [e _ _ _ s, e _ _ _ (by simpa only [shown_shift] using s)]
      exact ⟨rfl, pb _⟩
  | tag k sid i l y =>
    by_cases s : m.Shown sid i l
    · simp only [look, shown_shift, dr s, s, or_true, if_true, true_and]
      split
      · refine (ht s _).bind fun _ _ => ?_
        split
        · exact ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => trivial⟩
        · exact pb _
      · exact pb _
    · have e (z keys) (m' : Mem p π) (s : ¬ m'.Shown sid i l) : look 1 z keys False m' (.tag k sid i l y) = pub _ := by
        simp only [look, false_or, show (1 : Stage) ≠ 0 by decide, s, if_false]
        split <;> rfl
      rw [e _ _ _ s, e _ _ _ (by simpa only [shown_shift] using s)]
      exact ⟨rfl, pb _⟩
  | kappa k sid i l | stream k sid i l | half k sid i l | tagKey k sid i l =>
    by_cases s : m.Shown sid i l
    · simp only [look, shown_shift, dr s, s, or_true, and_true, show (1 : Stage) ≠ 3 by decide, if_false, true_and, id_map]
      split
      · first | exact hf s _ | exact ht s _ | exact ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, add_zero]⟩, fun _ _ => trivial⟩
      · exact pb _
    · simpa [look, shown_shift, s] using pb _
theorem inside_sim {m m' : Mem p π} {T' : Tab₂ p π} {P} {c : Code p π α} {c' : Code p π β} {Q}
    (h : Sim₂ δ z keys (back δ z T') m m' P c c' Q) (b : m'.book = m.book) (hP : P (m.book, back δ z T')) :
    Coupled (fun r r' => Q r.1.1 r'.1.1 ∧ r.1.2 = r'.1.2 ∧ r.2 = back δ z r'.2) 1 0 (lawWith (ro law₂) (inside 1 z keys m c) (back δ z T'))
      (lawWith (ro law₂) (inside 1 (δ.seeds z) (δ.drawn keys) m' c') T') := by
  rw [lawWith_inside, lawWith_inside]
  exact Coupled.map ((h _ _ ⟨b.symm, rfl, fun _ _ => rfl⟩ hP).mono (fun _ _ r => ⟨r.1, r.2.1, r.2.2.1⟩) le_rfl le_rfl)
theorem Sound.out {u : Mem p π × Tab₂ p π} (s : Sound z keys enc u) (sid) (i) (hi : i ∉ p.C) (y) (hy : y ∈ u.1.state.dealer sid i) (l) :
    drawn keys sid i l = some (y.2.out l) := by
  obtain ⟨n, x⟩ := y
  obtain ⟨a, b, -, -, d⟩ := State.dealer_iff.1 hy
  simp [drawn, hi, a, (s.1.procs n x b).small, s.2 n x b (by cases e : x.members <;> simp_all)]
theorem Sound.fit {u : Mem p π × Tab₂ p π} (s : Sound z keys enc u) (ok : δ.Ok)
    (h : δ.Live u.1) (n : ℕ) : ∀ x ∈ u.1.state.procs[n]?, ∀ M ∈ x.members,
      Fit δ keys (x.job, M.1) x ∧ ∀ l ∈ p.C, δ.D (x.job, M.1) x.party l = 0 := fun x hx M hM => by
  have f := s.1.procs _ x hx
  have d : (n, x) ∈ u.1.state.dealer (x.job, M.1) x.party :=
    State.dealer_iff.2 ⟨(f.dealt M hM).1, hx, rfl, rfl, by simp [show _ = _ from hM]⟩
  refine ⟨⟨f.honest, s.out _ _ f.honest _ d, fun i k hk => (Classical.em (i ∈ p.C)).imp_right fun hi => ?_, f.script, f.objected, ok.1 _, ok.2 _⟩,
    fun l hl => h.D ⟨_, d, .inl hl⟩⟩
  obtain ⟨y, a, rfl⟩ := f.keys M hM i hi k hk
  exact s.out _ _ hi y a _
theorem strict_one (m : Mem p π) (mv) : strict 1 m mv = mv := if_pos (.inl (by decide))
theorem coupled_then {α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {a : PMF α} {b : PMF β} {f : α → PMF α'} {g : β → PMF β'}
    (c : Coupled R 1 0 a b) (h : ∀ x y, R x y → Coupled R' 1 0 (f x) (g y)) : Coupled R' 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind h
theorem coupled_all {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (h : ∀ x ∈ a.support, ∀ y ∈ b.support, Rel x y) : Coupled Rel 1 0 a b :=
  fun F F' _ hF => by
    rw [one_mul, add_zero]
    exact mean_le _ fun x hx => le_mean _ fun y hy => hF x y (h x hx y hy)
theorem rest_job (x : Proc p π) (M e links c k) : Leaves (fun y => y.2.job = x.job) (dealRest enc x M e links c k) :=
  lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => rfl
def dealtAt (ω : Coins p) (m : Mem p π) (n : ℕ) (x : Proc p π) (M : Members p) (b : Book p.N π) (u : Party p → Rows p Fq) : Mem p π :=
  { m with book := b, streams := Function.update m.streams n fun l t =>
    (trim (Batch.rows (x.job, M)) (ω.of n) t).at l - gaps (x.job, M) x.party u l t }
theorem kind_cases (mv : Move p π) (s : State p π) : (mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none) ∨
    ∃ n M e a b x, mv = .deal n M e a b ∧ s.procs[n]? = some x := by
  by_cases h : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none
  · exact .inl h
  · push Not at h
    obtain ⟨n, M, e, a, b, rfl⟩ := Move.of_three h.1
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.2
    exact .inr ⟨n, M, e, a, b, x, rfl, hx⟩
theorem dealAt_eq (g n) (x : Proc p π) (M e a b) (m : Mem p π) : dealAt g z keys ω enc n x M e a b m =
    sample (unif (Party p → Key)) >>= fun c => inside g z keys m (checkList enc n x M e a b c) >>= fun r => r.1.elim (pure ({}, { m with book := r.2 })) fun links =>
      sample (unif (Party p → Rows p Fq)) >>= fun u => inside g z keys (dealtAt ω m n x M r.2 u) (dealRest enc x M e links c (keys n)) >>= fun y =>
        pure (y.1.1, { dealtAt ω m n x M r.2 u with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.2 } }) :=
  congrArg (sample _ >>= ·) (funext fun c =>
    congrArg (inside g z keys m (checkList enc n x M e a b c) >>= ·) (funext fun r => by rcases r with ⟨_ | _, _⟩ <;> rfl))
/-- One move of game 1, on the keys as they are and on shifted keys. -/
theorem move_shift (inj : Injective enc) (ok : δ.Ok) (x) {m : Mem p π} {T : Tab₂ p π}
    (s : Sound z keys enc (m, back δ z T)) (h : δ.Live m) :
    Coupled (fun r r' => ¬ δ.Live r.2.1 ∨ (r.1 = r'.1 ∧ r'.2.1 = δ.mem r.2.1 ∧ r.2.2 = back δ z r'.2.2)) 1 0
      (hostAt z keys ω enc Γ H E 1 x (m, back δ z T)) (hostAt (δ.seeds z) (δ.drawn keys) ω enc Γ H E 1 x (δ.mem m, T)) := by
  refine Coupled.map ?_
  have g : ∀ n : ℕ, (δ.mem m).state.procs[n]? = (m.state.procs[n]?).map δ.proc := fun _ => List.getElem?_map
  rcases x with x | mv
  · simp only [host, lawWith_map]
    exact Coupled.map ((read_shift h x T).mono (fun _ _ r => .inr ⟨r.1, rfl, r.2⟩) le_rfl le_rfl)
  rcases kind_cases mv m.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain 1 _ hk, host_plain 1 _ (hk.imp_right fun h => by rw [g, h]; rfl), lawWith_map, lawWith_map, strict_one, strict_one]
    have c := coupled_on (inside_sim (m := m) (m' := δ.mem m) (T' := T)
      (Sim₂.drive (Γ := Γ) (H := H) (E := E) (s := m.state) hk (s.fit ok h _) s.out) rfl s.1)
    refine Coupled.map (c.mono ?_ le_rfl le_rfl)
    · rintro r r' ⟨⟨⟨q | ⟨⟨t, x, hx, M, hM, l, d⟩, k, -⟩, q'⟩, b, c⟩, hs⟩
      · exact .inr ⟨q.symm, by simp only [Shift.mem, q, q', b], c⟩
      · have f := s.1.procs _ x hx
        obtain ⟨y, hy, -, -, -, -, e⟩ := (drive_runs inj s.1.cast hk (runs_inside hs)).2.1 _ x hx
        refine .inl fun lv => d ?_
        have := lv.1 mv.proc l ⟨y, hy, by simp [(e (by simp [show _ = _ from hM])).1, show _ = _ from hM], .inr (by simp [t, k])⟩
        simp [Shift.D, f.honest, (f.dealt M hM).1, this]
  · have f := s.1.procs _ x hx
    have ad (c) : checkList enc n (δ.proc x) M e a b c = checkList enc n x M e a b c := by unfold Shift.proc; cases x.members <;> rfl
    simp only [host, Move.proc, hx, g, Option.map_some, dealAt_eq, ad]
    rw [lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_then (Coupled.refl _) ?_
    rintro co _ rfl
    rw [lawWith_seq, lawWith_seq]
    refine coupled_then (coupled_on (inside_sim (m := m) (m' := δ.mem m) (P := fun _ => True) Sim₂.checkList rfl trivial)) ?_
    rintro ⟨⟨o, bk⟩, T₁⟩ ⟨⟨o', bk'⟩, T₂⟩ ⟨⟨q, q', q''⟩, hs⟩
    dsimp only at q q' q'' ⊢
    subst q q' q''
    rcases o with _ | links
    · exact Coupled.pure (.inr ⟨rfl, rfl, rfl⟩)
    have r1 := runs_inside hs
    obtain ⟨a1, a2, a3⟩ := admit_runs s.1.cast hx r1
    have g1 := s.1.cast.quiet (.checkList ..) r1
    have px : δ.proc x = x := by simp [Shift.proc, a1]
    have kn : δ.drawn keys n = fun l => keys n l + δ.D (x.job, M) x.party l := funext fun l => by simp [Shift.drawn, Shift.D, f.honest, a2]
    simp only [Option.map_some, Option.elim, px, kn]
    rw [lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_then (Coupled.refl _) ?_
    rintro u _ rfl
    rw [lawWith_seq, lawWith_seq]
    by_cases hC : ∀ l ∈ p.C, δ.D (x.job, M) x.party l = 0
    · have c := coupled_on (inside_sim (δ := δ) (z := z) (keys := keys) (m := dealtAt ω m n x M bk u) (m' := dealtAt ω (δ.mem m) n x M bk u) (T' := T₂) (P := fun _ => True)
        (Sim₂.rest (enc := enc) (x := x) (M := M) (e := e) (co := co) (k := keys n) (fun l => by simp [drawn, f.honest, a2, f.small])
          (f.idle a1).2.2.2 hC fun l => (a3 l).2) rfl trivial)
      refine coupled_then c ?_
      · rintro ⟨⟨⟨o, y⟩, bk⟩, T₃⟩ ⟨⟨⟨o', y'⟩, bk'⟩, T₄⟩ ⟨⟨⟨q₀, q⟩, q', q''⟩, hs⟩
        dsimp only at q₀ q q' q'' ⊢
        subst q₀ q q' q''
        have r2 := runs_inside hs
        have j : y.job = x.job := r2.leaves (rest_job ..)
        refine Coupled.pure (.inr ⟨rfl, ?_, rfl⟩)
        simp only [Shift.mem]
        rw [Shift.set (rest_runs inj g1.cast hx a1 a2 a3 r2).2.2.2 j]
        rfl
    · push Not at hC
      obtain ⟨l, hl, d⟩ := hC
      refine coupled_all fun r hr _ _ => .inl fun lv => d ?_
      obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases mem_lawWith_pure.1 hr
      have := lv.1 n l ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1,
        by rw [(rest_runs inj g1.cast hx a1 a2 a3 (runs_inside hw)).2.2.2]; rfl, .inl hl⟩
      simp [Shift.D, f.honest, a2, this]
end Gyre.Keyed
