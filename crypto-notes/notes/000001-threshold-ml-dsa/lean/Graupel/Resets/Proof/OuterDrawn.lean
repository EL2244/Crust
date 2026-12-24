import Graupel.Proof.Top.OutMu
import Graupel.Proof.Top.OutOwes
import Graupel.Resets.Proof.OuterBase
/-! # Graupel under copies: one coin opener from two points -/
noncomputable section
namespace Graupel.Resets.Upper
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (Game Tab avg lazy_ask_some lazy_ask_none)
open Common.Hop.Made (rest rest_eq rest_zero avg_mem)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc serve_then serve_kept leaves_via leaves_then leaves_serve lazy_of_fixed)
open Graupel.Out (Uses Slot runOwes stageOf step_fine deal_eq)
open Graupel.Out.Mu (fst_logger)
open Graupel.Falls.Mirror (leaves_fixed)
open scoped ENNReal

/-! ## Equal marks among few points, each of which may be read many times -/
section
variable {Z D α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (w : Z → Bool) (mark : (z : Z) → V z → D) (m : ℕ) (c : ℝ≥0∞)
/-- What the points to come can still cost. -/
def owed (l : Hop.Seen V) : ℝ≥0∞ := if m < #l.toFinset then 0 else if Hop.Apart mark l then rest m c #l.toFinset else 1
theorem owed_new {z : Z} (hc : ∀ d, (ν z).map (mark z) d ≤ c) {l : Hop.Seen V} (new : ∀ y, ⟨z, y⟩ ∉ l) :
    avg (ν z) (fun y => owed mark m c (⟨z, y⟩ :: l)) ≤ owed mark m c l := by
  have card (y : V z) : #(⟨z, y⟩ :: l).toFinset = #l.toFinset + 1 := by
    rw [List.toFinset_cons, card_insert_of_notMem fun h => new y (List.mem_toFinset.1 h)]
  by_cases lt : #l.toFinset < m
  swap
  · exact (avg_le_avg fun y _ => (if_pos (by rw [card]; omega)).le).trans ((avg_const ..).trans_le zero_le)
  rw [owed, if_neg (by omega)]
  by_cases a : Hop.Apart mark l
  swap
  · rw [if_neg a]
    refine (avg_le_avg fun y _ => ?_).trans (avg_const ..).le
    rw [owed, if_neg (by rw [card]; omega), if_neg fun h => a fun x u x' u' => h x (List.mem_cons_of_mem _ u) x' (List.mem_cons_of_mem _ u')]
  let L := l.dedup.map fun e => mark e.1 e.2
  have mem {e} (h : e ∈ l) : mark e.1 e.2 ∈ L := List.mem_map.2 ⟨e, List.mem_dedup.2 h, rfl⟩
  rw [if_pos a, rest_eq c lt]
  refine (avg_le_avg (F' := fun y => (if mark z y ∈ L then 1 else 0) + rest m c (#l.toFinset + 1)) fun y _ => ?_).trans ?_
  · rw [owed, if_neg (by rw [card]; omega), card]
    by_cases hit : mark z y ∈ L
    · rw [if_pos hit]
      split_ifs
      exacts [le_add_self, le_self_add]
    · rw [if_pos]; · exact le_add_self
      intro x u x' u' e
      rcases List.mem_cons.1 u with rfl | u <;> rcases List.mem_cons.1 u' with rfl | u'
      exacts [rfl, (hit (e ▸ mem u')).elim, (hit (e ▸ mem u)).elim, a x u x' u' e]
  · rw [Hops.Tool.Hyb.avg_add, avg_const]
    refine add_le_add (le_of_eq_of_le (avg_map (ν z) (mark z) fun d => if d ∈ L then 1 else 0).symm
      ((avg_mem _ hc L).trans_eq ?_)) le_rfl
    rw [List.length_map, List.card_toFinset]
/-- At most m watched points are read, and two of them have one mark. -/
theorem few_points (hc : ∀ z, w z → ∀ d, (ν z).map (mark z) d ≤ c) (p : Prog Z V α) (l : Hop.Seen V) (T : Tab V)
    (tie : ∀ z y, ⟨z, y⟩ ∈ l ↔ w z ∧ T z = some y) : lazy ν ((fun r => decide (#(r.2.map (·.1)).toFinset ≤ m ∧ ¬ Hop.Apart mark r.2)) <$>
      p.serve (logger w) l) T true ≤ owed mark m c l := by
  induction p generalizing l T with
  | ret a =>
    show PMF.pure (decide (#(l.map (·.1)).toFinset ≤ m ∧ ¬ Hop.Apart mark l)) true ≤ _
    by_cases h : #(l.map (·.1)).toFinset ≤ m ∧ ¬ Hop.Apart mark l
    swap; · simp [h]
    have card : #(l.map (·.1)).toFinset = #l.toFinset := by
      rw [show (l.map (·.1)).toFinset = l.toFinset.image (·.1) by ext; simp]
      refine card_image_of_injOn ?_
      rintro ⟨z, y⟩ u ⟨_, y'⟩ u' rfl
      exact congrArg _ (Option.some.inj (((tie z y).1 (List.mem_toFinset.1 u)).2.symm.trans ((tie z y').1 (List.mem_toFinset.1 u')).2))
    rw [owed, if_neg (by omega), if_neg h.2]
    exact PMF.coe_le_one ..
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b l T tie).trans (avg_const ..).le)
  | ask z k ih =>
    show lazy ν (.ask z fun y => _ <$> (k y).serve (logger w) (if w z then ⟨z, y⟩ :: l else l)) T true ≤ _
    cases h : T z with
    | some v =>
      rw [lazy_ask_some _ h]
      split_ifs with hw
      swap; · exact ih v l T tie
      have old := (tie z v).2 ⟨hw, h⟩
      have same {e} : e ∈ ⟨z, v⟩ :: l ↔ e ∈ l := List.mem_cons.trans (or_iff_right_of_imp fun u => u ▸ old)
      refine (ih v _ T fun z' y => same.trans (tie z' y)).trans_eq ?_
      have apart : Hop.Apart mark (⟨z, v⟩ :: l) ↔ Hop.Apart mark l := by simp only [Hop.Apart, same]
      simp only [owed, apart, List.toFinset_cons, insert_eq_of_mem (List.mem_toFinset.2 old)]
    | none =>
      have new (y) : ⟨z, y⟩ ∉ l := fun u => nomatch h.symm.trans ((tie z y).1 u).2
      rw [lazy_ask_none _ h, bind_true]
      split_ifs with hw
      · refine (avg_le_avg fun v _ => ih v _ _ fun z' y => ?_).trans (owed_new ν mark m c (hc z hw) new)
        by_cases e : z' = z
        · subst e; simp [new, hw, eq_comm]
        · simp [e, tie]
      · refine (avg_le_avg fun v _ => ih v l _ fun z' y => ?_).trans (avg_const ..).le
        by_cases e : z' = z
        · subst e; simp [new, hw]
        · simp [e, tie]
end

/-! ## The points of coin openers -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) {α : Type}
/-- The cells that hold coin openers, and their values. -/
def opens : Cell → Bool | .inr (_, .coins _ _ .coinOpener _) => true | _ => false
def opener : (z : Cell) → z.Ans → Opener | .inr (_, .coins _ _ .coinOpener _), y => y | _, _ => 0
def spot (a : Party × Seed × Context) : Cell := .inr ((a.1, a.1), .coins a.1 a.2.1 .coinOpener a.2.2)
/-- The point that a start reads. -/
def source (s : State E) (x : Start) : Party × Seed × Context := (x.party, x.string, ⟨F.hash (.task s.secrets.handle x.task), 0, 0⟩)
theorem begin_drawn (s : State E) (x : Start) (e : s.secrets.id = x.party) (c : x.party ∉ C) (n l) :
    Leaves (fun r => (r.1.2.drawn = n.drawn ∧ r.2 = l) ∨ r.1.1.1 ≠ .refused ∧ ∃ o, r.1.2.drawn = (source F s x, o) :: n.drawn ∧
      r.2 = ⟨spot (source F s x), o⟩ :: l) (((begin s x).serve (noting F C s.secrets) n).serve (logger opens) l) := by
  obtain ⟨i, string, t⟩ := x
  obtain rfl : s.secrets.id = i := e
  have one (y n) : noting F C s.secrets (.prf s.secrets.id y) n = (fun v => (v, n.after (.prf s.secrets.id y) v)) <$>
      call (Sum.inr ((s.secrets.id, s.secrets.id), y)) := by
    simp only [noting, answers, keyed, if_neg c]; rw [min_self, max_self]
  unfold begin; dsimp only; split_ifs
  swap; · exact .inl ⟨rfl, rfl⟩
  show Leaves _ ((noting F C s.secrets (.prf s.secrets.id _) _ >>= _).serve _ _)
  rw [one]
  exact fun o _ => .inr ⟨nofun, o, rfl, rfl⟩
theorem uses_quiet {p : Code E α} {S : Set Slot} {P} (h : Uses p S P) (hS : ∀ t ∈ S, t.2.1 ≠ .coinOpener) (q n l) :
    Leaves (fun r => r.1.2.drawn = n.drawn ∧ r.2 = l) ((p.serve (noting F C q) n).serve (logger opens) l) := by
  induction p generalizing S n with
  | ret a => exact ⟨rfl, rfl⟩
  | draw _ f ih => exact fun b => ih b (h b) hS n
  | ask x f ih =>
    show Leaves _ ((noting F C q x n >>= fun r => (f r.1).serve _ r.2).serve (logger opens) l)
    rw [serve_then]
    refine leaves_bind (P := fun r => r.1.2.drawn = n.drawn ∧ r.2 = l) ?_ fun r e => ?_
    · rcases x with z | _ | ⟨j, _ | _ | ⟨_, _, u, _⟩⟩
      · cases z <;> exact fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      all_goals simp only [noting, answers, keyed]
      · split_ifs; exacts [⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]
      · split_ifs; exacts [⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]
      cases u <;> first | exact (hS _ (h.1 _ rfl) rfl).elim | (split_ifs; exacts [⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩])
    · rw [e.2, ← e.1]
      exact ih _ (h.2 _) (fun t m => hS t m.1) _
theorem step_quiet (s : State E) (r x) (h : ∀ t, x ≠ .start t) (q n l) :
    Leaves (fun r => r.1.2.drawn = n.drawn ∧ r.2 = l) (((step s r x).serve (noting F C q) n).serve (logger opens) l) := by
  obtain ⟨S, src, uses⟩ := step_fine (s := s) (r := r) x fun _ => h
  refine uses_quiet F C uses (fun t m e => ?_) q n l
  have owes : runOwes (s.run r) t := (src t m).resolve_left id
  have zero : stageOf t.2.1 = 0 := by rw [e]; rfl
  cases e' : s.run r <;> rw [e'] at owes <;> first | exact owes | (have := owes.2; omega)
/-- Each noted opener is in the log, and each point of the log belongs to the start of a process. -/
def Owned (w : World E) (n : Notes E) (l : Hop.Seen Cell.Ans) : Prop :=
  (∀ a ∈ n.drawn, ⟨spot a.1, a.2⟩ ∈ l) ∧ ∀ e ∈ l, ∃ x ∈ w.procs.map (·.start), e.1 = spot (source F (w.dealt x.party) x)
theorem code_owned {w : World E} (ids : ∀ i, (w.dealt i).secrets.id = i) (x : Move) (hx : ¬ x.isOracle) {n l} (h : Owned F w n l) :
    Leaves (fun r => Owned F r.1.1.2 r.1.2 r.2) (((code C x w).serve (noting F C (who x w)) n).serve (logger opens) l) := by
  have more (q) : Owned F { w with procs := w.procs ++ [q] } n l := ⟨h.1, fun e m => (h.2 e m).imp fun x u =>
    ⟨by rw [List.map_append]; exact List.mem_append_left _ u.1, u.2⟩⟩
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact (hx rfl).elim
  · simp only [code, who]
    split_ifs with c
    · exact h
    rw [Text.serve_map, Text.serve_map]
    refine leaves_then (begin_drawn F C _ x (ids _) c n l) ?_
    rintro r (⟨a, b⟩ | ⟨ok, o, a, b⟩)
    · simp only [Owned, a, b]
      split_ifs
      exacts [h, more _]
    · simp only [Owned, a, b, if_neg ok, List.forall_mem_cons]
      exact ⟨⟨List.mem_cons_self, fun a m => List.mem_cons_of_mem _ (h.1 a m)⟩, ⟨x, by simp, rfl⟩, (more _).2⟩
  · simp only [code]
    cases w.procs[p]?
    exacts [h, more _]
  · simp only [code, who]
    cases e : w.procs[p]? with
    | none => exact h
    | some q =>
      dsimp only
      split_ifs with t
      swap; · exact h
      rw [Text.serve_map, Text.serve_map]
      refine leaves_then (step_quiet F C q.state r x (by rintro _ rfl; exact t) _ n l) fun y u => ?_
      have same : (w.procs.set p (q.after r x y.1.1)).map (·.start) = w.procs.map (·.start) := by
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
        rw [List.map_set, after_start, ← List.map_set, List.set_getElem_self]
      simp only [Owned, u.1, u.2, same]
      exact h
/-- The invariant of the run. -/
def Sound (s : Real E) (l : Hop.Seen Cell.Ans) : Prop :=
  ∃ d, (∀ i, (d i).secrets.id = i) ∧ Tidy C d s.world ∧ Owned F s.world s.notes l
theorem host_sound (x s l) (h : Sound F C s l) : Leaves (fun r => Sound F C r.1.2 r.2) ((host F C x s).serve (logger opens) l) := by
  by_cases hx : x.isOracle
  · cases x <;> first | exact fun _ => h | cases hx
  obtain ⟨d, ids, tidy, own⟩ := h
  rw [host_eq, hosting_code C _ _ x hx, map_twice, Text.serve_map]
  exact leaves_then (leaves_both (leaves_serve (leaves_serve (code_tidy tidy x) _ _) _ _)
    (code_owned F C (tidy.dealt ▸ ids) x hx own)) fun _ u => ⟨d, ids, u.1, u.2⟩
theorem first_sound : Leaves (fun r => Sound F C r.1.2 r.2) ((first F T N C).serve (logger opens) []) := by
  obtain ⟨X, pre, table, own, ids, e⟩ := deal_eq F T N
  rw [first, opening, map_twice, Text.serve_map, Text.serve_via, serve_kept (r := ora) fun _ => rfl, map_twice, e]
  exact leaves_then (leaves_via (leaves_bind (leaves_true _) fun x _ => leaves_map (P := fun d : Table × (Party → State E) =>
    ∀ i, (d.2 i).secrets.id = i) _ fun _ i => ids x i) _) fun d h => ⟨d.2, h, ⟨rfl, nofun⟩, nofun, nofun⟩
theorem Sound.rare {s : Real E} {l} (h : Sound F C s l) (cap : s.world.blocks ≤ 2 ^ 64) (hit : ¬ s.notes.Distinct) :
    #(l.map (·.1)).toFinset ≤ 2 ^ 64 ∧ ¬ Hop.Apart opener l := by
  obtain ⟨-, -, -, drawn, starts⟩ := h
  refine ⟨le_trans (le_trans (card_le_card (t := (s.world.procs.map (·.start)).toFinset.image fun x =>
    spot (source F (s.world.dealt x.party) x)) fun z m => ?_) card_image_le) (le_trans ?_ cap), fun apart => hit fun a u b u' e => ?_⟩
  · obtain ⟨e, u, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    obtain ⟨x, v, e'⟩ := starts e u
    exact mem_image.2 ⟨x, List.mem_toFinset.2 v, e'.symm⟩
  · rw [card_eq_sum_ones]
    exact sum_le_sum fun x _ => Nat.mul_pos (Nat.succ_pos _) (lt_max_of_lt_left Nat.one_pos)
  · have eq := apart _ (drawn a u) _ (drawn b u') e
    simp only [spot, Sum.inr.injEq, Prod.mk.injEq, PrfInput.coins.injEq] at eq
    exact Prod.ext eq.2.1 (Prod.ext eq.2.2.1 eq.2.2.2.2)
set_option exponentiation.threshold 400 in
/-- At most 2 ^ 64 points of coin openers are read, and two of them have one value. -/
theorem few_openers (p : Prog Cell Cell.Ans α) : lazy Cell.dist ((fun r => decide (#(r.2.map (·.1)).toFinset ≤ 2 ^ 64 ∧
    ¬ Hop.Apart opener r.2)) <$> p.serve (logger opens) []) (fun _ => none) true ≤ .ofReal (1 / 2 ^ 257) := by
  have hc (z : Cell) (h : opens z) (d) : (Cell.dist z).map (opener z) d ≤ .ofReal (1 / 2 ^ 384) := by
    rcases z with _ | ⟨_, _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;> try cases h
    show (unif Seed).map id d ≤ _
    rw [PMF.map_id, PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  refine le_trans (b := owed opener (2 ^ 64) (.ofReal (1 / 2 ^ 384)) [])
    (by convert few_points Cell.dist opens opener (2 ^ 64) _ hc p [] (fun _ => none) (by simp)) ?_
  rw [owed, if_neg (by simp), if_pos nofun]
  exact (rest_zero _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by norm_num))
theorem distinct_le (A : Adversary E) : (event F T N C k fun r => r.2.1 ∧ ¬ r.1.2.notes.Distinct).chance A ≤ 1 / 2 ^ 257 := by
  let run := first F T N C >>= fun y => (A y.1).serve (host F C) y.2
  have sound : Leaves (fun r => Sound F C r.1.2 r.2) (run.serve (logger opens) []) := by
    rw [serve_then]
    exact leaves_bind (first_sound F T N C) fun r h => leaves_nested (Sound F C) (host_sound F C) _ _ _ h
  rw [event, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (lazy_of_fixed _ fun g => ?_) (few_openers run))
  rw [play, ← then_assoc]
  conv_lhs => rw [show (first F T N C >>= _) = run from rfl, ← fst_logger opens run [], map_then]
  rw [fixed_bind, fixed_map, bind_true, show ∀ (p : PMF _) φ, p.map φ = p.bind fun r => PMF.pure (φ r) from fun _ _ => rfl, bind_true]
  exact avg_le_avg fun r m => event_state F C k g _ _ _ _ fun u e ok h => by
    convert (leaves_fixed g sound r m).rare F C (ok h.1).2.1 (by simpa only [e] using h.2)
end Graupel.Resets.Upper
