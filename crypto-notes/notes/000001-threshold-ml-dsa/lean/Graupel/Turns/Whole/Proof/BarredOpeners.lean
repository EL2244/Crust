import Graupel.Turns.Whole.Proof.BarredOpenersCount
import Graupel.Turns.Whole.Proof.BarredOpenersSim
/-! # Graupel with tokens: the openers of a session stay hidden until it is open -/
noncomputable section
namespace Graupel.Turns.Whole.Barred.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Turns.Crew
open Graupel.Proof.Text (lazy_of_fixed serve_const serve_then map_then map_twice via_twice)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type}

instance : ∀ c : Sealed.Cell (box F Z C), Countable (c.Ans _) := by rintro (_ | _ | _ | _) <;> infer_instance
theorem fits : (box F Z C).Fits (1 / 2 ^ 384) := by
  refine ⟨inferInstance, fun _ x g g' h => congrArg some (h x (List.mem_singleton_self _)), fun _ x g k c m => ?_⟩
  obtain rfl := List.mem_singleton.1 m
  have card : (Fintype.card Opener : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 384) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 ^ 48 : ℕ) = 2 ^ 384 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
  simp only [update_self, PMF.map_apply, ← card]
  refine le_of_eq ((tsum_eq_single k fun v ne => if_neg ?_).trans ?_)
  · simpa using ne
  · simp
/-- The game's cells may be read in the box. -/
theorem placed (p : Here Bool) : lazy Cells.dist p (fun _ => none) = lazy (Sealed.Cell.dist (box F Z C))
    (p.via fun c => cast (place_ans c) <$> call (place c)) fun _ => none := by
  refine (Moment.tables.1 _ _ _ _ _ _ _ place (fun c => cast (place_ans c)) p (fun c c' e => ?_) fun c => ?_).symm
  · have back (c : Cells) : (match place (F := F) (Z := Z) (C := C) c with
        | .base o (i, rid, a) => .inl (.inl (.wCommit rid a i o)) | .piece n => .inr (.inr n) | .other c => c | .own n => .inr (.inr n)) = c := by
      rcases c with (z | c) | z | n
      · cases z <;> rfl
      all_goals rfl
    rw [← back c, e, back]
  · rcases c with (z | c) | z | n
    · cases z <;> exact PMF.map_id _
    all_goals exact PMF.map_id _
variable {g : (c : Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω}
theorem fixed_placed (p : Here Bool) : fixed g (p.via fun c => cast (place_ans c) <$> call (place c)) = fixed (pull g) p :=
  fixed_via g (fun _ => noDraw_map _ (noDraw_call _)) p
theorem fixed_start : fixed g ((box F Z C).start.via fun z => call (R := Sealed.Cell.Ans _) (Sealed.Cell.other z)) =
    fixed (pull g) (opening F Z C oraCell) := by
  rw [fixed_via g fun _ => noDraw_call _]
  refine only_same (P := fun c => g (.other c) = pull g c) (Only.map (Only.via (P := fun z => g (.other (.inl (.inl z))) = pull g (.inl (.inl z)))
    ?_ fun z e => only_call e)) fun _ e => e
  refine Only.bind ?_ fun _ _ _ _ => trivial
  exact fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩

variable (g) in
def Rel (w : Log (scheme F Z)) (s : Party → State E) (u : Late) (s' : Party → State E) (v : Hid × List Name) : Prop :=
  (∀ i ∈ C, w.Corrupt i) ∧ s = (fun i => fill (names g) (s' i)) ∧ u = v.1.late (names g) ∧ ∃ p held, Inv C p held s' v.1 v.2
variable (guard ω) in
def oraBox (z : Oracle) (s : Party → State E) (v : Hid × List Name) : Sealed.Code (box F Z C) (z.Ans × Hid × List Name) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (answer F Z C z s v.1).serve (Sealed.host _ false guard ω) v.2
variable (guard ω) in
def actBox (r : ℕ) (x : Input) (s : State E) (_ : Party → State E) (v : Hid × List Name) :
    Sealed.Code (box F Z C) ((Output × State E) × Hid × List Name) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (act F Z C r (kind x) s v.1).serve (Sealed.host _ false guard ω) v.2
theorem tied_oracle {w s u s' v} (h : Rel g w s u s' v) (z) : Tied (fun a y => a.1 = y.1.1 ∧ Rel g w s a.2 s' (y.1.2, y.2))
    (fixed (pull g) (Late.answer F C z s u)) (run g guard ω (answer F Z C z s' v.1) v.2) := by
  obtain ⟨bad, rfl, rfl, p, held, h⟩ := h
  obtain ⟨φ, e, k⟩ := tied_answer (g := g) (guard := guard) (ω := ω) h z
  exact ⟨φ, e, fun y m => ⟨(k y m).1, bad, rfl, (k y m).2.1, p, held, (k y m).2.2⟩⟩
theorem tied_step {w s u s' v i r x y} (h : Rel g w s u s' v) (ok : Allowed F Z w i r x) (e : ∀ z, y = .other z → Other z) :
    Tied (fun a z => a.1.1 = z.1.1.1 ∧ Rel g (w.add (.step i r x a.1.1 [])) (update s i a.1.2) a.2 (update s' i z.1.1.2) (z.1.2, z.2))
      (fixed (pull g) (Late.act F Z C guard r y (s i) u)) (run g guard ω (act F Z C r y (s' i) v.1) v.2) := by
  obtain ⟨bad, rfl, rfl, p, held, h⟩ := h
  have id : (s' i).secrets.id = i := by rw [h.secrets, h.ids]
  obtain ⟨φ, e, k⟩ : Tied (After g p s' i) (fixed (pull g) (Late.act F Z C guard r y (fill (names g) (s' i)) (v.1.late (names g))))
      (run g guard ω (act F Z C r y (s' i) v.1) v.2) := by
    rcases y with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | y
    · have := tied_opening (g := g) (guard := guard) (ω := ω) (r := r) h (s₀ := s' i) (by rw [id]) S rid I msg
      rwa [id] at this
    · exact tied_approval h ..
    · exact tied_other h (fun m => ok.1 (bad i m)) (e y rfl)
  refine ⟨φ, e, fun z m => ?_⟩
  obtain ⟨a, b, c, held, d⟩ := k z m
  exact ⟨a, fun j m => List.mem_cons_of_mem _ (bad j m), by rw [b, fill_update], c, p, held, d⟩
theorem Rel.refused {w s u s' v} (h : Rel g w s u s' v) (e) : Rel g (w.add e) s u s' v :=
  ⟨fun j m => List.mem_cons_of_mem _ (h.1 j m), h.2⟩
theorem Rel.same {w s u s' v} (h : Rel g w s u s' v) (i x) : input Z (s i).secrets x = input Z (s' i).secrets x := by rw [h.2.1]; rfl

variable (aim : Aim F Z α) (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α)
/-- The caller on the box, as a mean over the moves of the adversary. -/
theorem caller_val : fixed g ((caller F Z C aim A ω).serve (fun x (s : (box F Z C).Ω × List Name) =>
      (fun y => (y.1, s.1, y.2)) <$> Sealed.host _ false guard s.1 x s.2) (ω, []) >>= fun r => pure r.1) true =
    val (fun x s => fixed g (hosting F Z (oraBox guard ω) (actBox guard ω) x s))
      (fun a c => fixed (pull g) (verdict F Z aim a c.1.log) true) (A ω.1) (ω.2, ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩, []) := by
  rw [serve_const, map_then, caller, serve_then, Proof.Text.then_assoc]
  generalize A ω.1 = q
  generalize ([] : List Name) = b
  generalize ω.2 = c
  generalize (⟨fun _ _ => ∅, [], [], fun _ _ => False⟩ : Hid) = u
  induction q generalizing c u b with
  | ret a =>
    rw [val_ret]
    show fixed g ((up _).serve _ b >>= _) true = _
    have e := run_via (g := g) (guard := guard) (ω := ω) (b := b) false (verdict F Z aim a c.log)
    have n : Only NotName (verdict F Z aim a c.log) := Only.map ((only_true _).via fun y _ => (quiet_ora (.H y)).2)
    rw [only_same n seen_pull] at e
    rw [fixed_bind]
    exact congrArg (fun q : PMF Bool => q true) ((congrArg (PMF.bind · _) e).trans ((PMF.bind_map ..).trans (PMF.bind_pure _)))
  | draw q k ih => rw [val_draw]; exact (bind_true ..).trans (congrArg _ (funext fun y => ih y b c u))
  | ask x k ih =>
    rw [val_ask]
    show fixed g ((hosting F Z _ _ x (c, u) >>= _).serve _ b >>= _) true = _
    rw [serve_then, Proof.Text.then_assoc, hosting_serve, map_then, fixed_bind, bind_true]
    exact congrArg _ (funext fun y => ih y.1 y.2.2.2 y.2.1 y.2.2.1)
theorem rel_first {w s} (h : Fresh F Z C w s) : Rel g w s Late.start s (⟨fun _ _ => ∅, [], [], fun _ _ => False⟩, []) := by
  obtain ⟨e, share, s1, K, rfl⟩ := h
  refine ⟨fun i m => ?_, rfl, by simp [Hid.late, Crew.Late.start], fun i => _, fun _ => none, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => nofun, nofun, fun _ _ => False.elim, fun _ _ => nofun⟩
  rw [Log.Corrupt, e]; exact List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩
theorem late_eq (guard : Bool) : (late F Z C aim guard).chance A = (Sealed.game (box F Z C) false guard).chance (caller F Z C aim A) := by
  rw [late, gameOf, Sealed.game, chance_on, chance_on, placed (F := F) (Z := Z) (C := C)]
  refine congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => ?_) (lazy_of_fixed _ fun g => ?_)) <;>
    rw [fixed_placed, play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, fixed_map, fixed_start, avg_map, avg_map] <;>
    refine avg_le_avg fun ω m => ?_ <;> simp only [Function.comp] <;> rw [caller_val, fixed_run _ _ fun a (c : Conf F Z × Late) => verdict F Z aim a c.1.log] <;>
    have first := rel_first (g := g) (mem_fixed (leaves_opening F Z C _) _ ω m).1
  · refine val_le_rel (fun c d => c.1.log = d.1.log ∧ Rel g c.1.log c.1.state c.2 d.1.state d.2) (fun a c d h => by rw [h.1])
      (hosting_le F Z _ g (Rel g) (fun _ _ _ _ _ i x h _ => h.same i x) (fun _ _ _ _ _ z h => ?_) (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _)
        fun _ _ _ _ _ _ _ _ _ h ok e => ?_) _ _ _ ⟨rfl, first⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).left _ fun _ _ => id
    · rw [actBox, fixed_map]; exact (tied_step h ok fun _ => kind_noSign).left _ fun _ _ => id
  · refine val_le_rel (fun d c => d.1.log = c.1.log ∧ Rel g d.1.log c.1.state c.2 d.1.state d.2) (fun a c d h => by rw [h.1])
      (hosting_le F Z g _ (fun w s' v s u => Rel g w s u s' v) (fun _ _ _ _ _ i x h _ => (h.same i x).symm) (fun _ _ _ _ _ z h => ?_)
        (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _) fun _ _ _ _ _ _ _ _ _ h ok e => ?_) _ _ _ ⟨rfl, first⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).right _ fun _ _ k => ⟨k.1.symm, k.2⟩
    · rw [actBox, fixed_map]; exact (tied_step h ok fun _ => kind_noSign).right _ fun _ _ k => ⟨k.1.symm, k.1 ▸ k.2⟩
end Graupel.Turns.Whole.Barred.Hidden
namespace Graupel.Turns.Whole.Barred
open Hidden Crew
theorem openers : Openers := fun near _ F Z C _ aim A qH M h => by
  have := (near (box F Z C) (1 / 2 ^ 384) (caller F Z C aim A) _ (by positivity) fits (few_caller aim h)).2
  rw [late_eq aim A, late_eq aim A]
  refine this.trans_eq ?_
  rw [show (2 : ℝ) ^ 384 = 2 ^ 383 * 2 from pow_succ ..]
  generalize (2 : ℝ) ^ 383 = y
  push_cast; ring
end Graupel.Turns.Whole.Barred
