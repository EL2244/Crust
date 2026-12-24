import Refine.RangeKeys.Proof.Game.Requests
import Refine.RangeKeys.Proof.Game.Win
import Refine.RangeKeys.Proof.Game.Rules
import RangeKeys.Main
/-! # A forgery is carried to the model -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}
open Refine.Nilas.Code (fixed_bind serve_bind via_bind)
open MeasureTheory

theorem all_match (h : Ready T a k grp) : ∀ x, Matches T a k grp x
  | .point _ => matches_point _ | .sign .. => matches_sign _ _ | .guess _ => matches_guess _
  | .ask κ l c => matches_ask h fun s L m rel _ hl R => by
    cases c with
    | hello => exact request_hello rel hl
    | join => exact request_join h rel hl ..
    | _ => exact request_later h rel hl nofun nofun
/-- A failed link stays failed. -/
theorem unsound_stays (x : Move Y) {s : State Y} (h : ¬ s.sound) : Leaves (fun u => ¬ u.2.sound) (host T a k grp x s) := by
  cases x with
  | point => exact h
  | guess => exact fun c => h c.1
  | sign => simp only [host]; split; exacts [fun _ => h, h]
  | ask κ l c =>
    simp only [host]; split
    · exact h
    intro R
    show Leaves _ (Option.elim _ _ _)
    refine (?_ : ∀ o : Option (Proc × Told), Leaves _ (o.elim _ _)) _
    intro o
    cases o with
    | none => exact h
    | some y =>
      simp only [Option.elim, closes]; split
      · exact h
      unfold signed; split
      · intro σ; cases σ <;> exact fun c => h c.1
      · exact fun c => h c.1
theorem leaves_fixed {α : Type} {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) :
    ∀ u ∈ (Common.fixed (fun _ => ()) p).support, P u := by
  induction p with
  | ret a => exact fun u hu => (PMF.mem_support_pure_iff ..).1 hu ▸ h
  | draw l c ih => exact fun u hu => let ⟨b, _, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu; ih b (h b) u hu
  | ask x => exact x.elim
theorem unsound_run {α : Type} (p : Prog (Move Y) Move.Reply α) {s : State Y} (h : ¬ s.sound) :
    Leaves (fun u => ¬ u.2.sound) (p.serve (host T a k grp) s) := by
  induction p generalizing s with
  | ret => exact h
  | draw l c ih => exact fun b => ih b h
  | ask x c ih =>
    have : ∀ q : Prog Empty (fun _ => Unit) (x.Reply × State Y), Leaves (fun u => ¬ u.2.sound) q →
        Leaves (fun u => ¬ u.2.sound) (q.bind fun r => (c r.1).serve (host T a k grp) r.2) := fun q hq => by
      induction q with
      | ret r => exact ih r.1 hq
      | draw l e ih' => exact fun b => ih' b (hq b)
      | ask z => exact z.elim
    exact this _ (unsound_stays x h)
theorem run_matches (h : Ready T a k grp) {α : Type} (p : Prog (Move Y) Move.Reply α) : ∀ s L m, Rel T a k s L m →
    Coupled (Ends T a k) 1 0 (Common.fixed (fun _ => ()) (p.serve (host T a k grp) s))
      (served T a k (p.serve (relay a fun i => (k i).1) L) m) := by
  have off : ∀ (p : Prog (Move Y) Move.Reply α) s q, ¬ s.sound →
      Coupled (Ends T a k) 1 0 (Common.fixed (fun _ => ()) (p.serve (host T a k grp) s)) q := fun p s q n F F' _ hF => by
    rw [one_mul, add_zero]
    refine mean_le _ fun u hu => ?_
    rw [← mean_const q (F u)]
    exact mean_mono q fun b _ => hF u b (.inl (leaves_fixed (unsound_run p n) u hu))
  induction p with
  | ret x => exact fun s L m r => by erw [served_pure]; exact .pure (.inr ⟨rfl, r⟩)
  | draw l c ih =>
    intro s L m r
    rw [show served T a k (Prog.serve _ (.draw l c) L) m = l.bind fun b => served T a k ((c b).serve _ L) m from PMF.map_bind ..]
    exact ((Coupled.refl l).bind fun b b' e => by subst e; exact ih b s L m r).mono (fun _ _ r => r) (by simp) (by simp)
  | ask x c ih =>
    intro s L m r
    by_cases snd : s.sound
    swap
    · exact off _ s _ snd
    have e : served T a k (Prog.serve (relay a fun i => (k i).1) (.ask x c) L) m = (onModel T a k x (L, m)).bind fun v =>
        served T a k ((c v.1).serve (relay a fun i => (k i).1) v.2.1) v.2.2 := by
      simp only [served, onModel, Prog.serve, serve_bind, fixed_bind, PMF.map_bind, PMF.bind_map, comp_def]
    rw [e, Prog.serve, fixed_bind]
    refine ((all_match h x s L m r snd).bind (k₂ := 1) (ε₂ := 0) fun u v uv => ?_).mono (fun _ _ r => r) (by simp) (by simp)
    rcases uv with n | ⟨e1, e2⟩
    · exact off _ _ _ n
    · rw [← e1]; exact ih u.1 u.2 v.2.1 v.2.2 e2

theorem game_le (hY : Y.Ok) (E) (A : Adversary Y) (T : Table Y.sam) :
    Common.fixed (fun _ => ()) ((·.1) <$> game T A) True ≤
      Common.fixed T (Ending.Broken <$> _root_.RangeKeys.Full.game (toFull E A)) True +
        Common.fixed (fun _ => ()) ((¬ ·.2) <$> game T A) True := by
  rw [← mean_ind_true, ← mean_ind_true, ← mean_ind_true]
  have seq : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β), p >>= f = p.bind f := fun _ _ => rfl
  have map : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → β), f <$> p = p.bind fun x => .ret (f x) := fun _ _ => rfl
  have drawn : ∀ {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : PMF α), Common.fixed g (sample p) = p := fun _ _ => PMF.bind_pure _
  have keys : ∀ {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (n : ℕ) (p : Prog Q R (Bytes × Y.SK)), Common.fixed g p = Y.keygen →
      Common.fixed g (each n fun _ => p) = each n fun _ => Y.keygen := fun g n p e => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [each, seq, fixed_bind, e, ih]; rfl
  have k1 := keys (fun _ : Empty => ()) Y.n _ (drawn _ _)
  have k2 := keys T Y.n ((sample Y.keygen : P _).via fun x => _root_.RangeKeys.Full.read (.h x)) (drawn _ _)
  simp only [game, _root_.RangeKeys.Full.game, toFull, seq, map, fixed_bind, mean_bind, serve_bind, drawn, k1, k2]
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun k hk => ?_
  have sup : ∀ (n : ℕ) (k : Fin n → Bytes × Y.SK), k ∈ (each n fun _ => Y.keygen : PMF _).support → ∀ i, k i ∈ Y.keygen.support :=
    fun n => by
    induction n with
    | zero => exact fun _ _ i => i.elim0
    | succ n ih =>
      intro k hk
      obtain ⟨x, hx, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
      obtain ⟨y, hy, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
      rw [(PMF.mem_support_pure_iff ..).1 hk]
      exact Fin.cases hx (ih y hy)
  obtain ⟨r, e, hr⟩ := group_made hY a k (sup _ k hk)
  rw [e]
  have ret : ∀ {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (x : α), Common.fixed g (.ret x) = PMF.pure x := fun _ _ => rfl
  have ret' : ∀ {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (x : α), Common.fixed g (pure x) = PMF.pure x := fun _ _ => rfl
  cases r with
  | Err => simp [ret, ret']
  | Ok grp =>
    have h : Ready T a k grp := ⟨hY, hr grp rfl⟩
    have c := run_matches h (A (a, fun i => (k i).1)) ⟨⟨fun _ _ => .idle, [], fun _ => none⟩,
      fun _ _ => ⟨fun _ => [], fun _ => none, [], [], fun _ => none, []⟩, [], True, False, []⟩ ⟨fun _ _ => .idle, [], fun _ => none⟩ (.empty, ∅)
      ⟨id, rfl, rfl, nofun, fun _ _ _ => nofun, fun _ _ _ => ⟨rfl, rfl⟩, nofun, fun _ _ _ => [], fun _ _ _ =>
        ⟨trivial, ⟨id, id, fun _ => rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, rfl, trivial, nofun, fun _ => nofun, fun _ => rfl,
          fun ⟨_, e⟩ => absurd rfl e⟩⟩
    simp only [fixed_bind, mean_bind, ret, ret', mean_pure, Prog.serve]
    refine le_trans (mean_mono _ (g' := fun u => ind (Forged T a k grp u.1 u.2 ∧ u.2.sound) + ind (¬ u.2.sound)) fun u _ => ?_) ?_
    · by_cases s : u.2.sound <;> simp [s, ind_le_one]
    rw [mean_add]
    refine add_le_add_left ((c _ (fun v => mean (Common.fixed T ((_root_.RangeKeys.passes a (fun i => (k i).1)
      (v.1.read (groupOf a k) E)).via fun x => _root_.RangeKeys.Full.read (.h x))) fun b => ind (Ending.Broken
        ⟨a, fun i => (k i).1, v.1.read (groupOf a k) E, b, v.2.2.1⟩)) (fun _ => ind_le_one _) fun u v r => ?_).trans_eq ?_) _
    · by_cases w : Forged T a k grp u.1 u.2 ∧ u.2.sound
      · obtain ⟨e1, e2⟩ := r.resolve_left (not_not.2 w.2)
        obtain ⟨w1, w2⟩ := win_carries h e2 E w.1
        rw [← e1, w1, mean_pure, eq_true w, eq_true (show Ending.Broken _ from w2.imp (⟨trivial, ·⟩) (⟨trivial, ·⟩))]
      · simp [w]
    · rw [one_mul, add_zero, served, mean_map]

theorem carried : Carried := fun Y E A hY => by
  refine ⟨?_, fun k n m h => counts E A h⟩
  let _ : ∀ z : Full.Point Y.G (eight Y.sam), MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Full.Point Y.G (eight Y.sam), DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Full.Point Y.G (eight Y.sam), Countable z.Ans := fun z => by cases z <;> infer_instance
  have e := Common.drawn _ _ _ Full.Point.law (Ending.Broken <$> _root_.RangeKeys.Full.game (toFull E A)) ind
  have ms := measurable_fixed (Ending.Broken <$> _root_.RangeKeys.Full.game (toFull E A)) ind
  rw [_root_.RangeKeys.Full.chance, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  refine (lintegral_mono fun T => game_le hY E A T).trans ?_
  simp only [← mean_ind_true (Common.fixed _ (Ending.Broken <$> _))]
  exact (lintegral_add_left ms _).trans_le (add_le_add_left e.ge _)
theorem fits (hY : Y.Ok) {E : Fin Y.G.f ↪ Party Y.G} (hE : ∀ j ∈ Y.C, j ∈ Set.range E) : Y.G.Fit E 0 :=
  ⟨⟨by have := hY.size.1; show 1 ≤ Y.n; omega, hY.size.2⟩, hE, fun pk τ pk' τ' e => by
    simp only [vouchString, Nilas.formatted, List.append_assoc, List.append_cancel_left_eq] at e
    exact (List.append_inj (List.append_inj e (by simp)).2 (by rw [encode_length, encode_length])).1,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem secure : Secure := fun Y E' A E k u n m hY hE hA hk hu hc => by
  obtain ⟨h1, h2⟩ := carried Y E' A hY
  obtain ⟨h3, h4⟩ := h2 k n m fun i => ⟨hk i, (hA i).2⟩
  have cap : (shapeOf Y.sh).nonces ≤ Y.row.cap := hY.shape.2.1.trans (le_of_eq hY.w.2.2.2.2.2.2.2.1)
  have := _root_.RangeKeys.Main.fullAtRowsFew Y.G (eight Y.sam) E 0 (fits hY hE) (draws Y hY) Y.row
    ⟨List.mem_of_find?_eq_some hY.row, rfl, rfl, rfl, rfl, rfl, cap⟩ (toFull E' A) _ _ m u Ending.Broken (fun _ h => h) h3
    (names E' A hA) h4 hu hc
  exact h1.trans ((add_comm ..).trans_le (add_le_add_right (ENNReal.ofReal_le_ofReal this) _))
theorem secureRules : SecureRules := fun Y E' A E W eS μ u n m v hY hE hW hA hv =>
  (carried Y E' A hY).1.trans ((add_comm ..).trans_le (add_le_add_right (ENNReal.ofReal_le_ofReal
    (_root_.RangeKeys.Main.fullUnforgeableFew Y.G (eight Y.sam) E 0 (fits hY hE) (draws Y hY) W eS μ hW (toFull E' A) _ m u _
      Ending.Broken (fun _ h => h) (asks E' A hA) (names E' A hA) (rules E' A hA hv))) _))

end Refine.RangeKeys.Code
