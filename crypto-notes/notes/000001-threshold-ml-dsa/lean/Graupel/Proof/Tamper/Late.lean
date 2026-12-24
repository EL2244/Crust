import Common.Hops.Proof.On
import Common.Hops.Proof.RenyiBase
import Graupel.Proof.UpTool
import Graupel.Statement.Tamper.Layers
open Common.Hop
/-! # Layers that take a change: composition, and the run at a fixed table -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Game Layer Nothing)
open Graupel.Proof.Up (Fix beside Part)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {I Q α I' Q' α' I'' Q'' α'' D D' Z σ τ β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}

/-! ## Runs that agree under a map of states -/
theorem play_abs {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V β} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V β} (φ : τ → σ) (first : f = (fun y => (y.1, φ y.2)) <$> f')
    (host : ∀ x t, h x (φ t) = (fun r => (r.1, φ r.2)) <$> h' x t) (last : ∀ a t, l a (φ t) = l' a t) (A : I → Prog Q R α) :
    play f h l A = play f' h' l' A := by
  rw [play, play, first, bind_map_left]
  refine bind_congr fun y => ?_
  rw [← Common.serve_abs φ (fun x t => (host x t).symm), bind_map_left]
  exact bind_congr fun r => last ..
theorem mm (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> g <$> p = (fun a => f (g a)) <$> p := Functor.map_map ..
theorem mb (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) : f <$> (p >>= g) = p >>= fun a => f <$> g a := _root_.map_bind ..
theorem bm (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : f <$> p >>= g = p >>= fun a => g (f a) := bind_map_left ..
/-- Each call below is marked. -/
def Only (o' : Q' → Bool) : Prog (Q' ⊕ Z) (Two R' V) β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only o' (k b)
  | .ask (.inl x) k => o' x ∧ ∀ r, Only o' (k r)
  | .ask (.inr _) k => ∀ r, Only o' (k r)
theorem Only.bind {o' : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} {f : β → Prog (Q' ⊕ Z) (Two R' V) γ} (h : Only o' p)
    (h' : ∀ b, Only o' (f b)) : Only o' (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
theorem Only.map {o' : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} (f : β → γ) (h : Only o' p) : Only o' (f <$> p) :=
  h.bind fun _ => trivial
theorem only_weigh {o' : Q' → Bool} {k m : ℕ} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k p m) : Only o' p := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2.2 r)⟩, fun r => ih r (h.2 r)]

/-! ## Composition -/
section
variable (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (o' : Q' → Bool) (no : (x : Q) → R x)
  (no' : (x : Q') → R' x) (lost : α') (lost' : α'')
theorem host_live (move : D → L.σ → _) (x : Q) (s : Option Bool × L.σ) (h : s.1.isSome ∨ o x) :
    (late L o no lost move).host (.inl x) s = (fun r => (r.1, s.1, r.2)) <$> L.host x s.2 := if_pos h
theorem host_refused (move : D → L.σ → _) (x : Q) (s : Option Bool × L.σ) (h : ¬ (s.1.isSome ∨ o x)) :
    (late L o no lost move).host (.inl x) s = pure (no x, s) := if_neg h
theorem serve_widen (move : D' → L'.σ → _) {Z₀ : Type} {V₀ : Z₀ → Type} (p : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (b : Option Bool)
    (h : b.isSome ∨ Only o' p) (t : L'.σ) : (p.via widen).serve ((late L' o' no' lost' move).inner V₀) (b, t) =
      (fun r => (r.1, b, r.2)) <$> p.serve (L'.inner V₀) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c (h.imp_right (· c)) t)
  | ask y k ih =>
    rcases y with x | z
    · have e := host_live L' o' no' lost' move x (b, t) (h.imp_right (·.1))
      refine (congrArg (fun u => right u >>= _) e).trans ((congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm)))
      exact bind_congr fun r => ih _ (h.imp_right (·.2 _)) _
    · exact congrArg _ (funext fun v => ih v (h.imp_right (· v)) t)
/-- A layer that passes the change on, above a layer that takes it, is one layer that takes it. -/
theorem run_passing {c} (pr : L.Profile o o' c) (first : ∀ i, Only o' (L.first i)) (down : D → D') (move : D → L.σ → _)
    (move' : D' → L'.σ → _) (A) : (late L' o' no' lost' move').run ((passing L o no lost down move).run A) =
      (late (L.comp L') o no lost' fun d s => right (move' (down d) s.2) >>= fun u =>
        (fun r => (u.1, r.1, r.2)) <$> (move d s.1).serve (L'.inner L.V) u.2).run A := by
  rw [← composes]
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option Bool × L.σ × L'.σ =>
    ((s.1.map fun _ => true, s.2.1), s.1, s.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_)
      ((mm ..).trans (mb ..)).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (serve_widen L' o' no' lost' move' _ none (.inr (first _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · by_cases h : b.isSome ∨ o x
      · have only : b.isSome ∨ Only o' (L.host x s) := h.imp_right fun hx =>
          let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _
        have e := host_live (wider L D') o no lost (fun d s => call (Sum.inl (Sum.inr (down d))) >>= fun _ =>
          (true, ·) <$> (move d s).via widen) x (b.map fun _ => true, s) (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans ((congrArg _ ((Common.serve_map ..).trans
          (congrArg _ (serve_widen L' o' no' lost' move' _ b only t)))).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
        refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
      · have e := host_refused (wider L D') o no lost (fun d s => call (Sum.inl (Sum.inr (down d))) >>= fun _ =>
          (true, ·) <$> (move d s).via widen) x (b.map fun _ => true, s) (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans (Eq.symm ?_)
        exact congrArg (_ <$> ·) (if_neg h)
    · cases b
      swap; · rfl
      refine Eq.trans ?_ ((mm ..).trans (mb ..)).symm
      refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ?_)
      refine (congrArg (_ <$> ·) ((congrArg (· >>= _) (right_map ..)).trans (bm ..))).trans ((mb ..).trans ?_)
      refine bind_congr fun u => (congrArg _ ((Common.serve_map ..).trans (congrArg _
        (serve_widen L' o' no' lost' move' _ (some u.1) (.inl rfl) _)))).trans ?_
      refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    cases b
    · rfl
    refine (congrArg (· >>= _) ((Common.serve_map ..).trans (congrArg _
      (serve_widen L' o' no' lost' move' _ (some _) (.inl rfl) _)))).trans ?_
    refine Eq.trans ?_ (mb ..).symm
    exact (congrArg (· >>= _) (mm ..)).trans ((bm ..).trans (bind_congr fun r => right_map ..))
/-- A layer that takes the change, above a layer whose last step makes no call and keeps a loss. -/
theorem run_late (ends : α' → L'.σ → α'') (quiet : ∀ a t, L'.last a t = pure (ends a t)) (keeps : ∀ t, ends lost t = lost')
    (move : D → L.σ → _) (A) : L'.run ((late L o no lost move).run A) =
      (late (L.comp L') o no lost' fun d s => (fun r => (r.1.1, r.1.2, r.2)) <$> (move d s.1).serve (L'.inner L.V) s.2).run A := by
  rw [← composes]
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option Bool × L.σ × L'.σ => ((s.1, s.2.1), s.2.2))
    ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · by_cases h : b.isSome ∨ o x
      · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (host_live L o no lost move x (b, s) h)).trans
          ((congrArg _ (Common.serve_map ..)).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
        refine (mm ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
      · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (host_refused L o no lost move x (b, s) h)).trans (Eq.symm ?_)
        exact congrArg (_ <$> ·) (if_neg h)
    · cases b
      swap; · rfl
      refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_))
      exact (mm ..).trans (mm ..)
  · obtain ⟨b, s, t⟩ := s
    rcases b with _ | b
    · exact congrArg right ((quiet ..).trans (congrArg _ (keeps t)))
    refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    refine bind_congr fun r => ?_
    simp only [quiet]
    cases b
    exacts [congrArg Prog.ret (keeps _), rfl]
end

/-! ## The run at a fixed table -/
/-- The program after the first change: a later change gets the empty reply. -/
def erase (p : Prog (Q ⊕ D) (Named R D) α) : Prog Q R α := p.via fun | .inl x => call x | .inr _ => pure ()
/-- The value of a program whose calls before the change get the answers a, where Φ gives the value of the rest. -/
def upto (a : (x : Q) → R x) (Φ : D → Prog Q R α → ℝ≥0∞) : Prog (Q ⊕ D) (Named R D) α → ℝ≥0∞
  | .ret _ => 0
  | .draw p f => avg p fun b => upto a Φ (f b)
  | .ask (.inl x) f => upto a Φ (f (a x))
  | .ask (.inr d) f => Φ d (erase (f ()))
section
variable {a : (x : Q) → R x} {Φ Ψ : D → Prog Q R α → ℝ≥0∞} (p : Prog (Q ⊕ D) (Named R D) α)
theorem upto_le {c e : ℝ≥0∞} (h : ∀ d q, Φ d q ≤ c * Ψ d q + e) : upto a Φ p ≤ c * upto a Ψ p + e := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih =>
    refine (Hyb.avg_mono _ ih).trans_eq ?_
    rw [Hyb.avg_add, Hyb.avg_const]
    exact congrArg (· + e) ((tsum_congr fun _ => mul_left_comm ..).trans ENNReal.tsum_mul_left)
  | ask y f ih => rcases y with x | d; exacts [ih _, h ..]
theorem upto_mono (h : ∀ d q, Φ d q ≤ Ψ d q) : upto a Φ p ≤ upto a Ψ p := by
  simpa using upto_le p (c := 1) (e := 0) fun d q => by simpa using h d q
/-- A draw that the answers do not read may come after the change. -/
theorem upto_avg (μ : PMF β) (Φ : β → D → Prog Q R α → ℝ≥0∞) :
    avg μ (fun k => upto a (Φ k) p) = upto a (fun d q => avg μ fun k => Φ k d q) p := by
  induction p with
  | ret b => exact Hyb.avg_const ..
  | draw q f ih => exact (Hyb.avg_comm ..).trans (congrArg _ (funext ih))
  | ask y f ih => rcases y with x | d; exacts [ih _, rfl]
end
/-- A game at a fixed table that takes a change. -/
abbrev _root_.Graupel.Proof.Up.Fix.late (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → M.σ → PMF (Bool × M.σ)) :
    Fix I (Named R D) α where
  σ := Option Bool × M.σ
  first := M.first.map fun y => (y.1, none, y.2)
  host
    | .inl x, s => if s.1.isSome ∨ o x then (M.host x s.2).map fun r => (r.1, s.1, r.2) else .pure (no x, s)
    | .inr d, s => if s.1.isSome then .pure ((), s) else (mv d s.2).map fun t => ((), some t.1, t.2)
  fin a s := if s.1 = some true then M.fin a s.2 else 0
theorem fix_late (Γ : Game I R α) (o no) (move : D → Γ.σ → _) (g) :
    Game.fix (late Γ o no false move) g = (Γ.fix g).late o no fun d s => fixed g (raise (move d s)) := by
  unfold Game.fix Proof.Up.Fix.on Proof.Up.Fix.late
  congr 1
  · exact (congrArg _ (raise_map ..)).trans (fixed_map ..)
  · funext x s
    rcases x with x | d <;> simp only [late] <;> split_ifs <;>
      first | rfl | exact (congrArg _ (raise_map ..)).trans (fixed_map ..)
  · funext a s
    obtain ⟨_ | b, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    refine (congrArg (fixed g · true) (raise_map ..)).trans ((congrArg (· true) (fixed_map ..)).trans ((map_true ..).trans ?_))
    cases b
    · simp [indB, Hyb.avg_const]
    · exact Hyb.avg_ind _
/-- The places of the oracles are those of the game. -/
def _root_.Graupel.Proof.Up.Part.late {Γ : Game I R α} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (o no) (move : D → Γ.σ → _) :
    Part (late Γ o no false move) ν := ⟨P.e, P.m, P.inj, P.law⟩
section
variable (M : Fix I R α) (o : Q → Bool) (no : (x : Q) → R x) (mv : D → M.σ → PMF (Bool × M.σ))
/-- The value of the rest, from a state after the change. -/
def after (q : Prog Q R α) (u : Bool × M.σ) : ℝ≥0∞ := if u.1 then val M.host M.fin q u.2 else 0
theorem val_live (p) (b : Bool) (s : M.σ) :
    val (M.late o no mv).host (M.late o no mv).fin p (some b, s) = after M (erase p) (b, s) := by
  induction p generalizing s with
  | ret a => cases b <;> simp [after, erase, Proof.Up.Fix.late, Prog.via]
  | draw q f ih =>
    rw [val_draw, funext fun c => ih c s]
    cases b
    exacts [Hyb.avg_const .., (val_draw ..).symm]
  | ask y f ih =>
    rw [val_ask]
    rcases y with x | d
    · have e : (M.late o no mv).host (.inl x) (some b, s) = (M.host x s).map fun r => (r.1, some b, r.2) := rfl
      rw [e]
      refine (Hyb.avg_map ..).trans ?_
      rw [funext fun r : R x × M.σ => ih r.1 r.2]
      cases b
      exacts [Hyb.avg_const .., (val_ask M.host M.fin x (fun r => erase (f r)) s).symm]
    · exact (avg_pure ..).trans (ih ..)
theorem val_change (d : D) (f) (s : M.σ) : val (M.late o no mv).host (M.late o no mv).fin (.ask (.inr d) f) (none, s) =
    avg (mv d s) (after M (erase (f ()))) :=
  (val_ask ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun _ => val_live ..)))
theorem val_early {a : (x : Q) → R x} {s : M.σ} (ora : ∀ x, o x → M.host x s = .pure (a x, s)) (rest : ∀ x, ¬ o x → a x = no x) (p) :
    val (M.late o no mv).host (M.late o no mv).fin p (none, s) = upto a (fun d q => avg (mv d s) (after M q)) p := by
  induction p with
  | ret b => exact val_ret ..
  | draw q f ih => rw [val_draw, funext ih]; rfl
  | ask y f ih =>
    rcases y with x | d
    · rw [val_ask]
      by_cases h : o x
      · refine (congrArg (avg · _) (if_pos (.inr h))).trans ?_
        rw [ora x h, PMF.pure_map, avg_pure]; exact ih _
      · refine (congrArg (avg · _) (if_neg (by simpa using h))).trans ((avg_pure ..).trans ?_)
        rw [← rest x h]; exact ih _
    · exact val_change ..
theorem worth_late (A) : (M.late o no mv).worth A =
    avg M.first fun y => val (M.late o no mv).host (M.late o no mv).fin (A y.1) (none, y.2) := Hyb.avg_map ..
variable {M mv} {M' : Fix I R α} {mv' : D → M'.σ → PMF (Bool × M'.σ)}
/-- From related states before the change, a bound on the rest of each program bounds the whole run. The programs after the
change meet P. -/
theorem early_le (Rel : M.σ → M'.σ → Prop) {c e : ℝ≥0∞} (P : Prog Q R α → Prop)
    (ora : ∀ x s t, o x → Rel s t → ∃ r, M.host x s = .pure (r, s) ∧ M'.host x t = .pure (r, t))
    (moved : ∀ d s t q, Rel s t → P q → avg (mv d s) (after M q) ≤ c * avg (mv' d t) (after M' q) + e)
    (Q₀ : Prog (Q ⊕ D) (Named R D) α → Prop) (draw : ∀ β q f, Q₀ (.draw (β := β) q f) → ∀ b ∈ q.support, Q₀ (f b))
    (ask : ∀ y f, Q₀ (.ask y f) → ∀ r, Q₀ (f r)) (rest : ∀ p, Q₀ p → P (erase p)) (p) (hp : Q₀ p) {s t} (h : Rel s t) :
    val (M.late o no mv).host (M.late o no mv).fin p (none, s) ≤
      c * val (M'.late o no mv').host (M'.late o no mv').fin p (none, t) + e := by
  induction p with
  | ret b => exact (val_ret ..).trans_le zero_le
  | draw q f ih =>
    rw [val_draw, val_draw]
    refine (avg_le_avg fun b hb => ih b (draw _ _ _ hp b hb)).trans_eq ?_
    rw [Hyb.avg_add, Hyb.avg_const]
    exact congrArg (· + e) ((tsum_congr fun _ => mul_left_comm ..).trans ENNReal.tsum_mul_left)
  | ask y f ih =>
    rcases y with x | d
    · rw [val_ask, val_ask]
      by_cases hx : o x
      · obtain ⟨r, e₁, e₂⟩ := ora x s t hx h
        refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (fun u => c * avg u _ + e) (if_pos (.inr hx)).symm))
        rw [e₁, e₂, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]; exact ih _ (ask _ _ hp _)
      · refine (congrArg (avg · _) (if_neg (by simpa using hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (fun u => c * avg u _ + e) (if_neg (by simpa using hx)).symm))
        rw [avg_pure, avg_pure]; exact ih _ (ask _ _ hp _)
    · rw [val_change, val_change]
      exact moved d s t _ h (rest _ (ask _ _ hp ()))
/-- The same for all programs, with no loss. -/
theorem early_le' (Rel : M.σ → M'.σ → Prop)
    (ora : ∀ x s t, o x → Rel s t → ∃ r, M.host x s = .pure (r, s) ∧ M'.host x t = .pure (r, t))
    (moved : ∀ d s t q, Rel s t → avg (mv d s) (after M q) ≤ avg (mv' d t) (after M' q)) (p) {s t} (h : Rel s t) :
    val (M.late o no mv).host (M.late o no mv).fin p (none, s) ≤ val (M'.late o no mv').host (M'.late o no mv').fin p (none, t) := by
  simpa using early_le o no Rel (c := 1) (e := 0) (fun _ => True) ora (fun d s t q h _ => by simpa using moved d s t q h)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial h
/-- A hop between two games that take a change, from first steps that end in related states. -/
theorem late_le (Rel : M.σ → M'.σ → Prop)
    (first : ∀ F F', (∀ i s t, Rel s t → F (i, s) ≤ F' (i, t)) → avg M.first F ≤ avg M'.first F')
    (ora : ∀ x s t, o x → Rel s t → ∃ r, M.host x s = .pure (r, s) ∧ M'.host x t = .pure (r, t))
    (moved : ∀ d s t q, Rel s t → avg (mv d s) (after M q) ≤ avg (mv' d t) (after M' q)) (A) :
    (M.late o no mv).worth A ≤ (M'.late o no mv').worth A := by
  rw [worth_late, worth_late]
  exact first (fun y => val _ _ (A y.1) (none, y.2)) (fun y => val _ _ (A y.1) (none, y.2)) fun i s t h =>
    early_le' o no Rel ora moved _ h
end
/-- A bound between two games for all programs holds below a layer. -/
theorem under_le {M M' : Fix I' R' α'} (L : Layer I R α I' R' α') (g) {s : M.σ} {t : M'.σ}
    (h : ∀ p, val M.host M.fin p s ≤ val M'.host M'.fin p t) (q) (u : L.σ) :
    val (M.under L g).host (M.under L g).fin q (u, s) ≤ val (M'.under L g).host (M'.under L g).fin q (u, t) := by
  have e (M : Fix I' R' α') (s : M.σ) : val (M.under L g).host (M.under L g).fin q (u, s) = val M.host M.fin
      ((q.serve L.host u >>= fun r => L.last r.1 r.2).via fun | .inl x => call x | .inr z => pure (g z)) s := by
    have v {β : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) β) (fin s) : val M.host fin
        (p.via fun | .inl x => call x | .inr z => pure (g z)) s = val (beside g M.host) fin p s := by
      induction p generalizing s with
      | ret a => rfl
      | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
      | ask y k ih =>
        rcases y with x | z
        · exact (val_ask ..).trans ((congrArg (avg (M.host x s)) (funext fun r => ih r.1 r.2)).trans
            (val_ask (beside g M.host) fin (.inl x) k s).symm)
        · exact (ih ..).trans ((val_ask ..).trans (avg_pure ..)).symm
    rw [v, Hyb.val_bind]
    exact (Hyb.val_project (h' := (M.under L g).host) Prod.mk (fun x u t G => (Proof.Up.avg_under M L g x u t G).symm)
      (M.under L g).fin q u s).symm
  rw [e, e]; exact h _
end Graupel.Tamper
