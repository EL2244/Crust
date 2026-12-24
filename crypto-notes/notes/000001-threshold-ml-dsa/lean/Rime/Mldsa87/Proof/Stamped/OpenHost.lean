import Common.Hops.Proof.On
import Quantum.Proof.BaseLaw
import Rime.Mldsa87.Proof.Stamped.Count
import Rime.Mldsa87.Proof.Stamped.InvTidy
import Rime.Mldsa87.Proof.Stamped.OpenTie
import Rime.Mldsa87.Proof.ToolSpec
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Hop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' Z α β τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (C' : PieceSet (Gs ρ W))

def whole (m : Sim ρ W R) (sharp : Bool) (B : Player ρ W) : Prog Q R Bool := play begin (answer C' m) (final m sharp) B
def worth (H : (y : Q) → τ → PMF (R y × τ)) (p : Prog Q R Bool) (t : τ) : ℝ≥0∞ := avg (lawWith H p t) fun r => indB r.1
variable {H : (y : Q) → τ → PMF (R y × τ)} {H' : (y : Q') → τ' → PMF (R' y × τ')} {Rel : Kept ρ W → τ → Kept ρ W → τ' → Prop}
theorem drawn_tied (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (t : τ) (t' : τ') :
    Tied (fun a b => a.1 = b.1 ∧ a.2 = t ∧ b.2 = t') (lawWith H (p.via fun z => sample (ν z)) t)
      (lawWith H' (p.via fun z => sample (ν z)) t') := by
  induction p with
  | ret a => exact .pure ⟨rfl, rfl, rfl⟩
  | draw q k ih => exact .draw q fun b _ => ih b
  | ask z k ih => exact .draw (ν z) fun b _ => ih b
variable (Rel) in
def Along (s : State ρ W) (t : τ) (s' : State ρ W) (t' : τ') : Prop :=
  s.base = s'.base ∧ s.links = s'.links ∧ Rel s.kept t s'.kept t' ∧ Tidy s
variable {m : Sim ρ W R} {m' : Sim ρ W R'}
variable (H H' Rel m m') in
def Binds : Prop := ∀ (s : State ρ W) g i l a c t K' t', Tidy s → g ∈ s.base.group → (s.links (i, l)).other = some (a, none) →
  c.cms i = a.cm → Rel s.kept t K' t' → At H H' Rel (binds m g i a c s.kept) t (binds m' g i a c K') t'
theorem tied_answer (M : Match H H' Rel m m') (tame : m.Tame) (bind : Binds H H' Rel m m') (x) {s t s' t'} (e : Along Rel s t s' t') :
    Tied (fun a b => a.1.1 = b.1.1 ∧ Along Rel a.1.2 a.2 b.1.2 b.2) (lawWith H (answer C' m x s) t) (lawWith H' (answer C' m' x s') t') := by
  obtain ⟨base, links, K⟩ := s; obtain ⟨base', links', K'⟩ := s'
  obtain ⟨rfl, rfl, e, tidy⟩ : base = base' ∧ links = links' ∧ Rel K t K' t' ∧ _ := e
  refine (Tied.left (r := fun a b => a.1.1 = b.1.1 ∧ a.1.2.base = b.1.2.base ∧ a.1.2.links = b.1.2.links ∧
    Rel a.1.2.kept a.2 b.1.2.kept b.2) ?_ (leaves_support (tidy_answer C' tame x tidy) t)).mono
    fun a b x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2⟩
  cases x with
  | s x => rw [answer, answer, lawWith_map, lawWith_map]; exact (M.h x _ _ _ _ e).map fun a b x => ⟨x.1, rfl, rfl, x.2⟩
  | f y => rw [answer, answer, lawWith_map, lawWith_map]; exact (M.f y _ _ _ _ e).map fun a b x => ⟨x.1, rfl, rfl, x.2⟩
  | request i l free x =>
    rw [answer, answer]
    dsimp only
    split
    · next g E k hg _ =>
      rw [lawWith_map, lawWith_map]
      exact Tied.map (at_step M g i E k _ _ x _ e fun a c o h => bind _ g i l a c t K' t' tidy hg o h e)
        fun a b x => ⟨by rw [x.1], by simp only [x.1], by simp only [x.1], x.2⟩
    · exact .pure ⟨rfl, rfl, rfl, e⟩
  | _ =>
    refine (lawWith_map ..).symm ▸ (lawWith_map ..).symm ▸ (drawn_tied _ _ t t').map fun a b x => ?_
    obtain ⟨x₁, x₂, x₃⟩ := x
    exact ⟨by rw [x₁], by simp only [x₁], rfl, x₂ ▸ x₃ ▸ e⟩
theorem worth_eq (M : Match H H' Rel m m') (tame : m.Tame) (bind : Binds H H' Rel m m') {sharp : Bool}
    (good : sharp → ∀ K t K' t', Rel K t K' t' → (K.Good ↔ K'.Good)) {t₀ t₀'} (first : Rel .empty t₀ .empty t₀') (B : Player ρ W) :
    worth H (whole C' m sharp B) t₀ = worth H' (whole C' m' sharp B) t₀' := by
  have run (p : Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output) : ∀ s t s' t', Along Rel s t s' t' →
      Tied (fun a b => a.1.1 = b.1.1 ∧ Along Rel a.1.2 a.2 b.1.2 b.2) (lawWith H (p.serve (answer C' m) s) t)
        (lawWith H' (p.serve (answer C' m') s') t') := by
    induction p with
    | ret a => exact fun _ _ _ _ e => .pure ⟨rfl, e⟩
    | draw q k ih => exact fun _ _ _ _ e => .draw q fun b _ => ih b _ _ _ _ e
    | ask x k ih =>
      intro s t s' t' e
      rw [Prog.serve, Prog.serve, lawWith_bind, lawWith_bind]
      exact (tied_answer C' M tame bind x e).bind fun a b x => x.1 ▸ ih _ _ _ _ _ x.2
  have last (o s t s' t') (e : Along Rel s t s' t') :
      Tied (fun a b => a.1 = b.1) (lawWith H (final m sharp o s) t) (lawWith H' (final m' sharp o s') t') := by
    unfold final
    rw [← e.1]
    split_ifs
    · exact .pure rfl
    · cases s.base.group with
      | none => exact .pure rfl
      | some g =>
        simp only [Option.elim, lawWith_map]
        refine Tied.map ((both_onF M _).run _ _ _ _ e.2.2.1) fun a b x => ?_
        cases sharp
        · simp only [x.1, Bool.not_false, Bool.true_or]
        · simp only [x.1, good rfl _ _ _ _ x.2]
  have start : Tied (fun a b => (a.1 = b.1 ∧ a.1.2.kept = .empty ∧ a.2 = t₀ ∧ b.2 = t₀') ∧ Tidy a.1.2)
      (lawWith H (begin (ρ := ρ) (W := W)) t₀) (lawWith H' begin t₀') :=
    Tied.left (.draw _ fun _ _ => .draw _ fun _ _ => .draw _ fun _ _ => .pure ⟨rfl, rfl, rfl, rfl⟩) (leaves_support tidy_begin t₀)
  refine Tied.eq (r := fun a b => a.1 = b.1) ?_ fun a b x => by rw [x]
  show Tied _ (lawWith H (Prog.bind _ _) _) (lawWith H' (Prog.bind _ _) _)
  rw [lawWith_bind, lawWith_bind]
  refine start.bind fun a b x => ?_
  show Tied _ (lawWith H (Prog.bind _ _) _) (lawWith H' (Prog.bind _ _) _)
  rw [lawWith_bind, lawWith_bind, ← x.1.1]
  refine (run _ _ _ _ _ ⟨rfl, rfl, ?_, x.2⟩).bind fun a b x => x.1 ▸ last _ _ _ _ _ x.2
  rw [x.1.2.1, x.1.2.2.1, x.1.2.2.2]; exact first

def served (k : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (p : Prog Q R α) : Prog Z V α := Prod.fst <$> p.serve k t
def lazyBy (ν : (z : Z) → PMF (V z)) (k : (y : Q) → τ → Prog Z V (R y × τ)) (y : Q) (s : τ × Tab V) : PMF (R y × τ × Tab V) :=
  (lazyT ν (k y s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def still (g : (z : Z) → V z) (z : Z) (_ : Unit) : PMF (V z × Unit) := .pure (g z, ())
theorem pure_true (b : Bool) : (PMF.pure b : PMF Bool) true = indB b := by cases b <;> simp [indB]
theorem lazy_served (ν : (z : Z) → PMF (V z)) (k : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (p : Prog Q R Bool) (T) :
    lazy ν (served k t p) T true = worth (lazyBy ν k) p (t, T) :=
  (lazy_run ν k (fun a _ => pure a) p t T).trans (congrArg _ (funext fun _ => pure_true _))
theorem fixed_served (g : (z : Z) → V z) (k : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (p : Prog Q R Bool) :
    fixed g (served k t p) true = worth (fun y t => fixed g (k y t)) p t :=
  (fixed_run g k (fun a _ => pure a) p t).trans (congrArg _ (funext fun _ => pure_true _))
theorem fixed_via {g : (z : Z) → V z} {r : (y : Q) → Prog Z V (R y)} (h : ∀ y, NoDraw (r y)) (p : Prog Q R α) :
    fixed g (p.via r) = fixed (fun y => Hop.eval g (r y)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact (fixed_bind g (r y) _).trans (by rw [fixed_eval g (h y), PMF.pure_bind]; exact ih _)
theorem fixed_still (g : (z : Z) → V z) (p : Prog Z V Bool) : fixed g p true = worth (still g) p () := by
  rw [Quantum.fixed_eq_lawWith, map_true]; rfl
theorem lazy_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have le {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [h g, one_mul, add_zero]; exact le_self_add
  exact le_antisymm (le h) (le fun g => (h g).symm)
theorem chance_stored (ev : Bool) (m : Sim ρ W Low.Ans) (sharp : Bool) (B : Player ρ W) :
    (stored C' ev m sharp).chance B = (lazy (Low.law ev) (whole C' m sharp B) (fun _ => none) true).toReal := chance_on ..
theorem lawWith_via {low : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z} {t : τ} (h : ∀ z, lawWith H (low z) t = .pure (g z, t))
    {p : Prog Z V α} (n : NoDraw p) : lawWith H (p.via low) t = .pure (Hop.eval g p, t) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact n.elim
  | ask z k ih => exact (lawWith_bind (low z) _ t).trans (by rw [h, PMF.pure_bind]; exact ih _ (n _))
theorem lawWith_still (g : (z : Z) → V z) {p : Prog Z V α} (n : NoDraw p) : lawWith (still g) p () = .pure (Hop.eval g p, ()) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact n.elim
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _ (n _))

theorem nest_play {I σ Q₀ : Type} {R₀ : Q₀ → Type} (f : Prog Q R (I × σ)) (h : (x : Q₀) → σ → Prog Q R (R₀ x × σ))
    (l : α → σ → Prog Q R β) (k : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) (A : I → Prog Q₀ R₀ α) :
    play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve k t) (Law.nest h k) (fun a s => Prod.fst <$> (l a s.1).serve k s.2) A =
      served k t (play f h l A) := by
  show Prog.bind (_ <$> _) _ = Prog.bind (Prog.serve _ (Prog.bind _ _) _) _
  rw [Law.map_bind, Law.serve_bind, Law.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  show Prog.bind (Prog.serve _ _ (y.1.2, y.2)) _ = Prog.bind (Prog.serve _ (Prog.bind _ _) _) _
  rw [Law.serve_serve, Law.map_bind, Law.serve_bind, Law.bind_assoc]; rfl

variable {G : Type} {RG : G → Type}
def relay (ev sharp : Bool) (m : Sim ρ W (Two RG (Low.Ans (ρ := ρ) (W := W)))) :
    Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit RG Bool :=
  ⟨State ρ W, Low ρ W, Low.Ans, Low.law ev, fun _ => begin, answer C' m, final m sharp⟩
variable (ev sharp : Bool) (m : Sim ρ W (Two RG (Low.Ans (ρ := ρ) (W := W)))) (B : Player ρ W)
theorem chance_box (ν : (z : Z) → PMF (V z)) (t : τ) (k : (x : G) → τ → Prog Z V (RG x × τ)) :
    (Hop.box ν t k fun _ => True).chance ((relay C' ev sharp m).run B) =
      (lazy (laws (Low.law ev) ν) (served (Hop.under Low.Ans k) t (whole C' m sharp B)) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on]
  congr 3
  refine Eq.trans ?_ (nest_play begin (answer C' m) (final m sharp) (Hop.under Low.Ans k) t B)
  simp only [decide_true, Bool.and_true]; rfl
variable {o : G → Bool} (h : ∀ b x k, Weigh o k (m.h b x) (profile k)) (f : ∀ b y k, Weigh o k (m.f b y) (profile k))
  (few : m.Few (onBelow o)) (T : Tools) {N : ℕ} (hN : Sends isOra B N)
include h f in
theorem relay_profile : (relay C' ev sharp m).Profile isOra o profile := fun x s e => by
  cases x with
  | s x => exact ⟨_, rfl, h _ x⟩
  | f y => exact ⟨_, rfl, f _ y⟩
  | _ => cases e
include few T hN in
theorem relay_own : (relay C' ev sharp m).Own isOra (onBelow o) B (mine ρ N) :=
  (T.owns _ _ _ _ _ _ _ _ (relay C' ev sharp m) isOra (onBelow o) B N hN).1 _ _
    (steps_of _ (fun _ => calls_begin) (calls_answer few C') (calls_final few sharp))
theorem relay_state : Nonempty (relay C' ev sharp m).σ :=
  ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩
include h f few T hN in
theorem relay_gains {v : Gains} (hv : v.Bounds isOra B) : (v.under profile (mine ρ N)).Bounds o ((relay C' ev sharp m).run B) :=
  (T.passes _ _ _ _ _ _ _ _ _ _ _ _ (relay_profile C' ev sharp m h f)).1 (relay_state ..) B v _ (relay_own C' ev sharp m B few T hN) hv
include h f few T hN in
theorem relay_more (K : Kit.All) {w : More} (hw : w.Bounds isOra B) :
    (w.under profile (mine ρ N)).Bounds o ((relay C' ev sharp m).run B) :=
  (K.passes _ _ _ _ _ _ _ _ _ _ _ _ _ w _ (relay_profile C' ev sharp m h f) (relay_state ..) (relay_own C' ev sharp m B few T hN)).1 hw
end Rime.Mldsa87.Share.Hop
