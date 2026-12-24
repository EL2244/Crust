import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.LawRun
import Common.Tools.Ratio
/-! # From the samplers to exact Gaussians: each piece is read once, and each draw costs one factor -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function Flurry.Gated HelpedWhiteout.Law
open scoped ENNReal
variable {G : Setting} {w : ℕ} {σ α : Type} {k : ℝ≥0∞} {T T' : Tab (Pt.Ans (G := G))}

/-- The points that hold helpers' pieces. -/
def isPiece : Pt G → Bool | .inl (.inr (.piece _)) => true | _ => false
abbrev pieceAt (x : Label G) : Pt G := .inl (.inr (.piece x))
/-- The code reads no piece. -/
abbrev Blind (p : On G α) : Prop := Law.Calls isPiece p 0
theorem blind_bind {β : Type} {p : On G α} {f : α → On G β} (h : Blind p) (h' : ∀ a, Blind (f a)) : Blind (p >>= f) := calls_add h h'
theorem blind_map {β : Type} {p : On G α} (f : α → β) (h : Blind p) : Blind (f <$> p) := blind_bind h fun _ => trivial
theorem blind_each {n : ℕ} {f : Fin n → On G α} (h : ∀ i, Blind (f i)) : Blind (each n f) := by simpa using calls_each h
theorem blind_onH (y : Bytes) : Blind (onH (G := G) y) := calls_call _ le_rfl
theorem blind_onCom (cells) (x : Label G) (sd : Seed) : Blind (onCom cells x sd) := by
  unfold onCom; cases cells (x, sd)
  exacts [blind_bind (calls_call _ le_rfl) fun _ => blind_bind (calls_call _ le_rfl) fun _ => trivial, trivial]
theorem blind_eachT {n : ℕ} {f : Fin n → StateT σ (On G) α} (h : ∀ i s, Blind (f i s)) (s : σ) : Blind (each n f s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact blind_bind (h 0 s) fun _ => blind_bind (ih (fun i => h i.succ) _) fun _ => trivial
theorem blind_looked (A : Mat) (β : Shape G) (rq sd K) : Blind ((looked A β rq sd).run K) := by
  refine blind_bind (blind_eachT (fun j K => ?_) K) fun r => ?_
  · split_ifs
    exacts [blind_map _ (blind_onCom ..), trivial]
  · dsimp only; split_ifs
    · exact blind_bind (blind_bind (blind_map _ (blind_onH _)) fun _ => blind_bind (blind_map _ (blind_onH _)) fun _ => trivial)
        fun _ => trivial
    · trivial
theorem blind_settling (A : Mat) (x last i) (β : Shape G) (rq sd K) : Blind ((settling A x last i β rq sd).run K) := by
  refine blind_bind (blind_looked ..) ?_
  rintro ⟨_ | ⟨ct, c⟩, K⟩
  · trivial
  dsimp only; split_ifs
  exacts [trivial, blind_bind (calls_sample _) fun _ => trivial, trivial]
theorem blind_verified (pk) (f : Output w) : Blind (verified (onH (G := G)) pk f) := by
  have r (s) : Blind (recompute (onH (G := G)) pk f.msg s) :=
    blind_bind (blind_bind (blind_onH _) fun _ => blind_bind (blind_onH _) fun _ => trivial) fun _ => blind_bind (blind_onH _) fun _ => trivial
  exact blind_bind (blind_each fun _ => blind_bind (r _) fun _ => blind_bind (blind_onH _) fun _ => trivial) fun _ =>
    blind_bind (blind_each fun _ => r _) fun _ => trivial

/-- The tables agree beside the pieces, and a piece that was not lent is not drawn yet. -/
def Unread (l : List (Label G)) (T T' : Tab (Pt.Ans (G := G))) : Prop := Agree isPiece T T' ∧ ∀ x ∉ l, T (pieceAt x) = none
theorem le_blind {p : On G α} {l} (h : Blind p) (u : Unread l T T') :
    Le Pt.law Pt.law 1 p T p T' fun a T b T' => a = b ∧ Unread l T T' :=
  (le_same h u.1).mono fun _ _ _ _ r => ⟨r.1, r.2.1, fun x m => (r.2.2 _ rfl).trans (u.2 x m)⟩
theorem le_showing {p p' : PMF Pair} (r : RatioLe k p p') (A i rq sent) (K : Mid G) {l} (u : Unread l T T') :
    Le Pt.law Pt.law k ((showing A p i rq sent).run K) T ((showing A p' i rq sent).run K) T' fun a T b T' => a = b ∧ Unread l T T' := by
  refine (Le.sample (Cpl.ratio r)).bind₁ ?_
  rintro y _ _ _ ⟨rfl, rfl, rfl⟩
  exact le_blind (blind_bind (calls_sample _) fun _ => trivial) u
theorem le_lending {p : PMF Pair} (r : RatioLe k G.piece p) (A j) (β : Shape G) (n) (K : Mid G) {l} (u : Unread l T T')
    (new : (β.rid, n, j) ∉ l) : Le Pt.law Pt.law k ((lending A cellPiece j β n).run K) T ((lending A (fun _ => sample p) j β n).run K) T'
      fun a T b T' => a = b ∧ Unread ((β.rid, n, j) :: l) T T' := by
  have c : Cpl k (Pt.law (pieceAt (β.rid, n, j))) p fun a b => G.draw a = b := fun g g' h => by
    refine le_trans ?_ (Cpl.ratio r g' g' fun _ _ e => by rw [e])
    exact (mean_mono _ fun a _ => h a _ rfl).trans (mean_map (unif _) G.draw g').ge
  refine Le.bind₁ (Mid := fun a T b T' => a = b ∧ Unread ((β.rid, n, j) :: l) T T')
    (Le.mapL ((Le.call_sample (u.2 _ new) c).mono ?_)) ?_
  · rintro a _ _ _ ⟨e, rfl, rfl⟩
    refine ⟨e, fun z m => (upd_ne fun e => m (by rw [e]; rfl)).trans (u.1 z m), fun x m => (upd_ne fun e => m ?_).trans (u.2 x fun e => m (.tail _ e))⟩
    cases e; exact .head _
  · rintro y _ _ _ ⟨rfl, u⟩
    exact le_blind (blind_bind (calls_sample _) fun _ => trivial) u

/-- One step of both games, with one factor for a message. -/
theorem le_step (one : 1 ≤ k) (r : RatioLe k G.piece (Setting.gauss G)) (i₀ : Given G) (s : Pair) (x : Call G) (L : Log G) (K : Mid G)
    (u : Unread L.lent T T') : Le Pt.law Pt.law (k ^ (!x.isAsk).toNat) (step (totalled cellPiece G.piece i₀ s) x (L, K)) T
      (step (totalled (fun _ => sample (Setting.gauss G)) (Setting.gauss G) i₀ s) x (L, K)) T'
      fun a T b T' => a = b ∧ Unread a.2.1.lent T T' := by
  have stay {β : Type} (a : β) : Le Pt.law Pt.law (k ^ 1) (pure (a, L, K)) T (pure (a, L, K)) T'
      fun a T b T' => a = b ∧ Unread a.2.1.lent T T' := (Le.pure ⟨rfl, u⟩).raise (one_le_pow₀ one)
  cases x with
  | h y => exact .map (((le_blind (blind_onH y) u).raise (one_le_pow₀ one)).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  | com x sd => exact .map (((le_blind (blind_onCom K.cells x sd) u).raise (one_le_pow₀ one)).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  | lend j β n =>
    simp only [step]; split_ifs with t
    swap; · exact stay _
    exact .map (((le_lending r _ j β n K u t.2.2).raise (pow_one k).ge).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  | commit i β n =>
    simp only [step]; split_ifs with t
    swap; · exact stay _
    exact .map (((le_blind (blind_map _ (calls_sample _)) u).raise (one_le_pow₀ one)).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  | bind i β rq =>
    simp only [step]
    rcases L.token (rq.rid, rq.k, i) with _ | t₀
    · exact stay _
    simp only [Option.elim]; split_ifs with t
    swap; · exact stay _
    exact .map (((le_showing r _ i rq _ K u).raise (pow_one k).ge).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  | answer i β n sd =>
    simp only [step]
    rcases L.token (β.rid, n, i) with _ | t₀
    · exact stay _
    simp only [Option.elim]
    rcases t₀.bound with _ | rq
    · exact stay _
    dsimp only [totalled]; split_ifs with t
    swap; · exact stay _
    exact .map (((le_blind (blind_settling i₀.a.2 _ _ i β rq sd K) u).raise (one_le_pow₀ one)).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)

theorem ratio_keyed {p p' : PMF Pair} (r : RatioLe k p p') : RatioLe k (keyed (G := G) p) (keyed p') :=
  RatioLe.bind_right _ fun _ _ => RatioLe.bind_left r _
theorem Plan.laws : Plan.Laws := by
  intro G eS fit w n B send
  have pos : 0 ≤ 1 + eS := add_nonneg zero_le_one fit.bits.2.2
  have one : 1 ≤ ENNReal.ofReal (1 + eS) := RatioLe.one_le fit.key
  refine chance_le_mul (pow_nonneg pos _) ?_
  rw [ENNReal.ofReal_pow pos, pow_succ']
  refine Le.bind' (Mid := fun a T b T' => a = b ∧ Unread a.2.2.1.lent T T')
    (.map ((Le.sample (Cpl.ratio (ratio_keyed fit.key))).mono ?_)) ?_
  · rintro a _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rintro a T _ T' ⟨rfl, u⟩
  refine (le_serve (Inv := fun s T T' => Unread s.2.1.lent T T') one (fun x s T T' u => ?_) (B a.1) n a.2 T T' (send _) u).bind₁ ?_
  · exact .map ((le_step one fit.piece _ _ x s.2.1 s.2.2 u).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  rintro r T _ T' ⟨rfl, u⟩
  exact (le_blind (blind_map _ (blind_verified ..)) u).mono fun _ _ _ _ e => e.1
end HelpedWhiteout.Sessions
