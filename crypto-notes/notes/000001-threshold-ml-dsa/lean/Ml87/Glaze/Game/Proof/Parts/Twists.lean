import Ml87.Glaze.Game.Proof.Parts.TwistsSteps
import Ml87.Glaze.Game.Proof.Parts.Tables
import Ml87.Glaze.Game.Proof.Parts.Fair
-- A copy of `Glaze.Game.Proof.Parts.Twists` at the constants of ML-DSA-87.
/-! # The key-only forger with twists by parts acts as the one with whole twists -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting} {ω : Cut Γ.R.Word} {D : Draws Γ.Δ Γ.R} {α : Type} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

abbrev cutAt (ω : Cut Γ.R.Word) : (z : Point Γ) → Cut (Twist Γ.R) := fun _ => twistCut ω
abbrev Spun (Γ : Setting) := Point Γ → Option (Twist Γ.R)
/-- A program with its calls for parts answered from a table of whole twists. -/
def whirl {β : Type} (p : Prog (Move (scheme Γ) ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) β) (W : Spun Γ) : OnCheck Γ (β × Spun Γ) :=
  (p.via (widened (cutAt ω))).serve (keeps fun _ => Γ.R.twist) W
theorem whirl_bind {β γ : Type} (p : Prog (Move (scheme Γ) ⊕ Spin ω) _ β) (f : β → Prog _ _ γ) (W) :
    whirl (p >>= f) W = whirl p W >>= fun r => whirl (f r.1) r.2 := by simp only [whirl, via_bind, serve_seq]
theorem whirl_out {β : Type} (p : OnCheck Γ β) (W) : whirl (ω := ω) (onOracles p) W = (·, W) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem whirl_part {β : Type} {W : Spun Γ} {y v} (h : W y = some v) (i) (k : _ → Prog _ _ β) :
    whirl (.ask (.inr (⟨y, i⟩ : Spin ω)) k) W = whirl (k ((twistCut ω).e v i)) W := by
  show Prog.bind (keeps (fun _ => Γ.R.twist) (.inr y) W) _ = _
  simp only [keeps, h]; rfl
theorem whirl_gather {W : Spun Γ} {y v} (h : W y = some v) :
    whirl ((gather (cutAt ω) y).via fun c : Spin ω => .ask (.inr c) .ret) W = pure (v, W) := by
  have (l : List (twistCut ω).ι) (u) : whirl ((l.foldlM (fun u i => @update _ _ (fun a b => propDecidable (a = b)) u i <$> call (R := Part.Ans (cutAt ω)) ⟨y, i⟩) u).via
      fun c : Spin ω => .ask (.inr c) .ret) W = pure (fun i => if i ∈ l then (twistCut ω).e v i else u i, W) := by
    induction l generalizing u with
    | nil => simp only [List.not_mem_nil, if_false]; rfl
    | cons j l ih =>
      refine (whirl_part h j _).trans ((ih _).trans (congrArg (fun f => pure (f, W)) (funext fun i => ?_)))
      by_cases c : i = j
      · subst c; simp
      · simp [c]
  rw [gather, via_map, ← bind_pure_comp, whirl_bind]
  erw [this]
  rw [pure_bind]
  simp only [mem_toList, mem_univ, if_true, Equiv.symm_apply_apply]; rfl
theorem whirl_fill {W : Spun Γ} {a : Set (Point Γ)} (ha : ∀ y ∈ a, W y ≠ none) (l : List (Point Γ)) (z : Stand Γ) : ∃ z' : Stand Γ,
    whirl (l.foldlM (fun (z : Stand Γ) y => let t := Ora₂.tossOut y.1 y.2.1 y.2.2
      if y ∈ a ∧ z.table t = none then (fun v => { z with table := update z.table t (some v) }) <$>
        (gather (cutAt ω) y).via fun c : Spin ω => .ask (.inr c) .ret else pure z) z) W = pure (z', W) ∧ patch W z' = patch W z ∧
    ∀ y ∈ a, y ∈ l ∨ z.table (.tossOut y.1 y.2.1 y.2.2) ≠ none → z'.table (.tossOut y.1 y.2.1 y.2.2) ≠ none := by
  induction l generalizing z with
  | nil => exact ⟨z, rfl, rfl, fun y _ h => h.resolve_left List.not_mem_nil⟩
  | cons x l ih =>
    rw [List.foldlM_cons, whirl_bind]
    dsimp only
    split
    · next c =>
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (ha x c.1)
      obtain ⟨z', e, p, k⟩ := ih { z with table := update z.table (.tossOut x.1 x.2.1 x.2.2) (some v) }
      refine ⟨z', ?_, p.trans ?_, fun y hy h => k y hy ?_⟩
      · rw [← bind_pure_comp, whirl_bind, whirl_gather hv, pure_bind]; exact e
      · show Stand.mk .. = Stand.mk ..
        congr 1
        refine (patch_write W z (.tossOut x.1 x.2.1 x.2.2) v).trans (update_eq_self_iff.2 ?_)
        rw [patch_table, c.2]; exact hv.symm
      · by_cases e : y = x
        · subst e; exact .inr (by simp)
        · refine h.imp (fun m => (List.mem_cons.1 m).resolve_left e) fun m => ?_
          obtain ⟨_, _, _⟩ := x
          obtain ⟨_, _, _⟩ := y
          exact (update_of_ne (fun c => e (by cases c; rfl)) ..).trans_ne m
    · next c =>
      obtain ⟨z', e, p, k⟩ := ih z
      refine ⟨z', e, p, fun y hy h => k y hy ?_⟩
      by_cases e : y = x
      · subst e; exact .inr fun n => c ⟨hy, n⟩
      · exact h.imp_left fun m => (List.mem_cons.1 m).resolve_left e
/-- A move or a call for a part, as a move. -/
def unspun : (x : Move (scheme₂ Γ) ⊕ Spin ω) → OnBoard Γ (Two Move.Reply (Part.Ans _) x)
  | .inl y => call y | .inr ⟨(s, l, n), i⟩ => .ask (.oracle (.inr (.inr (.tossOut s l n)))) fun v => .ret ((twistCut ω).e v i)
abbrev Seated (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ
def Matched (u : (Seated Γ × Set (Point Γ)) × Spun Γ) (g : Seated Γ) : Prop :=
  g = (u.1.1.1, u.1.1.2.1, patch u.2 u.1.1.2.2) ∧ ∀ y, y ∈ u.1.2 ↔ u.2 y ≠ none
theorem twin_spinning (k) (x : Move (scheme₂ Γ) ⊕ Spin ω) (u g) (h : Matched u g) : Twin (fun a b => a.1 = b.1 ∧ Matched a.2 b.2)
    ((fun r => (r.1.1, r.1.2, r.2)) <$> whirl (spinning C Qa Qs Qr k x u.1) u.2) ((unspun x).serve (standing C Qa Qs Qr k) g) := by
  obtain ⟨⟨⟨w, st, z⟩, a⟩, W⟩ := u
  obtain ⟨rfl, ha⟩ := h
  rcases x with x | ⟨⟨s, l, n⟩, i⟩
  · obtain ⟨z', e, p, j⟩ := whirl_fill (ω := ω) (fun y hy => (ha y).1 hy) (mayRead st x) z
    rw [spinning, whirl_bind]
    erw [e]
    rw [pure_bind, ← bind_pure_comp _ (onOracles _), whirl_bind, whirl_out, unspun, serve_call, bind_map_left, ← id_map (standing C Qa Qs Qr k x (w, st, patch W z))]
    refine Twin.map (r := fun a b => a.1.1 = b.1 ∧ Matched (a.1.2, a.2) b.2) ?_ fun _ _ e => e
    rw [← bind_pure (standing C Qa Qs Qr k x (w, st, patch W z))]
    refine (twin_standing C Qa Qs Qr k x w st (W := W) ⟨p.symm, fun y hy => ?_⟩).bind fun _ _ e => .pure ⟨e.1, e.2, ha⟩
    by_cases c : y ∈ a
    exacts [.inl (j y c (.inl hy)), .inr (by simpa using mt (ha y).2 c)]
  · rw [spinning, whirl_bind, whirl_out, bind_map_left, _root_.map_bind]
    show Twin _ _ (((_ >>= _ : OnCheck Γ _) >>= _) >>= _)
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine .after _ fun t => ?_
    rcases t with _ | t
    swap; · exact .pure ⟨rfl, rfl, ha⟩
    show Twin _ (_ <$> whirl (Option.elim (z.table (.tossOut s l n)) _ _) W) (Option.elim ((patch W z).table (.tossOut s l n)) _ _ >>= _)
    rw [patch_table]
    rcases ez : z.table (.tossOut s l n) with _ | v
    swap; · exact .pure ⟨rfl, rfl, ha⟩
    show Twin _ _ (Option.elim (W (s, l, n)) _ _ >>= _)
    rcases e : W (s, l, n) with _ | v
    · show Twin _ (((Prog.bind (keeps (fun _ => Γ.R.twist) (.inr (s, l, n)) W) _)).bind _) _
      simp only [keeps, e]
      refine .draw _ fun v => .ret ⟨rfl, congrArg (w, st, ·) ?_, fun y => ?_⟩
      · show Stand.mk .. = Stand.mk ..
        congr 1
        funext y
        by_cases c : y = .tossOut s l n
        · subst c; simp [extra, ez]
        · rw [update_of_ne c]
          cases y
          case tossOut s' l' n' => 
            have : (s', l', n') ≠ (s, l, n) := fun e => c (by cases e; rfl)
            simp [patch, extra, this]
          all_goals rfl
      · by_cases c : y = (s, l, n)
        · subst c; simp
        · simpa [c] using ha y
    · erw [whirl_part e]
      refine .pure ⟨rfl, rfl, fun y => ⟨fun m => ?_, fun m => .inr ((ha y).2 m)⟩⟩
      rcases m with rfl | m
      exacts [by simp [e], (ha y).1 m]
theorem overCheck_same (fair : (twistCut ω).Fair Γ.R.twist) (A : Spinner ω (scheme₂ Γ) α) (x) :
    (overCheck C Qa Qs Qr A x).Same (realize C Qa Qs Qr (fun y => (A y).via unspun) x) := by
  obtain ⟨pub, st⟩ := x
  refine (keeps_same (κ := cutAt ω) (ν := fun _ => Γ.R.twist) (fun _ => fair) _ fun _ => none).trans (.of_eq ?_)
  simp only [realize, via_map, via_serve, serve_map, serve_serve_pair, serve_via, Functor.map_map]
  refine Twin.eq (Twin.mono (r := fun a b => a.1 = b.1 ∧ Matched a.2 b.2) ?_ fun _ _ e => e.1)
  refine Twin.serve (G := fun _ => True) (fun x u g _ h => ?_) (.all _) ?_
  · simpa only [whirl, serve_via] using twin_spinning C Qa Qs Qr pub.1 x u g h
  refine ⟨Prod.ext rfl (Prod.ext rfl ?_), fun _ => by simp⟩
  show Stand.mk .. = Stand.mk ..
  congr 1
  funext z
  cases z <;> rfl
theorem overBoard_eq (A : Spinner ω D.scheme α) (x) : (overBoard C Qa Qs Qr A x).via unspun = extracting C Qa Qs Qr (D.recast (wholeTwists A)) x := by
  obtain ⟨pub, st⟩ := x
  have out {β : Type} (p : OnBoard Γ β) : (onOracles p).via (unspun (ω := ω)) = p := (via_via ..).trans (via_self p)
  simp only [overBoard, extracting, Draws.recast, wholeTwists, via_map, via_serve, via_via, serve_via, Option.map_map]
  refine congrArg (fun h => Prod.fst <$> Prog.serve h _ _) (funext fun x => funext fun g => ?_)
  rcases x with (_ | _ | _ | _) | ⟨⟨s, l, n⟩, i⟩
  all_goals first | rfl | exact (out _).trans ((bind_pure _).symm.trans (bind_pure _).symm)
theorem forger_same (n : Numbers) (U : PieceSet Γ.ρ) (j) {B B' : Adversary (scheme Γ) (Forgery (types Γ))} (h : ∀ x, (B x).Same (B' x)) (o k) :
    (forger n C U j B o k).Same (forger n C U j B' o k) :=
  (Prog.Same.serve (.right _ fun _ => .right _ fun _ => .left (.serve (.map ((h _).serve _ _) _) _ _) _) _ _).map _
theorem solverAlike_of (h : ∀ (Γ : Setting) (ω : Cut Γ.R.Word), ω.Fair Γ.R.law → (twistCut ω).Fair Γ.R.twist) : SolverAlike :=
  fun Γ ω _ C _ _ U j A o k fair => forger_same C _ U j (fun x => (overCheck_same C _ _ _ (h Γ ω fair) _ x).trans
    (.of_eq (congrArg (realize C _ _ _ · x) (funext (overBoard_eq C _ _ _ A))))) o k
theorem solverAlike : SolverAlike := solverAlike_of fun _ _ => twist_fair
theorem hardness_same (U : PieceSet Γ.ρ) {B B' : Deal Γ.ρ → Public → P (Bytes × Sig)} (h : ∀ o k, (B o k).Same (B' o k)) :
    hardness U B = hardness U B' := by
  have acc (o a t) : (accepting B o a t).Same (accepting B' o a t) := .left (h _ _) _
  have sol (μ a t) : (solving μ B a t).Same (solving μ B' a t) := .right _ fun _ => .left (h _ _) _
  have pr {p q : P Prop} (e : p.Same q) : Common.Pr p = Common.Pr q := by rw [← World.rom_pr, ← World.rom_pr]; exact e.pr _
  have sis (μ) : World.rom.stmsis87 (solving μ B) = World.rom.stmsis87 (solving μ B') :=
    (Prog.Same.right _ fun _ => .right _ fun _ => .left (sol _ _ _) _).pr _
  unfold hardness
  dsimp only
  rw [sis, sis]
  split
  · refine congrArg (· + _) ?_
    exact congrArg₂ (· - ·) ((Prog.Same.right _ fun _ => .right _ fun _ => .right _ fun _ => acc _ _ _).pr _)
      ((Prog.Same.right _ fun _ => .right _ fun _ => .right _ fun _ => acc _ _ _).pr _)
  · refine congrArg (fun x => gridStep _ (x + _)) (congrArg₂ (· - ·) (pr ?_) (pr ?_))
    exacts [.right _ fun _ => .right _ fun _ => .right _ fun _ => acc _ _ _,
      .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => acc _ _ _]

end Glaze.Game.OnParts
