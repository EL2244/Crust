import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsShutting
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsDrawing
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsKeeping
import MoulinMajority.Sealed.OnBytes.Proof.SealsTop
/-! # From real seals to ideal ones under names of keys: counts, gains and the joined bound -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

def wishes : Svc G → Bool := fun | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false

/-! ## The layer over the box that sets values anew -/
abbrev asked : Boxed G ⊕ Spots G → Bool := onBelow (· matches .ask _)
theorem calls_low (p : Low G α) : Law.Calls asked (low p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem calls_list {A : Type} {f : A → Code G α} {k : ℕ} (h : ∀ a, Law.Calls asked (f a) k) (l : List A) : Law.Calls asked (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact then_le (spends_any (h a)) (fun _ _ => then_le (b := 0) (spends_any ih) (fun _ _ => trivial) le_rfl) (by simp [Nat.add_mul, Nat.add_comm])
theorem calls_mark (s : Mid G) (d i κ l j out v) : Law.Calls asked (markAt s d i κ l j out v) 0 := by
  unfold markAt
  generalize (if j ∈ G.corrupt then none else d ((κ j, nums (κ j) κ.new (ends i j out).1 (ends i j out).2), l, (ends i j out).1, (ends i j out).2, v)) = o
  cases o
  exacts [calls_low _, trivial]
theorem calls_spot (x : Pt G) : Law.Calls asked (atPt x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_due (s : Mid G) (d i κ l v S) : Law.Calls asked (dueAt s d i κ l v S) 0 := by
  unfold dueAt; dsimp only; split_ifs
  · exact Law.calls_map.2 (calls_list (k := 0) (fun _ => calls_mark ..) _)
  · refine then_le (b := 0) (spends_any (calls_list (k := 0) (fun _ => ?_) _)) (fun _ _ => ⟨le_rfl, fun r => ?_⟩) le_rfl
    · split_ifs; exacts [trivial, calls_mark ..]
    · cases r; exacts [fun _ _ => trivial, trivial]
theorem calls_redrawing (x : Svc G) (s) (u : ¬ x.marked) (b : bad x = false) : Law.Calls asked (redrawing x s) ((wishes x).toNat + 256 * (closes x).toNat) := by
  by_cases f : flat x
  · rw [flat_redrawing f]; exact Law.calls_map.2 (Law.calls_mono (calls_low _) (Nat.zero_le _))
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact (u rfl).elim
  · cases x <;> first | exact (f rfl).elim | exact ⟨le_rfl, fun _ => trivial⟩
  · have hS : (others S i).length ≤ 256 := by
      have : ¬ 256 < S.card := fun c => by simp [bad, c] at b
      rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans (by omega)
    simp only [redrawing]; split_ifs
    swap; · trivial
    refine then_le (b := 257) (spends_any (calls_list (k := 0) (fun _ => calls_mark ..) _)) (fun give _ =>
      then_le (b := 257) (spends_any (calls_due ..)) (fun due _ => ?_) le_rfl) le_rfl
    have pad (h : List Dig) {β} (f : Stream → β) : Law.Calls asked (atPt (.cover l (total due.1) v (number κ.new i)) >>= fun p => (pure (f p) : Code G β)) 1 :=
      ⟨le_rfl, fun _ => trivial⟩
    cases last
    swap
    · refine then_le (b := 1) (spends_any (calls_list (k := 1) (fun _ => Law.calls_map.2 (calls_spot _)) _)) (fun h _ => pad h _) ?_
      rw [List.length_zip]; omega
    · exact Law.calls_mono (pad [] _) (by omega)
  · simp only [redrawing]; split_ifs
    exacts [trivial, Law.calls_map.2 (Law.calls_mono (calls_list (k := 0) (fun _ => calls_mark ..) _) (Nat.zero_le _))]
  · simp only [redrawing]; split_ifs
    exacts [Law.calls_map.2 (Law.calls_mono (calls_mark ..) (Nat.zero_le _)), trivial]
theorem redraw_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M} (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under (max · 1) ((6 * G.n + 2 ^ 10) * M + 256 * M)).Bounds (· matches .ask _) ((toRedraw G).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toRedraw G) Svc.marked _ (max · 1) fun x s u => ?_).1 ⟨({ keys := 0 }, fun _ => none)⟩ B v _ (fun _ K _ => ?_) hv
  · rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, x⟩
    · exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · refine ⟨askAt x, rfl, fun k => ?_⟩
      cases x <;> first | exact And.intro (le_max_right ..) fun _ => trivial | exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
    · refine ⟨low (s.1.more x), ?_, fun k => ?_⟩ <;> cases x <;> first | rfl | exact And.intro (le_max_right ..) fun _ => trivial | skip
      · show (_ <$> low (_ <$> s.1.more _)) = _ <$> low (s.1.more _)
        simp only [Mid.more]; split_ifs <;> rfl
      · simp only [Mid.more]; split_ifs <;> exact And.intro (le_max_right ..) fun _ => trivial
    all_goals cases u
  · exact mine_of (toRedraw G) Svc.marked bad wishes closes _ 256 calls_redrawing (fun _ _ _ => trivial) (B ()) _ _ _ _ t.narrow t.wishes t.closes le_rfl

/-! ## The route into the game Hide -/
abbrev Veiled (G : Setup) := Hide.Call.Reply (Svc.Ans (G := G)) (Probe.Ans (G := G))
def route : (x : Svc G) → Hide.Player (Svc.Ans (G := G)) (Probe.Ans (G := G)) x.Ans
  | .ora z => .ask (.ask (.ora z)) .ret
  | .ask x => .ask (.ask (.point x)) .ret
  | .more x => .ask (.ask (.more x)) .ret
  | .wish i (.old κ (.pub x)) => .ask (.look (.point (spot i κ x))) fun y => .ret (unspot i κ x y)
  | .wish i (.old κ (.due v S y)) => .ask (.look (.due i κ v S y)) .ret
  | .wish i (.old κ (.expects v j y)) => .ask (.look (.expects i κ v j y)) .ret
  | x => .ask (.send x) .ret
def toHide (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Veiled G) Bool where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), ())
  host x s := (·, s) <$> alone (route x)
  last b _ := pure b
theorem toHide_run (B : Caller (Svc.Ans (G := G))) : (toHide G).run B () = (B ()).via route := by
  rw [← aside_alone (toHide G).ν ((B ()).via route)]
  refine congrArg (aside _) ?_
  show (B ()).serve (fun x s => (·, s) <$> alone (route x)) () >>= _ = _
  rw [Sessions.serve_plain]
  generalize B () = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | x | x | x | x | x⟩
    iterate 7 exact congrArg (Prog.ask _) (funext ih)
    · cases x <;> exact congrArg (Prog.ask _) (funext fun _ => ih _)
    all_goals exact congrArg (Prog.ask _) (funext ih)
theorem route_answer (b : Bool) (x : Svc G) (s : Mid G) : (route x).serve ((hider G).answer b) s = soft b x s := by
  have e (c) : (Prog.ask c .ret : Hide.Player (Svc.Ans (G := G)) (Probe.Ans (G := G)) _).serve ((hider G).answer b) s = (hider G).answer b c s :=
    bind_pure ((hider G).answer b c s)
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | x | x | x | x | x⟩
  iterate 7 exact e _
  · cases x
    case pub x =>
      show ((·, s) <$> spy b s (.point (spot i κ x)) : Low G _) >>= (fun r => Prog.ret (unspot i κ x r.1, r.2)) = (unspot i κ x ·, s) <$> spy b s (.point (spot i κ x))
      rw [bind_map_left]; rfl
    all_goals exact e _
  all_goals exact e _
theorem hide_eq (b : Bool) (B : Caller (Svc.Ans (G := G))) :
    Hide.chance (hider G) b ((toHide G).run B ()) (fun a (s : Mid G) => pure (a && decide s.Apart)) = (softened G b).chance B := by
  rw [toHide_run, softened, on_eq]; unfold Hide.chance
  refine congrArg (fun p => (lazy (RealKem.belowLaw G) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun K => ?_))
  show ((B ()).via route).serve ((hider G).answer b) _ >>= _ = _
  exact congrArg (· >>= _) ((Common.serve_via ..).trans (congrArg ((B ()).serve · _) (funext fun x => funext (route_answer b x))))
theorem hide_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M} (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id 0).Bounds (· matches .ask _) ((toHide G).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toHide G) Svc.marked _ id fun x s u => ?_).1 ⟨()⟩ B v _ (fun _ => ?_) hv
  · rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, x⟩
    iterate 3 exact ⟨_, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals cases u
  · refine mine_of (toHide G) Svc.marked bad (fun _ => false) (fun _ => false) _ 0 (fun x s u _ => ?_) (fun _ _ _ => trivial) (B ()) _ 0 0 0 t.narrow
      (Sessions.calls_none _) (Sessions.calls_none _) le_rfl
    rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | x | x | x | x | x⟩
    iterate 3 exact (u rfl).elim
    iterate 4 exact ⟨le_rfl, fun _ => trivial⟩
    · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem looks (p : Served G α) : ∀ n, Law.Calls wishes p n → Law.Calls (· matches .look _) (p.via route) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    have quiet (r) : Law.Calls (· matches .look _) ((k r).via route) n := Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le ..)
    rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | x | x | x | x | x⟩
    iterate 7 exact ⟨Nat.zero_le _, quiet⟩
    · cases x with
      | pub | due | expects => exact ⟨h.1, fun _ => ih _ _ (h.2 _)⟩
      | _ => exact ⟨Nat.zero_le _, quiet⟩
    all_goals exact ⟨Nat.zero_le _, quiet⟩

theorem toShut : RealKem.ToShut := fun G B v M mono hv t => by
  have p : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  have l₁ : 0 + 1 * ((6 * G.n + 2 ^ 10) * M + 256 * M) ≤ own G M := by unfold own; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
  have l₂ : (6 * G.n + 2 ^ 10) * M + 1 * 0 ≤ own G M := by omega
  have r := tools.redraws (Pt G) (Party G → Mark) Stream ((toRedraw G).run B) _ M _ false p
    (by convert redraw_gains hv t using 2; rename_i x; cases x <;> rfl)
  have h := tools.hides _ _ _ _ ((toHide G).run B) _ _ _ p (by convert hide_gains hv t using 2; rename_i x; cases x <;> rfl)
    (by rw [toHide_run]; convert looks _ _ t.wishes using 2; rename_i x; cases x <;> rfl) _ _ (hider G)
    (fun a (s : Mid G) => pure (a && decide s.Apart)) hider_ok hidden
  rw [hide_eq, hide_eq] at h
  simp only [Gains.under, max_self, id, Bool.not_false] at r h
  obtain ⟨f₁, f₂, -, f₄⟩ := mono.fresh _ _ M _ l₁ p
  obtain ⟨g₁, g₂, g₃, g₄⟩ := mono.hide _ _ _ _ l₂ p le_rfl
  have r' : Near ((RealKem.flowing G).chance B) ((softened G true).chance B) _ _ := (Real.sqrt_le_sqrt (drawing G B M _ t.narrow)).trans
    (r.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (keeping G B M t) f₂)) f₁))
  have h' : Near ((softened G true).chance B) ((RealKem.shut G).chance B) _ _ :=
    h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (shutting G B M t) g₂)) g₁)
  exact near_join r' h' (chance_nonneg ..) (add_nonneg (chance_nonneg ..) (g₄.trans g₂)) (f₄.trans f₂) (g₃.trans g₁)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Seal.Wider
