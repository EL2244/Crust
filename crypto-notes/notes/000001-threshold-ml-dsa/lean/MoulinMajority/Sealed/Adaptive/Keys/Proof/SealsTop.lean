import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsShutting
import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsDrawing
import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsKeeping
/-! # From real seals to ideal ones: counts, gains and the joined bound -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type} {W : Gear G}

def wants : Svc G → Bool := fun | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
def bad : Svc G → Bool := fun | .wish _ (.old _ (.close _ _ S ..)) | .wish _ (.old _ (.due _ S _)) => 256 < S.card | _ => false

/-! ## The layer over the box that sets values anew -/
abbrev asked : Boxed G ⊕ Spots G → Bool := onBelow (· matches .ask _)
theorem obeys_only {Z : Type} {V : Z → Type} {P : Z → Prop} {L : α → Prop} {p : Prog Z V α} (h : Obeys P L p) : Only P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
/-- The cells that do not lie in the box. -/
def Aside (z : Spots G) : Prop := Plain z ∨ ∃ o l a b v, z = tagCell o l a b v
theorem calls_low (d : Picks G) {p : Low G α} (h : Only Aside p) : Law.Calls asked (low d p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih =>
    show Law.Calls asked (pick d z >>= fun y => low d (k y)) 0
    rcases h.1 with u | ⟨o, l, a, b, v, rfl⟩
    · rw [pick_plain d u]; exact ⟨le_rfl, fun y => ih y (h.2 y)⟩
    · simp only [pick]; cases d (o, l, a, b, v)
      exacts [⟨le_rfl, fun y => ih y (h.2 y)⟩, ih _ (h.2 _)]
theorem aside_tag {c : Chest G} {i κ l j out v} : Only Aside (tagOf W c i κ l j out v) := tag_only (fun _ => .inl) fun _ => .inr ⟨_, _, _, _, _, rfl⟩
theorem calls_list {A : Type} {f : A → Code G α} {k : ℕ} (h : ∀ a, Law.Calls asked (f a) k) (l : List A) : Law.Calls asked (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact then_le (spends_any (h a)) (fun _ _ => then_le (b := 0) (spends_any ih) (fun _ _ => trivial) le_rfl) (by simp [Nat.add_mul, Nat.add_comm])
theorem calls_spot (x : Pt G) : Law.Calls asked (spot x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_due (s : Mid G) (d i κ l v S) : Law.Calls asked (dueAt W s d i κ l v S) 0 := by
  unfold dueAt; dsimp only; split_ifs
  · exact Law.calls_map.2 (calls_list (k := 0) (fun _ => calls_low _ aside_tag) _)
  · refine then_le (b := 0) (spends_any (calls_list (k := 0) (fun _ => ?_) _)) (fun _ _ => ⟨le_rfl, fun r => ?_⟩) le_rfl
    · split_ifs; exacts [trivial, calls_low _ aside_tag]
    · cases r; exacts [fun _ _ => trivial, trivial]
/-- A call of an oracle is answered by at most one call. -/
theorem one_low (d : Picks G) {P} {p : Low G α} (h : One P p) : (∀ k, Weigh (· matches .ask _) k (low d p) (max k 1)) ∧ Law.Calls asked (low d p) 1 := by
  cases p with
  | ret => exact ⟨fun _ => trivial, trivial⟩
  | draw => exact h.elim
  | ask z k =>
    obtain ⟨f, e⟩ := Classical.axiomOfChoice h.2
    obtain rfl : k = fun y => .ret (f y) := funext e
    have side {z} {f : Below G z → α} : (∀ k, Weigh (· matches .ask _) k (Prog.ask (.inr z) (fun y => .ret (f y)) : Code G α) (max k 1)) ∧
        Law.Calls asked (Prog.ask (.inr z) (fun y => .ret (f y)) : Code G α) 1 :=
      ⟨fun _ => And.intro (le_max_right ..) fun _ => trivial, Nat.zero_le _, fun _ => trivial⟩
    have e : low d (.ask z fun y => .ret (f y)) = pick d z >>= fun y => .ret (f y) := rfl
    rw [e]
    rcases spots_cases z with u | ⟨o, l, a, b, v, rfl⟩ | ⟨l, y, v, i, rfl⟩ | ⟨v, j, i, y, rfl⟩ | ⟨l, v, i, rfl⟩ | ⟨v, j, i, rfl⟩
    · rw [pick_plain d u]; exact side
    · simp only [pick]; cases d (o, l, a, b, v)
      exacts [side, ⟨fun _ => trivial, trivial⟩]
    iterate 2 exact ⟨fun _ => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    all_goals exact side
theorem low_map {β} (d : Picks G) (f : α → β) (p : Low G α) : low d (f <$> p) = f <$> low d p := Hop.via_map ..
theorem calls_redrawing (x : Svc G) (s) (u : ¬ x.marked) (b : bad x = false) :
    Law.Calls asked (redrawing W x s) ((wants x).toNat + 256 * (isClose x).toNat) := by
  have zero {x : Svc G} (c : isClose x = false) {n} (h : Only Aside (mid W true true false x s.1)) : Law.Calls asked (redrawing W x s) n := by
    rw [redrawing_other c]; exact Law.calls_map.2 (Law.calls_mono (calls_low _ h) (Nat.zero_le _))
  by_cases f : flat x
  · exact zero (flat_other f) (only_mono (obeys_only (flat_obeys' f false s.1)) fun _ => .inl)
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact (u rfl).elim
  · rw [redrawing_other rfl, mid_want _ _ _ _ rfl]; split_ifs
    · trivial
    simp only [Mid.want]
    rw [@answer_real G W (now s.1), low_map]
    exact Law.calls_map.2 (Law.calls_map.2 (one_low _ (one_seen' ..)).2)
  · have hS : (others S i).length ≤ 256 := by
      have : ¬ 256 < S.card := fun c => by simp [bad, c] at b
      rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans (by omega)
    simp only [redrawing]; split_ifs
    · trivial
    refine then_le (b := 257) (spends_any (calls_list (k := 0) (fun _ => calls_low _ aside_tag) _)) (fun give _ =>
      then_le (b := 257) (spends_any (calls_due ..)) (fun due _ => ?_) le_rfl) le_rfl
    have pad (h : List Dig) {β} (f : Stream → β) : Law.Calls asked (spot (.cover l (total due.1) v i) >>= fun p => (pure (f p) : Code G β)) 1 :=
      ⟨le_rfl, fun _ => trivial⟩
    cases last
    swap
    · refine then_le (b := 1) (spends_any (calls_list (k := 1) (fun _ => Law.calls_map.2 (calls_spot _)) _)) (fun h _ => pad h _) ?_
      rw [List.length_zip]; omega
    · exact Law.calls_mono (pad [] _) (by omega)
  all_goals
    refine zero rfl ?_
    rw [mid_want _ _ _ _ rfl]; simp only [Mid.want]; split_ifs
  any_goals exact trivial
  exacts [Only.map _ (only_mapM fun _ _ => aside_tag), Only.map _ aside_tag]
theorem redraw_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M n} (hv : v.Bounds Svc.marked B) (t : Tame B M) (w : Law.Calls wants (B ()) n) :
    (v.under (max · 1) (n + 256 * M)).Bounds (· matches .ask _) ((toRedraw W).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toRedraw W) Svc.marked _ (max · 1) fun x s u => ?_).1 ⟨(start 0 0, fun _ => none)⟩ B v _ (fun _ K _ x _ => ?_) hv
  · rcases x with z | x | x | z | j | j | ⟨i, x⟩
    · exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · refine ⟨low s.2 (seen s.1.toChest x), ?_, (one_low _ (one_seen' ..)).1⟩
      show _ <$> low s.2 (_ <$> @Mid.answer G W s.1 (now s.1) true false x) = _
      rw [@answer_real G W (now s.1), low_map, Functor.map_map]; rfl
    · refine ⟨low s.2 (s.1.toChest.more peek x), ?_, (one_low _ (one_more ..)).1⟩
      show _ <$> low s.2 (_ <$> s.1.toChest.more peek x) = _
      rw [low_map, Functor.map_map]; rfl
    all_goals cases u
  · exact mine_of (toRedraw W) Svc.marked bad wants isClose _ 256 calls_redrawing (fun _ _ _ => trivial) (B ()) _ _ _ _ t.narrow w t.closes le_rfl

/-! ## The route into the game Hide -/
abbrev Veiled (G : Setup) := Hide.Call.Reply (Svc.Ans (G := G)) (Spot.Ans (G := G))
def route : (x : Svc G) → Hide.Player (Svc.Ans (G := G)) (Spot.Ans (G := G)) x.Ans
  | .ora z => .ask (.ask (.ora z)) .ret
  | .ask x => .ask (.ask (.point x)) .ret
  | .more x => .ask (.ask (.more x)) .ret
  | .wish i (.old _ (.pub x)) => .ask (.look (.pub i x)) .ret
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
  rw [MoulinMajority.Sessions.serve_plain]
  generalize B () = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 6 exact congrArg (Prog.ask _) (funext ih)
    cases x with
    | old κ x => cases x <;> exact congrArg (Prog.ask _) (funext ih)
    | _ => exact congrArg (Prog.ask _) (funext ih)
theorem route_answer (b : Bool) (x : Svc G) (s : Mid G) : (route x).serve ((hider W).answer b) s = soft W b x s := by
  have e (c) : (Prog.ask c .ret : Hide.Player (Svc.Ans (G := G)) (Spot.Ans (G := G)) _).serve ((hider W).answer b) s = (hider W).answer b c s :=
    bind_pure ((hider W).answer b c s)
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 exact e _
  cases x with
  | old κ x => cases x <;> exact e _
  | _ => exact e _
theorem hide_eq (b : Bool) (B : Caller (Svc.Ans (G := G))) :
    Hide.chance (hider W) b ((toHide G).run B ()) (fun a (s : Mid G) => pure (won a s)) = (hosted (soft W b)).chance B := by
  rw [toHide_run, hosted_eq]; unfold Hide.chance
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun K => congrArg (Prog.draw _) (funext fun x => ?_)))
  show ((B ()).via route).serve ((hider W).answer b) _ >>= _ = _
  exact congrArg (· >>= _) ((Common.serve_via ..).trans (congrArg ((B ()).serve · _) (funext fun x => funext (route_answer b x))))
theorem hide_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M} (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id 0).Bounds (· matches .ask _) ((toHide G).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toHide G) Svc.marked _ id fun x s u => ?_).1 ⟨()⟩ B v _ (fun _ => ?_) hv
  · rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 3 exact ⟨_, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals cases u
  · refine mine_of (toHide G) Svc.marked bad (fun _ => false) (fun _ => false) _ 0 (fun x s u _ => ?_) (fun _ _ _ => trivial) (B ()) _ 0 0 0 t.narrow
      (MoulinMajority.Sessions.calls_none _) (MoulinMajority.Sessions.calls_none _) le_rfl
    rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 3 exact (u rfl).elim
    iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
    cases x with
    | old κ x => cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem looks (p : Served G α) : ∀ n, Law.Calls wants p n → Law.Calls (· matches .look _) (p.via route) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    have quiet (r) : Law.Calls (· matches .look _) ((k r).via route) n := Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le ..)
    rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 6 exact ⟨Nat.zero_le _, quiet⟩
    cases x with
    | old κ x => cases x with
      | pub | due | expects => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
      | _ => exact ⟨Nat.zero_le _, quiet⟩
    | _ => exact ⟨Nat.zero_le _, quiet⟩

theorem toShut : ToShut := fun G W B v M mono hv t own => by
  have p : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  obtain ⟨n, w, l⟩ : ∃ n, Law.Calls wants (B ()) n ∧ n + 256 * M ≤ inside G M :=
    ⟨_, t.wishes, by unfold inside; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]⟩
  have l₁ : 0 + 1 * (n + 256 * M) ≤ inside G M := by omega
  have l₂ : n + 1 * 0 ≤ inside G M := by omega
  have r := tools.redraws (Pt G) (Party G → Mark) Stream ((toRedraw W).run B) _ M _ false p
    (by convert redraw_gains (W := W) hv t w using 2; rename_i x; cases x <;> rfl)
  have h := tools.hides _ _ _ _ ((toHide G).run B) _ _ _ p (by convert hide_gains hv t using 2; rename_i x; cases x <;> rfl)
    (by rw [toHide_run]; convert looks _ _ w using 2; rename_i x; cases x <;> rfl) _ _ (hider W)
    (fun a (s : Mid G) => pure (won a s)) hider_ok hidden
  rw [hide_eq, hide_eq] at h
  simp only [Gains.under, max_self, id, Bool.not_false] at r h
  obtain ⟨f₁, f₂, -, f₄⟩ := mono.fresh _ _ M _ l₁ p
  obtain ⟨g₁, g₂, g₃, g₄⟩ := mono.hide _ _ _ _ l₂ p le_rfl
  have r' : Near ((cleaned W).chance B) ((hosted (soft W true)).chance B) _ _ := (Real.sqrt_le_sqrt ((wary_le false own).1.trans (drawing G W B M _))).trans
    (r.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (keeping G W B M t.closes) f₂)) f₁))
  have h' : Near ((hosted (soft W true)).chance B) ((shut W).chance B) _ _ :=
    h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add ((shutting G W B).trans (wary_le true own).2) g₂)) g₁)
  exact near_join r' h' (chance_nonneg ..) (add_nonneg (chance_nonneg ..) (g₄.trans g₂)) (f₄.trans f₂) (g₃.trans g₁)
end MoulinMajority.Adaptive.Sealed.Keys.Seal
