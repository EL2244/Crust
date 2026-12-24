import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsShutting
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsDrawing
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsKeeping
import Common.Hops.Proof.ToolsHold
/-! # From real seals to ideal ones: counts, gains and the joined bound -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

def wants : Svc G → Bool := fun | .want _ (.ora _) => false | .want .. => true | _ => false
def bad : Svc G → Bool := fun | .want _ (.close _ _ S ..) | .want _ (.due _ S _) => 128 < S.card | _ => false
def isClose : Svc G → Bool := (· matches .want _ (.close ..))
theorem mine_of {I Q Q' I' α α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Common.Layer I R α I' R' α') (o bad o₁ o₂ : Q → Bool) (c) (w : ℕ)
    (step : ∀ x s, ¬ o x → bad x = false → Law.Calls c (L.host x s) ((o₁ x).toNat + w * (o₂ x).toNat)) (last : ∀ a s n, Law.Calls c (L.last a s) n)
    (p : Prog Q R α) : ∀ s n₁ n₂ N, Law.Calls bad p 0 → Law.Calls o₁ p n₁ → Law.Calls o₂ p n₂ → n₁ + w * n₂ ≤ N → L.Mine o c p s N := by
  induction p with
  | ret a => exact fun s _ _ N _ _ _ _ => last a s N
  | draw q k ih => exact fun s n₁ n₂ N b u v l x m => ih x s n₁ n₂ N (b x m) (u x m) (v x m) l
  | ask x k ih =>
    intro s n₁ n₂ N b u v l
    have nb : bad x = false := by simpa using b.1
    have b' (r) : Law.Calls bad (k r) 0 := by simpa [nb] using b.2 r
    have m := Nat.mul_le_mul_left w v.1; have u₁ := u.1
    have e : w * (n₂ - (o₂ x).toNat) = w * n₂ - w * (o₂ x).toNat := Nat.mul_sub ..
    unfold Layer.Mine
    split_ifs with a
    · exact fun r => ih r s _ _ N (b' r) (u.2 r) (v.2 r) (by omega)
    · exact Law.spends_of_calls (step x s a nb) (by omega) fun r n h => ih r.1 r.2 _ _ n (b' _) (u.2 _) (v.2 _) (by omega)

/-! ## The layer over the box that sets values anew -/
abbrev asked : Boxed G ⊕ Cell G ⊕ Ora → Bool := onBelow (· matches .ask _)
theorem then_le {Q β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {a b n : ℕ}
    (h : Law.Spends c p a fun x _ => P x) (h' : ∀ x, P x → Law.Calls c (f x) b) (l : a + b ≤ n) : Law.Calls c (p >>= f) n := by
  show Law.Calls c (p.bind f) n
  induction p generalizing a n with
  | ret x => exact Law.calls_mono (h' x h) (by omega)
  | draw q k ih => exact fun x m => ih x (h x m) l
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem spends_any {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {a : ℕ} (h : Law.Calls c p a) : Law.Spends c p a fun _ _ => True :=
  Law.spends_of_calls h le_rfl fun _ _ _ => trivial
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
theorem calls_mark (s : Mid G) (d l j i v) : Law.Calls asked (markAt s d l j i v) 0 := by
  unfold markAt
  cases d (l, j, i, v)
  exacts [calls_low _, trivial]
theorem calls_spot (x : Pt G) : Law.Calls asked (spot x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_due (s : Mid G) (d i l v S) : Law.Calls asked (dueAt s d i l v S) 0 := by
  unfold dueAt; dsimp only; split_ifs
  · exact Law.calls_map.2 (calls_list (k := 0) (fun _ => calls_mark ..) _)
  · refine then_le (b := 0) (spends_any (calls_list (k := 0) (fun _ => ?_) _)) (fun _ _ => ⟨le_rfl, fun r => ?_⟩) le_rfl
    · split_ifs; exacts [trivial, calls_mark ..]
    · cases r; exacts [fun _ _ => trivial, trivial]
/-- A call of an oracle is answered by at most one call. -/
theorem weigh_ask (s : Mid G) (d x k) : Weigh (· matches .ask _) k (askAt s d x) (max k 1) := by
  unfold askAt
  refine ask_all (Code G) s (fun _ p => Weigh (· matches .ask _) k p (max k 1)) x (fun c p => ?_) (fun l a b v _ => ?_) ?_
  · rw [cellAt_plain p]; exact And.intro (le_max_right ..) fun _ => trivial
  · simp only [cellAt, markAt]; cases d (l, a, b, v)
    exacts [And.intro (le_max_right ..) fun _ => trivial, trivial]
  · cases x <;> first | exact And.intro (le_max_right ..) fun _ => trivial | exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
theorem calls_ask (s : Mid G) (d x) : Law.Calls asked (askAt s d x) 1 := by
  unfold askAt
  refine ask_all (Code G) s (fun _ p => Law.Calls asked p 1) x (fun c p => ?_) (fun l a b v _ => Law.calls_mono (calls_mark s d l a b v) (Nat.zero_le _)) ?_
  · rw [cellAt_plain p]; exact Law.calls_mono (calls_low _) (Nat.zero_le _)
  · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact Law.calls_mono (calls_low _) (Nat.zero_le _)
theorem calls_redrawing (x : Svc G) (s) (u : ¬ x.marked) (b : bad x = false) : Law.Calls asked (redrawing x s) ((wants x).toNat + 128 * (isClose x).toNat) := by
  by_cases f : flat x
  · rw [flat_redrawing f]; exact Law.calls_map.2 (Law.calls_mono (calls_low _) (Nat.zero_le _))
  rcases x with z | x | z | j | ⟨i, x⟩
  any_goals exact (f rfl).elim
  · exact (u rfl).elim
  cases x with
  | pub x => simp only [redrawing]; split_ifs; exacts [trivial, Law.calls_map.2 (calls_ask ..)]
  | due v S y =>
    simp only [redrawing]; split_ifs
    exacts [trivial, Law.calls_map.2 (Law.calls_mono (calls_list (k := 0) (fun _ => calls_mark ..) _) (Nat.zero_le _))]
  | expects v j y =>
    simp only [redrawing]; split_ifs
    exacts [trivial, Law.calls_map.2 (Law.calls_mono (calls_mark ..) (Nat.zero_le _))]
  | close l v S last m =>
    have hS : (others S i).length ≤ 128 := by
      have : ¬ 128 < S.card := fun c => by simp [bad, c] at b
      rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans (by omega)
    simp only [redrawing]; split_ifs
    · trivial
    refine then_le (b := 129) (spends_any (calls_list (k := 0) (fun _ => calls_mark ..) _)) (fun give _ =>
      then_le (b := 129) (spends_any (calls_due ..)) (fun due _ => ?_) le_rfl) le_rfl
    have pad (h : List Dig) {β} (f : Stream → β) : Law.Calls asked (spot (.cover l (total due.1) v i) >>= fun p => (pure (f p) : Code G β)) 1 :=
      ⟨le_rfl, fun _ => trivial⟩
    cases last
    swap
    · refine then_le (b := 1) (spends_any (calls_list (k := 1) (fun _ => Law.calls_map.2 (calls_spot _)) _)) (fun h _ => pad h _) ?_
      rw [List.length_zip]; omega
    · exact Law.calls_mono (pad [] _) (by omega)
  | _ => exact (f rfl).elim
theorem redraw_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M n} (hv : v.Bounds Svc.marked B) (t : Tame B M) (w : Law.Calls wants (B ()) n) :
    (v.under (max · 1) (n + 128 * M)).Bounds (· matches .ask _) ((toRedraw G).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toRedraw G) Svc.marked _ (max · 1) fun x s u => ?_).1 ⟨({ vault := { keys := 0 } }, fun _ => none)⟩ B v _ (fun _ K _ => ?_) hv
  · rcases x with z | x | z | j | ⟨i, x⟩
    · exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · exact ⟨askAt s.1 s.2 x, rfl, weigh_ask _ _ _⟩
    all_goals cases u
  · exact mine_of (toRedraw G) Svc.marked bad wants isClose _ 128 calls_redrawing (fun _ _ _ => trivial) (B ()) _ _ _ _ t.narrow w t.closes le_rfl

/-! ## The route into the game Hide -/
abbrev Veiled (G : Setup) := Hide.Call.Reply (Svc.Ans (G := G)) (Spot.Ans (G := G))
def route : (x : Svc G) → Hide.Player (Svc.Ans (G := G)) (Spot.Ans (G := G)) x.Ans
  | .ora z => .ask (.ask (.ora z)) .ret
  | .ask x => .ask (.ask (.point x)) .ret
  | .want i (.pub x) => .ask (.look (.pub i x)) .ret
  | .want i (.due v S y) => .ask (.look (.due i v S y)) .ret
  | .want i (.expects v j y) => .ask (.look (.expects i v j y)) .ret
  | x => .ask (.send x) .ret
def toHide (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Veiled G) Bool where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), ())
  host x s := (·, s) <$> alone (route x)
  last b _ := pure b
theorem aside_alone {Q : Type} {R : Q → Type} (ν) (p : Prog Q R α) : aside ν (alone p) = p := by
  have : ∀ t, Prod.fst <$> (alone p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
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
    rcases x with z | x | z | j | ⟨i, x⟩
    iterate 4 exact congrArg (Prog.ask _) (funext ih)
    cases x <;> exact congrArg (Prog.ask _) (funext ih)
theorem route_answer (b : Bool) (x : Svc G) (s : Mid G) : (route x).serve ((hider G).answer b) s = soft b x s := by
  have e (c) : (Prog.ask c .ret : Hide.Player (Svc.Ans (G := G)) (Spot.Ans (G := G)) _).serve ((hider G).answer b) s = (hider G).answer b c s :=
    bind_pure ((hider G).answer b c s)
  rcases x with z | x | z | j | ⟨i, x⟩
  iterate 4 exact e _
  cases x <;> exact e _
theorem hide_eq (b : Bool) (B : Caller (Svc.Ans (G := G))) :
    Hide.chance (hider G) b ((toHide G).run B ()) (fun a (s : Mid G) => pure (a && decide s.Apart)) = (softened G b).chance B := by
  rw [toHide_run, softened, on_eq]; unfold Hide.chance
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun K => ?_))
  show ((B ()).via route).serve ((hider G).answer b) _ >>= _ = _
  exact congrArg (· >>= _) ((Common.serve_via ..).trans (congrArg ((B ()).serve · _) (funext fun x => funext (route_answer b x))))
theorem hide_gains {B : Caller (Svc.Ans (G := G))} {v : Gains} {M} (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id 0).Bounds (· matches .ask _) ((toHide G).run B) := by
  refine (tools.passes _ _ _ _ _ _ _ _ (toHide G) Svc.marked _ id fun x s u => ?_).1 ⟨()⟩ B v _ (fun _ => ?_) hv
  · rcases x with z | x | z | j | ⟨i, x⟩
    · exact ⟨_, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨_, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals cases u
  · refine mine_of (toHide G) Svc.marked bad (fun _ => false) (fun _ => false) _ 0 (fun x s u _ => ?_) (fun _ _ _ => trivial) (B ()) _ 0 0 0 t.narrow
      (MoulinMajority.Sessions.calls_none _) (MoulinMajority.Sessions.calls_none _) le_rfl
    rcases x with z | x | z | j | ⟨i, x⟩
    iterate 2 exact (u rfl).elim
    iterate 2 exact ⟨le_rfl, fun _ => trivial⟩
    cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem looks (p : Serving G α) : ∀ n, Law.Calls wants p n → Law.Calls (· matches .look _) (p.via route) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    have quiet (r) : Law.Calls (· matches .look _) ((k r).via route) n := Law.calls_mono (ih r _ (h.2 r)) (Nat.sub_le ..)
    rcases x with z | x | z | j | ⟨i, x⟩
    iterate 4 exact ⟨Nat.zero_le _, quiet⟩
    cases x with
    | pub | due | expects => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    | _ => exact ⟨Nat.zero_le _, quiet⟩

theorem near_join {a b c x e x' e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (b0 : 0 ≤ b) (c0 : 0 ≤ c + e') (e0 : 0 ≤ e) (x0 : 0 ≤ x') :
    Near a c (x + x') (e + e') := by
  have : √(b + e) ≤ √(c + (e + e')) + x' := by
    have s := Real.sq_sqrt b0; have s' := Real.sq_sqrt c0; have s'' := Real.sq_sqrt (add_nonneg c0 e0)
    have m : √(c + e') ≤ √(c + e' + e) := Real.sqrt_le_sqrt (by linarith)
    have hb : √b ^ 2 ≤ (√(c + e') + x') ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [show c + (e + e') = c + e' + e by ring]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right m x0]
  unfold Near at h ⊢; linarith
theorem toShut : ToShut := fun G B v M mono hv t => by
  have p : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  obtain ⟨n, w, l⟩ : ∃ n, Law.Calls wants (B ()) n ∧ n + 128 * M ≤ inside G M :=
    ⟨_, t.wants, by unfold inside; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]⟩
  have l₁ : 0 + 1 * (n + 128 * M) ≤ inside G M := by omega
  have l₂ : n + 1 * 0 ≤ inside G M := by omega
  have r := tools.redraws (Pt G) (Party G → Mark) Stream ((toRedraw G).run B) _ M _ false p
    (by convert redraw_gains hv t w using 2; rename_i x; cases x <;> rfl)
  have h := tools.hides _ _ _ _ ((toHide G).run B) _ _ _ p (by convert hide_gains hv t using 2; rename_i x; cases x <;> rfl)
    (by rw [toHide_run]; convert looks _ _ w using 2; rename_i x; cases x <;> rfl) _ _ (hider G)
    (fun a (s : Mid G) => pure (a && decide s.Apart)) hider_ok hidden
  rw [hide_eq, hide_eq] at h
  simp only [Gains.under, max_self, id, Bool.not_false] at r h
  obtain ⟨f₁, f₂, -, f₄⟩ := mono.fresh _ _ M _ l₁ p
  obtain ⟨g₁, g₂, g₃, g₄⟩ := mono.hide _ _ _ _ l₂ p le_rfl
  have r' : Near ((guarded G).chance B) ((softened G true).chance B) _ _ := (Real.sqrt_le_sqrt (drawing G B M _)).trans
    (r.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (keeping G B M t.closes) f₂)) f₁))
  have h' : Near ((softened G true).chance B) ((shut G).chance B) _ _ :=
    h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (shutting G B) g₂)) g₁)
  exact near_join r' h' (chance_nonneg ..) (add_nonneg (chance_nonneg ..) (g₄.trans g₂)) (f₄.trans f₂) (g₃.trans g₁)
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
