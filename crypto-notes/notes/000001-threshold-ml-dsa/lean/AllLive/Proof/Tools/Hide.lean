import AllLive.Proof.Tools.Aside
/-! # Names that are never shown

A game's code calls an oracle at public names, at the hidden name of a handle, and elsewhere. In one world a handle has a
name, drawn at the start or kept in a cell, and in the other it has cells of its own. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {N H X O Z I Q α β σ : Type} {Y : X → Type} {VO : O → Type} {V : Z → Type} {R : Q → Type}

inductive Ask (N H X O : Type) | pub (n : N) (x : X) | sec (h : H) (x : X) | other (z : O)
abbrev Ask.Ans (Y : X → Type) (VO : O → Type) : Ask N H X O → Type | .pub _ x => Y x | .sec _ x => Y x | .other z => VO z
def Ask.isPub : Ask N H X O → Bool | .pub .. => true | _ => false
def Ask.isOpen : Ask N H X O → Bool | .sec .. => false | _ => true
abbrev Cells (N H : Type) (Y : X → Type) (VO : O → Type) : Keyed.Cell N H X ⊕ O → Type := Two (Keyed.Cell.Ans Y) VO
/-- The cells that a call reads: under the name of its handle, or in the handle's own cell if `late` holds. -/
def route (late : Bool) : (a : Ask N H X O) → Prog (Keyed.Cell N H X ⊕ O) (Cells N H Y VO) (a.Ans Y VO)
  | .pub n x => call (R := Cells N H Y VO) (.inl (.base n x))
  | .sec h x => if late then call (R := Cells N H Y VO) (.inl (.own h x)) else do
      call (R := Cells N H Y VO) (.inl (.base (← call (R := Cells N H Y VO) (.inl (.name h))) x))
  | .other z => call (R := Cells N H Y VO) (.inr z)
/-- The cells that a call reads when the names are `k`. -/
def named (k : H → N) : (a : Ask N H X O) → Prog (Keyed.Cell N H X ⊕ O) (Cells N H Y VO) (a.Ans Y VO)
  | .sec h x => call (R := Cells N H Y VO) (.inl (.base (k h) x))
  | a => route true a

abbrev any : H → X → Prop := fun _ _ => True
abbrev Boxed (N H : Type) (Y : X → Type) (VO : O → Type) : Keyed.Call N (any (H := H) (X := X)) ⊕ O → Type :=
  Two (Keyed.Call.Reply Y any) VO
def toBox : (a : Ask N H X O) → Prog _ (Boxed N H Y VO) (a.Ans Y VO)
  | .pub n x => call (R := Boxed N H Y VO) (.inl (.ask n x))
  | .sec h x => call (R := Boxed N H Y VO) (.inl (.eval h x trivial))
  | .other z => call (R := Boxed N H Y VO) (.inr z)
def inBox (late : Bool) : (c : Keyed.Call N (any (H := H) (X := X))) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (c.Reply Y any)
  | .ask n x => call (Keyed.Cell.base n x)
  | .eval h x _ => if late then call (Keyed.Cell.own h x) else do call (Keyed.Cell.base (← call (Keyed.Cell.name h)) x)
  | .show h => call (Keyed.Cell.name h)
def isShow : Keyed.Call N (any (H := H) (X := X)) → Bool | .show _ => true | _ => false
theorem serve_unshown {τ : Type} {g : (c : Keyed.Call N (any (H := H) (X := X))) → τ → Prog Z V (c.Reply Y any × τ)}
    {r : (c : Keyed.Call N (any (H := H) (X := X))) → Prog Z V (c.Reply Y any)} {t : τ}
    (e : ∀ c, isShow c = false → g c t = (·, t) <$> r c) {p : Prog _ (Keyed.Call.Reply Y any) α} (h : p.Calls isShow 0) :
    p.serve g t = (·, t) <$> p.via r := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs γ l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | hc x k ih =>
    have c0 : isShow x = false := by have := h.1; revert this; cases isShow x <;> simp
    simp only [serve_seq, serve_call, Common.via_bind, Common.via_call, e x c0, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun y => ih y (by have := h.2 y; rw [Nat.zero_sub] at this; exact this))
theorem aside_box (νO : (z : O) → PMF (VO z)) (late : Bool) (p : Prog (Ask N H X O) (Ask.Ans Y VO) α) (T) :
    ((p.via toBox).serve (keeps νO) T).via (inBox late) = (p.via (route late)).serve (keeps νO) T := by
  rw [Common.serve_via, Common.serve_via, Common.via_serve]
  congr 1; funext a T
  rcases a with _ | _ | z
  · rfl
  · cases late <;> rfl
  · simp only [toBox, route, serve_call, keeps]; cases T z <;> rfl

variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x)) (νO : (z : O) → PMF (VO z))
/-- The chance of a program in one of the two worlds. -/
def world (late : Bool) (p : Prog (Ask N H X O) (Ask.Ans Y VO) Bool) : ℝ :=
  (lazy (laws (Keyed.Cell.law ν) νO) (p.via (route late)) (fun _ => none) true).toReal
theorem box_world {τ : Type} (late : Bool) (g : (c : Keyed.Call N (any (H := H) (X := X))) → τ → Prog _ (Keyed.Cell.Ans Y) (c.Reply Y any × τ))
    (t : τ) (e : ∀ c, isShow c = false → g c t = (·, t) <$> inBox late c) (p : Prog (Ask N H X O) (Ask.Ans Y VO) Bool) :
    (box (Keyed.Cell.law ν) t g fun _ => True).chance (fun _ => aside νO (p.via toBox)) = world ν νO late p := by
  have q : (aside νO (p.via toBox)).Calls isShow 0 := by
    refine Prog.Calls.map (Prog.Calls.serve (o := onBelow isShow) (k := 1) (m := 0) (fun c T => ?_)
      (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun a => ?_) (Prog.Calls.none _ _)) _)
    · rcases c with c | z
      · exact Prog.Calls.map (by simpa using Prog.Calls.call c)
      · simp only [keeps]; cases T z <;> [exact fun _ => trivial; trivial]
    · rcases a with _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  rw [Hop.box, chance_on, world, lazy_aside, play, pure_bind, serve_unshown e q, bind_map_left]
  simp only [decide_true, Bool.and_true, bind_pure, aside, Common.via_map, aside_box]

variable [Fintype H] [∀ x, Countable (Y x)]
/-- The step from hidden names to cells of their own. An oracle call is one call at a public name or elsewhere, and each
step makes at most `w` calls at public names. -/
theorem hide (f : Prog (Ask N H X O) (Ask.Ans Y VO) (I × σ)) (h : (x : Q) → σ → Prog (Ask N H X O) (Ask.Ans Y VO) (R x × σ))
    (l : α → σ → Prog (Ask N H X O) (Ask.Ans Y VO) Bool) (o : Q → Bool) [Nonempty σ] {A : I → Prog Q R α} {v : Gains} {M w : ℕ}
    (ora : ∀ x s, o x → ∃ p, h x s = (·, s) <$> p ∧ Law.Plain Ask.isOpen p 1) (first : Law.Calls Ask.isPub f w)
    (host : ∀ x s, ¬ o x → Law.Calls Ask.isPub (h x s) w) (last : ∀ a s, Law.Calls Ask.isPub (l a s) w)
    (hv : v.Bounds o A) (hs : Sends o A M) : let μ : ℝ := Fintype.card H / Fintype.card N
    Near (world ν νO false (play f h l A)) (world ν νO true (play f h l A)) (v.hideX 1 (w * (M + 2)) μ)
      (v.hideE 1 (w * (M + 2)) μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  let L : Layer I R α Unit (Keyed.Call.Reply (N := N) Y (any (H := H))) Bool :=
    ⟨σ, O, VO, νO, fun _ => f.via toBox, fun x s => (h x s).via toBox, fun a s => (l a s).via toBox⟩
  let o' : Keyed.Call N (any (H := H) (X := X)) → Bool := (· matches .ask ..)
  have prof : L.Profile o o' (max · 1) := fun x s m => by
    obtain ⟨p, e, pl⟩ := ora x s m
    refine ⟨p.via toBox, by simp only [L, e, Common.via_map], fun k => ?_⟩
    rcases p with a | _ | ⟨c, g⟩
    · trivial
    · exact pl.elim
    · have end' (y) : Weigh o' k ((g y).via toBox) 0 := by
        have := pl.2.2 y
        rcases e' : g y with _ | _ | _ <;> rw [e'] at this
        · trivial
        · exact this.elim
        · exact absurd this.2.1 (by simp)
      rcases c with _ | _ | _
      · exact ⟨rfl, le_max_left .., fun y => weigh_mono (end' y) (Nat.zero_le _)⟩
      · exact absurd pl.1 (by simp [Ask.isOpen])
      · exact ⟨le_max_right .., fun y => weigh_mono (end' y) (Nat.zero_le _)⟩
  have cnt {γ : Type} {p : Prog (Ask N H X O) (Ask.Ans Y VO) γ} (c : Law.Calls Ask.isPub p w) :
      Law.Calls (onBelow o') (p.via toBox) w := by
    have := calls_via (c' := onBelow o') (r := toBox (N := N) (H := H) (Y := Y) (VO := VO)) (k := 1) c fun a => by
      rcases a with _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
    rwa [one_mul] at this
  have own := (owns _ _ _ _ _ _ _ _ L o (onBelow o') A M hs).1 (fun _ => True) w
    ⟨fun _ => spends_of (cnt first) (leaves_true _), fun x s m _ => spends_of (cnt (host x s m)) (leaves_true _),
      fun a s _ => cnt (last a s)⟩
  have pass := (passes _ _ _ _ _ _ _ _ L o o' _ prof).1 inferInstance A v _ own hv
  have := keys N H X Y any ν (Fintype.card H) (L.run A) (v.under (max · 1) (w * (M + 2))) (fun x => Finset.card_le_univ _)
    (by convert pass using 1; funext c; cases c <;> rfl)
  have run : L.run A = fun _ => aside νO ((play f h l A).via toBox) := by funext u; rw [via_play]; rfl
  rw [run, Keyed.early, Keyed.late, box_world ν νO false, box_world ν νO true] at this
  · simpa only [Gains.under, max_self, zero_add, one_mul] using this
  · rintro (_ | _ | _) c <;> first | rfl | cases c
  · rintro (_ | _ | _) c <;> first | rfl | cases c

/-! ## Reading the two worlds -/
omit [Fintype H] [∀ x, Countable (Y x)] in
/-- A program on other oracles, whose points stand one to one for cells. -/
theorem lazy_rename {νZ : (z : Z) → PMF (V z)} (e : Z → Keyed.Cell N H X ⊕ O) (m : (z : Z) → Cells N H Y VO (e z) → V z)
    (he : Injective e) (hm : ∀ z, (laws (Keyed.Cell.law ν) νO (e z)).map (m z) = νZ z) (p : Prog Z V β) :
    lazy (laws (Keyed.Cell.law ν) νO) (p.via fun z => m z <$> call (e z)) (fun _ => none) = lazy νZ p fun _ => none :=
  tables.1 _ _ _ _ _ νZ _ e m p he hm
omit [∀ x, Countable (Y x)] in
/-- The names may be drawn at the start. -/
theorem world_named (p : Prog (Ask N H X O) (Ask.Ans Y VO) Bool) : world ν νO false p =
    (lazy (laws (Keyed.Cell.law ν) νO) (sample (unif (H → N)) >>= fun k => p.via (named k)) (fun _ => none) true).toReal := by
  let W : (Keyed.Cell N H X ⊕ O) ⊕ H → Type := Two (Cells N H Y VO) fun _ => N
  let r : (a : Ask N H X O) → Prog _ W (a.Ans Y VO) := fun
    | .sec h x => do call (R := W) (.inl (.inl (.base (← call (R := W) (.inr h)) x)))
    | a => (route true a).via pub
  let e : Keyed.Cell N H X ⊕ O → (Keyed.Cell N H X ⊕ O) ⊕ H := fun | .inl (.name h) => .inr h | c => .inl c
  let m : (c : Keyed.Cell N H X ⊕ O) → W (e c) → Cells N H Y VO c := fun
    | .inl (.name _), v => v | .inl (.base ..), v => v | .inl (.own ..), v => v | .inr _, v => v
  have he : Injective e := by
    rintro ((_ | _ | _) | _) ((_ | _ | _) | _) h <;> simp_all [e]
  have one := tables.1 _ _ _ _ W (laws (Keyed.Cell.law ν) νO) (laws (laws (Keyed.Cell.law ν) νO) fun _ => unif N) e m
    (p.via (route false)) he (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _)
  have two := lazy_fresh (laws (Keyed.Cell.law ν) νO) (Fresh.table (ν' := fun _ : H => unif N) (e := id) injective_id redrawn_unif (p.via r))
  rw [world, ← one, Common.via_via]
  rw [Common.via_via] at two
  have a : (fun a => (route false a).via fun z => m z <$> call (e z)) = fun a => (r a).via (toCells id) := by
    funext a; rcases a with _ | _ | _ <;> rfl
  have b (k : H → N) : (p.via r).via (fill k) = p.via (named k) := by
    rw [Common.via_via]; congr 1; funext a; rcases a with _ | _ | _ <;> rfl
  rw [a, two]; simp only [b]
end AllLive.Proof
