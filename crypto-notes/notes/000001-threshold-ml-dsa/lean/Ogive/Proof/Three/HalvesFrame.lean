import Ogive.Proof.Three.HalvesQuiet
import Ogive.Proof.Three.BaseHop
import Ogive.Proof.Three.TidyShapeStep
/-! # What calls other than Release keep, and the step between two ways to send on a label -/
noncomputable section
namespace Ogive.Three.Proof.HalvesStep
open Classical Finset Function Common Common.Hop Three.Front
open CoreTie
variable {Γ : Setting} {v v' : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ}

/-- The records of Releases stay, with their lists and stages. -/
structure Frame (β : Books Γ) (e : Extra Γ) (β' : Books Γ) (e' : Extra Γ) : Prop where
  (gave : β'.gave = β.gave) (lbs : e'.lbs = e.lbs) (sealed : β'.sealed = β.sealed) (key : β.key.isSome → β'.key = β.key)
  same : ∀ i d, (β.gave (i, d)).isSome → β'.lists (i, d) = β.lists (i, d) ∧ e'.digs (i, d) = e.digs (i, d)
theorem Frame.refl : Frame β e β e := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem listed_of_gave (t : Tidy v β e) {y} (h : (β.gave y).isSome) : ∃ l, β.lists y = some l := by
  cases c : β.lists y with
  | none => rw [(t.lists.empty y c).2.1] at h; cases h
  | some l => exact ⟨l, rfl⟩
theorem frame_next (t : Tidy v β e) {x : Op Γ} {r} (h : ¬ isRelease x) (p : Pre β e x) (n : Next v a x₀ β e x r β' e') (f : e'.Fine) : Frame β e β' e' := by
  have ls {i d l} (s : SameList β i d l) (j d') (g : (β.gave (j, d')).isSome) : update β.lists (i, d) (some l) (j, d') = β.lists (j, d') := by
    obtain ⟨l', hl⟩ := listed_of_gave t g
    exact update_of_ne (fun e => by rw [e, s.1] at hl; cases hl) ..
  have st {i d rq y} (p : Pre β e (.score i d rq)) (j d') (g : (β.gave (j, d')).isSome) : update e.digs (i, d) y (j, d') = e.digs (j, d') := by
    obtain ⟨_, -, p, -⟩ := p
    exact update_of_ne (fun e => by rw [e, p] at g; cases g) ..
  cases n with
  | dead d => exact (d f).elim
  | deal => exact ⟨rfl, rfl, rfl, fun k => (by rw [show β.key = none from p] at k; cases k), fun _ _ _ => ⟨rfl, rfl⟩⟩
  | list _ _ _ _ _ _ s | opening _ _ _ _ _ _ _ s => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun j d g => ⟨ls s j d g, rfl⟩⟩
  | scoreDigest => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun j d g => ⟨rfl, st p j d g⟩⟩
  | releaseDigest | releaseLast | releaseName | releaseEvent => exact (h trivial).elim
  | _ => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
/-- The attempt x with the pick pk stands at the n-th place of the last stage. -/
def Called (e : Extra Γ) (y : Γ.Party × Hash) (n : ℕ) (x : Attempt) (pk : Pick) : Prop := ∃ z k, (e.digs y).getLast? = some z ∧ z.places[n - 1]? = some (k, x, pk)
theorem Called.unique {y n x pk x' pk'} (h : Called e y n x pk) (h' : Called e y n x' pk') : x = x' ∧ pk = pk' := by
  obtain ⟨z, k, h₁, h₂⟩ := h; obtain ⟨z', k', h₃, h₄⟩ := h'
  cases h₁.symm.trans h₃; cases h₂.symm.trans h₄; exact ⟨rfl, rfl⟩
theorem Called.pool (t : Tidy v β e) (m : v.named = false) {i d l n x pk} (hl : β.lists (i, d) = some l) (h : Called e (i, d) n x pk) : (β.pools x.pid).isSome := by
  obtain ⟨z, k, h₁, h₂⟩ := h
  have dg := t.digests (by simp [m])
  rw [List.getLast?_eq_getElem?, dg.length] at h₁
  obtain ⟨y, hy⟩ : ∃ y, (β.stages (i, d))[(β.stages (i, d)).length - 1]? = some y := by
    have := (List.getElem?_eq_some_iff.1 h₁).1
    rw [dg.length] at this; exact ⟨_, List.getElem?_eq_getElem this⟩
  rw [(dg.dig _ _ y z hy h₁).2.2.1] at h₂
  have := ((t.lists.stage i d l _ y hl hy).2.2.2.2.2.2.1 _ (List.mem_of_getElem? h₂)).2.2
  obtain ⟨_, -, -, -, -, -, -, -, -, -, b⟩ := t.lists.lists i d l hl
  obtain ⟨P, hP, -⟩ := (b x (List.mem_of_getElem? this)).2
  exact Option.isSome_iff_exists.2 ⟨P, hP⟩
/-- Settled points keep what is written. -/
def Kept (β : Books Γ) (w w' : Written Γ) : Prop := ∀ z, Settled β (pt z) → w' z = w z
/-- A Release that has passed its checks: the party i at the place P.p of the list l calls the attempt x with the pick pk, on the label c.2.2. -/
structure Calls (v : Way) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) (key : (Γ.Party → Pair) × Vec 6 Fq) (l : Listed (Ask .three Γ)) (P : Pool Γ)
    (x : Attempt) (pk : Pick) (pb : Hash) (c : Told Γ × ℕ × Hash) : Prop where
  (tidy : Tidy v β e) (key : β.key = some key) (list : β.lists (i, d) = some l) (set : l.more.S = P.S) (own : P.S P.p = i) (honest : i ≠ Γ.u)
  (seated : Seated .three P.S) (new : β.gave (i, d) = none) (same : SameCall β e i d pb c) (place : Called e (i, d) c.2.1 x pk)
/-- The notes after this Release. -/
def afterGave (e : Extra Γ) (i : Γ.Party) (d : Hash) (c : Told Γ × ℕ × Hash) : Extra Γ := { e with gives := e.gives + 1, lbs := update e.lbs (i, d) (some c) }
/-- The code that sends on the label. -/
def sends (v : Way) (A : Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) (r : Γ.Party → Pair) (l : Listed (Ask .three Γ)) (P : Pool Γ) (x : Attempt)
    (pk : Pick) (told : Counts Γ) (pb : Hash) (c : Told Γ × ℕ × Hash) : C Γ ((Resp × (Fin 3 → Key)) × Books Γ) :=
  onLabel v A β i P l.pid r x₀ d x pk.c pb c.2.2 (fun z keys => noteGave β i d ⟨c.2.1, told, pb, z, keys⟩) (LastOn e d P c.2.2)
theorem host_same (m : Middle v) (m' : Middle v') (lv : v.level = v'.level) {x : Op Γ} (h : ¬ isRelease x) (s : All Γ) : host v x s = host v' x s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := v; obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := v'
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := m; obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := m'
  dsimp only at *; subst_vars
  cases x <;> first | rfl | exact (h trivial).elim
section
variable {Z α γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {sp : Z → Prop} {g : (z : Z) → V z} {q : Prog Z V α}
theorem lazyT_quiet (h : Only (¬ sp ·) q) (k : α → Prog Z V γ) (T : Tab V) :
    lazyT ν ((q >>= k).via (fixOff sp g)) T = lazyT ν ((k (Hop.eval g q)).via (fixOff sp g)) T := by
  rw [Common.via_bind, lazyT_bind, lazyT_off h.within, fixed_eval g h.noDraw, PMF.pure_map, PMF.pure_bind]
theorem fixed_quiet (h : NoDraw q) (k : α → Prog Z V γ) : fixed g (q >>= k) = fixed g (k (Hop.eval g q)) := by rw [fixed_bind, fixed_eval g h, PMF.pure_bind]
end
theorem map_eq_bind_lift {Z α γ δ : Type} {V : Z → Type} (f : γ → δ) (q : Prog Z V α) (k : α → Prog Z V γ) : (q >>= fun y => f <$> k y) = f <$> (q >>= k) :=
  (_root_.map_bind f q k).symm
theorem under_run_bind {α γ : Type} (m A w) (p : Three.Code Γ α) (f : α → C Γ γ) : under m A w (run p >>= f) = low m A w p >>= fun y => under m A w (f y) := by
  rw [under_bind, under_run, bind_map_left]
theorem at_of_listed (t : Tidy v β e) {i d l} (h : β.lists (i, d) = some l) :
    (∃ P, β.at i d = some (l, P) ∧ l.more.S = P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ Seated .three P.S) ∧ β.key.isSome := by
  obtain ⟨P, hP, s, -, e, -⟩ := t.lists.lists i d l h
  refine ⟨⟨{ P with p := if h : ∃ p, P.S p = i then h.choose else 0 },
    by simp only [Books.at, h, Books.seat, Option.bind_eq_bind, Option.bind_some, show β.pools l.pid = some P from hP]; rfl, e, ?_, s.1,
    (t.blocks.pools _ P hP).1⟩, (t.blocks.pools _ P hP).2.1⟩
  simp only [dif_pos s.2]; exact s.2.choose_spec
theorem step_release (h : v.named = false) {i d n told key l P} (hk : β.key = some key) (hP : β.at i d = some (l, P)) : step v a x₀ (.release i d n told) β e =
    run (H (.asked ((β.stages (i, d)).getLast?.elim 0 (·.pb)) (.release n told))) >>= fun pb : Hash =>
      ((β.stages (i, d)).getLast?.bind fun y => (e.digs (i, d)).getLast?.bind fun z => y.st.places[n - 1]?.map (y, z, ·.2)).elim
        (pure (0, β, { e with gives := e.gives + 1, lost := True })) fun y => run (toldOf P l.pid y.1.st told (claimed n) n) >>= fun c =>
          run (do H (.call (← H (.claim y.2.1.d c.1 n (claimed n) c.2)) n) : Three.Code Γ Hash) >>= fun lb => if SameCall β e i d pb (c, n, lb) then
            (fun z => (z.1, z.2, afterGave e i d (c, n, lb))) <$> sends v a.2 x₀ β e i d key.1 l P y.2.2.1 y.2.2.2 told pb (c, n, lb)
          else oddly β { e with gives := e.gives + 1 } 0 := by
  have : step v a x₀ (.release i d n told) β e = release v a.2 β e i P key.1 x₀ d l n told := by simp only [step, hk, hP]
  rw [this, release]
  simp only [h, Bool.false_eq_true, if_false]
  rfl
/-- A Release, up to the code that sends on the label. -/
theorem label_le (m : Middle v) (m' : Middle v') (lv : v.level = v'.level) (one : 1 ≤ v.level) (sp : ∀ {Γ}, Cell Γ → Prop) (loud : ∀ Γ (z : Cell Γ), sp z → Loud z)
    (g : Table Γ) (a : Rho × Mat) (x₀ β e w T i d n told) (f : e.Fine) (t : Tidy v β e) (Post : Both Γ (Resp × (Fin 3 → Key)) × Written Γ → Tab Cell.Ans → Prop)
    (send : ∀ key l P x pk pb c, Calls v β e i d key l P x pk pb c → Within (¬ sp ·) (under .late a.2 w (sends v' a.2 x₀ β e i d key.1 l P x pk told pb c)) ∧
      Le (lazyT (Cell.law v.even) ((under .late a.2 w (sends v a.2 x₀ β e i d key.1 l P x pk told pb c)).via (fixOff sp g)) T)
        (fixed g (under .late a.2 w (sends v' a.2 x₀ β e i d key.1 l P x pk told pb c))) fun y y' =>
          y.1 = y' ∧ Post ((y.1.1.1, y.1.1.2, afterGave e i d c), y.1.2) y.2) :
    Within (¬ sp ·) (host v' (.release i d n told) (a, x₀, β, e, w)) ∧
    Le (lazyT (Cell.law v.even) ((host v (.release i d n told) (a, x₀, β, e, w)).via (fixOff sp g)) T) (fixed g (host v' (.release i d n told) (a, x₀, β, e, w)))
      fun y y' => ¬ y.1.2.2.2.2.1.Fine ∨ y.1 = y' ∧ Post ((y.1.1, y.1.2.2.2.1, y.1.2.2.2.2.1), y.1.2.2.2.2.2) y.2 := by
  have q {α} {p : Three.Code Γ α} (h : Only Soft p) : Only (¬ sp ·) (low .late a.2 w p) := (only_low h).mono fun z n s => n (loud Γ z s)
  simp only [host_eq, answer_fine _ _ _ _ _ f, m.mode, m'.mode, ← lv]
  split_ifs with al
  swap
  · exact ⟨trivial, Le.pure (.inl fun h => h.2 trivial)⟩
  obtain ⟨ls, new, -⟩ := al.1 one
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ls
  obtain ⟨⟨P, hP, f₁, f₂, f₃, f₄⟩, hk⟩ := at_of_listed t hl
  obtain ⟨key, hk⟩ := Option.isSome_iff_exists.1 hk
  rw [step_release m.named hk hP, step_release m'.named hk hP, under_run_bind, under_run_bind]
  have s₁ {y : Request Γ} {pb} : Only Soft (H (.asked pb y)) := only_H trivial
  have s₂ {st} : Only Soft (toldOf P l.pid st told (claimed n) n) := only_toldOf soft_kitted
  have s₃ {z} {c : Told Γ} : Only Soft (do H (.call (← H (.claim z c.1 n (claimed n) c.2)) n) : Three.Code Γ Hash) := only_bind (only_H trivial) fun _ => only_H trivial
  cases hy : (β.stages (i, d)).getLast?.bind fun y => (e.digs (i, d)).getLast?.bind fun z => y.st.places[n - 1]?.map (y, z, ·.2) with
  | none =>
    refine ⟨within_map _ (within_bind (q s₁).within fun _ => trivial), ?_⟩
    rw [← map_eq_bind_lift, ← map_eq_bind_lift, lazyT_quiet (q s₁), fixed_quiet (q s₁).noDraw]
    exact Le.pure (.inl fun h => h.2 trivial)
  | some y =>
    obtain ⟨y, z, x, pk⟩ := y
    have calls {pb c lb} (s : SameCall β e i d pb (c, n, lb)) : Calls v β e i d key l P x pk pb (c, n, lb) := by
      refine ⟨t, hk, hl, f₁, f₂, f₃, f₄, new, s, ?_⟩
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hy
      obtain ⟨_, h₁, _, h₂, ⟨k, _⟩, h₃, rfl, rfl, rfl⟩ := hy
      have dg := t.digests (by simp [m.named])
      refine ⟨_, k, h₂, ?_⟩
      rw [List.getLast?_eq_getElem?] at h₁ h₂; rw [dg.length] at h₂
      rwa [(dg.dig _ _ _ _ h₁ h₂).2.2.1]
    simp only [Option.elim_some, under_run_bind, under_ite, under_map]
    refine ⟨within_map _ (within_bind (q s₁).within fun pb => within_bind (q s₂).within fun c => within_bind (q s₃).within fun lb =>
      within_ite (fun s => within_map _ (send key l P x pk pb _ (calls s)).1) fun _ => trivial), ?_⟩
    rw [← map_eq_bind_lift, ← map_eq_bind_lift, lazyT_quiet (q s₁), fixed_quiet (q s₁).noDraw, ← map_eq_bind_lift, ← map_eq_bind_lift, lazyT_quiet (q s₂),
      fixed_quiet (q s₂).noDraw, ← map_eq_bind_lift, ← map_eq_bind_lift, lazyT_quiet (q s₃), fixed_quiet (q s₃).noDraw]
    split_ifs with s
    · simp only [Common.via_map, lazyT_map, fixed_map, PMF.map_comp]
      refine Le.map ((send key l P x pk _ _ (calls s)).2.mono fun y y' h => .inr ?_)
      obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    · exact Le.pure (.inl fun h => h.1 trivial)
/-- **Two ways that differ in what they send on a label.** -/
theorem hop_label (mix : Mixes) (td : Tidies) (stl : Settles) (m : Middle v) (m' : Middle v') (ev : v.even = v'.even) (lv : v.level = v'.level) (one : 1 ≤ v.level)
    (sp : ∀ {Γ}, Cell Γ → Prop) (loud : ∀ Γ (z : Cell Γ), sp z → Loud z)
    (Inv : ∀ {Γ}, Table Γ → Mat → Option Pair → Books Γ → Extra Γ → Written Γ → Tab (Cell.Ans (Γ := Γ)) → Prop)
    (start : ∀ Γ (g : Table Γ) A x, Inv g A x .start .start (fun _ => none) fun _ => none)
    (frame : ∀ Γ (g : Table Γ) A x β e w β' e' w' T, Tidy v β e → Frame β e β' e' → Kept β w w' → Inv g A x β e w T → Inv g A x β' e' w' T)
    (send : ∀ Γ (g : Table Γ) A x₀ β e w T i d key l P x pk told pb c, Calls v β e i d key l P x pk pb c → Inv g A x₀ β e w T →
      Within (¬ sp ·) (under .late A w (sends v' A x₀ β e i d key.1 l P x pk told pb c)) ∧
      Le (lazyT (Cell.law v.even) ((under .late A w (sends v A x₀ β e i d key.1 l P x pk told pb c)).via (fixOff sp g)) T)
        (fixed g (under .late A w (sends v' A x₀ β e i d key.1 l P x pk told pb c))) fun y y' =>
          y.1 = y' ∧ (Kept β w y.1.2 → Inv g A x₀ y.1.1.2 (afterGave e i d c) y.1.2 y.2)) : Hop v v' := by
  have md : v.mode ≠ .plain := by rw [m.mode]; nofun
  have q {Γ α} {p : L Γ α} (h : Within (¬ Loud ·) p) : Within (¬ sp ·) p := h.mono fun z n s => n (loud Γ z s)
  refine hop_release mix ev md sp (fun g s T => Tidy v s.2.2.1 s.2.2.2.1 ∧ Inv g s.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 T) (fun _ x _ d => host_dead v x d)
    (fun Γ g a x => ⟨(td Γ v).1, start Γ g a.2 x⟩) (fun Γ o s => ⟨by simp only [final, verdict, m.mode, m'.mode], q (quiet_final m o s)⟩) ?_
  rintro Γ g x ⟨a, x₀, β, e, w⟩ T f ⟨t, inv⟩
  have facts {r} (hr : r ∈ (lazyT (Cell.law v.even) ((host v x (a, x₀, β, e, w)).via (fixOff sp g)) T).support) :=
    leaves_of_path (leaves_via _ (lv_and (tidy_host td one x (s := (a, x₀, β, e, w)) t) (stl Γ v x (a, x₀, β, e, w) one t))) r hr
  by_cases rel : isRelease x
  swap
  · rw [← host_same m m' lv rel]
    have w₀ := q (quiet_host m rel (a, x₀, β, e, w))
    refine ⟨w₀, ?_⟩
    have nx := leaves_fixed g (p := host v x (a, x₀, β, e, w)) (P := fun y => y.2.2.2.2.1.Fine → Frame β e y.2.2.2.1 y.2.2.2.2.1)
      (lv_map _ (lv_serve (lv_mono (lv_answer v a x₀ x β e) fun y h f => frame_next t rel ((h f).2.1.1 one) (h f).2.2 f) _ _))
    simp only [lazyT_off w₀] at facts ⊢
    refine Le.mapLeft ((Le.same _).mono fun y y' h => ?_)
    obtain ⟨rfl, h⟩ := h
    by_cases c : y.2.2.2.2.1.Fine
    · obtain ⟨t', e₁, e₂, k⟩ := facts ((PMF.mem_support_map_iff ..).2 ⟨y, h, rfl⟩)
      exact .inr ⟨rfl, t' c, by
        dsimp only at e₁ e₂ ⊢; rw [e₁, e₂]; exact frame Γ g a.2 x₀ β e w _ _ _ T t (nx y h c) (fun z s => (k z s).1) inv⟩
    · exact .inl c
  obtain ⟨i, d, n, told, rfl⟩ : ∃ i d n told, x = .release i d n told := by cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | exact rel.elim
  refine (fun h => ⟨h.1, (h.2.supp fun r hr => facts hr).mono fun y y' k => ?_⟩) (label_le m m' lv one sp loud g a x₀ β e w T i d n told f t
    (fun y T' => Kept β w y.2 → Inv g a.2 x₀ y.1.2.1 y.1.2.2 y.2 T') fun key l P x pk pb c k => send Γ g a.2 x₀ β e w T i d key l P x pk told pb c k inv)
  by_cases c : y.1.2.2.2.2.1.Fine
  · obtain ⟨k, t', e₁, e₂, s⟩ := k
    obtain ⟨e₀, k⟩ := k.resolve_left (not_not.2 c)
    exact .inr ⟨e₀, t' c, by dsimp only at e₁ e₂; rw [e₁, e₂]; exact k fun z h => (s z h).1⟩
  · exact .inl c
end Ogive.Three.Proof.HalvesStep
