import RangeKeys.Proof.ListsCells
/-! # Steps at fixed values of all cells -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function

section Walk
variable {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ)
/-- The run of a program with no draw under a host that is a function. -/
def walk : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw p k, s => walk (k p.support_nonempty.some) s
  | .ask x k, s => walk (k (h x s).1) (h x s).2
@[simp] theorem walk_pure (a : α) (s) : walk h (pure a) s = (a, s) := rfl
@[simp] theorem walk_call (x : Q) (s) : walk h (call x) s = h x s := rfl
@[simp] theorem walk_bind (p : Prog Q R α) (f : α → Prog Q R β) (s) : walk h (p >>= f) s = walk h (f (walk h p s).1) (walk h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih _ s
  | ask x k ih => exact ih _ _
@[simp] theorem walk_map (f : α → β) (p : Prog Q R α) (s) : walk h (f <$> p) s = (f (walk h p s).1, (walk h p s).2) :=
  walk_bind h p _ s
theorem walk_ite (c : Prop) [Decidable c] (p p' : Prog Q R α) (s) :
    walk h (if c then p else p') s = if c then walk h p s else walk h p' s := by split <;> rfl
theorem law_walk {p : Prog Q R α} (nd : NoDraw p) (s) : lawWith (fun x s => .pure (h x s)) p s = .pure (walk h p s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw => exact nd.elim
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _ (nd _) _)
theorem walk_each {n : ℕ} {p : Fin n → Prog Q R α} {v : Fin n → α} {s} (e : ∀ i, walk h (p i) s = (v i, s)) :
    walk h (each n p) s = (v, s) := by
  induction n with
  | zero => exact congrArg (·, s) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, walk_bind, e, walk_bind, ih fun i => e i.succ]; exact congrArg (·, s) (Fin.cons_self_tail v)
theorem walk_via {Q' : Type} {R' : Q' → Type} {r : (y : Q') → Prog Q R (R' y)} {v : (y : Q') → R' y} {s}
    (e : ∀ y, walk h (r y) s = (v y, s)) (p : Prog Q' R' α) : walk h (p.via r) s = (eval v p, s) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask y k ih => show walk h (r y >>= _) s = _; rw [walk_bind, e]; exact ih _
theorem walk_inv {I : σ → Prop} {ok : Q → Prop} (step : ∀ x s, ok x → I s → I (h x s).2) {p : Prog Q R α} (hp : Only ok p) {s}
    (hs : I s) : I (walk h p s).2 := by
  induction p generalizing s with
  | ret a => exact hs
  | draw p k ih => exact ih _ (hp _) hs
  | ask x k ih => exact ih _ (hp.2 _) (step x s hp.1 hs)
theorem eval_leaves {v : (x : Q) → R x} {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) : P (eval v p) := by
  induction p with
  | ret a => exact hp
  | draw p k ih => exact ih _ (hp _)
  | ask x k ih => exact ih _ (hp _)
theorem eval_only {v v' : (x : Q) → R x} {p : Prog Q R α} (hp : Only (fun x => v x = v' x) p) : eval v p = eval v' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ (hp _)
  | ask x k ih => rw [eval_ask, eval_ask, ← hp.1]; exact ih _ (hp.2 _)
theorem eval_ite (v : (x : Q) → R x) (c : Prop) [Decidable c] (p p' : Prog Q R α) :
    eval v (if c then p else p') = if c then eval v p else eval v p' := by split <;> rfl
end Walk

variable {G : Setting} {X : Full.Dealing G} {α : Type}
/-- The hashes and the coins of all lots. -/
structure Book (G : Setting) where (H : Bytes → Out) (cm : Label G → Op → Dig × Cover G) (co : Label G → Coins G)
def Book.part (w : Book G) (κ : Fin G.U) (π : Plan G) (u : Option ℕ) (l : Party G) (i : Fin G.D) : Dealt :=
  if (π.place u i).1 ∈ G.C then 0 else (w.co (κ, π.place u i)).share l
def Book.seal (w : Book G) (A : Mat) (e : Label G) : Dig × Cover G :=
  ((w.cm e (w.co e).op).1, content A e.2.2 (w.co e).x + (w.cm e (w.co e).op).2)
def Book.val (w : Book G) (A : Mat) : (y : Need G) → y.Ans
  | .hash x => w.H x | .commit e op => w.cm e op | .test e op => some (w.cm e op) | .sealed e => w.seal A e
  | .points e => (w.co e).share | .spare e l => ((w.co e).share l, (w.co e).x, (w.co e).op)
  | .openings κ π u l => fun i => (w.part κ π (u.map (·.1)) l i).1
  | .response κ π v l c => ∑ i, (w.part κ π (some v) l i).2 + scale c (∑ i, (w.part κ π none l i).2)
abbrev Values (G : Setting) (X : Full.Dealing G) := (z : Full.Point G X) → z.Ans
variable (g : Values G X)
def bookOf : Book G := ⟨fun x => g (.h x), fun e op => g (.g e op), fun e =>
  ⟨X.shape e.2.2 (g (.draw e (g (.seed e)).1)).1, (g (.draw e (g (.seed e)).1)).2, g (.coef e)⟩⟩
def pointsOf : (z : RangeKeys.Point G) → z.Ans | .h x => g (.h x) | .g e op => g (.g e op) | .coins e => (bookOf g).co e
theorem eval_route (p : O G α) : eval g (p.via Full.route) = eval (pointsOf g) p := by
  rw [eval_via]; congr 1; funext z; cases z <;> rfl
theorem eval_real (A : Mat) (y : Need G) : eval (pointsOf g) (real A y) = (bookOf g).val A y := by
  cases y <;> simp only [real, shares, eval_bind, eval_map, eval_each, eval_ite, eval_pure, Book.val, Book.part] <;> rfl
theorem noDraw_route (z : RangeKeys.Point G) : NoDraw (Full.route (X := X) z) := by
  cases z <;> first | exact noDraw_call _ | exact fun _ _ _ => trivial
theorem noDraw_ite {Q : Type} {R : Q → Type} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split <;> assumption
theorem noDraw_shares (κ l) (π : Plan G) (u) : NoDraw (shares κ l π u) :=
  noDraw_each fun _ => noDraw_ite trivial (noDraw_map _ (noDraw_call _))
theorem noDraw_real (A : Mat) (y : Need G) : NoDraw (real A y) := by
  cases y
  exacts [noDraw_call _, noDraw_call _, noDraw_map _ (noDraw_call _), fun _ _ => trivial, noDraw_map _ (noDraw_call _),
    noDraw_map _ (noDraw_call _), noDraw_map _ (noDraw_shares ..),
    noDraw_bind (noDraw_shares ..) fun _ => noDraw_bind (noDraw_shares ..) fun _ => trivial]
/-- The needs of a step name lots of its own session, and steps draw nothing. -/
def Here (κ : Fin G.U) : Need G → Prop
  | .hash _ => True | .commit e _ | .test e _ | .sealed e | .points e | .spare e _ => e.1 = κ
  | .openings κ' .. | .response κ' .. => κ' = κ
theorem both_respond (s : RangeKeys.State G) (κ l π v c) : Only (Here κ) (respond s κ l π v c) ∧ NoDraw (respond s κ l π v c) := by
  unfold respond; split; exacts [⟨only_map _ (only_call rfl), noDraw_map _ (noDraw_call _)⟩, ⟨trivial, trivial⟩]
theorem act_here (a : Rho × Mat) (s : RangeKeys.State G) (κ l) (x : Ask G) :
    Only (Here κ) (act s κ l a x) ∧ NoDraw (act s κ l a x) := by
  have seq {β γ : Type} {p : Step G β} {f : β → Step G γ} (h : Only (Here κ) p ∧ NoDraw p)
    (h' : ∀ b, Only (Here κ) (f b) ∧ NoDraw (f b)) : Only (Here κ) (p >>= f) ∧ NoDraw (p >>= f) :=
    ⟨only_seq h.1 fun b => (h' b).1, noDraw_bind h.2 fun b => (h' b).2⟩
  have many {β : Type} {n : ℕ} {f : Fin n → Step G β} (h : ∀ b, Only (Here κ) (f b) ∧ NoDraw (f b)) :
    Only (Here κ) (each n f) ∧ NoDraw (each n f) := ⟨only_each fun b => (h b).1, noDraw_each fun b => (h b).2⟩
  have one {y : Need G} (h : Here κ y) : Only (Here κ) (call y : Step G _) ∧ NoDraw (call y : Step G _) :=
    ⟨only_call h, noDraw_call _⟩
  have nil {β : Type} (b : β) : Only (Here κ) (pure b : Step G β) ∧ NoDraw (pure b : Step G β) := ⟨trivial, trivial⟩
  have pd (π : Plan G) (u ops) : Only (Here κ) (pads κ π u ops) ∧ NoDraw (pads κ π u ops) := seq (many fun _ => one rfl) fun _ => nil _
  cases x with
  | deal => simp only [act]; split; exacts [nil _, seq (many fun _ => one rfl) fun _ => seq (many fun _ => one rfl) fun _ => nil _]
  | take i => simp only [act]; split; exacts [seq (many fun _ => one rfl) fun _ => nil _, nil _]
  | give | echoDeal | echoPlan => exact nil _
  | spares =>
    simp only [act]; split
    · split; exacts [seq (many fun _ => many fun _ => by split; exacts [one rfl, nil _]) fun _ => nil _, nil _]
    · exact nil _
  | openKey => simp only [act]; split; · split; exacts [seq (one rfl) fun _ => nil _, nil _]
               · exact nil _
  | «open» v => simp only [act]; split; · split; exacts [seq (one rfl) fun _ => nil _, nil _]
                · exact nil _
  | vouch ops terms => simp only [act]; split; · split; exacts [seq (pd ..) fun _ => nil _, nil _]
                       · exact nil _
  | request v msg sum =>
    simp only [act]; split
    · split; exacts [seq (seq (one trivial) fun _ => seq (one trivial) fun _ => nil _) fun _ => nil _, nil _]
    · exact nil _
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact both_respond ..
        | none =>
          refine seq (pd ..) fun o => ?_
          cases o with
          | none => exact nil _
          | some pad =>
            refine seq (seq (one trivial) fun _ => seq (one trivial) fun _ => nil _) fun c => ?_
            split; exacts [both_respond .., nil _]
      · exact nil _
    · exact nil _
/-- One step at a table. -/
def stepAt (w : Book G) (a : Rho × Mat) (s : RangeKeys.State G) (κ : Fin G.U) (l : Party G) (x : Ask G) :=
  eval (w.val a.2) (act s κ l a x)
variable (a : Rho × Mat) (sk : Party G → G.Γ.SK)
theorem host_ask (κ l x) (s : Full.State G) : Full.host (X := X) a sk (.base (.ask κ l x)) s = if l ∈ G.C then pure (none, s) else
    (fun y => (y.1, y.2, s.2)) <$> ((act s.1 κ l a x).via (real a.2)).via Full.route := by
  simp only [Full.host, RangeKeys.host]; split
  · rfl
  · rw [Common.via_via (fun y => call (Sum.inl y))]; simp only [via_call]; rfl
theorem eval_ask' (κ l x) (s : Full.State G) : eval g (Full.host a sk (.base (.ask κ l x)) s) = if l ∈ G.C then (none, s) else
    ((stepAt (bookOf g) a s.1 κ l x).1, (stepAt (bookOf g) a s.1 κ l x).2, s.2) := by
  rw [host_ask]; split
  · rfl
  · rw [eval_map, eval_route, eval_via, show (fun y => eval (pointsOf g) (real a.2 y)) = _ from funext (eval_real g a.2)]; rfl
/-- A request in session `κ` reads cells of that session and draws nothing. -/
theorem turn_here (κ) (t : Turn G X) (s : Full.State G) : Only (fun z => ∀ k ∈ session z, k = κ) (Full.host a sk (t.move κ) s) ∧
    NoDraw (Full.host a sk (t.move κ) s) := by
  let ok (z : Full.Point G X) := ∀ k ∈ session z, k = κ
  have seq {β γ : Type} {p : Full.Code G X β} {f : β → Full.Code G X γ} (h : Only ok p ∧ NoDraw p)
    (h' : ∀ b, Only ok (f b) ∧ NoDraw (f b)) : Only ok (p >>= f) ∧ NoDraw (p >>= f) :=
    ⟨only_seq h.1 fun b => (h' b).1, noDraw_bind h.2 fun b => (h' b).2⟩
  have many {β : Type} {n : ℕ} {f : Fin n → Full.Code G X β} (h : ∀ b, Only ok (f b) ∧ NoDraw (f b)) :
    Only ok (each n f) ∧ NoDraw (each n f) := ⟨only_each fun b => (h b).1, noDraw_each fun b => (h b).2⟩
  have one {z : Full.Point G X} (h : session z = some κ) : Only ok (Full.read z) ∧ NoDraw (Full.read z) :=
    ⟨only_call fun k hk => Option.some.inj (hk.symm.trans h), noDraw_call _⟩
  have nil {β : Type} (b : β) : Only ok (pure b : Full.Code G X β) ∧ NoDraw (pure b : Full.Code G X β) := ⟨trivial, trivial⟩
  have co (i b) : Only ok (Full.route (X := X) (.coins (κ, i, b))) ∧ NoDraw (Full.route (X := X) (.coins (κ, i, b))) :=
    seq (one rfl) fun _ => seq (one rfl) fun _ => seq (one rfl) fun _ => nil _
  cases t with
  | ask l x =>
    rw [host_ask]; split
    · exact nil _
    · refine ⟨only_map _ ?_, noDraw_map _ (noDraw_via (noDraw_via (act_here a s.1 κ l x).2 (noDraw_real _)) noDraw_route)⟩
      rw [Common.via_via]
      refine only_via (act_here a s.1 κ l x).1 fun y hy => ?_
      have sh (l π u) : Only ok ((shares κ l π u).via (Full.route (X := X))) := by
        rw [shares, via_each]
        refine only_each fun i => ?_
        rw [via_ite]; split
        · trivial
        · rw [Common.via_map]; exact only_map _ (by rw [coins, via_call]; exact (co _ _).1)
      cases y with
      | hash x => exact ⟨fun _ h => (by cases h), fun _ => trivial⟩
      | commit e op => cases hy; exact (one (z := .g e op) rfl).1
      | test e op => cases hy; exact (seq (one (z := .g e op) rfl) fun _ => nil _).1
      | sealed e =>
        cases hy
        exact (seq (one (z := .seed e) rfl) fun _ => seq (one (z := .draw e _) rfl) fun _ => seq (one (z := .coef e) rfl) fun _ =>
          seq (one (z := .g e _) rfl) fun _ => nil _).1
      | points e => cases hy; exact (seq (co e.2.1 e.2.2) fun _ => nil _).1
      | spare e l => cases hy; exact (seq (co e.2.1 e.2.2) fun _ => nil _).1
      | openings κ' π u l => cases hy; rw [real, Common.via_map]; exact only_map _ (sh ..)
      | response κ' π v l c =>
        cases hy; simp only [real, Common.via_bind]; exact only_seq (sh ..) fun _ => only_seq (sh ..) fun _ => trivial
  | points i => simp only [Full.host]; split; exacts [seq (many fun _ => one rfl) fun _ => seq (one rfl) fun _ => nil _, nil _]
  | seeds l =>
    simp only [Full.host]; split
    · split
      · exact seq (many fun _ => many fun _ => by split; exacts [seq (one rfl) fun _ => nil _, nil _]) fun _ => nil _
      · exact nil _
    · exact nil _
  | scores i φ =>
    simp only [Full.host]; split
    exacts [seq (many fun _ => one rfl) fun _ => seq (many fun _ => co ..) fun _ => seq (one rfl) fun _ => nil _, nil _]
end RangeKeys.Lists
