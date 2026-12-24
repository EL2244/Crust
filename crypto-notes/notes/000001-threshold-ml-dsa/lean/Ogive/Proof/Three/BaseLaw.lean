import Ogive.Proof.Three.BaseReads
/-! # The law of code of the vault, on fixed tables and on mixed tables -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α β γ : Type}

instance Cell.countable (z : Cell Γ) : Countable z.Ans := by cases z <;> infer_instance
variable (m : Mode) (A : Mat) (g : Table Γ) (w : Written Γ)
theorem noDraw_pub (z : Ora .three Γ) : NoDraw (pub w z) := by
  rcases z with y | x | x
  exacts [noDraw_call _, noDraw_elim (noDraw_call _) fun _ => trivial, noDraw_call _]
theorem noDraw_hidden (pid G) (x : Use Γ) : NoDraw (hidden A pid G m x) := by
  cases m <;> cases x <;> first
    | exact noDraw_bind (noDraw_call _) fun _ => noDraw_call _
    | exact noDraw_call _
    | exact noDraw_bind (noDraw_call _) fun _ => noDraw_ite (noDraw_map _ (noDraw_call _)) (noDraw_call _)
/-- Off streams and keys of pools, honest code reads what a public call reads. -/
theorem look_pub {z : Ora .three Γ} (h : ∀ k pid G x, z ≠ pt (.stream k pid G x)) (h' : ∀ G pid, z ≠ ky (.pool G pid)) : look m A w z = pub w z := by
  rcases z with y | x | x
  · rfl
  · cases x <;> first | rfl | exact absurd rfl (h _ _ _ _)
  · cases x <;> first | rfl | exact absurd rfl (h' _ _)
theorem look_stream (k pid G) (x : Use Γ) : look m A w (pt (.stream k pid G x)) = if Γ.u ∈ G then pub w (pt (.stream k pid G x)) else hidden A pid G m x := rfl
theorem look_pool (G pid) : look m A w (ky (.pool G pid)) = if Γ.u ∈ G then cell (.ora (ky (.pool G pid))) else pure 0 := rfl
theorem noDraw_look (z : Ora .three Γ) : NoDraw (look m A w z) := by
  by_cases h : ∃ k pid G x, z = pt (.stream k pid G x)
  · obtain ⟨k, pid, G, x, rfl⟩ := h; exact noDraw_ite (noDraw_pub w (pt (.stream k pid G x))) (noDraw_hidden m A pid G x)
  by_cases h' : ∃ G pid, z = ky (.pool G pid)
  · obtain ⟨G, pid, rfl⟩ := h'; exact noDraw_ite (noDraw_call _) trivial
  rw [look_pub m A w (fun k pid G x e => h ⟨k, pid, G, x, e⟩) fun G pid e => h' ⟨G, pid, e⟩]; exact noDraw_pub w z
theorem noDraw_low {p : Three.Code Γ α} (h : NoDraw p) : NoDraw (low m A w p) := noDraw_via h (noDraw_look m A w)
theorem eval_low (p : Three.Code Γ α) : Hop.eval g (low m A w p) = Hop.eval (seen m A g w) p := eval_via ..
theorem eval_viaPub (p : Three.Code Γ α) : Hop.eval g (p.via (pub w)) = Hop.eval (seenPub g w) p := eval_via ..
theorem fixed_low (p : Three.Code Γ α) : fixed g (low m A w p) = fixed (seen m A g w) p := fixed_via g (noDraw_look m A w) p

/-! ## Values at points -/
@[simp] theorem eval_cell (z : Cell Γ) : Hop.eval (α := no_index z.Ans) g (cell z) = g z := rfl
@[simp] theorem seenPub_fips (y : Bytes) : seenPub g w (.inl y) = g (.ora (.inl y)) := rfl
@[simp] theorem seenPub_ky (x : Keyed Γ) : seenPub g w (ky x) = g (.ora (ky x)) := rfl
theorem seenPub_pt (x : Point .three Γ) : seenPub g w (pt x) = (w x).getD (g (.ora (pt x))) := by
  show Hop.eval g ((w x).elim (cell (.ora (pt x))) pure) = _
  cases w x <;> rfl
@[simp] theorem seen_fips (y : Bytes) : seen m A g w (.inl y) = g (.ora (.inl y)) := rfl
theorem seen_pub {z : Ora .three Γ} (h : ∀ k pid G x, z ≠ pt (.stream k pid G x)) (h' : ∀ G pid, z ≠ ky (.pool G pid)) : seen m A g w z = seenPub g w z :=
  congrArg (Hop.eval g) (look_pub m A w h h')
theorem seen_known {G : Finset Γ.Party} (h : Γ.u ∈ G) (k pid x) : seen m A g w (pt (.stream k pid G x)) = seenPub g w (pt (.stream k pid G x)) :=
  congrArg (Hop.eval g) (if_pos h)
theorem seen_hidden {G : Finset Γ.Party} (h : Γ.u ∉ G) (k pid x) : seen m A g w (pt (.stream k pid G x)) = Hop.eval g (hidden A pid G m x) :=
  congrArg (Hop.eval g) (if_neg h)
theorem seen_pool (G : Finset Γ.Party) (pid) : seen m A g w (ky (.pool G pid)) = if Γ.u ∈ G then g (.ora (ky (.pool G pid))) else 0 := eval_ite ..
theorem hidden_late (pid G) (x : Use Γ) : hidden A pid G .late x = cell (.str pid G x) := by cases x <;> rfl
/-- The stream of a hidden group, and of a known one. -/
theorem seen_stream_hidden {S : Seats Γ} {c : Fin 3} (h : Hidden S c) (pid x) :
    Hop.eval (seen m A g w) (stream pid S c x) = Hop.eval g (hidden A pid (S.group c) m x) := (eval_stream ..).trans (seen_hidden m A g w h _ _ _)
theorem seen_stream_known {S : Seats Γ} {c : Fin 3} (h : ¬ Hidden S c) (pid x) : Hop.eval (seen m A g w) (stream pid S c x) =
    seenPub g w (pt (.stream (g (.ora (ky (.pool (S.group c) pid)))) pid (S.group c) x)) := by
  rw [eval_stream, seen_pool, if_pos (not_not.1 h)]; exact seen_known m A g w (not_not.1 h) _ _ _
/-- Values that are written at points outside U change nothing for code on U. -/
theorem seen_congr {w w' : Written Γ} {z : Ora .three Γ} (h : ∀ x, z = pt x → w' x = w x) : seen m A g w' z = seen m A g w z ∧ seenPub g w' z = seenPub g w z := by
  have p : seenPub g w' z = seenPub g w z := by
    rcases z with y | x | x
    exacts [rfl, by rw [seenPub_pt, seenPub_pt, h x rfl], rfl]
  refine ⟨?_, p⟩
  rcases z with y | x | x
  · rfl
  · cases x with
    | stream k pid G x =>
      by_cases e : Γ.u ∈ G
      · rw [seen_known m A g w' e, seen_known m A g w e, p]
      · rw [seen_hidden m A g w' e, seen_hidden m A g w e]
    | _ => exact p
  · cases x <;> rfl
theorem Only.seen_eq {U : Ora .three Γ → Prop} {p : Three.Code Γ α} (h : Only U p) {w w' : Written Γ} (e : ∀ x, U (pt x) → w' x = w x) :
    Hop.eval (seen m A g w') p = Hop.eval (seen m A g w) p := h.eval_congr fun z u => (seen_congr m A g fun x ex => e x (ex ▸ u)).1
theorem Only.seenPub_eq {U : Ora .three Γ → Prop} {p : Three.Code Γ α} (h : Only U p) {w w' : Written Γ} (e : ∀ x, U (pt x) → w' x = w x) :
    Hop.eval (seenPub g w') p = Hop.eval (seenPub g w) p := h.eval_congr fun z u => (seen_congr .late 0 g fun x ex => e x (ex ▸ u)).2
/-- Points that are no streams and no keys of pools. -/
def Plain (z : Ora .three Γ) : Prop := (∀ k pid G x, z ≠ pt (.stream k pid G x)) ∧ ∀ G pid, z ≠ ky (.pool G pid)
theorem Only.seen_pub {p : Three.Code Γ α} (h : Only Plain p) : Hop.eval (seen m A g w) p = Hop.eval (seenPub g w) p :=
  h.eval_congr fun _ u => Proof.seen_pub m A g w u.1 u.2

/-! ## Code under the answers to Sec -/
/-- The code of the vault as a program on cells. -/
def under (p : C Γ α) : L Γ (α × Written Γ) := p.serve (serveSec m A) w
@[simp] theorem under_pure (a : α) : under m A w (pure a : C Γ α) = pure (a, w) := rfl
@[simp] theorem under_bind (p : C Γ α) (f : α → C Γ β) : under m A w (p >>= f) = under m A w p >>= fun y => under m A y.2 (f y.1) := Common.serve_seq ..
@[simp] theorem under_map (f : α → β) (p : C Γ α) : under m A w (f <$> p) = (fun y => (f y.1, y.2)) <$> under m A w p := Common.serve_map ..
@[simp] theorem under_sample (p : PMF α) : under m A w (sample p : C Γ α) = (·, w) <$> sample p := rfl
@[simp] theorem under_sec (c : Sec Γ) : under (α := no_index c.Ans) m A w (sec c) = serveSec m A c w := Common.serve_call ..
theorem under_ite (c : Prop) [Decidable c] (p q : C Γ α) : under m A w (if c then p else q) = if c then under m A w p else under m A w q := apply_ite ..
theorem under_elim (o : Option β) (p : C Γ α) (q : β → C Γ α) : under m A w (o.elim p q) = o.elim (under m A w p) fun b => under m A w (q b) := by
  cases o <;> rfl
theorem serve_reads {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (r : σ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> r s x) s = (·, s) <$> p.via (r s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, Common.via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, Common.via_bind, via_call, bind_map_left, _root_.map_bind, ih]
@[simp] theorem under_run (p : Three.Code Γ α) : under m A w (run p) = (·, w) <$> low m A w p := by
  rw [under, run, Common.serve_via]; simp only [sec, Common.serve_call, serveSec]; exact serve_reads (look m A) p w
@[simp] theorem under_open (p : Three.Code Γ α) : under m A w (open' p) = (·, w) <$> p.via (pub w) := by
  rw [under, open', Common.serve_via]; simp only [sec, Common.serve_call, serveSec]; exact serve_reads pub p w
/-- Programs that write nothing, one after the other. -/
theorem under_each {n : ℕ} {f : Fin n → C Γ α} {q : Fin n → L Γ α} (h : ∀ i, under m A w (f i) = (·, w) <$> q i) : under m A w (each n f) = (·, w) <$> each n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, under_bind, h, ih fun i => h i.succ, under_pure, bind_map_left, _root_.map_bind, LawfulApplicative.map_pure]
theorem host_eq (v : Way) (x : Op Γ) (s : All Γ) : host v x s =
    (fun y => (y.1.1, s.1, s.2.1, y.1.2.1, y.1.2.2, y.2)) <$> under v.mode s.1.2 s.2.2.2.2 (answer v s.1 s.2.1 x s.2.2.1 s.2.2.2.1) := rfl
theorem final_eq (v : Way) (o : Forgery) (s : All Γ) : final v o s = Prod.fst <$> under v.mode s.1.2 s.2.2.2.2 (verdict v s.1 s.2.1 o s.2.2.1 s.2.2.2.1) := rfl

/-! ## On a fixed table -/
/-- The law of the result and of what is written. -/
def onG (p : C Γ α) : PMF (α × Written Γ) := fixed g (under m A w p)
@[simp] theorem onG_pure (a : α) : onG m A g w (pure a : C Γ α) = .pure (a, w) := rfl
@[simp] theorem onG_bind (p : C Γ α) (f : α → C Γ β) : onG m A g w (p >>= f) = (onG m A g w p).bind fun y => onG m A g y.2 (f y.1) := by
  rw [onG, under_bind, fixed_bind]; rfl
@[simp] theorem onG_map (f : α → β) (p : C Γ α) : onG m A g w (f <$> p) = (onG m A g w p).map fun y => (f y.1, y.2) := by rw [onG, under_map, fixed_map]; rfl
@[simp] theorem onG_sample (p : PMF α) : onG m A g w (sample p : C Γ α) = p.map (·, w) := by rw [onG, under_sample, fixed_map, fixed_sample]
theorem onG_ite (c : Prop) [Decidable c] (p q : C Γ α) : onG m A g w (if c then p else q) = if c then onG m A g w p else onG m A g w q := apply_ite ..
theorem onG_elim (o : Option β) (p : C Γ α) (q : β → C Γ α) : onG m A g w (o.elim p q) = o.elim (onG m A g w p) fun b => onG m A g w (q b) := by
  cases o <;> rfl
theorem onG_run {p : Three.Code Γ α} (h : NoDraw p) : onG m A g w (run p) = .pure (Hop.eval (seen m A g w) p, w) := by
  rw [onG, under_run, fixed_map, fixed_eval g (noDraw_low m A w h), eval_low, PMF.pure_map]
theorem onG_open {p : Three.Code Γ α} (h : NoDraw p) : onG m A g w (open' p) = .pure (Hop.eval (seenPub g w) p, w) := by
  rw [onG, under_open, fixed_map, fixed_eval g (noDraw_via h (noDraw_pub w)), eval_viaPub, PMF.pure_map]
theorem onG_each {n : ℕ} {f : Fin n → C Γ α} {a : Fin n → α} (h : ∀ i, onG m A g w (f i) = .pure (a i, w)) : onG m A g w (each n f) = .pure (a, w) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, w)) (funext fun i => i.elim0)
  | succ n ih => simp only [each, onG_bind, h, PMF.pure_bind, ih fun i => h i.succ, onG_pure]; exact congrArg (fun x => PMF.pure (x, w)) (Fin.cons_self_tail a)
theorem noDraw_serveSec (c : Sec Γ) : NoDraw (serveSec m A c w) := by
  have wr {l : L Γ (Entries Γ)} (h : NoDraw l) : NoDraw (writes m w l) := noDraw_ite trivial (noDraw_map _ h)
  have ga {n} {l : Fin n → L Γ (Entries Γ)} (h : ∀ i, NoDraw (l i)) : NoDraw (gather l) := noDraw_map _ (noDraw_each h)
  have hv {pid} {S : Seats Γ} {d} (c : Fin 3) : NoDraw (halves pid S d c) := noDraw_halves _ _ _ _
  have se {S : Seats Γ} {q lb} : NoDraw (sealOf S q lb) := (only_sealOf (U := fun _ => True) fun _ => trivial).noDraw
  cases c with
  | look z => exact noDraw_map _ (noDraw_look ..)
  | pub z => exact noDraw_map _ (noDraw_pub ..)
  | toss => exact noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (wr (ga fun _ => ga fun _ => noDraw_ite trivial
      (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial)))
  | cmt => exact noDraw_map _ (noDraw_ite (noDraw_low _ _ _ (noDraw_bind (noDraw_sdOf _ _ _ _) fun _ => noDraw_H _)) (noDraw_call _))
  | gated => exact noDraw_map _ (noDraw_low _ _ _ (only_gated (U := fun _ => True) trivial (fun _ => trivial) fun _ _ => trivial).noDraw)
  | reveal => exact noDraw_map _ (wr (ga fun _ => noDraw_ite trivial (noDraw_bind (noDraw_low _ _ _ (noDraw_sdOf _ _ _ _)) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial)))
  | opening => exact noDraw_map _ (wr (noDraw_bind (noDraw_low _ _ _ (noDraw_each hv)) fun _ => ga fun _ => noDraw_bind (noDraw_call _) fun _ => trivial))
  | coin => exact noDraw_map _ (noDraw_ite (noDraw_map _ (noDraw_low _ _ _ (noDraw_each fun _ => noDraw_ite trivial (hv _)))) trivial)
  | mask => exact noDraw_map _ (noDraw_ite (noDraw_low _ _ _ (noDraw_bind se fun _ => noDraw_H _)) (noDraw_call _))
  | unmask => exact noDraw_bind (noDraw_low _ _ _ (noDraw_each fun _ => se)) fun _ =>
      noDraw_map _ (wr (noDraw_mapM fun _ => noDraw_bind (noDraw_call _) fun _ => trivial))
  | blind => exact noDraw_map _ (noDraw_ite (noDraw_low _ _ _ (noDraw_bind (noDraw_F _) fun _ => noDraw_H _)) (noDraw_call _))
  | guess => exact noDraw_map _ (noDraw_ite (noDraw_map _ (noDraw_low _ _ _ se)) trivial)
  | note | write => trivial
  | cell z => exact noDraw_map _ (noDraw_call _)
theorem onG_sec (c : Sec Γ) : onG (α := no_index c.Ans) m A g w (sec c) = .pure (Hop.eval g (serveSec m A c w)) := by
  rw [onG, under_sec, fixed_eval g (noDraw_serveSec m A w c)]
@[simp] theorem onG_cell (z : Cell Γ) : onG (α := no_index z.Ans) m A g w (sec (.cell z)) = .pure (g z, w) := onG_sec m A g w (.cell z)
@[simp] theorem onG_write (l : Entries Γ) : onG m A g w (sec (.write l)) = .pure ((), put w l) := onG_sec m A g w (.write l)
@[simp] theorem onG_note (d : Hash) : onG m A g w (sec (.note d)) = .pure ((), w) := onG_sec m A g w (.note d)
end Ogive.Three.Proof
