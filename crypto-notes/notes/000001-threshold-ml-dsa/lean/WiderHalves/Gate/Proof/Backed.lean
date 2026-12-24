import WiderHalves.Gate.Statement
import WiderHalves.Gate.Proof.Tags
import Common.Tools.Encoding
/-! # With no collision and no false tag, each approved session is backed -/
noncomputable section
namespace WiderHalves
open Classical Finset Function Common
open scoped ENNReal
section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem Post.serve {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s : σ} {t : τ}
    {U : α × σ → τ → Prop} (H : Post (under g h) p (s, t) fun a u => U (a, u.1) u.2) : Post g (p.serve h s) t U := fun r hr => by
  rw [lawWith_serve, PMF.support_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact H x hx
theorem Post.under {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} {s : σ} {t : τ}
    {U : R x → σ × τ → Prop} (H : Post g (h x s) t fun a u => U a.1 (a.2, u)) : Post (under g h) (Common.call x) (s, t) U :=
  .call fun r hr => by
    rw [Common.under, PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact H y hy
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret _ => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_map {p : Prog Q R α} {f : α → β} {W : β → Prop} (h : ∀ a, W (f a)) : Leaves W (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
end
namespace Gate
variable {Z α β : Type} {V : Z → Type} {P : Signer V} {G : Approvers} (ν : (z : Z) → PMF (V z)) (k : Link P G → Key)

abbrev laws (P : Signer V) (G : Approvers) (ν : (z : Z) → PMF (V z)) : (z : Ora P G) → PMF (Ora.Ans P G z) :=
  both (Base.law ν) fun _ => unif Dig
theorem world_eq : world P G ν = .random (laws P G ν) := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
abbrev Table (P : Signer V) (G : Approvers) := Tab (Ora.Ans P G)
/-- The answers to oracles and tags, and those to the gate's code. -/
abbrev low := under (ro (laws P G ν)) (trueHost G.F k)
abbrev mid := under (low ν k) (servers (P := P) (G := G))
abbrev St (P : Signer V) (G : Approvers) := P.Config × Book (Link P G) × Table P G

theorem low_ora (z : Ora P G) (b T) : Post (low ν k) (call (R := Two (Ora.Ans P G) Tagging.Ans) (Sum.inl z)) (b, T)
    fun v u => u.1 = b ∧ Grown T u.2 ∧ u.2 z = some v := .under (.map (.call fun _ hr => ⟨rfl, ro_grown _ hr⟩))
theorem low_up (p : Code V β) {W : β → Prop} (hW : Leaves W p) (b T) :
    Post (low ν k) (up p) (b, T) fun a u => W a ∧ u.1 = b ∧ Grown T u.2 := fun r hr => by
  rw [up, lawWith_via] at hr
  exact ⟨lawWith_leaves hW _ r hr, lawWith_inv (Inv := fun u => u.1 = b ∧ Grown T u.2) (fun z u h r hr => by
    obtain ⟨a, c, -⟩ := low_ora ν k (.inl z) u.1 u.2 r hr; exact ⟨a.trans h.1, h.2.trans c⟩) p ⟨rfl, .refl T⟩ r hr⟩
theorem mid_signer (c : P.Call) (g b T) {W : c.Reply × P.Config → Prop} (hW : Leaves W (P.answer c g)) :
    Post (mid ν k) (call (R := Ask.Ans) (Ask.signer c)) (g, b, T) fun v u => W (v, u.1) ∧ u.2.1 = b ∧ Grown T u.2.2 :=
  .under (low_up ν k _ hW b T)
theorem mid_oracle (z : Bytes ⊕ Z) (g b T) : Post (mid ν k) (call (R := Ask.Ans) (Ask.signer (.oracle z))) (g, b, T)
    fun v u => u.1 = g ∧ u.2.1 = b ∧ Grown T u.2.2 ∧ u.2.2 (.inl z) = some v := .under (by
  rw [servers, Signer.answer, up, via_map, via_call]
  exact .map ((low_ora ν k _ b T).mono fun _ _ h => ⟨rfl, h⟩))
theorem mid_hash (p : Point P G) (g b T) : Post (mid ν k) (call (R := Ask.Ans) (Ask.hash p)) (g, b, T)
    fun v u => u.1 = g ∧ u.2.1 = b ∧ Grown T u.2.2 ∧ u.2.2 (.inr p) = some v :=
  .under (.map ((low_ora ν k _ b T).mono fun _ _ h => ⟨rfl, h⟩))
theorem mid_give (e u g b T) : Post (mid ν k) (call (R := Ask.Ans) (Ask.tags (.give e u))) (g, b, T)
    fun v s => v = G.F (k e) u ∧ s = (g, { b with given := (e, u) :: b.given }, T) := .under (.map (.under (.pure ⟨rfl, rfl⟩)))
theorem mid_shown (e g b T) : Post (mid ν k) (call (R := Ask.Ans) (Ask.tags (.shown e))) (g, b, T)
    fun v s => v = k e ∧ s = (g, { b with shown := e :: b.shown }, T) := .under (.map (.under (.pure ⟨rfl, rfl⟩)))
theorem mid_test (e u t g b T) : Post (mid ν k) (call (R := Ask.Ans) (Ask.tags (.test e u t))) (g, b, T)
    fun v s => v = decide (G.F (k e) u = t) ∧ (s = (g, { b with forged := e :: b.forged }, T) ∨
      ¬ (G.F (k e) u = t ∧ (e, u) ∉ b.given ∧ e ∉ b.shown) ∧ s = (g, b, T)) := .under (.map (.under (.pure ⟨rfl, by
  dsimp only; split_ifs with c
  exacts [.inl rfl, .inr ⟨c, rfl⟩]⟩)))

variable (pk : PK)
/-- The table gives mu as the digest of x. -/
def Mu (T : Table P G) (x : Msg) (mu : Bytes) : Prop := ∃ o o' : Out,
  T (.inl (.inl pk.encode)) = some o ∧ T (.inl (.inl (take 64 o ++ x.format))) = some o' ∧ mu = take 64 o'
/-- The table gives u as the input of the tag on x and sid under the link e. -/
def Ev (T : Table P G) (y : Msg × Dig) (e : Link P G) (u : Input) : Prop := ∃ mu d,
  Mu pk T y.1 mu ∧ T (.inr (mu, y.2, e)) = some d ∧ u = (e.2.val + 1, d)
variable {pk}
theorem Mu.grow {T T' : Table P G} {x mu} (h : Mu pk T x mu) (l : Grown T T') : Mu pk T' x mu :=
  let ⟨o, o', a, b, c⟩ := h; ⟨o, o', l _ _ a, l _ _ b, c⟩
theorem Ev.grow {T T' : Table P G} {y e u} (h : Ev pk T y e u) (l : Grown T T') : Ev pk T' y e u :=
  let ⟨mu, d, a, b, c⟩ := h; ⟨mu, d, a.grow l, l _ _ b, c⟩
variable (pk) in
/-- Why approver i counts for the session y. -/
def Why (w : Log P G) (s : St P G) (y : P.Session) (i : Fin G.N) : Prop :=
  i ∈ w.fallen ∨ (y.1, i) ∈ s.2.1.forged ∨ ∃ u, ((y.1, i), u) ∈ s.2.1.given ∧ Ev pk s.2.2 y.2 (y.1, i) u
variable (pk) in
structure Inv (w : Log P G) (s : St P G) : Prop where
  given : ∀ y ∈ s.2.1.given, ∃ x, (y.1.2, x) ∈ w.tagged ∧ Ev pk s.2.2 x y.1 y.2
  shown : ∀ e ∈ s.2.1.shown, e.1 ∈ s.1.fallen ∨ e.2 ∈ w.fallen
  approvers : ∀ i ∈ G.corrupt, i ∈ w.fallen
  servers : ∀ a ∈ P.corrupt, a ∈ s.1.fallen
  approved : ∀ y ∈ s.1.approved, y ∈ w.asked ∧ y.1 ∉ P.corrupt ∧ ∃ S : Finset (Fin G.N), #S = G.T ∧ ∀ i ∈ S, Why pk w s y i
/-- The table and the lists of the book grow. -/
def More (s s' : St P G) : Prop :=
  Grown s.2.2 s'.2.2 ∧ (∀ y ∈ s.2.1.given, y ∈ s'.2.1.given) ∧ ∀ e ∈ s.2.1.forged, e ∈ s'.2.1.forged
theorem Why.more {w w' : Log P G} {s s' y i} (h : Why pk w s y i) (l : More s s') (f : ∀ i ∈ w.fallen, i ∈ w'.fallen) :
    Why pk w' s' y i := h.imp (f i) (.imp (l.2.2 _) fun ⟨u, a, b⟩ => ⟨u, l.2.1 _ a, b.grow l.1⟩)
/-- What keeps the invariant. -/
theorem Inv.next {w w' : Log P G} {s s' : St P G} (h : Inv pk w s) (l : More s s') (t : ∀ y ∈ w.tagged, y ∈ w'.tagged)
    (a : ∀ y ∈ w.asked, y ∈ w'.asked) (f : ∀ i ∈ w.fallen, i ∈ w'.fallen) (f' : ∀ a ∈ s.1.fallen, a ∈ s'.1.fallen)
    (given : ∀ y ∈ s'.2.1.given, y ∈ s.2.1.given ∨ ∃ x, (y.1.2, x) ∈ w'.tagged ∧ Ev pk s'.2.2 x y.1 y.2)
    (shown : ∀ e ∈ s'.2.1.shown, e ∈ s.2.1.shown ∨ e.1 ∈ s'.1.fallen ∨ e.2 ∈ w'.fallen)
    (approved : ∀ y ∈ s'.1.approved, y ∈ s.1.approved ∨
      y ∈ w'.asked ∧ y.1 ∉ P.corrupt ∧ ∃ S : Finset (Fin G.N), #S = G.T ∧ ∀ i ∈ S, Why pk w' s' y i) : Inv pk w' s' where
  given y m := (given y m).elim (fun m => let ⟨x, b, c⟩ := h.given y m; ⟨x, t _ b, c.grow l.1⟩) id
  shown e m := (shown e m).elim (fun m => (h.shown e m).imp (f' _) (f _)) id
  approvers i m := f i (h.approvers i m)
  servers i m := f' i (h.servers i m)
  approved y m := (approved y m).elim (fun m => let ⟨b, c, S, d, e⟩ := h.approved y m
    ⟨a y b, c, S, d, fun i m => (e i m).more l f⟩) id
variable (pk) in
/-- A part of a step that leaves the state of Π as it is and keeps the invariant. -/
def Le (w : Log P G) (s s' : St P G) : Prop := s'.1 = s.1 ∧ More s s' ∧ (Inv pk w s → Inv pk w s')
theorem Le.refl (w : Log P G) (s : St P G) : Le pk w s s := ⟨rfl, ⟨.refl _, fun _ => id, fun _ => id⟩, id⟩
theorem Le.trans {w : Log P G} {s t u : St P G} (a : Le pk w s t) (b : Le pk w t u) : Le pk w s u :=
  ⟨b.1.trans a.1, ⟨a.2.1.1.trans b.2.1.1, fun y m => b.2.1.2.1 y (a.2.1.2.1 y m), fun y m => b.2.1.2.2 y (a.2.1.2.2 y m)⟩,
    b.2.2 ∘ a.2.2⟩
theorem Le.of {w : Log P G} {s s' : St P G} (g : s'.1 = s.1) (l : More s s')
    (given : ∀ y ∈ s'.2.1.given, y ∈ s.2.1.given ∨ ∃ x, (y.1.2, x) ∈ w.tagged ∧ Ev pk s'.2.2 x y.1 y.2)
    (shown : ∀ e ∈ s'.2.1.shown, e ∈ s.2.1.shown ∨ e.1 ∈ s'.1.fallen ∨ e.2 ∈ w.fallen) : Le pk w s s' :=
  ⟨g, l, fun h => h.next l (fun _ => id) (fun _ => id) (fun _ => id) (fun _ m => g ▸ m) given shown fun _ m => .inl (g ▸ m)⟩
theorem Le.table {w : Log P G} {s s' : St P G} (g : s'.1 = s.1) (b : s'.2.1 = s.2.1) (l : Grown s.2.2 s'.2.2) : Le pk w s s' :=
  .of g ⟨l, fun _ m => b ▸ m, fun _ m => b ▸ m⟩ (fun _ m => .inl (b ▸ m)) fun _ m => .inl (b ▸ m)

theorem post_mu (w : Log P G) (x : Msg) (s : St P G) : Post (mid ν k) (muOf pk x) s fun mu t => Le pk w s t ∧ Mu pk t.2.2 x mu :=
  (mid_oracle ν k _ s.1 s.2.1 s.2.2).bind fun o t ⟨a, b, c, d⟩ => (mid_oracle ν k _ t.1 t.2.1 t.2.2).bind fun o' t' ⟨a', b', c', d'⟩ =>
    .pure ⟨.table (a'.trans a) (b'.trans b) (c.trans c'), o, o', c' _ _ d, d', rfl⟩
theorem post_input (w : Log P G) {y : Msg × Dig} {mu} (e : Link P G) {s : St P G} (h : Mu pk s.2.2 y.1 mu) :
    Post (mid ν k) (input mu y.2 e) s fun u t => Le pk w s t ∧ Ev pk t.2.2 y e u :=
  .map ((mid_hash ν k _ s.1 s.2.1 s.2.2).mono fun d _ ⟨a, b, c, e⟩ => ⟨.table a b c, mu, d, h.grow c, e, rfl⟩)
theorem post_show (w : Log P G) (e : Link P G) (s : St P G) (h : e.1 ∈ s.1.fallen ∨ e.2 ∈ w.fallen) :
    Post (mid ν k) (call (R := Ask.Ans) (Ask.tags (.shown e))) s fun _ t => Le pk w s t :=
  (mid_shown ν k e s.1 s.2.1 s.2.2).mono fun _ _ ⟨_, a⟩ => by
    subst a
    refine Le.of rfl ⟨.refl _, fun _ => id, fun _ => id⟩ (fun _ => .inl) fun _ m => ?_
    rcases List.mem_cons.1 m with rfl | m
    exacts [.inr h, .inl m]
theorem post_shows (w : Log P G) {n : ℕ} (e : Fin n → Link P G) (s : St P G) (h : ∀ j, (e j).1 ∈ s.1.fallen ∨ (e j).2 ∈ w.fallen) :
    Post (mid ν k) (each n fun j => call (R := Ask.Ans) (Ask.tags (.shown (e j)))) s fun _ t => Le pk w s t :=
  (Post.each (U := fun _ _ _ => True) (Le.refl w) Le.trans (fun _ _ _ _ _ _ => trivial) fun j t l =>
    (post_show ν k w (e j) t (l.1 ▸ h j)).mono fun _ _ a => ⟨a, trivial⟩).mono fun _ _ h => h.1
theorem post_passes {w : Log P G} (a : Fin P.m) (S t) (y : Msg × Dig) {s : St P G} (h : Inv pk w s) (ha : a ∉ s.1.fallen) :
    Post (mid ν k) (verdicts pk a S t y) s fun v u => Le pk w s u ∧ ∀ i ∈ S, v i → Why pk w u (a, y) i := by
  unfold verdicts
  split_ifs with c
  swap
  · exact .pure ⟨.refl _ _, fun _ _ => nofun⟩
  refine (post_mu ν k w y.1 s).bind fun mu s₁ ⟨l₁, m⟩ => ((Post.each (U := fun i (v : Bool) u => i ∈ S → v → Why pk w u (a, y) i)
    (Le.refl w) Le.trans (fun i v u u' H l m p => (H m p).more l.2.1 fun _ => id) fun i s₂ l₂ => ?_).mono
      fun v u ⟨l, H⟩ => ⟨l₁.trans l, H⟩)
  split_ifs with d
  swap
  · exact .pure ⟨.refl _ _, fun m => (d m).elim⟩
  refine (post_input ν k w (a, i) (m.grow l₂.2.1.1)).bind fun u s₃ ⟨l₃, ev⟩ =>
    (mid_test ν k _ _ _ s₃.1 s₃.2.1 s₃.2.2).mono fun v s₄ ⟨hv, hs⟩ => ?_
  have l := (l₁.trans l₂).trans l₃
  subst hv
  rcases hs with rfl | ⟨e, rfl⟩
  · exact ⟨l₃.trans (.of rfl ⟨.refl _, fun _ => id, fun _ => List.mem_cons_of_mem _⟩ (fun _ => .inl) fun _ => .inl),
      fun _ _ => .inr (.inl List.mem_cons_self)⟩
  · refine ⟨l₃, fun _ p => ?_⟩
    by_cases f : ((a, i), u) ∈ s₃.2.1.given
    · exact .inr (.inr ⟨u, f, ev⟩)
    · exact .inl (((l.2.2 h).shown (a, i) (not_not.1 fun n => e ⟨of_decide_eq_true p, f, n⟩)).resolve_left (l.1 ▸ ha))

/-- Each move keeps the invariant. -/
theorem post_answer (x : Move P G) {w : Log P G} {s : St P G} (h : Inv pk w s) :
    Post (mid ν k) (answer pk x w) s fun r t => Inv pk r.2 t := by
  obtain ⟨g, b, T⟩ := s
  rcases x with (z | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, t⟩ | a | i
  · exact .map ((mid_oracle ν k z g b T).mono fun _ _ ⟨a, c, d, _⟩ => (Le.table (s := (g, b, T)) a c d).2.2 h)
  · exact .map ((mid_hash ν k p g b T).mono fun _ _ ⟨a, c, d, _⟩ => (Le.table (s := (g, b, T)) a c d).2.2 h)
  · refine .map ((mid_signer ν k (.step x) g b T (W := fun r => r.2.approved = g.approved ∧ r.2.fallen = g.fallen) ?_).mono
      fun _ u ⟨⟨a, a'⟩, c, d⟩ => h.next ⟨d, fun _ m => c ▸ m, fun _ m => c ▸ m⟩ (fun _ => id) (fun _ => id) (fun _ => id)
        (fun _ m => a' ▸ m) (fun _ m => .inl (c ▸ m)) (fun _ m => .inl (c ▸ m)) fun _ m => .inl (a ▸ m))
    rw [Signer.answer]; split_ifs
    exacts [leaves_map fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  · let w' : Log P G := { w with tagged := (i, x, sid) :: w.tagged }
    have h' : Inv pk w' (g, b, T) := h.next (Le.refl (pk := pk) w _).2.1 (fun _ => List.mem_cons_of_mem _) (fun _ => id) (fun _ => id)
      (fun _ => id) (fun _ => .inl) (fun _ => .inl) fun _ => .inl
    refine (post_mu ν k w' x _).bind fun mu s₁ ⟨l₁, m⟩ => .map ((Post.each (U := fun _ _ _ => True) (Le.refl w') Le.trans
      (fun _ _ _ _ _ _ => trivial) fun a s₂ l₂ => ?_).mono fun _ _ l => (l₁.trans l.1).2.2 h')
    refine (post_input ν k w' (y := (x, sid)) (a, i) (m.grow l₂.2.1.1)).bind fun u s₃ ⟨l₃, ev⟩ =>
      (mid_give ν k _ _ s₃.1 s₃.2.1 s₃.2.2).mono fun v s₄ ⟨_, hs⟩ => ⟨l₃.trans (hs ▸ ?_), trivial⟩
    exact .of rfl ⟨.refl _, fun _ => List.mem_cons_of_mem _, fun _ => id⟩
      (fun y m => (List.mem_cons.1 m).elim (fun c => .inr (by subst c; exact ⟨_, List.mem_cons_self, ev⟩)) .inl) fun _ => .inl
  · refine (mid_signer ν k (.ask a r) g b T (W := fun o => o.2.approved = g.approved ∧ o.2.fallen = g.fallen ∧
      ∀ y ∈ o.1, a ∉ g.fallen ∧ o.2.waiting = some (a, r, some y)) ?_).bind fun y s₁ ⟨⟨a₁, a₂, a₃⟩, c, d⟩ => ?_
    · rw [Signer.answer]; split_ifs with e
      exacts [leaves_map fun _ => ⟨rfl, rfl, fun _ m => ⟨e.2, by rw [Option.mem_def.1 m]⟩⟩, ⟨rfl, rfl, nofun⟩]
    have h₁ : Inv pk w s₁ := h.next ⟨d, fun _ m => c ▸ m, fun _ m => c ▸ m⟩ (fun _ => id) (fun _ => id) (fun _ => id)
      (fun _ m => a₂ ▸ m) (fun _ m => .inl (c ▸ m)) (fun _ m => .inl (c ▸ m)) fun _ m => .inl (a₁ ▸ m)
    refine Post.bind (P := fun (v : Fin G.N → Bool) u => Le pk w s₁ u ∧ ∀ y' ∈ y, ∀ i ∈ S, v i → Why pk w u (a, y') i) ?_
      fun v s₂ ⟨l, H₀⟩ => ?_
    · cases y with
      | none => exact .pure ⟨.refl _ _, nofun⟩
      | some y => exact (post_passes ν k a S t y h₁ (a₂ ▸ (a₃ y rfl).1)).mono fun _ _ H => ⟨H.1, fun _ e => by cases e; exact H.2⟩
    generalize hok : decide (y.isSome ∧ #S = G.T ∧ ∀ i ∈ S, v i) = ok
    have H : ok → ∃ y' ∈ y, #S = G.T ∧ ∀ i ∈ S, Why pk w s₂ (a, y') i := fun p => by
      obtain ⟨b₁, b₂, b₃⟩ := of_decide_eq_true (hok.trans p)
      obtain ⟨y', e⟩ := Option.isSome_iff_exists.1 b₁
      exact ⟨y', e, b₂, fun i m => H₀ y' e i m (b₃ i m)⟩
    refine .map ((mid_signer ν k (.decide ok) s₂.1 s₂.2.1 s₂.2.2 (W := fun o => o.2.fallen = s₂.1.fallen ∧ ∀ y' ∈ o.2.approved,
      y' ∈ s₂.1.approved ∨ ok ∧ ∃ r, s₂.1.waiting = some (y'.1, r, some y'.2)) ?_).mono fun _ s₃ ⟨⟨e₁, e₂⟩, e₃, e₄⟩ => ?_)
    · rw [Signer.answer]
      rcases s₂.1.waiting with _ | ⟨a', r', y'⟩
      · exact ⟨rfl, fun _ => .inl⟩
      · refine leaves_map fun _ => ⟨rfl, fun z m => (List.mem_append.1 m).elim (fun m => .inr ?_) .inl⟩
        cases y' <;> cases ok <;> simp at m
        subst m; exact ⟨rfl, r', rfl⟩
    have more : More s₂ s₃ := ⟨e₄, fun _ m => e₃ ▸ m, fun _ m => e₃ ▸ m⟩
    refine (l.2.2 h₁).next more (fun _ => id) (fun _ => List.mem_append_right _) (fun _ => id) (fun _ m => e₁ ▸ m)
      (fun _ m => .inl (e₃ ▸ m)) (fun _ m => .inl (e₃ ▸ m)) fun z m => (e₂ z m).imp_right fun ⟨p, r', q⟩ => ?_
    obtain ⟨y', rfl, c₁, c₂⟩ := H p
    obtain ⟨f₁, f₂⟩ := a₃ y' rfl
    rw [l.1, f₂] at q
    obtain rfl : z = (a, y') := by cases z; simp_all
    exact ⟨List.mem_append_left _ List.mem_cons_self, fun m => f₁ (h.servers a m), S, c₁, fun i m => (c₂ i m).more more fun _ => id⟩
  · refine (mid_signer ν k (.fall a) g b T (W := fun o => o.2.approved = g.approved ∧ (∀ a' ∈ g.fallen, a' ∈ o.2.fallen) ∧
      (o.1.isSome → a ∈ o.2.fallen)) ?_).bind fun y s₁ ⟨⟨a₁, a₂, a₃⟩, c, d⟩ => ?_
    · rw [Signer.answer]; split_ifs
      exacts [⟨rfl, fun _ => List.mem_cons_of_mem _, fun _ => List.mem_cons_self⟩, ⟨rfl, fun _ => id, nofun⟩]
    have h₁ : Inv pk w s₁ := h.next ⟨d, fun _ m => c ▸ m, fun _ m => c ▸ m⟩ (fun _ => id) (fun _ => id) (fun _ => id)
      a₂ (fun _ m => .inl (c ▸ m)) (fun _ m => .inl (c ▸ m)) fun _ m => .inl (a₁ ▸ m)
    cases y with
    | none => exact .pure h₁
    | some y => exact .map ((post_shows ν k w (fun i => (a, i)) s₁ fun _ => .inl (a₃ rfl)).mono fun _ _ l => l.2.2 h₁)
  · rw [answer]; split_ifs
    swap
    · exact .pure h
    let w' : Log P G := { w with fallen := i :: w.fallen }
    have h' : Inv pk w' (g, b, T) := h.next (Le.refl (pk := pk) w _).2.1 (fun _ => id) (fun _ => id) (fun _ => List.mem_cons_of_mem _)
      (fun _ => id) (fun _ => .inl) (fun _ => .inl) fun _ => .inl
    exact .map ((post_shows ν k w' (fun a => (a, i)) _ fun _ => .inr List.mem_cons_self).mono fun _ _ l => l.2.2 h')

theorem post_front (A : Adversary P G α) (pub : P.Pub) (s : P.State) (T : Table P G) :
    Post (mid ν k) (front A pub) (P.first s, ⟨[], [], []⟩, T) fun r t => Inv (P.pk pub) r.2 t := by
  let w : Log P G := ⟨[], [], G.corrupt.toList⟩
  have h : Inv (P.pk pub) w (P.first s, ⟨[], [], []⟩, T) :=
    ⟨nofun, nofun, fun _ => mem_toList.2, fun _ => mem_toList.2, nofun⟩
  refine Post.bind (P := fun _ t => Inv (P.pk pub) w t) ?_ fun _ t ht r hr =>
    lawWith_serve_inv (Inv := Inv (P.pk pub)) (fun x _ _ h => post_answer ν k x h) _ ht r hr
  refine (Post.each (U := fun _ _ _ => True) (Le.refl w) Le.trans (fun _ _ _ _ _ _ => trivial) fun a t l =>
    (Post.each (U := fun _ _ _ => True) (Le.refl w) Le.trans (fun _ _ _ _ _ _ => trivial) fun i t' l' => ?_).mono
      fun _ _ l => ⟨l.1, trivial⟩).mono fun _ _ l => l.1.2.2 h
  split_ifs with c
  swap
  · exact .pure ⟨.refl _ _, trivial⟩
  refine .map ((post_show ν k w _ t' ?_).mono fun _ _ e => ⟨e, trivial⟩)
  rw [(l.trans l').1]
  exact (mem_filter.1 c).2.imp mem_toList.2 mem_toList.2

/-! ## The end -/
/-- The first 64 bytes of FIPS 204's hash, and the digests of approvals. -/
def mark : (z : Ora P G) → Ora.Ans P G z → Option Bytes
  | .inl (.inl _), o => some (take 64 o) | .inl (.inr _), _ => none | .inr _, d => some (List.ofFn d)
theorem mark_rare (z : Ora P G) (d : Bytes) : mean (laws P G ν z) (fun v => ind (d ∈ mark z v)) ≤ 1 / 2 ^ 512 := by
  rcases z with (y | z) | p
  · exact le_trans (mean_ind_mono _ fun v _ e => (Option.some.inj e : take 64 v = d))
      ((mean_take_set 64 (by norm_num) {d} 1 (by simp)).trans (by norm_num))
  · exact mean_le _ fun _ _ => (ind_neg nofun).le.trans zero_le
  · refine le_trans (mean_ind_mono _ fun v _ e => (Option.some.inj e : List.ofFn v = d))
      ((mean_unif_set {v : Dig | List.ofFn v = d} 1 ?_).trans (by rw [card_Dig]; simp))
    exact Set.encard_le_one_iff.2 fun a b (ha : _ = _) (hb : _ = _) => List.ofFn_injective (ha.trans hb.symm)
theorem format_inj {x x' : Msg} (h : x.format = x'.format) : x = x' := by
  obtain ⟨c, m, s⟩ := x; obtain ⟨c', m', s'⟩ := x'
  simp only [Msg.format, List.cons_append, List.cons.injEq, true_and] at h
  have l : c.length = c'.length := by
    have := congrArg Fin.val h.1
    simpa [Nat.mod_eq_of_lt s, Nat.mod_eq_of_lt s'] using this
  obtain ⟨rfl, rfl⟩ := List.append_inj h.2 l
  rfl
theorem Ev.inj {T : Table P G} (sep : Sep mark T) {y y' e u} (h : Ev pk T y e u) (h' : Ev pk T y' e u) : y = y' := by
  obtain ⟨mu, d, ⟨o, o₁, a, b, c⟩, f, rfl⟩ := h
  obtain ⟨mu', d', ⟨o', o₂, a', b', c'⟩, f', e'⟩ := h'
  obtain rfl : d = d' := (Prod.mk.inj e').2
  obtain rfl : o = o' := Option.some.inj (a.symm.trans a')
  obtain ⟨rfl, s, -⟩ : mu = mu' ∧ y.2 = y'.2 ∧ e = e := by simpa using sep _ _ _ _ f f' _ rfl rfl
  have := sep _ _ _ _ b b' mu (congrArg some c.symm) (congrArg some c'.symm)
  exact Prod.ext (format_inj (by simpa using this)) s
theorem Inv.backed {w : Log P G} {s : St P G} (h : Inv pk w s) (sep : Sep mark s.2.2) (fair : ¬ ∃ e ∉ known P G, e ∈ s.2.1.forged) :
    {x | x ∈ s.1.approved} ⊆ w.backed := fun y m => by
  obtain ⟨a, b, S, c, d⟩ := h.approved y m
  refine ⟨a, c ▸ card_le_card fun i m => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  rcases d i m with e | e | ⟨u, e, f⟩
  · exact .inl e
  · exact .inl (h.approvers i ((mem_filter.1 (not_not.1 fun n => fair ⟨_, n, e⟩)).2.resolve_left b))
  · obtain ⟨x, e', f'⟩ := h.given _ e
    exact .inr (f.inj sep f' ▸ e')
end Gate
end WiderHalves
