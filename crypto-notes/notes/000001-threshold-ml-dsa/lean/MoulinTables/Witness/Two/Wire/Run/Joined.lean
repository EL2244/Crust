import MoulinTables.Witness.Two.Wire.Run.Rounds
import MoulinTables.Witness.Two.Wire.Run.Early
import MoulinTables.Proof.Two.Honest.Run

/-! # The two runs as one joint draw -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Honest (Guide Ext parties Quiet)
open MoulinTables.Honest (only_bind only_map only_call only_each only_mapM leaves_bind leaves_all)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {V₀ : Vault p}
  {e : Name → Vec 5 Fq} {α : Type}

/-! ## The attempts stay while lists are served -/
theorem keeps_only {X σ β : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {P : X → Prop} {φ : σ → β}
    (hh : ∀ x s, P x → ∀ r ∈ (h x s).support, φ r.2 = φ s) {c : Prog X Y α} (hc : Only P c) (s : σ) : ∀ r ∈ (lawWith h c s).support, φ r.2 = φ s := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hc b hb) s r hr
  | ask x k ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (ih _ (hc.2 _) _ r hr).trans (hh x s hc.1 y hy)
theorem only_mono {X : Type} {Y : X → Type} {P P' : X → Prop} (h : ∀ x, P x → P' x) {c : Prog X Y α} (hc : Only P c) : Only P' c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hc b hb)
  | ask x k ih => exact ⟨h x hc.1, fun r => ih r (hc.2 r)⟩
/-- The calls of the vault that change no secret. -/
def Still (z : Bytes ⊕ Ask p) : Prop := Quiet z ∨ ∃ κ l i, z = .inr (.plus κ l i)
theorem step_quiet {F : Finset p.Party} {x : Call p} (hx : Honest.Late (.inr x) ∨ ∃ κ l i, x = .plus κ l i) (B : Book p) :
    Only Still (Book.step C F Q x B) := by
  unfold Book.step
  rcases hx with hx | ⟨κ, l, i, rfl⟩ <;> split
  · exact only_mono (fun _ => .inl) (Honest.act_late _ B hx).1
  · cases x <;> first | exact hx.elim | trivial
  · exact only_map _ (only_call (.inr ⟨_, _, _, rfl⟩))
  · trivial
theorem quiet_attempts {h : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)} (hh : h = Honest.beside H key ∨ h = faint H key)
    (z V) (hz : Still z) : ∀ r ∈ (h z V).support, r.2.attempts = V.attempts := fun r hr => by
  rcases hz with hz | ⟨κ, l, i, rfl⟩
  swap; · rcases hh with rfl | rfl <;> rw [(plus_law (key := key) hr).1.1]
  rcases hh with rfl | rfl <;> rcases z with z | z
  all_goals first
    | rw [(PMF.mem_support_pure_iff _ _).1 hr]
    | cases z <;> first | exact hz.elim | rw [(PMF.mem_support_pure_iff _ _).1 hr] | rw [(plus_law (key := key) hr).1.1]
/-- Calls of the hash and of the shifts. -/
def Calm : Bytes ⊕ Ask p → Prop | .inl _ | .inr (.plus ..) => True | _ => False
theorem calm_attempts (z V) (hz : Calm z) : ∀ r ∈ (faint (p := p) H key z V).support, r.2.attempts = V.attempts := fun r hr => by
  rcases z with z | z
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · cases z <;> first | exact hz.elim | rw [(plus_law (key := key) hr).1.1]
theorem picks_calm (W : Desk R) (l : Label p) : Only Calm (W.picks l) := by
  cases l with
  | step v =>
    rw [Desk.picks]
    cases W.book.key with
    | none => trivial
    | some k =>
      refine only_mapM (fun i => only_map _ ?_) _
      unfold pick; split
      · trivial
      · exact only_bind (only_call trivial) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial)
          fun _ => only_map _ (only_each fun _ => only_map _ (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial))
  | _ => trivial
theorem ideal_attempts {A : Adversary p α} (hA : Only Honest.Late A) (s) : ∀ r ∈ (lawWith (idealHost H key C Q) A s).support, r.2.2.attempts = s.2.attempts :=
  keeps_only (φ := fun s : Book p × Vault p => s.2.attempts) (fun x s hx r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine keeps_only (quiet_attempts (.inl rfl)) ?_ _ y hy
    rcases x with x | x
    exacts [only_map _ (only_call (.inl trivial)), step_quiet (.inl hx) _]) hA s
/-- The moves that serve a list. -/
def LateMove : Bytes ⊕ Move R → Prop
  | .inr (.call x _) => Honest.Late (.inr x) ∨ ∃ κ l i, x = .plus κ l i | .inr (.commit ..) => False | _ => True
theorem only_via {X X' : Type} {Y : X → Type} {Y' : X' → Type} {P : X' → Prop} {f : (x : X) → Prog X' Y' (Y x)} (hf : ∀ x, Only P (f x)) (c : Prog X Y α) :
    Only P (c.via f) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact only_bind (hf x) ih
theorem clerk_late {x : Bytes ⊕ Call p} (hx : Honest.Late x) (T : Tally R) : Only LateMove (clerk C Q e x T) := by
  have m (T : Tally R) (z x r) : Only LateMove (mirror C Q T z x r) := only_map _ (only_via (fun y => by
    rcases y with y | y
    · exact only_call trivial
    · cases y <;> first | trivial | exact only_map _ (only_call (.inr ⟨_, _, _, rfl⟩))) _)
  rcases x with x | x
  · exact only_map _ (only_call trivial)
  · cases x <;> first | exact hx.elim | skip
    · exact only_bind (only_call (.inl hx)) fun _ => m ..
    · exact only_bind (only_call (.inl hx)) fun _ => m ..
    · exact only_bind (only_call (.inl hx)) fun _ => only_bind (m ..) fun _ => trivial
    · rw [clerk]; split
      · refine only_bind (only_bind (only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => ?_) fun _ =>
          only_bind (only_each fun _ => only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => ?_) fun _ =>
          only_bind (only_each fun _ => only_call trivial) fun _ => trivial) fun _ => m ..
        · exact only_bind (only_each fun _ => only_map _ (only_call trivial)) fun _ => only_map _ (only_call trivial)
        · exact only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial
      · exact m ..
    · rw [clerk]; split <;> first | exact m .. | exact only_bind (only_call trivial) fun _ => m ..
theorem wire_attempts (x : Bytes ⊕ Move R) (s) (hx : LateMove x) : ∀ r ∈ (wire H g key C C' Q x s).support, r.2.2.attempts = s.2.attempts := fun r hr => by
  obtain ⟨W, V⟩ := s
  rcases x with x | z | _ | ⟨j, n, i, k⟩ | ⟨x, named⟩
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · exact hx.elim
  · rw [← lawWith_call (wire H g key C C' Q), ← play, wire_show] at hr
    cases o : W.sentAt j n i <;> simp only [o, Option.elim_some, Option.elim_none] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    · split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · rw [wire, move] at hr
    split_ifs at hr
    · rw [fixed_bind, fixed_beside] at hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      refine Eq.trans ?_ (keeps_only (quiet_attempts (.inr rfl)) (step_quiet hx _) _ y hy)
      dsimp only at hr
      split at hr
      · rw [fixed_bind, fixed_beside] at hr
        obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact keeps_only (P := Calm) (calm_attempts) (picks_calm ..) _ c hc
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
theorem clerk_attempts {A : Adversary p α} (hA : Only Honest.Late A) (t) :
    ∀ r ∈ (lawWith (clerkHost H g key C C' Q e) A t).support, r.2.2.2.attempts = t.2.2.attempts :=
  keeps_only (φ := fun t : Tally R × Desk R × Vault p => t.2.2.attempts) (fun x t hx r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact keeps_only (φ := fun s : Desk R × Vault p => s.2.attempts) wire_attempts (clerk_late hx _) _ y hy) hA t

/-! ## The views in the book only grow -/
def Adds (B B' : Book p) : Prop := ∀ j, B.called j ⊆ B'.called j
theorem Adds.shut {B B' : Book p} (h : Adds B B') (w : ¬ Wide C C' g B) : ¬ Wide C C' g B' := fun x => w fun l v hv => x l v (h l hv)
theorem adds_of {B B' : Book p} (j v) (h : B'.called = update B.called j (insert v (B.called j))) : Adds B B' := fun l u hu => by
  rw [h, update_apply]; split_ifs with e
  exacts [.inr (e ▸ hu), hu]
theorem step_grows {F : Finset p.Party} (x : Call p) (B : Book p) : Leaves (fun r => Adds B r.2) (Book.step C F Q x B) := by
  have z : Adds B B := fun _ => subset_rfl
  have mp {β γ : Type} {P : γ → Prop} (c : Code p β) {f : β → γ} (h : ∀ a, P (f a)) : Leaves P (f <$> c) := (leaves_bind ..).2 (leaves_all _ h)
  have sq {β γ : Type} {P : γ → Prop} (c : Code p β) {f : β → Code p γ} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := (leaves_bind ..).2 (leaves_all _ h)
  have li {γ : Type} {P : γ → Prop} {c : Prop} {_ : Decidable c} {a b : Code p γ} (ha : Leaves P a) (hb : Leaves P b) : Leaves P (if c then a else b) := by
    split_ifs <;> assumption
  have pu {γ : Type} {P : γ → Prop} {a : γ} (h : P a) : Leaves P (pure a : Code p γ) := h
  have el {β γ : Type} {P : γ → Prop} (o : Option β) {a : Code p γ} {f : β → Code p γ} (ha : Leaves P a) (hf : ∀ b, Leaves P (f b)) : Leaves P (o.elim a f) := by
    cases o; exacts [ha, hf _]
  unfold Book.step
  split
  swap
  · split
    · exact li (pu z) (mp _ fun _ => z)
    · exact z
  cases x <;> simp only [Book.act]
  case list j l => exact li (li (mp _ fun _ => adds_of j { list := l } rfl) (pu (adds_of j { list := l } rfl))) (pu z)
  case step j n _ _ =>
    refine el _ (pu z) fun o => li (sq _ fun picks => li (pu z) ?_) (pu z)
    refine pu ?_
    dsimp only
    cases Book.records _ _ with
    | none => exact adds_of j _ rfl
    | some r => simp only [Option.elim_some]; split_ifs <;> exact adds_of j _ rfl
  case ask n =>
    refine el _ (pu z) fun r => ?_
    split
    · refine li ?_ ?_ <;> first | exact pu z | exact mp _ fun _ => z
    · exact pu z
  case spend => refine pu ?_; dsimp only; split <;> exact z
  case reclaim => refine pu ?_; dsimp only; split; split_ifs; all_goals exact z
  all_goals first
    | exact pu z
    | exact mp _ fun _ => z
    | exact li (pu z) (mp _ fun _ => z)
    | exact li (mp _ fun _ => z) (pu z)
    | (refine pu ?_; dsimp only; split_ifs <;> exact z)
theorem inv_only {X σ : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {P : X → Prop} {I : σ → Prop}
    (hh : ∀ x s, P x → I s → ∀ r ∈ (h x s).support, I r.2) {c : Prog X Y α} (hc : Only P c) (s : σ) (i : I s) : ∀ r ∈ (lawWith h c s).support, I r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact i
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hc b hb) s i r hr
  | ask x k ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ (hc.2 _) _ (hh x s hc.1 i y hy) r hr
theorem ideal_shut {A : Adversary p α} (s) (w : ¬ Wide C C' g s.1) : ∀ r ∈ (lawWith (idealHost H key C Q) A s).support, ¬ Wide C C' g r.2.1 :=
  lawWith_inv (Inv := fun s : Book p × Vault p => ¬ Wide C C' g s.1) (fun x s w r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases x with x | x
    · simp only [parties, lawWith_map] at hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact w
    · exact (lawWith_leaves (step_grows x s.1) _ y hy).shut w) A w
theorem wire_grows (x : Bytes ⊕ Move R) (s) (hx : LateMove x) : ∀ r ∈ (wire H g key C C' Q x s).support, Adds s.1.book r.2.1.book := fun r hr => by
  obtain ⟨W, V⟩ := s
  have z : Adds W.book W.book := fun _ => subset_rfl
  rcases x with x | y | _ | ⟨j, n, i, k⟩ | ⟨x, named⟩
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact z
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact z
  · exact hx.elim
  · rw [← lawWith_call (wire H g key C C' Q), ← play, wire_show] at hr
    cases o : W.sentAt j n i <;> simp only [o, Option.elim_some, Option.elim_none] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact z
    · split_ifs at hr
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lawWith_leaves (step_grows _ W.book) _ y hy
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact z
  · rw [wire, move] at hr
    split_ifs at hr
    · rw [fixed_bind, fixed_beside] at hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      have a := lawWith_leaves (step_grows x W.book) _ y hy
      have n : (W.note named y.1.2 x y.1.1).1.book = y.1.2 := by unfold Desk.note; split <;> rfl
      dsimp only at hr
      split at hr
      · rw [fixed_bind] at hr
        obtain ⟨c, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact n.symm ▸ a
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact n.symm ▸ a
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact z
theorem clerk_shut {A : Adversary p α} (hA : Only Honest.Late A) (t) (w : ¬ Wide C C' g t.2.1.book) :
    ∀ r ∈ (lawWith (clerkHost H g key C C' Q e) A t).support, ¬ Wide C C' g r.2.2.1.book :=
  inv_only (I := fun t : Tally R × Desk R × Vault p => ¬ Wide C C' g t.2.1.book) (fun x t hx w r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact inv_only (I := fun s : Desk R × Vault p => ¬ Wide C C' g s.1.book) (fun x s hx w r hr => (wire_grows x s hx r hr).shut w)
      (clerk_late hx _) _ w y hy) hA t w
theorem Twin.wide {B : Book p} {W : Desk R} (h : Twin key C B W) : Wide C C' g W.book ↔ Wide C C' g B := by rw [h.book]; rfl
/-- The runs agree until a reject seed may open a lock, and from then on both books fail the test. -/
theorem late_joint (h : ∀ x, Honest.Late (.inr x) → AlikeIf H g key C C' Q V₀ e (Wide C C' g) x) {A : Adversary p α} (hA : Only Honest.Late A) {s t}
    (i : Tied H g key C C' V₀ s t) : Joint (fun r r' => (r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2) ∨ (¬ Wide C C' g r.2.1 ∧ ¬ Wide C C' g r'.2.2.1.book))
      (lawWith (idealHost H key C Q) A s) (lawWith (clerkHost H g key C C' Q e) A t) := by
  induction A generalizing s t with
  | ret a => exact .pure (.inl ⟨rfl, i⟩)
  | draw l k ih => exact (Joint.diag (Rel := fun a b => a = b ∧ a ∈ l.support) fun _ ha => ⟨rfl, ha⟩).bind fun b _ x => x.1 ▸ ih b (hA b x.2) i
  | ask x k ih =>
    by_cases w : Wide C C' g s.1
    swap
    · exact .indep fun r hr r' hr' => .inr ⟨ideal_shut s w r hr, clerk_shut hA t (mt i.twin.wide.1 w) r' hr'⟩
    refine Joint.bind (Rel := fun r r' => r.1 = r'.1 ∧ Tied H g key C C' V₀ r.2 r'.2) ?_ fun r r' x => x.1 ▸ ih _ (hA.2 _) x.2
    rcases x with x | x
    · simp only [idealHost, clerkHost, under, parties, clerk, lawWith_map, hash, play, lawWith_call, Honest.beside, wire, pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, i⟩
    · exact h x hA.1 s t i w

theorem after_late (v : Choices p) (k sums msg msg') : Only Honest.Late (afterStock C v k sums msg msg') :=
  only_bind (Honest.serve_late ..) fun r => by cases r; exacts [trivial, only_bind (Honest.serve_late ..) fun _ => trivial]
theorem after_sums (v : Choices p) (k sums msg msg') : Leaves (·.sums = sums) (afterStock C v k sums msg msg') :=
  (leaves_bind ..).2 (leaves_all _ fun r => by cases r; exacts [rfl, (leaves_bind ..).2 (leaves_all _ fun _ => rfl)])
theorem Twin.signed {B : Book p} {W : Desk R} (h : Twin key C B W) : W.book.signed = B.signed := by rw [h.book]
theorem Fresh.tied {s t} (h : Fresh (R := R) g key C C' s t) (k : s.1.key = some key.pub) : Tied H g key C C' s.2 s t :=
  ⟨h.vault, rfl, h.twin, h.book, k, by simp [Drawn, h.none.1], fun _ _ =>
    ⟨h.sound, h.views, h.stored, by simp [h.none.1], by simp [h.none.2.1], by simp [h.none.2.2.1]⟩⟩

/-- **Both runs,** with one stock, and with one end if the noise is short and the locks stay shut. -/
theorem together {v : Choices p} (hp : p.Ok) (hw : Wired (R := R) C C' ε v key) (msg msg' : Bytes) :
    Joint (fun r r' => (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 ↔ Tame r'.1.sums r'.2.2 ∧ Wide C C' g r'.2.1.book) ∧
      (Tame r.1.1.sums r.2 ∧ Wide C C' g r.1.2 → r'.1 = r.1.1 ∧ r'.2.1.book.signed = r.1.2.signed ∧ r'.2.2 = r.2))
      (honestRun C ∅ Q v H key msg msg') (wireRun C C' Q H g v key msg msg') := by
  obtain ⟨e1, e2⟩ := early p R ε H g key C C' Q v hp hw
  obtain ⟨hR, hC, hf, pan, short⟩ := hw
  have served {β : Type} (e) (A : Adversary p β) (T s) : lawWith (wire H g key C C' Q) (A.serve (clerk C Q e) T) s =
      (lawWith (clerkHost H g key C C' Q e) A (T, s)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
  rw [honestRun, Honest.fixed_serve, Honest.around_eq, lawWith_serve, wireRun, fixed_played, onMessages, lawWith_seq, served, PMF.bind_map,
    ← PMF.map_id (PMF.bind _ _)]
  refine Joint.map _ _ ?_
  rw [coordinate, lawWith_seq]
  refine e1.bind ?_
  rintro ⟨k, s⟩ ⟨_, t⟩ ⟨rfl, f, kk, made, idle⟩
  cases k with
  | none => exact .pure ⟨and_congr (by rw [show Prod.snd s = t.2.2 from f.vault.symm]; rfl) f.twin.wide.symm, fun _ => ⟨rfl, f.twin.signed, f.vault⟩⟩
  | some k =>
    obtain rfl := f.twin.keyed k kk
    simp only [comp_apply]
    rw [lawWith_seq, lawWith_seq, served, PMF.bind_map]
    refine (e2 _ s t f kk made idle).bind ?_
    rintro ⟨sums, s⟩ ⟨_, t⟩ ⟨rfl, f, kk⟩
    simp only [comp_apply]
    rw [lawWith_map, served, PMF.map_comp, ← PMF.map_id (lawWith _ _ s)]
    refine Joint.map _ _ ?_
    change Joint _ (lawWith (idealHost H key C Q) (afterStock C v key.pub sums msg msg') s) _
    have a (r : Outcome × Book p × Vault p) (hr : r ∈ (lawWith (idealHost H key C Q) (afterStock C v key.pub sums msg msg') s).support) :
        Tame r.1.sums r.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame, ideal_attempts (after_late ..) s r hr]; rfl
    have b (r : Outcome × Tally R × Desk R × Vault p)
        (hr : r ∈ (lawWith (clerkHost H g key C C' Q fun a => (sums.getD a 0).1) (afterStock C v key.pub sums msg msg') t).support) :
        Tame r.1.sums r.2.2.2 ↔ Tame sums s.2 := by
      rw [lawWith_leaves (after_sums v key.pub sums msg msg') _ r hr, Tame,
        clerk_attempts (after_late ..) t r hr, f.vault]; rfl
    by_cases tame : Tame sums s.2
    · refine (late_joint (fun x hx => ?_) (after_late ..) (f.tied kk)).mono fun r r' i => i.elim (fun i =>
        ⟨and_congr (by simp only [id, comp_apply, i.1, i.2.vault]) i.2.twin.wide.symm, fun _ => ⟨i.1.symm, i.2.twin.signed, i.2.vault⟩⟩)
        fun i => ⟨iff_of_false (fun x => i.1 x.2) fun x => i.2 x.2, fun x => (i.1 x.2).elim⟩
      cases x <;> first | exact hx.elim | skip
      exacts [fun s t i _ => alike_plus _ _ _ s t i, fun s t i _ => alike_list hp hR hC hf _ _ s t i, fun s t i _ => alike_step hp hR hC hf _ _ _ _ s t i,
        alike_ask hp hR hC hf (fun a => (pan a).2.2.1) short tame _, fun s t i _ => alike_reclaim _ _ _ s t i]
    · exact .indep fun r hr r' hr' => ⟨iff_of_false (fun x => tame ((a r hr).1 x.1)) fun x => tame ((b r' hr').1 x.1), fun x => (tame ((a r hr).1 x.1)).elim⟩

end MoulinTables.Two.Wire.Witness
