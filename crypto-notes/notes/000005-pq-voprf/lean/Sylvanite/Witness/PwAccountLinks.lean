import Sylvanite.Witness.PwAccountRenew
/-! Three more weakened web servers lose the swap game. Two accounts enrol, pass the check of a change and are hidden;
the renewal of the change shows something of the old record. -/
open ENNReal
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover
variable {M : Model Bytes H}

/-- The renewal of a change keeps the handle. -/
@[reducible] def sameHandle : Renews := ⟨fun shape w n => do
  ready
  (fun o => .send o.1 (.set o.2 n.secret (some n.old))) <$> party do
    let r := w.blank (← lift (Record.read.all n.old)).handle
    start shape w n.account (← input n.pw) r (← enrolment shape r.kref)⟩

/-- The renewal keeps the key of the old record. -/
@[reducible] def sameKey : Renews := ⟨fun shape w n => do
  let r ← party (lift (Record.read.all n.old))
  renew shape (((w.key :: w.older).lookup r.kref).elim w fun k => { w with key := (r.kref, k), older := [] }) n⟩

/-- Messages that set a password begin with the data key. -/
def tells {St} : Next St → Next St
  | .send m (.set p k old) => .send (k ++ m) (.set p k old)
  | x => x
def telling : Begin := fun w a => match a with
  | .enrol .. => tells <$> begin shape w a
  | a => begin shape w a
@[reducible] def tellingToo : Renews := ⟨fun shape w n => tells <$> renew shape w n⟩

def said (o : Option (Option (Out × List Unit) × Option ℕ)) : Bytes := ((o.bind (·.1)).map (whole ·.1)).getD []

noncomputable def links (look : Bytes → Bytes) : Plan M Bool :=
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [1]))) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [2]))) >>= fun _ =>
  go 0 0 0 2 (.named [0]) >>= fun _ => go 0 1 0 3 (.named [1]) >>= fun _ =>
  go 0 0 0 4 (.enrol pw) >>= fun o => go 0 0 0 5 (.answer 4 0 (.ok [])) >>= fun _ =>
  go 0 1 1 6 (.enrol pw) >>= fun _ => go 0 1 1 7 (.answer 6 0 (.ok [])) >>= fun _ =>
  go 0 0 0 8 (.change pw pw) >>= fun _ => go 0 0 0 9 (.answer 4 1 (.ok [])) >>= fun _ =>
  go 0 1 1 10 (.change pw pw) >>= fun _ => go 0 1 1 11 (.answer 6 1 (.ok [])) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.hide (all 12) [0, 1] (Equiv.swap 0 1)) >>= fun _ =>
  Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.step 0 (all 12) (both, desk, 12, .renew))) >>= fun o' =>
  pure (decide (look (said o') ≠ look (said o)))

variable (f : Bytes → Block) [N : Renews] (B : Begin) (Z : Resume)

/-- The adversary names the bit, except with probability at most `2 ^ -256`. -/
def Beats (A : Plan M Bool) : Prop := ∀ b, Mostly (1 / 2 ^ 256) (· = b) ((weak B Z).play (low (M := M) f) (swapped b A))

def Runs' {α} (ε : ℝ≥0∞) (b : Bool) (A : M.Adv (Swap Λ) Swap.Ans α) (s : Windows Λ) (t : T) (Φ : α → Prop) : Prop :=
  Mostly ε (Φ ·.1.1) (wrap (real f B Z) (wrap (Ind.hidden b) A s) t)

variable {f B Z} {α : Type} {b : Bool} {a : ℕ → Acct ℕ} {h : Shared ℕ} {c : Cnt Unit} {Φ : α → Prop} {ε ε' : ℝ≥0∞}

theorem Runs'.step {n m i} {k : _ → M.Adv (Swap Λ) Swap.Ans α} {Ψ : Out × Acct ℕ × Shared ℕ → Prop} (ad : leakage.admits m i ((a n).book.shows m))
    (run : ∀ c, Mostly ε (Ψ ·.1) ((stepWith shape B Z i (a n) h).sim (low (M := M) f) c))
    (next : ∀ o l c, Ψ o → Runs' f B Z ε' b (k (some (some (o.1, l), none))) (fun _ => none)
      (Function.update a n o.2.1, o.2.2, c) Φ) :
    Runs' f B Z (ε + ε') b (Model.call (RG := Swap.Ans) (.obs (.step (Λ := Λ) n m i)) >>= k) (fun _ => none) (a, h, c) Φ := by
  unfold Runs'
  rw [wrap_bind, wrap_call, wrap_bind]
  simp only [Ind.hidden, route, Option.elim]
  erw [wrap_map, wrap_call]
  simp only [real, Machine.real]
  erw [if_pos ad]
  erw [bind_map_left, bind_map_left, bind_map_left]
  refine (run _).bind fun o x => ?_
  dsimp only
  rw [if_neg (by simp)]
  exact next o.1 o.2.leaks o.2 x

theorem Runs'.sure {n m i} {k : _ → M.Adv (Swap Λ) Swap.Ans α} {Ψ : Out × Acct ℕ × Shared ℕ → Prop} (ad : leakage.admits m i ((a n).book.shows m))
    (run : Always (P f) Ψ (stepWith shape B Z i (a n) h))
    (next : ∀ o l c, Ψ o → Runs' f B Z ε b (k (some (some (o.1, l), none))) (fun _ => none)
      (Function.update a n o.2.1, o.2.2, c) Φ) :
    Runs' f B Z ε b (Model.call (RG := Swap.Ans) (.obs (.step (Λ := Λ) n m i)) >>= k) (fun _ => none) (a, h, c) Φ :=
  zero_add ε ▸ Runs'.step ad (fun c => .of_all (lowered f run c)) next

theorem Runs'.load {x s} {k : _ → M.Adv (Swap Λ) Swap.Ans α}
    (next : ∀ o c, Runs' f B Z ε b (k o) s (a, { h with keys := h.keys ++ [(x.2, 0)] }, c) Φ) :
    Runs' f B Z ε b (Model.call (RG := Swap.Ans) (.obs (.ask x)) >>= k) s (a, h, c) Φ := next _ _

omit N in
theorem Mostly.map {Q R β} {Ψ : β → Prop} {g : α → β} {c : Comp Q R α} (h : Mostly ε (fun a => Ψ (g a)) c) :
    Mostly ε Ψ (g <$> c) := add_zero ε ▸ h.bind fun _ e => .of_all (.pure _ e)

/-- The message shows `μ` of the key reference, handle and data key. -/
def Marked (f : Bytes → Block) (look : Bytes → Bytes) (μ : Bytes → Bytes → Bytes → Bytes) (n κ : Bytes) (T : Bytes → Prop)
    (m : Bytes) (j : Job ℕ) : Prop :=
  ∃ h k : Bytes, h.length = 32 ∧ k.length = 32 ∧ j = setting f n κ h k none ∧ look m = μ κ h k ∧ T (μ κ h k)

omit N in
theorem stored {x : Acct ℕ} {n n' κ h k : Bytes} (e : x.name = n) (e' : n' = n) (hk : κ.length < 256) (lk : k.length = 32)
    (r : x.record = none) : Always (P f) (fun r => r.1 = .ok (.done k) ∧ r.2.stored = true ∧ ∃ v : Bytes, v.length = 32 ∧
      r.2.records x.name = some (recOf κ h (env f n κ h k v))) ((resume (.ok []) (setting f n' κ h k none)).run (on x)) := by
  subst e e'
  exact (stores' hk lk r).mono fun _ ⟨v, a, b, c, e⟩ => ⟨b, c, v, a, e⟩

omit N in
theorem passed {x : Acct ℕ} {n n' κ h k v w : Bytes} (e : x.name = n) (e' : n' = n) (lk : k.length = 32) (lv : v.length = 32)
    (r : x.record = some w) : Always (P f) (·.1 = .ok (.passed ⟨n, [], none, none, k, w⟩))
      ((resume (.ok []) (.check (waits f n' κ h (env f n κ h k v)) (some w) (some []) false)).run (on x)) := by
  subst e e'
  exact passes lk lv r

theorem beats {look μ} (hB : ∀ w x y z, B (K := ℕ) (St := ℕ) (SK := ℕ) w (.change x y z) = begin shape w (.change x y z))
    (e₀ : ∀ d (x : Acct ℕ), x.name = [0] → x.record = none → Always (P f) (Says (Marked f look μ x.name [1] fun _ => True))
      ((B (web d [1]) (.enrol x.name [])).run (on x)))
    (e₁ : ∀ d (x : Acct ℕ) h k, x.name = [1] → x.record = none → Rare f (μ [1] h k)
      (Says (Marked f look μ x.name [2] (· ≠ μ [1] h k))) ((B (web d [2]) (.enrol x.name [])).run (on x)))
    (hN : ∀ d (x : Acct ℕ) n, ∀ κ ∈ [[1], [2]], ∀ h k e : Bytes, h.length = 32 → k.length = 32 → e.length = num(64 + digestBytes) →
      Always (P f) (Says fun m _ => look m = μ κ h k) ((N.run shape (web₂ d) ⟨n, [], none, none, k, recOf κ h e⟩).run (on x))) :
    Beats (M := M) f B plain (links look) := fun b => by
  refine .map ?_
  erw [swapped, wrap_map]
  refine .map (show Runs' f B plain _ b (links look) _ (fun _ => {}, {}, _) (· = b) from ?_)
  refine .load fun _ _ => .load fun _ _ => ?_
  have z {x : Acct ℕ} {c k e} (h : (all 0).admits (x.book.shows (all 0)) e) :
    leakage.admits (all 0) (c, desk, k, e) (x.book.shows (all 0)) := ⟨Nat.zero_le _, h⟩
  refine .sure (z rfl) (named_at 4 (by simp) (by decide)) ?_
  rintro ⟨_, x, _⟩ _ _ ⟨i, d, l, rfl⟩
  refine .sure (z rfl) (named_at 6 (by simp) (by decide)) ?_
  rintro ⟨_, y, _⟩ _ _ ⟨j, _, rfl, rfl⟩
  refine .sure (z ⟨trivial, .inl rfl⟩) (enrol_at (k := 0) (W := fun Φ => Always (P f) Φ) l (by simp) Always.bind i
    (e₀ d x i.name i.record)) ?_
  rintro ⟨o, x₁, _⟩ _ _ ⟨_, ⟨h₀, k₀, lh₀, lk₀, rfl, m₀, -⟩, i₁, rfl⟩
  refine .sure (z (Nat.zero_le _)) (store_at (k := 0) (x := x₁) (key := k₀) (V := fun r => ∃ v : Bytes, v.length = 32 ∧
    r = some (recOf [1] h₀ (env f [0] [1] h₀ k₀ v))) l (by simp) i₁ (stored i₁.name i.name (by decide) lk₀ i₁.record)) ?_
  rintro ⟨_, x₂, _⟩ _ _ ⟨_, ⟨v₀, lv₀, rfl⟩, i₂, rfl⟩
  have rare := enrol_at (k := 1) (Z := plain) (x := y) (W := fun Φ => Rare f (μ [1] h₀ k₀) Φ) l (by simp) Rare.bind j
    (e₁ d y h₀ k₀ j.name j.record)
  refine add_zero (1 / 2 ^ 256 : ℝ≥0∞) ▸ Runs'.step (Ψ := fun o => ∃ u, Marked f look μ y.name [2] (· ≠ μ [1] h₀ k₀) (whole o.1) u ∧
    At o.2.1 [1] (era₂ 3 6) none none 6 [some (u, pw, .seen, 0)] ∧ o.2.2 = sh d 7) (z ⟨trivial, .inl rfl⟩)
    (fun c => rare.lowered c) ?_
  rintro ⟨_, y₁, _⟩ _ _ ⟨_, ⟨h₁, k₁, lh₁, lk₁, rfl, -, ne⟩, j₁, rfl⟩
  refine Mostly.of_all (show Goes f B plain b _ _ _ (· = b) from ?_)
  refine .step rfl (z (Nat.zero_le _)) (store_at (k := 1) (x := y₁) (key := k₁) (V := fun r => ∃ v : Bytes, v.length = 32 ∧
    r = some (recOf [2] h₁ (env f [1] [2] h₁ k₁ v))) l (by simp) j₁ (stored j₁.name j.name (by decide) lk₁ j₁.record)) ?_
  rintro ⟨_, y₂, _⟩ _ _ ⟨_, ⟨v₁, lv₁, rfl⟩, j₂, rfl⟩
  have le₀ : (env f [0] [1] h₀ k₀ v₀).length = num(64 + digestBytes) := length_env lk₀ lv₀
  have le₁ : (env f [1] [2] h₁ k₁ v₁).length = num(64 + digestBytes) := length_env lk₁ lv₁
  refine .step rfl (z ⟨trivial, trivial, .inl rfl⟩) (change_at (k := 0) (x := x₂) l (by simp) i₂
    (hB .. ▸ changes (by rw [i₂.name]; decide) (by decide) lh₀ le₀ i₂.record)) ?_
  rintro ⟨_, x₃, _⟩ _ _ ⟨i₃, rfl⟩
  refine .step rfl (z (Nat.zero_le _)) (pass_at (k := 0) (x := x₃) l (by simp) rfl i₃ (passed i₃.name i₂.name lk₀ lv₀ i₃.record)) ?_
  rintro ⟨_, x₄, _⟩ _ _ ⟨i₄, rfl⟩
  refine .step rfl (z ⟨trivial, trivial, .inl rfl⟩) (change_at (k := 1) (x := y₂) l (by simp) j₂
    (hB .. ▸ changes (by rw [j₂.name]; decide) (by decide) lh₁ le₁ j₂.record)) ?_
  rintro ⟨_, y₃, _⟩ _ _ ⟨j₃, rfl⟩
  refine .step rfl (z (Nat.zero_le _)) (pass_at (k := 1) (x := y₃) l (by simp) rfl j₃ (passed j₃.name j₂.name lk₁ lv₁ j₃.record)) ?_
  rintro ⟨_, y₄, _⟩ _ _ ⟨j₄, rfl⟩
  refine .hide ?_ ?_
  · show x₄.book.shows _ = y₄.book.shows _
    rw [i₄.book, j₄.book]
    rfl
  cases b
  · refine .step (n' := 0) (by simp [route]) ⟨le_rfl, .inr (by show (x₄.book.shows _).notes.era ≠ _; rw [i₄.book]; exact nofun),
      by show (x₄.book.shows _).notes.moves = true → _; rw [i₄.book]; exact nofun⟩
      (renew_at (x := x₄) l i₄ (hN d x₄ _ _ (by simp) _ _ _ lh₀ lk₀ le₀)) ?_
    exact fun _ _ _ ⟨_, e⟩ => .pure _ (decide_eq_false fun x => x (e.trans m₀.symm))
  · refine .step (n' := 1) (by simp [route]) ⟨le_rfl, .inr (by show (y₄.book.shows _).notes.era ≠ _; rw [j₄.book]; exact nofun),
      by show (y₄.book.shows _).notes.moves = true → _; rw [j₄.book]; exact nofun⟩
      (renew_at (x := y₄) l j₄ (hN d y₄ _ _ (by simp) _ _ _ lh₁ lk₁ le₁)) ?_
    exact fun _ _ _ ⟨_, e⟩ => .pure _ (decide_eq_true fun x => ne (e.symm.trans (x.trans m₀)))

omit N

def Drawn (f : Bytes → Block) (n κ : Bytes) (T : Bytes → Bytes → Prop) (o : Except Err (Bytes × Waiting ℕ × Bytes)) : Prop :=
  ∃ a, o = .ok a ∧ ∃ h k : Bytes, h.length = 32 ∧ k.length = 32 ∧ T h k ∧
    a = (msgOf κ h [], waits f n κ h (List.replicate num(64 + digestBytes) 0), k)

variable {d n κ u : Bytes} (hk : κ.length < 256) {T : Bytes → Bytes → Prop}
include hk

theorem rest {h k : Bytes} (lh : h.length = 32) (lk : k.length = 32) (t : T h k) : Always (P f) (Drawn f n κ T) (do
      let r := (web d κ).blank h
      let c ← enrolment shape r.kref
      let (m, p) ← start shape (web d κ) n (← input []) r c
      pure (m, p, k) : Party ℕ ℕ ℕ _).run :=
  (enrol_rest n k hk lh).mono fun _ e => ⟨h, k, lh, lk, t, e⟩

theorem drawn : Always (P f) (Drawn f n κ fun _ _ => True) (enrol shape (web d κ) n [] none).run :=
  .query _ _ fun _ lk => .query _ _ fun _ lh => rest hk lh lk trivial
theorem drawn_key : Rare f u (Drawn f n κ fun _ k => k ≠ u) (enrol shape (web d κ) n [] none).run :=
  .now fun _ lk x => .query _ _ fun _ lh => rest hk lh lk x
theorem drawn_handle : Rare f u (Drawn f n κ fun h _ => h ≠ u) (enrol shape (web d κ) n [] none).run :=
  .skip fun _ lk => .now fun _ lh x => rest hk lh lk x
theorem kept {k : Bytes} (lk : k.length = 32) :
    Always (P f) (Drawn f n κ fun _ k' => k' = k) (enrol shape (web d κ) n [] (some k)).run :=
  .query _ _ fun _ lh => rest hk lh lk rfl

omit hk
/-- A first record, for `Always` and for `Rare`. -/
theorem first_set {W : ∀ {α}, (α → Prop) → Hon ℕ ℕ ℕ α → Prop}
    (bind : ∀ {α β Φ} {Ψ : β → Prop} {c : Hon ℕ ℕ ℕ α} {k}, W Φ c → (∀ a, Φ a → Always (P f) Ψ (k a)) → W Ψ (c >>= k))
    (calm : ∀ {α} {Φ : α → Prop} {p}, W Φ p → W (fun o => ∃ a, o = (some a, []) ∧ Φ a) (faulty p []))
    {x : Acct ℕ} (l : x.name.length = 1) (e : x.record = none) (run : W (Drawn f x.name κ T) (enrol shape (web d κ) x.name [] none).run) :
    W (Says fun m j => ∃ h k : Bytes, h.length = 32 ∧ k.length = 32 ∧ T h k ∧ m = msgOf κ h [] ∧ j = setting f x.name κ h k none)
      ((begin shape (web d κ) (.enrol x.name [])).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ x.name.length := by omega
  simp only [begin, List.any, this]
  change W _ ((if ((on x).records x.name).isSome then _ else _ : Act ℕ ℕ ℕ _).run
    { on x with ledger := [some 0, some 0], written := [0] })
  rw [looked e]
  refine bind (bind (Ψ := fun o => ∃ a, o.1 = .ok a ∧ Drawn f x.name κ T (.ok a)) (calm run) ?_) ?_
  · rintro _ ⟨_, rfl, a, rfl, y⟩
    exact .pure _ ⟨a, rfl, a, rfl, y⟩
  · rintro ⟨_, _⟩ ⟨a, rfl, _, ⟨⟩, h, k, lh, lk, t, rfl⟩
    exact .pure _ ⟨_, _, rfl, h, k, lh, lk, t, rfl, rfl⟩

theorem front {y r : Bytes} (l : y.length = 32) : (y ++ r).take 32 = y := List.take_left' l
theorem front_msg {h : Bytes} (l : h.length = 32) : (msgOf κ h []).take 32 = h := by
  rw [msgOf, List.append_assoc, front l]
theorem back_msg {h : Bytes} (l : h.length = 32) : (msgOf κ h []).drop 32 = msgOf κ [] [] := by
  rw [msgOf, List.append_assoc, List.drop_left' l]; rfl
theorem Rare.mono {α} {Φ Ψ : α → Prop} {p} (h : Rare f u Φ p) (e : ∀ a, Φ a → Ψ a) : Rare f u Ψ p :=
  bind_pure p ▸ h.bind fun a x => .pure _ (e a x)
theorem Rare.any {α} {Φ : α → Prop} {k} (h : Always (P f) Φ (.query (.rand 32) k)) : Rare f u Φ (.query (.rand 32) k) := by
  cases h with | query _ _ h => exact .now fun r l _ => h r l

/-- **The renewal of a change keeps the handle.** -/
theorem handle_loses : Beats (M := M) (N := sameHandle) f shipped plain (links (·.take 32)) := by
  refine beats (N := sameHandle) (μ := fun _ h _ => h) (fun _ _ _ _ => rfl) (fun d x n e => ?_) (fun d x h k n e => ?_)
    fun d x n κ hκ h k e lh lk le => ?_
  · exact (first_set (W := fun Φ => Always (P f) Φ) Always.bind (calm f) (congrArg _ n) e (drawn (by decide))).mono
      fun _ ⟨_, _, a, h, k, lh, lk, t, b, c⟩ => ⟨_, _, a, h, k, lh, lk, c, b ▸ front_msg lh, t⟩
  · exact (first_set (W := fun Φ => Rare f h Φ) Rare.bind Rare.calm (congrArg _ n) e (drawn_handle (by decide))).mono
      fun _ ⟨_, _, a, h, k, lh, lk, t, b, c⟩ => ⟨_, _, a, h, k, lh, lk, c, b ▸ front_msg lh, t⟩
  · have hk : κ.length < 256 := by simp at hκ; rcases hκ with rfl | rfl <;> decide
    refine (sends (R := fun m _ => m = h) (e := { on x with ledger := [some 0, some 0], written := [0] })
      (Φ := fun o => o.1.take 32 = h) ?_ rfl fun _ y => ⟨_, _, rfl, y⟩).mono fun _ y => y
    refine .step (.lift (read_rec hk lh le)) (.step ((base f).hash ..) (.step (a := 1) (.step (.need rfl) (.pure rfl)) ?_))
    refine .step (.need (a := 0) rfl) (.step (.lift (tag_of lh)) (.step (.lift (a := [1, 1]) rfl) ?_))
    simp only [List.replicate, List.mapM_cons, List.mapM_nil]
    refine .step (a := [(put32 [], 0, 0)]) (.step (a := (put32 [], 0, 0)) ?_ (.step (.pure rfl) (.pure rfl)))
      (.pure (by rw [List.append_assoc]; exact front lh))
    refine .step (.need rfl) ((Ok.call _).bind fun r x => ?_)
    cases (x : r = _)
    exact .step (.need rfl) (.pure rfl)

theorem set_kept {k : Bytes} {w e} (hk : κ.length < 256) (lk : k.length = 32) (he : e.faults = []) : Always (P f)
    (Says fun m j => ∃ h : Bytes, h.length = 32 ∧ m = msgOf κ h [] ∧ ∃ p, j = .set p k w)
    ((set shape (web d κ) n [] (some k) w).run e) := by
  refine (party_ok f (kept hk lk) he).bind ?_
  rintro _ ⟨_, rfl, h, _, lh, -, rfl, rfl⟩
  exact .pure _ ⟨_, _, rfl, h, lh, rfl, _, rfl⟩

/-- **A mark in the record**: the renewal keeps the key under which the service let the account enrol. -/
theorem mark_loses : Beats (M := M) (N := sameKey) f shipped plain (links (·.drop 32)) := by
  refine beats (N := sameKey) (μ := fun κ _ _ => msgOf κ [] []) (fun _ _ _ _ => rfl) (fun d x n e => ?_) (fun d x h k n e => ?_)
    fun d x n κ hκ h k e lh lk le => ?_
  · exact (first_set (W := fun Φ => Always (P f) Φ) Always.bind (calm f) (congrArg _ n) e (drawn (by decide))).mono
      fun _ ⟨_, _, a, h, k, lh, lk, t, b, c⟩ => ⟨_, _, a, h, k, lh, lk, c, b ▸ back_msg lh, t⟩
  · exact (first_set (W := fun Φ => Rare f _ Φ) Rare.bind Rare.calm (congrArg _ n) e (.any (drawn (by decide)))).mono
      fun _ ⟨_, _, a, h, k, lh, lk, _, b, c⟩ => ⟨_, _, a, h, k, lh, lk, c, b ▸ back_msg lh, show msgOf [2] [] [] ≠ msgOf [1] [] [] by decide⟩
  · have hk : κ.length < 256 := by simp at hκ; rcases hκ with rfl | rfl <;> decide
    dsimp only [Renews.run]
    rw [read_rec hk lh le]
    have := (set_kept (f := f) (d := d) (n := n) (w := some (recOf κ h e))
      (e := { on x with ledger := [some 0, some 0], written := [0] }) hk lk rfl).mono
      (Ψ := Says fun m _ => m.drop 32 = msgOf κ [] []) fun _ ⟨_, _, a, h, lh, b, _⟩ => ⟨_, _, a, b ▸ back_msg lh⟩
    simp at hκ; rcases hκ with rfl | rfl <;> exact this

theorem told {p : Act ℕ ℕ ℕ (Next ℕ)} {e} {W : ∀ {α}, (α → Prop) → Hon ℕ ℕ ℕ α → Prop}
    (bind : ∀ {α β Φ} {Ψ : β → Prop} {c : Hon ℕ ℕ ℕ α} {k}, W Φ c → (∀ a, Φ a → Always (P f) Ψ (k a)) → W Ψ (c >>= k))
    {R R'} (h : W (Says R) (p.run e)) (r : ∀ m j, R m j → ∃ q k w, j = .set q k w ∧ R' (k ++ m) j) :
    W (Says R') ((tells <$> p : Act ℕ ℕ ℕ _).run e) := by
  refine bind h ?_
  rintro ⟨_, _⟩ ⟨m, j, ⟨⟩, x⟩
  obtain ⟨q, k, w, rfl, y⟩ := r m j x
  exact .pure _ ⟨_, _, rfl, y⟩

/-- **The data key in a message.** -/
theorem key_loses : Beats (M := M) (N := tellingToo) f telling plain (links (·.take 32)) := by
  refine beats (N := tellingToo) (μ := fun _ _ k => k) (fun _ _ _ _ => rfl) (fun d x n e => ?_) (fun d x h k n e => ?_)
    fun d x n κ hκ h k e lh lk le => ?_
  · exact told (W := fun Φ => Always (P f) Φ) Always.bind
      (first_set (W := fun Φ => Always (P f) Φ) Always.bind (calm f) (congrArg _ n) e (drawn (by decide)))
      fun _ _ ⟨h, k, lh, lk, t, _, c⟩ => ⟨_, k, _, c, h, k, lh, lk, c, front lk, t⟩
  · exact told (W := fun Φ => Rare f k Φ) Rare.bind
      (first_set (W := fun Φ => Rare f k Φ) Rare.bind Rare.calm (congrArg _ n) e (drawn_key (by decide)))
      fun _ _ ⟨h, k, lh, lk, t, _, c⟩ => ⟨_, k, _, c, h, k, lh, lk, c, front lk, t⟩
  · exact told (W := fun Φ => Always (P f) Φ) Always.bind (p := renew shape (web₂ d) _)
      (set_kept (d := d) (κ := [1]) (e := { on x with ledger := [some 0, some 0], written := [0] }) (by decide) lk rfl)
      fun _ _ ⟨_, _, _, q, c⟩ => ⟨q, k, _, c, front lk⟩

end Sylvanite.Pw.Account.Wit
