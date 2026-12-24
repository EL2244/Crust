import GyreHelped.Links.Proof.Places.Room
import GyreHelped.Links.Proof.Lazy.Top
import GyreHelped.Engine.Proof.Lazy.Same
/-! # The counts of the solvers on fine tables -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

section General
variable {Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem calls_up {o : Q → Bool} {o' : Q ⊕ Z → Bool} (e : ∀ x, o' (.inl x) = o x) {c : Prog Q R α} {m : ℕ} (h : c.Calls o m) :
    (c.via fun x => call (R := Two R V) (.inl x)).Calls o' m := by
  simpa using Prog.Calls.via (k := 1) (o' := o') (g := fun x => call (R := Two R V) (.inl x))
    (fun x => by rw [one_mul, ← e]; exact Prog.Calls.call _) h
/-- A count passes back through calls whose replies are all attained. -/
theorem calls_back {g : (x : Q) → Prog Q' R' (R x)} {o : Q → Bool} {o' : Q' → Bool}
    (hg : ∀ x, ∃ (y : Q') (f : R' y → R x), g x = .ask y (fun v => .ret (f v)) ∧ Surjective f ∧ (o x → o' y))
    {c : Prog Q R α} {m : ℕ} (h : (c.via g).Calls o' m) : c.Calls o m := by
  induction c generalizing m with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    obtain ⟨y, f, e, hf, ho⟩ := hg x
    have le : (o x).toNat ≤ (o' y).toNat := by cases h₁ : o x <;> simp_all
    have h' : (Prog.ask y fun v => (k (f v)).via g).Calls o' m := by
      have : (Prog.ask x k).via g = .ask y fun v => (k (f v)).via g := by show (g x).bind _ = _; rw [e]; rfl
      rwa [this] at h
    refine ⟨le.trans h'.1, fun r => ?_⟩
    obtain ⟨v, rfl⟩ := hf r
    exact (ih _ (h'.2 v)).mono (by omega)
/-- Two classes of calls, with their own weights. -/
theorem serve_both {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {k₁ k₂ m₁ m₂ : ℕ}
    (hh : ∀ x s, (h x s).Calls o' (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) {c : Prog Q R α} (h₁ : c.Calls o₁ m₁) (h₂ : c.Calls o₂ m₂)
    (s : σ) : (c.serve h s).Calls o' (k₁ * m₁ + k₂ * m₂) := by
  simpa using Prog.Calls.serve_sum (o' := o') (univ : Finset Bool) (fun b => if b then o₁ else o₂) (fun b => if b then k₁ else k₂)
    (h := h) (fun x s => by simpa using hh x s) (p := c) (m := fun b => if b then m₁ else m₂) (fun b _ => by cases b <;> simpa) s
variable (st : Streams p V)
/-- A call on a fine table makes the call of the first family that it stands for, and no other. -/
theorem thin_outer (o : Q → Bool) (x : Q ⊕ Z) :
    (thin (RG := R) st x).Calls (Sum.elim o fun _ => false) (1 * (Sum.elim o (fun _ => false) x).toNat) := by
  rw [one_mul]
  rcases x with y | z
  · exact Prog.Calls.call _
  · simp only [thin]
    split
    · exact .call_zero rfl _
    · exact .map (calls_eachOf fun _ => ⟨le_rfl, fun _ => trivial⟩)
/-- It reads at most `(M + 8) 2^30` places, and only for a stream. -/
theorem thin_places {o' : Q ⊕ Fine st → Bool} (h₁ : ∀ y, o' (.inl y) = false) (h₂ : ∀ z, o' (.inr (.inl z)) = false) (x : Q ⊕ Z) :
    (thin (RG := R) st x).Calls o' ((p.M + 8) * 2 ^ 30 * (Sum.elim (fun _ => false) (fun z => (st z).isSome) x).toNat) := by
  rcases x with y | z
  · exact .call_zero (h₁ _) _
  · simp only [thin]
    split
    · exact .call_zero (h₂ _) _
    · rename_i e h
      have c := Engine.Lazy.card_places (n := p.len) (a := p.M + 8) (b := 2 ^ 30) (P := Engine.Lazy.Near p) fun x hx => ⟨Nat.lt_succ_of_le hx.1, hx.2⟩
      refine .map (.map (Prog.Calls.mono (Prog.Calls.each (a := 1) fun _ => ?_) ?_))
      · exact Prog.Calls.call_one _
      · simpa [h] using c
end General

/-- A count on the lifted adversary is a count on the adversary. -/
theorem calls_lift {𝒜 : Adversary p L κ} {o : Move p L κ → Bool} {keys} {m : ℕ} (h : (lift 𝒜 keys).Calls o m) :
    (𝒜 keys).Calls (Sum.elim (fun mv => o mv.1) fun _ => false) m := by
  refine calls_back (fun x => ?_) h
  rcases x with mv | x
  · exact ⟨mv.1, id, rfl, surjective_id, id⟩
  · exact ⟨.raw x.1.1, _, rfl, fun a => ⟨((ofRaw x.1.1).get x.1.2).symm fun _ => a, by simp⟩, nofun⟩

variable (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) {𝒜 : Adversary p L κ}
theorem served_calls {sees keys} {o : Move p L κ → Bool} {oc : Call p L κ → Bool} {k m : ℕ}
    (hA : (𝒜 keys).Calls (Sum.elim (fun mv => o mv.1) fun _ => false) m)
    (hh : ∀ mv s, whole mv = false → (answerWith sees cap.n H E sl mv s).Calls oc (k * (o mv).toNat)) :
    (served cap H E sl sees 𝒜 keys).Calls (Sum.elim oc fun _ => false) (k * m) := by
  refine Prog.Calls.serve (fun x s => ?_) hA _
  rcases x with mv | x
  · exact calls_up (fun _ => rfl) (hh mv.1 s mv.2)
  · exact .map (.call_zero rfl _)
theorem served_peeks {sees keys} {m : ℕ} (hA : (𝒜 keys).Calls Sum.isRight m) : (served cap H E sl sees 𝒜 keys).Calls Sum.isRight m := by
  rw [← one_mul m]
  refine Prog.Calls.serve (fun x s => ?_) hA _
  rcases x with mv | x
  · exact calls_up (fun _ => rfl) (Prog.Calls.none _ _)
  · exact .map (.call_one _)
theorem lazy_respond {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) {o : Engine.Move p L ⊕ Own p L κ → Bool} {m : ℕ}
    (x : Call p L κ) (u) (h : ∀ u, (Links.respond cap z x u).Calls o m) : (Lazy.respond cap z x u).Calls o m := by
  obtain ⟨u, l⟩ := u
  rcases x with x | (x | ⟨d, t⟩ | ⟨d, j, g⟩) | x
  · exact (h u).map
  · exact (h u).of_map.of_map.map
  all_goals exact (h u).map
theorem simulator_calls {o' : Move p L κ → Bool} {oc : Call p L κ → Bool} {o : Engine.Move p L → Bool} {k m : ℕ}
    (hA : ∀ keys, (𝒜 keys).Calls (Sum.elim (fun mv => o' mv.1) fun _ => false) m)
    (hh : ∀ mv s, (answerWith Role.Bad cap.n H E sl mv s).Calls oc (k * (o' mv).toNat))
    (hr : ∀ (z : Seeds p L κ cap.runs) x u, (Links.respond cap z x u).Calls (outer o) (1 * (oc x).toNat)) :
    (simulator cap H E sl 𝒜).Calls o (k * m) := by
  refine Prog.Calls.sample_bind fun z => calls_aside _ (.map ?_)
  rw [← one_mul (k * m)]
  refine Prog.Calls.serve (fun x u => ?_) (served_calls cap H E sl (hA _) fun mv s _ => hh mv s) _
  rcases x with x | x
  · exact (Prog.Calls.via (thin_outer ofOwn o) (lazy_respond cap z x u (hr z x))).mono (one_mul _).le
  · exact .map (.call_zero rfl _)

theorem starts_eq : starts (p := p) (L := L) (κ := κ) = Sum.elim (fun mv => isStart mv.1) fun _ => false := by
  funext x; rcases x with ⟨mv, _⟩ | _
  · cases mv <;> rfl
  · rfl
theorem thirds_eq : thirds (p := p) (L := L) (κ := κ) = Sum.elim (fun mv => isThird mv.1) fun _ => false := by
  funext x; rcases x with ⟨mv, _⟩ | _
  · cases mv <;> rfl
  · rfl
theorem started_of (h : Engine.Lazy.Started) : Started := fun p L sl κ cap H E 𝒜 g n b r hb hr pk => by
  rw [starts_eq] at hb
  rw [thirds_eq] at hr
  refine h p L sl H E _ g n b r ?_ ?_ pk
  · rw [← one_mul b]
    refine simulator_calls (o' := isStart) (oc := Lazy.anyStart) cap H E sl hb
      (fun mv s => ?_) fun z x u => calls_respond (oc := Lazy.anyStart) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [Lazy.anyStart, isStart]
    · cases mv <;> first | rfl | cases e
  · rw [← one_mul r]
    refine simulator_calls (o' := isThird) (oc := Lazy.anyKeygen) cap H E sl hr
      (fun mv s => ?_) fun z x u => calls_respond (oc := Lazy.anyKeygen) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [Lazy.anyKeygen, isThird]
    · cases mv <;> first | rfl | cases e
theorem bounded {Q Nn Qc QG Qb Rk : ℕ} (hc : Counted cap H E sl (lift 𝒜) Q Nn Qc QG Qb Rk) :
    Bounded (simulator cap H E sl 𝒜) Qc QG Qb Rk := by
  rw [← one_mul Qc, ← one_mul QG, ← one_mul Qb, ← one_mul Rk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine simulator_calls (oc := marksCoin) cap H E sl (fun k => calls_lift (hc k).2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksCoin) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · rintro x rfl; cases x <;> simp [marksCoin]
      all_goals intros; subst_vars; simp [marksCoin]
    · cases mv <;> first | rfl | cases e
  · refine simulator_calls (oc := marksLock) cap H E sl (fun k => calls_lift (hc k).2.2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksLock) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · rintro x rfl; cases x <;> simp [marksLock]
      all_goals intros; subst_vars; simp [marksLock]
    · cases mv <;> first | rfl | cases e
  · refine simulator_calls (oc := marksStart) cap H E sl (fun k => calls_lift (hc k).2.2.2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksStart) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [marksStart]
    · cases mv <;> first | rfl | cases e
  · refine simulator_calls (oc := marksKeygen) cap H E sl (fun k => calls_lift (hc k).2.2.2.2.2)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksKeygen) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun x _ => ?_
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      · intros; simp [marksKeygen]
      · rintro x r c t rfl; cases x <;> simp [marksKeygen]
      all_goals intros; subst_vars; simp [marksKeygen]
    · cases mv <;> first | rfl | cases e
    · cases x <;> exact le_rfl
theorem asks_of (e : Engine.Lazy.Asks) : Asks := by
  intro p L sl κ cap H E 𝒜 g n Q Nn Qc QG Qb Rk passes ok hl hc
  have b := bounded cap H E sl hc
  generalize simulator cap H E sl 𝒜 = S at b ⊢
  exact e p L sl H E S n Qc QG Qb Rk passes g ok hl b
theorem moves : Moves := fun _ _ sl _ cap H E _ _ hA =>
  simulator_calls cap H E sl (fun keys => calls_lift (hA keys)) (Lazy.qAnswer Role.Bad cap.n H E sl) fun z => Lazy.respond_moves cap z
theorem figures : Figures := by
  refine ⟨fun x hx => ?_, by norm_num, by norm_num⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [room]

/-- The play on links makes a call of the links or a peek only where the code does. -/
theorem ends_calls {φ keys} {o : (net p L).Ask κ ⊕ Peek p L κ → Bool} {oc : Call p L κ ⊕ Peek p L κ → Bool} {m : ℕ}
    (h₁ : ∀ x, o (.inl x) = oc (.inl (.inl x))) (h₂ : ∀ x, o (.inr x) = oc (.inr x))
    (hs : (served cap H E sl (fun _ => True) 𝒜 keys).Calls oc m) : (ends cap H E sl φ 𝒜 keys).Calls o m := by
  refine Prog.Calls.map (calls_aside _ ?_)
  rw [← one_mul m]
  refine Prog.Calls.via (fun x => ?_) hs
  rw [one_mul]
  rcases x with (x | x | x) | x
  · rw [← h₁]; exact Prog.Calls.call _
  · exact .call_zero rfl _
  · trivial
  · rw [← h₂]; exact Prog.Calls.call _
theorem respond_long {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) (x : Call p L κ) (u) :
    (Links.respond cap z x u).Calls (Sum.elim (fun _ => false) fun w => (ofOwn w).isSome) (1 * (longCall x).toNat) := by
  have mv (y : Engine.Move p L) (m) : (move y : Links.Outer p L κ _).Calls (Sum.elim (fun _ => false) fun w => (ofOwn w).isSome) m :=
    .call_zero rfl m
  rcases x with x | x | x
  · refine .map ?_
    exact (Prog.Calls.via (k := 1) (o' := Sum.elim (fun _ => false) fun w => (ofOwn w).isSome) (g := fun w => table (.inr w))
      (fun w => by rw [one_mul]; exact Prog.Calls.call _) (ideal_long z x u.1)).mono (one_mul _).le
  · refine .map ?_
    cases x with
    | hash x => exact .map (.call_zero rfl _)
    | coin d t =>
      refine .map ?_
      cases u.2.coin d t
      exacts [.call_zero rfl _, mv _ _]
    | lock d j g =>
      refine .map ?_
      cases u.2.lock d j g
      exacts [.call_zero rfl _, mv _ _]
  · refine .map ?_
    show Prog.Calls _ _ 0
    cases x <;> simp only [hear, done]
    all_goals repeat' first | exact trivial | exact mv _ _ | refine .map ?_ | split | (unfold Option.elim; split)
theorem real_marks {N : Net} {S : ℕ} {o : Kem.Ask κ (N.Pair S) (N.Link S) ⊕ N.Raw κ → Bool} {k : ℕ} (pub : N.Pair S → κ.EK) (x : N.Ask κ)
    (u) (h : ∀ own, (Net.real pub own x u).Calls o k) : (Lazy.real pub x u).Calls (Sum.elim o fun _ => false) k := by
  unfold Lazy.real
  refine calls_before ?_ fun own => calls_up (fun _ => rfl) (h _)
  cases Lazy.seedsOf x
  · trivial
  · exact .call_zero rfl _
theorem cells : Cells := fun p L sl κ cap H E 𝒜 k b r hk hb hr => by
  rw [starts_eq] at hb
  rw [thirds_eq] at hr
  have e : k + room p.M p.N b r = 1 * k + (p.M + 8) * 2 ^ 30 * ((p.M + p.N) * (16 * b + 17 * r)) := by unfold room; ring
  have long (sees keys) :
      (served cap H E sl sees 𝒜 keys).Calls (Sum.elim longCall fun _ => false) ((p.M + p.N) * (16 * b + 17 * r)) := by
    have := (Costs.serve (h := parties cap H E sl sees) (Φ := left) (o := Sum.elim longCall fun _ => false) (K := p.M + p.N)
      (k₁ := 16) (k₂ := 17) (fun x s => ?_) (hb keys) (hr keys) .empty).calls
    · rwa [show left (State.empty : State p L) = 0 from rfl, Nat.zero_add] at this
    rcases x with mv | x
    · exact (cAnswer sees cap.n H E sl mv.1 mv.2 s).up
    · exact .mapQuiet (.call_zero rfl _) fun _ => Nat.le_add_right _ _
  rw [e]
  refine ⟨fun φ pub => .map (serve_both (o₁ := Sum.isRight) (o₂ := Sum.elim longAsk fun _ => false) (fun x u => ?_)
    (ends_calls cap H E sl (fun _ => rfl) (fun _ => rfl) (served_peeks cap H E sl (hk _)))
    (ends_calls cap H E sl (fun _ => rfl) (fun _ => rfl) (long _ _)) _),
    fun z => .map (serve_both (fun x u => ?_) (served_peeks cap H E sl (hk _)) (long _ _) _)⟩
  · rcases x with x | x
    · have h := real_marks pub x u fun own => real_long pub own x u
      refine (Prog.Calls.via (k := (p.M + 8) * 2 ^ 30) (fun y => ?_) h).mono (by simp)
      rcases y with y | c
      · exact calls_up (fun _ => rfl) (thin_places ofRaw (fun _ => rfl) (fun _ => rfl) y)
      · exact .call_zero rfl _
    · exact .map (calls_up (fun _ => rfl) ((Prog.Calls.call_one _).mono (by simp)))
  · rcases x with x | x
    · exact (Prog.Calls.via (thin_places ofOwn (fun _ => rfl) fun _ => rfl)
        (lazy_respond cap z x u (respond_long cap z x))).mono (by simp)
    · exact .map ((Prog.Calls.call_one _).mono (by simp))

theorem answer_opens (mv : Move p L κ) (s) : (answerWith (fun _ => True) cap.n H E sl mv s).Calls (Sum.elim Net.Ask.opens fun _ => false)
    (1 * (match mv with | .second .. | .third .. => true | _ => false).toNat) := by
  cases mv
  case first => exact .map (.call_zero rfl _)
  case second => exact .map (.call_one _)
  case third => exact .ite (calls_after (.call_one _) fun _ => .ite (calls_before (.call_zero rfl _) fun _ =>
    calls_before (.call_zero rfl _) fun _ => trivial) trivial) trivial
  all_goals
    refine Prog.Calls.mono (Still.calls (still_plain H E sl _ _ _ ?_ ?_ s) fun x h => ?_) (Nat.zero_le _)
    · trivial
    · intro _ _ _ _ e; cases e
    rcases x with x | x
    · cases x <;> first | rfl | exact h.elim
    · rfl
theorem thinned_calls {S : ℕ} (o : Kem.Ask κ ((net p L).Pair S) ((net p L).Link S) → Bool) (b : Bool) (y) :
    (thinned (p := p) (L := L) (κ := κ) (S := S) y).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => b)
      (1 * (Sum.elim (Sum.elim o fun _ => false) (fun _ => b) y).toNat) := by
  rcases y with y | c
  · exact calls_up (fun _ => rfl) (thin_outer ofRaw o y)
  · rw [one_mul]; exact Prog.Calls.call _
theorem decapsulates : Decapsulates := fun p L sl κ cap H E 𝒜 φ a hA => by
  have o (keys) : (ends cap H E sl φ 𝒜 keys).Calls (Sum.elim Net.Ask.opens fun _ => false) a :=
    ends_calls cap H E sl (oc := Sum.elim (Sum.elim Net.Ask.opens fun _ => false) fun _ => false) (fun _ => rfl) (fun _ => rfl)
      (by simpa using served_calls cap H E sl (calls_lift (hA keys)) fun mv s _ => answer_opens cap H E sl mv s)
  refine ⟨fun m w => .sample_bind fun keys => .sample_bind fun links => .sample_bind fun u => ?_, fun pub => .map ?_⟩
  · have k (pub) : (onKem cap H E sl φ 𝒜 pub).Calls isOpen ((p.M + p.N) * a) := by
      refine calls_aside _ (calls_aside _ (.map (Prog.Calls.serve (fun x s => ?_) (o _) _)))
      rcases x with x | x
      · have := Prog.Calls.via (thinned_calls isOpen false) (real_marks pub x s fun own => real_opens pub own x s)
        rw [one_mul, show Fintype.card (net p L).P = p.M + p.N from Fintype.card_fin _] at this
        exact this
      · exact .map (calls_up (fun _ => rfl) (.call_zero rfl _))
    rw [← one_mul (_ * a)]
    refine Prog.Calls.via (fun x => ?_) (k _)
    cases x with
    | link => trivial
    | «open» k c =>
      simp only [Kem.spared]
      cases Kem.owner (net p L).host _ k c with
      | none =>
        simp only [Option.elim]
        split_ifs
        exacts [(Prog.Calls.call_one _).map, trivial]
      | some => trivial
  · rw [← one_mul a]
    refine Prog.Calls.serve (fun x s => ?_) (o _) _
    rcases x with x | x
    · refine (Prog.Calls.via (k := 1) (fun y => ?_) (Lazy.real_reads pub x s)).mono (one_mul _).le
      rcases y with y | c
      · exact calls_up (o := fun _ => false) (fun _ => rfl) (Prog.Calls.none _ _)
      · exact Prog.Calls.call_one _
    · exact .map (calls_up (o := fun _ => false) (fun _ => rfl) (Prog.Calls.none _ _))
end GyreHelped.Links.Places
