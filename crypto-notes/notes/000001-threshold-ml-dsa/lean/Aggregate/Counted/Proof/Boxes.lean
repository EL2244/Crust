import Cost.Proof.Gyre.Signer
import Cost.Proof.Control.Size
import Cost.Proof.ShapeVec
import Cost.Proof.ShapeFold
import Cost.Proof.Each
/-! # Rules for lent routines, branches on a tag and growing tables -/
noncomputable section
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {E : Library} {J : Port Q R} {v : Val} {c t e : Code} {a b j k m n φ : ℕ}

/-- Calls and replies go by their codes, calls have at most s bits, and each is charged f. -/
def byCodes (R : Q → Type) [Data Q] [∀ x, Data (R x)] (s f : ℕ) : Port Q R :=
  ⟨fun x u => u = .inl (code x) ∧ (code x).size ≤ s, fun _ r w => w = code r, fun _ => f⟩
theorem sim_coded [Data Q] [∀ x, Data (R x)] [i : ∀ x, Inj (R x)] [Data β] {s f : ℕ} : ∀ (p : Prog Q R β) (n : ℕ),
    p.Calls (fun _ => true) n → p.Calls (fun x => s < (code x).size) 0 → Sim δ (byCodes R s f) (fun a (y : Val) g => y = code a ∧ g ≤ n * f) p
      ((coded p).via fun x => call (R := fun _ : Val ⊕ ℕ × Val => Val) (Sum.inl x))
  | .ret _, _, _, _ => .ret ⟨rfl, Nat.zero_le _⟩
  | .draw l k, n, h, h' => Sim.same l fun x _ => sim_coded (k x) n (h x) (h' x)
  | .ask x k, n, h, h' => Sim.ask (J := byCodes R s f) (x := x) ⟨rfl, by simpa using h'.1⟩ fun r w hr => by
      obtain rfl : w = code r := hr
      have hc : Codes (R x) (code r) := ⟨r, rfl⟩
      change Sim _ _ _ _ (Prog.via _ (dite _ _ _))
      rw [dif_pos hc, (i x).out hc.choose_spec]
      refine (sim_coded (k r) _ (h.2 r) (by simpa using h'.2 r)).mono fun a y g u => ⟨u.1, ?_⟩
      have h1 : 1 ≤ n := h.1
      have h2 : g ≤ (n - 1) * f := u.2
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      change g + f ≤ _
      rw [Nat.add_one_mul]; simpa using h2
theorem calls_none {o : Q → Bool} (h : ∀ x, o x = false) : ∀ p : Prog Q R α, p.Calls o 0
  | .ret _ => trivial | .draw _ k => fun x => calls_none h (k x)
  | .ask x k => ⟨by simp [h x], fun r => by simpa using calls_none h (k r)⟩
theorem sim_closed [Data Empty] [Data β] : ∀ p : Prog Empty (fun _ => Unit) β,
    Sim δ J (fun a (y : Val) g => y = code a ∧ g = 0) (p.via (·.elim))
      ((coded p).via fun x => call (R := fun _ : Val ⊕ ℕ × Val => Val) (Sum.inl x))
  | .ret _ => .ret ⟨rfl, rfl⟩
  | .draw l k => Sim.same l fun x _ => sim_closed (k x)
  | .ask x _ => x.elim
theorem leaves_via {P : β → Prop} : ∀ {p : Prog Empty (fun _ => Unit) β}, Leaves P p → Leaves P (p.via (R' := R) (·.elim))
  | .ret _, h => h | .draw _ _, h => fun x => leaves_via (h x) | .ask x _, _ => x.elim
theorem boxed_code {Q' : Type} {R' : Q' → Type} [Data α] [i : Inj α] [Data β] [Data Q'] [∀ x, Data (R' x)] (f : α → Prog Q' R' β) (x : α) :
    boxed f (code x) = coded (f x) := by
  have hc : Codes α (code x) := ⟨x, rfl⟩
  rw [boxed, dif_pos hc, i.out hc.choose_spec]
/-- A lent routine that makes no call. -/
theorem ex_closed [Data Empty] [Data α] [Data β] {x : α} {p : Prog Empty (fun _ => Unit) β} (h : Ev E v x (sized a) c m)
    (hb : E.box j (code x) = coded p) (hf : (code x).size ≤ a → E.fee j (code x) ≤ φ) (hl : Leaves (fun y => (code y).size ≤ b) p) :
    Ex E δ J v (p.via (·.elim)) (sized b) (.comp (.box j) c) (m + φ + 2) := ⟨by
  obtain ⟨w, i, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  rw [run, h1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.via _ (E.box j _)) _) _)
  rw [hb]
  refine (((sim_closed p).leaves (leaves_via hl)).right' _).right _ ?_
  rintro y _ g ⟨w, ⟨⟨rfl, rfl⟩, u⟩, rfl⟩
  exact ⟨⟨rfl, u⟩, by have := hf h2; simp only; omega⟩⟩
/-- A lent function. -/
theorem ev_box {x : α} {y : β} {r : Rep α} {r' : Rep β} (h : Ev E v x r c m)
    (hb : ∀ w, r x w → ∃ u, E.box j w = pure u ∧ r' y u ∧ E.fee j w ≤ φ) : Ev E v y r' (.comp (.box j) c) (m + (φ + 1) + 1) :=
  h.comp fun w hw => let ⟨u, h1, h2, h3⟩ := hb w hw; ⟨u, E.fee j w + 1, by rw [run, h1]; rfl, h2, by omega⟩
variable {p : Prog Q R β} {r : Rep β}
theorem ex_zero (h : run E c v = pure (num 0, k)) (h' : Ex E δ J v p r e n) : Ex E δ J v p r (.ite c t e) (n + k + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
  rw [if_pos rfl]
  exact h'.out.right _ fun a y g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem ex_one (h : run E c v = pure (num 1, k)) (h' : Ex E δ J v p r t n) : Ex E δ J v p r (.ite c t e) (n + k + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
  rw [if_neg (by simp)]
  exact h'.out.right _ fun a y g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
section
variable {γ : Type} {r₁ : Rep α} {r₂ : Rep γ} {c' c'' : Code} {n' n'' m' m'' : ℕ}
theorem ex_le (h : Ex E δ J v p r c n) (e : n ≤ n') : Ex E δ J v p r c n' := h.mono (fun _ _ => id) e
theorem ev_wide [Data α] {x : α} (h : Ev E v x (sized a) c m) (e : a ≤ b) : Ev E v x (sized b) c m := h.as fun _ => sized_le e
theorem ex_map {f : β → γ} (h : Ex E δ J v p r c n) (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r₂ c' n') :
    Ex E δ J v (f <$> p) r₂ (.comp c' (.pair .id c)) (n + n' + 3) := Ex.map (s := fun _ => r₂) (e := ⟨rfl⟩)
theorem ex_elim {o : Option α} {k : α → Prog Q R β} (h : Ev E v o (maybe r₁) c n) (h' : Ex E δ J v p r c' n')
    (h'' : ∀ z : Held r₁, Ex E δ J (pair v z.w) (k z.a) r c'' n'') : Ex E δ J v (o.elim p k) r (orElse c c'' c') (n + max n' n'' + 11) :=
  Ex.elim (f := fun _ => r) (e := ⟨rfl⟩) (j := ⟨fun _ _ => id, fun _ _ => id⟩)
theorem ex_ite {P : Prop} {_ : Decidable P} {p' : Prog Q R β} (h : Ev E v P (sized b) c n) (h' : Ex E δ J v p r c' n')
    (h'' : Ex E δ J v p' r c'' n'') : Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.ite (j := ⟨fun _ _ => id, fun _ _ => id⟩)
theorem ex_branch {P : Prop} {_ : Decidable P} {p' : Prog Q R β} (h : Ev E v P (sized b) c n) (h' : Ex E δ J v p r c' n')
    (h'' : Ex E δ J v p' r c'' n'') : Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + (if P then n' else n'') + 1) :=
  ⟨Sim.test h (fun m hm e => by rw [if_pos e, if_pos e]; exact h'.out.mono fun a y g u => ⟨u.1, by have := u.2; simp only; omega⟩)
    fun m hm e => by rw [if_neg e, if_neg e]; exact h''.out.mono fun a y g u => ⟨u.1, by have := u.2; simp only; omega⟩⟩
theorem ev_ite {P : Prop} {d : Decidable P} {x y : α} (h : Ev E v P (sized b) c m) (h' : Ev E v x r₁ c' m') (h'' : Ev E v y r₁ c'' m'') :
    Ev E v (if P then x else y) r₁ (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ u => test_zero u) (fun e => by rw [if_pos e]; exact h') fun e => by rw [if_neg e]; exact h''
theorem ev_both {x : α} {y : γ} (h : Ev E v x r₁ c m) (h' : Ev E v y r₂ c' m') :
    Ev E v (x, y) (both r₁ r₂) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, h1, h2⟩ => e ▸ ⟨h1, h2⟩
theorem ev_left {x : α × γ} (h : Ev E v x (both r₁ r₂) c m) : Ev E v x.1 r₁ (.comp .fst c) (m + 1 + 1) := inferInstance
theorem ev_right {x : α × γ} (h : Ev E v x (both r₁ r₂) c m) : Ev E v x.2 r₂ (.comp .snd c) (m + 1 + 1) := inferInstance
theorem ev_coded [Data α] [Data γ] {x : α} {y : γ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x, y) (sized (a + b + 1)) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, h1, h2⟩ => by
  obtain ⟨rfl, h1⟩ := h1; obtain ⟨rfl, h2⟩ := h2; subst e
  exact ⟨rfl, Nat.succ_le_succ (Nat.add_le_add h1 h2)⟩
theorem ev_get [Data α] {f : α → γ} {x : α} (h : Ev E v f (table r₂) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r₂ (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1 ▸ hu x, Nat.mul_le_mul_left 2 hu'.2⟩
theorem ev_put [Data α] [Inj α] [DecidableEq α] {f : α → γ} {x : α} {y : γ} (h : Ev E v f (table r₂) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y r₂ c'' m'') : Ev E v (Function.update f x y) (table r₂) (ap .put c (.pair c' c''))
      (m + (m' + m'' + 1) + 1 + 2 * b + 1) := by
  refine h.op .put (h'.two h'') ?_
  rintro t _ ht ⟨_, w, rfl, ⟨rfl, hx⟩, hy⟩
  refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 hx⟩
  change r₂ _ ((t.put (code x).path w).get _)
  rw [get_put]
  by_cases e : z = x
  · subst e; rw [if_pos rfl, Function.update_self]; exact hy
  · rw [if_neg fun h => e (Inj.out h), Function.update_of_ne e]; exact ht z
theorem ev_eq [Data α] [Inj α] {x y : α} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x = y) (sized 2) (ap .eq c c') (m + m' + 1 + (a + b) + 1) := inferInstance
theorem ev_not {P : Prop} (h : Ev E v P (sized a) c m) : Ev E v (¬ P) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) := inferInstance
theorem ev_and {P P' : Prop} (h : Ev E v P (sized a) c m) (h' : Ev E v P' (sized b) c' m') :
    Ev E v (P ∧ P') (sized 2) (.ite c c' (.num 0)) (m + max m' 1 + 1) := inferInstance
theorem ev_or {P P' : Prop} (h : Ev E v P (sized a) c m) (h' : Ev E v P' (sized b) c' m') :
    Ev E v (P ∨ P') (sized 2) (.ite c (.num 1) c') (m + max 2 m' + 1) := inferInstance
end
theorem sim_then {P : α → Val × ℕ → ℕ → Prop} {T : β → Val × ℕ → ℕ → Prop} {q : Prog Q R α} {f : α → β} {c' : Code}
    (h : Sim δ J P q (run E c v))
    (h' : ∀ x y g, P x y g → ∃ w m, run E c' (pair v y.1) = pure (w, m) ∧ T (f x) (w, 1 + y.2 + 1 + m + 1) g) :
    Sim δ J T (f <$> q) (run E (.comp c' (.pair .id c)) v) := by
  change Sim _ _ _ (q.bind _) (Prog.bind (Prog.bind (run E c v) _) _)
  rw [Law.bind_assoc]
  refine h.bind fun x y g u => ?_
  obtain ⟨w, m, h1, h2⟩ := h' x y g u
  change Sim _ _ _ (.ret _) (Prog.bind (run E c' (pair v y.1)) _)
  rw [h1]
  exact .ret h2
theorem sim_after {P : α → Val × ℕ → ℕ → Prop} {q : Prog Q R α} {c' : Code} {u : Val} (e : run E c' v = pure (u, k))
    (h : Sim δ J P q (run E c u)) : Sim δ J (fun x y g => ∃ z, P x z g ∧ y = (z.1, k + z.2 + 1)) q (run E (.comp c c') v) := by
  rw [run, e]; exact h.right' _
section
variable {I I' α' Q' : Type} {R' : Q' → Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I']
  [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] {M : Reduction} {o : Q → Bool} {ρ : ℕ} {ok : Val → Prop}
omit [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] in
theorem pays_mono {u n' : ℕ} {P P' : Val → ℕ → Prop} (h : Pays R' E ρ c v u n P) (e : n ≤ n')
    (H : ∀ r m m', m ≤ m' → P r m → P' r m') : Pays R' E ρ c v u n' P' :=
  Ends.mono (fun _ _ g => ⟨g.1.trans e, H _ _ _ (Nat.sub_le_sub_right e _) g.2⟩) h
omit [Nonempty α'] in
theorem own_mono : ∀ (p : Prog Q R α) {s n n'}, M.Own α' R' E o ρ b ok p s n → n ≤ n' → M.Own α' R' E o ρ b ok p s n'
  | .ret _, _, _, _, h, e => ⟨h.1, pays_mono h.2 e fun _ _ _ e g => ⟨g.1, g.2.trans e⟩⟩
  | .draw _ k, _, _, _, h, e => ⟨h.1, fun x hx => own_mono (k x) (h.2 x hx) e⟩
  | .ask x k, _, _, _, h, e => ⟨h.1, by
      have g := h.2
      change ite _ _ _ at g ⊢
      split_ifs at g ⊢
      exacts [fun r => own_mono (k r) (g r) e, pays_mono g e fun _ _ _ e g => ⟨g.1, own_mono _ g.2 e⟩]⟩
omit [Nonempty α'] in
theorem costs_mono {A : I → Prog Q R α} {ι T T' : ℕ} (h : M.Costs I' α' R' E o ρ b A ι T ok) (e : T ≤ T') :
    M.Costs I' α' R' E o ρ b A ι T' ok := fun i hi => pays_mono (h i hi) e fun _ _ _ e g => ⟨g.1, own_mono _ g.2 e⟩
end
theorem size_put (x : Val) : ∀ (l : List Bool) (w : Val), (w.put l x).size ≤ w.size + 2 * l.length + x.size
  | [], w => by simp [put]
  | b :: l, .num n => by
    have := size_put x l (num 0)
    cases b <;> simp only [put, fst, snd, Val.size, List.length_cons, Nat.size_zero, if_true, if_false, Bool.false_eq_true] at * <;> omega
  | b :: l, .pair y z => by
    have := size_put x l y; have := size_put x l z
    cases b <;> simp only [put, fst, snd, Val.size, List.length_cons, if_true, if_false, Bool.false_eq_true] at * <;> omega
end Aggregate.Forgers
