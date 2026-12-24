import KeyMoves.Bytes.Proof.AccidentNamer

/-! # The strings that a new term must miss -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {F : Frame T} {G : Scene F} {x y x' y' : Key (On T)} {t : Term T}

theorem Scene.side_inj {t v l i j c d t' v' l' i' j' c' d'} (e : G.side t v l i j c d = G.side t' v' l' i' j' c' d') :
    t = t' ∧ v = v' ∧ l = l' ∧ i = i' ∧ j = j' ∧ c = c' ∧ d = d' := by
  simp only [Scene.side, Key.prf.injEq, G.H_inj.eq_iff, Word.half.injEq, Word.pair.injEq, Word.rid.injEq, Word.heard.injEq] at e
  tauto
theorem ordered_asymm {i j : Role} (a : ordered i j) (b : ordered j i) : False := by
  rcases a with a | a <;> rcases b with b | b <;> (simp_all; try omega)
def Scene.Pair (G : Scene F) (x y : Key (On T)) : Prop := G.Mates x y ∨ G.Mates y x
theorem Scene.Pair.form (h : G.Pair x y) : ∃ t v l i j c d, i ≠ j ∧ x = G.side t v l i j c d ∧ y = G.side t v l j i d c := by
  rcases h with ⟨t, v, l, i, j, c, d, o, a, b⟩ | ⟨t, v, l, i, j, c, d, o, a, b⟩
  exacts [⟨t, v, l, i, j, c, d, by rintro rfl; exact ordered_asymm o o, a, b⟩, ⟨t, v, l, j, i, d, c, by rintro rfl; exact ordered_asymm o o, b, a⟩]
theorem Scene.Pair.unique (h : G.Pair x y) (h' : G.Pair x y') : y = y' := by
  obtain ⟨_, _, _, _, _, _, _, -, rfl, rfl⟩ := h.form
  obtain ⟨_, _, _, _, _, _, _, -, e, rfl⟩ := h'.form
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Scene.side_inj e; rfl
theorem Scene.Pair.ne (h : G.Pair x y) : y ≠ x := by
  obtain ⟨_, _, _, _, _, _, _, n, rfl, rfl⟩ := h.form
  exact fun e => n (Scene.side_inj e).2.2.2.1.symm
theorem Scene.Mates.once (h : G.Mates x y) (h' : G.Mates y' x) : False := by
  obtain ⟨_, _, _, _, _, _, _, o, rfl, -⟩ := h
  obtain ⟨_, _, _, _, _, _, _, o', -, e⟩ := h'
  obtain ⟨-, -, -, rfl, rfl, -⟩ := Scene.side_inj e
  exact ordered_asymm o o'
/-- The other term of a run key. -/
def Scene.mate (G : Scene F) (t : Term T) : Term T := if h : ∃ z : Key (On T) × Key (On T), t = .key z.1 ∧ G.Pair z.1 z.2 then .key h.choose.2 else .spare 0
theorem Scene.mate_eq (h : G.Pair x y) : G.mate (.key x) = .key y := by
  have e : ∃ z : Key (On T) × Key (On T), Term.key x = .key z.1 ∧ G.Pair z.1 z.2 := ⟨(x, y), rfl, h⟩
  rw [Scene.mate, dif_pos e]
  generalize e.choose_spec = a
  generalize e.choose = z at a
  obtain ⟨_, _⟩ := z
  obtain ⟨⟨⟩, a⟩ := a
  rw [h.unique a]
theorem Scene.mate_ne (f : G.finds t) : G.mate t ≠ t := by
  unfold Scene.mate; split
  · rename_i h
    generalize h.choose_spec = a
    generalize h.choose = z at a
    exact fun e => a.2.ne (Term.key.inj (e.trans a.1))
  · rintro rfl; cases f

def Term.isCap : Term T → Bool | .cap _ => true | _ => false
def Scene.cls (G : Scene F) (cap : Bool) (t : Term T) : Bool := G.finds t && t.isCap == cap
def Scene.strings (G : Scene F) (l : Seen F) : List ℕ := l.filterMap fun y => G.shown y.1 y.2
def Scene.sums (G : Scene F) (l : Seen F) (u : ℕ) : List ℕ :=
  (l.filter (G.finds ·.1)).map fun y => y.2.str.val ^^^ (((l.find? (·.1 = G.mate y.1)).map (·.2.str.val)).getD 0) ^^^ u
/-- The strings of earlier terms, the misses, and for a term of a run key the earlier run keys and missed sums, less the other term. -/
def Scene.aims (G : Scene F) (cap : Bool) (e : Desk F) (l : Seen F) (u : Raw F) : List ℕ :=
  G.strings l ++ e.miss ++ if cap then [] else G.sums l u.str ++ e.lost.map (· ^^^ u.str.val)
def Scene.Hits (G : Scene F) (cap : Bool) (K : ℕ) (e : Desk F) (l : Seen F) (t : Term T) (u v : Raw F) : Prop :=
  (G.aims cap e l u).length ≤ K ∧ ∃ s ∈ G.aims cap e l u, G.shown t v = some s
theorem Scene.strings_length (l : Seen F) : (G.strings l).length = l.countP (G.finds ·.1) := by
  rw [Scene.strings, List.length_filterMap_eq_countP]
  exact List.countP_congr fun y _ => by rcases y with ⟨t, r⟩; cases t <;> simp [Scene.finds, Scene.shown]

theorem mean_list {β : Type} (p : PMF β) {P : ℕ → β → Prop} {ε : ℝ≥0∞} (h : ∀ s, mean p (fun v => ind (P s v)) ≤ ε) (L : List ℕ) :
    mean p (fun v => ind (∃ s ∈ L, P s v)) ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (mean_ind_or_le ..).trans (add_comm ε _ ▸ add_le_add (h a) ih)
theorem law_str (φ : Fin (2 ^ F.bits) → ℝ≥0∞) : mean (G.law t) (fun r => φ r.str) = mean (unif _) φ := by cases t <;> simp [Scene.law]
theorem law_coins (φ : F.suite.Coins → ℝ≥0∞) : mean (G.law t) (fun r => φ r.coins) = mean (unif _) φ := by cases t <;> simp [Scene.law]
theorem law_secret (φ : GyreHelped.Links.Key → ℝ≥0∞) : mean (G.law t) (fun r => φ r.secret) = mean (unif _) φ := by cases t <;> simp [Scene.law]
theorem unif_one {β : Type} [Fintype β] [Nonempty β] {f : β → ℕ} (hf : Injective f) (s : ℕ) : mean (unif β) (fun a => ind (f a = s)) ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ b, f b = s
  · obtain ⟨b, rfl⟩ := h
    simp only [hf.eq_iff, mean_ind_eq, unif_apply, le_refl]
  · simp [show ∀ a, ¬ f a = s from fun a e => h ⟨a, e⟩]
theorem str_rare (c : G.cls false t) (s : ℕ) : mean (G.law t) (fun v => ind (G.shown t v = some s)) ≤ (2 ^ F.bits : ℝ≥0∞)⁻¹ := by
  have e (v) : G.shown t v = some v.str.val := by cases t <;> first | rfl | simp [Scene.cls, Scene.finds, Scene.shown, Term.isCap] at c
  simp only [e, Option.some.injEq]
  rw [law_str (φ := fun a => ind (a.val = s))]
  simpa using unif_one (β := Fin (2 ^ F.bits)) Fin.val_injective s
theorem cap_rare {γ : ℝ} (hγ : F.suite.Spread γ) (c : G.cls true t) (s : ℕ) : mean (G.law t) (fun v => ind (G.shown t v = some s)) ≤ .ofReal γ := by
  obtain ⟨k, rfl⟩ : ∃ k, t = .cap k := by cases t <;> simp [Scene.cls, Term.isCap] at c ⊢
  obtain ⟨ek, e⟩ : ∃ ek, ∀ v, G.capsule k v = F.suite.enc ek v.coins := by cases k <;> exact ⟨_, fun _ => rfl⟩
  simp only [Scene.shown, e, Option.some.injEq]
  rw [law_coins (φ := fun a => ind ((F.suite.enc ek a).1 = s)), ← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_unif_share]
  exact ENNReal.ofReal_le_ofReal (hγ ek s)
theorem secret_rare (s : ℕ) : mean (G.law t) (fun v => ind (F.suite.secretBits v.secret = s)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [law_secret (φ := fun a => ind (F.suite.secretBits a = s))]
  refine (unif_one F.suite.secretBits.injective s).trans_eq ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem hits_rare {cap K e l u} {ε : ℝ≥0∞} (h : ∀ s, mean (G.law t) (fun v => ind (G.shown t v = some s)) ≤ ε) :
    mean (G.law t) (fun v => ind (G.Hits cap K e l t u v)) ≤ K * ε := by
  by_cases n : (G.aims cap e l u).length ≤ K
  · exact ((mean_ind_mono _ fun _ _ h => h.2).trans (mean_list _ h _)).trans (by gcongr)
  · simp [Scene.Hits, n]

/-- The newest member of a set in a list. -/
theorem newest {S : Term T → Prop} {L : Seen F} (h : ∃ t ∈ L.map (·.1), S t) :
    ∃ t r l, (t, r) :: l <:+ L ∧ S t ∧ ∀ t' ∈ L.map (·.1), S t' → t' ≠ t → t' ∈ l.map (·.1) := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    by_cases s : S y.1
    · exact ⟨y.1, y.2, L, List.suffix_rfl, s, fun t' m _ n => (List.mem_cons.1 m).resolve_left n⟩
    · obtain ⟨t, m, a⟩ := h
      obtain ⟨t, r, l, b, c, d⟩ := ih ⟨t, (List.mem_cons.1 m).resolve_left fun e => s (by rwa [e] at a), a⟩
      exact ⟨t, r, l, b.trans (List.suffix_cons ..), c, fun t' m a => d t' ((List.mem_cons.1 m).resolve_left fun e => s (by rwa [e] at a)) a⟩
theorem Tracks.count {ω g n L} (a : Tracks G ω g n (fun _ => False) L) {l : Seen F} (s : l <:+ L) {p q : Term T → Bool} (h : ∀ t, p t → G.finds t ∧ q t) :
    l.countP (p ·.1) ≤ n.countP q := by
  have e : l.countP (p ·.1) = ((l.map (·.1)).filter p).length := by rw [← List.countP_eq_length_filter, List.countP_map]; rfl
  rw [e, List.countP_eq_length_filter]
  refine (List.subperm_of_subset ((a.true.1.sublist (s.sublist.map _)).filter _) fun t m => ?_).length_le
  obtain ⟨m, c⟩ := List.mem_filter.1 m
  exact List.mem_filter.2 ⟨(a.named t ((a.back t ((s.map _).subset m) (h t c).1).resolve_right id)).1, (h t c).2⟩
theorem serve_spent {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → ℕ} {w : Q → ℕ} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hg : ∀ x s, (g x s).Spent c (w x)) {A : Prog Q R α} {n : ℕ} (hA : Weighs w A n) (s : σ) : (A.serve g s).Spent c n := by
  have mono {β : Type} {p : Prog Q' R' β} {a b : ℕ} (h : p.Spent c a) (l : a ≤ b) : p.Spent c b := by
    induction p generalizing a b with
    | ret x => trivial
    | draw q k ih => exact fun x => ih x (h x) l
    | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
  have bind {β γ : Type} {p : Prog Q' R' β} {f : β → Prog Q' R' γ} {a b : ℕ} (h : p.Spent c a) (hf : ∀ x, (f x).Spent c b) : (p.bind f).Spent c (a + b) := by
    induction p generalizing a with
    | ret x => exact mono (hf x) (Nat.le_add_left _ _)
    | draw q k ih => exact fun x => ih x (h x)
    | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => mono (ih r (h.2 r)) (by have := h.1; omega)⟩
  induction A generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hA b) s
  | ask x k ih => exact mono (bind (hg x s) fun r => ih r.1 (hA.2 r.1) r.2) (by have := hA.1; omega)

end KeyMoves.Bytes
