import Gyre.Engine.Proof.SchemeReads
/-! # The function that a move reads serves as well as the hash itself -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {E : Rho → Mat}

theorem walk_together {S α : Type} [CommRing S] [Algebra Fq S] (g : Bool) (n : ℕ) (cs : List (Circ S α)) (V : View p) :
    ∀ left ∈ walk (together g n cs) V, left.length = cs.length := by
  induction n generalizing cs V with
  | zero => intro left h; cases V <;> cases h <;> rfl
  | succ n ih =>
    by_cases h : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ h]; intro left h; cases V <;> cases h <;> rfl
    rw [together_succ _ _ h]
    rcases V with _ | ⟨e, V⟩
    · intro left h; cases h
    cases e
    case sums o => intro left h; rw [ih _ V left h, feed, List.length_mapIdx]
    all_goals intro left h; cases h
theorem ready_le {S : Type} [CommRing S] [Algebra Fq S] (Γ : Suite) (A B) (τ : ℕ → S) (V : View p) :
    (readyIn ((walk (prepareAll Γ A B τ) V).getD [])).length ≤ B := by
  refine (List.length_filterMap_le _ _).trans ?_
  rcases h : walk (prepareAll Γ A B τ) V with _ | left
  · simp
  · have := walk_together _ _ _ V left h
    simpa using this.le
theorem size_le (sid : Sid p) (D : Finset (Party p)) (B : ℕ) : min B ((size sid D - 2944) / 137077) ≤ most p := by
  refine (min_le_right _ _).trans (Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul (min_le_left _ _) ?_)))
  exact (Nat.sub_le _ _).trans (by simpa using card_le_univ D)
theorem tree_sign (n w B : ℕ) (name : Name p) (s1 τ) (V : View p) (hn : min B ((n - 2944) / 137077) ≤ most p) :
    Tree (fun H => look ((programIn gyre H E n s1 τ (.sign name w B : Task p)).run V)) (4 * most p) Set.univ := by
  have before : ∀ H H' (V : View p), ((programIn gyre H E n s1 τ (.sign name w B : Task p)).run V).2 = false →
      look ((programIn gyre H' E n s1 τ (.sign name w B : Task p)).run V) =
        look ((programIn gyre H E n s1 τ (.sign name w B : Task p)).run V) := fun H H' V h => by
    simp only [programIn] at h ⊢
    split_ifs at h ⊢
    · rw [sign_eq] at h
      rw [sign_eq, sign_eq]
      obtain ⟨a, b, -⟩ := (hole_batch τ _).before _ _ V h
      exact Prod.ext b.symm (a.trans h.symm)
    · rfl
  by_cases h : ((programIn gyre (fun _ => 0) E n s1 τ (.sign name w B : Task p)).run V).2 = false
  · exact (Tree.const _).congr fun H _ => before _ H V h
  obtain ⟨V₀, ⟨U, rfl⟩, h₀⟩ := Plan.exists_locksAt _ V (by simpa using h)
  have lock : ∀ H, (programIn gyre H E n s1 τ (.sign name w B : Task p)).LocksAt V₀ := fun H =>
    ⟨by_contra fun a => by
      have := congrArg Prod.snd (before H (fun _ => 0) V₀ (by simpa using a))
      exact a (this.symm.trans h₀.1), (congrArg Prod.snd (before _ H _ h₀.2)).trans h₀.2⟩
  have := (tree_spend (p := p) gyre (.of (name.rho, E name.rho) name.t) name.t s1 firstRound pointOf
    (later (E name.rho) name.t s1) rfl (fun H r mu => finish_two H _ _ _ r mu) w (2 * min B ((n - 2944) / gyre.len)) none
    (readyIn ((walk (prepareAll gyre (E name.rho) (min B ((n - 2944) / gyre.len)) τ) V₀).getD [])) U Set.univ).mono
    (Nat.mul_le_mul_left 4 ((ready_le ..).trans hn))
  have map {β γ : Type} {f : (Bytes → Out) → β} (φ : β → γ) {n K} (h : Tree f n K) : Tree (fun H => φ (f H)) n K := by
    induction h with
    | done h => exact .done fun H a H' b => congrArg φ (h H a H' b)
    | read x _ ih => exact .read x ih
  exact (map (fun y => (y.1, true)) this).congr fun H _ => by
    have := sign_after H E (lock H)
    rw [(this.2 U).1]; rfl
theorem tree_node (ω : Coins p) (s : State p) (sid : Sid p) (j V) :
    Tree (fun H => look (node gyre H E ω s sid j V)) (4 * most p) Set.univ := by
  rcases V with _ | ⟨e, V⟩
  · exact (Tree.const (look (.stop, false))).congr fun _ _ => rfl
  cases e
  case dealt D h =>
    rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩
    · exact (Tree.const (look (node gyre (fun _ => 0) E ω s (.keygen, M) j (.dealt D h :: V)))).congr fun _ _ => rfl
    · exact (tree_sign _ w B name _ _ V (size_le (.sign name w B, M) D B)).congr fun H _ => rfl
  all_goals exact (Tree.const (look (.stop, false))).congr fun _ _ => rfl
theorem step_congr {Q σ : Type} {R : Q → Type} (hook : Hook p Q R σ) (ω : Coins p) {H H' : Bytes → Out} (n x sid mv s z)
    (h : look (node gyre H' E ω s sid x.party x.view) = look (node gyre H E ω s sid x.party x.view)) :
    step gyre H' E hook ω n x sid mv s z = step gyre H E hook ω n x sid mv s z := by
  by_cases hk : sid.1 = .keygen
  · have : node gyre H' E ω s sid x.party x.view = node gyre H E ω s sid x.party x.view := by
      obtain ⟨task, M⟩ := sid
      obtain rfl : task = .keygen := hk
      unfold node; split <;> rfl
    unfold step; dsimp only; rw [this]
  have no : ∀ H v note k o rho t s1, (node gyre H E ω s sid x.party x.view).1 = .show v note k → k o ≠ .store rho t s1 :=
    fun H _ _ _ _ _ _ _ a b => hk (store_locked gyre H E ω s sid _ _ a b).1
  have n₁ := no H; have n₂ := no H'
  unfold step
  dsimp only
  revert h n₁ n₂
  generalize node gyre H' E ω s sid x.party x.view = c', node gyre H E ω s sid x.party x.view = c
  obtain ⟨c, l⟩ := c; obtain ⟨c', l'⟩ := c'
  intro h n₁ n₂
  obtain ⟨hf, rfl⟩ : c'.front = c.front ∧ l' = l := Prod.ext_iff.1 h
  have k₀ := congrArg (·.1) hf; have k₁ := congrArg (·.2.1) hf; have k₂ := congrArg (·.2.2) hf
  clear h hf
  dsimp only at n₁ n₂ ⊢
  cases c <;> cases c' <;> dsimp only [Plan.front] at k₀ k₁ k₂ <;> try omega
  case «show».«show» v note k v' note' k' =>
    subst k₁ k₂
    cases mv <;> try rfl
    rename_i P
    have a := fun rho t s1 => n₁ _ _ _ (P.map (· 0)) rho t s1 rfl
    have b := fun rho t s1 => n₂ _ _ _ (P.map (· 0)) rho t s1 rfl
    dsimp only
    revert a b
    generalize k (P.map (· 0)) = y, k' (P.map (· 0)) = y'
    intro a b
    cases y <;> cases y' <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ _ _ rfl).elim
  case sum.sum => subst k₁; cases mv <;> first | rfl | (rcases x.view with _ | ⟨e, _⟩ <;> [rfl; cases e <;> rfl])
  case tell.tell => subst k₁; cases mv <;> rfl
  all_goals cases mv <;> rfl
theorem watch_tree {Q σ : Type} {R : Q → Type} (hook : Hook p Q R σ) (ω : Coins p) (x : Option (Move p)) (z : State p × σ) :
    ∃ c : Prog Bytes (fun _ => Out) (Bytes → Out), c.Calls (fun _ => true) (4 * most p) ∧
      ∀ H, ∃ H', fixed H c = .pure H' ∧ watch E H' hook ω x z = watch E H hook ω x z := by
  obtain ⟨s, z⟩ := z
  rcases x with _ | mv
  · exact ⟨.ret fun _ => 0, trivial, fun H => ⟨_, rfl, rfl⟩⟩
  rcases hx : s.procs[mv.proc]? with _ | x
  · refine ⟨.ret fun _ => 0, trivial, fun H => ⟨_, rfl, ?_⟩⟩
    cases mv <;> simp only [watch, answer, hx]
  rcases hM : x.members with _ | M
  · refine ⟨.ret fun _ => 0, trivial, fun H => ⟨_, rfl, ?_⟩⟩
    cases mv <;> simp only [watch, answer, hx, hM, Option.elim]
  obtain ⟨c, hc, h⟩ := (tree_node (E := E) ω s (x.task, M) x.party x.view).program
  refine ⟨c, hc, fun H => ?_⟩
  obtain ⟨H', a, b⟩ := h H trivial
  refine ⟨H', a, ?_⟩
  have := step_congr hook ω mv.proc x (x.task, M) mv s z b
  cases mv <;> simp only [watch, answer, hx, hM, Option.elim, this]
theorem reading_spec {Q σ : Type} {R : Q → Type} (hook : Hook p Q R σ) (ω : Coins p) (x : Option (Move p)) (z : State p × σ) :
    let c := reading (p := p) fun H => watch E H hook ω x z
    c.Calls (fun _ => true) (4 * most p) ∧ ∀ H, ∃ H', fixed H c = .pure H' ∧ watch E H' hook ω x z = watch E H hook ω x z :=
  @epsilon_spec _ (fun c : Prog Bytes (fun _ => Out) (Bytes → Out) => c.Calls (fun _ => true) (4 * most p) ∧
    ∀ H, ∃ H', fixed H c = .pure H' ∧ watch E H' hook ω x z = watch E H hook ω x z) (watch_tree hook ω x z)
end Gyre.Engine.Scheme
