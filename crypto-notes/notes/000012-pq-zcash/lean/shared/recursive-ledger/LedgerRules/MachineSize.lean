import LedgerRules.WordCoding
/-! Size: the machine's terms plus the adversary's calls. PaymentExample has an instance that meets every hypothesis of quiet_K. -/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort List Code
section
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a c : Nat} {e : Code W G a} {b : BAdv W A} {Rd l}
/-- at most c words a call or document -/
def Brief (b : BAdv W A) (c : Nat) : Prop := ∀ o, match b o with | .inl q => q.2.length ≤ c | .inr q => q.2.words.length ≤ c
theorem fol_size (h : Brief b c) {n t} (f : Fol Rd (e.strat b) l n t) : t.asks.length ≤ n ∧ ∃ K : List Term, K.length ≤ n * c ∧ (∀ x ∈ K, cst x = true) ∧
    ∀ x, Sub (· ∈ t.vis) x → Sub (fun y => ∃ d ∈ t.out, y ∈ d.words) x ∨ x ∈ t.asks ∨ x ∈ K := by
  have nw : ∀ {T T' : Term → Prop} {K : List Term} {y}, (∀ x ∈ K, cst x = true) → (∀ x, T x → T' x ∨ x = y ∨ x ∈ K) → (∀ g z, y = .h g z → ∀ x ∈ z.args, T' x ∨ x ∈ K) →
      ∀ x, Sub T x → Sub T' x ∨ x = y ∨ x ∈ K := fun k m r x s => by
    induction s with
    | base p => exact (m _ p).imp_left .base
    | arg _ q i =>
      rcases i with i | i | i
      · exact .inl (i.arg q)
      · exact (r _ _ i.symm _ q).imp .base .inr
      · cases k _ i
  have un : ∀ ws : List W, ∀ x ∈ ws.map e.un, cst x = true := fun _ => forall_mem_map.2 fun w _ => e.un_cst w
  have pr : ∀ {v : List Term} {ws : List W} {w}, w ∈ ws → (e.prs (v.map l) w).run v ∈ v ∨ (e.prs (v.map l) w).run v ∈ ws.map e.un := fun {v ws w} m =>
    (prs_cases w).imp (·.1) fun z => by rw [z.2, cst_run (e.un_cst w)]; exact mem_map_of_mem m
  induction f with
  | nil => exact ⟨Nat.le_refl _, [], Nat.zero_le _, nofun, fun x s => .inl (s.mono nofun)⟩
  | @ask n t r _ s _ ih =>
    obtain ⟨i, K, k1, k2, k3⟩ := ih; have := h (t.obs l); unfold Code.strat at s
    split at s <;> rename_i q z <;> cases s; rw [z] at this; dsimp only at this
    refine ⟨Nat.succ_le_succ i, q.2.map e.un ++ K, by simp [Nat.succ_mul]; omega, forall_mem_append.2 ⟨un _, k2⟩, fun x s => ?_⟩
    rcases nw (T' := (· ∈ t.vis)) (un q.2) (fun x m => by simp only [mem_vis, mem_cons] at m ⊢; rcases m with m | m | m | m; exact .inl (.inl m); exact .inl (.inr (.inl m)); exact .inr (.inl m); exact .inl (.inr (.inr m)))
      (fun g z q x m => by
        cases q; rw [run_list, args_list, obs_words, Code.call, map_map] at m; obtain ⟨y, u, rfl⟩ := mem_map.1 m
        have u := fst_mem_of_mem_zipIdx u; dsimp only [Function.comp]; split
        · rw [cst_run (e.un_cst _)]; exact .inr (mem_map_of_mem u)
        · exact pr u) x s with m | m | m
    · exact (k3 x m).imp_right (·.imp (.tail _) (mem_append_right _))
    · exact .inr (.inl (m ▸ .head _))
    · exact .inr (.inr (mem_append_left _ m))
  | @mv n t r i v _ s _ _ ih =>
    obtain ⟨i, K, k1, k2, k3⟩ := ih; have := h (t.obs l); unfold Code.strat at s
    split at s <;> rename_i q z <;> cases s; rw [z] at this; dsimp only at this
    refine ⟨Nat.le_succ_of_le i, q.2.words.map e.un ++ K, by simp [Nat.succ_mul]; omega, forall_mem_append.2 ⟨un _, k2⟩, fun x s => ?_⟩
    have : Sub (fun x => (x ∈ t.vis ∨ x ∈ v.words) ∨ x ∈ q.2.words.map e.un) x := s.mono fun x m => by
      simp only [mem_vis (x := x), mem_cons, mem_append, or_and_right, exists_or, exists_eq_left, not_mem_nil, or_false] at m
      rcases m with (m | m) | (m | m) | m
      · exact .inl (.inl (mem_vis.2 (.inl m)))
      · rw [dmap_words, dmap_words, obs_words, map_map] at m; obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact (pr u).imp_left .inl
      · exact .inl (.inr m)
      · exact .inl (.inl (mem_vis.2 (.inr (.inl m))))
      · exact .inl (.inl (mem_vis.2 (.inr (.inr m))))
    rcases sub_or this with m | m
    · rcases sub_or m with m | m
      · exact (k3 x m).imp (·.mono fun _ ⟨d, u, z⟩ => ⟨d, .tail _ u, z⟩) (·.imp_right (mem_append_right _))
      · exact .inl (m.mono fun _ u => ⟨v, .head _, u⟩)
    · exact .inr (.inr (mem_append_left _ ((sub_cases (T' := fun _ => False) (fun x m => .inr (un _ x m)) m).elim (fun s => let ⟨_, z, _⟩ := s.subl; z.elim) (·.1))))
/-- at most m terms lie at or below the words that the machine shows -/
def Exp.Shows (X : Exp W A) (n m : Nat) : Prop := ∀ l, ∀ k ≤ n, ∀ t p, X.grun l k t p → ∃ L : List Term, L.length ≤ m ∧ ∀ x, Sub (X.outs p) x → x ∈ L
theorem size_of {X : Exp W A} {n m} (s : X.s = e.strat b) (z : ∀ x, ¬ X.Sm x) (h : Brief b c) (o : X.Shows n m) : X.Size e.c n (m + n) (m + n + n * c) := fun l _ k le t p r F f => by
  obtain ⟨L, l1, l2⟩ := o l k le t p r; obtain ⟨i, K, k1, k2, k3⟩ := fol_size h (s ▸ r.1.2.1)
  have g : ∀ x ∈ F, x ∈ L ++ t.asks ∨ x ∈ K := fun x m => or_assoc.2 ((k3 x ((f x m).mono fun y u => u.resolve_right (z y))).imp_left fun u => l2 x (u.mono fun y ⟨d, v, w⟩ => by
    rw [← r.1.2.2.2.2] at v; obtain ⟨d, v', rfl⟩ := mem_map.1 v; exact ⟨d, v', mem_wire.1 w⟩)) |>.imp_left mem_append.2
  have cd : ∀ M : List Term, (∀ x ∈ F, x ∈ M) → F.card ≤ M.length := fun M h => (Finset.card_le_card fun x m => mem_toFinset.2 (h x m)).trans (toFinset_card_le _)
  have := Nat.mul_le_mul_right c le
  exact ⟨(cd (L ++ t.asks ++ K) fun x m => mem_append.2 (g x m)).trans (by simp; omega),
    fun nc => (cd (L ++ t.asks) fun x m => (g x m).resolve_right fun u => by have := nc x m; rw [k2 x u] at this; cases this).trans (by simp; omega)⟩
end
/-- the byte premise for the recursive design: n steps, c words a step, m terms shown: M = m + n, N = m + n + nc + 2^64 + 1 -/
theorem byte_shows {P two R n m c A D accts roles mde B Rd lw w} (d : Dials P two) (ac : ∀ a ∈ accts, a.2 < 2 ^ 64) (nd : ∀ x, B x = true → noDisk x = true)
    (e : InFamily P two R D) (b : BAdv W256 A) (hb : ∀ o g ws, b o = .inl (g, ws) → g < 256 ∧ ws.length ≤ aK) (br : Brief b c) :
    let X : Exp W256 A := ⟨D, accts, roles, mde, B, Rd, lw, codeK.strat b, w, SmK P⟩
    X.Shows n m → X.Byte codeK n (m + n) (m + n + n * c + (2 ^ 64 + 1)) := fun h => byte_K d ac nd e b hb (size_of (e := codeK) rfl (fun _ => id) br h)
end LedgerRules.Law
#print axioms LedgerRules.Law.byte_shows
