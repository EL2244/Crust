/-! The ladder as a game: rank by rank, whatever opens the named objects, a next list of names exists. -/
namespace RecursiveVerifier
open List
variable {Ob Nm Aim : Type} (rk : Nm → Nat) (Acc : Nm → Prop) (Opens Kid : Ob → Nm → Prop) (n : Nat) (G : List Ob → Prop)
/-- N = the names, l = the objects opened so far. At rank r ANY answers xs that open the names of that rank leave at most n accepted names of lower rank, each old or a child of an answer. -/
def Lad : Nat → List Nm → List Ob → Prop
  | 0, _, l => G l
  | r + 1, N, l => ∀ xs : List Ob, (∀ a ∈ N, rk a = r → ∃ x ∈ xs, Opens x a) →
      ∃ M : List Nm, M.length ≤ n ∧ (∀ b ∈ M, Acc b ∧ rk b < r ∧ (b ∈ N ∨ ∃ x ∈ xs, Kid x b)) ∧ Lad r M (l ++ xs)
variable {rk Acc Opens Kid n G}
theorem Lad.imp {G' : List Ob → Prop} : ∀ {r N l}, (∀ u, l ⊆ u → G u → G' u) → Lad rk Acc Opens Kid n G r N l → Lad rk Acc Opens Kid n G' r N l
  | 0, _, l, h, k => h l (Subset.refl _) k
  | _ + 1, _, _, h, k => fun xs o => let ⟨M, a, b, c⟩ := k xs o; ⟨M, a, b, c.imp fun u s => h u (Subset.trans (subset_append_left ..) s)⟩
theorem Lad.of : ∀ r N l, (∀ u, l ⊆ u → G u) → Lad rk Acc Opens Kid n G r N l
  | 0, _, l, h => h l (Subset.refl _)
  | r + 1, _, _, h => fun _ _ => ⟨[], Nat.zero_le _, nofun, Lad.of r _ _ fun u s => h u (Subset.trans (subset_append_left ..) s)⟩
theorem Lad.more : ∀ {r N N' l}, N ⊆ N' → Lad rk Acc Opens Kid n G r N l → Lad rk Acc Opens Kid n G r N' l
  | 0, _, _, _, _, k => k
  | _ + 1, _, _, _, s, k => fun xs o => let ⟨M, a, b, c⟩ := k xs fun y m => o y (s m); ⟨M, a, fun y m => ⟨(b y m).1, (b y m).2.1, (b y m).2.2.imp_left fun z => s z⟩, c⟩
variable (nm : Aim → Nm) (wt : Aim → Nat) (Live Tru : List Ob → Aim → Prop) (Bad : List Ob → Prop)
def ws (l : List Aim) : Nat := (l.map wt).sum
theorem ladder (pos : ∀ a, 0 < wt a) (lm : ∀ {l u a}, l ⊆ u → Live l a → Live u a) (bm : ∀ {l u}, l ⊆ u → Bad l → Bad u)
    (st : ∀ l a x, x ∈ l → Live l a → Acc (nm a) → Opens x (nm a) → ¬ Bad l → ∃ as, ws wt as ≤ wt a ∧ (∀ b ∈ as, Live l b ∧ Acc (nm b) ∧ rk (nm b) < rk (nm a) ∧ Kid x (nm b)) ∧
      ∀ u, l ⊆ u → ¬ Bad u → (∀ b ∈ as, Tru u b) → Tru u a) :
    ∀ r as l, ws wt as ≤ n → (∀ a ∈ as, Live l a ∧ Acc (nm a) ∧ rk (nm a) < r) → Lad rk Acc Opens Kid n (fun u => Bad u ∨ ∀ a ∈ as, Tru u a) r (as.map nm) l
  | 0, as, _, _, h => .inr fun a m => absurd (h a m).2.2 (Nat.not_lt_zero _)
  | r + 1, as, l, w, h => fun xs o => by
    by_cases z : Bad (l ++ xs)
    · exact ⟨[], Nat.zero_le _, nofun, Lad.of _ _ _ fun u s => .inl (bm s z)⟩
    have len : ∀ v : List Aim, v.length ≤ ws wt v := fun v => by
      induction v with | nil => exact Nat.le_refl _ | cons a v i => have := pos a; simp only [ws, map_cons, sum_cons, length_cons] at *; omega
    have key : ∀ v : List Aim, v ⊆ as → ∃ bs, ws wt bs ≤ ws wt v ∧ (∀ b ∈ bs, Live (l ++ xs) b ∧ Acc (nm b) ∧ rk (nm b) < r ∧ (nm b ∈ as.map nm ∨ ∃ x ∈ xs, Kid x (nm b))) ∧
        ∀ u, l ++ xs ⊆ u → ¬ Bad u → (∀ b ∈ bs, Tru u b) → ∀ a ∈ v, Tru u a := fun v => by
      induction v with
      | nil => exact fun _ => ⟨[], Nat.le_refl _, nofun, fun _ _ _ _ => nofun⟩
      | cons a v i =>
        intro s; obtain ⟨m, s⟩ := cons_subset.1 s; obtain ⟨bs, b1, b2, b3⟩ := i s; obtain ⟨h1, h2, h3⟩ := h a m
        have h1 := lm (subset_append_left l xs) h1
        by_cases e : rk (nm a) = r
        · obtain ⟨x, mx, ox⟩ := o _ (mem_map_of_mem m) e
          obtain ⟨cs, c1, c2, c3⟩ := st _ a x (mem_append_right _ mx) h1 h2 ox z
          refine ⟨cs ++ bs, by simp only [ws, map_append, sum_append, map_cons, sum_cons] at *; omega,
            forall_mem_append.2 ⟨fun b q => let ⟨p1, p2, p3, p4⟩ := c2 b q; ⟨p1, p2, e ▸ p3, .inr ⟨x, mx, p4⟩⟩, b2⟩, fun u s y t => ?_⟩
          exact forall_mem_cons.2 ⟨c3 u s y (forall_mem_append.1 t).1, b3 u s y (forall_mem_append.1 t).2⟩
        · refine ⟨a :: bs, by simp only [ws, map_cons, sum_cons] at *; omega, forall_mem_cons.2 ⟨⟨h1, h2, by omega, .inl (mem_map_of_mem m)⟩, b2⟩, fun u s y t => ?_⟩
          exact forall_mem_cons.2 ⟨t a (.head _), b3 u s y fun b q => t b (.tail _ q)⟩
    obtain ⟨bs, b1, b2, b3⟩ := key as (Subset.refl _)
    refine ⟨bs.map nm, by have := len bs; rw [length_map]; omega, forall_mem_map.2 fun b q => (b2 b q).2, (ladder pos lm bm st r bs _ (by omega) fun b q => ⟨(b2 b q).1, (b2 b q).2.1, (b2 b q).2.2.1⟩).imp fun u s g => ?_⟩
    exact (Classical.em (Bad u)).imp_right fun y => b3 u s y (g.resolve_left y)
end RecursiveVerifier
#print axioms RecursiveVerifier.ladder
