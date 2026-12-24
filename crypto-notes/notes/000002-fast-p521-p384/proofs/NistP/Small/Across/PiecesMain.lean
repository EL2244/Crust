import NistP.Small.Across.PiecesMachine
import NistP.Small.Across.Names
import NistP.Small.Init.Joined
/-! # fastp_init, prepare_key and prepare_peer over the machine of the model -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge NistP.Edge.Sym Prep

/-- As PreparesWith, from memories that hold no address of a function of the names that only the stand-in calls. -/
def PreparesFrom (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (i : ℕ) : Prop :=
  ∀ ι (x y seed : Bytes), ι 3 = values x → ι 4 = values y → ι 5 = values seed → x.length = C.bytes → y.length = C.bytes → seed.length = 32 →
    ∀ m args w, Clean mine m → P.Loaded m → Sym.Ins m (entry D i).objs (entry D i).params args w → ((entry D i).params.zip args).Pairwise (PairOk (entry D i)) →
      (∀ g ∈ pointGiven D, g.Holds X ι w) → (∀ g ∈ Dump.bytesGiven (seedAt D i) 5 32, g.Holds X ι w) → ∃ o, Edge.Call P Y (entry D i).name args m ((entry D i).Gives m args o) ∧ Prepared C X D i x y seed o
/-- As MakesWith, likewise. -/
def MakesFrom (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (head : List ℕ) (known : ℕ) : Prop :=
  let u := Small.Init.entry D head.length
  ∀ m args w, Clean mine m → P.Loaded m → Sym.Ins m u.objs u.params args w → (u.params.zip args).Pairwise (PairOk u) →
    ∃ o, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Small.Init.Made C X D head known o

variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As at' stack call} {C : Curve} {D R} {X : Format C.p} {free st pace P control place} {Y : Outside}

theorem without {E : Dump} {i h g a m v m'} (lk : Lacks P) (md : smallish E i) (lh : ∀ k x, (h k x).length = 1 + memoryWords)
    (same : ∀ pr w t a b o u k m v m', Writes E i free pace h control pr w t a b o k m v m' → Y "fastp_code" ([pr, w, t, a, b, o] ++ [u]) m = some (v, m'))
    (hg : mine g = false) (ha : ∀ x ∈ a, Plain mine x) (hm : Clean mine m) (r : Edge.Ran (P.with "fastp_code" (pieces E i free pace)) (strictly (E.pieces i).length h control) g a m v m') : Edge.Ran P Y g a m v m' := by
  have lk' := lk
  simp only [Lacks, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at lk'
  refine replace_clean (List.lookup_eq_none_iff.2 fun x hx => bne_iff_ne.2 (lk' x hx).1.1.symm) (List.all_eq_true.2 fun x hx => (lk' x hx).2) (fun a m v m' c e => ?_)
    (fun f _ z a m _ _ _ e => by rw [strictly_mine e] at z; cases z) hg ha hm r
  obtain ⟨pr, w, t, a, b, o, u, k, rfl, q⟩ := pieces_write lk md lh e
  refine ⟨same _ _ _ _ _ _ _ _ _ _ _ q, ?_⟩
  obtain ⟨_, -, ⟨-, rfl, k⟩ | ⟨_, -, -, rfl, k⟩⟩ := q <;> exact ⟨plain_int _, k.clean c⟩

theorem Writers.family (W : Writers env p As call C D R X free st pace) {i} (hi : i ∈ [0, 1, 3]) : (∀ c ∈ st, c < memoryWords) ∧ ∃ g : ℕ → List Isa.W → List Isa.W,
    (∀ k (hk : k < (D.pieces i).length), ∀ A ∈ As, ∀ v, Paced free pace v → Performs env p A (call (onCells (D.paced v) st (D.pieces i)[k].1)) 0 (g k)) ∧
    ∀ J e : ℕ → List Isa.W → List Isa.W, Builds C X D i fun k y => merged st (g k) (J k) (trailed (1 + memoryWords) (e k y) y) := by
  obtain ⟨move, c, s⟩ := W.stepped i hi
  obtain ⟨g, a, b⟩ := s.builds c
  have lt : ∀ c ∈ st, c < memoryWords := fun k hk => by
    simp only [Prep.placed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
    have := c.1.2 k hk
    unfold memoryWords; omega
  exact ⟨lt, g, a, fun J e => (b (fun k => merged st (g k) (J k)) fun k x => merged_at W.once lt _ _ x).behind e⟩

theorem merged_length {st g J x} : (merged st g J x).length = 1 + memoryWords := by simp [merged, Nat.add_comm 1]

/-- STATUS: a text that prepares keys or peers with the stand-in does so without it, if the calls of fastp_code are runs of a machine that is proved. -/
theorem Readies.crossed {i} (M : Assembly env p As at' stack call C D R X free) {R'} (W : Writers env p As call C D R' X free st pace) (hi : i ∈ [0, 3]) (md : smallish D i)
    (h : ∀ u, Foreign env p at' stack As "fastp_code" [u] control place Y) (s : Readies C X D free pace P i) : PreparesFrom Y C X D P i := by
  have hi' : i ∈ [0, 1, 3] := by simp at hi ⊢; omega
  obtain ⟨lt, g, a, b⟩ := W.family hi'
  obtain ⟨J, e, same⟩ := foreign_writes M h rfl lt a fun k hk => W.told i hi' _ (List.getElem_mem hk)
  intro ι x y seed h1 h2 h3 h4 h5 h6 m args w c ld I pw g1 g2
  obtain ⟨o, ⟨v, m', r, z⟩, q⟩ := s.2 _ _ control (strictly_serves fun _ _ => merged_length) (b J e) ι x y seed h1 h2 h3 h4 h5 h6 m args w ld I pw g1 g2
  exact ⟨o, ⟨v, m', without s.1 md (fun _ _ => merged_length) same (by simp at hi; rcases hi with rfl | rfl <;> simp only [entry] <;> decide +kernel) (plain_ins I) c r, z⟩, q⟩

/-- STATUS: and so for fastp_init. -/
theorem Starts.crossed {head known} (M : Assembly env p As at' stack call C D R X free) {R'} (W : Writers env p As call C D R' X free st pace) (md : smallish (Small.Init.both D) 0) (c : Small.Init.fit D)
    (h : ∀ u, Foreign env p at' stack As "fastp_code" [u] control place Y) (s : Starts C X D free pace P head known) : MakesFrom Y C X D P head known := by
  simp only [Small.Init.fit, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨c, pos⟩ := c
  obtain ⟨lt, g0, a0, b0⟩ := W.family (i := 0) (by decide)
  obtain ⟨-, g1, a1, b1⟩ := W.family (i := 1) (by decide)
  have len := congrArg List.length c
  simp only [List.length_map, List.length_append] at len
  have which (k) (hk : k < ((Small.Init.both D).pieces 0).length) : (∃ q : k < (D.pieces 0).length, ((Small.Init.both D).pieces 0)[k].1 = (D.pieces 0)[k].1) ∨
      ¬ k < (D.pieces 0).length ∧ ∃ q : k - (D.pieces 0).length < (D.pieces 1).length, ((Small.Init.both D).pieces 0)[k].1 = (D.pieces 1)[k - (D.pieces 0).length].1 := by
    have e : ((Small.Init.both D).pieces 0)[k].1 = ((D.pieces 0).map (·.1) ++ (D.pieces 1).map (·.1))[k]'(by simp; omega) := by simp only [← c, List.getElem_map]
    by_cases q : k < (D.pieces 0).length
    · exact .inl ⟨q, by rw [e, List.getElem_append_left (by simpa using q), List.getElem_map]⟩
    · exact .inr ⟨q, by omega, by rw [e, List.getElem_append_right (by simpa using q), List.getElem_map]; simp only [List.length_map]⟩
  obtain ⟨J, e, same⟩ := foreign_writes (E := Small.Init.both D) (i := 0) (pace := pace) (g := fun k => if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length)) M h rfl lt
    (fun k hk => by rcases which k hk with ⟨q, z⟩ | ⟨n, q, z⟩ <;> rw [z] <;> [simpa only [q, if_true] using a0 k q; simpa only [n, if_false] using a1 _ q])
    fun k hk => by rcases which k hk with ⟨q, z⟩ | ⟨-, q, z⟩ <;> rw [z] <;> [exact W.told 0 (by decide) _ (List.getElem_mem q); exact W.told 1 (by decide) _ (List.getElem_mem q)]
  generalize hH : (fun k y => merged st (if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length)) (J k) (trailed (1 + memoryWords) (e k y) y)) = H at same
  have lh (k y) : (H k y).length = 1 + memoryWords := by subst hH; exact merged_length
  have c0 : Builds C X D 0 H := Small.Init.Builds.congr (b0 J e) pos fun k hk => by subst hH; funext y; simp only [hk, if_true]
  have c1 : Builds C X D 1 fun k => H ((D.pieces 0).length + k) := by
    subst hH
    simp only [Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]
    exact b1 (fun k => J ((D.pieces 0).length + k)) fun k => e ((D.pieces 0).length + k)
  have nm : mine (Small.Init.entry D head.length).name = false := show mine "fastp_make" = false by decide +kernel
  intro m args w cl ld I pw
  obtain ⟨o, ⟨v, m', r, z⟩, q⟩ := s.2 _ H control (strictly_serves lh) c0 c1 m args w ld I pw
  exact ⟨o, ⟨v, m', without s.1 md lh same nm (plain_ins I) cl r, z⟩, q⟩

end NistP.Small.Across
