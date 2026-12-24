import MoulinHelped.Adaptive.OnBytes.Proof.LinkHpairBase
/-! # The calls of the program fit the list of shown pair keys -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open MoulinHelped.Linking.Hide (Only)
variable {G : Setup} {α β γ ι : Type} {M : ℕ} {L : List (ℕ × Bytes)}

/-- The cells that both levels read alike. -/
def Free : Cell ⊕ Names → Prop
  | .inl (.own x) => x.1 ≠ 1 | .inl (.pub (.prf _ w _)) => w = label "pair" | .inr (.pair _) => False | _ => True
def NoOne (s : HiddenStore G) : Prop := ∀ x ∈ s.fixed, x.1.1 ≠ 1
def Fits (M : ℕ) (L : List (ℕ × Bytes)) : Svc G ⊕ (Cell ⊕ Names) → Prop
  | .inl (.ask s ..) => s.shownPairs = L ∧ NoOne s
  | .inl (.eval s c ..) => s.shownPairs = L ∧ NoOne s ∧ c < M
  | .inl (.show s c) => s.shownPairs = L ∧ c < M ∧ c ∉ L.map (·.1)
  | .inr z => Free z
def nxt (L : List (ℕ × Bytes)) : (x : Svc G ⊕ (Cell ⊕ Names)) → SA G x → List (ℕ × Bytes)
  | .inl (.show _ c), b => L ++ [(c, b)] | _, _ => L
def Walk (M : ℕ) : List (ℕ × Bytes) → Sv G β → (β → List (ℕ × Bytes) → Prop) → Prop
  | L, .ret a, P => P a L
  | L, .draw _ k, P => ∀ b, Walk M L (k b) P
  | L, .ask x k, P => Fits M L x ∧ ∀ r, Walk M (nxt L x r) (k r) P
theorem Walk.bind {p : Sv G α} {f : α → Sv G β} {P P'} (h : Walk M L p P) (u : ∀ a L', P a L' → Walk M L' (f a) P') : Walk M L (p >>= f) P' := by
  show Walk M L (p.bind f) P'
  induction p generalizing L with
  | ret a => exact u a L h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Walk.map {p : Sv G α} {f : α → β} {P} (h : Walk M L p fun a L' => P (f a) L') : Walk M L (f <$> p) P := h.bind fun _ _ u => u
theorem Walk.mono {p : Sv G α} {P P'} (h : Walk M L p P) (u : ∀ a L', P a L' → P' a L') : Walk M L p P' := by
  induction p generalizing L with
  | ret a => exact u a L h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The program keeps the list. -/
abbrev Still (M : ℕ) (L : List (ℕ × Bytes)) (p : Sv G β) : Prop := Walk M L p fun _ L' => L' = L
theorem Still.map {p : Sv G α} {f : α → β} {P : β → List (ℕ × Bytes) → Prop} (h : Still M L p) (u : ∀ a, P (f a) L) : Walk M L (f <$> p) P :=
  Walk.map (h.mono fun a _ e => e ▸ u a)
theorem Still.bind {p : Sv G α} {f : α → Sv G β} {P} (h : Still M L p) (u : ∀ a, Walk M L (f a) P) : Walk M L (p >>= f) P :=
  Walk.bind h fun a _ e => e ▸ u a
theorem still_each {n : ℕ} {f : Fin n → Sv G α} (h : ∀ i, Still M L (f i)) : Still M L (each n f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => rfl
theorem still_mapM {f : ι → Sv G α} (h : ∀ i, Still M L (f i)) (l : List ι) : Still M L (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => rfl
theorem walk_foldlM {f : β → ι → Sv G β} {J : β → List (ℕ × Bytes) → Prop} {l : List ι} (h : ∀ b L, ∀ i ∈ l, J b L → Walk M L (f b i) J) {b : β}
    (j : J b L) : Walk M L (l.foldlM f b) J := by
  induction l generalizing b L with
  | nil => exact j
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact (h b L a (List.mem_cons_self ..) j).bind fun _ _ u => ih (fun b L i m => h b L i (List.mem_cons_of_mem _ m)) u
/-- Code on cells that reads free cells alone, and ends in P. -/
def Calm (P : β → Prop) : Sh β → Prop
  | .ret a => P a | .draw _ k => ∀ b, Calm P (k b) | .ask z k => Free (.inl z) ∧ ∀ r, Calm P (k r)
theorem Calm.bind {p : Sh α} {f : α → Sh β} {P P'} (h : Calm P p) (u : ∀ a, P a → Calm P' (f a)) : Calm P' (p >>= f) := by
  show Calm P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Calm.map {p : Sh α} {f : α → β} {P} (h : Calm (fun _ => True) p) (u : ∀ a, P (f a)) : Calm P (f <$> p) := h.bind fun a _ => u a
theorem Calm.walk {p : Sh β} {P : β → Prop} (h : Calm P p) : Walk (G := G) M L (side (cells p)) fun a L' => L' = L ∧ P a := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Calm.still {p : Sh β} {P : β → Prop} (h : Calm P p) : Still (G := G) M L (side (cells p)) := h.walk.mono fun _ _ u => u.1
variable (k : Kit G) (s : HiddenStore G)
theorem calm_own {x : Place} (h : x.1 ≠ 1) : Calm (fun _ => True) (s.own x) := by
  unfold HiddenStore.own; split
  all_goals first | exact ⟨h, fun _ => trivial⟩ | exact ⟨trivial, fun _ => trivial⟩
theorem calm_g (w y) : Calm (fun _ => True) (s.ask (.g w y)) := by
  simp only [HiddenStore.ask]; split
  · exact calm_own s (show (3 : Fin 4) ≠ 1 by decide)
  · split
    exacts [calm_own s (show (2 : Fin 4) ≠ 1 by decide), ⟨trivial, fun _ => trivial⟩]
theorem calm_kem (key y) : Calm (fun _ => True) (s.ask (.prf key (label "pair") y)) := by
  simp only [HiddenStore.ask, if_true]
  cases s.kemOf key y
  exacts [⟨rfl, fun _ => trivial⟩, calm_own s (show (0 : Fin 4) ≠ 1 by decide)]
theorem calm_kemAt (e y) : Calm (fun _ => True) (s.kemAt e y) := by
  rcases e with c | b
  · simp only [HiddenStore.kemAt, Sum.elim_inl]; split
    exacts [calm_kem .., ⟨show (0 : Fin 4) ≠ 1 by decide, fun _ => trivial⟩]
  · exact calm_kem ..

def Small (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.kems → c < s.cts.length) ∧ (∀ c, .inl c ∈ s.pairs → c < s.cts.length) ∧
  (∀ x ∈ s.made, x.1.1 < s.cts.length) ∧ ∀ e ∈ s.edges, e.1.1 < s.cts.length
/-- The state fits the list, and has at most n encapsulations. -/
def Good (n : ℕ) (s : HiddenStore G) (L : List (ℕ × Bytes)) : Prop := s.shownPairs = L ∧ NoOne s ∧ Small s ∧ s.cts.length ≤ n
theorem mem_getD {l : List (ℕ ⊕ Bytes)} {n c : ℕ} (e : l.getD n (.inr []) = .inl c) : .inl c ∈ l := by
  rw [List.getD] at e; cases h : l[n]? <;> rw [h] at e <;> cases e
  exact List.mem_of_getElem? h
variable {s} {n : ℕ}
theorem Good.up (h : Good n s L) {m : ℕ} (l : n ≤ m) : Good m s L := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans l⟩
theorem Good.note (h : Good n s L) (a x) : Good n (s.note a x) L := by unfold HiddenStore.note; dsimp only; split <;> exact h
theorem still_pair (h : Good n s L) (l : n ≤ M) {e} (m : ∀ c, e = .inl c → c < s.cts.length) (w ok y) : Still M L (pairS s e w ok y) := by
  rcases e with c | b
  exacts [⟨⟨h.1, h.2.1, ((m c rfl).trans_le h.2.2.2).trans_le l⟩, fun _ => rfl⟩, ⟨⟨h.1, h.2.1⟩, fun _ => rfl⟩]
theorem still_pairs (h : Good n s L) (l : n ≤ M) (i w ok y) : Still M L (pairS s (s.pairs.getD i (.inr [])) w ok y) :=
  still_pair h l (fun c e => h.2.2.1.2.1 c (mem_getD e)) ..
theorem still_named (h : Good n s L) (l : n ≤ M) (e) : Still M L (namedS s e) := by
  rcases e with c | b
  · show Still M L (nameS s c)
    unfold nameS
    cases o : s.made.find? (·.2 = c) with
    | none => exact ⟨trivial, fun _ => rfl⟩
    | some x => exact (still_pair h l (fun c e => Sum.inl.inj e ▸ h.2.2.1.2.2.1 x (List.mem_of_find?_eq_some o)) ..).map fun _ => rfl
  · rfl
theorem still_g (h : Good n s L) (l : n ≤ M) (e w y) : Still M L (gS s e w y) := (still_named h l e).bind fun _ => (calm_g s ..).still
theorem walk_fall (h : Good n s L) (l : n ≤ M) (a : Party G) : Walk M L (fallS s a) fun r L' => Good n r.2 L' := by
  have one {x : Place × Stated × ℕ} {t : HiddenStore G} (u : NoOne t) (v : x.1.1 ≠ 1) : ∀ y ∈ t.fixed ++ [x], y.1.1 ≠ 1 := fun y m =>
    (List.mem_append.1 m).elim (u y) fun m => List.mem_singleton.1 m ▸ v
  refine (walk_foldlM (J := Good n) (fun t L e m j => ?_) (b := fallen s a) h).bind fun t L j =>
    (walk_foldlM (J := Good n) (fun t L x _ j => ?_) j).bind fun t L j => (still_mapM (still_named j l) _).map fun _ => j
  · unfold showS; split
    · exact j
    · next u =>
      refine ⟨⟨j.1, ((h.2.2.1.2.2.2 e (List.mem_filter.1 m).1).trans_le h.2.2.2).trans_le l, j.1 ▸ u⟩, fun b => ?_⟩
      exact ⟨congrArg (· ++ [(e.1.1, b)]) j.1, one j.2.1 (show (0 : Fin 4) ≠ 1 by decide), j.2.2⟩
  · exact (still_mapM (still_named j l) _).bind fun _ _ => ⟨j.1, one j.2.1 (show (3 : Fin 4) ≠ 1 by decide), j.2.2⟩
theorem walk_gen (x : SecretCall G) (h : Good n s L) (l : n ≤ M) :
    Walk M L (gen k s x) fun r L' => Good (n + (!Sec.isOra x).toNat) r.2 L' := by
  have same (b : ℕ) : Good (n + b) s L := h.up (Nat.le_add_right ..)
  have add {l : List (ℕ ⊕ Bytes)} {e} {N} (a : ∀ c, .inl c ∈ l → c < N) (b : ∀ c, e = .inl c → c < N) : ∀ c, .inl c ∈ l ++ [e] → c < N :=
    fun c m => (List.mem_append.1 m).elim (a c) fun m => b c (List.mem_singleton.1 m).symm
  have calm {x : SecretCall G} {b} (u : Calm (fun r => Good (n + b) r.2 L) (s.answer k x)) :
      Walk (G := G) M L (side (cells (s.answer k x))) fun r L' => Good (n + b) r.2 L' := u.walk.mono fun _ _ v => v.1 ▸ v.2
  obtain ⟨h1, h2, ⟨a1, a2, a3, a4⟩, h4⟩ := id h
  cases x with
  | ask f =>
    refine Still.map ?_ fun _ => same _
    cases f with
    | prf key w y =>
      rw [askS]; split_ifs with u
      · exact ⟨⟨h1, h2⟩, fun _ => rfl⟩
      · rw [not_not.1 u]; exact (calm_kem ..).still
    | g => exact (calm_g ..).still
    | hash => exact ⟨trivial, fun _ => rfl⟩
  | hash => exact ⟨trivial, fun _ => same _⟩
  | hedge | source => exact same _
  | nonce => exact fun _ => (same _).note ..
  | seed => refine calm ?_; simp only [HiddenStore.answer]; refine Good.note ?_ ..; exact same _
  | enc e =>
    rcases e with e | e
    · refine calm ?_
      simp only [HiddenStore.answer]
      cases s.owner with
      | none => exact same _
      | some g =>
        intro m; refine Good.note ?_ ..
        split
        · refine ⟨h1, h2, ?_, by simp [Sec.isOra]; exact h4⟩
          simp only [Small, List.length_append, List.length_singleton]
          exact ⟨add (fun c m => (a1 c m).trans (Nat.lt_succ_self _)) fun c e => Sum.inl.inj e ▸ Nat.lt_succ_self _,
            fun c m => (a2 c m).trans (Nat.lt_succ_self _), fun c m => (a3 c m).trans (Nat.lt_succ_self _), fun c m => (a4 c m).trans (Nat.lt_succ_self _)⟩
        · exact same _
    · refine calm ?_; simp only [HiddenStore.answer]; intro m; refine Good.note ?_ ..
      exact ⟨h1, h2, ⟨add a1 nofun, a2, a3, a4⟩, (same _).2.2.2⟩
  | pair e ct i x y =>
    refine calm ?_
    have d : ∀ c, s.dec k e ct = .inl c → c < s.cts.length := fun c v => by
      unfold HiddenStore.dec at v
      cases f : s.cts.idxOf? (e, ct) <;> rw [f] at v <;> cases v
      exact (List.idxOf?_eq_some_iff.1 f).1
    simp only [HiddenStore.answer]
    split
    · exact Calm.bind (P := fun r => Good (n + 1) r L) ((calm_kemAt ..).bind fun _ _ => (calm_kemAt ..).bind fun _ _ =>
        ⟨h1, h2, ⟨a1, add a2 nofun, a3, a4⟩, (same _).2.2.2⟩) fun _ u => u
    · next a u =>
      have la : a < s.cts.length := by
        unfold HiddenStore.hiddenKem at u
        obtain ⟨v, -⟩ := Option.filter_eq_some_iff.1 u
        exact a1 a (mem_getD (Sum.getLeft?_eq_some_iff.1 v))
      split
      · exact ⟨h1, h2, ⟨a1, add a2 d, a3, a4⟩, (same _).2.2.2⟩
      · refine Calm.bind (P := fun r => Good (n + 1) r L) ((calm_kemAt ..).map fun _ =>
          ⟨h1, h2, ⟨a1, add a2 fun c v => Sum.inl.inj v ▸ la, a3, fun z m => ?_⟩, (same _).2.2.2⟩) fun _ u => u
        exact (List.mem_append.1 m).elim (a4 z) fun m => by rw [List.mem_singleton.1 m]; exact la
  | outside => exact calm ((calm_kemAt ..).map fun _ => same _)
  | run i y =>
    simp only [gen]; split
    · next u =>
      obtain ⟨c, e, u⟩ := u
      refine calm ?_
      simp only [HiddenStore.answer, e, if_neg u]
      exact ⟨h1, h2, ⟨a1, a2, fun z m => (List.mem_append.1 m).elim (a3 z) fun m => by rw [List.mem_singleton.1 m]; exact a2 _ (mem_getD e), a4⟩, (same _).2.2.2⟩
    · exact (still_pairs h l ..).map fun _ => same _
  | tag | check | onlinePad => exact (still_pairs h l ..).map fun _ => same _
  | commitHash => exact (still_g h l ..).map fun _ => same _
  | draws i x => simp only [gen]; cases x.input; exacts [same _, (still_g h l ..).map fun _ => same _]
  | dither | wide => exact (still_each fun _ => still_g h l ..).map fun _ => same _
  | disclose => exact (still_named h l _).map fun _ => same _
  | refused i x =>
    rcases x with x | ⟨y, b⟩
    · simp only [gen]; cases x.input; exacts [same _, (still_g h l ..).map fun _ => same _]
    · exact (still_pairs h l ..).map fun _ => same _
  | fall a => exact (walk_fall h l a).mono fun _ _ u => u.up (Nat.le_add_right ..)
end MoulinHelped.Adaptive.OnBytes.Linking.Hpair
