import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Desk
import Cost.Proof.Nilas.Cells
/-! # Steps of the simulation on a desk' -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure)
open Cost.Nilas.Core (table_put)
open Cost.Short (ev_fst ev_up ev_both)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type}

abbrev Both (V : View F) := Shown V.G × DrawnAt V.G
abbrev LowP (V : View F) := Prog (ToSigner V.G ⊕ Side V.G) (LowsAt V.G)
/-- A step of the simulation, with the drawn values in the state. -/
def lift' (m : RangeKeys.Sim V.G α) (s : Both V) : LowP V (α × Both V) := (fun r => (r.1.1, r.1.2, r.2)) <$> (m s.1).serve held s.2
theorem lift_pure (a : α) (s : Both V) : lift' (pure a) s = pure (a, s) := rfl
theorem lift_bind (m : RangeKeys.Sim V.G α) (f : α → RangeKeys.Sim V.G β) (s : Both V) : lift' (m >>= f) s = lift' m s >>= fun r => lift' (f r.1) r.2 := by
  change _ <$> (m s.1 >>= fun r => f r.1 r.2).serve held s.2 = _
  simp only [lift', Common.serve_seq, _root_.map_bind, bind_map_left]
theorem lift_map (f : α → β) (m : RangeKeys.Sim V.G α) (s : Both V) : lift' (f <$> m) s = (fun r => (f r.1, r.2)) <$> lift' m s := by
  rw [← bind_pure_comp, lift_bind, ← bind_pure_comp]; rfl
theorem lift_get (f : Shown V.G → RangeKeys.Sim V.G β) (s : Both V) : lift' (get >>= f) s = lift' (f s.1) s := rfl
theorem lift_low (x : ToSigner V.G ⊕ Own V.G) (s : Both V) :
    lift' (StateT.lift (call x)) s = (fun r => (r.1, s.1, r.2)) <$> held x s.2 := by
  change _ <$> (call x >>= fun a => pure (a, s.1)).serve held s.2 = _
  simp only [bind_pure_comp, Common.serve_map, Common.serve_call, Functor.map_map]
theorem each_fold {M : Type → Type 1} [Monad M] [LawfulMonad M] : ∀ (n : ℕ) (f : Fin n → M β) (g : Fin n → β),
    each n f = (List.finRange n).foldlM (fun g i => update g i <$> f i) g
  | 0, f, g => by simp [each, Subsingleton.elim Fin.elim0 g]
  | n + 1, f, g => by
    have key (a : β) : ∀ (l : List (Fin n)) (h : Fin n → β), (l.map Fin.succ).foldlM (fun (g : Fin (n + 1) → β) i => update g i <$> f i) (Fin.cons a h) =
        (Fin.cons a : _ → _ → β) <$> l.foldlM (fun g i => update g i <$> f i.succ) h := fun l => by
      induction l with
      | nil => intro h; simp
      | cons i l ih => intro h; simp only [List.map_cons, List.foldlM_cons, bind_map_left, _root_.map_bind, ← Fin.cons_update, ih]
    rw [each, List.finRange_succ, List.foldlM_cons, bind_map_left]
    refine congrArg _ (funext fun a => ?_)
    rw [show update g 0 a = Fin.cons a (Fin.tail g) by rw [← Fin.update_cons_zero (g 0), Fin.cons_self_tail], key, each_fold n _ (Fin.tail g), bind_pure_comp]
theorem lift_fold {γ : Type} (f : β → γ → RangeKeys.Sim V.G β) : ∀ (l : List γ) (b : β) (s : Both V),
    lift' (l.foldlM f b) s = l.foldlM (fun (y : β × Both V) x => lift' (f y.1 x) y.2) (b, s)
  | [], _, _ => rfl
  | x :: l, b, s => by simp only [List.foldlM_cons, lift_bind, lift_fold f l]

/-! ## The desk' -/
/-- The Lagrange weights of the point 0 and of the parties in `E`, at each party. -/
def weights (E : Fin V.G.f ↪ Party V.G) (l : Party V.G) : Fq × (Fin V.G.f → Fq) :=
  let w (o : Option (Fin V.G.f)) := ∏ o' ∈ univ.erase o, (((l.val + 1 : ℕ) : Fq) - node E o') / (node E o - node E o')
  (w none, fun k => w (some k))
abbrev weighed (f : ℕ) : Rep (Fq × (Fin f → Fq)) := both (sized (wd q)) (table (sized (wd q)))
def drawn : Rep (DrawnAt V.G) := fun T w => ∀ e, w.get (code (0, e)).path = code (T (.sealed e)) ∧ w.get (code (1, e)).path = code (T (.points e)) ∧
  w.get (code (2, e)).path = code (T (.vec e)) ∧ ∀ x ∈ T (.vec e), Little 24 x
/-- What does not change: the weights, a value for the caller and the matrix. -/
structure Fixed (K : Keying V.G) where (E : Fin V.G.f ↪ Party V.G) (A : Mat) (keys : Val) (γ m : ℕ) (t₀ : Val)
def fixedBy (X : Fixed K) (w : Val) : Prop := table (weighed V.G.f) (weights X.E) w.fst ∧ w.snd.fst = X.keys ∧
  w.snd.snd.fst = code X.A ∧ mat X.A w.snd.snd.snd
def desk' (X : Fixed K) : Rep (Both V) := fun s w => w = pair w.fst w.snd ∧ cellsBy K s w.fst ∧ table asCode s.1 w.snd.fst ∧ drawn s.2 w.snd.snd.fst ∧
  fixedBy X w.snd.snd.snd
def At (X : Fixed K) (i : ℕ) : Rep (Both V) := fun s w => desk' X s w ∧ (cellTable F.r.b).Writes keyBits X.t₀ w.fst (i * 2 ^ 19)
abbrev J (X : Fixed K) := lowAt V.G X.γ X.m
/-- On (v, the desk') the code plays `m` in `n` steps and shows at most `j` lots. -/
def Acts (X : Fixed K) (v : Val) (m : RangeKeys.Sim V.G α) (r : Rep α) (c : Code) (n j : ℕ) : Prop := ∀ s w i, At X i s w →
  Ex lib 0 (J X) (pair v w) (lift' m s) (fun y z => r y.1 z.fst ∧ At X (i + j) y.2 z.snd ∧ (j = 0 → y.2.1 = s.1)) c n
variable {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}
theorem At.mono {i i' s w} (h : At X i s w) (e : i ≤ i') : At X i' s w :=
  let ⟨K, a, b⟩ := h.2; ⟨h.1, K, a, b.trans (Nat.mul_le_mul_right _ e)⟩
theorem Acts.mono {m : RangeKeys.Sim V.G α} {r₁ : Rep α} (h : Acts X v m r c n j) (hr : ∀ a w, r a w → r₁ a w) (e : n ≤ n') (e' : j ≤ j') : Acts X v m r₁ c n' j' :=
  fun s w i u => (h s w i u).mono (fun _ _ p => ⟨hr _ _ p.1, p.2.1.mono (by omega), fun z => p.2.2 (by omega)⟩) e
theorem Acts.le {m : RangeKeys.Sim V.G α} (h : Acts X v m r c n j) (e : n ≤ n') (e' : j ≤ j') : Acts X v m r c n' j' := h.mono (fun _ _ => id) e e'
/-- A value from the input and the desk'. -/
theorem acts_read {f : Shown V.G → α} (h : ∀ s w, desk' X s w → Ev lib (pair v w) (f s.1) r c n) :
    Acts X v (get >>= fun K => pure (f K)) r (.pair c .snd) (n + 2) 0 := fun s w i u =>
  ex_pure (((h s w u.1).two (ev_snd (r := fun _ z => z = w) (x := ()) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e p'; exact ⟨p, u, fun _ => rfl⟩)
theorem acts_desk {x : α} (h : ∀ s w, desk' X s w → Ev lib (pair v w) x r c n) : Acts X v (pure x) r (.pair c .snd) (n + 2) 0 := acts_read (f := fun _ => x) h
theorem acts_pure {x : α} (h : Ev lib v x r c n) : Acts X v (pure x) r (.pair (.comp c .fst) .snd) (n + 4) 0 := acts_desk fun _ _ _ => ev_up h
abbrev onward (c c' : Code) : Code := .comp (.comp c' (.pair (.pair (.comp .fst .fst) (.comp .fst .snd)) (.comp .snd .snd))) (.pair .id c)
theorem Acts.bind {m : RangeKeys.Sim V.G α} {f : α → RangeKeys.Sim V.G β} (h : Acts X v m r c n j)
    (h' : ∀ z : Held r, Acts X (pair v z.w) (f z.a) r' c' n' j') : Acts X v (m >>= f) r' (onward c c') (n + n' + 16) (j + j') := fun s w i u => by
  rw [lift_bind]
  refine (ex_then (h s w i u) fun z => (((h' ⟨_, _, z.ok.1⟩ _ _ _ z.ok.2.1).after (k := 11) rfl).mono (fun y t p =>
    ⟨p.1, Nat.add_assoc i j j' ▸ p.2.1, fun e => (p.2.2 (by omega)).trans (z.ok.2.2 (by omega))⟩) le_rfl)).mono (fun _ _ => id) (by omega)
theorem Acts.map {m : RangeKeys.Sim V.G α} {f : α → β} (h : Acts X v m r c n j) (h' : ∀ z : Held r, Ev lib (pair v z.w) (f z.a) r' c' n') :
    Acts X v (f <$> m) r' (onward c (.pair (.comp c' .fst) .snd)) (n + n' + 20) j := by
  rw [← bind_pure_comp]; exact (h.bind (f := fun a => pure (f a)) fun z => acts_pure (h' z)).le (by omega) le_rfl
theorem Acts.from {x : α} {m : RangeKeys.Sim V.G β} (h : Ev lib v x r c n) (h' : ∀ u, r x u → Acts X u m r' c' n' j) :
    Acts X v m r' (.comp c' (.pair (.comp c .fst) .snd)) (n + n' + 5) j := fun s w i u =>
  (Ex.from ((ev_up h).two (ev_snd (r := fun _ z => z = w) (x := ()) rfl)) fun _ ⟨a, _, e, p, p'⟩ => by subst e p'; exact h' a p s _ i u).mono
    (fun _ _ => id) (by omega)
theorem Acts.on [Data α] {x : α} {m : RangeKeys.Sim V.G β} (h : Ev lib v x asCode c n) (h' : Acts X (code x) m r' c' n' j) :
    Acts X v m r' (.comp c' (.pair (.comp c .fst) .snd)) (n + n' + 5) j := Acts.from h fun _ p => by rw [show _ = code x from p]; exact h'
theorem Acts.keep {x : α} {m : RangeKeys.Sim V.G β} (h : Ev lib v x r c n) (h' : ∀ u, r x u → Acts X (pair v u) m r' c' n' j) :
    Acts X v m r' (.comp c' (.pair (.comp (.pair .id c) .fst) .snd)) (n + n' + 7) j :=
  (Acts.from ((ev_id (r := fun (_ : Unit) u => u = v) (x := ()) rfl).two h) fun t ⟨_, u, e, a, b⟩ => by rw [e, a]; exact h' u b).le (by omega) le_rfl
theorem Acts.up {m : RangeKeys.Sim V.G β} {u : Val} {k : ℕ} (h : Acts X u m r' c' n' j) (c : Code) (e : run lib c v = pure (u, k)) :
    Acts X v m r' (.comp c' (.pair (.comp c .fst) .snd)) (k + n' + 5) j :=
  Acts.from (x := ()) (r := fun _ z => z = u) ⟨_, _, e, rfl, le_rfl⟩ fun _ p => p ▸ h
theorem Acts.ite {p : Prop} {_ : Decidable p} {m m' : RangeKeys.Sim V.G α} (h : Ev lib v p (sized b) c n) (h' : p → Acts X v m r c' n' j)
    (h'' : ¬ p → Acts X v m' r c'' n' j) : Acts X v (if p then m else m') r (.ite (.comp c .fst) c' c'') (n + n' + 3) j := fun s w i u => by
  rw [apply_ite (lift' · s)]
  exact (ex_if (ev_up h) (fun e => h' e s w i u) fun e => h'' e s w i u).mono (fun _ _ => id) (by omega)
theorem up_of {k N : ℕ} (h : k ≤ N) (E : Library) (v : Val) : Up E v k N (.num k) (wd N) :=
  ⟨⟨_, _, rfl, ⟨rfl, h⟩, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size h)⟩⟩
theorem sized_num {k N : ℕ} (h : k ≤ N) : Sized (.num k) (wd N) := ⟨wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size h)⟩
theorem places_made (k : ℕ) (hk : k ≤ 128) : Made 200 fun c => ∀ E v, Ev E v (List.finRange k) (many (sized 9) 128) c 30000 := by
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun E v => ?_, ?_⟩
  · have := up_of hk E
    exact Ev.mono (r := many (sized _) 128) inferInstance (fun _ u => many_mono (fun _ _ p => sized_le (by decide +kernel) p) u u.1) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev eachCode (k : ℕ) (hk : k ≤ 128) (c : Code) : Code := foldCode (places_made k hk).code (.pair (.num 0) .snd)
  (.comp (.pair (ap .put (.comp .fst (.comp .snd (.comp .fst .fst))) (.pair (.comp .snd .fst) (.comp .fst .snd))) (.comp .snd .snd))
    (.pair .id (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd (.comp .snd .fst))))))
theorem Acts.each {k N : ℕ} (hk : k ≤ 128) (hN : k ≤ N) {f : Fin k → RangeKeys.Sim V.G α} {d : α} (hd : r d (num 0))
    (h : ∀ (i : Fin k) u, sized 9 i u → Acts X (pair v u) (f i) r c n j) :
    Acts X v (each k f) (table r) (eachCode k hk c) (N * (n + 100) + 31000) (N * j) := fun s w i u => by
  rw [each_fold k f fun _ => d, lift_fold]
  have L : Ev lib (pair v w) (List.finRange k) (many (sized 9) k) (places_made k hk).code 30000 :=
    ((places_made k hk).spec lib _).as fun _ p => ⟨by simp, p.2⟩
  have s8 : k.size ≤ 8 := Nat.size_le.2 (by omega)
  refine (Ex.fold (fun a (y : (Fin k → α) × Both V) z => table r y.1 z.fst ∧ At X (i + (k - a) * j) y.2 z.snd ∧ (j = 0 ∨ k = 0 → y.2.1 = s.1)) L
    (c' := .pair (.num 0) .snd) (n' := 3) ⟨_, _, rfl, ⟨fun _ => (get_zero _).symm ▸ hd, by simpa [Val.snd] using u, fun _ => rfl⟩, le_rfl⟩ (n'' := n + 60) fun a ha y z => ?_).mono
    (fun y z p => ⟨p.1, p.2.1.mono (by have := Nat.mul_le_mul_right j hN; simp only [Nat.sub_zero]; omega), fun e => p.2.2 (by
      rcases Nat.mul_eq_zero.1 e with e | e; exacts [.inr (by omega), .inl e])⟩)
    (by have := Nat.mul_le_mul hN (show n + 60 + k.size + 23 ≤ n + 100 by omega); omega)
  rw [lift_map]
  have one := (h z.a z.w z.ok y.a.2 y.w.snd _ y.ok.2.1).after (v := pair (pair (pair v w) y.w) z.w)
    (c' := .pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd (.comp .snd .fst))) (k := 13) rfl
  rw [List.length_finRange] at ha
  refine (Ex.mapBy (m' := 40) (r' := fun (y : (Fin k → α) × Both V) z => table r y.1 z.fst ∧ At X (i + (k - a) * j) y.2 z.snd ∧ (j = 0 ∨ k = 0 → y.2.1 = s.1))
    one fun t => ⟨pair (y.w.fst.put z.w.path t.w.fst) t.w.snd, 7 + (3 + 3 + 1) + 1 + 2 * z.w.size + 1 + 3 + 1, rfl,
      ⟨by rw [z.ok.1]; exact table_put y.ok.1 t.ok.1, t.ok.2.1.mono (by rw [show k - a = k - (a + 1) + 1 by omega, Nat.succ_mul]; omega),
        fun e => (t.ok.2.2 (by omega)).trans (y.ok.2.2 e)⟩, by have := z.ok.2; omega⟩).mono (fun _ _ => id) (by omega)
end Cost.Range
