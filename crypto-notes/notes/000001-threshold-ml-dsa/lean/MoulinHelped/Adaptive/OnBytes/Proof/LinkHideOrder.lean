import Common.Hops.Proof.On
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideCells
/-! # Two steps at fixed tables: the order of reads in a fall, and reads that are not used -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {α β : Type} {M : ℕ} [NeZero M] (k : Kit G)

section Tools
variable {Q Z σ γ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_serve_congr {a b : (x : Q) → σ → Prog Z V (R x × σ)} (h : ∀ x t, fixed g (a x t) = fixed g (b x t)) (p : Prog Q R α) :
    ∀ t, fixed g (p.serve a t) = fixed g (p.serve b t) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q f ih => exact fun t => congrArg q.bind (funext fun c => ih c t)
  | ask x f ih =>
    intro t
    show fixed g (a x t >>= fun r => (f r.1).serve a r.2) = fixed g (b x t >>= fun r => (f r.1).serve b r.2)
    rw [Hop.fixed_bind, Hop.fixed_bind, h]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_congr {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) {f f' : α → Prog Z V β} (h : ∀ a, P a → fixed g (f a) = fixed g (f' a)) :
    fixed g (p >>= f) = fixed g (p >>= f') := by
  show fixed g (p.bind f) = fixed g (p.bind f')
  induction p with
  | ret a => exact h a l
  | draw q c ih => exact congrArg q.bind (funext fun b => ih b (l b))
  | ask z c ih => exact ih _ (l _)
theorem fixed_leaves {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rw [show fixed g (.ret a : Prog Z V α) = PMF.pure a from rfl, PMF.mem_support_pure_iff] at m; exact m ▸ l
  | draw q c ih =>
    intro b m
    obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih y (l y) b m
  | ask z c ih => exact ih _ (l _)
theorem leaves_foldlM {P : σ → Prop} {f : σ → γ → Prog Z V σ} (l : List γ) (h : ∀ s, P s → ∀ a ∈ l, Leaves P (f s a)) :
    ∀ s, P s → Leaves P (l.foldlM f s) := by
  induction l with
  | nil => exact fun _ u => u
  | cons a l ih =>
    intro s u; rw [List.foldlM_cons]
    exact leaves_bind (h s u a List.mem_cons_self) (ih fun s u b m => h s u b (List.mem_cons_of_mem _ m))
theorem via_foldlM (r : (x : Q) → Prog Z V (R x)) {f : σ → γ → Prog Q R σ} {f' : σ → γ → Prog Z V σ} (h : ∀ s a, (f s a).via r = f' s a)
    (l : List γ) : ∀ s, (l.foldlM f s).via r = l.foldlM f' s := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro s; rw [List.foldlM_cons, List.foldlM_cons, Hop.via_bind, h]; exact congrArg _ (funext ih)
theorem leaves_via_order {P : α → Prop} (r : (x : Q) → Prog Z V (R x)) {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q c ih => exact fun b => ih b (l b)
  | ask z c ih => exact leaves_bind (leaves_true _) fun y _ => ih y (l y)
end Tools

/-! ## The order of reads -/
section Order
variable {s s' : HiddenStore G} (g : (z : Cell ⊕ Names) → LA z)
theorem Kin.source (h : Kin s s') {n x} (m : ∀ c, .inl c ∈ x.items → Item s c) (c b) : Kin s (s'.showSource n x c b) :=
  ⟨h.names, h.made, h.shown, fun d ⟨y, u, w⟩ => (List.mem_or_eq_of_mem_set u).elim (fun u => h.items d ⟨y, u, w⟩) fun e => m d (by rw [e] at w; exact w),
    fun u p m => (List.mem_append.1 m).elim (h.plain u p) fun m => by rw [List.mem_singleton.1 m]; exact ⟨.inr rfl, _, rfl⟩⟩
/-- The bytes of name c at the table g. -/
def valueOf (s : HiddenStore G) (c : ℕ) : Bytes := (s.made.find? (·.2 = c)).elim (List.ofFn (n := 64) (g (.inr (.name c)))) fun x =>
  Stream.read (g (runAt x.1)) 0 64
theorem fixed_name (pl : Plain s') (e : s'.made = s.made) (c : ℕ) : fixed g (nameOf 5 s' c) = .pure (valueOf g s c) := by
  unfold nameOf valueOf; rw [e]
  cases s.made.find? (·.2 = c) with
  | none => rfl
  | some x =>
    rw [Option.elim_some, pairAt_eq (by decide), Sum.elim_inl, HiddenStore.own, pl.none (.inl rfl)]; rfl
theorem fixed_names (pl : Plain s') (e : s'.made = s.made) (l : List (ℕ ⊕ Bytes)) :
    fixed g (l.mapM (·.elim (nameOf 5 s') pure)) = .pure (l.map (·.elim (valueOf g s) id)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have one : fixed g (a.elim (nameOf 5 s') pure) = .pure (a.elim (valueOf g s) id) := by cases a; exacts [fixed_name g pl e _, rfl]
    rw [List.mapM_cons, Hop.fixed_bind, one, PMF.pure_bind, Hop.fixed_bind, ih, PMF.pure_bind]; rfl
theorem fixed_shows (pl : Plain s) (l : List ℕ) : ∀ D, fixed g ((l.foldlM showOne D).via (five s)) = .pure (D ++ l.map fun c => (c, valueOf g s c)) := by
  induction l with
  | nil => intro D; rw [List.map_nil, List.append_nil]; rfl
  | cons a l ih =>
    intro D
    rw [List.foldlM_cons, Hop.via_bind, Hop.fixed_bind, showOne, Hop.via_map, via_call, Hop.fixed_map, five, fixed_name g pl rfl, PMF.pure_map,
      PMF.pure_bind, ih, List.map_cons, List.append_assoc]; rfl
theorem bytes_value {l : List ℕ} (v : ℕ → Bytes) {e : ℕ ⊕ Bytes} (h : ∀ c, e = .inl c → c ∈ l) :
    bytesBy (l.map fun c => (c, v c)) e = e.elim v id := by
  cases e with
  | inr b => rfl
  | inl c =>
    replace h := h c rfl
    show ((l.map fun c => (c, v c)).lookup c).getD [] = v c
    induction l with
    | nil => cases h
    | cons a l ih =>
      rw [List.map_cons, List.lookup_cons]
      by_cases u : c = a
      · subst u; simp
      · rw [beq_false_of_ne u]; exact ih ((List.mem_cons.1 h).resolve_left u)
theorem leaves_pairs {Q : Type} {R : Q → Type} (l : List _) (h : Kin s s') : Leaves (Kin s) (l.foldlM (pairUp (Q := Q) (R := R)) s') :=
  leaves_foldlM l (fun t u e _ => by unfold pairUp; split; exacts [u, fun _ => u.trans (kin_pair ..)]) s' h
theorem item_of_call {h : Party G} {x} (m : x ∈ s.unopened h) (c) (u : .inl c ∈ x.1.items) : Item s c :=
  ⟨x.1, List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1, u⟩
theorem leaves_sources {Q : Type} {R : Q → Type} (D h) (u : Kin s s') : Leaves (Kin s) ((s.unopened h).foldlM (sourceUp (Q := Q) (R := R) D) s') :=
  leaves_foldlM _ (fun _ u _ m _ => u.source (item_of_call m) _ _) s' u
theorem fixed_sources (pl : Plain s) (D : List (ℕ × Bytes)) (l : List (Source G × ℕ)) (it : ∀ x ∈ l, ∀ c, .inl c ∈ x.1.items → Item s c)
    (hD : ∀ x ∈ l, ∀ e ∈ x.1.items, bytesBy D e = e.elim (valueOf g s) id) : ∀ s', Kin s s' →
    fixed g (l.foldlM (fun s x => do
      let b ← x.1.items.mapM (·.elim (nameOf 5 s) pure); (s.showSource x.2 x.1 · b.flatten) <$> fresh 64) s') = fixed g (l.foldlM (sourceUp D) s') := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro s' u
    have e : (x.1.items.map (·.elim (valueOf g s) id)).flatten = x.1.items.flatMap (bytesBy D) := by
      rw [List.flatMap_def]; exact congrArg _ (List.map_congr_left fun e m => (hD x List.mem_cons_self e m).symm)
    rw [List.foldlM_cons, List.foldlM_cons, LawfulMonad.bind_assoc, Hop.fixed_bind, fixed_names g (u.plain pl) u.made, PMF.pure_bind, e]
    exact fixed_congr g (P := Kin s) (p := sourceUp D s' x) (fun _ => u.source (it x List.mem_cons_self) _ _)
      (ih (fun y m => it y (List.mem_cons_of_mem _ m)) fun y m => hD y (List.mem_cons_of_mem _ m))
theorem mem_naming {h : Party G} {c} (m : .inl c ∈ (s.unopened h).flatMap (·.1.items) ++ ownedBy s.names s.namesOf h) : c ∈ s.naming h :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨_, m, rfl⟩)
theorem owners_pairs {Q : Type} {R : Q → Type} (l : List _) : Leaves (fun t : HiddenStore G => t.namesOf = s'.namesOf) (l.foldlM (pairUp (Q := Q) (R := R)) s') :=
  leaves_foldlM (P := fun t : HiddenStore G => t.namesOf = s'.namesOf) l (fun t u e _ => by unfold pairUp; split; exacts [u, fun _ => u]) s' rfl
theorem leaves_and {Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (a : Leaves P p) (b : Leaves P' p) : Leaves (fun x => P x ∧ P' x) p := by
  induction p with
  | ret a => exact ⟨a, b⟩
  | draw q c ih => exact fun y => ih y (a y) (b y)
  | ask z c ih => exact fun y => ih y (a y) (b y)
theorem fixed_fall (pl : Plain s) (h : Party G) : fixed g (fallAt 5 s h) = fixed g ((fun r => (r.1, r.2.1)) <$> (fallS s h).via (five s)) := by
  have up : (fun (s : HiddenStore G) (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) => if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else
      (fun b => if 5 < 3 then { s with shownPairs := s.shownPairs ++ [(e.1.1, b)] } else s.showPair e b) <$>
        if 5 < 4 then pairKey 5 s e.1.1 else fresh 64 : _ → _ → Lv _) = pairUp := rfl
  have v1 (s' e) : (pairUp s' e : Sv (HiddenStore G)).via (five s) = pairUp s' e := by unfold pairUp; split <;> rfl
  have v2 (D s' x) : (sourceUp D s' x : Sv (HiddenStore G)).via (five s) = sourceUp D s' x := rfl
  simp only [fallAt, fallS, Hop.via_bind, via_foldlM _ v1, via_foldlM _ (v2 _), _root_.map_bind, Hop.via_pure, map_pure]
  rw [up]
  refine fixed_congr g (leaves_and (leaves_pairs _ (kin_opening s h)) (owners_pairs (s' := opening s h) _)) fun s₂ ⟨u, o⟩ => ?_
  rw [Hop.fixed_bind g (Prog.via _ _), fixed_shows g pl, PMF.pure_bind, List.nil_append, Hop.fixed_bind,
    fixed_sources g pl ((s.naming h).map fun c => (c, valueOf g s c)) _ (fun x m => item_of_call m)
      (fun x m e w => bytes_value _ fun c q => mem_naming (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, m, q ▸ w⟩))) s₂ u, ← Hop.fixed_bind]
  refine fixed_congr g (leaves_and (leaves_sources _ h u) (leaves_foldlM (P := fun t : HiddenStore G => t.namesOf = s.namesOf) (f := sourceUp _) _
    (fun _ w _ _ _ => w) s₂ o)) fun s₃ ⟨u₃, o₃⟩ => ?_
  rw [Hop.fixed_map, fixed_names g (u₃.plain pl) u₃.made, PMF.pure_map, u₃.names, o₃, Hop.fixed_pure]
  congr 3
  exact List.map_congr_left fun e m => (bytes_value _ fun c q => mem_naming (List.mem_append_right _ (q ▸ m))).symm
theorem leaves_fall (h : Party G) : Leaves (fun r => Kin s r.2.1) (fallS s h) :=
  leaves_bind (leaves_pairs _ (kin_opening s h)) fun _ u => leaves_bind (leaves_true _) fun D _ => leaves_bind (leaves_sources D h u) fun _ w => w
theorem leaves_levelP (v : Sound s) (sh : s.disclosed = []) (x : SecretCall G) : Leaves (fun r => Sound r.2 ∧ r.2.disclosed = []) (levelP k s x) := by
  by_cases f : IsFall x
  · cases x <;> try exact f.elim
    exact leaves_bind (leaves_via_order _ (leaves_fall _)) fun r u => ⟨u.sound v, u.shown.trans sh⟩
  rw [levelP_rest k s f]
  cases o : op s x with
  | some p => rw [level_five k s o sh]; exact leaves_map _ fun _ => ⟨v, sh⟩
  | none =>
    have := leaves_bind (next_level k s o f) (P' := fun r => Sound r.2 ∧ r.2.disclosed = []) (f := pure) fun r n => ⟨(v.next n).1, n.1.trans sh⟩
    rwa [bind_pure] at this
theorem fixed_level (v : Sound s) (x : SecretCall G) : fixed g (level k 5 s x) = fixed g (levelP k s x) := by
  by_cases f : IsFall x
  · cases x <;> try exact f.elim
    exact fixed_fall g v.plain _
  rw [levelP_rest k s f]
end Order
instance countLA : ∀ z, Countable (LA z)
  | .inl (.pub (.hash _)) | .inl (.pub (.g ..)) | .inl (.pub (.prf ..)) | .inl (.own _) | .inl (.dither ..) | .inl (.wide ..)
  | .inr (.pair _) | .inr (.name _) => Finite.to_countable
omit [NeZero M] in
theorem order_le (C : Caller G) : (lvl k 5).chance C ≤ (lvlP k).chance C := by
  refine on_le νL (fun _ σ τ => σ = τ ∧ Sound σ.1 ∧ σ.1.disclosed = []) (fun g F F' h => ?_) (fun g x σ τ F F' r h => ?_) (fun g a σ τ r => by rw [r.1]) C
  · refine avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩
    exact fixed_leaves g (P := fun y : _ × HiddenStore G × Log => Sound y.2.1 ∧ y.2.1.disclosed = []) (fun x => ⟨sound_first x, rfl⟩) y m
  · obtain ⟨rfl, v, sh⟩ := r
    rw [noted, noted, Hop.fixed_map, Hop.fixed_map, fixed_level k g v, Hop.avg_map, Hop.avg_map]
    exact avg_le_avg fun y m => h _ _ _ ⟨rfl, fixed_leaves g (leaves_levelP k v sh x) y m⟩

/-! ## Reads that are not used -/
instance countBA : ∀ z, Countable (BA M z)
  | .inl z => countLA z | .inr (.base ..) | .inr (.own ..) | .inr (.name _) => Finite.to_countable
theorem fixed_boxed (g : (z : (Cell ⊕ Names) ⊕ KC M) → BA M z) (s : HiddenStore G) (p : Sv α) (t) :
    fixed g ((p.via (boxed true s)).serve (early M) t) = fixed g ((p.via (boxed false s)).serve (early M) t) := by
  rw [serve_via, serve_via]
  refine fixed_serve_congr g (fun x t => ?_) p t
  have ex (c) {γ : Type} (q : Kp M γ) : fixed g ((extra true s c >>= fun _ => q).serve (early M) t) = fixed g ((extra false s c >>= fun _ => q).serve (early M) t) := by
    unfold extra; cases s.made.find? (·.2 = c) <;> rfl
  cases x with
  | g w y => rfl
  | «at» c w y ok => exact ex _ _
  | «show» c => exact ex _ _
theorem fixed_host (g : (z : (Cell ⊕ Names) ⊕ KC M) → BA M z) (x : SecretCall G) (τ) :
    fixed g (Law.nest (host true k) (early M) x τ) = fixed g (Law.nest (host false k) (early M) x τ) := by
  by_cases f : IsFall x
  · cases x <;> try exact f.elim
    simp only [Law.nest, host, serve_map, Hop.fixed_map, fixed_boxed]
  simp only [Law.nest, host_rest _ k f, rest]
  cases op τ.1.1.1 x with
  | none => rfl
  | some p => simp only [Option.elim_some, serve_map, Hop.fixed_map, fixed_boxed]
theorem tail_le (C : Caller G) : (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M true k).run C) ≤
    (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M false k).run C) := by
  rw [early_eq, Hop.box, comp_on, comp_on]
  refine on_le (νB M) (fun _ σ τ => σ = τ) (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x σ τ F F' r h => ?_)
    (fun g a σ τ r => by rw [r]; exact le_rfl) C
  subst r
  exact (congrArg (avg · F) (fixed_host k g x σ)).trans_le (avg_le_avg fun y _ => h _ _ _ rfl)
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
