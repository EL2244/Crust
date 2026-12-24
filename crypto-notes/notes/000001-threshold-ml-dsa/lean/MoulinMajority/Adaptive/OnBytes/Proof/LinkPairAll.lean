import MoulinMajority.Adaptive.OnBytes.Proof.LinkPairFall
/-! # Pair keys become uniform -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Name
open MoulinMajority.Linking.Pair (xor_back of_known avg_any)
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {t : HiddenStore G} {φ : Fix} {g : Log} {β γ : Type}

theorem cells_map (f : β → γ) (p : Sh β) : cells (f <$> p) = f <$> cells p := Hop.via_map ..
theorem cells_bind (p : Sh β) (f : β → Sh γ) : cells (p >>= f) = cells p >>= fun a => cells (f a) := Hop.via_bind ..
theorem note_fx (n x) : (fx t φ).note n x = fx (t.note n x) φ := by unfold HiddenStore.note; dsimp only; split_ifs <;> rfl
theorem note_of {s s' : HiddenStore G} (e : s' = fx s φ) (n x) : s'.note n x = fx (s.note n x) φ := e ▸ note_fx ..
theorem note_view (n x) : view (t.note n x) = view t := by unfold HiddenStore.note; dsimp only; split_ifs <;> rfl
theorem note_cts (n x) : (t.note n x).cts = t.cts := by unfold HiddenStore.note; dsimp only; split_ifs <;> rfl
theorem log_fx (x : SecretCall G) (r : x.Reply) : g.note k (fx t φ) x r = g.note k t x r := by cases x <;> rfl
def Mutual (t : HiddenStore G) (a : ℕ) (b : ℕ ⊕ Bytes) (x y : List Bytes) : Prop := ∃ c, b = .inl c ∧ c ∉ t.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ t.edges
theorem pair_open (L) {n} (e : t.hiddenKem n = none) (i ct x y) : level k L t (.pair i ct n x y) =
    cells (t.kemAt (t.kems.getD n (.inr [])) x) >>= fun u => (fun v => (t.pairs.length, { t with
      pairsOf := t.pairsOf ++ [some i], pairs := t.pairs ++ [.inr (xor64 u v)] })) <$> cells (t.kemAt (t.dec k i ct) y) := by
  show cells (_ <$> match t.hiddenKem n with | none => _ | some a => _) = _
  rw [e, cells_map]; dsimp only
  rw [cells_bind, _root_.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [cells_bind, _root_.map_bind]; rfl
theorem pair_old (L) {n a} (e : t.hiddenKem n = some a) (i ct x y) (m : Mutual t a (t.dec k i ct) x y) : level k L t (.pair i ct n x y) =
    pure (t.pairs.length, { t with pairsOf := t.pairsOf ++ [some i], pairs := t.pairs ++ [t.dec k i ct] }) := by
  show cells (_ <$> match t.hiddenKem n with | none => _ | some a => _) = _
  rw [e]; dsimp only; unfold Mutual at m; rw [if_pos m]; rfl
def added (t : HiddenStore G) (i : Party G) (a : ℕ) (b : ℕ ⊕ Bytes) (x y v : Bytes) : HiddenStore G := { t with
  pairsOf := t.pairsOf ++ [some i], pairs := t.pairs ++ [.inl a], edges := t.edges ++ [((a, x), b, y)], halves := t.halves ++ [(a, v)] }
theorem pair_new (L) {n a} (e : t.hiddenKem n = some a) (i ct x y) (m : ¬ Mutual t a (t.dec k i ct) x y) : level k L t (.pair i ct n x y) =
    (fun v => (t.pairs.length, added t i a (t.dec k i ct) (encode x) (encode y) (v.read 0 64))) <$> cells (t.kemAt (t.dec k i ct) y) := by
  show cells (_ <$> match t.hiddenKem n with | none => _ | some a => _) = _
  rw [e]; dsimp only; unfold Mutual at m; rw [if_neg m, cells_map, cells_map, Functor.map_map]; rfl
theorem enc_host (L) (i : Party G) : level k L t (.enc (.inl i)) = t.owner.elim (pure (none, t)) fun j => (fun m : MoulinMajority.Coins =>
    let y := k.K.enc (k.K.gen (t.seeds i)).1 m
    let r := if t.May k j i then (some (y.1, t.kems.length), { t with
      kems := t.kems ++ [.inl t.cts.length], cts := t.cts ++ [(i, y.1)], caps := t.caps ++ [(j, List.ofFn y.2)] }) else (none, t)
    (r.1, r.2.note 32 (.inr (List.ofFn m)))) <$> sample (unif MoulinMajority.Coins) := by
  show cells (t.owner.elim _ _) = _
  cases t.owner <;> rfl
theorem enc_key (L) (key) : level k L t (.enc (.inr key)) = (fun m : MoulinMajority.Coins => let y := k.K.enc key m
    (some (y.1, t.kems.length), HiddenStore.note { t with kems := t.kems ++ [.inr (List.ofFn y.2)] } 32 (.inr (List.ofFn m)))) <$> sample (unif _) := rfl
theorem nonce_eq (L) : level k L t .nonce = (fun x => (x, t.note 64 (.inr x))) <$> fresh 64 := rfl
theorem seed_eq (L) : level k L t .seed = pure (t.names.length, HiddenStore.note { t with
    names := t.names ++ [.inl t.names.length], namesOf := t.namesOf ++ [t.owner] } 64 (.inl t.names.length)) := rfl
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (m : ∀ b, P b → P' b) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_bind h m
theorem run_hidden (L) {n c} (e : t.pairs.getD n (.inr []) = .inl c) (m : c ∉ t.shownPairs.map (·.1)) (y) : level k L t (.run n y) =
    let e := (t.made.lookup (c, encode y)).getD t.names.length
    pure (t.names.length, { t with namesOf := t.namesOf ++ [t.pairsOf.getD n none], names := t.names ++ [.inl e], made := t.made ++ [((c, encode y), e)] }) := by
  unfold level; dsimp only; rw [if_pos ⟨c, e, m⟩]
  show cells (_ <$> match t.pairs.getD n (.inr []) with | .inr b => _ | .inl c => _) = _
  rw [e]; dsimp only; rw [if_neg m]; rfl

theorem level_cts (x : SecretCall G) : Leaves (fun r => t.cts <+: r.2.cts) (level k 2 t x) := by
  have r : t.cts <+: t.cts := List.prefix_rfl
  cases x with
  | enc i =>
    cases i with
    | inr key => rw [enc_key]; exact leaves_map _ fun _ => by dsimp only; rw [note_cts]
    | inl i =>
      rw [enc_host]; cases t.owner with
      | none => exact r
      | some j => refine leaves_map _ fun m => ?_; dsimp only; rw [note_cts]; split_ifs; exacts [List.prefix_append .., r]
  | pair i ct n x y =>
    cases e : t.hiddenKem n with
    | none => rw [pair_open 2 e]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => r
    | some a =>
      by_cases m : Mutual t a (t.dec k i ct) x y
      · rw [pair_old 2 e i ct x y m]; exact r
      · rw [pair_new 2 e i ct x y m]; exact leaves_map _ fun _ => r
  | outside i ct y => rw [show level k 2 t (.outside i ct y) = _ from cells_map ..]; exact leaves_map _ fun _ => r
  | run n y =>
    by_cases m : ∃ c, t.pairs.getD n (.inr []) = .inl c ∧ c ∉ t.shownPairs.map (·.1)
    · obtain ⟨c, e, m⟩ := m; rw [run_hidden 2 e m]; exact r
    · unfold level; dsimp only; rw [if_neg m]; exact leaves_map _ fun _ => r
  | draws n x => unfold level; dsimp only; cases x.input; exacts [r, leaves_map _ fun _ => r]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · unfold level; dsimp only; cases x.input; exacts [r, leaves_map _ fun _ => r]
    · exact leaves_map _ fun _ => r
  | hash y => exact fun _ => r
  | hedge y n => exact r
  | source i => exact r
  | nonce => rw [nonce_eq]; exact leaves_map _ fun _ => by dsimp only; rw [note_cts]
  | seed => rw [seed_eq]; show _ <+: _; dsimp only; rw [note_cts]
  | fall i a b => exact leaves_mono (fall_cts 2 t i) fun _ e => e ▸ r
  | _ => exact leaves_map _ fun _ => r
theorem open_tried (b y) : (g.open t b y).tried = g.tried := by unfold Log.open; cases b.getLeft?.filter (· ∉ t.shownKems) <;> rfl
theorem note_tried (x : SecretCall G) (r : x.Reply) : g.tried ⊆ (g.note k t x r).tried := by
  have w (g' : Log) (e : g'.tried = g.tried) (b) (i : Party G) (ct) : g.tried ⊆ (g'.try b i ct).tried := by
    unfold Log.try; dsimp only; rw [e]; split_ifs; exacts [List.subset_append_left .., List.Subset.refl _]
  cases x <;> try exact List.Subset.refl _
  · refine w _ ?_ ..
    split
    · exact open_tried ..
    · split_ifs; exacts [rfl, open_tried ..]
  · exact w _ (open_tried ..) ..
theorem note_calm (n : ¬ g.Fine t) (u : g.bad = false) (x : SecretCall G) (r : x.Reply) : (g.note k t x r).bad = false := by
  have o (b y) : (g.open t b y).bad = false := by unfold Log.open; cases b.getLeft?.filter (· ∉ t.shownKems) <;> simp [u, n]
  cases x <;> try exact u
  · unfold Log.note Log.try; dsimp only; split
    · exact o ..
    · split_ifs <;> simp [u, n, o]
  · exact o ..
theorem note_bad (u : g.bad = true) (x : SecretCall G) (r : x.Reply) : (g.note k t x r).bad = true := by
  have o (b y) : (g.open t b y).bad = true := by unfold Log.open; cases b.getLeft?.filter (· ∉ t.shownKems) <;> simp [u]
  cases x <;> try exact u
  · unfold Log.note Log.try; dsimp only; split
    · exact o ..
    · split_ifs <;> simp [u, o]
  · exact o ..
theorem lost (x : SecretCall G) (σ : HiddenStore G × Log) (u : ¬ σ.2.Fine σ.1 ∧ σ.2.bad = false) :
    Leaves (fun r => ¬ r.2.2.Fine r.2.1 ∧ r.2.2.bad = false) (noted k (level k 2) x σ) :=
  leaves_bind (level_cts x) fun r p => ⟨fun n => u.1 ⟨n.1.sublist p.sublist, fun z m o => n.2 z (p.subset m) (note_tried x r.1 o)⟩, note_calm u.1 u.2 x r.1⟩
theorem won (x : SecretCall G) (σ : HiddenStore G × Log) (u : σ.2.bad = true) : Leaves (fun r => r.2.2.bad = true) (noted k (level k 3) x σ) :=
  leaves_map _ fun r => note_bad u x r.1

def Post (k : Kit G) (t₀ : HiddenStore G) (g : Log) (x : SecretCall G) (b : x.Reply × HiddenStore G) (T : TR) (b' : x.Reply × HiddenStore G) (T' : TR) : Prop :=
  (b.1 = b'.1 ∧ ∃ φ, b'.2 = fx b.2 φ ∧ Sym b.2 φ [] ∧ At b.2 (Used b.2 (g.note k t₀ x b.1)) T T') ∨ (g.note k t₀ x b'.1).bad = true
theorem usedK (g : Log) (p : ℕ × Bytes) (m : p.1 ∈ t.shownKems) : Used t g p := .inr (.inr m)
variable (h : Sym t φ []) (fine : g.Fine t) {T T' : TR} (u : At t (Used t g) T T')
include h fine u
theorem opened (b : ℕ ⊕ Bytes) (y : List Bytes) : (g.open t b y).bad = true ∨
    At t (Used t (g.open t b y)) T T' ∧ Tw t (Used t (g.open t b y)) (cells (t.kemAt b y)) (cells ((fx t φ).kemAt b y)) ∧
      ∀ p ∈ (g.open t b y).opened, p ∈ g.opened ∨ (.inl p.1, p.2) = (b, encode y) := by
  by_cases e : ∃ c, b = .inl c ∧ c ∉ t.shownKems
  · obtain ⟨c, rfl, n⟩ := e
    have q : g.open t (.inl c) y = { g with opened := g.opened ++ [(c, encode y)], bad := g.bad || (decide (g.Fine t) && decide ((c, encode y) ∈ t.edges.map (·.1))) } := by
      unfold Log.open; simp only [Sum.getLeft?_inl, Option.filter, n, not_false_eq_true, decide_true, if_true, Option.elim]
    rw [q]
    by_cases m : (c, encode y) ∈ t.edges.map (·.1)
    · exact .inl (by simp only [fine, m, decide_true, Bool.and_self, Bool.or_true])
    · refine .inr ⟨u.mono fun p => Or.imp_left fun m => List.mem_append_left _ m, kemT h (usedK _) _ _ fun _ e _ => ?_, fun p m => ?_⟩
      · cases e; exact ⟨m, .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · exact (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]
  · have q : g.open t b y = g := by
      unfold Log.open
      cases b with
      | inr b => rfl
      | inl c => have : c ∈ t.shownKems := by_contra fun n => e ⟨c, rfl, n⟩
                 simp only [Sum.getLeft?_inl, Option.filter, this, not_true, decide_false, Bool.false_eq_true, if_false, Option.elim]
    rw [q]
    exact .inr ⟨u, kemT h (usedK _) _ _ fun c o n => (e ⟨c, o, n⟩).elim, fun _ => .inl⟩
omit fine u in
theorem step_new {U : ℕ × Bytes → Prop} (u : At t U T T') {i a b} {x y v : Bytes} (n₁ : a ∉ t.edges.map (·.1.1)) (n₂ : ¬ U (a, x)) (n₃ : a ∉ t.shownKems)
    (l : v.length = 64) (r : β) {F F' : β × TR → ℝ≥0∞} {r'} (xt : Extra νR F) (xt' : Extra νR F')
    (w : Sym (added t i a b x y v) φ [] → ∀ T T', At (added t i a b x y v) (fun p => U p ∨ p = (a, x)) T T' → F (r, T) ≤ F' (r', T')) : F (r, T) ≤ F' (r', T') := by
  have ne : (a, x) ∉ t.edges.map (·.1) := fun m => n₁ (fst_mem m)
  have e : T (cellAt (a, x)) = none := by_contra fun n => n₂ (u.fresh _ n)
  have e₁ : T' (cellAt (a, x)) = none := (u.same _ (fun p m o => ne (by rw [cellAt_inj o]; exact m)) fun _ => by simp [cellAt]).trans e
  have e₂ := u.none a n₁
  have hn : t.halves.lookup a = none := lookup_none (h.halves ▸ n₁)
  have sn : t.shownPairs.lookup a = none := lookup_none fun m => n₁ (h.known a m)
  have ha : half (t.halves ++ [(a, v)]) a = v := by unfold half; rw [lookup_end, hn, if_pos rfl]; rfl
  have hb (c) (m : c ≠ a) : half (t.halves ++ [(a, v)]) c = half t.halves c := by unfold half; rw [lookup_end, if_neg m, Option.or_none]
  have S : Sym (added t i a b x y v) φ [] := by
    refine ⟨?_, ?_, fun z m => ?_, fun c m => ?_, fun z m => ?_, fun c m o => ?_, fun c m => ?_, h.other, h.left, fun p => ?_⟩ <;>
      simp only [added, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at *
    · exact List.Nodup.append h.edges (List.nodup_singleton _) (by simpa using n₁)
    · rw [h.halves]
    · exact m.elim (h.wide z) fun e => e ▸ l
    · exact m.imp (h.pairs c) Sum.inl.inj
    · exact .inl (h.made z m)
    · exact m.elim (h.shown c · o) fun e => (n₃ (e ▸ o)).elim
    · exact .inl (h.known c m)
    · rw [h.right p]
      by_cases o : p = (a, x)
      · subst o; rw [if_neg ne, if_pos (.inr rfl), sn]; rfl
      · by_cases m : p ∈ t.edges.map (·.1)
        · rw [if_pos m, if_pos (.inl m), hb _ fun e => n₁ (e ▸ fst_mem m)]
        · rw [if_neg m, if_neg fun q => q.elim m o]
  rw [← xt.2 _ (own (place (a, x))) r T, ← xt'.2 _ (own (place (a, x)) >>= fun _ => bytesOf (.pair a)) r' T', avg_lazy_bind]
  refine (avg_lazy_none (ν := νR) (z := cellAt (a, x)) Prog.ret e _).trans_le (le_trans ?_ (avg_lazy_none (ν := νR) (z := cellAt (a, x)) Prog.ret e₁ _).ge)
  refine (avg_head l _).trans_le (avg_le_avg fun z _ => ?_)
  have e₃ : put T' (cellAt (a, x)) z (.inr (.pair a)) = none := (put_ne _ _ (by simp [cellAt])).trans e₂
  refine le_trans ?_ (Eq.ge (avg_pure ..))
  refine le_trans (avg_le_avg fun d _ => ?_) (avg_lazy_none (ν := νR) (z := .inr (.pair a)) (fun v => .ret (List.ofFn v)) e₃ _).ge
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  have xl := put_ext e (headed z (xorBytes (List.ofFn d) v)); have xr := (put_ext e₁ z).trans (put_ext e₃ d)
  refine w S _ _ ⟨fun s m n => ?_, fun p m => ?_, fun c m => ?_, fresh_put (fun p n => .inl (u.fresh p n)) fun p e => .inr (cellAt_inj e).symm⟩ <;>
    simp only [added, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at *
  · exact (put_ne _ _ (n a)).trans ((put_ne (z := cellAt (a, x)) T' z (m _ (.inr rfl))).trans ((u.same s (fun p o => m p (.inl o)) n).trans
      (put_ne (z := cellAt (a, x)) T _ (m _ (.inr rfl))).symm))
  · rcases m with m | rfl
    · obtain ⟨z', d', a1, a2, a3, a4⟩ := u.key p m
      exact ⟨z', d', xr _ _ a1, xr _ _ a2, by rw [hb _ fun e => n₁ (e ▸ fst_mem m)]; exact xl _ _ a3, a4⟩
    · exact ⟨z, d, (put_ne _ _ (by simp [cellAt])).trans (put_self ..), put_self .., by rw [ha]; exact put_self .., fun b q => by rw [sn] at q; cases q⟩
  · rw [not_or] at m
    exact (put_ne _ _ (by simpa using m.2)).trans ((put_ne (z := cellAt (a, x)) T' z (by simp [cellAt])).trans (u.none c m.1))
theorem step_pair (i ct n x y) {F F'} (xt : Extra νR F) (xt' : Extra νR F')
    (w : ∀ b T b' T', Post k t g (.pair i ct n x y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νR (level k 2 t (.pair i ct n x y)) T) F ≤ avg (lazyT νR (level k 3 (fx t φ) (.pair i ct n x y)) T') F' := by
  cases e : t.hiddenKem n with
  | none =>
    have nt (r) : g.note k t (.pair i ct n x y) r = (g.open t (t.dec k i ct) y).try (t.dec k i ct) i ct := by unfold Log.note; simp only [e]
    rcases opened h fine u (t.dec k i ct) y with c | ⟨u, c, -⟩
    · exact avg_any _ _ fun _ _ => w _ _ _ _ (.inr (by rw [nt]; exact c))
    rw [pair_open 2 e, pair_open (t := fx t φ) 3 e]
    refine ((kemT h (usedK _) _ x fun a o m => ?_).bind fun z => c.maps fun v T T' u =>
      .inl ⟨rfl, φ, rfl, { h with pairs := fun c m => h.pairs c (by simpa using m) }, by rw [nt]; exact u⟩) T T' F F' u w
    unfold HiddenStore.hiddenKem at e; rw [o] at e; simp [Option.filter, m] at e
  | some a =>
    by_cases m : Mutual t a (t.dec k i ct) x y
    · have nt (r) : g.note k t (.pair i ct n x y) r = g.try (t.dec k i ct) i ct := by unfold Log.note; simp only [e]; exact congrArg (Log.try · _ _ _) (if_pos m)
      rw [pair_old 2 e i ct x y m, pair_old (t := fx t φ) 3 e i ct x y m, avg_lazy_pure, avg_lazy_pure]
      obtain ⟨c, eb, -, m⟩ := m
      refine w _ _ _ _ (.inl ⟨rfl, φ, rfl, { h with pairs := fun c' o => ?_ }, by rw [nt]; exact u⟩)
      rcases List.mem_append.1 o with o | o
      · exact h.pairs c' o
      · obtain rfl : c' = c := by simpa [eb] using o
        exact List.mem_map.2 ⟨_, m, rfl⟩
    let g' := g.open t (t.dec k i ct) y
    have nt (r) : g.note k t (.pair i ct n x y) r = Log.try { g' with bad := g'.bad || (decide (g.Fine t) && decide (a ∈ t.edges.map (·.1.1) ∨
        (a, encode x) ∈ g.opened ∨ (.inl a, encode x) ∈ (t.dec k i ct, encode y) :: t.edges.map (·.2) ∨ ∀ z ∈ t.caps[a]?, z.1 ≠ i)) } (t.dec k i ct) i ct := by
      unfold Log.note; simp only [e]; exact congrArg (Log.try · _ _ _) (if_neg m)
    rcases opened h fine u (t.dec k i ct) y with c | ⟨u, c, o⟩
    · exact avg_any _ _ fun _ _ => w _ _ _ _ (.inr (by rw [nt]; exact (Bool.or_eq_true _ _).mpr (.inl c)))
    by_cases q : a ∈ t.edges.map (·.1.1) ∨ (a, encode x) ∈ g.opened ∨ (.inl a, encode x) ∈ (t.dec k i ct, encode y) :: t.edges.map (·.2)
    · refine avg_any _ _ fun _ _ => w _ _ _ _ (.inr ?_)
      rw [nt]; refine (Bool.or_eq_true _ _).mpr (.inr ?_)
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨fine, by tauto⟩
    have hid : a ∉ t.shownKems := by
      unfold HiddenStore.hiddenKem at e; simpa using (Option.filter_eq_some_iff.1 e).2
    rw [not_or, not_or] at q
    rw [pair_new 2 e i ct x y m, pair_new (t := fx t φ) 3 e i ct x y m, avg_lazy_map, avg_lazy_map]
    refine c T T' _ _ u fun v T v' T' ⟨ev, u⟩ => ?_
    subst ev
    refine step_new h u (i := i) (b := t.dec k i ct) (y := encode y) q.1 ?_ hid (read_length v) _ xt xt' fun S T T' u =>
      w _ _ _ _ (.inl ⟨rfl, φ, rfl, S, u.mono fun p m => ?_⟩)
    · rintro (m | m | m)
      exacts [(o _ m).elim q.2.1 fun m => q.2.2 (m ▸ List.mem_cons_self), q.1 (fst_mem m), hid m]
    · rw [nt]
      rcases m with (m | m | m) | rfl
      exacts [.inl m, .inr (.inl (by simp only [added, List.map_append]; exact List.mem_append_left _ m)), .inr (.inr m), .inr (.inl (by simp [added]))]
theorem step (x : SecretCall G) {F F'} (xt : Extra νR F) (xt' : Extra νR F') (w : ∀ b T b' T', Post k t g x b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νR (level k 2 t x) T) F ≤ avg (lazyT νR (level k 3 (fx t φ) x) T') F' := by
  have move {β : Type} {p p' : Lv β} (a : Tw t (Used t g) p p') (f f' : β → x.Reply × HiddenStore G) (o : ∀ r, (g.note k t x r).opened = g.opened)
      (s : ∀ b, f' b = ((f b).1, fx (f b).2 φ) ∧ view (f b).2 = view t) : avg (lazyT νR (f <$> p) T) F ≤ avg (lazyT νR (f' <$> p') T') F' := by
    refine (a.maps fun b T T' u => .inl ⟨by rw [(s b).1], φ, by rw [(s b).1], h.congr (s b).2, (u.congr (s b).2).mono fun p m => ?_⟩) T T' F F' u w
    have e := (s b).2
    simp only [view, Prod.mk.injEq] at e
    unfold Used; rw [e.1, e.2.2.2.2.1, o]; exact m
  have same {β : Type} {p p' : Lv β} (a : Tw t (Used t g) p p') (f : β → x.Reply) (o : ∀ r, (g.note k t x r).opened = g.opened) :
      avg (lazyT νR ((f ·, t) <$> p) T) F ≤ avg (lazyT νR ((f ·, fx t φ) <$> p') T') F' := move a _ _ o fun _ => ⟨rfl, rfl⟩
  cases x with
  | ask f => exact same (askT h (usedK _) f) id fun _ => rfl
  | hash y => exact same (pubT (.hash y)) List.ofFn fun _ => rfl
  | hedge y n => exact move (Twins.pure ()) (fun _ => ((), _)) (fun _ => ((), _)) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  | source i => exact move (Twins.pure ()) (fun _ => ((), _)) (fun _ => ((), _)) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  | nonce => rw [nonce_eq, nonce_eq]; exact move (freshT 64) _ _ (fun _ => rfl) fun _ => ⟨by rw [note_fx], note_view ..⟩
  | seed =>
    rw [seed_eq, seed_eq]
    exact move (Twins.pure ()) (fun _ => (_, _)) (fun _ => (_, _)) (fun _ => rfl) fun _ => ⟨congrArg _ (note_of (by rfl) _ _), note_view ..⟩
  | enc i =>
    cases i with
    | inr key => rw [enc_key, enc_key]; exact move (Twins.sample _) _ _ (fun _ => rfl) fun _ => ⟨congrArg _ (note_of (by rfl) _ _), note_view ..⟩
    | inl i =>
      rw [enc_host, enc_host, show (fx t φ).owner = t.owner from rfl]
      cases t.owner with
      | none => exact same (Twins.pure none) id fun _ => rfl
      | some j =>
        refine move (Twins.sample _) _ _ (fun _ => rfl) fun m => ?_
        dsimp only; rw [note_view, show (fx t φ).May k j i = t.May k j i from rfl]
        split_ifs <;> exact ⟨congrArg _ (note_of (by rfl) _ _), rfl⟩
  | pair i ct n x y => exact step_pair h fine u i ct n x y xt xt' w
  | outside i ct y =>
    rcases opened h fine u (t.dec k i ct) y with c | ⟨u, c, -⟩
    · exact avg_any _ _ fun _ _ => w _ _ _ _ (.inr c)
    · rw [show level k 2 t (.outside i ct y) = _ from cells_map .., show level k 3 (fx t φ) (.outside i ct y) = _ from cells_map ..]
      exact (c.maps fun v T T' u => .inl ⟨rfl, φ, rfl, h, u⟩) T T' F F' u w
  | run n y =>
    by_cases m : ∃ c, t.pairs.getD n (.inr []) = .inl c ∧ c ∉ t.shownPairs.map (·.1)
    · obtain ⟨c, e, m⟩ := m
      rw [run_hidden 2 e m, run_hidden (t := fx t φ) 3 e m]
      dsimp only; rw [avg_lazy_pure, avg_lazy_pure]
      refine w _ _ _ _ (.inl ⟨rfl, φ, rfl, { h with made := fun z m => ?_ }, u⟩)
      rcases List.mem_append.1 m with m | m
      · exact h.made z m
      · rw [List.mem_singleton.1 m]; exact h.getD n c e
    · unfold level; dsimp only; rw [if_neg m, if_neg m]
      exact move (pairT h (h.getD n) run_ne _) _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  | tag n y => exact move (pairT h (h.getD n) echo_ne _) _ _ (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  | check n y τ => exact same (pairT h (h.getD n) echo_ne _) (fun u => decide (τ = u.read 0 32)) fun _ => rfl
  | commitHash n key y => exact same (gT h _ _ _) (·.read 0 192) fun _ => rfl
  | onlinePad n y c => exact same (pairT h (h.getD n) pad_ne _) (fun u i => u.draw (modulus c) i) fun _ => rfl
  | draws n z =>
    unfold level; dsimp only
    cases z.input
    exacts [same (Twins.pure 0) id fun _ => rfl, same (gT h _ _ _) (fun u i => u.draw (modulus z.2.1) i) fun _ => rfl]
  | dither n y r => exact same (Twins.each fun j => gT h _ _ _) (fun v => ditherOf r (nth v)) fun _ => rfl
  | wide n => exact same (Twins.each fun j => gT h _ _ _) MoulinMajority.wideOf fun _ => rfl
  | disclose n l => exact same (nameT h _) id fun _ => rfl
  | refused n z =>
    rcases z with z | ⟨y, c⟩
    · unfold level; dsimp only
      cases z.input
      exacts [same (Twins.pure []) id fun _ => rfl, same (gT h _ _ _) (·.refused (modulus z.2.1)) fun _ => rfl]
    · exact same (pairT h (h.getD n) pad_ne _) (·.refused (modulus c)) fun _ => rfl
  | fall i a b =>
    refine fall_step h i T T' F F' u fun r T r' T' ⟨e, φ', e', S, u, e1, e2⟩ => w _ _ _ _ (.inl ⟨e, φ', e', S, u.mono fun p m => ?_⟩)
    unfold Used; rw [e1, e2]
    exact m.imp_right (Or.imp_right (List.mem_append_left _))
end MoulinMajority.Adaptive.OnBytes.Linking.Pair
namespace MoulinMajority.Adaptive.OnBytes.Linking
open Classical Function Shared.Games Common MoulinMajority.Linking.Name MoulinMajority.Adaptive.OnBytes.Linking.Pair
theorem paired : Paired := fun G k C => by
  refine on_le_extra (fun σ T τ T' => σ.2 = τ.2 ∧ σ.2.Fine σ.1 ∧ ∃ φ, τ.1 = fx σ.1 φ ∧ Pair.Sym σ.1 φ [] ∧ At σ.1 (Used σ.1 σ.2) T T')
    (fun σ => ¬ σ.2.Fine σ.1 ∧ σ.2.bad = false)
    (fun τ => τ.2.bad = true) Pair.lost (fun a σ u => by simp [Log.verdict, u.1, u.2]) Pair.won (fun a τ u => by simp [Log.verdict, u])
    (fun F F' w => ?_) (fun x σ T τ T' F F' u xt xt' w => ?_) (fun a σ T τ T' u l => ?_) C
  · unfold begin HiddenStore.first
    rw [avg_lazy_map, avg_lazy_map, avg_lazy_map, avg_lazy_map, sample, avg_lazy_draw, avg_lazy_draw]
    refine avg_le_avg fun x _ => ?_
    rw [lazyT_ret, avg_pure, avg_pure]
    exact w _ _ _ _ _ ⟨rfl, ⟨.nil, by simp⟩, [], rfl, ⟨.nil, rfl, by simp, by simp, by simp, by simp, by simp, fun _ _ => rfl, fun _ => rfl, fun _ => by simp⟩,
      fun _ _ _ => rfl, by simp, fun _ _ => rfl, fun _ n => (n rfl).elim⟩
  · obtain ⟨t, g⟩ := σ; obtain ⟨t', g'⟩ := τ
    obtain ⟨rfl, fine, φ, rfl, h, u⟩ := u
    unfold noted; rw [avg_lazy_map, avg_lazy_map]
    simp only [log_fx]
    refine Pair.step h fine u x ⟨fun _ => xt.1 _, fun _ q b T => xt.2 _ q (b.1, b.2, g.note k t x b.1) T⟩
      ⟨fun _ => xt'.1 _, fun _ q b T => xt'.2 _ q (b.1, b.2, g.note k t x b.1) T⟩ fun b T b' T' p => w _ _ _ _ _ _ ?_
    rcases p with ⟨e, p⟩ | p
    · by_cases f : (g.note k t x b.1).Fine b.2
      · exact .inl ⟨e, by rw [e], f, p⟩
      · exact .inr ((Bool.eq_false_or_eq_true (g.note k t x b.1).bad).elim (fun c => .inr (e ▸ c)) fun c => .inl ⟨f, c⟩)
    · exact .inr (.inr p)
  · obtain ⟨t, g⟩ := σ; obtain ⟨t', g'⟩ := τ
    obtain ⟨rfl, -, φ, rfl, -⟩ := u
    exact l
end MoulinMajority.Adaptive.OnBytes.Linking
