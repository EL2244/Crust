import MoulinMajority.Proof.LinkPairRel
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Name
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {t : HiddenStore G}

def Post (k : Kit G) (t₀ : HiddenStore G) (g : Log) (x : SecretCall G) (b : x.Reply × HiddenStore G) (T : TR) (b' : x.Reply × HiddenStore G) (T' : TR) : Prop :=
  b = b' ∧ Sym b.2 ∧ Tabs b.2 (Used b.2 (g.note k t₀ x b.1)) T T' ∨ (¬ b.2.cts.Nodup ∧ (g.note k t₀ x b.1).bad = false) ∨
    (g.note k t₀ x b'.1).bad = true
variable (h : Sym t) (g : Log) {T T' : TR} (u : Tabs t (Used t g) T T')
include h u
theorem opened (b : ℕ ⊕ Bytes) (y : List Bytes) : (g.open t b y).bad = true ∨
    Tabs t (Used t (g.open t b y)) T T' ∧ Tw t (Used t (g.open t b y)) (kemAt 2 b (encode y)) (kemAt 3 b (encode y)) := by
  cases b with
  | inr b => exact .inr ⟨u, kemT _ _ fun _ e => by cases e⟩
  | inl c =>
    by_cases m : (c, encode y) ∈ t.edges.map (·.1)
    · exact .inl (by simp only [Log.open, Sum.elim_inl, h.apart, m, decide_true, Bool.and_self, Bool.or_true])
    · exact .inr ⟨u.mono fun p => Or.imp_left fun m => List.mem_append_left _ m, kemT _ _ fun _ e => by
        cases e; exact ⟨m, .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩⟩
theorem step_new {a : ℕ} {b : ℕ ⊕ Bytes} {x y : Bytes} (n₁ : a ∉ t.edges.map (·.1.1)) (n₂ : (a, x) ∉ g.opened)
    (n₃ : (.inl a, x) ∉ (b, y) :: t.edges.map (·.2)) {β : Type} (r : β) {F F' : β × TR → ℝ≥0∞} (xt : Extra νR F) (xt' : Extra νR F')
    (w : let t' : HiddenStore G := { t with pairs := t.pairs ++ [.inl a], edges := t.edges ++ [((a, x), b, y)] }
      ∀ T T', Tabs t' (Used t' g) T T' → F (r, T) ≤ F' (r, T')) : F (r, T) ≤ F' (r, T') := by
  obtain ⟨q, c⟩ := secondT (t := t) (U := fun p => Used t g p ∨ (Sum.inl p.1, p.2) = (b, y)) b y fun c e => .inr (by rw [e])
  rw [← xt.2 _ (kemAt 2 b y) r T, ← xt'.2 _ q r T']
  refine c T T' _ _ (u.mono fun _ => .inl) fun v T _ T' ⟨u, kn⟩ => ?_
  have e : T (cellAt (a, x)) = none := by
    by_contra n
    rcases u.fresh _ n with (m | m | m) | m
    · exact n₂ m
    · obtain ⟨z, m, e⟩ := List.mem_map.1 m; exact n₁ (List.mem_map.2 ⟨z, m, congrArg Prod.fst e⟩)
    · exact n₃ (List.mem_cons_of_mem _ m)
    · exact n₃ (m ▸ List.mem_cons_self)
  have e' := u.none a n₁
  dsimp only
  rw [← xt.2 _ (kemAt 2 (.inl a) x) r T, ← xt'.2 _ (bytesOf (.pair a)) r T', read_none e, bytesOf, avg_lazy_none _ e']
  refine le_trans (avg_le_avg fun z _ => ?_) (avg_key v _).le
  rw [lazyT_ret, avg_pure]; dsimp only
  have xl := put_ext e z; have xr := put_ext e' (keyOf v z)
  refine w _ _ ⟨fun s m n => ?_, fun c m => ?_, fun c m => ?_, fresh_put (fun p n => ?_) fun p e => ?_⟩
  · exact (put_ne _ _ (n a)).trans ((u.same s (fun p o => m p (by rw [List.map_append]; exact List.mem_append_left _ o)) n).trans
      (put_ne (z := cellAt (a, x)) T z (m (a, x) (by simp))).symm)
  · by_cases o : c ∈ t.edges.map (·.1.1)
    · rw [pairKey_edge 2 o, pairKey_edge 3 o]; exact (u.key c o).imp fun _ r => ⟨r.1.mono xl, r.2.mono xr⟩
    · obtain rfl : c = a := by
        rw [List.map_append] at m; exact List.mem_singleton.1 ((List.mem_append.1 m).resolve_left o)
      have : t.edges.find? (·.1.1 = c) = none := List.find?_eq_none.2 fun z m e => o (List.mem_map.2 ⟨z, m, by simpa using e⟩)
      refine ⟨xor64 z v, ?_, keyOf_bytes v z ▸ Known.ask (put_self ..) _⟩
      unfold pairKey; simp only [List.find?_append, this, List.find?_cons, decide_true, Option.none_or]
      exact Known.bind (Known.ask (z := cellAt (c, x)) (put_self ..) fun v => v) ((kn.mono xl).bind (Known.pure _ _))
  · rw [List.map_append, List.mem_append, not_or] at m
    rw [put_ne _ _ (by simpa using m.2), u.none c m.1]
  · rcases u.fresh p n with (m | m | m) | m
    exacts [.inl m, .inr (.inl (by rw [List.map_append]; exact List.mem_append_left _ m)),
      .inr (.inr (by rw [List.map_append]; exact List.mem_append_left _ m)), .inr (.inr (by simp [m]))]
  · exact .inr (.inl (by simp [← cellAt_inj e]))
theorem step_pair (i ct n x y) {F F'} (xt : Extra νR F) (xt' : Extra νR F')
    (w : ∀ b T b' T', Post k t g (.pair i ct n x y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νR (level k 2 t (.pair i ct n x y)) T) F ≤ avg (lazyT νR (level k 3 t (.pair i ct n x y)) T') F' := by
  cases e : t.kems.getD n (.inr []) with
  | inr a =>
    have nt (r) : g.note k t (.pair i ct n x y) r = g.open t (t.dec k i ct) y := by unfold Log.note; simp only [e]
    rcases opened h g u (t.dec k i ct) y with c | ⟨u, c⟩
    · exact avg_any _ _ fun _ _ => w _ _ _ _ (.inr (.inr (by rw [nt]; exact c)))
    rw [right_pair_raw k 2 e, right_pair_raw k 3 e]
    refine ((kemT (.inr a) _ fun _ e => by cases e).bind fun z => c.maps fun v T T' u => .inl ⟨rfl, ⟨h.1, h.2, fun c m => ?_, h.4⟩, ?_⟩) T T' F F' u w
    · exact h.pairs c (by simpa using m)
    · rw [nt]; exact ⟨u.1, u.2, u.3, u.4⟩
  | inl a =>
    rw [right_pair k 2 e, right_pair k 3 e, avg_lazy_pure, avg_lazy_pure]
    unfold joined; split_ifs with m
    · have nt (r) : g.note k t (.pair i ct n x y) r = g := by unfold Log.note; simp only [e]; exact if_pos m
      obtain ⟨c, eb, m⟩ := m
      refine w _ _ _ _ (.inl ⟨rfl, ⟨h.1, h.2, fun c' o => ?_, h.4⟩, by rw [nt]; exact ⟨u.1, u.2, u.3, u.4⟩⟩)
      rcases List.mem_append.1 o with o | o
      · exact h.pairs c' o
      · obtain rfl : c' = c := by simpa [eb] using o
        exact List.mem_map.2 ⟨_, m, rfl⟩
    by_cases c : a ∈ t.edges.map (·.1.1) ∨ (a, encode x) ∈ g.opened ∨ (.inl a, encode x) ∈ (t.dec k i ct, encode y) :: t.edges.map (·.2)
    · refine w _ _ _ _ (.inr (.inr ?_))
      unfold Log.note; simp only [e]; unfold Mutual at m; rw [if_neg m]; simp only [h.apart, c, decide_true, Bool.and_self, Bool.or_true]
    have nt (r) : (g.note k t (.pair i ct n x y) r).opened = g.opened := by
      unfold Log.note; simp only [e]; unfold Mutual at m; rw [if_neg m]
    rw [not_or, not_or] at c
    refine step_new h g u c.1 c.2.1 c.2.2 _ xt xt' fun T T' u => w _ _ _ _ (.inl ⟨rfl, ⟨h.1, h.2, fun c o => ?_, fun z o => ?_⟩,
      u.mono fun p => Or.imp_left fun m => by rwa [nt]⟩)
    · rw [List.map_append]
      exact (List.mem_append.1 o).elim (fun o => List.mem_append_left _ (h.pairs c o)) fun o => List.mem_append_right _ (by simpa using o)
    · rw [List.map_append]; exact List.mem_append_left _ (h.made z o)
theorem step_wide {F F'} (w : ∀ b T b' T', Post k t g .wideMask b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νR (level k 2 t .wideMask) T) F ≤ avg (lazyT νR (level k 3 t .wideMask) T') F' := by
  have e (key : Bytes) : Tw t (Used t g) (each 4 fun j => pub (.g (label "draw") (encode [key, text "wide", le 2 j])))
      (each 4 fun j => pub (.g (label "draw") (encode [key, text "wide", le 2 j]))) := Twins.each fun j => pubT (.g _ _)
  have p (v : Vals) (T T') (u : Tabs t (Used t g) T T') : Post k t g .wideMask (v, t) T (v, t) T' := .inl ⟨rfl, h, u⟩
  rw [right_wide k t (by decide), right_wide k t (by decide)]
  exact Twins.bind (Ψ := Post k t g .wideMask) (show Tw t (Used t g) (fresh 64) (fresh 64) from (Twins.sample _).map List.ofFn)
    (fun key => (e key).maps fun v => p (wideOf v)) T T' F F' u w
theorem step (x : SecretCall G) {F F'} (xt : Extra νR F) (xt' : Extra νR F') (w : ∀ b T b' T', Post k t g x b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νR (level k 2 t x) T) F ≤ avg (lazyT νR (level k 3 t x) T') F' := by
  have move {β : Type} {p p' : Lv β} (a : Tw t (Used t g) p p') (f : β → x.Reply × HiddenStore G) (o : ∀ r, (g.note k t x r).opened = g.opened)
      (s : ∀ b, Sym (f b).2 ∧ (f b).2.edges = t.edges) : avg (lazyT νR (f <$> p) T) F ≤ avg (lazyT νR (f <$> p') T') F' := by
    refine (a.maps fun b T T' u => .inl ⟨rfl, (s b).1, ?_⟩) T T' F F' u w
    have e := (s b).2
    have pk (L c) : pairKey L (f b).2 c = pairKey L t c := by unfold pairKey; rw [e]
    exact ⟨by rw [e]; exact u.1, by simp only [e, pk]; exact u.2, by rw [e]; exact u.3, fun p n => by unfold Used; rw [e, o]; exact u.4 p n⟩
  have same {β : Type} {p p' : Lv β} (a : Tw t (Used t g) p p') (f : β → x.Reply) (o : ∀ r, (g.note k t x r).opened = g.opened) :
      avg (lazyT νR ((f ·, t) <$> p) T) F ≤ avg (lazyT νR ((f ·, t) <$> p') T') F' := move a _ o fun _ => ⟨h, rfl⟩
  cases x with
  | ask f => rw [right_ask k 2 h.shown, right_ask k 3 h.shown]; exact same (pubT f) id fun _ => rfl
  | hash y => exact same (pubT (.hash y)) List.ofFn fun _ => rfl
  | hedge y n => exact same (Twins.pure ()) id fun _ => rfl
  | source => exact same (Twins.pure ()) id fun _ => rfl
  | nonce => exact same ((Twins.sample _).map List.ofFn) id fun _ => rfl
  | seed =>
    exact move (Twins.pure ()) (fun _ => (t.names.length, { t with names := t.names ++ [.inl t.names.length] })) (fun _ => rfl)
      fun _ => ⟨⟨h.1, h.2, h.3, h.4⟩, rfl⟩
  | enc i =>
    cases i with
    | inr key => rw [right_enc_key, right_enc_key]; exact move (Twins.sample _) _ (fun _ => rfl) fun _ => ⟨⟨h.1, h.2, h.3, h.4⟩, rfl⟩
    | inl i =>
      rw [right_enc_host, right_enc_host]; split_ifs
      swap
      · exact same (Twins.pure none) id fun _ => rfl
      refine ((Twins.sample _).maps fun m T T' u => ?_) T T' F F' u w
      by_cases n : (t.cts ++ [(i, (k.K.enc (k.K.gen (t.seeds i)).1 m).1)]).Nodup
      · exact .inl ⟨rfl, ⟨n, h.2, h.3, h.4⟩, u.1, u.2, u.3, u.4⟩
      · cases c : g.bad
        exacts [.inr (.inl ⟨n, c⟩), .inr (.inr c)]
  | pair i ct n x y => exact step_pair h g u i ct n x y xt xt' w
  | outside i ct y =>
    rcases opened h g u (t.dec k i ct) y with c | ⟨u, c⟩
    · exact avg_any _ _ fun _ _ => w _ _ _ _ (.inr (.inr c))
    · exact (c.maps fun v T T' u => .inl ⟨rfl, h, u⟩) T T' F F' u w
  | run n y =>
    cases e : t.pairs.getD n (.inr []) with
    | inr a =>
      rw [right_run_raw k 2 e, right_run_raw k 3 e]
      exact move (pubT (.prf _ _ _)) _ (fun _ => rfl) fun _ => ⟨⟨h.1, h.2, h.3, h.4⟩, rfl⟩
    | inl c =>
      rw [right_run k 2 e, right_run k 3 e]
      refine move (Twins.pure ()) (fun _ => (t.names.length, ran t c y)) (fun _ => rfl) fun _ => ⟨⟨h.1, h.2, h.3, fun z m => ?_⟩, rfl⟩
      rcases List.mem_append.1 m with m | m
      · exact h.made z m
      · rw [List.mem_singleton.1 m]; exact h.getD n c e
  | tag n y => exact move (pairT (h.getD n) _ _) _ (fun _ => rfl) fun _ => ⟨⟨h.1, h.2, h.3, h.4⟩, rfl⟩
  | check n y τ => exact same (pairT (h.getD n) _ _) (fun u => decide (τ = u.read 0 32)) fun _ => rfl
  | commitHash n key y => exact same (gT h _ _ _) (·.read 0 192) fun _ => rfl
  | onlinePad n y c => exact same (pairT (h.getD n) _ _) (fun u i => u.draw (modulus c) i) fun _ => rfl
  | draws n z =>
    unfold level; dsimp only
    cases z.input
    exacts [same (Twins.pure 0) id fun _ => rfl, same (gT h _ _ _) (fun u i => u.draw (modulus z.2.1) i) fun _ => rfl]
  | dither n y r => exact same (Twins.each fun j => gT h _ _ _) (fun v => ditherOf r (nth v)) fun _ => rfl
  | wideMask => exact step_wide h g u w
  | disclose n l => exact same (nameT h _) id fun _ => rfl
  | refused n z =>
    rcases z with z | ⟨y, c⟩
    · unfold level; dsimp only
      cases z.input
      exacts [same (Twins.pure []) id fun _ => rfl, same (gT h _ _ _) (·.refused (modulus z.2.1)) fun _ => rfl]
    · exact same (pairT (h.getD n) _ _) (·.refused (modulus c)) fun _ => rfl
end MoulinMajority.Linking.Pair
namespace MoulinMajority.Linking
open Classical Function Shared.Games Common MoulinMajority.Linking.Name MoulinMajority.Linking.Pair
theorem paired : Paired := fun G k C => by
  refine on_le_extra (fun σ T τ T' => σ = τ ∧ Pair.Sym σ.1 ∧ Pair.Tabs σ.1 (Used σ.1 σ.2) T T') (fun σ => ¬ σ.1.cts.Nodup ∧ σ.2.bad = false)
    (fun τ => τ.2.bad = true) lost (fun a σ u => by simp [Log.verdict, u.1, u.2]) (won k 3) (fun a τ u => by simp [Log.verdict, u])
    (fun F F' w => ?_) (fun x σ T τ T' F F' u xt xt' w => ?_) (fun a σ T τ T' u l => u.1 ▸ l) C
  · unfold begin HiddenStore.first
    rw [avg_lazy_map, avg_lazy_map, avg_lazy_map, avg_lazy_map, sample, avg_lazy_draw, avg_lazy_draw]
    refine avg_le_avg fun x _ => ?_
    rw [lazyT_ret, avg_pure, avg_pure]
    exact w _ _ _ _ _ ⟨rfl, ⟨.nil, rfl, by simp, by simp⟩, fun _ _ _ => rfl, by simp, fun _ _ => rfl, fun _ n => (n rfl).elim⟩
  · obtain ⟨rfl, h, u⟩ := u
    unfold noted; rw [avg_lazy_map, avg_lazy_map]
    refine Pair.step h σ.2 u x ⟨fun _ => xt.1 _, fun _ q b T => xt.2 _ q (b.1, b.2, σ.2.note k σ.1 x b.1) T⟩
      ⟨fun _ => xt'.1 _, fun _ q b T => xt'.2 _ q (b.1, b.2, σ.2.note k σ.1 x b.1) T⟩ fun b T b' T' p => w _ _ _ _ _ _ ?_
    refine p.imp (fun o => ?_) id
    obtain ⟨rfl, o⟩ := o; exact ⟨rfl, rfl, o⟩
end MoulinMajority.Linking
