import LedgerRules.AdaptiveLabelPlay
/-! Runs are unique; tapes move along matchings. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {W A : Type} [DecidableEq W] {lw : W → W → Bool} {l l' : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A} {w : A → Ev × Nat}
theorem ord_total (t : StrictTotal lw) (f : Term → W) : StrictTotal (ord lw f) := by
  refine ⟨fun a => by simp [ord, t.1, ltOk.irrefl], fun a b c => ?_, fun a b => ?_⟩ <;>
    simp only [ord, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  · rintro (x | ⟨x, x'⟩) (y | ⟨y, y'⟩)
    · exact .inl (t.2.1 _ _ _ x y)
    · exact .inl (y ▸ x)
    · exact .inl (x ▸ y)
    · exact .inr ⟨x.trans y, ltOk.trans _ _ _ x' y'⟩
  · rcases t.2.2 (f a) (f b) with e | e | e
    · have := ltOk.total a b; cases p : Term.lt a b <;> cases q : Term.lt b a <;> simp_all
    · exact .inr (.inl (.inl e))
    · exact .inr (.inr (.inl e))
theorem dmap_congr {α β} {f g : α → β} : ∀ {d : Doc α}, (∀ x ∈ d.words, f x = g x) → dmap f d = dmap g d
  | .w x, h => congrArg _ (h x (.head _)) | .n _, _ => rfl | .nil, _ => rfl
  | .cons a b, h => by simp only [dmap]; rw [dmap_congr fun x m => h x (mem_append_left _ m), dmap_congr fun x m => h x (mem_append_right _ m)]
  | .set a, h => congrArg _ (dmap_congr (d := a) h)
theorem dmap_dmap {α β γ} (f : α → β) (g : β → γ) : ∀ d : Doc α, dmap g (dmap f d) = dmap (fun x => g (f x)) d := by
  intro d; induction d <;> simp_all [dmap]
theorem dmap_words {α β} (f : α → β) : ∀ d : Doc α, (dmap f d).words = d.words.map f := by intro d; induction d <;> simp_all [dmap, Doc.words]
theorem dmap_skel {α β} (f : α → β) : ∀ d : Doc α, (dmap f d).skel = d.skel := by intro d; induction d <;> simp_all [dmap, Doc.skel]
theorem wl {α} {x : α} {l : List (Doc α)} : x ∈ (Doc.list l).words ↔ ∃ d ∈ l, x ∈ d.words := by rw [TwoOrders.words_list, mem_flatMap]
theorem wws {α} : ∀ l : List α, (Doc.ws l).words = l | [] => rfl | a :: l => congrArg (a :: ·) (wws l)
theorem mem_vis {t : Tape A} {x} : x ∈ t.vis ↔ (∃ d ∈ t.inp, x ∈ d.words) ∨ (∃ d ∈ t.out, x ∈ d.words) ∨ x ∈ t.asks := by
  simp [Tape.vis, Tape.doc, frame, Doc.words, wl, wws]
def Tape.map (g : Term → Term) (t : Tape A) : Tape A := ⟨t.rq, t.inp.map (dmap g), t.out.map (dmap g), t.asks.map g⟩
theorem frame_map (g I V) : dmap g (frame I V) = frame (I.map (dmap g)) (V.map (dmap g)) := by simp [frame, dmap, dmap_list]
theorem doc_map (g) (t : Tape A) : (t.map g).doc = dmap g t.doc := by
  simp [Tape.doc, Tape.map, dmap, frame_map, Doc.ws, dmap_list, Function.comp_def]
theorem vis_map (g) (t : Tape A) : (t.map g).vis = t.vis.map g := by rw [Tape.vis, doc_map, dmap_words]; rfl
theorem pr_map {R : Term → Term → Prop} {g} : ∀ {d : Doc Term}, (∀ x ∈ d.words, R x (g x)) → PR R d (dmap g d) := fun {d} h =>
  pr_iff.2 ⟨(dmap_skel g d).symm, fun y m => by
    rw [dmap_words, zip_map_right] at m; obtain ⟨z, u, rfl⟩ := mem_map.1 m
    obtain ⟨i, e⟩ := getElem?_of_mem u; have := getElem?_zip_eq_some.1 e
    have k : z.1 = z.2 := Option.some.inj (this.1.symm.trans this.2)
    show R z.1 (g z.2); rw [← k]; exact h _ (mem_of_getElem? this.1)⟩
theorem run_c2 {S g} {φ : List Term} (h : ∀ x ∈ φ, C2 S x (g x)) {r : Term} (k : r.wf = true) : C2 S (r.run φ) (r.run (φ.map g)) :=
  (run_cl (length_map g).symm r false k).mono fun a b m => by
    rw [zip_map_right] at m; obtain ⟨z, u, e⟩ := mem_map.1 m; cases e
    obtain ⟨i, e⟩ := getElem?_of_mem u; have := getElem?_zip_eq_some.1 e
    have k : z.1 = z.2 := Option.some.inj (this.1.symm.trans this.2)
    show C2 S z.1 (g z.2); rw [← k]; exact h _ (mem_of_getElem? this.1)
theorem vis_ask {t : Tape A} {y x} (m : x ∈ t.vis) : x ∈ ({ t with asks := y :: t.asks } : Tape A).vis := by
  simp only [mem_vis, mem_cons] at m ⊢; exact m.imp_right (·.imp_right .inr)
theorem vis_mv {t : Tape A} {a i v x} (m : x ∈ t.vis) : x ∈ (⟨a, t.inp ++ [i], v :: t.out, t.asks⟩ : Tape A).vis := by
  simp only [mem_vis] at m ⊢; exact m.imp (fun ⟨d, u, z⟩ => ⟨d, mem_append_left _ u, z⟩) (·.imp_left fun ⟨d, u, z⟩ => ⟨d, .tail _ u, z⟩)
/-- a tape carried along a matching follows the strategy under labels that agree on mates -/
theorem fol_map {S g n t} (ok : RdOk Rd) (u : BiU S) (h : Fol Rd s l n t) : (∀ x ∈ t.vis, C2 S x (g x) ∧ l' (g x) = l x) → Fol Rd s l' n (t.map g) := by
  have ob : ∀ {t : Tape A}, (∀ x ∈ t.vis, C2 S x (g x) ∧ l' (g x) = l x) → (t.map g).obs l' = t.obs l := fun {t} k => by
    simp only [Tape.obs, doc_map, dmap_dmap]; exact congrArg _ (dmap_congr fun x m => (k x m).2)
  induction h with
  | nil => exact fun _ => .nil
  | @ask n t r _ e wf ih =>
    intro k; have k0 := fun x m => k x (vis_ask m)
    have := Fol.ask (ih k0) ((congrArg s (ob k0)).trans e) wf
    rw [vis_map, ← (u _ _ _ _ (k _ (mem_vis.2 (.inr (.inr (.head _))))).1 (run_c2 (fun x m => (k0 x m).1) wf)).1 rfl] at this
    exact this
  | @mv n t a i v _ e c rd ih =>
    intro k; have k0 := fun x m => k x (vis_mv m)
    have ei : dmap (·.run (t.map g).vis) i = dmap g (dmap (·.run t.vis) i) := by
      rw [dmap_dmap, vis_map]; refine dmap_congr fun r m => ?_
      refine ((u _ _ _ _ (k _ (mem_vis.2 (.inl ⟨_, mem_append_right _ (.head _), ?_⟩))).1 (run_c2 (r := r) (fun x m => (k0 x m).1) ?_)).1 rfl).symm
      · rw [dmap_words]; exact mem_map_of_mem m
      · rcases c r m with z | ⟨_, _, rfl⟩
        · cases r <;> first | rfl | cases z
        · rfl
    have := Fol.mv (dmap g v) (ih k0) ((congrArg s (ob k0)).trans e) (by rw [vis_map, length_map]; exact c) fun y m => by
      rw [ei] at m
      obtain ⟨x, p, q⟩ := ok.2 S (frame (t.inp ++ [dmap (·.run t.vis) i]) t.out) _ y u (pr_map (g := g) fun x m => (k x (by
        simp only [frame, Doc.words, mem_append, wl] at m
        exact mem_vis.2 (m.imp (fun ⟨d, u, z⟩ => ⟨d, mem_append.2 u, z⟩) fun ⟨d, u, z⟩ => .inl ⟨d, .tail _ u, z⟩))).1) (by simpa [frame_map, Tape.map] using m)
      rw [vis_map, (u _ _ _ _ q (k0 x (rd x p)).1).1 rfl]; exact mem_map_of_mem (rd x p)
    rw [ei] at this; simpa [Tape.map] using this
theorem fol_congr {n t} (h : Fol Rd s l n t) : (∀ x ∈ t.vis, l' x = l x) → Fol Rd s l' n t := by
  have ob : ∀ {t : Tape A}, (∀ x ∈ t.vis, l' x = l x) → t.obs l' = t.obs l := fun {t} k => congrArg _ (dmap_congr k)
  induction h with
  | nil => exact fun _ => .nil
  | ask _ e wf ih => exact fun k => have k0 := fun x m => k x (vis_ask m); .ask (ih k0) ((congrArg s (ob k0)).trans e) wf
  | mv v _ e c rd ih => exact fun k => have k0 := fun x m => k x (vis_mv m); .mv v (ih k0) ((congrArg s (ob k0)).trans e) c rd
/-- what the last move may read is held -/
theorem fol_rd {n t} (ok : RdOk Rd) (h : Fol Rd s l n t) : ∀ x, Rd (frame t.inp (t.out.drop 1)) x → x ∈ t.vis := by
  induction h with
  | nil => exact fun x m => (ok.1 x m).elim
  | ask _ _ _ ih => exact fun x m => vis_ask (ih x m)
  | mv v _ _ _ rd _ => exact fun x m => vis_mv (rd x m)
/-- words asked are computed from the frame -/
theorem fol_der {S n t} (h : Fol Rd s l n t) : (∀ x ∈ (frame t.inp t.out).words, ∃ y, C2 S x y) → ∀ x ∈ t.vis, ∃ y, C2 S x y := by
  induction h with
  | nil => exact fun _ => nofun
  | @ask n t r _ _ wf ih =>
    intro k x m; have := ih k
    rcases mem_vis.1 m with m | m | m
    · exact this x (mem_vis.2 (.inl m))
    · exact this x (mem_vis.2 (.inr (.inl m)))
    · rcases mem_cons.1 m with rfl | m
      · choose! g hg using this; exact ⟨_, run_c2 hg wf⟩
      · exact this x (mem_vis.2 (.inr (.inr m)))
  | mv v _ _ _ _ ih =>
    intro k x m; simp only [frame, Doc.words, mem_append, wl] at k ih
    rcases mem_vis.1 m with m | m | m
    · exact k x (.inl (by simpa only [mem_append] using m))
    · exact k x (.inr m)
    · exact ih (fun x m => k x (m.imp (fun ⟨d, u, z⟩ => ⟨d, .inl u, z⟩) fun ⟨d, u, z⟩ => ⟨d, .tail _ u, z⟩)) x (mem_vis.2 (.inr (.inr m)))
variable {D : Design} {accts : List Acct} {roles : List Role}
theorem On.seen {t} {p : Play D accts roles} (h : On w t p) (k) : p.seen k = frame t.inp (t.out.drop k) := by
  rw [Play.seen, append_nil, h.2.1, ← h.2.2, map_drop]; rfl
theorem on_of {t} {p : Play D accts roles} (a : p.act = (t.rq.map (w · |>.1), t.rq.map (w · |>.2))) (e : p.seen 0 = frame t.inp t.out) : On w t p := by
  have := Doc.cons.inj e; exact ⟨a, by simpa using dlist_inj this.1, by simpa using dlist_inj this.2⟩
theorem kinds_eq {c : Core Term} {E} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ms.map kindM = (w.ev.map Ev.req).map kindE
  | [], _, r => by cases r; rfl
  | m :: ms, w, r => by
    rw [run_snoc] at r; obtain ⟨u, a, s⟩ := bind_some r; obtain ⟨e, _, p, _, t⟩ := step_said s
    rw [p]; simp only [map_cons, t.kind, kinds_eq ms a]
theorem all_kind {c : Core Term} {f g : Move c → Bool} (h : ∀ m m', kindM m = kindM m' → m.input = m'.input → f m = g m') :
    ∀ {a b : List (Move c)}, a.map kindM = b.map kindM → a.map Move.input = b.map Move.input → a.all f = b.all g
  | [], [], _, _ => rfl | [], _ :: _, x, _ | _ :: _, [], x, _ => nomatch x
  | m :: _, m' :: _, x, y => by injection x with x1 x; injection y with y1 y; rw [all_cons, all_cons, h m m' x1 y1, all_kind h x y]
theorem det (wi : ∀ lt, Wire (D Term (symOps lt))) (p q : Play D accts roles) (e : p.lt = q.lt) (b : p.act = q.act) (n : p.ms.map Move.input = q.ms.map Move.input) :
    p.x = q.x ∧ p.w.view = q.w.view ∧ ∀ mde P, p.good mde P = q.good mde P := by
  obtain ⟨_, _, ms, u, ok⟩ := p; cases e
  obtain rfl : u = q.w := run_det (wi _) ms.reverse q.ms.reverse (by rw [reverse_reverse]; exact ok) (by rw [reverse_reverse]; exact q.ok)
    (by have := congrArg (reverse ·.1) b; simpa [Play.act, Play.x] using this) (by rw [map_reverse, map_reverse]; exact congrArg (reverse ·.2) b)
    (by rw [map_reverse, map_reverse]; exact congrArg reverse n)
  refine ⟨rfl, rfl, fun _ _ => congrArg (fun z => _ && _ && (_ && z) && _) (all_kind (fun m m' x y => ?_) (reverse_inj.1 ?_) n)⟩
  · cases m <;> cases m' <;> first | (cases x; done) | rfl | (dsimp only; rw [y])
  · rw [← map_reverse, ← map_reverse, kinds_eq ms.reverse (by rw [reverse_reverse]; exact ok), kinds_eq q.ms.reverse (by rw [reverse_reverse]; exact q.ok)]
theorem on_pre {t : Tape A} {a i v} {p : Play D accts roles} (h : On w ⟨t.rq ++ [a], t.inp ++ [i], v :: t.out, t.asks⟩ p) :
    ∃ q : Play D accts roles, q.lt = p.lt ∧ On w t q ∧ ∃ e, p.x = q.x ++ [e] := by
  obtain ⟨lt, o, ms, u, ok⟩ := p; obtain ⟨h1, h2, h3⟩ := h
  obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
  · simp at h2
  have ok' := ok; rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, run_snoc, reverse_reverse] at ok'
  obtain ⟨u0, r, z⟩ := bind_some ok'; obtain ⟨e, d, p1, ⟨p2, _⟩, _⟩ := step_said z
  simp only [Play.act, Play.x, p1, p2, reverse_cons, map_append, map_cons, map_nil, Prod.mk.injEq, concat_eq_append, cons.injEq] at h1 h2 h3
  exact ⟨⟨lt, o, ms, u0, r⟩, rfl, ⟨Prod.ext (append_inj_left' h1.1 rfl) (append_inj_left' h1.2 rfl), append_inj_left' h2 rfl, h3.2⟩, e, by simp [Play.x, p1]⟩
theorem run_pre {n t} {p : Play D accts roles} (h : Run Rd lw s w l (n + 1) t p) : ∃ t', ∃ q : Play D accts roles, Run Rd lw s w l n t' q ∧ t'.vis ⊆ t.vis := by
  obtain ⟨e, f, o⟩ := h
  cases f with
  | ask f _ _ => exact ⟨_, p, ⟨e, f, o⟩, fun _ => vis_ask⟩
  | mv v f _ _ _ => obtain ⟨q, a, b, _⟩ := on_pre o; exact ⟨_, q, ⟨a.trans e, f, b⟩, fun _ => vis_mv⟩
theorem run_uniq (wi : ∀ lt, Wire (D Term (symOps lt))) : ∀ {n t t'} {p q : Play D accts roles}, Run Rd lw s w l n t p → Run Rd lw s w l n t' q →
    t = t' ∧ p.x = q.x ∧ ∀ mde P, p.good mde P = q.good mde P := by
  have fin : ∀ {t t' : Tape A} {p q : Play D accts roles}, p.lt = q.lt → On w t p → On w t' q → t.rq = t'.rq → t.inp = t'.inp → t.asks = t'.asks →
      t = t' ∧ p.x = q.x ∧ ∀ mde P, p.good mde P = q.good mde P := fun {t t' p q} e a b x y z => by
    have := det wi p q e (by rw [a.1, b.1, x]) (by rw [a.2.1, b.2.1, y])
    refine ⟨?_, this.1, this.2.2⟩
    have o : t.out = t'.out := by rw [← a.2.2, ← b.2.2, this.2.1, e]
    cases t; cases t'; simp_all
  intro n; induction n with
  | zero => rintro _ _ p q ⟨e, f, o⟩ ⟨e', f', o'⟩; cases f; cases f'; exact fin (e.trans e'.symm) o o' rfl rfl rfl
  | succ n ih =>
    rintro _ _ p q ⟨e, f, o⟩ ⟨e', f', o'⟩
    cases f with
    | ask f k _ =>
      cases f' with
      | ask f' k' _ => cases (ih ⟨e, f, o⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'; exact fin (e.trans e'.symm) o o' rfl rfl rfl
      | mv _ f' k' _ _ => obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨e, f, o⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
    | mv _ f k _ _ =>
      obtain ⟨_, a0, b0, _⟩ := on_pre o
      cases f' with
      | ask f' k' _ => cases (ih ⟨a0.trans e, f, b0⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'
      | mv _ f' k' _ _ =>
        obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨a0.trans e, f, b0⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
        exact fin (e.trans e'.symm) o o' rfl rfl rfl
/-- Loc for the whole view -/
theorem Loc.whole {mde P} (h : Loc D accts roles mde P Rd) (p : Play D accts roles) {lt} (g : p.good mde P = true) (o : StrictTotal lt) {V : Term → Prop}
    (a : ∀ x, x ∈ (p.seen 0).words ∨ Rd (p.seen 1) x → V x) (e : ∀ a b, V a → V b → lt a b = p.lt a b) :
    ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.good mde P = true ∧ q.seen 0 = p.seen 0 := by
  have sub : ∀ x, x ∈ (p.seen 1).words ∨ Rd (p.seen 1) x → V x := fun x m => a x (m.imp_left fun m => by
    simp only [Play.seen, Doc.words, mem_append, wl] at m ⊢
    exact m.imp_right fun ⟨d, u, z⟩ => let ⟨y, v, k⟩ := mem_map.1 u; ⟨d, mem_map.2 ⟨y, mem_of_mem_drop v, k⟩, z⟩)
  obtain ⟨q, rfl, b, c, d, f, k⟩ := h p lt g o fun x y u v => e x y (sub x u) (sub y v)
  refine ⟨q, rfl, b, c, d, ?_⟩
  have vw : ∀ d ∈ p.w.view, ∀ x ∈ d.words, V x := fun d m x u => a x (.inl (mem_append_right _ (wl.2 ⟨_, mem_map_of_mem m, mem_wire.2 u⟩)))
  unfold Play.seen at f ⊢; rw [(Doc.cons.inj f).1, drop_zero, drop_zero, k _ o]
  exact congrArg _ (congrArg _ (map_congr_left fun d m => wire_congr fun x u y v => e x y (vw d m x u) (vw d m y v)))
end LedgerRules.Law
