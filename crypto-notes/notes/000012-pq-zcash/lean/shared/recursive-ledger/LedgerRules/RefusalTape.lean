import LedgerRules.ViewLeakLaw
/-! The experiment with refused moves: the machine takes no such move, the adversary is told and plays on. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Law.RefusalLaw
open LedgerRules.Criterion LedgerRules.Criterion.TwoOrders List
variable {W A : Type} [DecidableEq W]
def _root_.LedgerRules.Law.Tape.push (t : Tape A) (a : A) (d v : Doc Term) : Tape A := ⟨t.rq ++ [a], t.inp ++ [d], v :: t.out, t.asks⟩
/-- a refusal is written on the tape as a mark and the words of the refused document -/
def _root_.LedgerRules.Law.Tape.mark (t : Tape A) (d : Doc Term) : Tape A := { t with asks := .num 0 :: d.words ++ t.asks }
def Wr (Rd : Doc Term → Term → Prop) (t : Tape A) (i : Doc Term) : Prop := (∀ r ∈ i.words, cst r = true ∨ ∃ k < t.vis.length, r = .seed k) ∧
  ∀ x, Rd (frame (t.inp ++ [dmap (·.run t.vis) i]) t.out) x → x ∈ t.vis
inductive Fol (Rd : Doc Term → Term → Prop) (No : Tape A → A → Doc Term → Prop) (s : Strat W A) (l : Term → W) : Nat → Tape A → Prop
  | nil : Fol Rd No s l 0 ⟨[], [], [], []⟩
  | ask {n t r} : Fol Rd No s l n t → s (t.obs l) = .inl r → r.wf = true → Fol Rd No s l (n + 1) { t with asks := r.run t.vis :: t.asks }
  | mv {n t a i} (v) : Fol Rd No s l n t → s (t.obs l) = .inr (a, i) → Wr Rd t i → Fol Rd No s l (n + 1) (t.push a (dmap (·.run t.vis) i) v)
  | no {n t a i} : Fol Rd No s l n t → s (t.obs l) = .inr (a, i) → Wr Rd t i → No t a (dmap (·.run t.vis) i) → Fol Rd No s l (n + 1) (t.mark (dmap (·.run t.vis) i))
abbrev acts (w : A → Ev × Nat) (rq : List A) : List Ev × List Nat := (rq.map (w · |>.1), rq.map (w · |>.2))
section
variable (D : Design) (accts : List Acct) (roles : List Role)
/-- no play takes the move; Lq: the request lists after which a refusal lets the game go on -/
def Ref (Lq : List A → Prop) (w : A → Ev × Nat) (lt : Term → Term → Bool) (t : Tape A) (a : A) (d : Doc Term) : Prop :=
  Lq (t.rq ++ [a]) ∧ ¬ ∃ v, ∃ p : Play D accts roles, p.lt = lt ∧ On w (t.push a d v) p
/-- local rerun, for all plays whose requests are in Q -/
def LocAll (Q : List Ev → Prop) (Rd : Doc Term → Term → Prop) : Prop := ∀ (p : Play D accts roles) (lt : Term → Term → Bool), Q p.act.1 → StrictTotal lt →
  (∀ a b, (a ∈ (p.seen 1).words ∨ Rd (p.seen 1) a) → (b ∈ (p.seen 1).words ∨ Rd (p.seen 1) b) → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.seen 1 = p.seen 1
end
variable {D : Design} {accts : List Acct} {roles : List Role}
def Run (Rd : Doc Term → Term → Prop) (Lq : List A → Prop) (lw : W → W → Bool) (s : Strat W A) (w : A → Ev × Nat) (l : Term → W) (n : Nat) (t : Tape A) (p : Play D accts roles) : Prop :=
  p.lt = ord lw l ∧ Fol Rd (Ref D accts roles Lq w (ord lw l)) s l n t ∧ On w t p
variable {lw : W → W → Bool} {l l' : Term → W} {Rd : Doc Term → Term → Prop} {s : Strat W A} {w : A → Ev × Nat} {No No' : Tape A → A → Doc Term → Prop} {Lq : List A → Prop}
theorem mem_mark {t : Tape A} {d x} : x ∈ (t.mark d).vis ↔ x ∈ t.vis ∨ x ∈ d.words ∨ x = .num 0 := by
  simp only [mem_vis, Tape.mark, mem_cons, mem_append, cons_append]; grind
theorem mem_push {t : Tape A} {a d v x} : x ∈ (t.push a d v).vis ↔ x ∈ t.vis ∨ x ∈ d.words ∨ x ∈ v.words := by
  simp only [mem_vis, Tape.push, mem_cons, mem_append, not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left]; grind
theorem mem_fr1 {t : Tape A} {d x} (m : x ∈ (frame (t.inp ++ [d]) t.out).words) : x ∈ t.vis ∨ x ∈ d.words := by
  simp only [mem_vis, frame, Doc.words, wl, mem_cons, mem_append, not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left] at m ⊢; grind
theorem Wr.mem {t : Tape A} {i x} (c : Wr Rd t i) (u : x ∈ (dmap (·.run t.vis) i).words) : cst x = true ∨ x ∈ t.vis := by
  rw [dmap_words] at u; obtain ⟨r, u', rfl⟩ := mem_map.1 u
  rcases c.1 r u' with z | ⟨j, z, rfl⟩
  · left; cases r <;> first | rfl | cases z
  · right; simp [Term.run, getD_eq_getElem?_getD, getElem?_eq_getElem z]
theorem Wr.map {S g} {t : Tape A} {i} (ok : RdOk Rd) (u : BiU S) (c : Wr Rd t i) (k : ∀ x, x ∈ t.vis ∨ x ∈ (dmap (·.run t.vis) i).words → C2 S x (g x)) :
    dmap (·.run (t.map g).vis) i = dmap g (dmap (·.run t.vis) i) ∧ Wr Rd (t.map g) i := by
  have ei : dmap (·.run (t.map g).vis) i = dmap g (dmap (·.run t.vis) i) := by
    rw [dmap_dmap, vis_map]; refine dmap_congr fun r m => ?_
    refine ((u _ _ _ _ (k _ (.inr ?_)) (run_c2 (r := r) (fun x m => k x (.inl m)) ?_)).1 rfl).symm
    · rw [dmap_words]; exact mem_map_of_mem m
    · rcases c.1 r m with z | ⟨_, _, rfl⟩
      · cases r <;> first | rfl | cases z
      · rfl
  refine ⟨ei, by rw [vis_map, length_map]; exact c.1, fun y m => ?_⟩
  rw [ei] at m
  obtain ⟨x, p, q⟩ := ok.2 S (frame (t.inp ++ [dmap (·.run t.vis) i]) t.out) _ y u (pr_map (g := g) fun x m => k x (mem_fr1 m)) (by simpa [frame_map, Tape.map] using m)
  rw [vis_map, (u _ _ _ _ q (k x (.inl (c.2 x p)))).1 rfl]; exact mem_map_of_mem (c.2 x p)
theorem fol_map {S g n t} {V : Term → Prop} {J : Tape A → Prop} (ok : RdOk Rd) (u : BiU S) (hV : ∀ x, V x → C2 S x (g x) ∧ l' (g x) = l x)
    (j1 : ∀ t as, J { t with asks := as } → J t) (j2 : ∀ (t : Tape A) a d v, J (t.push a d v) → J t)
    (tr : ∀ (t : Tape A) a d, J t → (∀ x, x ∈ t.vis ∨ x ∈ d.words → V x) → (∀ x, Rd (frame ((t.map g).inp ++ [dmap g d]) (t.map g).out) x → x ∈ (t.map g).vis) →
      No t a d → No' (t.map g) a (dmap g d)) (h : Fol Rd No s l n t) : J t → (∀ x ∈ t.vis, V x) → Fol Rd No' s l' n (t.map g) := by
  have ob : ∀ {t : Tape A}, (∀ x ∈ t.vis, V x) → (t.map g).obs l' = t.obs l := fun {t} k => by
    simp only [Tape.obs, doc_map, dmap_dmap]; exact congrArg _ (dmap_congr fun x m => (hV x (k x m)).2)
  induction h with
  | nil => exact fun _ _ => .nil
  | @ask n t r _ e wf ih =>
    intro j k; have k0 := fun x m => k x (vis_ask m)
    have := Fol.ask (ih (j1 _ _ j) k0) ((congrArg s (ob k0)).trans e) wf
    rw [vis_map, ← (u _ _ _ _ (hV _ (k _ (mem_vis.2 (.inr (.inr (.head _)))))).1 (run_c2 (fun x m => (hV x (k0 x m)).1) wf)).1 rfl] at this
    exact this
  | @mv n t a i v _ e c ih =>
    intro j k; have k0 := fun x m => k x (mem_push.2 (.inl m))
    obtain ⟨ei, c'⟩ := c.map ok u fun x m => (hV x (k x (mem_push.2 (m.imp_right .inl)))).1
    have := Fol.mv (dmap g v) (ih (j2 _ _ _ _ j) k0) ((congrArg s (ob k0)).trans e) c'
    rw [ei] at this; simpa [Tape.map, Tape.push] using this
  | @no n t a i _ e c z ih =>
    intro j k; have k0 := fun x m => k x (mem_mark.2 (.inl m))
    have k1 := fun x (m : _ ∨ _) => k x (mem_mark.2 (m.imp_right .inl))
    obtain ⟨ei, c'⟩ := c.map ok u fun x m => (hV x (k1 x m)).1
    have := Fol.no (ih (j1 _ _ j) k0) ((congrArg s (ob k0)).trans e) c' (ei ▸ tr t a _ (j1 _ _ j) k1 (ei ▸ c'.2) z)
    have g0 : g (.num 0) = .num 0 := (u _ _ _ _ (hV _ (k _ (mem_mark.2 (.inr (.inr rfl))))).1 (.num 0)).1 rfl
    rw [ei] at this; simpa [Tape.map, Tape.mark, g0, dmap_words] using this
theorem fol_congr {n t} (tr : ∀ (t : Tape A) a d, (∀ x, x ∈ t.vis ∨ x ∈ d.words → l' x = l x) → (∀ x, Rd (frame (t.inp ++ [d]) t.out) x → x ∈ t.vis) → No t a d → No' t a d)
    (h : Fol Rd No s l n t) : (∀ x ∈ t.vis, l' x = l x) → Fol Rd No' s l' n t := by
  have ob : ∀ {t : Tape A}, (∀ x ∈ t.vis, l' x = l x) → t.obs l' = t.obs l := fun {t} k => congrArg _ (dmap_congr k)
  induction h with
  | nil => exact fun _ => .nil
  | ask _ e wf ih => exact fun k => have k0 := fun x m => k x (vis_ask m); .ask (ih k0) ((congrArg s (ob k0)).trans e) wf
  | mv v _ e c ih => exact fun k => have k0 := fun x m => k x (mem_push.2 (.inl m)); .mv v (ih k0) ((congrArg s (ob k0)).trans e) c
  | no _ e c z ih => exact fun k => have k0 := fun x m => k x (mem_mark.2 (.inl m)); .no (ih k0) ((congrArg s (ob k0)).trans e) c (tr _ _ _ (fun x m => k x (mem_mark.2 (m.imp_right .inl))) c.2 z)
theorem fol_rd {n t} (ok : RdOk Rd) (h : Fol Rd No s l n t) : ∀ x, Rd (frame t.inp (t.out.drop 1)) x → x ∈ t.vis := by
  induction h with
  | nil => exact fun x m => (ok.1 x m).elim
  | ask _ _ _ ih => exact fun x m => vis_ask (ih x m)
  | mv v _ _ c _ => exact fun x m => mem_push.2 (.inl (c.2 x m))
  | no _ _ _ _ ih => exact fun x m => mem_mark.2 (.inl (ih x m))
theorem fol_der {S n t} (h : Fol Rd No s l n t) : (∀ x ∈ (frame t.inp t.out).words, ∃ y, C2 S x y) → ∀ x ∈ t.vis, ∃ y, C2 S x y := by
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
  | mv v _ _ _ ih =>
    intro k x m; simp only [frame, Tape.push, Doc.words, mem_append, wl] at k ih
    rcases mem_vis.1 m with m | m | m
    · exact k x (.inl (by simpa only [Tape.push, mem_append] using m))
    · exact k x (.inr m)
    · exact ih (fun x m => k x (m.imp (fun ⟨d, u, z⟩ => ⟨d, .inl u, z⟩) fun ⟨d, u, z⟩ => ⟨d, .tail _ u, z⟩)) x (mem_vis.2 (.inr (.inr m)))
  | no _ _ c _ ih =>
    intro k x m
    rcases mem_mark.1 m with m | m | rfl
    · exact ih k x m
    · exact (c.mem m).elim (fun z => ⟨_, cst_self z⟩) (ih k x)
    · exact ⟨_, .num 0⟩
theorem run_pre {n t} {p : Play D accts roles} (h : Run Rd Lq lw s w l (n + 1) t p) : ∃ t', ∃ q : Play D accts roles, Run Rd Lq lw s w l n t' q ∧ t'.vis ⊆ t.vis := by
  obtain ⟨e, f, o⟩ := h
  cases f with
  | ask f _ _ => exact ⟨_, p, ⟨e, f, o⟩, fun _ => vis_ask⟩
  | mv v f _ _ => obtain ⟨q, a, b, _⟩ := on_pre o; exact ⟨_, q, ⟨a.trans e, f, b⟩, fun _ => vis_mv⟩
  | no f _ _ _ => exact ⟨_, p, ⟨e, f, o⟩, fun _ m => mem_mark.2 (.inl m)⟩
theorem run_uniq (wi : ∀ lt, Wire (D Term (symOps lt))) : ∀ {n t t'} {p q : Play D accts roles}, Run Rd Lq lw s w l n t p → Run Rd Lq lw s w l n t' q →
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
      | mv _ f' k' _ => obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨e, f, o⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
      | no f' k' _ _ => cases (ih ⟨e, f, o⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'
    | mv _ f k _ =>
      obtain ⟨_, a0, b0, _⟩ := on_pre o
      cases f' with
      | ask f' k' _ => cases (ih ⟨a0.trans e, f, b0⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'
      | mv _ f' k' _ =>
        obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨a0.trans e, f, b0⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'
        exact fin (e.trans e'.symm) o o' rfl rfl rfl
      | no f' k' _ z => cases (ih ⟨a0.trans e, f, b0⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'; exact absurd ⟨_, p, e, o⟩ z.2
    | no f k _ z =>
      cases f' with
      | ask f' k' _ => cases (ih ⟨e, f, o⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'
      | mv _ f' k' _ => obtain ⟨_, a, b, _⟩ := on_pre o'; cases (ih ⟨e, f, o⟩ ⟨a.trans e', f', b⟩).1; cases k.symm.trans k'; exact absurd ⟨_, q, e', o'⟩ z.2
      | no f' k' _ _ => cases (ih ⟨e, f, o⟩ ⟨e', f', o'⟩).1; cases k.symm.trans k'; exact fin (e.trans e'.symm) o o' rfl rfl rfl
/-- the last move of a play -/
theorem last (p : Play D accts roles) (h : p.ms ≠ []) : ∃ ms m u, ∃ r : run (symEnv accts roles p.lt) (World.start _) ms = some u,
    p.ms = ms ++ [m] ∧ step (symEnv accts roles p.lt) u m = some p.w := by
  obtain ⟨lt, o, ms, u, ok⟩ := p
  obtain rfl | ⟨ms, m, rfl⟩ := eq_nil_or_concat ms
  · exact absurd rfl h
  have ok' := ok; rw [concat_eq_append, ← reverse_reverse ms, ← reverse_cons, run_snoc, reverse_reverse] at ok'
  obtain ⟨u0, r, z⟩ := bind_some ok'; exact ⟨ms, m, u0, r, concat_eq_append, z⟩
theorem on_push {t : Tape A} {a d} {p : Play D accts roles} (x : p.act = acts w (t.rq ++ [a])) (e : p.seen 1 = frame (t.inp ++ [d]) t.out) : ∃ v, On w (t.push a d v) p := by
  have := Doc.cons.inj e; have i := dlist_inj this.1; have o := dlist_inj this.2; rw [append_nil] at i
  obtain ⟨_, _, _, _, _, z⟩ := last p fun z => by rw [z] at i; simp at i
  obtain ⟨_, v, _, ⟨p2, _⟩, _⟩ := step_said z
  exact ⟨v.wire p.lt, x, i, by rw [p2] at o ⊢; exact congrArg _ o⟩
theorem seen_push {t : Tape A} {a d v} {p : Play D accts roles} (h : On w (t.push a d v) p) : p.seen 1 = frame (t.inp ++ [d]) t.out := h.seen 1
theorem seen_more {t : Tape A} {p : Play D accts roles} (h : On w t p) (d) : p.seen 0 [d] = frame (t.inp ++ [d]) t.out := by
  rw [Play.seen, h.2.1, drop_zero, h.2.2]; rfl
/-- a move taken under one order is taken under every order that agrees on what it reads -/
theorem retake {Q} (la : LocAll D accts roles Q Rd) {t : Tape A} {a d v lt} {p : Play D accts roles} (h : On w (t.push a d v) p) (q : Q (acts w (t.rq ++ [a])).1) (o : StrictTotal lt)
    (rd : ∀ x, Rd (frame (t.inp ++ [d]) t.out) x → x ∈ t.vis) (e : ∀ a b, a ∈ t.vis ∨ a ∈ d.words → b ∈ t.vis ∨ b ∈ d.words → lt a b = p.lt a b) :
    ∃ v, ∃ q : Play D accts roles, q.lt = lt ∧ On w (t.push a d v) q := by
  have k : ∀ x, x ∈ (p.seen 1).words ∨ Rd (p.seen 1) x → x ∈ t.vis ∨ x ∈ d.words := fun x m => by
    rw [seen_push h] at m; exact m.elim mem_fr1 fun m => .inl (rd x m)
  obtain ⟨r, a1, a2, a3⟩ := la p lt (h.1 ▸ q) o fun a b x y => e a b (k a x) (k b y)
  obtain ⟨v, z⟩ := on_push (a2.trans h.1) (a3.trans (seen_push h)); exact ⟨v, r, a1, z⟩
theorem ref_congr {Q} (la : LocAll D accts roles Q Rd) (hq : ∀ r, Lq r → Q (acts w r).1) (tw : StrictTotal lw) (t : Tape A) (a d)
    (k : ∀ x, x ∈ t.vis ∨ x ∈ d.words → l' x = l x) (rd : ∀ x, Rd (frame (t.inp ++ [d]) t.out) x → x ∈ t.vis)
    (z : Ref D accts roles Lq w (ord lw l) t a d) : Ref D accts roles Lq w (ord lw l') t a d :=
  ⟨z.1, fun ⟨_, p, e, o⟩ => z.2 (retake la o (hq _ z.1) (ord_total tw l) rd fun a b x y => by rw [e, ord, ord, k a x, k b y])⟩
end LedgerRules.Law.RefusalLaw
