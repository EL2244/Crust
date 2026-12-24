import Refine.Nilas.Proof.Game.Link
/-! # A run on the code, against the relay that draws at a corruption -/
noncomputable section
namespace Refine.Nilas.Code
open Common Rust nilas Classical Function
open scoped ENNReal
variable {Y : Setting}

/-- What a corruption has shown of a run is what the run drew, and its party is corrupt. -/
def Cached (s : State) (sh : ℕ → Option Shown) : Prop :=
  ∀ ℓ d, sh ℓ = some d → ∃ x, s.runs ℓ = some x ∧ x.p ∈ s.corrupt ∧ d = (x.share, x.nonces)
def Rel' (O : Oracles) (ps : List Party) (s : State) (t : Notes) (T : Tab) (m : Nilas.State Y.P Y.I) : Prop :=
  ∃ te sh, Rel O ps s te m ∧ t = te.late sh ∧ T = te.tab ∧ Tidy te ∧ Cached s sh
def Frozen (s s' : State) : Prop := s'.corrupt = s.corrupt ∧ ∀ ℓ x, s.runs ℓ = some x → x.p ∈ s.corrupt → s'.runs ℓ = some x
theorem frozen_run (ℓ : ℕ) (s : State) (f) : Frozen s (onRun ℓ s f).2 := by
  unfold onRun
  split
  swap; · exact ⟨rfl, fun _ _ e _ => e⟩
  next r e =>
  split_ifs with c
  · exact ⟨rfl, fun _ _ e _ => e⟩
  split
  swap; · exact ⟨rfl, fun _ _ e _ => e⟩
  refine ⟨rfl, fun j x e' k => (update_of_ne ?_ ..).trans e'⟩
  rintro rfl
  cases e.symm.trans e'; exact c k
theorem host_frozen (X O) {x : Move Y} (hx : ∀ p, x ≠ .corrupt p) {s : State} (n : s.runs s.next = none) :
    Leaves (fun r => Frozen s r.2) (host X O x s) := by
  have same : Frozen s s := ⟨rfl, fun _ _ e _ => e⟩
  cases x with
  | point x => exact fun _ => same
  | offer p l i =>
    simp only [host]; split
    swap; · exact same
    split_ifs
    swap; · exact same
    refine fun _ _ => ?_
    show Frozen s (Prod.snd _)
    split
    · exact ⟨rfl, fun j x e _ => (update_of_ne (by rintro rfl; cases n.symm.trans e) ..).trans e⟩
    · exact same
    · exact same
  | «open» ℓ r τ => show Frozen s (Prod.snd _); split; exacts [frozen_run .., same]
  | commit ℓ => exact fun _ _ => frozen_run ..
  | finish ℓ r =>
    refine fun rnd => ?_
    have := frozen_run ℓ s (@finish (X O) r rnd)
    show Frozen s (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | reveal ℓ n r c M =>
    have := frozen_run ℓ s (@reveal (X O) n r c M)
    show Frozen s (Prod.snd _)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | answer ℓ n r => exact frozen_run ..
  | other p c M =>
    simp only [host]; split
    swap; · exact same
    split_ifs
    swap; · exact same
    refine fun _ => ?_
    show Frozen s (Prod.snd _)
    split <;> exact same
  | corrupt p => exact absurd rfl (hx p)
theorem fixed_leaves {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) :
    ∀ r ∈ (Common.fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ l
  | draw p k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) r hb
  | ask x k ih => exact ih _ (l _)

theorem each_sure {Z V α : Type} {ν : Z → PMF V} (T) : ∀ (n : ℕ) (q : Fin n → Prog Z (fun _ => V) α) (v : Fin n → α),
    (∀ i, lawWith (read ν) (q i) T = PMF.pure (v i, T)) → lawWith (read ν) (each n q) T = PMF.pure (v, T)
  | 0, _, v, _ => congrArg (fun v => PMF.pure (v, T)) (funext fun i => i.elim0)
  | n + 1, q, v, h => by
    refine (lawWith_bind ..).trans ?_
    rw [h, PMF.pure_bind]
    refine (lawWith_bind ..).trans ?_
    rw [each_sure T n _ (fun i => v i.succ) fun i => h i.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, T)) (Fin.cons_self_tail v)
theorem lot_sure {β : Type} {z f back} {v : β} {T : Tab} {π} (hv : v ∈ Set.range f) (e : T z = some π) :
    lawWith (read (lotLaw Y)) (lot z f back v) T = PMF.pure (π (invFun f v), T) := by
  rw [lot, if_pos hv]
  show PMF.bind (read _ z T) _ = _
  rw [read, e, Option.elim_some, PMF.pure_bind]; rfl
theorem lookup_mem {β : Type} {a : ℕ} {b : β} : ∀ {l : List (ℕ × β)}, l.lookup a = some b → (a, b) ∈ l
  | (c, d) :: l, e => by
    rw [List.lookup_cons] at e
    by_cases k : a = c
    · subst k; simp only [beq_self_eq_true] at e; cases e; exact List.mem_cons_self
    · rw [beq_false_of_ne k] at e; exact List.mem_cons_of_mem _ (lookup_mem e)
theorem reads_sure {te : NotesE} (d : Tidy te) {ℓ e} (he : te.runs ℓ = some e) {z : Nilas.Run Bytes Y.P.b} (k : Ranged z) (sh) :
    lawWith (read (lotLaw Y)) ((e.late sh).reads ℓ z) te.tab = PMF.pure (e.drawn z, te.tab) := by
  refine (lawWith_bind ..).trans ?_
  rw [lot_sure (π := e.share.2) k.1 (by simp only [NotesE.tab, he]; rfl), PMF.pure_bind]
  refine (lawWith_bind ..).trans ?_
  rw [each_sure _ _ _ (fun n => (e.drawn z).2 n.val) fun n => ?_, PMF.pure_bind]
  · refine congrArg (fun v => PMF.pure (v, _)) (Prod.ext rfl (funext fun n => ?_))
    dsimp only
    split_ifs with c
    · rfl
    · simp only [NoteE.drawn, d.2 ℓ e n he (not_lt.1 c), Option.bind_none]
  simp only [NoteE.late, NoteE.drawn]
  rcases e1 : e.nonces n.val with _ | c
  · rfl
  rcases e2 : (z.nonces n.val).or ((e.spent.zip z.spent).lookup n.val) with _ | w
  · rfl
  have : (w.y, w.op) ∈ Set.range Y.nonceFrom := by
    rcases Option.or_eq_some_iff.1 e2 with a | ⟨-, a⟩
    · exact k.2.1 n _ (by rw [a]; rfl)
    · exact k.2.2 w (List.of_mem_zip (lookup_mem a)).2
  refine (lawWith_map' ..).trans ?_
  rw [lot_sure (π := c.2) this (by simp only [NotesE.tab, he, Option.bind_some, Option.elim_some, e1]; rfl), PMF.pure_map]; rfl
theorem shows_cons (x : (ℕ × Note) × Nilas.Run Bytes Y.row.b) (l) (T : Tab) {d ds}
    (h : lawWith (read (lotLaw Y)) (x.1.2.shown.elim (x.1.2.reads x.1.1 x.2) pure) T = PMF.pure (d, T))
    (k : lawWith (read (lotLaw Y)) (shows l) T = PMF.pure (ds, T)) :
    lawWith (read (lotLaw Y)) (shows (x :: l)) T = PMF.pure (d :: ds, T) := by
  rw [shows] at k ⊢
  rw [List.mapM_cons, lawWith_bind, h, PMF.pure_bind, lawWith_bind, k, PMF.pure_bind]; rfl
theorem shows_sure {O : Oracles} {ps s te} {m : Nilas.State Y.P Y.I} {sh} (r : Rel O ps s te m) (d : Tidy te) (c : Cached s sh)
    (p : ℕ) (l : List ℕ) :
    let mine := List.zip (l.filterMap fun ℓ => (((te.late sh).runs ℓ).filter (·.p = p)).map (ℓ, ·))
      (l.filterMap fun ℓ => (m.runs ℓ).filter (·.p = p))
    let ds := l.filterMap fun ℓ => ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)
    lawWith (read (lotLaw Y)) (shows mine) te.tab = PMF.pure (ds, te.tab) ∧
      ∀ u ∈ (mine.map (·.1.1)).zip ds, ∃ x, s.runs u.1 = some x ∧ x.p = p ∧ u.2 = (x.share, x.nonces) := by
  induction l with
  | nil => exact ⟨rfl, nofun⟩
  | cons ℓ l ih =>
    have h := r.runs ℓ
    simp only [List.filterMap_cons, show (te.late sh).runs ℓ = (te.runs ℓ).map (·.late (sh ℓ)) from rfl]
    rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : te.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
      rw [e1, e2, e3] at h <;> try exact h.elim
    · exact ih
    have h' : RunRel O ps x y z := h
    have q : (y.late (sh ℓ)).p = x.p := h'.1
    by_cases a : x.p = p
    swap; · simpa only [Option.map_some, Option.filter_some, q, h'.2.1, a, decide_false, Bool.false_eq_true, if_false,
      Option.map_none] using ih
    simp only [Option.map_some, Option.filter_some, q, h'.2.1, a, decide_true, if_true, List.zip_cons_cons, List.map_cons]
    refine ⟨?_, fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ ⟨x, e1, a, rfl⟩) (ih.2 u)⟩
    refine shows_cons _ _ _ ?_ ih.1
    dsimp only
    rw [show (y.late (sh ℓ)).shown = sh ℓ from rfl]
    rcases e : sh ℓ with _ | v
    · rw [Option.elim_none, h'.2.2.2.1.2.2.2.1]; exact reads_sure d e2 h'.2.2.2.1.2.2.2.2 _
    · obtain ⟨x', k, -, rfl⟩ := c ℓ v e
      rw [Option.elim_some, Option.some.inj (e1.symm.trans k)]; rfl
theorem rel_showing {O : Oracles} {ps s s' te} {m : Nilas.State Y.P Y.I} {sh p L} (d : Tidy te) (c : Cached s sh)
    (r : Rel O ps s' { te with corrupt := p :: te.corrupt } m) (e1 : s'.runs = s.runs) (e2 : s'.corrupt = p :: s.corrupt)
    (hL : ∀ u ∈ L, ∃ x, s.runs u.1 = some x ∧ x.p = p ∧ u.2 = (x.share, x.nonces)) :
    Rel' O ps s' ((te.late sh).showing p L) te.tab m := by
  refine ⟨_, fun ℓ => (L.lookup ℓ).or (sh ℓ), r, ?_, rfl, d, fun ℓ w e => ?_⟩
  · simp only [Notes.showing, NotesE.late, Option.map_map]; rfl
  rw [e1, e2]
  rcases Option.or_eq_some_iff.1 e with b | ⟨-, b⟩
  · obtain ⟨x, k1, k2, k3⟩ := hL _ (lookup_mem b)
    exact ⟨x, k1, k2 ▸ List.mem_cons_self, k3⟩
  · obtain ⟨x, k1, k2, k3⟩ := c ℓ w b
    exact ⟨x, k1, List.mem_cons_of_mem _ k2, k3⟩

variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)
/-- The model's host on a table. -/
def hostAt (keys : List (Bytes × Kept)) (x : Nilas.Move Y.P Y.I) (m : Nilas.State Y.P Y.I) : PMF (x.Reply × Nilas.State Y.P Y.I) :=
  Common.fixed g ((Nilas.host Y.P Y.I a x m).via (Nilas.signing Y.P Y.I keys))
theorem law_below (keys) {α : Type} (p : Below Y α) (m) : Common.fixed g ((p.serve (Nilas.host Y.P Y.I a) m).via
    (Nilas.signing Y.P Y.I keys)) = lawWith (hostAt g a keys) p m := by
  induction p generalizing m with
  | ret x => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext fun b => ih b m)
  | ask x k ih =>
    refine ((congrArg (Common.fixed g) (via_bind ..)).trans (fixed_bind ..)).trans ?_
    exact congrArg _ (funext fun w => ih w.1 w.2)
theorem follows_late (x : Move Y) (hf : Follows C g a ps x) (s t T m) (r : Rel' (C.O g a) ps s t T m) :
    Coupled (fun u v => u.1 = v.1 ∧ Rel' (C.O g a) ps u.2 v.2.1 v.2.2.1 v.2.2.2) 1 0 (onCode C g a x s)
      (earlyStep (hostAt g a (keysOf ps)) x (t, T, m)) := by
  obtain ⟨te, sh, r, rfl, rfl, d, c⟩ := r
  have fresh : s.runs te.next = none := by
    have := r.runs te.next
    rw [d.1 _ le_rfl] at this
    cases e : s.runs te.next
    · rfl
    · rw [e] at this; exact this.elim
  by_cases k : ∃ p, x = .corrupt p
  swap
  · have hx := fun p e => k ⟨p, e⟩
    have f := hf s te m r
    rw [onModel, law_below, ← PMF.map_id (onCode ..)] at f
    rw [early_twin sh _ hx d (by
      cases e : sh te.next
      · rfl
      · obtain ⟨x, k, -⟩ := c _ _ e; cases fresh.symm.trans k), ← PMF.map_id (onCode ..)]
    refine Coupled.map ((coupled_supp f.of_map).mono (fun u v e => ?_) le_rfl le_rfl)
    obtain ⟨⟨e1, e2⟩, hu, hv⟩ := e
    have fr := fixed_leaves g (host_frozen C.X (C.O g a) hx (by rw [r.next, ← r.counted]; exact fresh)) u hu
    refine ⟨e1, _, sh, e2, rfl, rfl, (lawWith_leaves _ (early_tidy d x) m v hv).1, fun ℓ w e => ?_⟩
    obtain ⟨y, k1, k2, k3⟩ := c ℓ w e
    exact ⟨y, fr.2 ℓ y k1 k2, fr.1 ▸ k2, k3⟩
  obtain ⟨p, rfl⟩ := k
  have e : earlyStep (hostAt g a (keysOf ps)) (.corrupt p) (te.late sh, te.tab, m) =
    readStep (hostAt g a (keysOf ps)) (.corrupt p) (te.late sh, te.tab, m) := PMF.bind_pure _
  rw [e]
  simp only [onCode, host, readStep, hostAt, Nilas.host, r.keys, r.parties, keysOf_get]
  cases ps[p]? with
  | none => exact (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, te, sh, r, rfl, rfl, d, c⟩
  | some k =>
    obtain ⟨s1, s2⟩ := shows_sure r d c p (List.range te.next)
    refine (PMF.pure_bind _ _).symm ▸ ?_
    dsimp only
    rw [← r.counted, r.next, ← r.counted, Notes.runsOf, show (te.late sh).next = te.next from rfl, s1, PMF.pure_map]
    exact Coupled.pure ⟨by rw [r.coins]; rfl, rel_showing d c
      ⟨r.sound, rfl, congrArg _ r.corrupt, congrArg _ r.noted, rfl, rfl, r.log, r.runs, rfl, r.coins⟩ rfl rfl s2⟩

theorem coupled_run {M σ τ α : Type} {R : M → Type} {h : (x : M) → σ → PMF (R x × σ)} {k : (x : M) → τ → PMF (R x × τ)}
    {J : σ → τ → Prop} (step : ∀ x s t, J s t → Coupled (fun u v => u.1 = v.1 ∧ J u.2 v.2) 1 0 (h x s) (k x t)) (p : Prog M R α) :
    ∀ s t, J s t → Coupled (fun u v => u.1 = v.1 ∧ J u.2 v.2) 1 0 (lawWith h p s) (lawWith k p t) := by
  induction p with
  | ret a => exact fun s t j => Coupled.pure ⟨rfl, j⟩
  | draw l f ih => exact fun s t j => coupled_each l fun b => ih b s t j
  | ask x f ih =>
    intro s t j
    have := (step x s t j).bind (Rel₂ := fun u v => u.1 = v.1 ∧ J u.2 v.2) (k₂ := 1) (ε₂ := 0)
      (f := fun u => lawWith h (f u.1) u.2) (f' := fun v => lawWith k (f v.1) v.2) fun u v e => e.1 ▸ ih u.1 u.2 v.2 e.2
    rwa [one_mul, add_zero] at this
theorem fixed_serve' {M Q σ α : Type} {R : M → Type} {V : Q → Type} (g : (x : Q) → V x) (h : (x : M) → σ → Prog Q V (R x × σ))
    (p : Prog M R α) (s : σ) : Common.fixed g (p.serve h s) = lawWith (fun x s => Common.fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret x => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind ..).trans (congrArg _ (funext fun w => ih w.1 w.2))
theorem lawWith_serve' {M Q σ τ α : Type} {R : M → Type} {V : Q → Type} (h : (x : Q) → τ → PMF (V x × τ))
    (k : (x : M) → σ → Prog Q V (R x × σ)) (p : Prog M R α) (s : σ) (t : τ) : lawWith h (p.serve k s) t =
      (lawWith (fun x (u : σ × τ) => (lawWith h (k x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) p (s, t)).map
        fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw p f ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x f ih =>
    refine (lawWith_bind ..).trans ?_
    simp only [lawWith, PMF.map_bind, PMF.bind_map, ih]; rfl
theorem rel_start {O : Oracles} : Rel' (Y := Y) O ps ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩ (fun _ => none)
    ⟨keysOf ps, [], fun _ => none, 0, []⟩ :=
  ⟨⟨[], fun _ => none, 0, []⟩, fun _ => none, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩, rfl, rfl,
    ⟨fun _ _ => rfl, nofun⟩, nofun⟩
theorem carries (ok : Y.Ok) (hf : ∀ x, Follows C g a ps x) : Carries C g a ps := fun p φ φ' h1 h2 h => by
  rw [fixed_serve', law_below, lawWith_serve', mean_map]
  refine le_trans ?_ (defer (lotLaw Y) (earlyStep (hostAt g a (keysOf ps))) (readStep _) (lateStep _) Unread (step_idle _)
    (step_once _ ok) φ' h2 p _ (fun _ => none) _ fun _ c => absurd rfl c)
  refine (coupled_run (J := fun s (u : Notes × Tab × _) => Rel' (C.O g a) ps s u.1 u.2.1 u.2.2)
    (fun x s u => follows_late C g a ps x (hf x) s u.1 u.2.1 u.2.2) p _ _ (rel_start ps) _ _ h1 fun u v e => ?_).trans_eq
    (by rw [one_mul, add_zero])
  obtain ⟨e, te, -, r, -⟩ := e
  exact e ▸ h u.1 u.2 te _ r
end Refine.Nilas.Code
