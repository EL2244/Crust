import AllLive.Proof.Sessions.InvUse
import AllLive.Proof.Facts.Steer
/-! # The outer layer over the box at fixed oracles, and how its state is tied to that of the last session game -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} (g : Tbl G)

theorem avg_bind' (p : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (p.bind f) φ = avg p fun a => avg (f a) φ := avg_bind p f φ
theorem avg_map' (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := avg_map p f φ
theorem sure_le {a : α} {a' : β} {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞} (h : φ a ≤ φ' a') : avg (.pure a) φ ≤ avg (.pure a') φ' := by
  rwa [avg_pure, avg_pure]
theorem pure_pair (a : α) (t : β) : PMF.pure (a, t) = (PMF.pure a).map (·, t) := by rw [PMF.pure_map]
/-- The values of the layer's own tables. -/
def sideAt : (z : Side G) → z.Ans | .point x => g (.s x) | .digest n => g (.tok n) | .pads a j c => g (.pads a j c)
abbrev BS (G : Setting) := Held.State G.r
def sem : (y : Inner.Call G.r ⊕ Side G) → BS G → PMF (Two Inner.Call.Reply Side.Ans y × BS G)
  | .inl x, t => fixed g.f (Held.answer G.C G.qs false x t)
  | .inr z, t => .pure (sideAt g z, t)
/-- The law of the layer's code over the box. -/
def run (p : Outer.Code G α) (t : BS G) : PMF (α × BS G) := lawWith (sem g) p t
def host (x : Ora G.r G.κ ⊕ Req G) (s : Outer.State G) : Outer.Code G (Reply G x × Outer.State G) := (outer G).host x s
def right (x : Ora G.r G.κ ⊕ Req G) (s : Outer.State G × BS G) : PMF (Reply G x × Outer.State G × BS G) :=
  (run g (host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def below (b : Fixed G) (cs : List (Content G.r)) : BS G := ⟨b.k, none, cs, fun _ => none⟩
def view (E : List (Entry G.r)) (x : G.Party × Dig × Phase G.r) : G.Party × Dig × Outer.Stage G.r := (x.1, x.2.1, match x.2.2 with
  | .committed a => .committed a.cm a.sw | .revealed _ e => .revealed e
  | .flagged _ e lb _ bits => .flagged (E.findIdx (·.ssid = e.ssid)) lb bits | .spent => .spent)
def above (s : All G) (E : List (Entry G.r)) : Outer.State G :=
  ⟨s.1.k.shown G.C, s.1.ek, s.1.table, s.2.1.asked, s.2.1.dealt, s.2.1.loaded, s.2.1.states.map (view E), s.2.1.bound, s.2.2.written, E⟩
variable (b : Fixed G) (γ : Dig)
/-- The pads that the layer takes off at the last binding. -/
def full (E : Entry G.r) (e : Session G.r) (j : G.Party) : G.r.Wraps := if j ∈ G.C then g (.pads γ j (e.cms j)) else E.pads j
/-- The response of party `i` with no masks, as the box computes it. -/
def bare (c : Content G.r) (k : Fin G.r.K) (p : Pick) (i : G.Party) : Vec 5 Fq := modq ((c.y i).elim 0 (· k) + shift p.c (b.k.x i)).1
def Opened (K : Kept G) (i : G.Party) (ssid : Dig) : Prop := ∃ a e, (i, a, e) ∈ K.opened ∧ e.ssid = ssid
def Tested (K : Kept G) (i : G.Party) (ssid : Dig) : Prop := ∃ a e o, (i, a, e, o) ∈ K.tested ∧ e.ssid = ssid
/-- An entry of the layer and the content of the box with its number. -/
structure Both (s : Front G) (K : Kept G) (E : Entry G.r) (c : Content G.r) : Prop where
  opened : ∀ i a e, (i, a, e) ∈ K.opened → e.ssid = E.ssid →
    List.ofFn c.mu = e.mu ∧ c.y i = some a.y ∧ E.pads i = a.sw - cellsOf b.k.a.2 a.y
  bound : ∀ i, (c.y i).isSome → Opened K i E.ssid
  made : ∃ i, Opened K i E.ssid
  picks : ∀ p ∈ c.picks, (∀ j ∉ G.C, (c.y j).isSome) ∧
    ∀ i a e, (i, a, e) ∈ K.opened → e.ssid = E.ssid → p = picksAt g b e (full g γ E e)
  waiting : c.picks = none → ∃ j ∉ G.C, c.y j = none
  spoilt : c.spoilt → ∃ i, Tested K i E.ssid
  flags : ∀ i, (c.flags i).isSome → Tested K i E.ssid
  asked : ∀ i, (c.asked i).isSome → Tested K i E.ssid
  live : ∀ (n : ℕ) i gid a e lb picks bits, s.states[n]? = some (i, gid, .flagged a e lb picks bits) → e.ssid = E.ssid →
    c.flags i = some bits ∧ c.asked i = none
  sent : ∀ i k, (K.sent (E.ssid, k) i).isSome ↔ ∃ want ∈ c.asked i, k ∈ want
  value : ∀ i k z v, K.sent (E.ssid, k) i = some (z, v) → ∀ p ∈ c.picks, ∀ y ∈ p k,
    (E.sent k i).1 = z ∧ v = bare b c k y i + (E.sent k i).2
structure Tie (s : All G) (E : List (Entry G.r)) (cs : List (Content G.r)) : Prop where
  length : cs.length = E.length
  once : (E.map (·.ssid)).Nodup
  cover : ∀ i ssid, Opened s.2.2 i ssid → ssid ∈ E.map (·.ssid)
  sent : ∀ ssid k i, (s.2.2.sent (ssid, k) i).isSome → Tested s.2.2 i ssid
  room : ∀ i, cs.countP (fun c => (c.y i).isSome) ≤ s.2.1.bound.countP (·.1 = i)
  both : ∀ (m : ℕ) e c, E[m]? = some e → cs[m]? = some c → Both g s.1 (gidOf g s.2.1) s.2.1 s.2.2 e c
def Live (s : All G) : Prop := Inv g s ∧ s.2.2.Apart ∧ ¬ s.1.k.lost
/-- One answer of the game against one of the layer over the box. A left state that is not live is worth nothing. -/
def Step (x : Ora G.r G.κ ⊕ Req G) : Prop := ∀ s E cs (F : Reply G x × All G → ℝ≥0∞) (F' : Reply G x × Outer.State G × BS G → ℝ≥0∞),
  Live g s → Tie g s E cs → (∀ r s', ¬ Live g s' → F (r, s') = 0) →
  (∀ r s' E' cs', (Live g s' → Tie g s' E' cs') → F (r, s') ≤ F' (r, above s' E', below s'.1 cs')) →
  avg (fixed g (reply flat x s)) F ≤ avg (right g x (above s E, below s.1 cs)) F'

/-! ## Laws of the layer's code -/
variable {g b γ} {t : BS G} {cs : List (Content G.r)}
theorem run_bind (p : Outer.Code G α) (f : α → Outer.Code G β) :
    run g (p >>= f) t = (run g p t).bind fun r => run g (f r.1) r.2 := lawWith_bind p f t
theorem run_pure (a : α) : run g (pure a) t = .pure (a, t) := rfl
theorem run_map (f : α → β) (p : Outer.Code G α) : run g (f <$> p) t = (run g p t).map fun r => (f r.1, r.2) := lawWith_map f p t
theorem run_sample (p : PMF α) : run g (sample p) t = p.map (·, t) := rfl
theorem run_side (z : Side G) : run g (Outer.side z) t = .pure (sideAt g z, t) := PMF.pure_bind ..
theorem run_inner (x : Inner.Call G.r) : run g (Outer.inner x) t = fixed g.f (Held.answer G.C G.qs false x t) := PMF.bind_pure _
theorem run_fips (y : Bytes) : run g (Outer.fips y) (below b cs) = .pure (g.f y, below b cs) := (run_inner _).trans rfl
/-- Independent parts that keep the box's state. -/
theorem run_each {n : ℕ} {f : Fin n → Outer.Code G α} {law : Fin n → PMF α} (h : ∀ k, run g (f k) t = (law k).map (·, t)) :
    run g (each n f) t = (each n law).map (·, t) := by
  induction n with
  | zero => show PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]
  | succ n ih =>
    simp only [each, run_bind, h 0, PMF.bind_map, comp_def, ih fun k => h k.succ, run_pure]
    show _ = PMF.map _ ((law 0).bind fun a => (each n fun i => law i.succ).bind fun v => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]
theorem run_sure {n : ℕ} {f : Fin n → Outer.Code G α} {v : Fin n → α} (h : ∀ k, run g (f k) t = .pure (v k, t)) :
    run g (each n f) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, t)) (funext fun j => j.elim0)
  | succ n ih =>
    rw [each, run_bind, h 0, PMF.pure_bind, run_bind, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, t)) (Fin.cons_self_tail v)
theorem run_hash {p : P α} (h : NoDraw p) : run g (p.via Outer.fips) (below b cs) = .pure (eval g.f p, below b cs) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih => exact (run_bind (Outer.fips y) _).trans (by rw [run_fips, PMF.pure_bind]; exact ih _ (h _))
theorem run_digest (msg : Bytes) : run g (digest Outer.fips b.k.pk msg) (below b cs) = .pure (muAt g b msg, below b cs) := by
  rw [← via_digest, run_hash (p := digest call _ _) (noDraw_digest noDraw_call _ _), eval_digest]; rfl
theorem run_steer (A T mu w) : run g (G.r.steer Outer.fips A T mu w) (below b cs) = .pure (steerAt G.r g.f A T mu w, below b cs) := by
  have := steer_via (r := Outer.fips (G := G)) G.r call A T mu w
  simp only [Common.via_call] at this
  rw [← this, run_hash (p := G.r.steer call _ _ _ _) (noDraw_steer noDraw_call _ _ _ _ _), eval_steer]; rfl
theorem run_commit (a w gid j sd) : run g (Outer.look a w (.commit gid j sd)) t = .pure (cmAt g w gid j sd, t) := by
  simp only [Outer.look, cmAt]; cases w (gid, j, sd)
  exacts [run_side _, rfl]
theorem run_pad (a w gid j sd k) : run g (Outer.look a w (.commitPad gid j sd k)) t = .pure (padAt g w gid j sd k, t) := by
  simp only [Outer.look, padAt]; cases w (gid, j, sd)
  · rw [Option.elim, run_bind]; erw [run_side]; rw [PMF.pure_bind, run_map]; erw [run_side]; rw [PMF.pure_map]; rfl
  · rfl
theorem run_known (s : All G) (E i lb k) : run g (Outer.known (above s E) i lb k) t = .pure (knownAt g s.1 i lb k, t) := by
  rw [Outer.known, run_bind, run_sure (v := fun j => if j ∈ G.C then maskOf (g (.s (.mask (s.1.key i j) lb k))) else 0) fun j => by
    split_ifs
    exacts [by rw [run_map, run_side, PMF.pure_map]; rfl, rfl], PMF.pure_bind]; rfl

/-! ## Changes that keep the tie -/
variable {s s' : Front G} {K K' : Kept G} {E : List (Entry G.r)}
theorem Tested.more {i ssid} (h : ∀ x ∈ K.tested, x ∈ K'.tested) : Tested K i ssid → Tested K' i ssid :=
  fun ⟨a, c, o, m, e⟩ => ⟨a, c, o, h _ m, e⟩
theorem Both.more {e c} (x : Both g b γ s K e c) (op : K'.opened = K.opened) (se : ∀ k, K'.sent (e.ssid, k) = K.sent (e.ssid, k))
    (te : ∀ x ∈ K.tested, x ∈ K'.tested) (st : ∀ (n : ℕ) i gid a e' lb picks bits, s'.states[n]? = some (i, gid, .flagged a e' lb picks bits) →
      e'.ssid = e.ssid → s.states[n]? = some (i, gid, .flagged a e' lb picks bits)) : Both g b γ s' K' e c where
  opened := by rw [op]; exact x.opened
  bound := by unfold Opened; rw [op]; exact x.bound
  made := by unfold Opened; rw [op]; exact x.made
  picks := by rw [op]; exact x.picks
  waiting := x.waiting
  spoilt f := (x.spoilt f).imp fun _ => Tested.more te
  flags i f := (x.flags i f).more te
  asked i f := (x.asked i f).more te
  live n i gid a e' lb picks bits h q := x.live n i gid a e' lb picks bits (st _ _ _ _ _ _ _ _ h q) q
  sent i k := by rw [se]; exact x.sent i k
  value i k := by rw [se]; exact x.value i k
/-- A request that opens nothing, sends no response and makes no flagged state. -/
theorem Tie.more (x : Tie g (b, s, K) E cs) (gd : gidOf g s' = gidOf g s) (bd : s'.bound = s.bound) (op : K'.opened = K.opened)
    (se : K'.sent = K.sent) (te : ∀ x ∈ K.tested, x ∈ K'.tested) (st : ∀ (n : ℕ) i gid a e' lb picks bits,
      s'.states[n]? = some (i, gid, .flagged a e' lb picks bits) → s.states[n]? = some (i, gid, .flagged a e' lb picks bits)) :
    Tie g (b, s', K') E cs where
  length := x.length
  once := x.once
  cover i ssid o := x.cover i ssid (by unfold Opened at o ⊢; rwa [← op])
  sent ssid k i h := (x.sent ssid k i (by rwa [← se])).more te
  room i := bd ▸ x.room i
  both m e c he hc := gd ▸ (x.both m e c he hc).more op (fun _ => by rw [se]) te fun _ _ _ _ _ _ _ _ h _ => st _ _ _ _ _ _ _ _ h
theorem Tie.drop (x : Tie g (b, s, K) E cs) (gr : Grown g K K') (n i gid) : Tie g (b, s.put n i gid .spent, K') E cs :=
  x.more rfl rfl gr.fields.2.2.1 gr.fields.2.1 (gr.fields.2.2.2 ▸ fun _ => id) fun _ _ _ _ _ _ _ _ h =>
    (put_cases h).elim (fun y => nomatch y.2) (·.2)
theorem above_drop (gr : Grown g K K') (n i gid) :
    above (b, s.put n i gid .spent, K') E = (above (b, s, K) E).spend n i gid := by
  simp only [above, Outer.State.spend, Front.put, List.map_set, gr.fields.1]; rfl
theorem above_state {n : ℕ} {x} (h : s.states[n]? = some x) : (above (b, s, K) E).states[n]? = some (view E x) := by
  simp only [above, List.getElem?_map, h, Option.map_some]
theorem above_none {n : ℕ} (h : s.states[n]? = none) : (above (b, s, K) E).states[n]? = none := by
  simp only [above, List.getElem?_map, h, Option.map_none]
/-- The entry and the content of a session that was bound. -/
theorem Tie.find (x : Tie g (b, s, K) E cs) {ssid} (h : ssid ∈ E.map (·.ssid)) : ∃ e c, e.ssid = ssid ∧
    E[E.findIdx (·.ssid = ssid)]? = some e ∧ cs[E.findIdx (·.ssid = ssid)]? = some c := by
  obtain ⟨e, he, q⟩ := List.mem_map.1 h
  have lt : E.findIdx (·.ssid = ssid) < E.length := List.findIdx_lt_length_of_exists ⟨e, he, by simpa using q⟩
  exact ⟨E[E.findIdx (·.ssid = ssid)], cs[E.findIdx (·.ssid = ssid)]'(x.length ▸ lt), by simpa using List.findIdx_getElem (w := lt),
    List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
/-- Two places of the list of entries have two names. -/
theorem place_eq (once : (E.map (·.ssid)).Nodup) {m m' : ℕ} {e e'} (h : E[m]? = some e) (h' : E[m']? = some e') (q : e.ssid = e'.ssid) :
    m = m' := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  exact (List.Nodup.getElem_inj_iff once (hi := by simpa using l) (hj := by simpa using l')).1 (by simpa using q)
/-- A change of an entry that keeps its name keeps the view of the states. -/
theorem view_set {m : ℕ} {e e'} (h : E[m]? = some e) (q : e'.ssid = e.ssid) : view (E.set m e') = view E := by
  have : ∀ d, (E.set m e').findIdx (·.ssid = d) = E.findIdx (·.ssid = d) := fun d => by
    have a (l : List (Entry G.r)) : l.findIdx (·.ssid = d) = (l.map (·.ssid)).findIdx (· = d) := by rw [List.findIdx_map]; rfl
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
    rw [a, a, List.map_set, q, ← List.map_set, List.set_getElem_self]
  funext x; simp only [view, this]
theorem map_set_ssid {m : ℕ} {e e'} (h : E[m]? = some e) (q : e'.ssid = e.ssid) : (E.set m e').map (·.ssid) = E.map (·.ssid) := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, q, ← List.map_set, List.set_getElem_self]
theorem set_cases {δ : Type} {l : List δ} {m n : ℕ} {a x : δ} (h : (l.set m a)[n]? = some x) : (n = m ∧ x = a) ∨ (n ≠ m ∧ l[n]? = some x) := by
  by_cases e : n = m
  · subst e
    simp only [List.getElem?_set_self'] at h
    cases e : l[n]? <;> simp [e] at h
    exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨e, by simpa [List.getElem?_set_ne (Ne.symm e)] using h⟩
end AllLive.Proof.Boxed
