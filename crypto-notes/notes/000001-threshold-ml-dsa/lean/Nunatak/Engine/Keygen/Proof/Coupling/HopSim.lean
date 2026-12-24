import Nunatak.Engine.Keygen.Proof.Coupling.HopStep
/-! # From the simulator's game to the game over one table

The two games run the adversary under hosts that answer each call alike and keep a relation of their states, until a key
of an honest pair is hit: the runs are equal but for the tables of the random functions, which the points of the run mirror,
and the oracles' table is tied to the table of points. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β γ : Type}

theorem getElem?_snoc (l : List α) (x : α) (j : ℕ) : (l ++ [x])[j]? = if j = l.length then some x else l[j]? := by
  rcases lt_trichotomy j l.length with h | h | h
  · rw [List.getElem?_append_left h, if_neg h.ne]
  · subst h; simp
  · rw [if_neg h.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
theorem getElem?_put {l : List α} {k : ℕ} {r : α} (h : l[k]? = some r) (x : α) (j : ℕ) :
    (l.set k x)[j]? = if j = k then some x else l[j]? := by
  split_ifs with e
  · subst e; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
  · exact List.getElem?_set_ne (Ne.symm e)

/-- The tables of a new run. -/
def noTables : Tables G Yb := (fun _ => none, fun _ _ => none)
theorem after_tables (r : Run G κ Yb) (tb : Tables G Yb) (i : Party) (s : ℕ) (o : Option (Outbox G κ × PState G κ)) :
    ({ r with tables := tb } : Run G κ Yb).after i s o = { r.after i s o with tables := tb } := by
  rcases o with _ | ⟨_, _⟩ <;> rfl

variable [Fintype Yb] [Nonempty Yb] {T : Table G κ Yb} {O : OTab G κ}

theorem hop_sample {Rel : α × Table G κ Yb → β × OTab G κ → Prop} (l : PMF γ) {f : γ → TProg G κ Yb α}
    {g : γ → OProg G κ β} (h : ∀ x, Hop Rel (f x) T (g x) O) : Hop Rel (sample l >>= f) T (sample l >>= g) O := by
  unfold Hop Until; rw [lawWith_sample_seq, lawWith_sample_seq]
  exact (Joint.refl l (Rel := Eq) fun _ _ => rfl).bind fun a _ e => e ▸ h a
/-- One program under two hosts that answer each call alike. -/
theorem hop_serve {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → TProg G κ Yb (R x × σ)}
    {h' : (x : Q) → τ → OProg G κ (R x × τ)} {Inv : σ → Table G κ Yb → τ → OTab G κ → Prop}
    (hh : ∀ x s T t O, Inv s T t O → Hop (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2) (h x s) T (h' x t) O)
    (p : Prog Q R α) {s : σ} {t : τ} (i : Inv s T t O) :
    Hop (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2) (p.serve h s) T (p.serve h' t) O := by
  induction p using Prog.induction_do generalizing s t T O with
  | hp a => exact Until.pure ⟨rfl, i⟩
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left]; exact hop_sample l fun x => ih x i
  | hc x k ih =>
    simp only [serve_seq, serve_call]
    exact Until.bind hit_sticky (hh x s T t O i) fun a b _ e => e.1 ▸ ih a.1.1 e.2

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

theorem hop_draw (roles : Roles) {Rel : α × Table G κ Yb → β × OTab G κ → Prop} {f : Run G κ Yb → TProg G κ Yb α}
    {g : Run G κ Yb → OProg G κ β}
    (h : ∀ r : Run G κ Yb, r.tables = noTables → (∀ k, Good c T k r) → Hop Rel (f r) T (g r) O) :
    Hop Rel (Run.draw roles >>= f) T (Run.draw roles >>= g) O := by
  simp only [Run.draw, bind_assoc, pure_bind]
  exact hop_sample _ fun _ => hop_sample _ fun _ => hop_sample _ fun _ => h _ rfl fun k => Good.init T k ..

/-- A read of a record of the batches under the honest pair's key. -/
theorem hop_batch (t : Tie T O) {k : ℕ} {tb : Tables G Yb} (m : Mirror T k tb) (s x : Str64) :
    Hop (fun a b => a.1 = b.1.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k (tb.1, update tb.2 s b.1.2))
      (at' (Yb := Yb) (.batch k s x)) T (lookupRec (tb.2 s) (.inl x)) O := by
  refine (hop_look t (tb.2 s) (.inl x) (z := .batch k s x) _ unif_fst (m.batch s x) rfl (by simp)).mono ?_
  rintro _ ⟨⟨w, N⟩, O'⟩ - ⟨rfl, e, t'⟩
  dsimp only at e; subst e
  refine ⟨rfl, t', fun s' => by simpa using m.pair s', fun s' => ?_, fun s' => ?_, fun s' x' => ?_⟩
  · by_cases h : s' = s
    · subst h; simpa using m.vals s'
    · simpa [h] using m.vals s'
  · by_cases h : s' = s
    · subst h; simpa using m.keys s'
    · simpa [h] using m.keys s'
  · by_cases h : s' = s
    · subst h
      by_cases h' : x' = x
      · subst h'; simp
      · simpa [h'] using m.batch s' x'
    · simpa [h] using m.batch s' x'

/-- Run `k` of the two games: equal but for the tables, which the points mirror. -/
def Slot (T : Table G κ Yb) (k : ℕ) (o o' : Option (Run G κ Yb)) : Prop :=
  ∃ tb, o' = o.map (fun r => { r with tables := tb }) ∧ Mirror T k tb ∧ (o = none → tb = noTables) ∧
    ∀ r, o = some r → Good c T k r
omit [Fintype Yb] [Nonempty Yb] in
variable {c} in
theorem Slot.mono {T T' : Table G κ Yb} {k : ℕ} {o o' : Option (Run G κ Yb)} (h : Slot c T k o o') (e : Extends T T')
    (e' : ∀ z, Pt.run z = some k → T' z = T z) : Slot c T' k o o' :=
  let ⟨tb, h1, h2, h3, h4⟩ := h
  ⟨tb, h1, h2.congr fun z hz _ => e' z hz, h3, fun r hr => (h4 r hr).mono e⟩
/-- The relation of the states of the two games. -/
def SimInv (s : List (Run G κ Yb)) (T : Table G κ Yb) (s' : List (Run G κ Yb)) (O : OTab G κ) : Prop :=
  Tie T O ∧ s.length = s'.length ∧ ∀ k, Slot c T k s[k]? s'[k]?

/-- Passes the calls of the oracles on, in a game with no outer calls. -/
def close : (x : Call G κ ⊕ Empty) → OProg G κ (Two Call.Reply (fun e : Empty => (e.elim : Type)) x)
  | .inl x => call x
  | .inr e => e.elim
omit [Fintype Yb] [Nonempty Yb] in
theorem via_close (p : OProg G κ α) : (p.via oracle).via close = p := by
  rw [via_via]; exact (congrArg p.via (funext fun x => via_call _ _)).trans (via_self p)

theorem sim_answer (x : Call G κ ⊕ Ask G κ Yb) (s : List (Run G κ Yb)) (T : Table G κ Yb) (s' : List (Run G κ Yb))
    (O : OTab G κ) (h : SimInv c s T s' O) :
    Hop (fun a b => a.1.1 = b.1.1 ∧ SimInv c a.1.2 a.2 b.1.2 b.2) (simHost F c expandA x s) T
      ((host F c expandA (fun _ => .sim) x s').via close) O := by
  obtain ⟨t, hl, hs⟩ := h
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · simp only [simHost, host, via_map]
    exact Until.map ((hop_pub t x).mono_support fun a ha _ _ _ r => ⟨r.1, r.2.2, hl, fun k =>
      (hs k).mono (run_extends _ _ _ _ a ha) fun z hz => fixes_pub x T a ha z (by simp [hz])⟩)
  · simp only [simHost, host, via_bind, via_pure]
    refine hop_draw c roles fun r hr g => Until.pure ⟨trivial, t, by simp [hl], fun k => ?_⟩
    simp only [getElem?_snoc, ← hl]
    split_ifs with e
    · obtain ⟨tb, -, m, h3, -⟩ := hs k
      obtain rfl := h3 (by simp [e])
      exact ⟨_, by rw [← hr]; rfl, m, by simp, fun _ e => by cases e; exact g k⟩
    · exact hs k
  · obtain ⟨tb, e', m, -, g⟩ := hs k
    rcases e : s[k]? with _ | r <;> rw [e] at e' <;> simp only [simHost, host, e, e', Option.map_none, Option.map_some]
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    split_ifs with hd
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    have hi : i ≠ c := fun h => hd (Or.inl h)
    simp only [runStep, serve_sim, via_bind, via_map, via_close, via_pure, bind_map_left, after_tables]
    refine Until.bind hit_sticky ((hop_step F c expandA (g r e) hi t m _ bad honest).mono_support
      (Rel' := fun a b => a.1 = b.1.1 ∧ SimInv c (s.set k (r.after i (r.party i).stage a.1)) a.2
        (s'.set k { r.after i (r.party i).stage a.1 with tables := b.1.2 }) b.2) ?_) ?_
    · refine fun a ha b _ _ x => ⟨x.1, x.2.1, by simp [hl], fun j => ?_⟩
      rw [getElem?_put e, getElem?_put e']
      split_ifs with hj
      · subst hj
        exact ⟨_, rfl, x.2.2, by simp, fun _ e'' => by cases e''; exact (g r e).step F expandA hi false _ bad honest a ha⟩
      · exact (hs j).mono (run_extends _ _ _ _ a ha) fun z hz =>
          fixes_pStep F c expandA k r i _ _ T a ha z (Or.inl (by simp [hz, hj]))
    · rintro ⟨o, T'⟩ ⟨⟨_, tb'⟩, O'⟩ - ⟨rfl, h⟩
      exact Until.pure ⟨rfl, h⟩
  · obtain ⟨tb, e', -⟩ := hs k
    refine Until.pure ⟨?_, t, hl, hs⟩
    rw [e']; cases s[k]? <;> rfl
  · obtain ⟨tb, e', m, -, g⟩ := hs k
    rcases e : s[k]? with _ | r <;> rw [e] at e' <;> simp only [simHost, host, e, e', Option.map_none, Option.map_some]
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    split_ifs with h1 h2
    · exact Until.pure ⟨rfl, t, hl, hs⟩
    · simp only [valsRec, Mode.sim, via_bind, via_map, via_lookupRec, via_pure, bind_map_left]
      rw [bind_pure_comp]
      refine Until.map ((hop_batch t m _ x).mono_support fun a ha b _ _ y => ⟨by rw [y.1], y.2.1, by simp [hl], fun j => ?_⟩)
      rw [getElem?_put e']
      split_ifs with hj
      · subst hj
        rw [e]
        exact ⟨_, rfl, y.2.2, by simp, fun _ e'' => by cases e''; exact (g r e).mono (run_extends _ _ _ _ a ha)⟩
      · exact (hs j).mono (run_extends _ _ _ _ a ha) fun z hz =>
          Fixes.point (S := fun z => z.run = some j) (by simpa [Pt.run] using Ne.symm hj) T a ha z hz
    · exact Until.pure ⟨rfl, t, hl, hs⟩
  · obtain ⟨tb, e', -⟩ := hs k
    refine Until.pure ⟨?_, t, hl, hs⟩
    show (s[k]?.bind fun r => linkOf c r i) = (s'[k]?.bind fun r => linkOf c r i)
    rw [e']; cases s[k]? <;> rfl

omit [Fintype Yb] [Nonempty Yb] in
theorem holds_iff {T : Table G κ Yb} {k : ℕ} {tb : Tables G Yb} (m : Mirror T k tb) (r : Run G κ Yb) :
    HoldsIn F c T k r ↔ ({ r with tables := tb } : Run G κ Yb).Holds F c := by
  have e : ∀ i p, valuesIn F c T k r i p = plainOf (({ r with tables := tb } : Run G κ Yb).values F c i p) := fun i p => by
    simp only [valuesIn, valsAt, Run.values, m.vals]
    split_ifs
    · cases tb.2 (r.party i).sid (.inr (r.party i).sid) <;> rfl
    · rfl
  simp only [HoldsIn, e]
  rfl

/-- **From the simulator's game to the game over one table.** -/
theorem simHop (A : Adversary G κ Yb) : SimHop F c expandA A := by
  have j := hop_serve (sim_answer F c expandA) A (T := fun _ => none) (O := fun _ => none) (s := []) (t := [])
    ⟨.empty, rfl, fun k => ⟨noTables, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl,
      fun _ e => by cases e⟩⟩
  rw [← via_serve] at j
  unfold SimHop
  rw [← mean_add]
  refine (Joint.symm j).mean_le fun b a e => ?_
  rcases e with d | ⟨e, -, -, hs⟩
  · rw [ind_pos d]; exact (ind_le_one _).trans le_add_self
  refine (ind_mono fun ⟨h1, h2⟩ => ⟨e ▸ h1, fun ⟨k, r, hr, h3, h4⟩ => h2 ?_⟩).trans le_self_add
  obtain ⟨tb, e', m, -⟩ := hs k
  rw [hr] at e'
  exact ⟨_, List.mem_of_getElem? e', h3, fun h => h4 ((holds_iff F c m r).2 h)⟩

end Nunatak.Engine.Keygen.Couple
