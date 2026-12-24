import Refine.Nilas.Proof.Leak.Model
import Nilas.Proof.LeakQuantum
/-! # With leaks, the forger for a party never shows the coins of that party -/
noncomputable section
namespace Refine.Nilas.Leaky
open Common Function Classical Nilas.FitsProof
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms
  Served Near
variable {Y : Setting} (p : ℕ) (a : Rho × Mat)

/-! ## One move of the forger's host -/
abbrev Owners := ℕ → Option ℕ
/-- How two replies to a move may differ, and how the parties of the runs and their count go on. -/
def Post (own : Owners) (k : ℕ) (L : Owners → ℕ → Prop) : (x : Nilas.Leak.Call Y.P Y.I) → Nilas.Leak.Reply Y.P Y.I x →
    Nilas.Leak.Reply Y.P Y.I x → Prop
  | .inl (.offer q ..), r, r' => r = r' ∧ if r.isOk then L (update own k (some q)) (k + 1) else L own k
  | .inl (.finish ℓ _), r, r' => L own k ∧ (r = r' ∧ ¬ r.isOk ∨ ∃ w w', r = .ok w ∧ r' = .ok w' ∧
      if own ℓ = some p then Veiled (some w) (some w') else some w = some w')
  | .inl (.other q ..), r, r' => L own k ∧ if q = p then Veiled r r' else r = r'
  | .inl (.corrupt q), r, r' => L own k ∧ r = r' ∧ (q = p → r = none)
  | _, r, r' => L own k ∧ r = r'
theorem Post.mono {own k} {L L' : Owners → ℕ → Prop} (h : ∀ o j, L o j → L' o j) {x : Nilas.Leak.Call Y.P Y.I} {r r'}
    (c : Post p own k L x r r') : Post p own k L' x r r' := by
  rcases x with x | ℓ
  · cases x <;> first | exact ⟨h _ _ c.1, c.2⟩ | (refine ⟨c.1, ?_⟩; have := c.2; split_ifs at this ⊢ <;> exact h _ _ this)
  · exact ⟨h _ _ c.1, c.2⟩
/-- The parties of the runs and their count. -/
def Counts (m : Nilas.State Y.P Y.I) (own : Owners) (k : ℕ) : Prop := m.next = k ∧ ∀ j, (m.runs j).map (·.p) = own j
theorem twin_euf (y : Nilas.Move Y.P Y.I) {m own k} (c : Counts m own k) :
    Twin (Below.ans p) (fun r r' => r'.2 = r.2 ∧ Post p own k (Counts r.2) (.inl y) r.1 r'.1)
      (Nilas.Layers.eufHost Y.P Y.I p a y m) (Nilas.Layers.eufHost Y.P Y.I p a y m) := by
  have same {m'} (s : Same m m') : Counts m' own k := ⟨s.1.trans c.1, fun j => (s.2 j).trans (c.2 j)⟩
  have run {α : Type} (ℓ) {f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)}
      (l : ∀ r, Leaves (·.2.p = r.p) (f r)) : Twin (Below.ans p) (fun r r' => r'.2 = r.2 ∧ Counts r.2 own k ∧ r.1 = r'.1)
        (Nilas.onRun Y.P Y.I ℓ m f) (Nilas.onRun Y.P Y.I ℓ m f) := by
    simpa using (twin_onRun p ℓ m l).map (f := id) (f' := id) (E' := fun r r' => r'.2 = r.2 ∧ Counts r.2 own k ∧ r.1 = r'.1)
      fun u v e => ⟨by rw [e.1], same e.2.1, by rw [e.1]⟩
  cases y with
  | point x => exact (Twin.one (A := Below.ans p) (.inl x)).bind fun _ _ e => .ret ⟨rfl, c, e⟩
  | offer q L i =>
    simp only [Nilas.Layers.eufHost, Nilas.host]
    split
    · split_ifs
      swap; · exact .ret ⟨rfl, rfl, c⟩
      refine .draw _ fun s => .draw _ fun op => (twin_lift p (F := fun v : Nilas.Run Bytes Y.P.b × _ => v.1.p = q)
        (c := Nilas.offer Y.P a q L i s op) fun _ _ => rfl).bind fun u v e =>
        .ret ⟨by rw [e.1], by rw [e.1], congrArg (· + 1) c.1, fun j => ?_⟩
      rw [← c.1]
      by_cases d : j = m.next
      · subst d; simp only [update_self, Option.map_some, e.2]
      · simp only [update_of_ne d, c.2]
    · exact .ret ⟨rfl, rfl, c⟩
  | «open» ℓ => exact run ℓ fun r => party_open _ r ..
  | commit ℓ => exact .draw _ fun _ => .draw _ fun _ => run ℓ fun r => party_commit _ a r ..
  | finish ℓ ops =>
    refine (twin_onRun p ℓ m fun r => party_finish _ a r ops).bind fun u v w => ?_
    obtain ⟨rfl, s, e⟩ := w
    obtain ⟨_ | mm, m'⟩ := u
    · exact .ret ⟨rfl, same s, .inl ⟨rfl, nofun⟩⟩
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (e rfl)
    have o : own ℓ = some z.p := by rw [← c.2, ez]; rfl
    dsimp only
    rw [ez, Option.elim_some]
    refine (twin_signBy z.p mm).bind fun σ σ' w => .ret ⟨rfl, same s, ?_⟩
    rcases σ with _ | σ <;> rcases σ' with _ | σ'
    · exact .inl ⟨rfl, nofun⟩
    · split at w <;> cases w
    · split at w <;> cases w
    · exact .inr ⟨σ, σ', rfl, rfl, by simpa only [o, Option.some.injEq] using w⟩
  | reveal ℓ n salt ds sum ctx M =>
    refine (run ℓ fun r => party_reveal _ a r ..).bind fun ⟨u, m'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    refine .ret ⟨rfl, ?_, rfl⟩
    dsimp only; split <;> exact s
  | answer ℓ => exact run ℓ fun r => party_answer _ a r ..
  | other q ctx M =>
    have none : if q = p then Veiled none none else (none : Option Bytes) = none := by split_ifs <;> rfl
    simp only [Nilas.Layers.eufHost, Nilas.host]
    cases m.keys[q]?
    · exact Twin.ret ⟨rfl, c, none⟩
    · exact Twin.ite ((twin_signBy q _).map fun _ _ w => ⟨rfl, c, w⟩) (.ret ⟨rfl, c, none⟩)
  | corrupt q =>
    simp only [Nilas.Layers.eufHost, Nilas.host]
    split_ifs with d
    · exact .ret ⟨rfl, c, rfl, fun _ => rfl⟩
    split
    · exact .ret ⟨rfl, c, rfl, fun e => absurd e d⟩
    · exact .ret ⟨rfl, c, rfl, fun _ => rfl⟩

/-! ## The relay over a host of this kind -/
section Relay
variable {τ : Type} (K : (x : Nilas.Leak.Call Y.P Y.I) → τ → Nilas.Full Y.P Y.I (Nilas.Leak.Reply Y.P Y.I x × τ))
  (Link : τ → Owners → ℕ → Prop)
def Veils : Prop := ∀ x u own k, Link u own k →
  Twin (Below.ans p) (fun r r' => r'.2 = r.2 ∧ Post p own k (Link r.2) x r.1 r'.1) (K x u) (K x u)
def Near (t t' : Notes) (u : τ) : Prop := (∃ c, t' = { t with coins := c } ∧ c.filter (·.1 ≠ p) = t.coins.filter (·.1 ≠ p)) ∧
  Link u (fun j => (t.runs j).map (·.p)) t.next
abbrev Served {α : Type} (q q' : Code.Below Y (α × Notes)) (u : τ) : Prop :=
  Twin (Below.ans p) (fun r r' => r.1.1 = r'.1.1 ∧ r'.2 = r.2 ∧ Near p Link r.1.2 r'.1.2 r.2)
    (q.serve (fun y => K (.inl y)) u) (q'.serve (fun y => K (.inl y)) u)
variable {p K Link}
theorem Near.update {t c u u'} (h : Near p Link t { t with coins := c } u) (s : Link u' (fun j => (t.runs j).map (·.p)) t.next)
    {ℓ y y'} (e : t.runs ℓ = some y) (e' : y'.p = y.p) : Near p Link { t with runs := update t.runs ℓ (some y') }
      { t with runs := update t.runs ℓ (some y'), coins := c } u' := by
  obtain ⟨⟨c', e1, e2⟩, -⟩ := h
  cases e1
  refine ⟨⟨c, rfl, e2⟩, ?_⟩
  convert s using 2 with j
  by_cases d : j = ℓ
  · subst d; simp only [update_self, e, Option.map_some, e']
  · simp only [update_of_ne d]
theorem Near.signed {t c u} (h : Near p Link t { t with coins := c } u) {q : ℕ} {v v' : Bytes}
    (e : if q = p then Veiled (some v) (some v') else some v = some v') :
    (t.signed q v).1 = (Notes.signed { t with coins := c } q v').1 ∧
      Near p Link (t.signed q v).2 { (t.signed q v).2 with coins := (q, Rust.fix 32 v') :: c } u := by
  obtain ⟨⟨c', e1, e2⟩, h2⟩ := h
  cases e1
  split_ifs at e with d
  · exact ⟨Option.some.inj e, ⟨_, rfl, by simpa [Notes.signed, d] using e2⟩, h2⟩
  · cases e; exact ⟨rfl, ⟨_, rfl, by simpa [Notes.signed, d] using e2⟩, h2⟩
theorem served_relay (hK : Veils p K Link) {x : Code.Move Y} (hx : ∀ q, x ≠ .corrupt q) {t c u}
    (h : Near p Link t { t with coins := c } u) : Served p K Link (Code.relay x t) (Code.relay x { t with coins := c }) u := by
  have note (ℓ fits) {f f' : Note → Code.Below Y (Said × Notes)} (k : ∀ y, t.runs ℓ = some y → Served p K Link (f y) (f' y) u) :
      Served p K Link (onNote ℓ t fits f) (onNote ℓ { t with coins := c } fits f') u := by
    unfold onNote
    dsimp only
    split
    · next y e => split_ifs; exacts [k y e, .ret ⟨rfl, rfl, h⟩]
    · exact .ret ⟨rfl, rfl, h⟩
  have no {ℓ y y'} (e : t.runs ℓ = some y) (e' : y'.p = y.p) (k) :
      Served p K Link (refuse ℓ t k y') (refuse ℓ { t with coins := c } k y') u := .ret ⟨rfl, rfl, h.update h.2 e e'⟩
  cases x with
  | point x => exact (hK (.inl (.point x)) u _ _ h.2).bind fun r r' e => .ret ⟨e.2.2, e.1, h.1, e.2.1⟩
  | offer q l i =>
    simp only [Code.relay]
    split_ifs
    swap; · exact .ret ⟨rfl, rfl, h⟩
    refine .draw _ fun seed => (hK (.inl (.offer q _ _)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ e => ?_
    dsimp only [Post] at e
    obtain ⟨rfl, rfl, e⟩ := e
    rcases r with _ | v
    · exact .ret ⟨rfl, rfl, h.1, e⟩
    obtain ⟨⟨c', e1, e2⟩, -⟩ := h
    cases e1
    refine .ret ⟨rfl, rfl, ⟨c, rfl, e2⟩, ?_⟩
    replace e : Link _ _ _ := e
    convert e using 2 with j
    by_cases d : j = t.next
    · subst d; simp only [update_self, Option.map_some]
    · simp only [update_of_ne d]
  | «open» ℓ r τ =>
    refine note _ _ fun y e => ?_
    dsimp only; split; · exact no e (by rfl) _
    split; · exact no e (by rfl) _
    split; · exact no e (by rfl) _
    refine (hK (.inl (.open ..)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    cases r <;> exact .ret ⟨rfl, rfl, h.update s e (by rfl)⟩
  | commit ℓ =>
    refine note _ _ fun y e => .draw _ fun _ => (hK (.inl (.commit ℓ)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    cases r <;> exact .ret ⟨rfl, rfl, h.update s e (by rfl)⟩
  | finish ℓ r =>
    refine note _ _ fun y e => ?_
    split; · exact no e (by rfl) _
    refine (hK (.inl (.finish ..)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨r', _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, ⟨rfl, n⟩ | ⟨w, w', rfl, rfl, d⟩⟩ := w
    · rcases r with k | _
      · exact .ret ⟨rfl, rfl, h.update s e (by rfl)⟩
      · exact absurd rfl n
    · obtain ⟨d1, d2⟩ := h.signed (q := y.p) (v := w) (v' := w') (by simpa only [e, Option.map_some, Option.some.injEq] using d)
      exact .ret ⟨congrArg (fun b => some (Aeneas.Std.core.result.Result.Ok b)) d1, rfl, d2.update s e (by rfl)⟩
  | reveal ℓ n r ctx M =>
    refine note _ _ fun y e => ?_
    dsimp only; split; · exact no e (by rfl) _
    split; · exact no e (by rfl) _
    refine (hK (.inl (.reveal ..)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    cases r <;> exact .ret ⟨rfl, rfl, h.update s e (by rfl)⟩
  | answer ℓ n r =>
    refine note _ _ fun y e => ?_
    dsimp only; split; · exact no e (by rfl) _
    refine (hK (.inl (.answer ..)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    cases r; exacts [.ret ⟨rfl, rfl, h.update s e (by dsimp only; split <;> rfl)⟩, .ret ⟨rfl, rfl, h.update s e (by rfl)⟩]
  | other q ctx M =>
    refine (hK (.inl (.other ..)) u _ _ h.2).bind fun ⟨r, u'⟩ ⟨r', _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, d⟩ := w
    rcases r with _ | r <;> rcases r' with _ | r'
    · exact .ret ⟨rfl, rfl, h.1, s⟩
    · split at d <;> cases d
    · split at d <;> cases d
    · exact .ret ⟨congrArg some (h.signed d).1, rfl, (h.signed d).2.1, s⟩
  | corrupt q => exact absurd rfl (hx q)
theorem served_toLeak (hK : Veils p K Link) (mat) (A : Adversary Y) (i) {u} (h : Link u (fun _ => none) 0) :
    Twin (Below.ans p) (fun r r' => r.1 = r'.1) ((toLeak mat A i).serve K u) ((toLeak mat A i).serve K u) := by
  refine .draw _ fun l => ?_
  show Twin _ _ (Prog.serve K (_ <$> _) u) (Prog.serve K (_ <$> _) u)
  simp only [serve_map, serve_serve_pair]
  refine Twin.map (Twin.map (E' := fun r r' => r.1.1 = r'.1.1) (Twin.serve (J := fun v v' : Book × τ => v'.2 = v.2 ∧
    v'.1.shown = v.1.shown ∧ v'.1.lasting = v.1.lasting ∧ Near p Link v.1.notes v'.1.notes v.2) (Twin.refl _) ?_ _ _
    ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, h⟩) fun _ _ e => e.1) fun _ _ e => by dsimp only; rw [e]
  rintro x ⟨⟨t, sh, ls⟩, u⟩ ⟨⟨_, _, _⟩, _⟩ j
  dsimp only at j
  obtain ⟨rfl, rfl, rfl, j⟩ := j
  obtain ⟨⟨c, rfl, e2⟩, -⟩ := id j
  refine Twin.map (E := fun r r' => r.1.1 = r'.1.1 ∧ r'.2 = r.2 ∧ r'.1.2.shown = r.1.2.shown ∧ r'.1.2.lasting = r.1.2.lasting ∧
    Near p Link r.1.2.notes r'.1.2.notes r.2) ?_ fun _ _ e => e
  rcases x with x | ℓ
  swap
  · refine (hK (.inr ℓ) _ _ _ j.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, s, rfl⟩ := w
    dsimp only
    cases r <;> cases t.runs ℓ
    exacts [.ret ⟨rfl, rfl, rfl, rfl, j.1, s⟩, .ret ⟨rfl, rfl, rfl, rfl, j.1, s⟩, .ret ⟨rfl, rfl, rfl, rfl, j.1, s⟩,
      .draw _ fun _ => .ret ⟨rfl, rfl, rfl, rfl, j.1, s⟩]
  by_cases hx : ∃ q, x = .corrupt q
  swap
  · have hx := fun q e => hx ⟨q, e⟩
    simp only [relay_other hx, serve_map, serve_via, ask, serve_call]
    exact (served_relay hK hx j).map fun _ _ e => ⟨e.1, e.2.1, rfl, rfl, e.2.2⟩
  obtain ⟨q, rfl⟩ := hx
  refine (hK (.inl (.corrupt q)) _ _ _ j.2).bind fun ⟨r, u'⟩ ⟨_, _⟩ w => ?_
  dsimp only [Post] at w
  obtain ⟨rfl, s, rfl, n⟩ := w
  rcases r with _ | v
  · exact .ret ⟨rfl, rfl, rfl, rfl, j.1, s⟩
  · exact .draw _ fun ds => .ret ⟨by dsimp only; rw [coinsOf_near (fun d => nomatch n d) e2], rfl, rfl, rfl, ⟨c, rfl, e2⟩, s⟩
end Relay

/-! ## The forger of the game with leaks -/
theorem veils_refusing : Veils p (Nilas.Leak.refusing Y.P Y.I p a) fun u => Counts u.1 := by
  rintro (y | ℓ) ⟨m, lk⟩ own k c
  · have e : Nilas.Leak.refusing Y.P Y.I p a (.inl y) (m, lk) =
        (fun r => (r.1, r.2, lk)) <$> Nilas.Layers.eufHost Y.P Y.I p a y m := by
      cases y <;> try rfl
      simp only [Nilas.Leak.refusing, Nilas.Layers.eufHost]; split_ifs <;> rfl
    rw [e]
    exact (twin_euf p a y c).map fun _ _ w => ⟨by rw [w.1], w.2⟩
  · exact .ret ⟨rfl, c, rfl⟩
theorem unseen_of (F : Y.I.Forger (Bytes × Bytes)) (h : ∀ pk, Twin Asked.ans Eq (F pk) (F pk)) (E : Env Bytes fun _ => Out) :
    Y.I.euf E F = Y.bare.euf E (blind F) := by
  refine congrArg E.Pr (congrArg _ (funext fun k => Twin.eq ?_))
  rw [blind, serve_via]
  refine (Twin.serve (J := fun l l' => l.map Prod.fst = l'.map Prod.fst) (h k.1) ?_ _ _ rfl).bind ?_
  · rintro (y | m) l l' j
    · exact .ask y fun _ _ e => .ret ⟨e, j⟩
    · refine .draw _ fun rnd => ?_
      obtain ⟨pk, seed, _ | sk, lasting⟩ := k
      · exact .ret ⟨rfl, congrArg (m :: ·) j⟩
      · show Twin _ _ (Prog.bind (Prog.bind (Y.K.sign sk m rnd) _) _)
          (Prog.bind (Prog.bind (Prog.bind (Y.K.sign sk m rnd) _) _) _)
        rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        refine (Twin.refl _).bind fun σ _ e => .ret ⟨?_, congrArg (m :: ·) j⟩
        subst e
        cases σ
        · rfl
        · simp [Asked.ans, Veiled]
  · rintro ⟨⟨m, s⟩, l⟩ ⟨_, l'⟩ ⟨rfl, j⟩
    exact (Twin.refl _).bind fun _ _ e => .ret (by dsimp only at j; rw [e, j])
theorem unseen_leak (n : ℕ) (mat) (A : Adversary Y) (E : Env Bytes fun _ => Out) :
    Y.I.euf E (Nilas.Leak.toEuf Y.P Y.I n p (toLeak mat A)) = Y.bare.euf E (blind (Nilas.Leak.toEuf Y.P Y.I n p (toLeak mat A))) := by
  refine unseen_of _ (fun pk => ?_) E
  have onH {α : Type} (c : Common.P α) : Twin (Inner.ans (V := Nilas.Point.Ans (IK := Bytes) (b := Y.P.b))) Eq
      (c.via fun y => call (.inl (.inl y))) (c.via fun y => call (.inl (.inl y))) :=
    (Twin.refl c).via fun y => Twin.one (A := Inner.ans) (.inl (.inl y))
  have keeps : ∀ x T T', T = T' → Twin Asked.ans (fun r r' => Inner.ans x r.1 r'.1 ∧ r.2 = r'.2)
      (Common.keeps (Nilas.Point.law (IK := Bytes) (b := Y.P.b)) x T) (Common.keeps Nilas.Point.law x T') := by
    rintro (x | z) T _ rfl
    · exact (Twin.one x).map fun _ _ e => ⟨e, rfl⟩
    · rw [Common.keeps]; split
      exacts [.ret ⟨rfl, rfl⟩, .draw _ fun _ => .ret ⟨rfl, rfl⟩]
  refine (Twin.serve (E := Eq) ?_ keeps _ _ rfl).map fun _ _ e => e.1
  refine .draw _ fun a => ?_
  show Twin _ _ (each n _ >>= _) (each n _ >>= _)
  refine Twin.bind (E := Eq) ?_ fun made _ e => ?_
  · induction n with
    | zero => exact .ret rfl
    | succ n ih => exact (onH _).bind fun _ _ e => ih.bind fun _ _ e' => .ret (by rw [e, e'])
  subst e
  refine Twin.bind (E := fun r r' => r.1 = r'.1) (Twin.via (A := Below.ans p) ?_ ?_) fun r r' e => ?_
  · exact served_toLeak (veils_refusing p a) mat A _ ⟨rfl, fun _ => rfl⟩
  · rintro (x | ⟨q, m⟩)
    · cases x <;> exact .ask _ fun _ _ e => .ret e
    · simp only [Nilas.byOracle, Below.ans]
      split_ifs
      · exact Twin.one (A := Inner.ans) (.inl (.inr m))
      · split
        exacts [onH _, .ret rfl]
  · obtain ⟨o, _⟩ := r
    obtain ⟨_, _⟩ := r'
    cases e
    exact .ask _ fun v v' (w : v = v') => w ▸ .ret rfl

/-! ## The forger around `gather` -/
section Gather
open _root_.Nilas.Leak (Taken asParty takeParty request onKept)
theorem twin_points {α : Type} {F : α → Prop} (q : Nilas.Code Bytes Y.P.b α) (l : Leaves F q) (m) :
    Twin (Below.ans p) (fun r r' => r' = r ∧ F r.1 ∧ r.2 = m)
      ((q.via fun y => call (Nilas.Move.point y)).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      ((q.via fun y => call (Nilas.Move.point y)).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
  induction q with
  | ret v => exact .ret ⟨rfl, l, rfl⟩
  | draw d f ih => exact .draw d fun b => ih b (l b)
  | ask x f ih => exact Twin.ask (A := Below.ans p) (Sum.inl x) fun r _ (e : r = _) => e ▸ ih r (l r)
def bump : (x : Nilas.Move Y.P Y.I) → x.Reply → ℕ | .offer .., .ok _ => 1 | _, _ => 0
def Refused : (x : Nilas.Move Y.P Y.I) → x.Reply → Prop | .corrupt _, r => r = none | _, _ => True
theorem host_next (x : Nilas.Move Y.P Y.I) (g : Nilas.State Y.P Y.I) : Leaves (fun r => r.2.next = g.next + bump x r.1 ∧
    (g.keys = [] → Refused x r.1))
    (Nilas.host Y.P Y.I a x g) := by
  have run {α : Type} (ℓ) (f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b α)) :
      Leaves (·.2.next = g.next) (Nilas.onRun Y.P Y.I ℓ g f) := by
    unfold Nilas.onRun; split
    · split_ifs; exacts [rfl, leaves_any _ _ fun _ => rfl]
    · exact rfl
  cases x with
  | point x => exact fun _ => ⟨rfl, fun _ => trivial⟩
  | offer q L i =>
    simp only [Nilas.host]; split
    · split_ifs; exacts [fun _ _ _ _ => ⟨rfl, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩]
    · exact ⟨rfl, fun _ => trivial⟩
  | «open» ℓ => exact leaves_weak (run ..) fun _ e => ⟨e, fun _ => trivial⟩
  | commit ℓ => exact fun _ _ => leaves_weak (run ..) fun _ e => ⟨e, fun _ => trivial⟩
  | finish ℓ => exact leaves_then (run ..) fun ⟨v, _⟩ e => by cases v; exacts [⟨e, fun _ => trivial⟩, fun _ => ⟨e, fun _ => trivial⟩]
  | reveal ℓ => exact leaves_then (run ..) fun u e => ⟨by dsimp only; split <;> exact e, fun _ => trivial⟩
  | answer ℓ => exact leaves_weak (run ..) fun _ e => ⟨e, fun _ => trivial⟩
  | other q c M =>
    simp only [Nilas.host]; split
    · split_ifs; exacts [fun _ => ⟨rfl, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩]
    · exact ⟨rfl, fun _ => trivial⟩
  | corrupt q =>
    simp only [Nilas.host]; split
    · next k e => exact ⟨rfl, fun c => by rw [c] at e; cases e⟩
    · exact ⟨rfl, fun _ => rfl⟩
/-- Party `p` was not taken over, and the runs below are those that `gather` lists, with their parties. -/
def Listed' (u : Taken Y.P Y.I × Nilas.State Y.P Y.I) (own : Owners) (k : ℕ) : Prop := u.1.known p = none ∧ u.1.g.next = k ∧
  Counts u.2 (fun b => (u.1.made[b]?).map (·.2)) u.1.made.length ∧ ∀ e ∈ u.1.made, own e.1 = some e.2 ∧ e.1 < k
theorem twin_asParty (a' q) (x : Nilas.Move Y.P Y.I) {s m own k} (h : Listed' p (s, m) own k) :
    Twin (Below.ans p) (fun r r' => r' = r ∧ r.2 = m ∧ r.1.2.known = s.known ∧ r.1.2.made = s.made ∧ r.1.2.g.next = k + bump x r.1.1 ∧
      (s.known q = none → Refused x r.1.1))
      ((asParty Y.P Y.I a' q x s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      ((asParty Y.P Y.I a' q x s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
  simp only [asParty, onKept, serve_map, Functor.map_map]
  exact (twin_points p a _ (leaves_through (host_next a' x _) _) m).map fun r r' e =>
    ⟨by rw [e.1], e.2.2, rfl, rfl, e.2.1.1.trans (congrArg (· + bump x r.1.1) h.2.1), fun c => e.2.1.2 (by simp only [c]; rfl)⟩
theorem twin_take (pks q) {s m own k} (h : Listed' p (s, m) own k) :
    Twin (Below.ans p) (fun r r' => r' = r ∧ Listed' p r own k)
      ((takeParty Y.P Y.I pks q s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      ((takeParty Y.P Y.I pks q s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
  unfold takeParty
  split_ifs
  · exact .ret ⟨rfl, h⟩
  refine (twin_euf p a (.corrupt q) h.2.2.1).bind fun ⟨r, m'⟩ ⟨_, _⟩ w => ?_
  dsimp only [Post] at w
  obtain ⟨rfl, c, rfl, n⟩ := w
  rcases r with _ | r
  · exact .ret ⟨rfl, h.1, h.2.1, c, h.2.2.2⟩
  cases pks[q]?
  · exact .ret ⟨rfl, h.1, h.2.1, c, h.2.2.2⟩
  · exact .ret ⟨rfl, (update_of_ne (fun d => nomatch n d.symm) ..).trans h.1, h.2.1, c, h.2.2.2⟩
theorem veils_pass (pks a') : Veils p (fun x (u : Taken Y.P Y.I × Nilas.State Y.P Y.I) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (Nilas.Leak.pass Y.P Y.I pks a' x u.1).serve (Nilas.Layers.eufHost Y.P Y.I p a) u.2) (Listed' p) := by
  rintro x ⟨s, m⟩ own k h
  refine Twin.map (E := fun r r' => (r'.1.2, r'.2) = (r.1.2, r.2) ∧ Post p own k (Listed' p (r.1.2, r.2)) x r.1.1 r'.1.1) ?_
    fun _ _ e => e
  have weak {β : Type} {q q' : Nilas.Full Y.P Y.I β} {E E' : β → β → Prop} (t : Twin (Below.ans p) E q q') (e : ∀ u v, E u v → E' u v) :
      Twin (Below.ans p) E' q q' := by simpa using t.map (f := id) (f' := id) (E' := E') e
  have here (q) (y : Nilas.Move Y.P Y.I) (hy : y.isOffer = false) {s m} (h : Listed' p (s, m) own k) : Twin (Below.ans p)
      (fun r r' => r' = r ∧ Listed' p (r.1.2, r.2) own k ∧ (s.known q = none → Refused y r.1.1))
      ((asParty Y.P Y.I a' q y s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      ((asParty Y.P Y.I a' q y s).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
    refine weak (twin_asParty p a a' q y h) fun r r' ⟨e1, e2, e3, e4, e5, e6⟩ => ⟨e1, ⟨(congrFun e3 p).trans h.1, ?_, ?_, ?_⟩, e6⟩
    · cases y <;> first | exact e5 | cases hy
    · dsimp only; rw [e2, e4]; exact h.2.2.1
    · dsimp only; rw [e4]; exact h.2.2.2
  have ask {β : Type} (ℓ) (f : ℕ → Nilas.Leak.Below Y.P Y.I (β × Taken Y.P Y.I))
      (f' : ℕ → Nilas.Leak.Below Y.P Y.I β) {E : (β × Taken Y.P Y.I) × _ → (β × Taken Y.P Y.I) × _ → Prop}
      (h1 : ∀ q, Twin (Below.ans p) E ((f q).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) ((f q).serve (Nilas.Layers.eufHost Y.P Y.I p a) m))
      (h2 : Twin (Below.ans p) (fun r r' => E ((r.1, s), r.2) ((r'.1, s), r'.2))
        ((f' ((s.made.map (·.1)).idxOf ℓ)).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
        ((f' ((s.made.map (·.1)).idxOf ℓ)).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)) :
      Twin (Below.ans p) E ((request Y.P Y.I ℓ s f f').serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
        ((request Y.P Y.I ℓ s f f').serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
    unfold request; split
    · exact h1 _
    · rw [serve_map]; exact h2.map fun _ _ e => e
  have below {m'} (c : Counts m' (fun b => (s.made[b]?).map (·.2)) s.made.length) : Listed' p (s, m') own k := ⟨h.1, h.2.1, c, h.2.2.2⟩
  rcases x with x | ℓ
  swap
  · simp only [Nilas.Leak.pass]
    split
    · rw [serve_map]; exact (twin_take p a pks _ h).map fun _ _ e => ⟨by rw [e.1], e.2, by rw [e.1]⟩
    · exact .ret ⟨rfl, h, rfl⟩
  cases x with
  | point x =>
    simp only [Nilas.Leak.pass, serve_map, serve_call]
    exact (twin_euf p a (.point x) h.2.2.1).map fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | offer q L i =>
    simp only [Nilas.Leak.pass]
    split_ifs
    · refine weak (twin_asParty p a a' q (.offer q L i) h) fun ⟨⟨r, s'⟩, m'⟩ _ ⟨e1, e2, e3, e4, e5, _⟩ => ⟨by rw [e1], by rw [e1], ?_⟩
      dsimp only at e2 e3 e4 e5 ⊢
      have c : Counts m' (fun b => (s'.made[b]?).map (·.2)) s'.made.length := by rw [e2, e4]; exact h.2.2.1
      cases r
      · exact ⟨(congrFun e3 p).trans h.1, e5, c, e4 ▸ h.2.2.2⟩
      · exact ⟨(congrFun e3 p).trans h.1, e5, c, fun e he => have d := h.2.2.2 e (e4 ▸ he)
          ⟨(update_of_ne d.2.ne ..).trans d.1, d.2.trans k.lt_succ_self⟩⟩
    refine (twin_euf p a (.offer q L i) h.2.2.1).bind fun ⟨r, m'⟩ ⟨_, _⟩ w => ?_
    dsimp only [Post] at w
    obtain ⟨rfl, rfl, c⟩ := w
    rcases r with _ | v
    · exact .ret ⟨rfl, rfl, below c⟩
    replace c : Counts _ _ _ := c
    refine .ret ⟨rfl, rfl, h.1, congrArg (· + 1) h.2.1, ⟨c.1.trans (by simp), fun j => (c.2 j).trans ?_⟩, fun e he => ?_⟩
    · by_cases d : j = s.made.length
      · subst d; simp
      · rw [update_of_ne d]
        rcases Nat.lt_or_gt_of_ne d with l | l
        · simp only [List.getElem?_append_left l]
        · simp only [List.getElem?_eq_none l.le, List.getElem?_eq_none (show (s.made ++ [(s.g.next, q)]).length ≤ j by simpa using l)]
    · rcases List.mem_append.1 he with d | d
      · exact ⟨(update_of_ne (h.2.2.2 e d).2.ne ..).trans (h.2.2.2 e d).1, (h.2.2.2 e d).2.trans k.lt_succ_self⟩
      · cases List.mem_singleton.1 d
        have := h.2.1
        dsimp only at this ⊢
        rw [this]; exact ⟨update_self .., k.lt_succ_self⟩
  | «open» ℓ S ds salt sum τ =>
    simp only [Nilas.Leak.pass]
    refine ask ℓ _ _ (fun q => weak (here q (.open ℓ S ds salt sum τ) rfl h) fun _ _ e => ⟨by rw [e.1], e.2.1, by rw [e.1]⟩) ?_
    rw [serve_call]; exact weak (twin_euf p a (.open _ S ds salt sum τ) h.2.2.1) fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | commit ℓ =>
    simp only [Nilas.Leak.pass]
    refine ask ℓ _ _ (fun q => weak (here q (.commit ℓ) rfl h) fun _ _ e => ⟨by rw [e.1], e.2.1, by rw [e.1]⟩) ?_
    rw [serve_call]; exact weak (twin_euf p a (.commit _) h.2.2.1) fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | reveal ℓ n salt ds sum c M =>
    simp only [Nilas.Leak.pass]
    refine ask ℓ _ _ (fun q => weak (here q (.reveal ℓ n salt ds sum c M) rfl h) fun _ _ e => ⟨by rw [e.1], e.2.1, by rw [e.1]⟩) ?_
    rw [serve_call]; exact weak (twin_euf p a (.reveal _ n salt ds sum c M) h.2.2.1) fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | answer ℓ n ops =>
    simp only [Nilas.Leak.pass]
    refine ask ℓ _ _ (fun q => weak (here q (.answer ℓ n ops) rfl h) fun _ _ e => ⟨by rw [e.1], e.2.1, by rw [e.1]⟩) ?_
    rw [serve_call]; exact weak (twin_euf p a (.answer _ n ops) h.2.2.1) fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | finish ℓ ops =>
    simp only [Nilas.Leak.pass]
    refine ask ℓ _ _ (fun q => weak (here q (.finish ℓ ops) rfl h) fun r _ e => ⟨by rw [e.1], e.2.1, ?_⟩) (by
      rw [serve_call]
      refine weak (twin_euf p a (.finish _ ops) h.2.2.1) fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2.imp_right ?_⟩
      rintro ⟨w, w', e1, e2, d⟩
      refine ⟨w, w', e1, e2, ?_⟩
      dsimp only at d
      by_cases c2 : own ℓ = some p
      · rw [if_pos c2]; split_ifs at d
        exacts [d, by cases d; rfl]
      rw [if_neg c2]
      split_ifs at d with c1
      swap; · exact d
      obtain ⟨y, c3, c4⟩ := Option.map_eq_some_iff.1 c1
      obtain ⟨l, c3⟩ := List.getElem?_eq_some_iff.1 c3
      have := List.getElem_idxOf (xs := s.made.map (·.1)) (x := ℓ) (by simpa using l)
      rw [List.getElem_map, c3] at this
      exact absurd (c4 ▸ this ▸ (h.2.2.2 y (c3 ▸ List.getElem_mem l)).1) c2)
    rw [e.1]
    rcases r.1.1 with _ | w
    · exact .inl ⟨rfl, nofun⟩
    · exact .inr ⟨w, w, rfl, rfl, by split_ifs <;> rfl⟩
  | other q c M =>
    simp only [Nilas.Leak.pass]
    split_ifs
    · exact weak (here q (.other q c M) rfl h) fun _ _ e => ⟨by rw [e.1], e.2.1, by rw [e.1]; split_ifs <;> rfl⟩
    · rw [serve_map, serve_call]
      exact (twin_euf p a (.other q c M) h.2.2.1).map fun _ _ e => ⟨by rw [e.1], below e.2.1, e.2.2⟩
  | corrupt q =>
    simp only [Nilas.Leak.pass, serve_seq]
    refine (twin_take p a pks q h).bind fun ⟨s', m'⟩ _ e => ?_
    obtain ⟨rfl, e⟩ := e
    exact weak (here q (.corrupt q) rfl e) fun _ _ w => ⟨by rw [w.1], w.2.1, by rw [w.1], fun d => w.2.2 (d ▸ e.1)⟩
theorem unseen_gather (n : ℕ) (mat) (A : Adversary Y) (E : Env Bytes fun _ => Out) :
    Y.I.euf E (Nilas.toEuf Y.P Y.I n p (Nilas.Leak.gather Y.P Y.I (toLeak mat A))) =
      Y.bare.euf E (blind (Nilas.toEuf Y.P Y.I n p (Nilas.Leak.gather Y.P Y.I (toLeak mat A)))) := by
  refine coinsUnseen_of n p _ (fun a i m h0 h1 => ?_) E
  simp only [Nilas.Leak.gather, serve_map, serve_serve_pair]
  exact ((served_toLeak (veils_pass p a i.2 i.1) mat A i ⟨rfl, rfl, ⟨h0, fun j => by rw [h1 j]; rfl⟩, fun _ c => absurd c List.not_mem_nil⟩).map
    (E' := fun r r' => r.1.1 = r'.1.1) fun _ _ e => e).map fun _ _ e => e
end Gather
end Refine.Nilas.Leaky
