import Gyre.Engine.Proof.SchemeCaps
import Gyre.Engine.Witness.Armed
/-! # Witness: the common game reaches each state of the engine, and a stored key is protected there -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset Function
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- One move of the common game can lead from `u` to `u'`. -/
def Leads (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (u u' : Kept p E × State p) : Prop :=
  ∃ x r, Returns ((relay E H x u.1).serve (watch E H plainHook ω) (u.2, ())) ((r, u'.1), u'.2, ())
structure Follows (g : Kept p E) (s : State p) : Prop where
  owns : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → ∃ run, g.2 x.party run = some n ∧
    (x.task = .keygen → ∃ aux, g.1.Started x.party run (.keygen (committee p) aux))
  born : ∀ e ∈ s.disk, g.1.Born ⟨keyOf E e.2.1, committee p⟩
  still : ∀ i run h c aux, ¬ g.1.Started i run (.reshare h c aux)
theorem returns_of {Z β γ : Type} {V : Z → Type} {c : Prog Z V β} {a : β} (h : Returns c a) (f : β → γ) : Returns (f <$> c) (f a) := by
  induction c with
  | ret b => exact returns_pure.2 (congrArg f (returns_pure.1 h))
  | draw l k ih => exact fun n => h fun b => not_not.1 fun q => ih b q (n b)
  | ask x k ih => exact fun n => h fun b => not_not.1 fun q => ih b q (n b)
theorem fresh (w : Log (scheme p E)) (i : Party p) : ∃ run, ∀ t, ¬ w.Started i run t := by
  let f : Threshold.Event (scheme p E) → ℕ := fun | .step _ r .. => r | _ => 0
  refine ⟨(w.events.map f).sum + 1, fun t ⟨o, n, h⟩ => ?_⟩
  have := List.single_le_sum (l := w.events.map f) (by simp) _ (List.mem_map_of_mem (f := f) h)
  simp only [f] at this; omega
theorem keygen_never_asks (s : State p) (M j V k) : (node gyre H E ω s (.keygen, M) j V).1 ≠ .ask k := by
  intro h
  unfold node at h
  split at h
  swap
  · cases h
  rename_i D hd V
  set c := programIn gyre H E (size (.keygen, M) D) 0 (tape D fun i => pointsOf ω M hd i j) (.keygen : Task p) with hc
  change (c.run V).1 = _ at h
  by_cases hl : (c.run V).2 = false
  · have := st_run (pre_programIn gyre H E (size (.keygen, M) D) 0 (tape D fun i => pointsOf ω M hd i j) (.keygen : Task p)) V
    obtain ⟨b, hb⟩ := this
    rw [← hc, St, if_neg (by simp [hl]), h] at hb
    exact hb
  obtain ⟨V₀, ⟨U, rfl⟩, h₀⟩ := Plan.exists_locksAt _ V (by simpa using hl)
  rw [hc, (keygen_after H E h₀).2 U] at h
  revert h
  generalize (walk (keyPrepare fun i => tape D (fun i => pointsOf ω M hd i j) (2944 + i)) V₀).join = o
  rcases o with _ | m
  · rw [keyRest_none]; nofun
  · intro h
    dsimp only at h
    rcases keyRest_some E m U with a | a | ⟨_, a⟩ | ⟨_, _, a⟩ | a <;> simp [h, Plan.front] at a
/-- A step of party `i` that makes the move `mv`. -/
theorem leads_step {g : Kept p E} {s s' : State p} {i : Party p} {run x mv r} (hi : ¬ g.1.Corrupt i)
    (hx : x.isLeft → ∀ t, ¬ g.1.Started i run t) (hm : move E i (g.2 i run) (blank s) x = some mv)
    (h : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())) (r, s', ())) :
    Leads H E ω (g, s) ((g.1.add (.step i run x r (((blank s').disk.drop s.disk.length).map fun e => .key (keyOf E e.2.1))),
      update g.2 i (if s.procs.length < s'.procs.length then update (g.2 i) run (some s.procs.length) else g.2 i)), s') := by
  refine ⟨.step i run x, some (r, ((blank s').disk.drop s.disk.length).map fun e => .key (keyOf E e.2.1)), ?_⟩
  simp only [relay, if_pos (And.intro hi hx), act, serve_map, serve_seq, serve_call, serve_pure, watch, pure_bind, hm,
    bind_pure_comp, Functor.map_map]
  have := returns_of h fun y => ((some (y.1, ((blank y.2.1).disk.drop (blank s).disk.length).map fun e =>
    Threshold.Note.key (τ := types p) (keyOf E e.2.1)), g.1.add (.step i run x y.1 (((blank y.2.1).disk.drop (blank s).disk.length).map
      fun e => .key (keyOf E e.2.1))), update g.2 i (if (blank s).procs.length < (blank y.2.1).procs.length then
        update (g.2 i) run (some (blank s).procs.length) else g.2 i)), y.2)
  simp only [blank, List.length_map] at this ⊢
  exact this
theorem did_of {s s' : State p} {mv r}
    (h : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())) (r, s', ())) : Effect mv s s' :=
  not_not.1 fun n => h (leaves_mono (fun y a (e : y = (r, s', ())) => n (by rw [e] at a; exact a)) (answer_effect ω mv s))
theorem take_disk {s s' : State p} {n P r}
    (h : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω (.take n P) (s, ())) (r, s', ()))
    (hd : s'.disk ≠ s.disk) : ∃ x, s.procs[n]? = some x ∧ x.task = .keygen := by
  simp only [answer, Move.proc] at h
  rcases hx : s.procs[n]? with _ | x <;> rw [hx] at h
  · cases returns_pure.1 h; exact (hd rfl).elim
  refine ⟨x, rfl, ?_⟩
  rcases hM : x.members with _ | M <;> simp only [hM, Option.elim] at h
  · cases returns_pure.1 h; exact (hd rfl).elim
  have no := fun v note k o rho t s1 a b => (store_locked gyre H E ω s (x.task, M) x.party x.view (v := v) (note := note) (k := k)
    (o := o) (rho := rho) (t := t) (s1 := s1) a b).1
  unfold step at h
  dsimp only at h
  revert h no
  generalize node gyre H E ω s (x.task, M) x.party x.view = c
  obtain ⟨c, l⟩ := c
  intro h no
  cases c <;> dsimp only at h <;> split at h <;> try (cases returns_pure.1 h; exact (hd rfl).elim)
  have e := congrArg (·.2.1.disk) (returns_pure.1 h)
  dsimp only at e
  split at e
  · split at e
    · rename_i a; exact no _ _ _ _ _ _ _ rfl a
    · exact (hd e.symm).elim
  · exact (hd e.symm).elim
theorem born_add {w : Log (scheme p E)} {h e} (a : w.Born h) : (w.add e).Born h := by
  obtain ⟨c, b, i, rfl, run, aux, ⟨o, n, s⟩, x, o', n', t, u⟩ := a.resolve_left id
  exact .inr ⟨_, b, _, rfl, run, aux, ⟨o, n, List.mem_cons_of_mem _ s⟩, x, o', n', List.mem_cons_of_mem _ t, u⟩
theorem Follows.step {g : Kept p E} {s s' : State p} (F : Follows g s) {i : Party p} {run x mv r}
    (h : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())) (r, s', ()))
    (hx : ∀ a c aux, x ≠ .inl (.reshare a c aux))
    (hs : ∀ j t, mv = .start j t → j = i ∧ g.2 i run = none ∧ (t = .keygen → ∃ aux, x = .inl (.keygen (committee p) aux)))
    (ht : ∀ n P, mv = .take n P → ∀ y, s.procs[n]? = some y → y.task = .keygen → ∃ aux, g.1.Started i run (.keygen (committee p) aux)) :
    Follows (g.1.add (.step i run x r (((blank s').disk.drop s.disk.length).map fun e => .key (keyOf E e.2.1))),
      update g.2 i (if s.procs.length < s'.procs.length then update (g.2 i) run (some s.procs.length) else g.2 i)) s' := by
  have ext : Extends s s' := Later.extends (Γ := gyre) (H := H) (E := E) (ω := ω) (.single ⟨mv, r, h⟩)
  have eff := did_of h
  refine ⟨fun n y hy => ?_, fun e he => ?_, fun j r a c aux b => ?_⟩
  · rcases lt_or_ge n s.procs.length with hn | hn
    · obtain ⟨y', a, g1, g2, -⟩ := ext.procs n _ (List.getElem?_eq_getElem hn)
      obtain rfl : y' = y := Option.some.inj (a.symm.trans hy)
      obtain ⟨run', b, c⟩ := F.owns n _ (List.getElem?_eq_getElem hn)
      refine ⟨run', ?_, fun e => (c (g2 ▸ e)).imp fun _ d => g1 ▸ started_add.2 (.inr d)⟩
      rw [g1]
      by_cases e : s.procs[n].party = i
      swap
      · dsimp only; rw [update_of_ne e]; exact b
      rw [e] at b ⊢
      dsimp only
      rw [update_self]
      split
      · rename_i grew
        obtain ⟨j, t, e'⟩ := eff.2.2.resolve_left (by omega)
        rwa [update_of_ne fun e'' => by rw [e'', (hs j t e').2.1] at b; cases b]
      · exact b
    · have grew : s.procs.length < s'.procs.length := hn.trans_lt (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨j, t, rfl⟩ := eff.2.2.resolve_left (by omega)
      obtain ⟨rfl, -, c⟩ := hs j t rfl
      have e := congrArg (·.2.1.procs) (returns_pure.1 h)
      have e' : s'.procs = s.procs ++ [⟨j, t, none, [], false, none⟩] := by
        revert e grew
        refine ite_ind (P := fun u : State p => s.procs.length < s'.procs.length → u.procs = s'.procs → _) (fun _ _ e => e.symm)
          fun _ grew e => absurd grew (by rw [← e]; exact lt_irrefl _)
      rw [e', List.getElem?_append_right hn] at hy
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hy)
      obtain rfl : n = s.procs.length := by
        have := (List.getElem?_eq_some_iff.1 hy).1
        simp only [List.length_singleton] at this; omega
      exact ⟨run, by simp [grew], fun e => (c e).imp fun _ d => started_add.2 (.inl ⟨rfl, rfl, d.symm⟩)⟩
  · by_cases old : e ∈ s.disk
    · exact born_add (F.born e old)
    obtain ⟨l, hl⟩ := ext.disk
    have ne : s'.disk ≠ s.disk := fun a => old (a ▸ he)
    obtain ⟨n, P, rfl⟩ := eff.2.1.resolve_left ne
    obtain ⟨y, hy, hk⟩ := take_disk h ne
    obtain ⟨aux, c⟩ := ht n P rfl y hy hk
    refine .inr ⟨i, mem_univ _, i, rfl, run, aux, started_add.2 (.inr c), x, r, _, List.mem_cons_self, ?_⟩
    refine List.mem_map.2 ⟨(e.1, e.2.1, 0), ?_, rfl⟩
    rw [blank, ← List.map_drop, ← hl, List.drop_left]
    exact List.mem_map.2 ⟨e, (List.mem_append.1 (hl ▸ he)).resolve_left old, rfl⟩
  · rcases started_add.1 b with ⟨-, -, e⟩ | b
    · exact hx _ _ _ e.symm
    · exact F.still _ _ _ _ _ b
theorem Leads.logged (hp : p.Ok) {u u' : Kept p E × State p} (h : Leads H E ω u u') (l : Logged' H E ω u.1 u.2) :
    Logged' H E ω u'.1 u'.2 := by
  obtain ⟨x, r, h⟩ := h
  exact not_not.1 fun n => h (leaves_mono (fun y a (e : y = ((r, u'.1), u'.2, ())) => n (by rw [e] at a; exact a))
    (relay_logged hp ω x u.1 u.2 l))
theorem follows_next (hp : p.Ok) {g : Kept p E} {s s' : State p} (L : Logged' H E ω g s) (F : Follows g s)
    (h : Next gyre H E ω s s') : ∃ g', Relation.ReflTransGen (Leads H E ω) (g, s) (g', s') ∧ Follows g' s' := by
  by_cases same : s' = s
  · exact ⟨g, same ▸ .refl, same ▸ F⟩
  obtain ⟨mv, r, h⟩ := h
  replace h : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω mv (s, ())) (r, s', ()) := h
  have B := (reaches p gyre gyreGood H E ω hp).2 s L.reached
  have idle : ¬ Returns (pure ([], s, ()) : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)) (r, s', ()) :=
    fun a => same (by cases returns_pure.1 a; rfl)
  have new : ∀ i, ∃ run, (∀ t, ¬ g.1.Started i run t) ∧ g.2 i run = none := fun i =>
    (fresh g.1 i).imp fun run a => ⟨a, Option.eq_none_iff_forall_ne_some.2 fun n b => (L.mine i run n b).elim fun t c => a t c.1⟩
  have driven : (∀ (i : Party p) n, n = some mv.proc → move E i n (blank s) (.inr mv) = some mv) → (∀ j t, mv ≠ .start j t) →
      (s.procs[mv.proc]? = none → False) → ∃ g', Relation.ReflTransGen (Leads H E ω) (g, s) (g', s') ∧ Follows g' s' := fun a b c => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨run, o, k⟩ := F.owns _ x hx
    exact ⟨_, .single (leads_step (x := .inr mv) (fun e => (B.honest _ x hx).1 ((L.corrupt _).1 e)) nofun (a _ _ o) h),
      F.step h nofun (fun j t e => (b j t e).elim) fun n P e y hy hk => by
        subst e
        obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
        exact k hk⟩
  cases mv
  case hash => obtain ⟨_, e⟩ := returns_map h; cases e; exact (same rfl).elim
  case pad =>
    simp only [answer] at h
    split at h
    · obtain ⟨_, e⟩ := returns_map h; cases e; exact (same rfl).elim
    · exact (idle h).elim
  case start i t =>
    have hi : i ∉ p.C := fun a => same (by
      have := congrArg (·.2.1) (returns_pure.1 h)
      dsimp only at this
      rw [← this, if_neg fun b => b.1 a])
    obtain ⟨run, a, b⟩ := new i
    have hc : ¬ g.1.Corrupt i := fun e => hi ((L.corrupt i).1 e)
    rcases t with _ | ⟨name, w, B'⟩
    · exact ⟨_, .single (leads_step (x := .inl (.keygen (committee p) (.inr fun _ => none))) hc (fun _ => a) (if_pos rfl) h),
        F.step h nofun (fun j t e => by cases e; exact ⟨rfl, b, fun _ => ⟨_, rfl⟩⟩) nofun⟩
    · exact ⟨_, .single (leads_step (x := .inl (.other (.inl (name, w, B')))) hc (fun _ => a) rfl h),
        F.step h nofun (fun j t e => by cases e; exact ⟨rfl, b, nofun⟩) nofun⟩
  case message n m =>
    simp only [answer, Move.proc] at h
    rcases hx : s.procs[n]? with _ | x <;> rw [hx] at h
    · exact (idle h).elim
    rcases hM : x.members with _ | M <;> simp only [hM, Option.elim] at h
    · exact (idle h).elim
    have h' : Returns (answer (Q := Empty) (R := fun _ => Unit) gyre H E plainHook ω (.message n m) (s, ())) (r, s', ()) := by
      simp only [answer, Move.proc, hx, hM, Option.elim]; exact h
    obtain ⟨name, w, B', ht⟩ : ∃ name w B', x.task = .sign name w B' := by
      rcases ht : x.task with _ | ⟨name, w, B'⟩
      swap
      · exact ⟨_, _, _, rfl⟩
      have no := keygen_never_asks (H := H) (E := E) (ω := ω) s M x.party x.view
      unfold step at h
      dsimp only at h
      rw [ht] at h
      revert h no
      generalize node gyre H E ω s (.keygen, M) x.party x.view = c
      obtain ⟨c, l⟩ := c
      intro h no
      cases c <;> dsimp only at h <;> split at h <;> first | exact (idle h).elim | exact (no _ rfl).elim
    obtain ⟨run, a, -⟩ := new x.party
    refine ⟨_, .single (leads_step (x := .inl (.sign (request E name M m))) (fun e => (B.honest _ x hx).1 ((L.corrupt _).1 e))
      (fun _ => a) ?_ h'), F.step h' nofun nofun nofun⟩
    simp only [move, request, ((B.honest n x hx).2.2.2 M hM).2.1, Option.bind_some]
    exact if_pos ⟨x, hx, name, w, B', rfl, ht, hM, rfl, by simp⟩
  all_goals exact driven (fun _ _ e => if_pos e) nofun fun e => idle (by simpa only [answer, e] using h)
/-- Each state that the engine reaches is reached by moves of the common game, with its stored keys born there. -/
theorem follows (hp : p.Ok) {s : State p} (h : Reached gyre H E ω s) : ∃ g,
    Relation.ReflTransGen (Leads H E ω) (first p E, start) (g, s) ∧ Logged' H E ω g s ∧ Follows g s := by
  induction h with
  | refl => exact ⟨_, .refl, ⟨.refl, fun i => (by simp [Log.Corrupt]), fun _ _ _ _ ⟨_, _, a⟩ => (by simp at a), fun _ _ _ a => (by cases a),
      fun _ _ _ ⟨_, _, _, a, _⟩ => (by simp at a), fun _ _ _ _ _ _ _ a => (by cases a)⟩,
      fun _ _ a => (by cases a), fun _ a => (by cases a), fun _ _ _ _ _ ⟨_, _, a⟩ => (by simp at a)⟩
  | tail _ n ih =>
    obtain ⟨g, a, L, F⟩ := ih
    obtain ⟨g', b, F'⟩ := follows_next hp L F n
    refine ⟨g', a.trans b, ?_, F'⟩
    have : ∀ u u' : Kept p E × State p, Relation.ReflTransGen (Leads H E ω) u u' → Logged' H E ω u.1 u.2 → Logged' H E ω u'.1 u'.2 :=
      fun u u' c l => by
        induction c with
        | refl => exact l
        | tail _ d ih => exact d.logged hp ih
    exact this _ _ b L
/-- In the common game the honest parties alone can make a key that the model protects, and a signature that verifies under it. -/
theorem protects (hp : Witness.Roomy p) (m : Bytes) : ∃ (ω : Coins p) (g : Kept p E) (s : State p) (name : Name p) (σ : Sig),
    Relation.ReflTransGen (Leads H E ω) (first p E, start) (g, s) ∧
    (model p E).Protects g.1 (strictAt 2) ⟨keyOf E name, committee p⟩ ∧ ValidKey H (keyOf E name) m σ ∧
    ∀ j ∉ p.C, ∃ M, g.1.Approved j (request E name M m) := by
  obtain ⟨ω, s, name, M, V, _, _, o₁, o₂, P, σ, h, -, v, -, all⟩ := Witness.released H E hp m
  obtain ⟨g, a, L, F⟩ := follows hp.ok h
  have B := (reaches p gyre gyreGood H E ω hp.ok).2 s h
  have bad : ({c ∈ (committee p).parties | ¬ (model p E).Honest g.1 ⟨keyOf E name, committee p⟩ c} : Finset (Party p)) ⊆ p.C :=
    fun c hc => by_contra fun n => (mem_filter.1 hc).2 ⟨⟨c, rfl, trivial⟩, fun ⟨i, e, b, _⟩ => n (e ▸ (L.corrupt i).1 b)⟩
  have few := (card_le_card bad).trans hp.ok.2.2.2
  have hT := hp.ok.2.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ p.C := by_contra fun n => by
    have : #p.C = p.N := by rw [eq_univ_iff_forall.2 fun j => not_not.1 fun b => n ⟨j, b⟩]; simp
    have := hp.ok.2.2.1; have := hp.ok.2.2.2; omega
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (all j hj).1
  refine ⟨ω, g, s, name, σ, a, ⟨F.born _ (stored_mem hu), fun h' r => ?_⟩, v, fun j hj => ⟨M, ?_⟩⟩
  · obtain rfl : h' = ⟨keyOf E name, committee p⟩ := by
      induction r with
      | first => rfl
      | next _ agreed ih =>
        subst ih
        obtain ⟨aux, e⟩ := agreed
        have e : p.T ≤ _ := e
        refine absurd (e.trans ((card_le_card fun c hc => ?_).trans few)) (by omega)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.resolve_left fun ⟨_, _, _, b⟩ => F.still _ _ _ _ _ b⟩
    exact ⟨few.trans_lt (show p.f < p.T by omega), few⟩
  · obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ (all j hj).2
    obtain ⟨n, -, a, rfl, b, c⟩ := member_iff.1 hx
    exact ⟨_, rfl, L.heard n x M _ 0 1 m a c b (hV.subset (by simp))⟩
end Gyre.Engine.Scheme
