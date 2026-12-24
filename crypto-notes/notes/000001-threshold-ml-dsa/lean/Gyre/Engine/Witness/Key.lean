import Gyre.Engine.Witness.Tapes
/-! # An honest run makes a key and prepares an attempt -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {α : Type}

/-- The honest parties make a quorum that one batch may list, and dealings are long enough for a key and for one attempt. -/
structure Roomy (p : Setup) : Prop where
  ok : p.Ok
  quorum : p.T ≤ #(honest p)
  cap : #(honest p) ≤ p.T + p.f
  procs : 2 * #(honest p) ≤ p.procs
  key : ∀ n, 14488 ≤ min p.rows (p.used none n) * (#(honest p) - p.f)
  attempt : ∀ n, 140021 ≤ min p.rows (p.used (some 1) n) * (#(honest p) - p.f)
theorem side_le {b : Bat p} {s J a} (h : At b.M s J a) : #J ≤ #(b.side J) := card_le_card fun j hj => by
  obtain ⟨n, e, -⟩ := h j hj
  simp [Bat.side, e, hj]
theorem batch_ne_lock (τ : ℕ → Fq) (c : Circ Fq α) (k x) : batch τ c k ≠ .lock x := by
  cases c with
  | ret a => unfold batch bySums check; split <;> nofun
  | ask => nofun
/-- The clear program of a batch, from its sharings. -/
theorem clear_at (b : Bat p) (U : View p) :
    ((sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0), (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2) =
      (programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E ω i).eval 0) (tapeClear ω b.M b.D b.h) b.task).run U :=
  (clear_run gyreGood H E ω b.sid b.D b.h U).symm
theorem clear_append (b : Bat p) (U V : View p) :
    (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ V))).1.map (eval 0) =
      (((sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)).run V).1 ∧
    (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ V))).2 = ((sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 ||
      (((sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0)).run V).2) := by
  rw [Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Plan.run_append _ U V), congrArg Prod.snd (Plan.run_append _ U V)⟩
/-- All honest members go from the test to the lock. -/
theorem to_lock (hp : Roomy p) (b : Bat p) {s} (k : Keyed gyre H E ω b.task (honest p) s) (a : At b.M s (honest p) (b.proc []))
    {c : Circ Fq α} {rest} (e : programIn gyre H E (size b.sid b.D) (fun i => (b.task.keyPoly gyre H E ω i).eval 0)
      (tapeClear ω b.M b.D b.h) b.task = batch (tapeClear ω b.M b.D b.h) c rest) (hc : (c.run.1.map List.length).sum ≤ 16 ^ 6) :
    ∃ U, Moved gyre H E ω b (honest p) s U (fun _ => True) ∧
      (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = rest c.run.2 ∧
      (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 = true := by
  obtain ⟨U, h1, h2, h3⟩ := (complete (tapeClear ω b.M b.D b.h) c rest hc).path (p := p) (key := b.task = .keygen) (batch_ne_lock _ _ _)
  have e0 := clear_at (H := H) (E := E) (ω := ω) b []
  have eU := clear_at (H := H) (E := E) (ω := ω) b U
  rw [e] at e0 eU
  refine ⟨U, drive b gyreGood (hp.quorum.trans (side_le a)) (hp.ok.2.1.trans hp.quorum) U k a ?_,
    (congrArg Prod.fst eU).trans h3, (congrArg Prod.snd eU).trans h2⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e0
  rw [e1, e2]
  exact h1
theorem Moved.then {b : Bat p} {J s U U' Q Q'} (h : Moved gyre H E ω b J s U Q)
    (h' : ∀ s', Mono gyre H E ω s s' → At b.M s' J (b.proc U) → Moved gyre H E ω b J s' U' Q') : Moved gyre H E ω b J s U' Q' := by
  obtain ⟨s₁, l, m, f, t, -⟩ := h
  obtain ⟨s₂, l', m', f', t', q⟩ := h' s₁ m t
  exact ⟨s₂, l.trans l', m.trans m', ⟨f'.1.trans f.1, fun n hn => (f'.2 n hn).trans (f.2 n hn)⟩, t', q⟩
theorem listing_le (hp : Roomy p) (n : ℕ) : #{i | (listing (p := p) n ∅ i).isSome} ≤ p.T + p.f :=
  le_trans (card_le_card fun i hi => by
    by_contra h; simp [listing, h] at hi) hp.cap
/-- Key generation on a tape that gives `k`: every honest party stores its true share. -/
theorem makes_key (hp : Roomy p) {o k} (ho : (o.map List.length).sum ≤ 16 ^ 6)
    (hκ : (keyPrepare fun i => tapeClear ω (listing 0 ∅) (honest p) (whole ω .keygen (listing 0 ∅)).h (2944 + i)).run = (o, some k)) :
    ∃ s name, Reached gyre H E ω s ∧ s.procs.length = #(honest p) ∧ s.disclosed = [] ∧ (name.rho, name.t) = (keyFinish E k).run.2 ∧
      (fun i => (keyPoly gyre H E ω name i).eval 0) = k.s1 ∧ ∀ w B, Keyed gyre H E ω (.sign name w B) (honest p) s := by
  obtain ⟨s₀, l₀, m₀, n₀, a₀⟩ := begin (Γ := gyre) (H := H) (E := E) (ω := ω) (s := ⟨[], [], [], [], []⟩) (fun _ _ h => h) .keygen ∅
    hp.quorum (by have := hp.procs; simp; omega) nofun (.inl (listing_le hp _))
  set b := whole ω .keygen (listing 0 ∅)
  replace hκ : (keyPrepare fun i => tapeClear ω b.M b.D b.h (2944 + i)).run = (o, some k) := hκ
  have kk {s} : Keyed gyre H E ω b.task (honest p) s := nofun
  have hq := hp.ok.2.1.trans hp.quorum
  obtain ⟨U, mv, h1, h2⟩ := to_lock (H := H) (E := E) hp b kk a₀ (c := keyPrepare fun i => tapeClear ω b.M b.D b.h (2944 + i))
    (rest := keyRest E) (if_pos (hp.key _)) (by rw [hκ]; exact ho)
  rw [hκ, keyRest_eq] at h1
  have pth : Path (b.task = .keygen) ((sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0))
      (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 ([.echoed, .shown (rhoVec k)] : View p) := by
    rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inl rfl⟩, trivial⟩
  have h3 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.echoed, .shown (rhoVec k)]))).1.map (eval 0) =
      .show (tVec E k (rhoVec k)) [] fun o' => .store (rhoOf (rhoVec k)) (tOf o') k.s1 := by
    rw [(clear_append b U _).1, h1]; rfl
  generalize hc : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.echoed, .shown (rhoVec k)]))).1 = c at h3
  obtain ⟨v, n, c, rfl⟩ : ∃ v n c', c = .show v n c' := by cases c <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize hd : c (v.map (eval 0)) = d at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, d = .store rho t s1 := by cases d <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  obtain ⟨s, l, m, f, a, -, q⟩ := (mv.then fun s _ a => drive b gyreGood (hp.quorum.trans (side_le a)) hq _ kk a pth).then
    fun s _ a => all_show b gyreGood kk a hc hq (.inl rfl)
  let name : Name p := ⟨b.M, .dealt b.D b.h :: (U ++ [.echoed, .shown (rhoVec k)] ++ [.shown (v.map (eval 0))]), rho, t⟩
  have e : (sharing gyre H E ω b.sid name.view).1 = .store rho t s1 := by
    rw [sharing_snoc, hc, Plan.after_eq]; simp only [Plan.pre, hd]; rfl
  have ek : keyPoly gyre H E ω name = s1 := by
    have e' := e
    simp only [sharing, name, Bat.sid, b, whole, Task.keyPoly] at e'
    simp only [keyPoly, name, b, whole, e']
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  refine ⟨s, name, l₀.trans l, by rw [f.1, n₀]; simp, (m₀.trans m).disclosed, ?_, by rw [ek]; exact h4.2.2, ?_⟩
  · rw [keyFinish_eq]
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append, name, h4.1, h4.2.1, h3.1]
  rintro w B _ _ _ ⟨⟩
  refine ⟨ek ▸ (e ▸ (node_at b gyreGood (s := s) kk hj₀ _).2 : (Plan.store rho t s1).Low p.f), fun j hj => ?_⟩
  obtain ⟨x, hx⟩ := q rho t s1 hd j hj
  obtain ⟨y, hy⟩ : ∃ y, s.stored j name = some y := by
    have : (s.disk.find? fun x => x.1 = j ∧ x.2.1 = name).isSome := List.find?_isSome.2 ⟨_, hx, by simp [name]⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
    exact ⟨_, by rw [State.stored, hy]; rfl⟩
  rw [hy]
  exact congrArg some (((m₀.trans m).right _ (stored_mem hy)).resolve_left nofun)
end Gyre.Engine.Witness
