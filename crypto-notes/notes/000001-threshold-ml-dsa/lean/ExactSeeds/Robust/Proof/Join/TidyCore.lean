import ExactSeeds.Robust.Proof.Join.TidyMoves
/-! # Single steps keep the facts on the world with true values -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Tidying
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SlotBatch.Joined.Proof (Safe put_self put_ne)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {S : Finset J.E.Dg} {s s' : J.E.Func}
  {v : J.E.Dg → Option (Held (J.ρ h) × (Part → ℕ → Prop))} {T : J.Table} {o : J.E.Dg → Option (J.Offer h)}
  {w : J.E.Dg → Option J.E.Dg}

theorem core_quiet (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) (hr : s'.records = s.records) (hk : s.known ≠ none → s'.known ≠ none)
    (hs : s'.salt = s.salt) (hc : s'.count = s.count) (hm : s'.made = s.made)
    (hi : ∀ j n, s.stand j n = .idle → s'.stand j n = .idle) : Core (h := h) ⟨(s', v), T, o, w⟩ S := by
  refine ⟨fun rid B e => ?_, t.names, fun j => ?_, fun j n k => hi j n (t.idle j n ?_), fun _ k => (k rfl).elim, fun g y e => ?_, t.went,
    fun rid B e => ?_, fun g f e => ?_⟩
  · obtain ⟨a, b, c, d⟩ := t.named rid B (hr ▸ e); exact ⟨a, b, hk c, d⟩
  · obtain ⟨a, b⟩ := t.salts j
    refine ⟨fun g e => ?_, fun rid B e k => ?_⟩
    · obtain ⟨x, y, z⟩ := a g (hs ▸ e); exact ⟨x, y, hk z⟩
    · have := b rid B (hr ▸ e) k
      dsimp only at this ⊢; rwa [hs]
  · dsimp only at k ⊢; rwa [hs, hc] at k
  · have := t.offers g y e
    dsimp only at this ⊢; rwa [hr]
  · have := t.first rid B (hr ▸ e)
    dsimp only at this ⊢; rwa [hm]
  · have := t.made g f (hm ▸ e)
    dsimp only at this ⊢; rwa [hr]

theorem core_hash {d : J.Desk h} (t : Core d S) {z : J.E.Hash} {a : SeedEngine.Setting.Hash.Ans J.E z} {o' : J.E.Dg → Option (J.Offer h)}
    (new : d.table z = none) (fresh : ∀ g, outOf z a = some g → ¬ Used d g)
    (ho : o' = d.offers ∨ ∃ g y, outOf z a = some g ∧ o' = update d.offers g (some y) ∧ ∃ B ∈ d.state.1.records y.rid, B.Joined) :
    Core { d with table := update d.table z (some a), offers := o' } S := by
  have old {z' a'} (e : d.table z' = some a') : update d.table z (some a) z' = some a' := by
    rw [update_of_ne (fun k => by subst k; rw [new] at e; cases e)]; exact e
  have used {g} (u : Used d g) : Used { d with table := update d.table z (some a), offers := o' } g :=
    u.imp (fun ⟨z', a', e, k⟩ => ⟨z', a', old e, k⟩) id
  refine ⟨fun rid B e => ?_, fun x x' rid e e' => ?_, t.salts, t.idle, fun _ k => (k rfl).elim, fun g y e => ?_, fun rid => ⟨(t.went rid).1, ?_⟩,
    t.first, t.made⟩
  · obtain ⟨a, b⟩ := t.named rid B e; exact ⟨old a, b⟩
  · dsimp only at e e'
    by_cases k : SeedEngine.Setting.Hash.name x = z <;> by_cases k' : SeedEngine.Setting.Hash.name x' = z
    · exact SeedEngine.Setting.Hash.name.inj (k.trans k'.symm)
    · subst k; rw [update_self] at e; cases e; rw [update_of_ne k'] at e'
      exact (fresh _ rfl (Or.inl ⟨_, _, e', Or.inl rfl⟩)).elim
    · subst k'; rw [update_self] at e'; cases e'; rw [update_of_ne k] at e
      exact (fresh _ rfl (Or.inl ⟨_, _, e, Or.inl rfl⟩)).elim
    · rw [update_of_ne k] at e; rw [update_of_ne k'] at e'; exact t.names x x' rid e e'
  · rcases ho with rfl | ⟨g', y', e₁, rfl, e₂⟩
    · exact (t.offers g y e).imp_left used
    · dsimp only at e
      by_cases k : g = g'
      · subst k; rw [update_self] at e; cases e
        exact ⟨Or.inl ⟨z, a, by simp, Or.inl e₁⟩, e₂⟩
      · rw [update_of_ne k] at e; exact (t.offers g y e).imp_left used
  · intro g e
    rcases ho with rfl | ⟨g', y', e₁, rfl, -⟩
    · exact (t.went rid).2 g e
    · have k : g ≠ g' := fun k => fresh g' e₁ (Or.inr ⟨rid, k ▸ e⟩)
      simpa only [Option.mem_def, update_of_ne k] using (t.went rid).2 g e

theorem core_salt (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {i : J.E.H} {a : J.E.Dg} (hi : i ∉ J.E.corrupt) (hk : s.known ≠ none)
    (ha : a ∉ S) (u) : Core (h := h)
      ⟨({ s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := u }, v), T, o, w⟩ (S ∪ {a}) := by
  refine ⟨t.named, t.names, fun j => ⟨fun g e => ?_, fun rid B e k => ?_⟩, fun j n k => t.idle j n ?_, fun _ k => (k rfl).elim, t.offers, t.went,
    t.first, t.made⟩
  · dsimp only at e ⊢
    by_cases k : j = i
    · subst k; rw [update_self] at e; cases e; exact ⟨by simp, hi, hk⟩
    · rw [update_of_ne k] at e; exact ((t.salts j).1 g e).imp_left (mem_union_left _)
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := (t.salts j).2 rid B e k
    refine ⟨a₁, a₂, mem_union_left _ a₃, ?_⟩
    dsimp only at a₃ a₄ ⊢
    by_cases k : j = i
    · subst k; rw [update_self]; intro e; cases e; exact ha a₃
    · rwa [update_of_ne k]
  · dsimp only at k ⊢
    by_cases e : j = i
    · subst e; rw [update_self] at k; omega
    · rwa [update_of_ne e, update_of_ne e] at k

/-- A change of one record that keeps its input, request and private values. -/
theorem core_record (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {rid : J.E.Dg} {B B' : J.E.Record} (e : s.records rid = some B)
    (hr : s'.records = update s.records rid (some B')) (hB : B'.x = B.x ∧ B'.req = B.req ∧ B'.priv = B.priv)
    (hk : s'.known = s.known) (hs : s'.salt = s.salt) (hc : s'.count = s.count)
    (hi : ∀ j n, s.stand j n = .idle → s'.stand j n = .idle) (hm : ∀ g, s.made g ≠ none → s'.made g ≠ none)
    (first : (B'.spoiled → v rid ≠ none ∧ B'.first = none) ∧ ∀ g y, B'.first = some (g, y) → w rid = some g ∧ s'.made g ≠ none)
    (made : ∀ g f, s'.made g = some f → (s.made g = some f ∧ (B'.first = B.first ∨ B.first = none)) ∨ ∃ held gives y,
      v rid = some (held, gives) ∧ B'.first = some (g, y) ∧ ∀ s x, f s x = (B'.req.prog.out s x).map fun u =>
        (u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩), valueOf B' held gives s x)) : Core (h := h) ⟨(s', v), T, o, w⟩ S := by
  have cases' {r C} (k : s'.records r = some C) : (r = rid ∧ C = B') ∨ (r ≠ rid ∧ s.records r = some C) := by
    rw [hr] at k
    by_cases q : r = rid
    · subst q; rw [update_self] at k; cases k; exact Or.inl ⟨rfl, rfl⟩
    · rw [update_of_ne q] at k; exact Or.inr ⟨q, k⟩
  refine ⟨fun r C k => ?_, t.names, fun j => ⟨fun g q => ?_, fun r C k q => ?_⟩, fun j n k => hi j n (t.idle j n ?_), fun _ k => (k rfl).elim,
    fun g y q => ⟨(t.offers g y q).1, ?_⟩, t.went, fun r C k => ?_, fun g f q => ?_⟩
  · dsimp only; rw [hk]
    rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · rw [hB.1, hB.2.1, hB.2.2]; exact t.named _ B e
    · exact t.named r C k
  · dsimp only at q ⊢; rw [hk]; exact (t.salts j).1 g (hs ▸ q)
  · dsimp only; rw [hs]
    rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · rw [hB.2.1]; exact (t.salts j).2 _ B e (hB.2.2 ▸ q)
    · exact (t.salts j).2 r C k q
  · dsimp only at k ⊢; rwa [hs, hc] at k
  · obtain ⟨C, k, q⟩ := (t.offers g y q).2
    dsimp only at k ⊢; rw [hr]
    by_cases a : y.rid = rid
    · refine ⟨B', by rw [a, update_self]; rfl, ?_⟩
      rw [a, e] at k; cases k
      unfold SeedEngine.Setting.Record.Joined at *; rw [hB.2.1, hB.2.2]; exact q
    · exact ⟨C, by rwa [update_of_ne a], q⟩
  · rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · exact first
    · exact ⟨(t.first r C k).1, fun g y q => ((t.first r C k).2 g y q).imp_right (hm g)⟩
  · rcases made g f q with ⟨q, a⟩ | ⟨held, gives, y, a⟩
    · obtain ⟨r, C, held, gives, y, e₁, e₂, e₃, e₄⟩ := t.made g f q
      by_cases k : r = rid
      · subst k
        dsimp only at e₁; rw [e] at e₁; cases e₁
        refine ⟨r, B', held, gives, y, by dsimp only; rw [hr, update_self], e₂, ?_, fun s x => ?_⟩
        · rw [a.resolve_right (by simp [e₃]), e₃]
        · rw [valueOf_congr hB.2.1, hB.2.1]; exact e₄ s x
      · exact ⟨r, C, held, gives, y, by dsimp only; rwa [hr, update_of_ne k], e₂, e₃, e₄⟩
    · exact ⟨rid, B', held, gives, y, by dsimp only; rw [hr, update_self], a⟩

theorem core_draw (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {y : J.Offer h} {g : J.E.Dg} {B : J.E.Record} (e : s.records y.rid = some B)
    (hj : B.Joined) (new : v y.rid = none) (fresh : o g = some y ∨ ¬ Used (h := h) ⟨(s, v), T, o, w⟩ g) (u) :
    Core (h := h) ⟨(s, update v y.rid (some u)), T, update o g (some y), update w y.rid (some g)⟩ S := by
  have hw : w y.rid = none := (t.went y.rid).1.2 new
  have hv {r a} (k : v r = some a) : update v y.rid (some u) r = some a := by
    rw [update_of_ne (fun q => by subst q; rw [new] at k; cases k)]; exact k
  have hw' {r a} (k : w r = some a) : update w y.rid (some g) r = some a := by
    rw [update_of_ne (fun q => by subst q; rw [hw] at k; cases k)]; exact k
  refine ⟨t.named, t.names, t.salts, t.idle, fun _ k => (k rfl).elim, fun g' y' q => ?_, fun r => ?_, fun r C k => ⟨fun q => ?_, fun g y q => ?_⟩,
    fun g f q => ?_⟩
  · dsimp only at q
    by_cases k : g' = g
    · subst k; rw [update_self] at q; cases q
      exact ⟨Or.inr ⟨y.rid, by simp⟩, B, e, hj⟩
    · rw [update_of_ne k] at q
      exact (t.offers g' y' q).imp_left fun a => a.imp id fun ⟨r, a⟩ => ⟨r, hw' a⟩
  · dsimp only
    by_cases k : r = y.rid
    · subst k; simp
    · rw [update_of_ne k, update_of_ne k]
      refine ⟨(t.went r).1, fun g' q => ?_⟩
      obtain ⟨y', a, b⟩ := (t.went r).2 g' q
      have : g' ≠ g := by
        rintro rfl
        rcases fresh with c | c
        · dsimp only at a; rw [c] at a; cases a; exact k b.symm
        · exact c (Or.inr ⟨r, q⟩)
      exact ⟨y', by rwa [Option.mem_def, update_of_ne this], b⟩
  · obtain ⟨a, b⟩ := (t.first r C k).1 q
    obtain ⟨x, a⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨by dsimp only; rw [hv a]; simp, b⟩
  · exact ((t.first r C k).2 g y q).imp_left hw'
  · obtain ⟨r, C, held, gives, y, e₁, e₂, e₃⟩ := t.made g f q
    exact ⟨r, C, held, gives, y, e₁, hv e₂, e₃⟩

/-- A party with the right salt is new on the name of its request. -/
theorem Core.newcomer (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {i : J.E.H} {x : J.E.Name} {y : J.E.Request} {rid : J.E.Dg}
    (hp : J.X.parse x = some y) (hs : s.salt i = some (y.salt i)) (hT : T (.name x) = some rid) {B : J.E.Record}
    (e : s.records rid = some B) : B.x = x ∧ B.req = y ∧ B.priv i = none := by
  obtain ⟨a, b, -⟩ := t.named rid B e
  have k : B.x = x := t.names _ _ _ a hT
  have k' : B.req = y := by rw [k, hp] at b; cases b; rfl
  refine ⟨k, k', by_contra fun q => ((t.salts i).2 rid B e q).2.2.2 ?_⟩
  rw [k']; exact hs

theorem core_start (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) {i : J.E.H} {x : J.E.Name} {y : J.E.Request} {rid : J.E.Dg}
    (hp : J.X.parse x = some y) (hi : i ∈ y.prog.targets) (hs : s.salt i = some (y.salt i)) (hT : T (.name x) = some rid)
    {B : J.E.Record} (hB : s.records rid = some B ∨ (s.records rid = none ∧ B.x = x ∧ B.req = y ∧ B.priv = (fun _ => none) ∧
      ¬ B.spoiled ∧ B.first = none)) (p : J.E.Priv) :
    Core (h := h) ⟨({ s with
      salt := update s.salt i none, records := update s.records rid (some { B with priv := update B.priv i (some p) })
      stand := put s.stand i (s.count i) (.joined rid) }, v), T, o, w⟩ S := by
  obtain ⟨s₁, s₂, s₃⟩ := (t.salts i).1 _ hs
  have hx : B.x = x ∧ B.req = y := hB.elim (fun e => (t.newcomer hp hs hT e).imp_right And.left) fun e => ⟨e.2.1, e.2.2.1⟩
  have cases' {r C} (k : update s.records rid (some { B with priv := update B.priv i (some p) }) r = some C) :
      (r = rid ∧ C = { B with priv := update B.priv i (some p) }) ∨ (r ≠ rid ∧ s.records r = some C) := by
    by_cases q : r = rid
    · subst q; rw [update_self] at k; cases k; exact Or.inl ⟨rfl, rfl⟩
    · rw [update_of_ne q] at k; exact Or.inr ⟨q, k⟩
  have salt (j : J.E.H) {a} (k : s.salt j ≠ some a) : update s.salt i none j ≠ some a := by
    by_cases q : j = i
    · subst q; simp
    · rwa [update_of_ne q]
  refine ⟨fun r C k => ?_, t.names, fun j => ⟨fun g q => ?_, fun r C k q => ?_⟩, fun j n k => ?_, fun _ k => (k rfl).elim,
    fun g z q => ⟨(t.offers g z q).1, ?_⟩, t.went, fun r C k => ?_, fun g f q => ?_⟩
  · rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · exact ⟨by dsimp only; rw [hx.1]; exact hT, by dsimp only; rw [hx.1, hx.2]; exact hp, s₃, i, by simp⟩
    · exact t.named r C k
  · exact (t.salts j).1 g (by_contra fun a => salt j a q)
  · rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · dsimp only at q ⊢
      by_cases a : j = i
      · subst a; rw [hx.2]; exact ⟨s₂, hi, s₁, by simp⟩
      · rw [update_of_ne a] at q
        rcases hB with e | e
        · obtain ⟨a₁, a₂, a₃, a₄⟩ := (t.salts j).2 _ B e q; exact ⟨a₁, a₂, a₃, salt j a₄⟩
        · exact (q (by rw [e.2.2.2.1])).elim
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := (t.salts j).2 r C k q; exact ⟨a₁, a₂, a₃, salt j a₄⟩
  · dsimp only at k ⊢
    by_cases a : j = i
    · subst a
      rw [update_self] at k
      have k : s.count j < n := k.resolve_right fun k => k.2 rfl
      rw [put_ne _ _ (fun e => by cases e; omega)]; exact t.idle j n (Or.inl k)
    · rw [update_of_ne a] at k
      rw [put_ne _ _ (fun e => by cases e; exact a rfl)]; exact t.idle j n k
  · obtain ⟨C, k, q⟩ := (t.offers g z q).2
    dsimp only at k ⊢
    by_cases a : z.rid = rid
    · refine ⟨_, by rw [a, update_self]; rfl, fun j j₁ j₂ => ?_⟩
      rw [a] at k
      rcases hB with e | e
      · rw [e] at k; cases k
        dsimp only
        by_cases b : j = i
        · subst b; simp
        · rw [update_of_ne b]; exact q j j₁ j₂
      · rw [e.1] at k; cases k
    · exact ⟨C, by rwa [update_of_ne a], q⟩
  · rcases cases' k with ⟨rfl, rfl⟩ | ⟨-, k⟩
    · rcases hB with e | e
      · exact t.first _ B e
      · exact ⟨fun a => (e.2.2.2.2.1 a).elim, fun g y a => by rw [show _ = _ from e.2.2.2.2.2] at a; cases a⟩
    · exact t.first r C k
  · obtain ⟨r, C, held, gives, z, e₁, e₂⟩ := t.made g f q
    by_cases a : r = rid
    · subst a
      rcases hB with e | e
      · dsimp only at e₁; rw [e] at e₁; cases e₁
        exact ⟨r, { B with priv := update B.priv i (some p) }, held, gives, z, by simp, e₂⟩
      · dsimp only at e₁; rw [e.1] at e₁; cases e₁
    · exact ⟨r, C, held, gives, z, by dsimp only; rwa [update_of_ne a], e₂⟩
end ExactSeeds.Robust.Join.Proof.Tidying
