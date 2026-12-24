import Gyre.Async.Links.Proof.Quantum
import Gyre.Async.Links.Witness.CarryArena
import Gyre.Async.Links.Witness.SignsSpec
import Gyre.Async.Quantum.Witness.Signs
import Gyre.Async.Witness.Chance.Run
/-! # From no key to a valid signature on links: the proofs -/
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Game.Wit Common
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Base.Cover Gyre.Async.JoinRun.Kg Gyre.Async.Wit48 Classical Filter
section
variable {L : Type} [Field L] [Algebra Fq L] {c : Ctx Fq (V L) ℕ} {σ σ' : State ℕ (V L)} {cor : ℕ → Bool}
omit [Field L] [Algebra Fq L] in
theorem Kept.add (k : Kept cor σ) {pid x} (hx : σ.running pid = some x) (r) : Kept cor (σ.add pid x r) := by
  have e : parties (σ.add pid x r) = parties σ := parties_set hx rfl
  refine ⟨e ▸ k.1, fun y hy => e ▸ ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact k.2 y hy
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map_of_mem (List.mem_of_getElem? (Option.filter_eq_some_iff.1 hx).1)
theorem Kept.step (k : Kept c.cor σ) {a} (h : c.step .none a σ = some σ') : Kept c.cor σ' := by
  have set {pid x y} (hx : σ.running pid = some x) (e : y.party = x.party) : Kept c.cor { σ with procs := σ.procs.set pid y } :=
    have e : parties { σ with procs := σ.procs.set pid y } = parties σ := parties_set hx e
    ⟨e ▸ k.1, fun y hy => e ▸ k.2 y hy⟩
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  · split at h <;> cases h
    next n => exact ⟨by simpa [parties, or_imp, forall_and, n] using k.1, fun y hy => by
      simpa [parties] using .inl (by simpa [parties] using k.2 y hy)⟩
  · obtain ⟨x, r, rfl⟩ := h; exact set r rfl
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact k.add r _
  · obtain ⟨x, r, _, _, rfl⟩ := h; exact k.add r _
  · obtain ⟨x, r, _, _, h⟩ := h; split at h <;> cases h; exact k.add r _
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact k.add r _
  · obtain ⟨x, r, h⟩ := h; split at h <;> cases h; exact set r rfl
theorem took_arrive {pid i} (h : c.step .none (.arrive pid i) σ = some σ') : ∃ y ∈ σ.net[i]?, (parties σ)[pid]? = some y.x.1 := by
  simp only [Ctx.step, Option.bind_eq_some_iff] at h
  obtain ⟨x, r, y, hy, h⟩ := h
  refine ⟨y, hy, ?_⟩
  rw [parties, List.getElem?_map, (Option.filter_eq_some_iff.1 r).1]
  exact congrArg some (by simpa using (Basic.ite_some h).1 : y.x.1 = x.party).symm
theorem took_inject {pid q m} (h : c.step .none (.inject pid q m) σ = some σ') : c.cor q ∧ pid < σ.procs.length := by
  simp only [Ctx.step, Option.bind_eq_some_iff] at h
  obtain ⟨x, r, h⟩ := h
  exact ⟨by simpa using (Basic.ite_some h).1, (List.getElem?_eq_some_iff.1 (Option.filter_eq_some_iff.1 r).1).1⟩
theorem resolve_inject {p : Game.Setup L} {τ ς pid q m a} (h : p.resolve τ ς σ (.inject pid q m) = some a) :
    ∃ m', a = .inject pid q m' := by
  rcases m with ⟨s, i, _, l, _, pay⟩ | _ | _
  · cases pay <;> exact ⟨_, (Option.some.inj h).symm⟩
  all_goals exact ⟨_, (Option.some.inj h).symm⟩
variable [Fintype L] {p : Game.Setup L} {H : Bytes → Common.Out} {Ex : Game.Rho → Arith.Mat}
/-- A list of actions that the game with hashed digests takes in turn. -/
theorem hashed_along {t : Hashes L} : ∀ {l : List (hashed p H Ex).A} {σ σ'},
    l.foldlM (fun σ y => Hashed.move p t.τ t.ς (Hashed.step (Hashed.digs p t.h t.h) (t.ctx p H) y.2) y.1 σ) σ = some σ' →
    (∀ y ∈ l, y.2 = Hashed.Sign.bare ∨ ∃ pid b, y.1 = .loc pid b) → Kept p.cor σ →
    Along (G := hashed p H Ex) Taken t l σ ∧ ending (G := hashed p H Ex) t l σ = σ' ∧ Kept p.cor σ'
  | [], _, _, e, _, k => ⟨trivial, Option.some.inj e, Option.some.inj e ▸ k⟩
  | ⟨a, w⟩ :: l, σ, σ', e, form, k => by
    obtain ⟨σ₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (Hashed.move p t.τ t.ς _ a σ).bind _ = some σ' from e)
    have next : (acts (hashed p H Ex) t (a, w) σ).2 = σ₁ := congrArg (·.getD σ) e₁
    obtain ⟨b, h₁, h₂⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 e₁).1
    have k₁ : Kept p.cor σ₁ := by
      unfold Hashed.step at h₂
      split at h₂
      · obtain ⟨x, r, h₂⟩ := Option.bind_eq_some_iff.1 h₂
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h₂
        exact k.add r _
      · exact Kept.step (c := t.ctx p H) k h₂
    obtain ⟨h, e', k'⟩ := hashed_along e₂ (fun y m => form y (List.mem_cons_of_mem _ m)) k₁
    refine ⟨⟨?_, next ▸ h⟩, (congrArg _ next).trans e', k'⟩
    have f := form _ List.mem_cons_self
    cases a <;> try trivial
    · obtain rfl : w = _ := f.resolve_right nofun
      cases h₁
      exact ⟨rfl, took_arrive h₂⟩
    · obtain rfl : w = _ := f.resolve_right nofun
      rename_i pid q m
      obtain ⟨m', rfl⟩ : ∃ m', b = .inject pid q m' := by
        cases m
        all_goals exact ⟨_, (Option.some.inj h₁).symm⟩
      exact ⟨rfl, took_inject (c := t.ctx p H) h₂⟩
/-- The same for the game with ideal digests. -/
theorem digests_along {t : Tables L} : ∀ {l : List (digests p H Ex).A} {σ σ'},
    l.foldlM (Digests.Witness.accepted p H t.τ t.υ t.ς (t.ctx p H)) σ = some σ' → Kept p.cor σ →
    Along (G := digests p H Ex) Taken t l σ ∧ ending (G := digests p H Ex) t l σ = σ' ∧ Kept p.cor σ'
  | [], _, _, e, k => ⟨trivial, Option.some.inj e, Option.some.inj e ▸ k⟩
  | a :: l, σ, σ', e, k => by
    obtain ⟨σ₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (Digests.Witness.accepted p H t.τ t.υ t.ς _ σ a).bind _ = some σ' from e)
    rw [Digests.Witness.accepted_eq] at e₁
    have next : (acts (digests p H Ex) t a σ).2 = σ₁ := congrArg (·.getD σ) e₁
    obtain ⟨b, h₀, h₁⟩ := Option.bind_eq_some_iff.1 e₁
    obtain ⟨b', h₁, h₂⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 h₁).1
    obtain ⟨h, e', k'⟩ := digests_along e₂ (Kept.step (c := t.ctx p H) k h₂)
    refine ⟨⟨?_, next ▸ h⟩, (congrArg _ next).trans e', k'⟩
    cases a <;> try trivial
    · cases h₀; cases h₁
      exact ⟨rfl, took_arrive h₂⟩
    · cases h₀
      obtain ⟨m', rfl⟩ := resolve_inject h₁
      exact ⟨rfl, took_inject (c := t.ctx p H) h₂⟩
omit [Fintype L] in
theorem gave_near {u υ π τ₀ k f} (h : Strong.Gave p u H (p.game u H τ₀ υ π) σ k f) :
    ∀ᶠ τ in near τ₀, Strong.Gave p u H (p.game u H τ υ π) σ k f := by
  obtain ⟨s, r, pub, rd, h1, h2, h3, h4⟩ := h
  have R := Coupling.Cover.game_reads (τ := fun t => t) (υ := fun _ => υ) (π := fun _ => π) (H := fun _ => H) p u (read_near τ₀)
    (fun _ => .const _) (fun _ => .const _) fun _ => rfl
  have hw := Coupling.Cover.wires_loc' (Coupling.Cover.calm p u (p.circuit u 0)) (fun τ => p.game u H τ υ π) s pub
    (pt := fun τ => (Coupling.Cover.orc (Coupling.Cover.calm p u (p.circuit u 0)) (p.game u H τ υ π)).truePt s 0)
    fun i G v => R.truePt (c := Coupling.Cover.calm p u (p.circuit u 0)) (s := s) 0 i G v
  simp only [← Coupling.Cover.game_orc] at hw
  filter_upwards [hw.ev] with τ e
  refine ⟨s, r, pub, rd, h1, h2, ?_, by rw [e]; exact h4⟩
  rw [show p.game u H τ υ π = Rename.withCalls (p.game u H τ₀ υ π) (p.game u H τ υ π) from Digests.params_same ..]
  exact h3
omit [Fintype L] in
theorem backed_same {u τ τ' υ π k m} (h : Backed p u (p.game u H τ υ π) σ k m) : Backed p u (p.game u H τ' υ π) σ k m := by
  rw [show p.game u H τ' υ π = Rename.withCalls (p.game u H τ υ π) (p.game u H τ' υ π) from Digests.params_same ..]
  exact h
variable (L) in
theorem idle : Idle L := fun _ _ _ _ _ => ⟨fun _ ⟨_, _, _, _, ⟨_, h, _⟩, _⟩ => (nomatch h), fun _ ⟨⟨_, h, _⟩, _⟩ => nomatch h⟩
omit [Fintype L] in
theorem stray_tables {u τ τ' υ π} (e : Strong.reads (p.game u H τ' υ π) σ = Strong.reads (p.game u H τ υ π) σ) :
    Astray p u (p.game u H τ' υ π) σ (p.keysIn u (p.game u H τ' υ π)) ↔ Astray p u (p.game u H τ υ π) σ (p.keysIn u (p.game u H τ υ π)) :=
  astray_same rfl (Wide.stray_reads rfl (fun _ => .rfl) e)
omit [Fintype L] in
theorem bits_circ (hD : p.Dims) {u} (hc : c.circ = p.circuit u H) : c.BitsOk := by
  have one {c c' : Ctx Fq (V L) ℕ} (e : c'.circ = c.circ) (b : c.BitsOk) : c'.BitsOk := fun s η x vals h₁ h₂ h₃ j hj => by
    have pre {st xs} (k : c'.PreOn s η x st xs) : c.PreOn s η x st xs := by
      induction k with
      | pre a _ d ih => exact .pre (e ▸ a) ih (by rw [d, Ctx.preVals, Ctx.preVals, e])
    have := b s η x vals (e ▸ h₁) (fun y hy => pre (h₂ y hy)) (e ▸ h₃) j hj
    simp only [Ctx.newShare, Ctx.newChunk, Ctx.newVal, Ctx.coefWire, e] at this ⊢
    exact this
  exact one (c := p.game u H 0 0 0) hc (Plan.bitsOk (fits_params p u H 0 0 0 _ hD (fun _ _ => zero_mem _) fun _ _ => zero_mem _))
omit [Fintype L] in
theorem calm_unlucky (hD : p.Dims) {u} (hc : c.circ = p.circuit u H) (k : Hashed.Witness.Unlucky c σ) :
    ¬ Astray p u c σ (Hashed.keysIn p u c) ∧ ∀ y ∈ Hashed.keysIn p u c σ, ∀ m ∈ y.2, ∃ o, σ.Had (.holds o) ∧ o.body.key.isSome := by
  obtain ⟨O, c', υ, R, rfl, good, reach, luck⟩ := k
  have holds := holds_map (σ := υ) (σ' := O.state υ) (G := O.proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_open _)
  have hc' : c'.circ = p.circuit u H := (congrArg (·.circ) R.same).symm.trans hc
  refine ⟨fun w => not_astray good reach (not_strayH hc' good (bits_circ hD hc') reach luck)
    ((astray_map (G := O.proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_open _) (congrArg (·.cor) R.same)
      (stray_congr holds fun g k => by rw [along_open, Hashed.Keyed.keys_open R])).1 w), fun y hy m hm => ?_⟩
  rw [Hashed.Keyed.keys_open R] at hy
  obtain ⟨⟨s, st, pub⟩, -, e⟩ := List.mem_filterMap.1 hy
  cases st <;> cases e
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hm
  split at e
  · exact (keyed_held good reach ⟨x, hx, hz⟩).imp fun o k => ⟨(holds o).2 k.1, k.2⟩
  · cases e
omit [Fintype L] in
theorem calm_hashed (hD : p.Dims) {u h τ π k f} (n : Hashed.Witness.Unlucky (Hashed.game p u H h τ π) σ)
    (s : Hashed.Witness.Signed p u H (Hashed.game p u H h τ π) σ k f) {c'} (e : c' = Rename.withCalls (Hashed.game p u H h τ π) c') :
    (∃ o, σ.Had (.holds o) ∧ o.body.key.isSome) ∧ ¬ Astray p u c' σ (Hashed.keysIn p u c') := by
  obtain ⟨a, b⟩ := calm_unlucky (p := p) (u := u) (H := H) hD rfl n
  obtain ⟨_, -, _, _, -, -, -, -, ⟨y, hy, -, hm⟩, -⟩ := s
  exact ⟨b y hy _ hm, fun w => a ((astray_same (congrArg (·.cor) e)
    (stray_congr (fun _ => .rfl) fun g k => by rw [Hashed.Keyed.keys_calls e])).1 w)⟩
omit [Fintype L] in
theorem reach_accepted {τ υ ς} {c : Ctx Fq (V L) ℕ} : ∀ {l σ σ'}, List.foldlM (Digests.Witness.accepted p H τ υ ς c) σ l = some σ' →
    c.Reachable .none σ → c.Reachable .none σ'
  | [], _, _, e, r => Option.some.inj e ▸ r
  | a :: l, σ, σ', e, r => by
    obtain ⟨σ₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (Digests.Witness.accepted p H τ υ ς c σ a).bind _ = some σ' from e)
    rw [Digests.Witness.accepted_eq] at e₁
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 e₁
    exact reach_accepted e₂ (Digests.reach_move r h)
end
theorem few_parties [Pick] {τ} (h : Upto Game.Wit.ctx .none 100000 .init τ) : ∀ q ∈ parties (L := K48) (Corrupt.asCorrupt 3 4 τ), q < 5 := by
  simp only [parties, Corrupt.asCorrupt, List.forall_mem_map]
  intro w hw
  have := Hashed.Sign.upto_parties h nofun w hw
  unfold Corrupt.idle
  split_ifs
  exacts [Nat.lt_succ_self 4, by omega]
theorem drawn {β γ : Type} [Fintype β] [Nonempty β] (b : β) {f : β → PMF γ} {y} (h : y ∈ (f b).support) :
    y ∈ (unif β >>= f).support := (PMF.mem_support_bind_iff ..).2 ⟨b, PMF.mem_support_uniformOfFintype b, h⟩
theorem bytes_zero (S : Finset (SaltName (V K48))) : bytes S 0 = 0 := funext fun x => by rw [bytes, Digests.Witness.table_zero]; rfl
theorem digests_signs [Fintype K48] [Pick] : ∃ p : Game.Setup K48, p.enc = Pick.enc ∧ p.Ok ∧ Digests.Blind p ∧
    Hashed.Witness.Modest p ∧ OnLinks (digests p Pick.H Pick.Ex) (gave p Pick.H Pick.Ex picked) atTop 5 100000 := by
  obtain ⟨l, σ, few, len, -, go, luck, s, j, m, z, h1, h2, h3, h4, y, hy, ey, hm, e1, e2, hb, f, em, hf, hv⟩ :=
    Digests.Witness.run Digests.Witness.calm (P := fun σ => ∀ q ∈ parties (L := K48) σ, q < 5) fun _ => few_parties
  rw [ey] at e1 e2 hb hf hv
  refine ⟨_, rfl, capped_ok .., fun _ => rfl, Hashed.Witness.modest, onLinks_of digests_sound l f len ?_⟩
  have close := Digests.Witness.cut_near ones_lies.fixed
  rw [Digests.Long.plain_ones] at close
  have ok := capped_ok 100000 100000 (2 ^ 26)
  have lies : Lies (L := K48) (X := MulCall (V K48)) (·.s) 0 := fun _ _ => zero_mem _
  have good := good_game _ pubAt Pick.H ones 0 0 ok.dims ones_lies lies ⟨ok.2.2.1, ok.2.2.2.1⟩ Wit48.binds
  have reach := reach_accepted go .refl
  have calm := not_astray good reach
    (not_stray (u := pubAt) rfl good (Plan.bitsOk (fits_params _ pubAt Pick.H ones 0 0 _ ok.dims ones_lies lies)) reach luck)
  have rd := Strong.reads_loc (τ := fun t => t) (υ := fun _ => 0) (π := fun _ => 0) (capped 100000 100000 (2 ^ 26)) pubAt Pick.H
    (read_near ones) (fun _ => .const _) (fun _ => .const _) σ
  filter_upwards [close.eventually (((Digests.Witness.run_loc (capped 100000 100000 (2 ^ 26)) Pick.H pubAt ones 0 0 0 l .init).ev.and
    (gave_near hf)).and rd.ev)] with S ⟨⟨e, hf'⟩, er⟩
  rw [go] at e
  obtain ⟨σ', go', e'⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, ek⟩ := Prod.mk.inj e'
  refine ⟨⟨pubAt, Digests.Witness.cut ones S, 0, 0, 0⟩, drawn pubAt.1 (drawn pubAt.2.1
    (drawn (fun x : S.1.1 => ones x) (drawn 0 (drawn 0 (drawn 0
    ((PMF.mem_support_pure_iff ..).2 ?_)))))), ?_⟩
  · simp only [Digests.Witness.table_zero, Digests.Witness.inField_zero, bytes_zero]; rfl
  obtain ⟨al, en, kp⟩ := digests_along (Ex := Pick.Ex) (t := ⟨pubAt, Digests.Witness.cut ones S, 0, 0, 0⟩) go' ⟨nofun, nofun⟩
  refine ⟨lays_of digests_sound al (en ▸ kp) (en ▸ few), ?_⟩
  rw [en]
  refine ⟨s, j, m, z, h1, h2, h3, h4, em, ⟨y, (congrArg (y ∈ ·) ek).mpr hy, ey, ?_⟩, e1, e2, ?_, hf', hv, Wit48.binds, keyed_held good reach h1,
    fun w => calm ((stray_tables er).1 w)⟩ <;> rw [em]
  exacts [hm, backed_same hb]
theorem hashed_signs [Fintype K48] [Pick] : ∃ p : Game.Setup K48, p.enc = Pick.enc ∧ p.Ok ∧ Hashed.Witness.Modest p ∧
    OnLinks (hashed p Pick.H Pick.Ex) (signed p Pick.H Pick.Ex picked) atTop 5 100000 := by
  obtain ⟨h, l, σ, f, len, form, go, few, ok, -, luck, -, hf⟩ := Hashed.Witness.ran
  refine ⟨_, rfl, ok.ok, Hashed.Witness.modest, onLinks_of hashed_sound l f len ?_⟩
  have hh (x) : ∀ᶠ S in atTop, Hashed.Witness.cutH h S x = h x := by
    filter_upwards [eventually_ge_atTop ((∅, {x}, ∅, ∅) : Hashed.Inputs K48)] with S hS
    exact dif_pos (hS.2.1 (Finset.mem_singleton_self x))
  have hτ (x) : ∀ᶠ S in atTop, Hashed.Witness.cutT S x = ones x := by
    filter_upwards [eventually_ge_atTop (({x}, ∅, ∅, ∅) : Hashed.Inputs K48)] with S hS
    exact (Hashed.Lifts.field_eq (τ := table S.1 fun x => ones x) (τ' := ones) rfl
      (dif_pos (hS.1 (Finset.mem_singleton_self x)))).trans (congrFun ones_lies.fixed x)
  have loc : ∀ l σ, Loc (map some atTop) none fun t : Option (Hashed.Inputs K48) =>
      Hashed.Sign.runs (capped 100000 100000 (2 ^ 26)) (t.elim h (Hashed.Witness.cutH h)) (t.elim ones Hashed.Witness.cutT) l σ := fun l => by
    induction l with
    | nil => exact fun _ => .const _
    | cons y l ih => exact fun σ => Loc.bind (Hashed.Near.move_loc (ς := fun _ => 0) _ hτ (fun _ => .const _) y.1 σ fun a =>
        Hashed.Near.step_loc (H := Pick.H) (π := fun _ => 0) _ pubAt hh hτ (fun _ => .const _) y.2 a σ) ih
  filter_upwards [eventually_map.1 (loc l .init).ev] with S e
  refine ⟨⟨pubAt, Hashed.Witness.cutH h S, Hashed.Witness.cutT S, 0, 0⟩, drawn pubAt.1
    (drawn pubAt.2.1 (drawn (fun x : S.1 => ones x)
    (drawn (fun x : S.2.1 => h x) (drawn 0 (drawn 0 ((PMF.mem_support_pure_iff ..).2 ?_)))))), ?_⟩
  · simp only [Digests.Witness.table_zero, bytes_zero]; rfl
  obtain ⟨al, en, kp⟩ := hashed_along (H := Pick.H) (Ex := Pick.Ex) (t := ⟨pubAt, Hashed.Witness.cutH h S, Hashed.Witness.cutT S, 0, 0⟩)
    (e.trans go) form ⟨nofun, nofun⟩
  refine ⟨lays_of hashed_sound al (en ▸ kp) (en ▸ List.forall_mem_map.2 few), ?_⟩
  rw [en]
  exact ⟨hf.calls (Hashed.Witness.game_calls ..), Wit48.binds, calm_hashed ok.ok.dims luck hf (Hashed.Witness.game_calls ..)⟩
section
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)
theorem read_on (u) (s : Sd L) (o) (h : o ∈ s.out) : p.keyAt u s = p.keyAt u (on o) ∧ s.key = o.body.key ∧ s.origin = o.sid.origin := by
  have e : s.key = o.body.key := by rw [Sid.key, Option.mem_def.1 h]; rfl
  have e' : (on o).key = o.body.key := rfl
  exact ⟨by simp only [Game.Setup.keyAt, e, e'], e, Output.origin_of_out (Option.mem_def.1 h)⟩
omit [Field L] [Algebra Fq L] in
theorem used_erased (σ : State ℕ (V L)) : used (erased σ) = used σ := by
  simp only [used, erased, List.flatMap_map, List.filterMap_map]
  congr 1; funext x; congr 1; funext y; cases y <;> first | rfl | (rename_i t; cases t <;> rfl)
theorem held_erased (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : Hashed.held c (erased σ) = Hashed.held c σ := by
  have j (x : Proc ℕ (V L)) (s) : Proc.joinedAt { x with mem := x.mem.map blank } s = x.joinedAt s := by
    simp only [Proc.joinedAt, List.findSome?_map]; congr 1; funext y; cases y <;> first | rfl | (rename_i t; cases t <;> rfl)
  have k (x : Proc ℕ (V L)) (s i Hd) : Proc.ptsOn { x with mem := x.mem.map blank } s i Hd = x.ptsOn s i Hd := by
    simp only [Proc.ptsOn, List.findSome?_map]; congr 1; funext y; cases y <;> first | rfl | (rename_i t; cases t <;> rfl)
  funext s i Hd v
  simp only [Hashed.held, erased, List.find?_map, Function.comp_def, j, k, Option.isSome_map]
  congr 1; funext a
  cases List.find? _ σ.procs
  · rfl
  · simp only [Option.map_some, Option.elim, Ctx.myPt, k]
theorem not_backed (u c) (σ : State ℕ (V L)) (k m) : ¬ Approval.Backed p u c (erased σ) k m := by
  rintro ⟨s, i, n, js, -, -, -, -, hf, h⟩
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hf)
  obtain ⟨hj, ho⟩ := List.mem_filter.1 hj
  obtain ⟨x, hx, -, -, key, -, hk⟩ := h j hj ho
  obtain ⟨x', -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, e⟩ := List.mem_map.1 hk
  cases y <;> first | cases e | (rename_i t; cases t <;> cases e)
/-- Under both readings of the keys, the same outputs are astray once the approvals of messages are erased. -/
theorem astray_erased (u c) (σ : State ℕ (V L)) :
    ∀ keys ∈ [p.keysIn u c, Hashed.keysIn p u c], Astray p u c (erased σ) keys ↔ Astray p u c σ keys := fun keys hk => by
  have keeps (y z : Fact ℕ (V L)) (h : ∀ k m s, .fellBack s = z ↔ .ok (.msg k m) = z) : blank y = z ↔ y = z := by
    cases y <;> first | rfl | (rename_i t; cases t <;> first | rfl | exact h ..)
  have a (y : Fact ℕ (V L)) (o) : blank y = .holds o ↔ y = .holds o := keeps _ _ (by simp)
  have b (y : Fact ℕ (V L)) (e) : blank y = .echoed e ↔ y = .echoed e := keeps _ _ (by simp)
  have d (y : Fact ℕ (V L)) (r) : blank y = .ok (.committee r) ↔ y = .ok (.committee r) := keeps _ _ (by simp)
  have h (o) : (erased σ).Had (.holds o) ↔ σ.Had (.holds o) := by
    simp only [State.Had, erased, List.mem_map, exists_exists_and_eq_and, a, exists_eq_right]
  have s : Stray p u (erased σ) keys ↔ Stray p u σ keys := stray_congr h fun g k => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rw [mem_along, mem_along, used_erased]
    · rw [mem_alongH, mem_alongH, used_erased, held_erased]
  simp only [Astray, s, h]
  simp only [Moved, erased, List.mem_map, exists_exists_and_eq_and, a, b, d, exists_eq_right]
/-- Each part of Moved is read. -/
theorem not_moved {c : Ctx Fq (V L) ℕ} (hc : c.cor = p.cor) {σ : State ℕ (V L)} {o : Async.Out ℕ (V L)}
    (no : o.body.committee ≠ o.sid.hd.target ∨ ¬ σ.Had (.ok (.committee o.sid.hd.target)) ∨ (∃ o' ∈ o.sid.out, ¬ σ.Had (.holds o')) ∨
      Thin p σ o.sid) : ¬ Moved c σ o := fun ⟨e, acks, js, ms, ht, hf, all⟩ => by
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hf)
  obtain ⟨x, hx, -, -, ok, old⟩ := all j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2
  rcases no with n | n | ⟨o', ho, n⟩ | n
  · exact n e
  · exact n ⟨x, hx, ok⟩
  · exact n ⟨x, hx, old _ ho⟩
  simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ms
  have count {l : List ℕ} {φ : ℕ → Bool} (nd : l.Nodup) (h : ∀ j ∈ l, j ∈ js ∧ φ j) : l.length ≤ o.sid.members.countP φ :=
    List.countP_eq_length_filter ▸ (List.subperm_of_subset nd fun j hj => List.mem_filter.2 ⟨ms.2 j (h j hj).1, (h j hj).2⟩).length_le
  have echoed (j) (hj : j ∈ js) (hh : c.honest o.sid j = true) :
      ∃ x ∈ σ.procs, o.sid.party j = some x.party ∧ ¬ p.cor x.party ∧ .echoed (.fix o.sid acks) ∈ x.mem := by
    obtain ⟨x, hx, hp, he, -⟩ := all j hj hh
    exact ⟨x, hx, hp, by simpa [Ctx.honest, hp, hc] using hh, he⟩
  rcases n acks with n | n
  · exact not_le.2 hf ((count (ms.1.filter _) fun j hj =>
      ⟨(List.mem_filter.1 hj).1, decide_eq_true (echoed j (List.mem_filter.1 hj).1 (List.mem_filter.1 hj).2)⟩).trans n)
  · refine not_le.2 n (ht.trans (count ms.1 fun j hj => ⟨hj, decide_eq_true ?_⟩))
    by_cases hh : c.honest o.sid j = true
    · exact .inl (echoed j hj hh)
    · exact .inr (by cases e : o.sid.party j <;> simp_all [Ctx.honest])
theorem valid_of {H : Bytes → Common.Out} {k : Key} {f} (h : PrH H (Circuit.verify k.rho k.A k.t f) = 1) :
    Arith.verify (fun x => pure (H x)) k.rho k.A k.t f = pure true ∧ Circuit.hints f.h ≤ 55 := by
  obtain ⟨b, e1, e2⟩ : ∃ b, (Arith.verify (fun x => pure (H x)) k.rho k.A k.t f : Coin.P Bool) = pure b ∧
      distH H (Circuit.verify k.rho k.A k.t f) = PMF.pure (b && decide (hints f.h ≤ 55)) := ⟨_, rfl, rfl⟩
  rw [PrH_eq, probH, e2] at h
  rw [e1]
  cases b <;> by_cases n : hints f.h ≤ 55 <;> simp_all
end
theorem strays (L : Type) [Field L] [Algebra Fq L] [Fintype L] : Strays L := fun p H Ex => by
  have og (o : Async.Out ℕ (V L)) : (on o).origin = o.sid.origin := Output.origin_of_out rfl
  have none (u c keys) : ¬ Astray p u c .init keys := by rintro (⟨_, ⟨_, -, _, h, -⟩, -⟩ | ⟨_, ⟨_, h, -⟩, -⟩) <;> cases h
  refine ⟨fun f => ⟨fun strong t => ?_, fun t => ?_⟩, fun u c σ q o keys hk => ?_, fun σ o f h => ⟨fun u o' h' e k k' ne => ?_, fun no u => ?_⟩⟩
  · rintro (⟨_, h, -⟩ | w | w)
    · cases h
    · cases strong <;> obtain ⟨_, h, -⟩ := w <;> cases h
    · exact none _ _ _ w
  · exact fun w => w.elim (fun ⟨_, h, _⟩ => nomatch h) (none _ _ _)
  · have same (g) : (keys (along g (withClient σ q o))).map (·.1) = (keys (along g σ)).map (·.1) := by
      have us : used (withClient σ q o) = used σ := by simp [used, withClient]
      have hd : Hashed.held c (withClient σ q o) = Hashed.held c σ := by
        funext s i Hd v
        simp [Hashed.held, withClient, List.find?_append, Proc.joinedAt]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp only [Game.Setup.keysIn, Hashed.keysIn, used_along, held_along, us, hd, List.map_filterMap] <;>
        congr 1 <;> funext ⟨s, st, pub⟩ <;> cases st <;> rfl
    simp only [Stray, same]
    constructor
    · rintro ⟨s, ⟨o', ho, x, hx, hm⟩, hk, no⟩
      simp only [withClient, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact .inl ⟨s, ⟨o', ho, x, hx, hm⟩, hk, no⟩
      · simp only [List.mem_singleton, Fact.holds.injEq] at hm
        subst hm
        obtain ⟨a, b, d⟩ := read_on p u s o' ho
        exact .inr ⟨b ▸ hk, a ▸ d ▸ no⟩
    · rintro (⟨s, ⟨o', ho, x, hx, hm⟩, hk, no⟩ | ⟨hk, no⟩)
      · exact ⟨s, ⟨o', ho, x, List.mem_append_left _ hx, hm⟩, hk, no⟩
      · exact ⟨on o, ⟨o, rfl, _, List.mem_append_right _ (List.mem_singleton_self _), List.mem_singleton_self _⟩, hk, (og o).symm ▸ no⟩
  · have two (keys) : Stray p u σ keys := by
      by_contra n
      have one (o) (h : σ.Had (.holds o)) (k : o.body.key.isSome) : let K := (keys (along o.sid.origin σ)).map (·.1)
          K ≠ [] ∧ ∀ y ∈ K, y = p.keyAt u (on o) := by
        have := fun w => n ⟨on o, ⟨o, rfl, h⟩, k, w⟩
        rw [og] at this
        exact ⟨fun e => this (.inl e), fun y hy => by_contra fun d => this (.inr ⟨y, hy, d⟩)⟩
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (one o h k).1
      exact ne (((one o h k).2 y hy).symm.trans ((one o' h' k').2 y (e ▸ hy)))
    exact ⟨fun _ t e => .inr (.inr (.inl (e ▸ two _))), fun t e => .inr (.inl (e ▸ two _))⟩
  · exact ⟨fun _ t _ => .inr (.inr (.inr ⟨o, h, not_moved p rfl no⟩)), fun t _ => .inr (.inr ⟨o, h, not_moved p rfl no⟩)⟩
theorem approvals (L : Type) [Field L] [Algebra Fq L] [Fintype L] : Approvals L := fun p H Ex σ f => by
  have plain (u c) : p.keysIn u c (erased σ) = p.keysIn u c σ := by
    simp only [Game.Setup.keysIn, used_erased]
    congr 1; funext ⟨s, st, pub⟩
    cases st <;> try rfl
    simp only [erased, List.flatMap_map, List.filterMap_map]
    congr 3; funext x; congr 1; funext y; cases y <;> first | rfl | (rename_i t; cases t <;> rfl)
  have hashed (u c) : Hashed.keysIn p u c (erased σ) = Hashed.keysIn p u c σ := by
    simp only [Hashed.keysIn, used_erased, held_erased]
    congr 1; funext ⟨s, st, pub⟩
    cases st <;> try rfl
    simp only [erased, List.flatMap_map, List.filterMap_map]
    congr 3; funext x; congr 1; funext y; cases y <;> first | rfl | (rename_i t; cases t <;> rfl)
  refine ⟨fun strong t => ⟨?_, ?_⟩, fun t => ⟨by simp only [unheld, hashed], or_congr ⟨?_, ?_⟩ (astray_erased p _ _ σ _ (by simp))⟩⟩
  · rintro (⟨y, hy, a, b, -⟩ | w | w)
    · exact .inl ⟨y, plain .. ▸ hy, a, b⟩
    · cases strong
      · obtain ⟨y, hy, a, b, -⟩ := w
        exact .inl ⟨y, plain .. ▸ hy, a, b⟩
      · obtain ⟨y, hy, a, -⟩ := w
        exact .inl ⟨y, plain .. ▸ hy, valid_of a⟩
    · exact .inr ((astray_erased p _ _ σ _ (by simp)).1 w)
  · rintro (⟨y, hy, v⟩ | w)
    · exact .inl ⟨y, (plain ..).symm ▸ hy, v.1, v.2, not_backed p _ _ σ _ _⟩
    · exact .inr (.inr ((astray_erased p _ _ σ _ (by simp)).2 w))
  · exact fun ⟨y, hy, a, b, _⟩ => ⟨y, hashed .. ▸ hy, a, b⟩
  · exact fun ⟨y, hy, v⟩ => ⟨y, (hashed ..).symm ▸ hy, v.1, v.2, .inr (not_backed p _ _ σ _ _)⟩
theorem claims (L : Type) [Field L] [Algebra Fq L] [Fintype L] : Delivered L :=
  ⟨recordsDeliver, linksDeliver, letI := Fintype.ofFinite K48; Hashed.Witness.each_key ⟨digests_signs, hashed_signs⟩, idle L, strays L, approvals L⟩
end Gyre.Async.Links.Witness
