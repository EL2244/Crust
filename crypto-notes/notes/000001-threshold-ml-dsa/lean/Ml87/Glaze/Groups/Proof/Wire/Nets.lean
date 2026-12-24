import Ml87.Glaze.Groups.Proof.Wire.NetsHost
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.Nets` for keys on small groups.
/-! # A move on real messages through the compiler -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor Account Secrets Results Moves Next)
open Moulin.Engine.Redraw (runAfter after_eq runAfter_same)
open MoulinUnaided.EngineWire (Suite prim hear emit wire)
open MoulinUnaided.EngineWire.Join (calls_mapM)
open Glaze.Game.OnWire (limits)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {r : ℕ} {s : Crs (setup Γ C)} {D D' : Channel Γ C} {w w' : World (setup Γ C)} {n : ℕ → Option ℕ} {c : ℕ}
  {a : Lane (setup Γ C)}

theorem Sound.still {q} (h : Sound r s D w) : Sound r s D { w with fours := q } := ⟨h.orderly.still, h.timed, h.noted.nonces, h.noted.begun, h.noted.listed⟩
theorem Sound.shift {q c} (h : Sound r s D w) : Shift r s c w { w with fours := q } := .same h.orderly.still h.timed rfl
attribute [local irreducible] Moulin.Engine.cen Moulin.Engine.cell Moulin.Engine.Run.parts Moulin.Engine.Scene.values in
theorem past_still {q κ} : World.past (rules r) s { w with fours := q } a κ = w.past (rules r) s a κ := rfl
theorem narrow (ok : Γ.OnLines) (P : Finset (Party Γ.ρ)) : #P ≤ 256 := by
  have : ∀ ρ ∈ keys, ρ.N ≤ 256 := by decide
  exact (card_le_univ P).trans ((Fintype.card_fin _).trans_le (this _ ok.1))
/-- A run that waits at List, Toss or Link. -/
theorem Sound.frozen (h : Sound r s D w) (ha : w.runs[c]? = some a) (hw : a.wait ≠ none) (hp : past a.dg ∈ Set.Icc 0 2) :
    a.dg.2 ≠ [] ∧ a.wait.bind (·.1) = none ∧ D.listed c = [] ∧ ∃ σ, Stands (rules r) s σ a := by
  have ne : a.dg.2 ≠ [] := fun q => by have := (long_of_past hp.1).1; rw [q] at this; cases this
  obtain y | ⟨σ, y⟩ := h.orderly.stage a (List.mem_of_getElem? ha)
  · have := (long_of_past hp.1).1; have := y.short; omega
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  obtain rfl := (y.waits hw hp.1 hp.2).1
  exact ⟨ne, by rw [hw]; rfl, h.noted.listed c a k ha ne hw, σ, y⟩
/-- A reply that the channel code refuses, or that meets a run that does not wait. -/
theorem did_idle {q x held tags} (h : Sound r s D w) (no : ∀ a, w.runs[c]? = some a → x.aux a.party = [] → a.wait ≠ none → past a.dg ∉ Set.Icc 0 2) :
    Did (Φ := Φ) r s (.reply c x held tags) none D w D { w with fours := q } :=
  ⟨h.shift, rfl, rfl, fun a ha => ⟨a, ha, fun _ => .inl rfl, fun q => absurd rfl q, fun u v p => absurd p (no a ha u v)⟩⟩
theorem Noted.set {b} (h : Noted D w) (ha : w.runs[c]? = some a) (hr : w'.runs = w.runs.set c b) (party : b.party = a.party) (hn : D'.nonces = D.nonces) (begun : D.nonces c ≠ none)
    (hl : ∀ c' ≠ c, D'.listed c' = D.listed c') (here : ∀ k, b.wait = some (none, k) → D'.listed c = []) : Noted D' w' := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨fun c' ns q => ?_, fun c' a' q ne => ?_, fun c' a' k q ne hw => ?_⟩ <;> rw [hr] at * <;> by_cases e : c = c'
  · subst e; obtain ⟨⟨_, u, v⟩, t⟩ := h.nonces c ns (hn ▸ q); cases ha.symm.trans u
    exact ⟨⟨b, List.getElem?_set_self lt, party ▸ v⟩, by rwa [List.length_set]⟩
  · rw [List.getElem?_set_ne e, List.length_set]; exact h.nonces c' ns (hn ▸ q)
  · rw [hn, ← e]; exact begun
  · rw [hn]; exact h.begun c' a' ((List.getElem?_set_ne e).symm.trans q) ne
  · subst e; rw [List.getElem?_set_self lt] at q; cases q; exact here k hw
  · rw [hl c' (Ne.symm e)]; exact h.listed c' a' k ((List.getElem?_set_ne e).symm.trans q) ne hw
theorem Counts.set {b v} (h : Counts n w) (ha : w.runs[c]? = some a) (hr : w'.runs = w.runs.set c b)
    (here : b.wait ≠ none → (past b.dg < 5 → v = none) ∧ (past b.dg = 5 → v = some 1)) : Counts (update n c v) w' := fun c' a' q hw => by
  rw [hr] at q
  by_cases e : c = c'
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at q; cases q; rw [update_self]; exact here hw
  · rw [update_of_ne (Ne.symm e)]; exact h c' a' ((List.getElem?_set_ne e).symm.trans q) hw
theorem no_new {b} (hr : w'.runs = w.runs.set c b) (c' : ℕ) (b') (q : w'.runs[c']? = some b') (u : w.runs[c']? = none) : b'.dg.2 = [] := by
  have := (List.getElem?_eq_some_iff.1 q).1
  rw [hr, List.length_set] at this
  exact absurd (List.getElem?_eq_none_iff.1 u) (not_le.2 this)

variable {S : Crs (Names Γ C)} {π : Trapdoor (Names Γ C)} {f f' : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ)} {V : Pools Γ → Pools Γ → Prop} {l l' : Pools Γ}
variable (r S V D w) in
/-- What `Nets` says of two results. -/
def Goal (x : Act Φ) (a b : (x.Reply × Channel Γ C) × Held Φ) : Prop := a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.1 ∧ Did r (shown S) x a.1.1 D w a.1.2 a.2.2.1 ∧
  Sound r (shown S) a.1.2 a.2.2.1 ∧ Counts a.2.1.1 a.2.2.1 ∧ V a.2.2.2.2 b.2.2.2.2 ∧ (x.Passes a.1.1 → x.Passed true a.1.1 w)
theorem Calm.goal {x : Act Φ} {y : x.Reply} {u u' : Held Φ} (h : Calm n w' l l' u u') (hV : V l l') (did : ∀ q, Did r (shown S) x y D w D' { w' with fours := q }) (sound : Sound r (shown S) D' w')
    (cn : Counts n w') (np : ¬ x.Passes y) : Goal r D w S V x ((y, D'), u) ((y, D'), u') := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, q, e₇⟩ := h
  exact ⟨rfl, e₁, e₂, e₃, e₇ ▸ did q, e₇ ▸ sound.still, e₆ ▸ e₇ ▸ cn, e₄ ▸ e₅ ▸ hV, fun p => absurd p np⟩
theorem calm_start {tb T} : Calm (Φ := Φ) n w l l' ((n, tb), w, T, l) ((n, tb), w, T, l') := ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
variable {tb : MoulinUnaided.EngineWire.Tables Φ} {T : Moulin.Engine.Tossed (setup Γ C)} (h : Sound r (shown S) D w) (cn : Counts n w) (hV : V l l')
include h cn hV
theorem nets_start {j t} (ht : t.to = none) : Tied (Goal r D w S V (.start j t)) (lawWith (host r S π f) (wire limits (shown S).W (.start j t) D) ((n, tb), w, T, l))
    (lawWith (host r S π f') (wire limits (shown S).W (.start j t) D) ((n, tb), w, T, l')) := by
  have idle {n'} (cn : Counts n' w) : Goal (Φ := Φ) r D w S V (.start j t) ((false, D), (n', tb), w, T, l) ((false, D), (n', tb), w, T, l') :=
    calm_start.goal hV (fun _ => ⟨h.shift, rfl, rfl⟩) h cn id
  simp only [wire, lawWith_seq]
  erw [law_look, law_look]
  simp only [PMF.pure_bind]
  cases D.matrices limits (shown S).W t with
  | none => exact .pure (idle cn)
  | some W =>
    dsimp only
    split
    swap; · exact .pure (idle cn)
    simp only [lawWith_seq]
    erw [law_start, law_start]
    simp only [host_start, PMF.bind_map]
    refine .draw _ fun y hy => ?_
    have hm := moves_acted hy
    have far (v) : Counts (update n w.runs.length v) w := fun c a q hw => by rw [update_of_ne (List.getElem?_eq_some_iff.1 q).1.ne]; exact cn c a q hw
    simp only [acted] at hy
    split at hy
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .pure (idle (far _))
    next hs =>
    obtain ⟨x, -, h1⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    have hj : j ∈ t.old := by simpa [Moulin.Engine.Task.new, ht] using (mem_sdiff.1 hs.2.1).1
    have hz := next_upTo hz
    rw [show Moulin.Engine.Mode.steps _ _ _ _ j t x = (Moulin.Engine.scene (rules r) _ t).party j x by unfold Moulin.Engine.Mode.steps; rw [plain_mode, if_pos hj, ite_self]] at hz
    obtain ⟨tm, alive⟩ := timed_start (μ := mode r S π (bare _)) ht hz
    obtain ⟨e₁, e₂, -⟩ := runAfter_same (μ := mode r S π (bare _)) (.fresh j t x) z
    obtain ⟨m, seen⟩ := Option.ne_none_iff_exists'.1 ((seen_alive (μ := mode r S π (bare _)) (w := w.push (.fresh j t x)) (c := w.runs.length) (a := .fresh j t x) (z := z) rfl).2 (.inl alive))
    generalize hb : runAfter (mode r S π (bare _)) (.fresh j t x) z = b at tm alive e₁ e₂
    have hr : ((w.push (.fresh j t x)).after (mode r S π (bare _)) w.runs.length (.fresh j t x) z).2.runs = w.runs ++ [b] := by
      rw [after_eq, hb]; simp [World.push]
    dsimp only at hm ⊢
    generalize (w.push (.fresh j t x)).after (mode r S π (bare _)) w.runs.length (.fresh j t x) z = v at hm seen hr ⊢
    have look {c b'} (q : v.2.runs[c]? = some b') : w.runs[c]? = some b' ∨ c = w.runs.length ∧ b' = b := by
      rw [hr] at q
      by_cases lt : c < w.runs.length
      · exact .inl (by rwa [List.getElem?_append_left lt] at q)
      · rw [List.getElem?_append_right (not_lt.1 lt)] at q
        obtain ⟨u, q⟩ := List.getElem?_eq_some_iff.1 q
        exact .inr ⟨by simp at u; omega, by simpa using q.symm⟩
    have tms : ∀ a ∈ v.2.runs, Timed a := fun a q => (List.mem_append.1 (hr ▸ q)).elim (h.timed a) fun q => List.mem_singleton.1 q ▸ tm
    have sh : Shift r (shown S) none w v.2 := shift_of_moves (plain_mode r S π) (s' := (MoulinUnaided.EngineWire.naming limits _).str S t) rfl h.orderly hm (fun _ _ e => by cases e; exact ht) nofun tms fun c b' q u =>
      (look q).elim (fun q => by rw [u] at q; cases q) fun q => by rw [q.2, e₂]; rfl
    have kept : b.kept = none := by_contra fun q => by have := tm.kept q; rw [e₂] at this; simp only [past, Moulin.Engine.Run.fresh, List.length_nil] at this; omega
    simp only [comp, seen, Option.map_some]
    refine .pure ⟨rfl, rfl, rfl, rfl, ⟨sh, rfl, b, hr, e₁, e₂, kept⟩, ⟨sh.orderly, tms, fun c ns q => ?_, fun c a q ne => ?_, fun c a k q ne hw => ?_⟩, fun c a q hw => ?_, hV, False.elim⟩
    · obtain ⟨⟨a, u, p⟩, t⟩ := h.noted.nonces c ns q
      exact ⟨⟨a, by rw [hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1, u], p⟩, fun j k e => by rw [hr, List.length_append]; exact (t j k e).trans (Nat.lt_succ_self _)⟩
    · exact (look q).elim (h.noted.begun c a · ne) fun u => absurd (by rw [u.2, e₂]; rfl) ne
    · exact (look q).elim (h.noted.listed c a k · ne hw) fun u => absurd (by rw [u.2, e₂]; rfl) ne
    · obtain q | ⟨rfl, rfl⟩ := look q
      · exact far _ c a q hw
      · dsimp only; rw [update_self, if_pos hj, e₂]
        exact ⟨fun _ => rfl, fun p => by simp only [past, Moulin.Engine.Run.fresh, List.length_nil] at p; omega⟩
theorem nets_begin {ns} : Tied (Goal r D w S V (.begin c ns)) (lawWith (host r S π f) (wire limits (shown S).W (.begin c ns) D) ((n, tb), w, T, l))
    (lawWith (host r S π f') (wire limits (shown S).W (.begin c ns) D) ((n, tb), w, T, l')) := by
  have idle : Goal (Φ := Φ) r D w S V (.begin c ns) ((none, D), (n, tb), w, T, l) ((none, D), (n, tb), w, T, l') := calm_start.goal hV (fun _ => ⟨h.shift, rfl, rfl⟩) h cn id
  simp only [wire, lawWith_seq]
  erw [law_look, law_look]
  simp only [PMF.pure_bind, List.getElem?_map, List.length_map]
  rcases ha : w.runs[c]? with _ | a
  · exact .pure idle
  simp only [Option.map_some]
  split
  swap; · exact .pure idle
  next ok =>
  rw [lawWith_seq, lawWith_seq]
  refine (host_calm r S π f f' (Prog.Calls.map (calls_mapM (fun e => ?_) _)) calm_start).bind fun x _ x' _ t => ?_
  · exact .ite (calm_prim _).map trivial
  rw [← t.1]
  refine .pure (t.2.goal hV (fun _ => ⟨h.shift, rfl, rfl⟩) ⟨h.orderly, h.timed, fun c' ns' q => ?_, fun c' a' q ne => ?_, fun c' a' k q ne hw => ?_⟩ cn id) <;> by_cases e : c' = c
  · subst e; dsimp only at q; rw [update_self] at q; cases q; exact ⟨⟨a, ha, ok.2.1⟩, ok.2.2⟩
  · exact h.noted.nonces c' ns' ((update_of_ne e ..).symm.trans q)
  · subst e; dsimp only; rw [update_self]; nofun
  · dsimp only; rw [update_of_ne e]; exact h.noted.begun c' a' q ne
  · subst e; exact absurd ok.1 (h.noted.begun _ a' q ne)
  · exact (update_of_ne e ..).trans (h.noted.listed c' a' k q ne hw)
theorem nets_pass {tags} (gate : ∀ a κ out, Gate w c a → a.kept = some κ → κ.out = some out →
      Tied V (f (w.past (rules r) (shown S) a κ) (a.hid (rules r) (shown S) κ) out l) (f' (w.past (rules r) (shown S) a κ) (a.hid (rules r) (shown S) κ) out l')) :
    Tied (Goal r D w S V (.pass c tags)) (lawWith (host r S π f) (((Act.pass c tags).on (F := boxed _) ()).serve (wire limits (shown S).W) D) ((n, tb), w, T, l))
      (lawWith (host r S π f') (((Act.pass c tags).on (F := boxed _) ()).serve (wire limits (shown S).W) D) ((n, tb), w, T, l')) := by
  have idle {u u' : Held Φ} (t : Calm n w l l' u u') : Goal r D w S V (.pass c tags) ((none, D), u) ((none, D), u') := t.goal hV (fun _ => ⟨h.shift, rfl, rfl⟩) h cn nofun
  simp only [Act.on, serve_map, serve_call, lawWith_map]
  refine .map ?_
  simp only [wire, lawWith_seq]
  erw [law_look, law_look]
  simp only [PMF.pure_bind, List.getElem?_map]
  rcases ha : w.runs[c]? with _ | a
  · exact .pure (idle calm_start)
  simp only [Option.map_some]
  split
  swap; · exact .pure (idle calm_start)
  rw [lawWith_seq, lawWith_seq]
  refine (host_calm r S π f f' (calm_tested ..) calm_start).bind fun x _ x' _ t => ?_
  rw [← t.1]
  split
  swap; · exact .pure (idle t.2)
  obtain ⟨_, z, _, T', _⟩ := x; obtain ⟨_, _, _, _, _⟩ := x'
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, e, q, rfl⟩ := t
  simp only [lawWith_map]
  erw [law_pass, law_pass]
  simp only [host_pass]
  refine .map (.map ((moving_pass r S π f f' (w := { w with fours := q }) hV fun a κ out g hk ho => by rw [past_still]; exact gate a κ out ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2⟩ hk ho).mono fun y _ y' _ t => ?_))
  obtain ⟨t₁, t₂, t₃, t₄, hm, hr, g⟩ := t
  have o := h.orderly.still.moves (show (rules r).Ok from fits Γ C) (plain_mode r S π) hm nofun
  refine ⟨by rw [t₁], rfl, t₂, t₃, ⟨.same o h.timed hr, hr, rfl⟩, ⟨o, hr ▸ h.timed, hr ▸ h.noted.nonces, hr ▸ h.noted.begun, hr ▸ h.noted.listed⟩, ?_, t₄, fun p => ?_⟩
  · exact fun c a u => e ▸ cn c a (hr ▸ u)
  · obtain ⟨b, g⟩ := g (by simpa [Act.Passes] using p)
    exact ⟨p, b, g.1, Option.isSome_iff_ne_none.1 g.2.2.1, iff_of_true (fun j hj => let ⟨b', u₁, u₂, u₃, u₄, _⟩ := h.orderly.gate (w := w) g hj; ⟨b', u₁, u₂, u₃, u₄⟩) rfl⟩
theorem nets_reply (ok : Γ.OnLines) {x held tags} : Tied (Goal r D w S V (.reply c x held tags)) (lawWith (host r S π f) (wire limits (shown S).W (.reply c x held 0 tags) D) ((n, tb), w, T, l))
    (lawWith (host r S π f') (wire limits (shown S).W (.reply c x held 0 tags) D) ((n, tb), w, T, l')) := by
  have idle {n'} {u u' : Held Φ} (t : Calm n' w l l' u u') (cn : Counts n' w) (no : ∀ a, w.runs[c]? = some a → x.aux a.party = [] → a.wait ≠ none → past a.dg ∉ Set.Icc 0 2) :
      Goal r D w S V (.reply c x held tags) ((none, D), u) ((none, D), u') := t.goal hV (fun _ => did_idle h no) h cn id
  simp only [wire, lawWith_seq]
  erw [law_look, law_look]
  simp only [PMF.pure_bind, List.getElem?_map]
  rcases ha : w.runs[c]? with _ | a
  · exact .pure (idle calm_start cn fun _ q => by rw [ha] at q; cases q)
  have one {P : Lane (setup Γ C) → Prop} (p : P a) (a') (q : w.runs[c]? = some a') : P a' := Option.some.inj (ha.symm.trans q) ▸ p
  have mem := List.mem_of_getElem? ha
  simp only [Option.map_some]
  rcases hn : D.nonces c with _ | ns
  · exact .pure (idle calm_start cn (one fun _ hw p => h.noted.begun c a ha (h.frozen ha hw p).1 hn))
  have old := (mem_sdiff.1 (h.orderly.member mem)).1
  have batch := h.orderly.batch a mem
  have enter {i : Decidable (a.dg.2 = [])} : Φ.fill a.dg.1 (MoulinUnaided.EngineWire.bare { x with nonces := @ite _ _ i ns x.nonces }) = entering ns a x := by
    rw [show @ite _ _ i ns x.nonces = (entering ns a x).nonces by unfold entering; congr]
    revert batch; unfold MoulinUnaided.EngineWire.Suite.fill Moulin.Engine.Task.to; cases a.dg.1.kind <;> first | exact fun _ => rfl | nofun
  have whole {i j y} : @ite _ (a.party ∈ a.dg.1.old) j (Φ.fill a.dg.1 (MoulinUnaided.EngineWire.bare { x with nonces := @ite _ (a.dg.2 = []) i ns x.nonces })) y = entering ns a x := (if_pos old).trans enter
  dsimp only
  erw [whole]
  simp only [batch, Option.elim_none, ite_self]
  split
  swap
  · next no => exact .pure (idle calm_start cn (one fun u hw p => no ⟨u.trans (h.frozen ha hw p).2.2.1.symm, narrow ok _⟩))
  rw [lawWith_seq, lawWith_seq]
  refine (host_calm r S π f f' (calm_hear ..) calm_start).bind fun y hy y' _ t => ?_
  obtain ⟨o, ⟨n', tb'⟩, _, T', _⟩ := y; obtain ⟨_, _, _, _, _⟩ := y'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, en, q, rfl⟩ := t
  obtain rfl : n = n' := en.symm
  rcases o with _ | ⟨v, off⟩
  · refine .pure (idle ⟨rfl, rfl, rfl, rfl, rfl, rfl, q, rfl⟩ cn (one fun _ hw p => ?_))
    rw [(h.frozen ha hw p).2.1] at hy
    cases mem_lawWith_pure.1 hy
  clear hy
  simp only [lawWith_seq]
  erw [law_step, law_step]
  simp only [host_step, PMF.bind_map]
  rcases hw : a.wait with _ | ⟨e, k⟩
  · rw [moving_idle r S π f (w := { w with fours := q }) _ _ _ _ _ (one (P := fun a => a.wait = none) hw), moving_idle r S π f' (w := { w with fours := q }) _ _ _ _ _ (one (P := fun a => a.wait = none) hw), PMF.pure_bind, PMF.pure_bind]
    simp only [comp, stepped, ha, Option.elim_some, Option.map_none]
    refine .pure (idle ⟨rfl, rfl, rfl, rfl, rfl, rfl, q, rfl⟩ (fun c' a' u p => ?_) (one fun _ p => absurd hw p))
    have ne : c' ≠ c := by rintro rfl; exact p (one (P := fun a => a.wait = none) hw a' u)
    dsimp only
    rw [update_of_ne ne]; exact cn c' a' u p
  have tm := h.timed a mem
  have kept : a.kept = none := by_contra fun u => by simpa [hw] using h.orderly.sane.kept a mem (Option.isSome_iff_ne_none.2 u)
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  rw [moving_reply r S π f (w := { w with fours := q }) _ _ _ _ _ ha hw (tm.echo hw).2.1, moving_reply r S π f' (w := { w with fours := q }) _ _ _ _ _ ha hw (tm.echo hw).2.1,
    PMF.bind_map, PMF.bind_map]
  refine .draw _ fun y hy => ?_
  have shift {w'} (hm : Moves (rules r) (shown S) (mode r S π (bare _)) (.reply c (entering ns a x) held off) { w with fours := q } w') {b} (hr : w'.runs = w.runs.set c b) (tb : Timed b) :
      Shift r (shown S) (some c) w w' :=
    let u := shift_of_moves (plain_mode r S π) rfl h.orderly.still hm nofun (fun _ e => congrArg some e) (hr ▸ timed_set h.timed tb) (no_new hr); ⟨u.1, u.2, u.3, u.4⟩
  by_cases admits : World.Admits { w with fours := q } c a e (entering ns a x)
  swap
  · rw [if_neg admits] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have sh := shift (.refuse ha (by rw [hw]; rfl)) rfl tm.drop
    simp only [comp, stepped, World.drop, List.getElem?_set_self lt, Option.elim_some, Option.map_none]
    refine .pure ⟨rfl, rfl, rfl, rfl, ⟨sh, List.length_set, rfl, one ⟨_, List.getElem?_set_self lt, fun _ => .inr fun u => u.elim (· rfl) (· kept), fun u => absurd rfl u, fun _ u p => ?_⟩⟩,
      ⟨sh.orderly, sh.timed, h.noted.set ha rfl rfl rfl (by rw [hn]; nofun) (fun _ _ => rfl) nofun⟩, cn.set ha rfl (absurd rfl ·), hV, False.elim⟩
    obtain ⟨ne, ee, -⟩ := h.frozen ha u p
    rw [hw] at ee
    exact absurd ⟨fun u => absurd u ne, by rw [show e = none from ee]; nofun⟩ admits
  rw [if_pos admits] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have hz := next_upTo hz
  have tk := took_heard (μ := mode r S π (bare _)) h.orderly.sane mem hw { w with fours := q } (entering ns a x) off
  have hm := Moves.reply (ρ := rules r) (s := shown S) (μ := mode r S π (bare _)) (w := { w with fours := q }) (held := held) (off := off) ha hw admits
    (by rw [if_neg (tm.echo hw).2.1]; exact ⟨rfl, rfl⟩) hz
  have tb := tm.reply (μ := mode r S π (bare _)) hw tk hz
  have alive := seen_alive (μ := mode r S π (bare _)) (w := { w with fours := q }) (c := c) (z := z) tk.kept
  obtain ⟨e₁, e₂, -⟩ := runAfter_same (μ := mode r S π (bare _)) (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z
  have fed (u : a.wait ≠ none) (p : past a.dg ∈ Set.Icc 0 2) (h1 : past a.dg ≤ 1) : ∃ m g, z = .inr (m, g) ∧
      (past a.dg = 1 → ∀ σ, Stands (rules r) (shown S) σ a → m.body.vals = (linking a.dg x.body.vals).map (portion a.dg.1 a.party σ)) := by
    obtain ⟨σ, st⟩ := (h.frozen ha u p).2.2.2
    obtain ⟨m, g, q₁, -⟩ := st.next hw p.1 h1 (World.got (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) held off 0)
    refine ⟨m, g, by rw [q₁] at hz; cases hz; rfl, fun p1 σ st => ?_⟩
    obtain ⟨_, _, q₂, v, -⟩ := st.next hw p.1 h1 (World.got (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) held off 0)
    cases q₁.symm.trans q₂
    exact v p1
  have body {m} (u : (World.after (mode r S π (bare _)) { w with fours := q } c (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z).1 = some m) {m' g}
      (v : z = .inr (m', g)) : m.1 = m'.body := by subst v; cases u; rfl
  have waits {m' g} (v : z = .inr (m', g)) : (runAfter (mode r S π (bare _)) (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z).wait ≠ none := by subst v; nofun
  have hr := congrArg World.runs (after_eq (μ := mode r S π (bare _)) { w with fours := q } c (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z)
  generalize runAfter (mode r S π (bare _)) (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z = b at tb alive e₁ e₂ waits hr
  generalize World.after (mode r S π (bare _)) { w with fours := q } c (World.heard (mode r S π (bare _)) { w with fours := q } a e (entering ns a x) off) z = v at hm alive body hr ⊢
  have dg : b.dg = (a.dg.1, entering ns a x :: a.dg.2) := e₂
  have sh := shift hm hr tb
  have hb : v.2.runs[c]? = some b := hr ▸ List.getElem?_set_self lt
  have len : v.2.runs.length = w.runs.length := hr ▸ List.length_set
  have plain (p : past a.dg ∈ Set.Icc 0 2) : b.dg = (a.dg.1, { x with handle := 0 } :: a.dg.2) := by rw [dg, entering, if_neg (h.frozen ha (by rw [hw]; nofun) p).1]
  have step : past b.dg = past a.dg + 1 := dg ▸ past_cons
  have count := cn c a ha (by rw [hw]; nofun)
  have next (u : b.wait ≠ none) : n c ≠ some 0 ∧ (past b.dg < 5 → (if b.wait.bind (·.1) = some .three then some 1 else (n c).map (· - 1)) = none) ∧
      (past b.dg = 5 → (if b.wait.bind (·.1) = some .three then some 1 else (n c).map (· - 1)) = some 1) := by
    obtain ⟨⟨e', k'⟩, u⟩ := Option.ne_none_iff_exists'.1 u
    obtain ⟨le, -, -, three⟩ := tb.echo u
    rw [u]
    refine ⟨fun z => ?_, fun p => by rw [if_neg fun z => by have := three.1 z; omega, count.1 (by omega)]; rfl, fun p => if_pos (three.2 p)⟩
    rcases (show past a.dg ≤ 5 by omega).eq_or_lt with p | p
    · rw [count.2 p] at z; cases z
    · rw [count.1 p] at z; cases z
  have cn' := cn.set ha hr fun u => (next u).2
  simp only [comp, stepped, hb, Option.elim_some]
  rcases seen : v.1 with _ | m
  · have dead : ¬ Alive b := fun u => alive.2 u seen
    refine .pure ⟨rfl, rfl, rfl, rfl, ⟨sh, len, rfl, one ⟨b, hb, fun _ => .inr dead, fun u => absurd rfl u, fun _ u p => ⟨plain p, fun h1 => ?_, fun h1 => ?_⟩⟩⟩,
      ⟨sh.orderly, sh.timed, h.noted.set ha hr e₁ rfl (by rw [hn]; nofun) (fun _ _ => rfl) fun k u => absurd (.inl (by rw [u]; nofun)) dead⟩, cn', hV, False.elim⟩
    · obtain ⟨_, _, z, -⟩ := fed u p h1; exact waits z
    · obtain ⟨_, _, z, -⟩ := fed u p h1.le; exact absurd (.inl (waits z)) dead
  simp only [Option.map_some, lawWith_seq]
  refine (host_calm r S π f f' (calm_emit ..).1 (w := v.2) calm_start).bind fun y hy y' _ t => ?_
  rw [← t.1]
  obtain ⟨m₁, m₂⟩ := Common.lawWith_leaves (calm_emit ..).2 _ y hy
  refine .pure (t.2.goal hV (fun _ => ⟨⟨sh.orderly.still, sh.timed, sh.old, sh.new⟩, len, rfl, one ⟨b, hb, nofun, fun _ => ⟨by rw [hw]; nofun, alive.1 (by rw [seen]; nofun), ns, hn, dg⟩,
    fun _ u p => ⟨plain p, fun h1 => ?_, fun h1 σ st => ?_⟩⟩⟩) ⟨sh.orderly, sh.timed, h.noted.set ha hr e₁ rfl (by rw [hn]; nofun) (fun _ e => update_of_ne e ..) fun k u => ?_⟩ cn' id)
  · obtain ⟨_, _, z, -⟩ := fed u p h1; exact waits z
  · obtain ⟨_, _, z, v⟩ := fed u p h1.le
    exact congrArg some ((congrArg (·.vals) (m₁.trans (body seen z))).trans (v h1 σ st))
  · refine (update_self ..).trans (m₂ ?_)
    rw [if_neg (next (by rw [u]; nofun)).1, u]; rfl
omit h cn hV in
/-- **A move through the compiler** does what `Did` says, and only a pass at the gate reads the late session. -/
theorem nets (ok : Γ.OnLines) (r : ℕ) : Nets r Φ := by
  rintro S π f f' V x ⟨⟨D, n, tb⟩, T, w⟩ l l' s hx h cn hV gate
  rw [netting_eq, netting_eq]
  refine .map (Tied.mono (r := Goal r D w S V x) ?_ fun a _ b _ t => ⟨by rw [t.1], by rw [t.1, t.2.1, t.2.2.1, t.2.2.2.1], t.2.2.2.2⟩)
  have calm (y : MoulinUnaided.EngineWire.Prim Φ) {g : y.Ans → x.Reply} (did : ∀ o q, Did r (shown S) x (g o) D w D { w with fours := q }) (np : ∀ o, ¬ x.Passes (g o)) : Tied (Goal r D w S V x)
      (lawWith (host r S π f) ((fun o => (g o, D)) <$> prim y) ((n, tb), w, T, l)) (lawWith (host r S π f') ((fun o => (g o, D)) <$> prim y) ((n, tb), w, T, l')) := by
    rw [lawWith_map, lawWith_map]
    exact .map ((host_calm r S π f f' (calm_prim y) calm_start).mono fun a _ b _ t => t.1 ▸ t.2.goal hV (did _) h cn (np _))
  cases x with
  | start j t => simp only [Act.on, serve_call]; exact nets_start h cn hV hx
  | begin c ns => simp only [Act.on, serve_call]; exact nets_begin h cn hV
  | reply c x held tags => simp only [Act.on, serve_call]; exact nets_reply h cn hV ok
  | pass c tags => exact nets_pass h cn hV (gate c tags rfl)
  | G y => simp only [Act.on, serve_call]; exact calm (.toss (.G y)) (g := id) (fun _ _ => ⟨h.shift, rfl, rfl⟩) fun _ => id
  | key k i j y => simp only [Act.on, serve_call]; exact calm (.key k i j y) (g := id) (fun _ _ => ⟨h.shift, rfl, rfl⟩) fun _ => id

end Glaze.Game.Joined.OnEngine.Wire
