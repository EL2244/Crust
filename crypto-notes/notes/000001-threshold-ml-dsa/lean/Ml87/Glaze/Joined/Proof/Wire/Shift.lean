import Ml87.Glaze.Joined.Proof.Wire.Script
import Ml87.Glaze.Joined.Proof.Engine.RealTop
import Ml87.Glaze.Joined.Proof.Wire.Below
-- A copy of `Glaze.Joined.Proof.Wire.Shift` at the constants of ML-DSA-87.
/-! # A step that moves one run at most, whatever carries its messages -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
open Moulin.Engine (Mode World Crs Moves Outputs)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w w' : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {c : ℕ} {a b : Lane (setup Γ C)} {p : Late Γ}

variable (r s) in
/-- From `w` to `w'` no run but `c` moves, it takes one reply at most, and new runs have taken none. -/
structure Shift (c : Option ℕ) (w w' : World (setup Γ C)) : Prop where
  orderly : Orderly (rules r) s w'
  timed : ∀ a ∈ w'.runs, Timed a
  old : ∀ (c' : ℕ) a, w.runs[c']? = some a → ∃ b, w'.runs[c']? = some b ∧ a.Later b ∧ (∀ σ, Stands (rules r) s σ a → Stands (rules r) s σ b) ∧ (c ≠ some c' → b = a) ∧ past b.dg ≤ past a.dg + 1
  new : ∀ (c' : ℕ) b, w'.runs[c']? = some b → w.runs[c']? = none → b.dg.2 = []
theorem Shift.same {c} (o : Orderly (rules r) s w') (t : ∀ a ∈ w.runs, Timed a) (e : w'.runs = w.runs) : Shift r s c w w' :=
  ⟨o, e ▸ t, fun _ a h => ⟨a, e ▸ h, .refl a, fun _ q => q, fun _ => rfl, by omega⟩, fun _ _ h q => by rw [e, q] at h; cases h⟩
theorem Sat.shift {c' y n u} (h : Sat r s p y a n u) (la : a.Later b) (st : ∀ σ, Stands (rules r) s σ a → Stands (rules r) s σ b) (hw : n.1 < 3 → b = a) (_ : c' = c) : Sat r s p y b n u := by
  obtain ⟨σ, q, e⟩ := h.shares
  obtain ⟨e₁, e₂, e₃, e₄⟩ := kept_later (r := r) (s := s) la h.listed σ
  exact ⟨la.seat.trans h.party, ⟨σ, st σ q, e.trans e₁.symm⟩, h.truth.trans e₂.symm, h.listed.trans e₃, h.count, fun q => hw q ▸ h.waits q, h.heard.trans e₄, h.links⟩
theorem Seated.shift {c} (h : Seated r s z fed w l tab) (m : Shift r s c w w') (ht : ∀ c' ∈ c, ∀ a, w.runs[c']? = some a → past a.dg ∉ Set.Icc 0 2 ∨ a.wait = none) :
    Seated r s z fed w' l tab := by
  have stay {c' : ℕ} {a} (ha : w.runs[c']? = some a) (p : past a.dg ∈ Set.Icc 0 2) {b} (hb : w'.runs[c']? = some b) : b = a := by
    obtain ⟨_, hb', la, -, same, -⟩ := m.old c' a ha
    cases hb.symm.trans hb'
    by_cases e : c = some c'
    · exact la.done ((ht c' e a ha).resolve_left (not_not.2 p))
    · exact same e
  refine ⟨m.orderly, fun c' q => ⟨?_, (h.ready c' q).2⟩, fun y c' q => ?_, h.once, h.free, fun c' b hb q => ?_, h.idle, h.pools⟩
  · obtain ⟨a, ha, u⟩ := (h.ready c' q).1
    obtain ⟨b, hb, -⟩ := m.old c' a ha
    exact ⟨a, stay ha (by rw [u.1]; simp) hb ▸ hb, u⟩
  · obtain ⟨p, a, e, ha, tk, u⟩ := h.seat y c' q
    obtain ⟨b, hb, la, st, -⟩ := m.old c' a ha
    exact ⟨p, b, e, hb, la.task ▸ tk, u.shift la st (fun n => stay ha (by rw [(u.waits n).1]; exact ⟨by omega, by omega⟩) hb) (rfl (a := c'))⟩
  · rcases ha : w.runs[c']? with _ | a
    · have := m.new c' b hb ha; unfold past at q; rw [this] at q; simp at q; omega
    obtain ⟨_, hb', -, -, -, le⟩ := m.old c' a ha
    cases hb.symm.trans hb'
    by_cases p : past a.dg ∈ Set.Icc 0 2
    · exact h.held c' a ha (stay ha p hb ▸ q)
    · exact h.held c' a ha (by simp only [Set.mem_Icc] at p; omega)
def isOpen : Run Γ → Bool | .open .. => true | _ => false
/-- A member's call reaches its run. -/
theorem Seated.reached (h : Seated r s z fed w l tab) {y x} {x' : Moulin.Engine.Common (setup Γ C)} {vals : Option (List Moulin.Fp)} (q : z.seat y = some c) (e : l y.1 = some p)
    (hx : (spoken p y.1 y.2)[(fed y).1]? = some x) (m : Shift r s (some c) w w') (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b) (hv : x'.body.vals = said x) (dg : b.dg = (a.dg.1, x' :: a.dg.2))
    (alive : past a.dg ≤ 1 → b.wait ≠ none) (msg : past a.dg = 1 → ∀ σ, Stands (rules r) s σ a → vals = some ((linking a.dg (said x)).map (portion a.dg.1 a.party σ))) :
    Seated r s z (update fed y ((fed y).1 + 1, if isOpen x then vals.map (linksIn · p.order.quartets) else (fed y).2)) w' l tab := by
  obtain ⟨_, _, e', ha', tk, sat⟩ := h.seat y c q
  cases e.symm.trans e'; cases ha.symm.trans ha'
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have shape := (h.tidy e).spoken y.1 y.2
  have n3 : (fed y).1 < 3 := by rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at lt <;> simp at lt <;> omega
  obtain ⟨pa, hw⟩ := sat.waits n3
  obtain ⟨σ, st, eσ⟩ := sat.shares
  have other {c' a'} (n : c' ≠ c) (ha' : w.runs[c']? = some a') : w'.runs[c']? = some a' := let ⟨_, q, _, _, same, _⟩ := m.old c' a' ha'; same (by simpa using n.symm) ▸ q
  refine ⟨m.orderly, fun c' q' => ⟨?_, (h.ready c' q').2⟩, fun y' c' q' => ?_, h.once, fun y' q' => ?_, fun c' b' hb' q' => ?_, h.idle, h.pools⟩
  · obtain ⟨⟨a', ha', v⟩, un⟩ := h.ready c' q'
    exact ⟨a', other (fun n => un y (n ▸ q)) ha', v⟩
  · by_cases n : y' = y
    swap
    · obtain ⟨p', a', e', ha', v⟩ := h.seat y' c' q'
      exact ⟨p', a', e', other (fun m => n (h.once _ _ _ (m ▸ q') q)) ha', by rwa [update_of_ne n]⟩
    subst n; cases q.symm.trans q'
    obtain ⟨_, hb', la, keep, -⟩ := m.old c a ha
    cases hb.symm.trans hb'
    obtain ⟨e₁, e₂, e₃, -⟩ := kept_later (r := r) (s := s) la sat.listed σ
    have len : ((spoken p y'.1 y'.2).take (fed y').1).length = (later a.dg).length := by
      have := length_later sat.listed; rw [List.length_take, min_eq_left sat.count]; omega
    refine ⟨p, b, e, hb, la.task ▸ tk, ?_⟩
    rw [update_self]
    refine ⟨la.seat.trans sat.party, ⟨σ, keep σ st, eσ.trans e₁.symm⟩, sat.truth.trans e₂.symm, sat.listed.trans e₃, lt, fun m => ⟨?_, alive ?_⟩, ?_, ?_⟩
    · rw [dg, past_cons, pa]; rfl
    · dsimp only at m; omega
    · rw [dg, later_cons sat.listed, List.take_add_one, hx, List.map_append, sat.heard.eq_of_length (by rw [List.length_map, len]), hv]; rfl
    · have ord : p.order = order a.dg.1 := by obtain ⟨_, q₁, -, q₂, -⟩ := h.pools _ _ tk; cases e.symm.trans q₁; exact q₂
      have lk := sat.links
      rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨v, o, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at hx <;> rcases n : (fed y').1 with _ | _ | _ | _ <;> rw [n] at hx lk pa <;> cases hx <;>
        first
        | exact lk
        | (simp only [isOpen, msg pa σ st, Option.map_some, linksOf, o, eσ, holding, portion_eq, ord, le_refl, if_true]
           exact congrArg some (links_in (wanted a.dg) ..))
  · have n : y' ≠ y := by rintro rfl; rw [q] at q'; cases q'
    rw [update_of_ne n]; exact h.free y' q'
  · by_cases n : c' = c
    · exact ⟨y, n ▸ q⟩
    rcases ha' : w.runs[c']? with _ | a'
    · have := m.new c' b' hb' ha'; unfold past at q'; rw [this] at q'; simp at q'; omega
    · exact h.held c' a' ha' (Option.some.inj ((other n ha').symm.trans hb') ▸ q')
variable (w a) in
/-- Each honest member has ended a run on the digest of `a`. -/
def Shut : Prop := ∀ j ∈ a.dg.1.old \ C, ∃ b ∈ w.runs, b.party = j ∧ b.dg = a.dg ∧ b.kept.isSome
attribute [local irreducible] code outputs later in
theorem Seated.closed (h : Seated r s z fed w l tab) (ha : w.runs[c]? = some a) (g : Shut w a) {κ id v} (hk : κ ∈ a.kept) (out : κ.out = some ⟨code (α := Sid × Transcript Γ) (id, v), outputs a.dg⟩)
    (e : l id = some p) {j} (hj : j ∈ a.dg.1.old \ C) : z.seat (id, j) ≠ none ∧ p.vouched j = some v ∧ (fed (id, j)).1 = 3 ∧
      (tab (id, j)).1 = quartetAt ((outputs a.dg).map (portion a.dg.1 j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)))) := by
  obtain ⟨b, hb, rfl, dg, kb⟩ := g j hj
  obtain ⟨κ', kb⟩ := Option.isSome_iff_exists.1 kb
  obtain ⟨c', hb'⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨id₁, p₁, v₁, -, q₁, -, e₁, u₁, f₁, t₁, -, -, -, n₁, l₁, -⟩ := h.ended hb' kb
  have run : w.run a.dg b.party = some b := dg ▸ Moulin.Engine.Redraw.run_self h.world.sane hb fun q => by simp [later, heardIn, q] at l₁
  obtain ⟨id₂, p₂, v₂, -, -, -, -, -, -, -, -, -, o₂, n₂, l₂, -⟩ := h.ended ha hk
  have c₂ : code (id, v) = code (id₂, v₂) := congrArg Moulin.Engine.Results.told (Option.some.inj (out.symm.trans o₂))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₂)
  rw [dg] at l₁ n₁
  have c₁ : code (id₁, v₁) = code (id, v) := List.append_inj_right (Option.some.inj (l₁.symm.trans l₂)) (by rw [(flat_links _).1, (flat_links _).1, n₁, n₂])
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₁)
  cases e.symm.trans e₁
  exact ⟨by rw [q₁]; nofun, u₁, f₁, by rw [t₁, holding, dg, run, Option.bind_some, kb]; rfl⟩
theorem phase_congr {G : Moulin.Engine.Setup} {D D' : Moulin.Engine.Scene G} (e : D'.s.a = D.s.a) (x k) : D'.phase x k = D.phase x k := by
  unfold Moulin.Engine.Scene.phase; rw [e]
/-- What holds of the runs reads the string at one place. -/
theorem Orderly.congr {G : Moulin.Engine.Setup} {ρ : Moulin.Engine.Rules G} {s s' : Crs G} {w : World G} (e : s'.a = s.a) (h : Orderly ρ s w) : Orderly ρ s' w := by
  have f : freshOf ρ s' = freshOf ρ s := funext₂ fun a v => by
    unfold freshOf; rw [phase_congr (D := Moulin.Engine.scene ρ s a.dg.1) (D' := Moulin.Engine.scene ρ s' a.dg.1) e]
  exact ⟨h.sane, h.batch, fun a q => (h.stage a q).imp (fun y => ⟨y.short, y.kept, by rw [f]; exact y.wait⟩) fun ⟨σ, y⟩ => ⟨σ, y.toHolding, y.long, by rw [f]; exact y.fresh⟩, h.mute, h.final⟩

theorem serve_until {O Q σ σ' α ε : Type} {RO : O → Type} {R : Q → Type} {h : (x : Q) → σ → Prog O RO (R x × σ)} {h' : (x : Q) → σ' → Prog O RO (R x × σ')} {I : σ → σ' → Prop} {f : σ' → Prop}
    (E : (x : O) → ε → PMF (RO x × ε)) (step : ∀ x s s', I s s' → Like (fun a b => a.1 = b.1 ∧ I a.2 b.2 ∨ f b.2) (h x s) (h' x s'))
    (keep : ∀ x s u, f s → ∀ b ∈ (lawWith E (h' x s) u).support, f b.1.2) {φ : (α × σ) × ε → ℝ≥0∞} {φ' : (α × σ') × ε → ℝ≥0∞} (le : ∀ a s s' u, I s s' → φ ((a, s), u) ≤ φ' ((a, s'), u))
    (one : ∀ y, φ y ≤ 1) (won : ∀ y, f y.1.2 → 1 ≤ φ' y) (p : Prog Q R α) {s s'} (u) (hs : I s s') : mean (lawWith E (p.serve h s) u) φ ≤ mean (lawWith E (p.serve h' s') u) φ' := by
  induction p using Prog.induction_do generalizing s s' u with
  | hp a => simp only [serve_pure, mean_lawWith_pure]; exact le _ _ _ _ hs
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]; exact mean_mono _ fun b _ => ih b u hs
  | hc x k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    refine step x s s' hs ε E u _ _ fun a _ b _ t => ?_
    obtain ⟨⟨e, q⟩ | q, e'⟩ := t
    · rw [← e, ← e']; exact ih _ _ q
    · refine (mean_le_one _ one).trans ((mean_const _ 1).ge.trans (mean_mono _ fun y hy => won y ?_))
      exact lawWith_serve_inv (Inv := fun s _ => f s) keep _ q y hy
/-- Until the flag on the right is raised the machines keep a relation, under which the flag on the left is down. -/
theorem Machine.until {τ : Testing} {S : Session Γ} {Qa Qs : ℕ} (B : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) {m m' : Machine S} {f : m.σ → Prop} {f' : m'.σ → Prop} {I : m.σ → m'.σ → Prop}
    (net : ∀ x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2 ∨ f' b.2) (m.net x z) (m'.net x z'))
    (own : ∀ i x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (m.own i x z) (m'.own i x z')) (down : ∀ z z', I z z' → ¬ f z)
    (stays : ∀ z', f' z' → (∀ x, ∀ b ∈ (m'.net x z').support, f' b.2) ∧ ∀ i x, ∀ b ∈ (m'.own i x z').support, f' b.2) (x) {z z'} (h : I z z') :
    (m.flagged τ C Qa Qs B f x z).Below (m'.flagged τ C Qa Qs B f' x z') := by
  let J (z : m.σ × Board Γ) (z' : m'.σ × Board Γ) := I z.1 z'.1 ∧ z.2 = z'.2
  have link (i x) (z z') (h : J z z') : Like (fun a b => a.1 = b.1 ∧ J a.2 b.2) (m.link τ C i x z) (m'.link τ C i x z') := by
    rcases x with x | x | x
    · exact Like.map ((Like.refl _).mono fun _ _ e => ⟨e, h⟩)
    · exact .sample (.map ((own i x _ _ h.1).mono fun _ _ _ _ t => ⟨t.1, t.2, h.2⟩))
    · simp only [Machine.link, ← h.2]; exact .sample (.both _ fun _ _ => ⟨rfl, h.1, rfl⟩)
  have ideal (c x) (z z') (h : J z z') : Tied (fun a b => a.1 = b.1 ∧ J a.2 b.2 ∨ f' b.2.1) (m.ideal τ C c x z) (m'.ideal τ C c x z') := by
    rcases x with x | x | x
    · exact .map ((net x _ _ h.1).mono fun _ _ _ _ t => t.imp_left fun t => ⟨t.1, t.2, h.2⟩)
    · cases c
      · exact .pure (.inl ⟨rfl, h⟩)
      · exact .map ((own _ x _ _ h.1).mono fun _ _ _ _ t => .inl ⟨t.1, t.2, h.2⟩)
    · simp only [Machine.ideal, ← h.2]; exact .both _ fun _ _ => .inl ⟨rfl, h.1, rfl⟩
  intro ε E u
  simp only [Machine.flagged, mean_lawWith_seq]
  refine serve_until (I := fun g g' => g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ J g.2.2 g'.2.2) (f := fun g => f' g.2.2.1) E (fun y g g' t => ?_) (fun y g u q b hb => ?_) (fun a g g' u t => ?_)
    (fun _ => mean_ind_le_one ..) (fun y q => ?_) _ u ⟨rfl, rfl, h, rfl⟩
  · obtain ⟨w, st, z⟩ := g; obtain ⟨w', st', z'⟩ := g'; obtain ⟨rfl, rfl, t⟩ := t
    rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y⟩ <;> simp only [Machine.answer]
    · exact Like.map ((Like.refl _).mono fun _ _ e => .inl ⟨e, rfl, rfl, t⟩)
    · split
      · exact Like.map ((Like.serve (link i) _ t).mono fun a b u => by rw [u.1]; exact .inl ⟨rfl, rfl, rfl, u.2⟩)
      · exact .pure (.inl ⟨rfl, rfl, rfl, t⟩)
    · exact .pure (.inl ⟨rfl, rfl, rfl, t⟩)
    · split
      · exact Like.map ((Like.sample (ideal c y _ _ t)).mono fun a b u => u.imp_left fun u => by rw [u.1]; exact ⟨rfl, rfl, rfl, u.2⟩)
      · exact .pure (.inl ⟨rfl, rfl, rfl, t⟩)
  · rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y⟩ <;> simp only [Machine.answer] at hb
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hb; exact q
    · split at hb
      · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hb
        refine lawWith_serve_inv (Inv := fun (z : m'.σ × Board Γ) _ => f' z.1) (fun x z u q b hb => ?_) _ q v hv
        rcases x with x | x | x
        · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hb; exact q
        · obtain ⟨_, hy, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hb).1; rw [← e]; exact (stays _ q).2 _ _ _ hy
        · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hb).1; rw [← e]; exact q
      · rw [mem_lawWith_pure.1 hb]; exact q
    · rw [mem_lawWith_pure.1 hb]; exact q
    · split at hb
      · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hb
        have hv := (mem_lawWith_sample.1 hv).1
        rcases y with y | y | y
        · obtain ⟨_, hy, e⟩ := (PMF.mem_support_map_iff ..).1 hv; rw [← e]; exact (stays _ q).1 _ _ hy
        · cases c
          · rw [(PMF.mem_support_pure_iff ..).1 hv]; exact q
          · obtain ⟨_, hy, e⟩ := (PMF.mem_support_map_iff ..).1 hv; rw [← e]; exact (stays _ q).2 _ _ _ hy
        · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 hv; rw [← e]; exact q
      · rw [mem_lawWith_pure.1 hb]; exact q
  · simp only [mean_lawWith_map, t.1]
    exact mean_mono _ fun y _ => ind_mono fun v => .inl (v.resolve_right (down _ _ t.2.2.1))
  · rw [mean_lawWith_map]
    exact (mean_const _ 1).ge.trans (mean_mono _ fun v _ => (ind_pos (.inr q)).ge)

end Glaze.Game.Joined.OnEngine
