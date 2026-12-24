import RimeCapped.Levers.Proof.Any.Front.TabsBase
import RimeCapped.Levers.Proof.Any.Front.Sound
/-! # Any T of N: the relation under new records and new cells -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b b' k : ℕ} {t t' : St G} {ω ω' : Hidden G.ρ} {T T' U U' : Table D} {g : Dig}
  {u u' : Rec G} {σ : Secret G.ρ} {z : Spot G}

namespace Base
theorem mono (h : Base a b t ω T T') (hb : b ≤ b') : Base a b' t ω T T' := { h with size := h.size.trans (Nat.cast_le.2 hb) }
/-- Other fields change, and the records stay. -/
theorem of_eq (h : Base a b t ω T T') (e : t'.gid = t.gid ∧ t'.count = t.count ∧ t'.sessions = t.sessions ∧ t'.dead = t.dead)
    (joined : ∀ g ∈ t.gid, ∀ vw, ∀ J ∈ t'.joined vw, J.Holds g T' vw) (aims : ∀ g ∈ t.gid, ∀ vw, ∀ X ∈ t'.aims vw, X.Holds g T')
    (aimed : ∀ mu ∈ t'.aimed, ∃ msg ∈ t'.approved, ∃ v, t'.key = some v ∧ Digests T (.of a v) msg mu)
    (key : ∀ u ∈ t.sessions, 2 ≤ u.passed → t'.key = t.key := by intros; rfl) : Base a b t' ω T T' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have e5 : t'.all = t.all := by rw [St.all, e3, e4, St.all]
  have e6 (z) : Covered t' ω z ↔ Covered t ω z := by rw [Covered, e5, e1, Covered]
  exact ⟨fun z c => h.same z (mt (e6 z).2 c), fun z c => h.blank z ((e6 z).1 c), e5 ▸ e1 ▸ h.apart, h.size, h.clean, e1 ▸ e3 ▸ h.own,
    e1 ▸ e3 ▸ h.shown, e1 ▸ joined, e1 ▸ aims, e5 ▸ h.unread, aimed, e3 ▸ h.cm,
    ⟨e5 ▸ h.shape.nodup, e5 ▸ e2 ▸ h.shape.lt, e5 ▸ e2 ▸ h.shape.length, e1 ▸ e2 ▸ h.shape.gid, e4 ▸ h.shape.dead⟩, e3 ▸ h.begun,
    e3 ▸ fun u hu c => key u hu c ▸ h.keyed u hu c⟩
theorem frame (h : Base a b t ω T T') (e : t'.gid = t.gid ∧ t'.count = t.count ∧ t'.sessions = t.sessions ∧ t'.dead = t.dead)
    (e' : t'.joined = t.joined ∧ t'.aims = t.aims ∧ t'.key = t.key ∧ t'.approved = t.approved ∧ t'.aimed = t.aimed) : Base a b t' ω T T' :=
  h.of_eq e (e'.1 ▸ h.joined) (e'.2.1 ▸ h.aims) (e'.2.2.1 ▸ e'.2.2.2.1 ▸ e'.2.2.2.2 ▸ h.aimed) fun _ _ _ => e'.2.2.1
theorem agree (h : Base a b t ω T T') (e : Agree t ω ω') : Base a b t ω' T T' ∧ t.real ω = t.real ω' := by
  refine ⟨{ h with
    same := fun z c => h.same z (mt e.covered.1 c)
    blank := fun z c => h.blank z (e.covered.2 c)
    apart := fun k hk k' hk' z c c' => h.apart k hk k' hk' z ((e k hk).hides.2 c) ((e k' hk').hides.2 c')
    own := fun g hg u hu => (e u (St.mem_all hu)).own (h.begun u hu) (h.own g hg u hu)
    unread := fun u hu n j c => (e u hu).2.1 ▸ h.unread u hu n j c }, ?_⟩
  simp only [St.real, State.mk.injEq, true_and, and_true]
  exact List.map_congr_left fun u hu => by rw [(e u (St.mem_all hu)).fill (h.begun u hu)]
/-- A record gives way to a later one of the same run, beside a table U' that meets the first two clauses. -/
theorem put_of (h : Base a b t ω T T') (hu : t.sessions[k]? = some u) (e : u'.run = u.run ∧ u'.i = u.i ∧ u'.cm = u.cm) (le : u.passed ≤ u'.passed)
    (grow : Grows T' U') (same : ∀ z, ¬ Covered (t.put k u') ω z → T z = U' z) (blank : ∀ z, Covered (t.put k u') ω z → U' z = none)
    (own : ∀ g ∈ t.gid, Own a g (ω u.run) T u') (shown : ∀ g ∈ t.gid, Shown a g U' u')
    (unread : ∀ n j, u'.Pending n → T (cell (.draw (ω u.run).tk n j)) = none) (pk : 2 ≤ u'.passed → u'.pk = (a, t.key.getD 0)) :
    Base a b (t.put k u') ω T U' := by
  have m := List.mem_of_getElem? hu
  have A : ∀ v ∈ (t.put k u').all, ∃ w ∈ t.all, w.run = v.run ∧ ∀ z, Hides t.gid (ω v.run) v z → Hides t.gid (ω w.run) w z := fun v hv => by
    rcases (St.mem_put_all h.shape hu).1 hv with rfl | c
    exacts [⟨u, St.mem_all m, e.1.symm, fun z c => e.1 ▸ c.of_less e.2.1 (by omega) (by omega)⟩, ⟨v, c.1, rfl, fun _ => id⟩]
  have B : ∀ v ∈ (t.put k u').sessions, ∃ w ∈ t.sessions, w.run = v.run ∧ w.i = v.i ∧ w.cm = v.cm := fun v hv => by
    rcases (St.mem_put h.shape hu).1 hv with rfl | c
    exacts [⟨u, m, e.1.symm, e.2.1.symm, e.2.2.symm⟩, ⟨v, c.1, rfl, rfl, rfl⟩]
  refine ⟨same, blank, fun v hv w hw z c c' => ?_, h.size, h.clean, fun g hg v hv => ?_, fun g hg v hv => ?_,
    fun g hg vw J hJ => (h.joined g hg vw J hJ).grows grow, fun g hg vw X hX => (h.aims g hg vw X hX).grows grow, fun v hv n j c => ?_, h.aimed,
    fun v hv w hw c c' => ?_, h.shape.put hu e.1, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨v', p, q, r⟩ := A v hv; obtain ⟨w', p', q', r'⟩ := A w hw
    exact q.symm.trans ((h.apart v' p w' p' z (r z c) (r' z c')).trans q')
  · rcases (St.mem_put h.shape hu).1 hv with rfl | c
    exacts [e.1 ▸ own g hg, h.own g hg v c.1]
  · rcases (St.mem_put h.shape hu).1 hv with rfl | c
    exacts [shown g hg, (h.shown g hg v c.1).grows grow]
  · rcases (St.mem_put_all h.shape hu).1 hv with rfl | p
    exacts [e.1 ▸ unread n j c, h.unread v p.1 n j c]
  · obtain ⟨v', p, q, r, s⟩ := B v hv; obtain ⟨w', p', q', r', s'⟩ := B w hw
    exact q.symm.trans ((h.cm v' p w' p' (r.trans (c.trans r'.symm)) (s.trans (c'.trans s'.symm))).trans q')
  · rcases (St.mem_put h.shape hu).1 hv with rfl | c
    exacts [(h.begun u m).trans le, h.begun v c.1]
  · rcases (St.mem_put h.shape hu).1 hv with rfl | c
    exacts [pk, h.keyed v c.1]
/-- A record gives way to one that hides the same cells. -/
theorem put (h : Base a b t ω T T') (hu : t.sessions[k]? = some u) (e : u'.run = u.run ∧ u'.i = u.i ∧ u'.cm = u.cm) (le : u.passed ≤ u'.passed)
    (e2 : u.passed < 2 → u'.passed < 2) (e4 : u.passed < 4 → u'.passed < 4) (own : ∀ g ∈ t.gid, Own a g (ω u.run) T u')
    (shown : ∀ g ∈ t.gid, Shown a g T' u') (unread : ∀ n j, u'.Pending n → T (cell (.draw (ω u.run).tk n j)) = none)
    (pk : u'.pk = u.pk := by rfl) : Base a b (t.put k u') ω T T' := by
  have c (z) : Covered (t.put k u') ω z ↔ Covered t ω z := by
    rw [covered_put h.shape hu e.1, covered_self h.shape hu]
    exact or_congr_right (or_congr_left ⟨fun c => c.of_less e.2.1 (by omega) (by omega), fun c => c.of_less e.2.1.symm e2 e4⟩)
  exact h.put_of hu e le (.refl _) (fun z q => h.same z (mt (c z).2 q)) (fun z q => h.blank z ((c z).1 q)) own shown unread
    fun p => pk ▸ h.keyed u (List.mem_of_getElem? hu) (by by_contra q; have := e2 (by omega); omega)
theorem drop (h : Base a b t ω T T') (hu : t.sessions[k]? = some u) : Base a b (t.put k { u with stage := 0 }) ω T T' :=
  h.put hu ⟨rfl, rfl, rfl⟩ le_rfl id id (fun g hg => h.own g hg u (List.mem_of_getElem? hu))
    (fun g hg => let s := h.shown g hg u (List.mem_of_getElem? hu); ⟨s.1, s.2, s.3⟩) fun _ _ c => by simp [Rec.Pending] at c
/-- A record gives way to one that no longer hides the cell z₀, whose value comes to the other table. -/
theorem unhide (h : Base a b t ω T T') (hu : t.sessions[k]? = some u) (e : u'.run = u.run ∧ u'.i = u.i ∧ u'.cm = u.cm) (le : u.passed ≤ u'.passed)
    {z₀ : Spot G} {v : Val D z₀} (hv : T z₀ = some v) (h0 : Hides t.gid (ω u.run) u z₀) (h1 : ¬ Hides t.gid (ω u.run) u' z₀)
    (h2 : ∀ z, Hides t.gid (ω u.run) u z → ¬ Hides t.gid (ω u.run) u' z → z = z₀) (own : ∀ g ∈ t.gid, Own a g (ω u.run) T u')
    (shown : ∀ g ∈ t.gid, Shown a g (update T' z₀ (some v)) u') (unread : ∀ n j, u'.Pending n → T (cell (.draw (ω u.run).tk n j)) = none)
    (pk : 2 ≤ u'.passed → u'.pk = (a, t.key.getD 0)) : Base a b (t.put k u') ω T (update T' z₀ (some v)) := by
  have m := St.mem_all (List.mem_of_getElem? hu)
  refine h.put_of hu e le (.update (h.blank z₀ (.inr ⟨u, m, h0⟩)) v) (fun z c => ?_) (fun z c => ?_) own shown unread pk
  · by_cases q : z = z₀
    · subst q; rw [update_self, hv]
    rw [update_of_ne q]
    refine h.same z fun r => c ?_
    rw [covered_put h.shape hu e.1]
    exact ((covered_self h.shape hu).1 r).imp_right (Or.imp_left fun r => by_contra fun s => q (h2 z r s))
  · rw [covered_put h.shape hu e.1] at c
    rw [update_of_ne, h.blank z ((covered_self h.shape hu).2 (c.imp_right (Or.imp_left fun c => c.of_less e.2.1 (by omega) (by omega))))]
    rintro rfl
    rcases c with ⟨d, rfl⟩ | c | ⟨w, hw, c, c'⟩
    exacts [h0, h1 c, c (h.apart w hw u m _ c' h0)]
/-- The first seed is sent. -/
theorem show_low (h : Base a b t ω T T') (hg : t.gid = some g) (hu : t.sessions[k]? = some u) (e : u'.run = u.run ∧ u'.i = u.i ∧ u'.cm = u.cm)
    (p : u.passed < 2 ∧ 2 ≤ u'.passed ∧ u'.passed < 4) {v} (hv : T.low g u.i (ω u.run).sd = some v) (own : Own a g (ω u.run) T u')
    (shown : Shown a g (update T' (cell (.low g u.i (ω u.run).sd)) (some v)) u')
    (unread : ∀ n j, u'.Pending n → T (cell (.draw (ω u.run).tk n j)) = none) (pk : u'.pk = (a, t.key.getD 0)) :
    Base a b (t.put k u') ω T (update T' (cell (.low g u.i (ω u.run).sd)) (some v)) := by
  refine h.unhide hu e (by omega) hv ⟨hg, rfl, rfl, p.1⟩ (fun c => by have := c.2.2.2; omega) (fun z c c' => ?_)
    (fun _ c => by cases hg.symm.trans c; exact own) (fun _ c => by cases hg.symm.trans c; exact shown) unread fun _ => pk
  rcases z with y | z | d
  · exact c.elim
  · cases z with
    | low => obtain ⟨q, rfl, rfl, -⟩ := c; cases hg.symm.trans q; rfl
    | high => exact (c' ⟨c.1, c.2.1.trans e.2.1.symm, c.2.2.1, p.2.2⟩).elim
    | _ => exact (c' c).elim
  · exact c.elim
/-- The second seed is sent. -/
theorem show_high (h : Base a b t ω T T') (hg : t.gid = some g) (hu : t.sessions[k]? = some u) (e : u'.run = u.run ∧ u'.i = u.i ∧ u'.cm = u.cm)
    (p : 2 ≤ u.passed ∧ u.passed < 4 ∧ 4 ≤ u'.passed) {v} (hv : T.high g u.i (ω u.run).sd' = some v) (own : Own a g (ω u.run) T u')
    (shown : Shown a g (update T' (cell (.high g u.i (ω u.run).sd')) (some v)) u')
    (unread : ∀ n j, u'.Pending n → T (cell (.draw (ω u.run).tk n j)) = none) (pk : u'.pk = u.pk := by rfl) :
    Base a b (t.put k u') ω T (update T' (cell (.high g u.i (ω u.run).sd')) (some v)) := by
  refine h.unhide hu e (by omega) hv ⟨hg, rfl, rfl, p.2.1⟩ (fun c => by have := c.2.2.2; omega) (fun z c c' => ?_)
    (fun _ c => by cases hg.symm.trans c; exact own) (fun _ c => by cases hg.symm.trans c; exact shown) unread
    fun _ => pk ▸ h.keyed u (List.mem_of_getElem? hu) p.1
  rcases z with y | z | d
  · exact c.elim
  · cases z with
    | low => have := c.2.2.2; omega
    | high => obtain ⟨q, rfl, rfl, -⟩ := c; cases hg.symm.trans q; rfl
    | _ => exact (c' c).elim
  · exact c.elim
/-- New values in the table of the direct game, beside a table that meets the first two clauses. -/
theorem extend (h : Base a b t ω T T') (gr : Grows T U) (gr' : Grows T' U') (size : Tab.size U ≤ b') (clean : Clean U)
    (unread : ∀ u ∈ t.all, ∀ n j, u.Pending n → U (cell (.draw (ω u.run).tk n j)) = none) (h1 : ∀ y, ¬ Covered t ω y → U y = U' y)
    (h2 : ∀ y, Covered t ω y → U' y = none) : Base a b' t ω U U' :=
  ⟨h1, h2, h.apart, size, clean, fun g hg u hu => (h.own g hg u hu).grows gr, fun g hg u hu => (h.shown g hg u hu).grows gr',
    fun g hg vw J hJ => (h.joined g hg vw J hJ).grows gr', fun g hg vw X hX => (h.aims g hg vw X hX).grows gr', unread,
    fun mu hm => let ⟨y, p, w, q, r⟩ := h.aimed mu hm; ⟨y, p, w, q, r.grows gr⟩, h.cm, h.shape, h.begun, h.keyed⟩
theorem add (h : Base a b t ω T T') (hT : T z = none) (hu : ∀ u ∈ t.all, ∀ n j, u.Pending n → z ≠ cell (.draw (ω u.run).tk n j)) {v : Val D z}
    (hv : ¬ Hits t T z v) (gr' : Grows T' U') (h1 : ∀ y, ¬ Covered t ω y → update T z (some v) y = U' y) (h2 : ∀ y, Covered t ω y → U' y = none) :
    Base a (b + 1) t ω (update T z (some v)) U' :=
  h.extend (.update hT v) gr' ((Tab.size_update_le T z v).trans (by rw [Nat.cast_add_one]; gcongr; exact h.size))
    (h.clean.update fun m z' v' c e c' => hv ⟨m, c, .inl ⟨z', v', e, c'⟩⟩)
    (fun u m n j c => (update_of_ne (hu u m n j c).symm _ _).trans (h.unread u m n j c)) h1 h2
/-- A new value at a cell that no secret names, in both tables. -/
theorem add_open (h : Base a b t ω T T') (hz : ¬ Covered t ω z) (hT : T z = none) {v : Val D z} (hv : ¬ Hits t T z v) :
    Base a (b + 1) t ω (update T z (some v)) (update T' z (some v)) := by
  refine h.add hT (fun u m n j _ e => hz (.inr ⟨u, m, e ▸ rfl⟩)) hv (.update (h.same z hz ▸ hT) v) (fun y c => ?_) fun y c => ?_
  · by_cases e : y = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, h.same y c]
  · rw [update_of_ne fun e : y = z => hz (e ▸ c)]; exact h.blank y c
/-- A new value at a hidden cell, in the table of the direct game alone. -/
theorem add_hidden (h : Base a b t ω T T') (hz : Covered t ω z) (hT : T z = none)
    (hu : ∀ u ∈ t.all, ∀ n j, u.Pending n → z ≠ cell (.draw (ω u.run).tk n j)) {v : Val D z} (hv : ¬ Hits t T z v) :
    Base a (b + 1) t ω (update T z (some v)) T' :=
  h.add hT hu hv (.refl _) (fun y c => by rw [update_of_ne fun e : y = z => c (e ▸ hz)]; exact h.same y c) h.blank
theorem puts_hidden {n : ℕ} (h : Base a b t ω T T') {c : Fin n → Spot G} (hc : Injective c) (hz : ∀ j, Covered t ω (c j)) (hT : ∀ j, T (c j) = none)
    (hu : ∀ l, ∀ u ∈ t.all, ∀ n j, u.Pending n → c l ≠ cell (.draw (ω u.run).tk n j)) (v : ∀ j, Val D (c j)) (hv : ∀ j, mark (c j) (v j) = none) :
    Base a (b + n) t ω (puts n c v T) T' := by
  induction n generalizing b T with
  | zero => exact h
  | succ n ih =>
    rw [show b + (n + 1) = b + 1 + n by ring]
    exact ih (h.add_hidden (hz 0) (hT 0) (hu 0) (not_hits (hv 0))) (c := fun j => c j.succ) (fun _ _ e => Fin.succ_injective _ (hc e))
      (fun j => hz j.succ) (fun j => by rw [update_of_ne fun e => Fin.succ_ne_zero j (hc e)]; exact hT _) (fun j => hu j.succ) _ fun j => hv j.succ
theorem puts_open {n : ℕ} (h : Base a b t ω T T') {c : Fin n → Spot G} (hc : Injective c) (hz : ∀ j, ¬ Covered t ω (c j)) (hT : ∀ j, T (c j) = none)
    (v : ∀ j, Val D (c j)) (hv : ∀ j, mark (c j) (v j) = none) : Base a (b + n) t ω (puts n c v T) (puts n c v T') := by
  induction n generalizing b T T' with
  | zero => exact h
  | succ n ih =>
    rw [show b + (n + 1) = b + 1 + n by ring]
    exact ih (h.add_open (hz 0) (hT 0) (not_hits (hv 0))) (c := fun j => c j.succ) (fun _ _ e => Fin.succ_injective _ (hc e))
      (fun j => hz j.succ) (fun j => by rw [update_of_ne fun e => Fin.succ_ne_zero j (hc e)]; exact hT _) _ fun j => hv j.succ
/-- The draws of one use, under the token of a record that is gone. -/
theorem add_draws (h : Base a b t ω T T') (hu : u ∈ t.all) (h0 : u.stage = 0) (n : Fin 3) (hT : ∀ j, T (cell (.draw (ω u.run).tk n j)) = none)
    (w : Fin G.ρ.K → D.Coins) : Base a (b + G.ρ.K) t ω (puts G.ρ.K (fun j => cell (.draw (ω u.run).tk n j)) w T) T' := by
  refine h.puts_hidden (c := fun j => cell (.draw (ω u.run).tk n j)) (fun j j' e => by cases e; rfl) (fun j => .inr ⟨u, hu, rfl⟩) hT
    (fun l v hv n' j c e => ?_) w fun _ => rfl
  cases h.shape.eq hv hu (h.apart v hv u hu (cell (.draw (ω u.run).tk n l)) (e ▸ rfl) rfl)
  simp [Rec.Pending, h0] at c
end Base

namespace Tabs
theorem mono (h : Tabs a b t ω T T') (hb : b ≤ b') : Tabs a b' t ω T T' := ⟨h.toBase.mono hb, h.guards, h.seals⟩
theorem agree (h : Tabs a b t ω T T') (e : Agree t ω ω') : Tabs a b t ω' T T' ∧ t.real ω = t.real ω' :=
  ⟨⟨(h.toBase.agree e).1, h.guards, h.seals⟩, (h.toBase.agree e).2⟩
theorem lose (h : Tabs a b t ω T T') (hu : t.sessions[k]? = some u) : Tabs a b (t.lose k u) ω T T' :=
  ⟨(h.toBase.drop hu).frame ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g hg =>
    ⟨(h.guards g hg).opened.put h.shape hu (u' := { u with stage := 0 }) rfl (fun _ => id) rfl id ⟨rfl, rfl, rfl⟩ fun c _ => ⟨c, rfl⟩,
      (h.guards g hg).revealed.put h.shape hu (u' := { u with stage := 0 }) rfl (fun _ => id) rfl fun c => ⟨c, rfl, rfl, rfl⟩⟩,
    h.seals.frame ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
theorem of_add (h : Tabs a b t ω T T') (hp : Plain z) {v : Val D z} (hv : ¬ Hits t T z v) (k : Base a b' t ω (update T z (some v)) U') :
    Tabs a b' t ω (update T z (some v)) U' :=
  ⟨k, fun g hg => (h.guards g hg).update fun u hu m c c' => hv ⟨m, c, .inr ⟨u, St.mem_all hu, c'⟩⟩,
    h.seals.of_same fun y c => update_of_ne (fun e : y = z => c (e ▸ hp)) _ _⟩
theorem add_open (h : Tabs a b t ω T T') (hz : ¬ Covered t ω z) (hT : T z = none) {v : Val D z} (hv : ¬ Hits t T z v) :
    Tabs a (b + 1) t ω (update T z (some v)) (update T' z (some v)) :=
  h.of_add (fun d e => (hz (.inl ⟨d, e⟩)).elim) hv (h.toBase.add_open hz hT hv)
theorem add_hidden (h : Tabs a b t ω T T') (hp : Plain z) (hz : Covered t ω z) (hT : T z = none)
    (hu : ∀ u ∈ t.all, ∀ n j, u.Pending n → z ≠ cell (.draw (ω u.run).tk n j)) {v : Val D z} (hv : ¬ Hits t T z v) :
    Tabs a (b + 1) t ω (update T z (some v)) T' := h.of_add hp hv (h.toBase.add_hidden hz hT hu hv)
end Tabs
/-- Values at cells of the order or of draws leave the guards and the facts on tags and masks as they are. -/
theorem Guards.puts {n : ℕ} (h : Guards g t T) {c : Fin n → Cell G} (v : ∀ j, Val D (cell (c j)))
    (hc : ∀ j l x, c j ≠ .low g l x ∧ c j ≠ .high g l x) : Guards g t (puts n (fun j => cell (c j)) v T) :=
  ⟨h.opened.of_same fun l x => puts_other _ fun j e => (hc j l x).1 (by simpa using e.symm),
    h.revealed.of_same fun l x => puts_other _ fun j e => (hc j l x).2 (by simpa using e.symm)⟩
theorem Seals.puts {n : ℕ} (h : Seals t T) {c : Fin n → Cell G} (v : ∀ j, Val D (cell (c j))) : Seals t (puts n (fun j => cell (c j)) v T) :=
  h.of_same fun _ q => puts_other _ fun j e => q (e ▸ plain_cell _)
end RimeCapped.Levers.Any.Middle
