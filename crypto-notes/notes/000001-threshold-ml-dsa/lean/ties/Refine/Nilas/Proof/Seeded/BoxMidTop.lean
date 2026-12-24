import Refine.Nilas.Proof.Seeded.BoxMidRel
/-! # Each step keeps the relation, so the first step's late world is at most the second step's early world -/
noncomputable section
namespace Refine.Nilas.Seeded.Mid
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tableHost tabled)
open scoped ENNReal
variable {weak : Bool} {K : ℕ} {d : Desk} {l : Shown K} {e : Desk2 K} {T : Tab (VL K)} {U : Tab (VR K)}

theorem at_ret {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (a : α) (T : Tab V) (G) : avg (lazyT ν (.ret a) T) G = G (a, T) :=
  avg_pure ..
theorem upd_ne {Z : Type} {V : Z → Type} {T : Tab V} {c z : Z} {v : Option (V c)} (h : z ≠ c) : update T c v z = T z := update_of_ne h ..
theorem upd_self {Z : Type} {V : Z → Type} {T : Tab V} {c : Z} {v : Option (V c)} : update T c v c = v := update_self ..
/-- One step on both sides. -/
def Step (weak : Bool) (x : Ask) (d : Desk) (l : Shown K) (T : Tab (VL K)) (e : Desk2 K) (U : Tab (VR K)) : Prop :=
  ∀ (F : x.Reply × (Desk × Shown K) × Tab (VL K) → ℝ≥0∞) (F' : x.Reply × (Desk2 K × Unit) × Tab (VR K) → ℝ≥0∞),
    (∀ r d l T e U, Tied d l T e U → F (r, (d, l), T) ≤ F' (r, (e, ()), U)) →
    avg (lazyT (lawL K) (leftHost weak K x (d, l)) T) (fun r => F (r.1.1, r.1.2, r.2)) ≤
      avg (lazyT (lawR K) (rightHost weak K x (e, ())) U) fun r => F' (r.1.1, r.1.2, r.2)

theorem step_ask (m : Tied d l T e U) (b : Bool) (z : Bytes) : Step weak (.ask (b, z)) d l T e U := fun F F' u => by
  by_cases hz : Long (if b then 64 else place weak false) z
  swap
  · have n : ¬ (b = true ∧ Long 64 z) := fun c => hz (by rw [c.1]; exact c.2)
    rw [left_spot fun c => hz (by rw [if_neg c.1]; exact c.2), right_spot hz]
    refine read_both (V := VL K) (V' := VR K) (.inl (.inl (b, z))) (.inl (.spot (b, z))) (fun y => y)
      ((m.short b z n).trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun v T' U' o o' h h' => ?_
    rw [at_ret, at_ret]
    refine u _ _ _ _ _ _ (m.read o o' nofun nofun nofun nofun (by rintro _ _ (c | c) <;> cases c) ?_ ?_
      (by rintro _ _ (c | c) <;> cases c) (by rintro _ (c | c) <;> cases c))
    · rintro _ _ _ (c | c) <;> cases c <;> exact h'.trans h.symm
    · rintro _ k (c | c) <;> cases c; exact absurd ⟨rfl, k⟩ n
  cases b
  swap
  · rw [left_spot fun c => c.1 rfl, right_nonceAsk hz]
    refine read_both (V := VL K) (V' := VR K) (.inl (.inl (true, z))) (.inr (.base (split 64 z).1 (some (split 64 z).2))) (fun y => y)
      ((m.long z hz).trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun v T' U' o o' h h' => ?_
    rw [at_ret, at_ret]
    exact u _ _ _ _ _ _ (m.readLong hz o o' (h'.trans h.symm))
  rw [left_long hz, right_long hz, ← m.names]
  generalize split (place weak false) z = c
  generalize f : List.find? _ l = q
  rcases q with _ | p
  · refine read_both (V := VL K) (V' := VR K) (.inr (.base c.1 c.2)) (.inl (.base1 c.1 c.2)) (fun y => y)
      ((m.base ..).trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun v T' U' o o' h h' => ?_
    rw [at_ret, at_ret]
    refine u _ _ _ _ _ _ (m.read o o' nofun nofun nofun nofun (by rintro _ _ (c | c) <;> cases c)
      (by rintro _ _ _ (c | c) <;> cases c) (by rintro _ _ (c | c) <;> cases c) ?_ (by rintro _ (c | c) <;> cases c))
    rintro _ _ (c | c) <;> cases c <;> exact h'.trans h.symm
  have hp := List.mem_of_find?_eq_some f
  have same := runAt_places m.places p.1.val c.2
  dsimp only
  rcases h2 : e.desk.runAt p.1.val c.2 with _ | ⟨ℓ, body⟩ <;> rcases h1 : d.runAt p.1.val c.2 with _ | ⟨ℓ', D⟩ <;>
    rw [h1, h2] at same
  · refine read_both (V := VL K) (V' := VR K) (.inr (.own p.1 c.2)) (.inl (.own1 p.1.val c.2)) (fun y => y)
      ((m.own _ _ h1).trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun v T' U' o o' h h' => ?_
    rw [at_ret, at_ret]
    refine u _ _ _ _ _ _ (m.read o o' nofun nofun (fun _ _ c => by cases c; exact m.seen p hp) (fun _ _ c => by cases c; exact h1) ?_
      (by rintro _ _ _ (c | c) <;> cases c) (by rintro _ _ (c | c) <;> cases c) (by rintro _ _ (c | c) <;> cases c)
      (by rintro _ (c | c) <;> cases c))
    rintro j x (c | c)
    · obtain ⟨c1, rfl⟩ := Cell2.own1.inj (Sum.inl.inj c)
      obtain rfl : j = p.1 := Fin.ext c1
      exact h'.trans h.symm
    · cases c; exact h'.trans h.symm
  · cases same
  · cases same
  · obtain rfl : ℓ' = ℓ := Option.some.inj same
    have g1 := runAt_some h1
    have g2 := runAt_some h2
    have lt := (List.getElem?_eq_some_iff.1 g1).1
    obtain ⟨n, -, en⟩ := m.hedge ⟨ℓ', lt.trans_le m.bound⟩ lt
    have e1 : d.bytes ℓ' = D := by rw [Desk.bytes, g1]; rfl
    have e2 : e.desk.bytes ℓ' = body := by rw [Desk.bytes, g2]; rfl
    have e3 := nameOf_eq (g := fun j => hedgeOf (d.bytes j)) (fun x hx => (m.hedges x hx).2) (m.known p hp ℓ' ⟨_, g1, rfl⟩)
    dsimp only at en e3 ⊢
    rw [lazyT_ask_some _ (m.held _ _ _ _ h1), at_ret, at_ret, e3, en, hedgeOf_patch, ← e2, ← en, e1]
    exact u _ _ _ _ _ _ m

theorem share_iff (m : Tied d l T e U) (h : ℕ) (r : Bytes) : d.Share weak K h r ↔ e.desk.Share weak K h r := by
  rw [Desk.Share, Desk.Share, places_length m.places, m.shown, places_new m.places]
theorem nonce_iff (m : Tied d l T e U) (ℓ : ℕ) (r : Bytes) : d.Nonce ℓ r ↔ e.desk.Nonce ℓ r := by
  rw [Desk.Nonce, Desk.Nonce, m.nonces, m.shown, places_at m.places ℓ (· ∉ e.desk.shown)]
theorem under_iff (m : Tied d l T e U) (h ℓ : ℕ) : d.Under h ℓ ↔ e.desk.Under h ℓ := places_at m.places ℓ (· = h)

theorem step_nonce (m : Tied d l T e U) (ℓ : ℕ) (r : Bytes) : Step weak (.nonce ℓ r) d l T e U := fun F F' u => by
  by_cases v : d.Nonce ℓ r
  swap
  · unfold leftHost rightHost Law.nest
    rw [host1, host2, if_neg v, if_neg fun c => v ((nonce_iff m ..).2 c)]
    show avg (lazyT _ (.ret (0, d, l)) T) _ ≤ avg (lazyT _ (.ret (0, e, ())) U) _
    rw [at_ret, at_ret]; exact u _ _ _ _ _ _ m
  have lt : ℓ < d.shares.length := by obtain ⟨⟨x, hx, -⟩, -⟩ := v; exact (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨n, hn, en⟩ := m.hedge ⟨ℓ, lt.trans_le m.bound⟩ lt
  dsimp only at en
  have hz := long_put 64 n r v.2.1
  have key := m.long _ hz
  rw [left_nonce v, right_nonce ((nonce_iff m ..).1 v) (lt.trans_le m.bound), lazyT_ask_some _ hn, en, hedgeOf_patch]
  have rd := fun T' U' => m.readLong (T' := T') (U' := U') hz
  rw [split_put 64 n r v.2.1] at key rd
  refine read_both (V := VL K) (V' := VR K) (.inl (.inl (true, put 64 n r))) (.inr (.base n (some r))) (fun y => y)
      (key.trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun D T' U' o o' h h' => ?_
  rw [at_ret, at_ret]
  have m' := rd T' U' o o' (h'.trans h.symm)
  exact u _ _ _ _ _ _ { m' with nonces := congrArg (_ :: ·) m'.nonces }

theorem step_show (m : Tied d l T e U) (h : ℕ) : Step weak (.show h) d l T e U := fun F F' u => by
  by_cases v : h < K
  swap
  · unfold leftHost rightHost Law.nest
    rw [host1, host2, dif_neg v, dif_neg v]
    show avg (lazyT _ (.ret (0, d, l)) T) _ ≤ avg (lazyT _ (.ret (0, e, ())) U) _
    rw [at_ret, at_ret]; exact u _ _ _ _ _ _ m
  rw [left_show v, right_show v]
  refine read_both (V := VL K) (V' := VR K) (.inr (.name ⟨h, v⟩)) (.inl (.name1 h)) (fun y => y)
      ((m.first ⟨h, v⟩).trans (Option.map_id' ..).symm) (PMF.map_id _).symm fun n T' U' o o' a a' => ?_
  have m' : Tied d l T' e U' := by
    refine m.read o o' nofun nofun nofun nofun (by rintro _ _ (c | c) <;> cases c) (by rintro _ _ _ (c | c) <;> cases c)
      (by rintro _ _ (c | c) <;> cases c) (by rintro _ _ (c | c) <;> cases c) ?_
    rintro j (c | c)
    · obtain rfl : j = ⟨h, v⟩ := Fin.ext (Cell2.name1.inj (Sum.inl.inj c))
      exact a'.trans a.symm
    · cases c; exact a'.trans a.symm
  have mem : ∀ ℓ, ℓ ∈ (List.range e.desk.shares.length).filter (e.desk.Under h ·) ↔ d.Under h ℓ := fun ℓ => by
    rw [List.mem_filter, decide_eq_true_eq, List.mem_range, ← under_iff m]
    exact and_iff_right_of_imp fun c => places_length m.places ▸ under_lt c
  rw [showAll_run (g := fun j => hedgeOf (d.bytes j)) _ _ _ fun ℓ hℓ => by
    have lt := under_lt ((mem ℓ).1 hℓ)
    obtain ⟨k, hk, ek⟩ := m'.hedge ⟨ℓ, lt.trans_le m.bound⟩ lt
    exact ⟨_, hk.trans (by rw [show d.bytes ℓ = _ from ek, hedgeOf_patch])⟩]
  generalize hH : e.hedges ++ _ = H
  have all : ∀ x ∈ H, x.1 < d.shares.length ∧ x.2 = hedgeOf (d.bytes x.1) := by
    subst hH
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact m.hedges x hx
    · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hx; exact ⟨under_lt ((mem ℓ).1 hℓ), rfl⟩
  have new : ∀ ℓ, d.Under h ℓ → ℓ ∈ H.map (·.1) := fun ℓ c => by
    subst hH; exact List.mem_map.2 ⟨(ℓ, _), List.mem_append_right _ (List.mem_map.2 ⟨ℓ, (mem ℓ).2 c, rfl⟩), rfl⟩
  have old : ∀ ℓ ∈ e.hedges.map (·.1), ℓ ∈ H.map (·.1) := fun ℓ c => by
    subst hH; rw [List.map_append]; exact List.mem_append_left _ c
  have reply : (fun ℓ => if e.desk.Under h ℓ then nameOf H ℓ else 0) = fun ℓ => if d.Under h ℓ then hedgeOf (d.bytes ℓ) else 0 := by
    funext ℓ
    by_cases c : d.Under h ℓ
    · rw [if_pos c, if_pos ((under_iff m ..).1 c), nameOf_eq (g := fun j => hedgeOf (d.bytes j)) (fun x hx => (all x hx).2) (new ℓ c)]
    · rw [if_neg c, if_neg fun c' => c ((under_iff m ..).2 c')]
  have pick : ∀ p ∈ (if (⟨h, v⟩ : Fin K) ∈ l.map (·.1) then l else l ++ [(⟨h, v⟩, n)]), p ∈ l ∨ p.1.val = h := fun p hp => by
    split at hp
    · exact .inl hp
    · exact (List.mem_append.1 hp).imp_right fun c => by rw [List.mem_singleton.1 c]
  rw [reply, at_ret]
  refine le_of_le_of_eq (u _ _ _ _ ⟨{ e.desk with shown := h :: e.desk.shown }, _, H⟩ _ { m' with
    shown := congrArg (h :: ·) m.shown
    names := rfl
    seen := fun p hp => (pick p hp).elim (fun c => List.mem_cons_of_mem _ (m.seen p c)) fun c => c ▸ List.mem_cons_self
    hedges := all
    known := fun p hp ℓ c => (pick p hp).elim (fun c' => old ℓ (m.known p c' ℓ c)) fun c' => new ℓ (c' ▸ c)
    fresh := fun j x c => m'.fresh j x fun c' => c (List.mem_cons_of_mem _ c') }) ?_
  rw [← m.names]; exact (at_ret (lawR K) (_, _, ()) U' fun r => F' (r.1.1, r.1.2, r.2)).symm

theorem Tied.share (m : Tied d l T e U) {h : ℕ} {r : Bytes} (v : d.Share weak K h r) (w : e.desk.shares.length < K) (body : Fresh)
    (n : Dig) {T' : Tab (VL K)} {U' : Tab (VR K)} (o : Off T T' (.inr (.own ⟨h, v.2.1⟩ r)))
    (val : T' (.inr (.own ⟨h, v.2.1⟩ r)) = some (patch body n)) (hn : U' (.inr (.name ⟨_, w⟩)) = some n)
    (far : ∀ c, c ≠ .inr (.base n none) → c ≠ .inr (.name ⟨_, w⟩) → c ≠ .inl (.body h r) → U' c = U c) :
    Tied { d with shares := d.shares ++ [(h, r, patch body n)] } l T'
      { e with desk := { e.desk with shares := e.desk.shares ++ [(h, r, body)] } } U' := by
  have len := places_length m.places
  have nil : d.runAt h r = none := runAt_none.2 v.2.2.2.2
  have left : ∀ {j x}, Desk.runAt { d with shares := d.shares ++ [(h, r, patch body n)] } j x = none →
      d.runAt j x = none ∧ ¬ (h = j ∧ r = x) := fun c => by
    rw [runAt_add, Option.or_eq_none_iff] at c
    exact ⟨c.1, fun k => by simpa [k] using c.2⟩
  refine ⟨by simp only [Mid.places, List.map_append]; exact congrArg (· ++ [(h, r)]) m.places, m.nonces, m.shown, m.names,
    by simpa using v.1, m.seen, fun x hx => ?_, fun p hp ℓ c => ?_, fun ℓ c => ?_, fun ℓ c => ?_, fun j x c => ?_,
    fun j x c => (far _ (by nofun) (by nofun) (by nofun)).trans (m.fresh j x c), fun j x ℓ D c => ?_, fun j x c => ?_,
    fun b z c => (far _ (by nofun) (by nofun) (by nofun)).trans ((m.short b z c).trans (o _ (by nofun)).symm),
    fun z c => (far _ (by nofun) (by nofun) (by nofun)).trans ((m.long z c).trans (o _ (by nofun)).symm),
    fun k x => (far _ (by nofun) (by nofun) (by nofun)).trans ((m.base k x).trans (o _ (by nofun)).symm),
    fun j => (far _ (by nofun) (by nofun) (by nofun)).trans ((m.first j).trans (o _ (by nofun)).symm)⟩
  · obtain ⟨c1, c2⟩ := m.hedges x hx
    exact ⟨by simp; omega, by rw [bytes_add d _ c1]; exact c2⟩
  · obtain ⟨x, hx, ex⟩ := c
    by_cases lt : ℓ < d.shares.length
    · exact m.known p hp ℓ ⟨x, (List.getElem?_append_left lt).symm.trans hx, ex⟩
    · rcases List.mem_append.1 (List.mem_of_getElem? hx) with c | c
      · have := (List.getElem?_eq_some_iff.1 hx).1
        have e' : ℓ = d.shares.length := by simp at this; omega
        subst e'
        obtain rfl : (h, r, patch body n) = x := by simpa using hx
        exact absurd (ex ▸ m.seen p hp :) v.2.2.2.1
      · obtain rfl := List.mem_singleton.1 c
        exact absurd (ex ▸ m.seen p hp :) v.2.2.2.1
  · by_cases lt : ℓ.val < d.shares.length
    · obtain ⟨k, hk, ek⟩ := m.hedge ℓ lt
      refine ⟨k, (far (.inr (.name ℓ)) nofun (fun c => ?_) nofun).trans hk, by rw [bytes_add d _ lt, bytes_add e.desk _ (len ▸ lt)]; exact ek⟩
      cases c; exact absurd lt (by simp [len])
    · obtain rfl : ℓ = ⟨_, w⟩ := Fin.ext (by simp at c ⊢; omega)
      refine ⟨n, hn, ?_⟩
      dsimp only
      rw [bytes_new e.desk, ← len, bytes_new d]
  · refine (far (.inr (.name ℓ)) nofun (fun k => ?_) nofun).trans (m.unread ℓ (by simp at c; omega))
    cases k; simp [len] at c
  · refine (far (.inl (.body j x)) nofun nofun fun k => ?_).trans (m.body j x (left c).1)
    cases k; exact (left c).2 ⟨rfl, rfl⟩
  · rw [runAt_add] at c
    by_cases k : h = j.val ∧ r = x
    · obtain ⟨rfl, rfl⟩ := k
      rw [nil, if_pos ⟨rfl, rfl⟩] at c
      cases c; exact val
    · rw [if_neg k, Option.or_none] at c
      exact (o (.inr (.own j x)) fun k' => by cases k'; exact k ⟨rfl, rfl⟩).trans (m.held j x ℓ D c)
  · exact (far _ (by nofun) (by nofun) (by nofun)).trans ((m.own j x (left c).1).trans
      (o (.inr (.own j x)) fun k' => by cases k'; exact (left c).2 ⟨rfl, rfl⟩).symm)

theorem step_share (m : Tied d l T e U) (h : ℕ) (r : Bytes) : Step weak (.share h r) d l T e U := fun F F' u => by
  by_cases v : d.Share weak K h r
  swap
  · unfold leftHost rightHost Law.nest
    rw [host1, host2, dif_neg v, if_neg fun c => v ((share_iff m ..).2 c)]
    show avg (lazyT _ (.ret (0, d, l)) T) _ ≤ avg (lazyT _ (.ret (0, e, ())) U) _
    rw [at_ret, at_ret]; exact u _ _ _ _ _ _ m
  have w := (share_iff m ..).1 v
  have nil : d.runAt h r = none := runAt_none.2 v.2.2.2.2
  rw [left_share v, right_share w, lazyT_ask_none _ ((m.own ⟨h, v.2.1⟩ r nil).symm.trans (m.fresh h r v.2.2.2.1)),
    lazyT_ask_none _ (m.body h r nil), show lawL K (.inr (.own ⟨h, v.2.1⟩ r)) = _ from patch_law.symm, PMF.bind_bind, avg_bind, avg_bind]
  refine avg_le_avg fun body _ => ?_
  refine le_of_le_of_eq ?_ (congrArg (avg · _) (lazyT_ask_none _ (by
    exact (upd_ne (by nofun)).trans (m.unread ⟨_, w.1⟩ (places_length m.places).le))).symm)
  rw [PMF.bind_map, avg_bind, avg_bind]
  refine avg_le_avg fun n _ => read_right _ fun _ U' o => ?_
  rw [comp, lazyT_draw, lazyT_draw, avg_bind, avg_bind]
  refine avg_le_avg fun k _ => ?_
  rw [at_ret, at_ret, patch_patch]
  exact u _ _ _ _ _ _ (m.share v w.1 body n (fun _ c => upd_ne c) upd_self
    ((o (.inr (.name ⟨_, w.1⟩)) nofun).trans upd_self)
    fun c c1 c2 c3 => (o c c1).trans ((upd_ne c2).trans (upd_ne c3)))
end Refine.Nilas.Seeded.Mid

namespace Refine.Nilas.Seeded
open Common Common.Hop Mid
theorem midLe : MidLe := fun weak K B => by
  rw [left_eq, right_eq]
  refine chance_le _ _ (fun (s : (Desk × Shown K) × Tab (VL K)) (t : (Desk2 K × Unit) × Tab (VR K)) => Tied s.1.1 s.1.2 s.2 t.1.1 t.2) (fun F F' u => ?_) (fun x s t F F' m u => ?_)
    (fun a s t _ => le_rfl) B
  · show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]
    exact u _ _ _ ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, nofun, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      nofun, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · simp only [Game.law, leftGame, rightGame, Game.on, raise_lower]
    refine (Hop.avg_map ..).trans_le (le_of_le_of_eq ?_ (Hop.avg_map ..).symm)
    have : Step weak x s.1.1 s.1.2 s.2 t.1.1 t.2 := by
      rcases x with ⟨b, z⟩ | ⟨h, r⟩ | ⟨ℓ, r⟩ | h
      exacts [step_ask m b z, step_share m h r, step_nonce m ℓ r, step_show m h]
    exact this F F' fun r d l T e U m => u r ((d, l), T) ((e, ()), U) m
end Refine.Nilas.Seeded
