import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Plan
/-! # The layer over the code of h, above a host below: single calls, tables, and a party that stops -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View Draw Public Reply honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Seat Order Steps Peer)
open Graupel.Keygen.Links.Trim (Near Calm)
open Back.Gather (Low low known)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Ctx Λ} {f₀ : Draw} {e : Spare}
  {P : Stand} {U : Back.Under T N F} {Pb : Public} {α β : Type}

/-! ## Calls under the code of h -/
section
variable (n : Bool) (K : Party × Party → Key) (z : Solo) (g : Finset Party) (l : Option Tamper.Change)
theorem serve_list (i) : (solo' T N F (.list i) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    pure (z.list i, n, K, z, g, l) := serve_call ..
theorem serve_change (d) : (solo' T N F (.change d) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    (fun x => ((), if z.Ready N h then (n, K, { z with changed := true }, g,
      some (c.change z.view (fun j => coefficientElement (z.point j).1 + x j) d.keys d.handle)) else (n, K, z, g, l))) <$>
      RoundsBack.spread T N call c.desk (· ≠ h) d.shares := serve_call ..
theorem serve_reply (x) : (solo' T N F (.reply x) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    (fun y => (y.1.map (Back.Gather.shifted c.o y.2.round), n, K, y.2, g, l)) <$> onOver Λ (z.step T N h g x) := serve_call ..
end
theorem serve_lift (p : Base Λ α) (b : Lone) : (p.via (lift (toSolo T N F))).serve (lifted T N h F c) b = (·, b) <$> p := by
  rw [serve_via]
  refine Eq.trans (congrArg (Prog.serve · p b) (funext₂ fun z b => ?_)) ((serve_still call p b).trans (by rw [via_self]))
  rcases z with (z | z) | z <;> exact serve_call ..
theorem serve_step (k : Desk Λ) (i a o) (b : Lone) : (k.step T N h loads e (toSolo T N F) P i a o).serve (lifted T N h F c) b =
    (·, b) <$> k.step T N h loads e call P i a o := by rw [← step_via, serve_lift]
theorem serve_keys (k : Desk Λ) (b : Lone) : (k.keys N h e (toSolo T N F)).serve (lifted T N h F c) b = (·, b) <$> k.keys N h e call := by
  rw [← keys_via, serve_lift]
theorem serve_searched (a : Seat Λ) (b : Lone) : (searched N h a).serve (lifted T N h F c) b = (·, b) <$> searched N h a := by
  rw [← searched_via (toSolo T N F), serve_lift]
theorem serve_note (x : Note Λ) (b : Lone) : (note x).serve (lifted T N h F c) b = (·, b) <$> note x := serve_call ..
section
variable (k : Desk Λ) (i : Party) (o : Order Λ)
theorem middle_order (g l) : midOrder T N h loads c f₀ e P i o (k, g, l) = if i ∉ honest N k.fallen then pure (none, k, g, l) else
    ((k.seats i).step T N loads o).serve (guarded N h call k.fallen e P) k.vault >>= fun r => midTail T N h c f₀ e k g l i (settle N h k i o r) := rfl
theorem serving_order (whole) (b : Lone) : (serving Λ T N h loads F e whole (.inl (.order i o)) k).serve (lifted T N h F c) b =
    if i ∉ honest N k.fallen then pure ((none, k), b) else (early T N h F k i o).serve (lifted T N h F c) b >>= fun u =>
      if u.1 matches some none then pure ((none, { k with seats := update k.seats h { k.seats i with round := 0 } }), u.2) else
      (fetch T N F k i).serve (lifted T N h F c) u.2 >>= fun y =>
        (Seat.step T N loads (if i = h ∧ (k.seats i).round = 28 then { k.seats i with points := y.1 } else k.seats i) o).serve
          (guarded N h call k.fallen e (zeros y.1)) k.vault >>= fun r =>
            (simTail T N h F e k i o u.1 y.1 (settle N h k i o r)).serve (lifted T N h F c) y.2 := by
  rw [serving, serve_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [ordered_eq, serve_seq]
  refine congrArg _ (funext fun u => ?_)
  rw [serve_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [serve_seq, serve_step, step_eq, bind_map_left]
theorem serve_fetch (n K z g l) : (fetch T N F k i).serve (lifted T N h F c) (n, K, z, g, l) =
    pure (if (k.seats i).round = 28 then (z.list i).elim 0 listed else 0, n, K, z, g, l) := by
  unfold fetch; split_ifs
  · rw [serve_map, serve_list]; rfl
  · rfl
end

/-! ## The tables -/
variable (U Pb) in
/-- The oracles through the host below. -/
abbrev asks : (z : Ask) → Low U → PMF (z.Ans × Low U) := fun z => lawWith (low U) (relay T N F Pb z)
theorem law_onOver (p : Keygen.Code α) (t : Low U × Notes Λ) :
    lawWith (tables U Pb) (onOver Λ p) t = (lawWith (asks U Pb) p t.1).map fun r => (r.1, r.2, t.2) := by
  rw [onOver, lawWith_via]
  refine (lawWith_congr (Inv := fun u => u.2 = t.2) (h' := fun z u => (asks U Pb z u.1).map fun r => (r.1, r.2, t.2))
    (fun z u e => by rw [lawWith_call, ← e]; rfl) (fun z u e r hr => ?_) p rfl).trans
    (lawWith_abs (h := asks U Pb) (·, t.2) (fun _ _ => rfl) p t.1).symm
  rw [lawWith_call] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact e
theorem law_views (p : Keygen.Whole.Code α) (u : Low U) :
    lawWith (asks U Pb) (onViews p) u = lawWith (low U) (p.via (Back.Gather.lift (P := Pb))) u := by
  rw [← Back.Gather.via_views, lawWith_via]
theorem takes_of_mem {v : View} {ι : ℕ} {x : Reply} {p} (q : v.take ι x = some p) {u : Low U} {r}
    (hr : r ∈ (lawWith (asks U Pb) (onViews p) u).support) : Takes (known Pb r.2) v ι x r.1 :=
  (Back.Gather.takes_of_mem q (law_views p u ▸ hr)).1
theorem law_of_takes {u : Low U} {v v' : View} {ι : ℕ} {x : Reply} {p} (a : Takes (known Pb u) v ι x v') (q : v.take ι x = some p) :
    lawWith (asks U Pb) (onViews p) u = .pure (v', u) := by
  obtain ⟨p', q', hq⟩ := a.reads
  obtain rfl := Option.some.inj (q.symm.trans q')
  rw [law_views]; exact Back.Gather.law_of_reads hq
theorem law_write (z y) (t : Low U × Notes Λ) : lawWith (tables U Pb) (note (.write z y)) t = .pure ((), t.1, update t.2 z y) := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map]
theorem law_fill (z y) (t : Low U × Notes Λ) : lawWith (tables U Pb) (note (.fill z y)) t =
    .pure ((t.2 (.inr (.inl z))).getD y, t.1, update t.2 (.inr (.inl z)) (some ((t.2 (.inr (.inl z))).getD y))) := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map]
theorem mem_read {z} {t : Low U × Notes Λ} {r} (hr : r ∈ (lawWith (tables U Pb) (note (.read z)) t).support) :
    r.2 = (t.1, update t.2 z (some r.1)) ∧ ∀ y, t.2 z = some y → r.1 = y := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  rcases e : t.2 z with _ | y <;> rw [e] at hv
  · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hv
    exact ⟨rfl, nofun⟩
  · obtain rfl := mem_lawWith_pure.1 hv
    exact ⟨by rw [← e, update_eq_self], fun _ a => Option.some.inj a⟩
variable (Pb) in
/-- The tables t' hold all entries of the tables t. -/
def Holds (t t' : Low U × Notes Λ) : Prop := (RoundsBack.Retains U → Keygen.Whole.Order.Grows (known Pb t.1) (known Pb t'.1)) ∧
  ∀ z y, t.2 z = some y → t'.2 z = some y
theorem Holds.refl (t : Low U × Notes Λ) : Holds Pb t t := ⟨fun _ _ _ => id, fun _ _ => id⟩
theorem Holds.trans {t t' t'' : Low U × Notes Λ} (a : Holds Pb t t') (b : Holds Pb t' t'') : Holds Pb t t'' :=
  ⟨fun r z y q => b.1 r z y (a.1 r z y q), fun z y e => b.2 z y (a.2 z y e)⟩
theorem holds_update {t : Low U × Notes Λ} {z y} (e : ∀ y', t.2 z = some y' → y = y') : Holds Pb t (t.1, update t.2 z (some y)) :=
  ⟨fun _ _ _ => id, fun z' y' e' => by
    by_cases m : z' = z
    · subst m; show update t.2 z' (some y) z' = _; rw [update_self, e y' e']
    · exact (update_of_ne m ..).trans e'⟩
theorem grows_ask (keep : RoundsBack.Retains U) (z : Ask) (u : Low U) :
    ∀ r ∈ (asks U Pb z u).support, Keygen.Whole.Order.Grows (known Pb u) (known Pb r.2) := fun r hr => by
  rcases z with z | z
  · rw [asks, relay, Back.Gather.law_pass] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rintro (z' | (ω | ω | ω)) a q
    exacts [keep _ _ y hy _ _ q, q, q, q]
  · exact (Back.Gather.lift_mem (z := .inr z) trivial hr).2.1
theorem holds_law {p : Base Λ α} (hp : Calm Reads p) (t) : ∀ r ∈ (lawWith (tables U Pb) p t).support, Holds Pb t r.2 := by
  induction p generalizing t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl _
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) t r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine Holds.trans ?_ (ih y.1 (hp.2 _) y.2 r hb)
    rcases x with x | (z | _ | ⟨z, v⟩ | z)
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨fun keep => grows_ask keep x _ u hu, fun _ _ => id⟩
    · have := mem_read (z := z) (r := y) ((lawWith_call (tables U Pb) (.inr (.read z)) t).symm ▸ hy :)
      exact this.1 ▸ holds_update this.2
    · exact hp.1.elim
    · simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact holds_update fun y' e => by rw [e]; rfl
    · simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact .refl _

/-! ## The relation on larger tables -/
variable {k : Desk Λ} {z z' : Solo} {n n' : Notes Λ} {g g' : Finset Party} {l l' : Option Tamper.Change} {i : Party}
  {x y : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ} {o : Order Λ} {b : Seat Λ}
theorem Sync.holds (grows : ∀ z y, n z = some y → n' z = some y) (o : Sync T N h f₀ k z n) : Sync T N h f₀ k z n' :=
  { o with last := fun y e => ⟨(o.last y e).1, (o.last y e).2.1, grows _ _ (o.last y e).2.2⟩ }
theorem Tied.holds {a b} (grows : ∀ z y, n z = some y → n' z = some y) (o : Tied T N h f₀ P a k b n) : Tied T N h f₀ P a k b n' :=
  { o with sync := o.sync.holds grows }
theorem Tied.lead {a b} (fit : Plays.Fit T N h) (o : Tied T N h f₀ P a k b n) : h ∈ honest N a.1.fallen := Plays.lead_honest fit o.safe
/-- No party has stored while an honest party is before its last message. -/
theorem not_stored (o : Orderly N h k) (G : Games N k g g') (hi : i ∈ honest N k.fallen)
    (r : (k.seats i).round ≠ 0) (r' : (k.seats i).round ≤ 30) : k.handle = none := by
  rcases q : k.handle with _ | d
  · rfl
  · have s := G.after d q i hi
    rw [o.unsent r (by omega)] at s; cases s
theorem Games.moved (G : Games N k g g') (u : Orderly N h k) (hi : i ∈ honest N k.fallen) (s : Sent N (k.seats i) o b) (x d) :
    Games N { moved k i b w with commits := x, dealt := d } g g' := by
  have r := s.range
  have none := not_stored u G hi (by omega) r.2
  exact ⟨G.log, fun _ q => nomatch none.symm.trans q⟩

/-! ## A party stops -/
theorem tied_stop (o : Tied T N h f₀ P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
    (r : 22 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31) (names : Same k.vault w .names) (given : Same k.vault w .given)
    (pad : Same k.vault w .pad) {u : Point} (hu : u = x i ∨ i = h ∧ L h = none) (y')
    (hz : z' = z ∨ i = h ∧ (k.seats h).round ≠ 31 ∧ z' = { z with round := 0 }) :
    Tied T N h f₀ P (stopped k i w, g, l) (veiled h (stopped k i w) (update x i u) y' L) (m, K, z', g', l') n := by
  have other {j} (q : j ≠ i) : (stopped k i w).seats j = k.seats j := update_of_ne q ..
  have self : (stopped k i w).seats i = { k.seats i with round := 0 } := update_self ..
  have field {β : Type} (f : Seat Λ → β) (s : f { k.seats i with round := 0 } = f (k.seats i)) (j) : f ((stopped k i w).seats j) = f (k.seats j) := by
    by_cases q : j = i
    · rw [q, self, s]
    · rw [other q]
  have ne {j} (q : ((stopped k i w).seats j).round ≠ 0) : j ≠ i := by rintro rfl; exact q (by rw [self])
  have ne' {j m} (q : m ≤ ((stopped k i w).seats j).round) (p : 0 < m := by omega) : j ≠ i := ne (by omega)
  have fixed : z'.given = z.given ∧ z'.draw = z.draw ∧ z'.held = z.held ∧ z'.lift = z.lift ∧ z'.sent = z.sent ∧ z'.changed = z.changed := by
    rcases hz with rfl | ⟨-, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixed
  have order := o.order; have sync := o.sync; have G := o.games
  dsimp only at order sync G
  have named (q : k.named = false) : h ≠ i := by rintro rfl; have := order.waits q; omega
  have same (j) : ((stopped k i w).seats j).round = 32 ↔ (k.seats j).round = 32 := by
    by_cases q : j = i
    · rw [q, self]; dsimp only; omega
    · rw [other q]
  have xs {j} (q : j ≠ h ∨ L j ≠ none) : update x i u j = x j := by
    by_cases s : j = i
    · rw [s, update_self]; exact hu.resolve_right fun a => by rw [s, a.1] at q; simp [a.2] at q
    · exact update_of_ne s ..
  refine ⟨o.safe, o.fallen, o.named, o.record, ⟨fun j => (field (·.me) rfl j).trans (order.me j), fun q => by rw [other (named q)]; exact order.waits q,
      fun j ι v q => ⟨(order.range j ι v q).1, ?_⟩, fun j a b => ?_, fun j q => order.stored j ((same j).1 q), fun j hj q => ?_, order.dealt,
      fun j => (congrFun (congrArg (·.2.2) names) j).le.trans (order.out j), order.later⟩,
    ⟨_, y', L, rfl, fun j a b => ?_, points.late, fun j v q => ?_, fun j a b => ?_, fun a b => ?_, f1 ▸ points.before, fun d j hj => ?_⟩,
    ⟨f2 ▸ sync.draw, f3 ▸ sync.held.trans (field (·.held) rfl h).symm, f4 ▸ sync.lift, fun q => by rw [other (named q), f5]; exact sync.fresh q, f6 ▸ sync.changed,
      fun q => ?_, fun q => ?_, fun a b => ?_, fun a b => ?_, f5 ▸ sync.list, fun v q => ?_, 
      fun q => ⟨f1 ▸ (sync.poly q).1, (field (·.draw) rfl h).trans (sync.poly q).2⟩⟩,
    G.log, G.after⟩
  · by_cases s : j = i
    · exact .inl (by rw [s, self])
    · rw [other s]; exact (order.range j ι v q).2
  · have s := ne' a; rw [other s] at a b ⊢; exact order.now j a b
  · have s := ne' q.ge; rw [field (·.vow) rfl h]; rw [other s] at q ⊢; exact order.listed j hj q
  · have s := ne a; rw [other s] at a b; exact points.early j a b
  · obtain ⟨a1, a2, a3, a4⟩ := points.got j v q
    rw [f1, field (·.points) rfl j, xs (.inr (by simp [q]))]
    exact ⟨a1, a2, a3, fun s => by have t := ne' s.ge; rw [other t] at s ⊢; exact a4 s⟩
  · rw [field (·.points) rfl j, xs (.inl a)]; exact points.other j a b
  · have s := ne' b; rw [other s] at b ⊢; rw [f1]; exact points.own a b
  · rw [f1]; exact (congrFun given j).trans (points.after d j hj)
  · have s := ne' q.ge; rw [other s] at q ⊢; exact sync.masks q
  · have s := ne' q; rw [other s] at q ⊢; exact sync.errors q
  · have s := ne a; rw [other s] at a b ⊢
    rcases hz with rfl | ⟨t, -⟩; exacts [sync.round a b, absurd t.symm s]
  · have s := ne a; rw [other s] at a b ⊢
    rcases hz with rfl | ⟨t, -⟩; exacts [sync.view a b, absurd t.symm s]
  · obtain ⟨a1, a2, a3⟩ := sync.last v q
    rw [field (·.opening) rfl h, field (·.vow) rfl h, field (·.held) rfl h, f5, show (stopped k i w).vault.pad = k.vault.pad from pad]
    refine ⟨?_, a2, a3⟩
    rcases hz with rfl | ⟨rfl, t, -⟩
    · exact a1
    · have := (order.range i 31 v q).2; omega
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
