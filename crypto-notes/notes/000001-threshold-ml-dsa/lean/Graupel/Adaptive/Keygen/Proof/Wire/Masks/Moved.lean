import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Stop
/-! # The layer hides the secrets of h: the parts of an order, and the desk after a message -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View Reply honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Part Peer)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Keygen.Links.Trim (leaves_seq leaves_all)
open Graupel.Release (Entry)
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (e : Spare) (P : Stand)
abbrev Result (Λ : Tools) := Option Keygen.Links.Message × Option Secrets × Seat Λ
abbrev Settled (Λ : Tools) := Option Keygen.Links.Message × Option Secrets × Desk Λ

/-! ## The parts of an order -/
/-- The desk after a message of party i, which has moved to b and left the store w. -/
abbrev moved (k : Desk Λ) (i : Party) (b : Seat Λ) (w : Vault Λ) : Desk Λ :=
  { k with seats := update k.seats i b, vault := w, said := update k.said i (update (k.said i) b.round (b.hist, b.view)) }
/-- The guard on the result of a step. -/
def settle (k : Desk Λ) (i : Party) (o : Order Λ) (r : Result Λ × Vault Λ) : Settled Λ :=
  if r.1.1.isSome ∧ ¬ k.Sound N h i o r.1.2.2 r.2 then (none, none, stopped k i r.2) else
  (r.1.1, r.1.2.1, { k with seats := update k.seats i r.1.2.2, vault := r.2, said :=
    (if r.1.1.isSome then update k.said i (update (k.said i) r.1.2.2.round (r.1.2.2.hist, r.1.2.2.view)) else k.said) })
/-- The rest of an order in the game with true secrets. -/
def midTail (k : Desk Λ) (g : Config (scheme F T N)) (l : List Entry) (i : Party) (r : Settled Λ) :
    Base Λ (Option Keygen.Links.Message × Mid Λ T N F) :=
  let a := k.seats i; let k' := r.2.2; let b := k'.seats i
  match r.1, r.2.1 with
  | some m, some p =>
    let g' : Config (scheme F T N) := ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩
    if k.handle.isSome then pure (some m, k', g', l) else (fun _ => (some m, { k' with handle := p.handle }, g', l)) <$> k.keys N h e call
  | some m, none => if i ≠ h then pure (some m, k', g, l) else do
    let x ← if a.round = 30 then searched N h b else pure k'.commits
    if a.round = 30 then opening h b (a.view.check a.held + k'.vault.pad)
    pure (some m, { k' with commits := x, dealt := k'.dealt || b.round = 24 }, g, l)
  | none, _ => pure (none, k', g, l)
/-- The early test of h, the list on the point of h, and the rest of an order in the layer. -/
def early (k : Desk Λ) (i : Party) : Order Λ → Under T N F Λ (Option (Option Keygen.Whole.Message))
  | .reply (.coin ω) .. => if i = h ∧ (k.seats i).round = 25 then some <$> solo' T N F (.reply (.coin ω)) else pure none
  | _ => pure none
def fetch (k : Desk Λ) (i : Party) : Under T N F Λ Point :=
  if (k.seats i).round = 28 then (·.elim 0 listed) <$> solo' T N F (.list i) else pure 0
/-- The desk with the record of what stands for the point of h. -/
def noted (k k' : Desk Λ) (i : Party) (y : Point) : Desk Λ :=
  { k' with lists := if (k.seats i).round = 28 ∧ (k'.seats i).round = 29 then update k.lists i y else k.lists }
def simTail (k : Desk Λ) (i : Party) (o : Order Λ) (u : Option (Option Keygen.Whole.Message)) (y : Point) (r : Settled Λ) :
    Under T N F Λ (Option Keygen.Links.Message × Desk Λ) :=
  let b := r.2.2.seats i; let k' := noted k r.2.2 i y
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, k') else do
      solo' T N F (.change ⟨p.handle, ← k.keys N h e (toSolo T N F),
        fun j => coefficientElement fun n => b.view.opened (.ok n) + (k.seats j).points.1 n⟩)
      pure (some m, { k' with handle := p.handle })
  | some m, none => if i ≠ h then pure (some m, k') else own T N h F k' (k.seats i) b o u m
  | none, _ => pure (none, k')
/-- The stand-ins of the layer. -/
abbrev zeros (y : Point) : Stand := ⟨false, 0, 0, 0, 0, some y⟩
variable {T N h loads F c e P}
section
variable (k : Desk Λ) (i : Party) (o : Order Λ)
theorem step_eq (a : Seat Λ) : (k.step T N h loads e call P i a o : Base Λ _) =
    settle N h k i o <$> (a.step T N loads o).serve (guarded N h call k.fallen e P) k.vault := rfl
theorem middle_order (whole g l) : middle Λ T N h loads F whole e P (.inl (.order i o)) (k, g, l) = if i ∉ honest N k.fallen then pure (none, k, g, l) else
    ((k.seats i).step T N loads o).serve (guarded N h call k.fallen e P) k.vault >>= fun r => midTail T N h F e k g l i (settle N h k i o r) := by
  rw [← bind_map_left (settle N h k i o)]; rfl
theorem ordered_eq : ordered T N h loads F k e i o = early T N h F k i o >>= fun u =>
    if u matches some none then pure (none, { k with seats := update k.seats h { k.seats i with round := 0 } }) else
    fetch T N F k i >>= fun y => k.step T N h loads e (toSolo T N F) (zeros y) i
      (if i = h ∧ (k.seats i).round = 28 then { k.seats i with points := y } else k.seats i) o >>= simTail T N h F e k i o u y := by
  unfold ordered early fetch
  dsimp only
  by_cases r : (k.seats i).round = 28 <;> by_cases q : i = h ∧ (k.seats i).round = 25
  · omega
  · split <;> simp only [if_pos r, if_neg q] <;> rfl
  · split <;> simp only [if_neg r, if_pos q] <;> rfl
  · split <;> simp only [if_neg r, if_neg q] <;> rfl
theorem serving_order (whole) (b : Lone T N F) : (serving Λ T N h loads F e whole (.inl (.order i o)) k).serve (lifted T N h F c) b =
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
theorem early_other (n : i ≠ h) : early T N h F k i o = pure none := by
  unfold early; split
  exacts [if_neg fun a => n a.1, rfl]
variable {k i o}
theorem settle_none {s} {b : Seat Λ} {w} : settle N h k i o ((none, s, b), w) = (none, s, { k with seats := update k.seats i b, vault := w }) :=
  if_neg fun a => nomatch a.1
theorem settle_bad {m s} {b : Seat Λ} {w} (u : ¬ k.Sound N h i o b w) : settle N h k i o ((some m, s, b), w) = (none, none, stopped k i w) :=
  if_pos ⟨rfl, u⟩
theorem settle_sound {m s} {b : Seat Λ} {w} (u : k.Sound N h i o b w) : settle N h k i o ((some m, s, b), w) = (some m, s, moved k i b w) :=
  if_neg fun a => a.2 u
end

/-! ## The results of a step below round 31 -/
/-- What a message of round a.round + 1 keeps and moves. -/
structure Sent (N : ℕ) (a : Seat Λ) (o : Order Λ) (b : Seat Λ) : Prop where
  range : 22 ≤ a.round ∧ a.round ≤ 30
  me : b.me = a.me
  round : b.round = a.round + 1
  held : b.held = a.held
  vow : a.round ≠ 29 → b.vow = a.vow
  opening : a.round ≠ 30 → b.opening = a.opening
  vows : a.round = 30 → ∃ x s t, o = .reply (.vows x) s t ∧ ∀ j : Party, j.val < N → b.vows j = x j
  points : a.round ≠ 23 → a.round ≠ 28 → b.points = a.points
  weights : a.round = 28 → b.view.weights = a.view.weights
inductive Shape (N : ℕ) (a : Seat Λ) (o : Order Λ) : Result Λ → Prop
  | ignored : Shape N a o (none, none, a)
  | failed (r : 22 ≤ a.round ∧ a.round ≤ 31) (p s t) (e : o = .reply p s t) : Shape N a o (none, none, { a with round := 0 })
  | sent (m b) (s : Sent N a o b) : Shape N a o (some m, none, b)
theorem speak_leaves (a : Seat Λ) (ι : ℕ) : Leaves (fun r => r.2.me = a.me ∧ r.2.round = ι ∧ r.2.held = a.held ∧ r.2.vows = a.vows ∧
    r.2.view = a.view ∧ r.2.hist = a.hist ∧ (ι ≠ 30 → r.2.vow = a.vow) ∧ (ι ≠ 31 → r.2.opening = a.opening) ∧ (ι ≠ 24 → r.2.points = a.points))
    (a.speak T N ι) := by
  unfold Seat.speak; dsimp only
  split
  · split_ifs
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun a => absurd rfl a⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a => absurd rfl a, fun _ => rfl, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun a => absurd rfl a, fun _ => rfl⟩
  · exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem take_weights {v : View} {x : Reply} {p} (e : v.take 28 x = some p) : Leaves (·.weights = v.weights) p := by
  cases x <;> cases e; rfl
theorem take_vows {v : View} {p : Part} {q} (e : v.take 30 ((p.cut N).reply 0 0 0 0 0) = some q) : ∃ x, p = .vows x := by
  cases p <;> first | exact ⟨_, rfl⟩ | cases e
theorem step_shape (a : Seat Λ) (o : Order Λ) (last : a.round ≠ 31) : Leaves (Shape N a o) (a.step T N loads o) := by
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, t⟩
  · have go (r : a.round = 22) (f) : Leaves (Shape N a (.begin name past names keys)) ((fun y => (some y.1, none, y.2)) <$>
        Seat.speak T N { a with hist := (name, past.map .inl), draw := f } 23) :=
      leaves_map (speak_leaves _ 23) fun y ⟨a1, a2, a3, _, _, _, a7, a8, a9⟩ => .sent _ _ ⟨by omega, a1, by omega, a3,
        fun _ => a7 (by omega), fun _ => a8 (by omega), by omega, fun _ _ => a9 (by omega), by omega⟩
    unfold Seat.step; dsimp only
    split_ifs with r
    · exact .ignored
    · exact fun _ _ => go (not_not.1 r) _
    · exact fun _ => go (not_not.1 r) _
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; exact .ignored
  have r := Keygen.Whole.Order.take_range q
  rw [step_some _ _ q]
  refine leaves_seq (leaves_all _) fun ok _ => ?_
  by_cases u : ¬ ok
  · rw [if_pos u]; exact .failed r _ _ _ rfl
  rw [if_neg u]
  refine leaves_seq (P := fun y => a.round ≠ 28 → y = a.points) ?_ fun y hy => leaves_seq
    (P := fun v : View => a.round = 28 → v.weights = a.view.weights) (Keygen.Links.Trim.leaves_via ?_ _) fun v hv => ?_
  · split_ifs with n; exacts [leaves_mono (leaves_all _) fun _ _ m => absurd n m, fun _ => rfl]
  · by_cases n : a.round = 28
    · exact leaves_mono (take_weights (n ▸ q)) fun _ m _ => m
    · exact leaves_mono (leaves_all _) fun _ _ m => absurd m n
  unfold Keygen.Links.Counts.finish; dsimp only
  split_ifs
  swap; · exact .failed r _ _ _ rfl
  refine leaves_map (speak_leaves _ _) fun y ⟨a1, a2, a3, a4, a5, _, a7, a8, a9⟩ => .sent _ _ ⟨by omega, a1, a2, a3,
    fun _ => a7 (by omega), fun _ => a8 (by omega), fun n => ?_, fun _ n => (a9 (by omega)).trans (hy n), fun n => a5 ▸ hv n⟩
  obtain ⟨x, rfl⟩ := take_vows (n ▸ q)
  exact ⟨x, s, t, rfl, fun j lt => (congrFun a4 j).trans (if_pos lt)⟩

/-- A party names keys for fallen peers alone. -/
theorem serve_out {C : Finset Party} {α : Type} (p : Steps Λ α) (w : Vault Λ) (u : ∀ j, w.store.2 j ⊆ C) :
    Leaves (fun r => ∀ j, r.2.store.2 j ⊆ C) (p.serve (guarded N h call C e P) w : Base Λ _) := by
  induction p generalizing w with
  | ret a => exact u
  | draw l f ih => exact fun b => ih b w u
  | ask x f ih =>
    refine leaves_seq (p := guarded N h call C e P x w) (P := fun r => ∀ j, r.2.store.2 j ⊆ C) ?_ fun r q => ih r.1 r.2 q
    by_cases m : Moves h .names x
    · rcases x with x | x
      · exact m.elim
      cases x <;> try exact m.elim
      intro j
      show update w.store.2 _ _ j ⊆ C
      rw [update_apply]; split_ifs
      exacts [filter_subset .., u j]
    · exact leaves_mono (guarded_same .names x m w) fun r q j => (congrFun (congrArg (·.2.2) q) j).le.trans (u j)

/-! ## The desk after a message -/
variable {k : Desk Λ} {i : Party} {o : Order Λ} {b : Seat Λ} {w : Vault Λ} {n : Notes Λ} {g g' : Config (scheme F T N)}
theorem moved_other {j} (q : j ≠ i) : (moved k i b w).seats j = k.seats j := update_of_ne q ..
theorem moved_self : (moved k i b w).seats i = b := update_self ..
theorem said_other {j} (q : j ≠ i) : (moved k i b w).said j = k.said j := update_of_ne q ..
theorem said_self (ι) : (moved k i b w).said i ι = if ι = b.round then some (b.hist, b.view) else k.said i ι := by
  simp only [update_self, update_apply]
theorem said_isSome {j ι} (q : (k.said j ι).isSome) : ((moved k i b w).said j ι).isSome := by
  by_cases m : j = i
  · subst m; rw [said_self]; split_ifs; exacts [rfl, q]
  · rwa [said_other m]
theorem Orderly.waiting (u : Orderly N h k) (r : 22 ≤ (k.seats i).round) (q : k.named = false) : h ≠ i := by
  rintro rfl; have := u.waits q; omega
/-- The order after a message, with x for the committed values and d for the mark that h has dealt. -/
theorem Orderly.moved (u : Orderly N h k) (s : Sent N (k.seats i) o b)
    (closed : (k.seats i).round = 30 → (k.said h 30).isSome ∧ b.vows h = (k.seats h).vow) (x) (d : Bool)
    (dealt : d ↔ k.dealt ∨ i = h ∧ (k.seats i).round = 23) (out : ∀ j, w.store.2 j ⊆ k.fallen) :
    Orderly N h { moved k i b w with commits := x, dealt := d } := by
  have r := s.range; have r' := s.round
  refine ⟨fun j => ?_, fun q => ?_, fun j ι y q => ?_, fun j a1 a2 => ?_, fun j q => ?_, fun j hj q => ?_, ?_, out, fun ι a1 a2 => dealt.2 ?_⟩
  · show ((Hide.moved k i b w).seats j).me = j
    by_cases m : j = i
    · rw [m, moved_self, s.me, u.me]
    · rw [moved_other m, u.me]
  · exact (congrArg Seat.round (moved_other (w := w) (u.waiting r.1 q))).trans (u.waits q)
  · change (Hide.moved k i b w).said j ι = _ at q
    show _ ∧ (((Hide.moved k i b w).seats j).round = 0 ∨ _ ≤ ((Hide.moved k i b w).seats j).round)
    by_cases m : j = i
    · subst m; rw [said_self] at q; rw [moved_self]
      split_ifs at q
      · omega
      · have := u.range j ι y q; omega
    · rw [said_other m] at q; rw [moved_other m]; exact u.range j ι y q
  · change 23 ≤ ((Hide.moved k i b w).seats j).round at a1
    change ((Hide.moved k i b w).seats j).round ≤ 31 at a2
    show (Hide.moved k i b w).said j ((Hide.moved k i b w).seats j).round =
      some (((Hide.moved k i b w).seats j).hist, ((Hide.moved k i b w).seats j).view)
    by_cases m : j = i
    · subst m; rw [moved_self, said_self, if_pos rfl]
    · rw [moved_other m] at a1 a2 ⊢; rw [said_other m]; exact u.now j a1 a2
  · change ((Hide.moved k i b w).seats j).round = 32 at q
    have m : j ≠ i := by rintro rfl; rw [moved_self] at q; omega
    exact u.stored j (by rwa [moved_other m] at q)
  · change ((Hide.moved k i b w).seats j).round = 31 at q
    show ((Hide.moved k i b w).said h 30).isSome ∧ ((Hide.moved k i b w).seats j).vows h = ((Hide.moved k i b w).seats h).vow
    have keep (t : (k.said h 30).isSome) : ((Hide.moved k i b w).seats h).vow = (k.seats h).vow := by
      by_cases m : h = i
      · subst m
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 t
        have := (u.range h 30 y hy).2
        rw [moved_self, s.vow (by omega)]
      · rw [moved_other m]
    by_cases m : j = i
    · subst m; rw [moved_self] at q ⊢
      obtain ⟨a1, a2⟩ := closed (by omega)
      exact ⟨said_isSome a1, a2.trans (keep a1).symm⟩
    · rw [moved_other m] at q ⊢
      obtain ⟨a1, a2⟩ := u.listed j hj q
      exact ⟨said_isSome a1, a2.trans (keep a1).symm⟩
  · show d = true ↔ ((Hide.moved k i b w).said h 24).isSome
    rw [dealt, u.dealt]
    by_cases m : h = i
    · subst m; rw [said_self]
      split_ifs with q
      · exact ⟨fun _ => rfl, fun _ => .inr ⟨rfl, by omega⟩⟩
      · exact or_iff_left fun a => q (by omega)
    · rw [said_other m]; exact or_iff_left fun a => m a.1.symm
  · change ((Hide.moved k i b w).said h ι).isSome at a2
    by_cases m : h = i
    · subst m; rw [said_self] at a2
      split_ifs at a2 with q
      · by_cases f : (k.seats h).round = 23
        · exact .inr ⟨rfl, f⟩
        · exact .inl (u.later (k.seats h).round (by omega) (by rw [u.now h (by omega) (by omega)]; rfl))
      · exact .inl (u.later ι a1 a2)
    · rw [said_other m] at a2; exact .inl (u.later ι a1 a2)
/-- The states of signing after a message below round 32. -/
theorem Games.moved (G : Games T N F P k n g g') (u : Orderly N h k) (hi : i ∈ honest N k.fallen) (s : Sent N (k.seats i) o b) (x d) :
    Games T N F P { moved k i b w with commits := x, dealt := d } n g g' := by
  have r := s.range
  have none := not_stored u G hi (by omega) r.2
  refine ⟨G.log, fun j q => G.idle j ?_, G.before, fun _ q => nomatch none.symm.trans q⟩
  by_cases m : j = i
  · subst m; omega
  · change ((Hide.moved k i b w).seats j).round ≠ 32 at q
    rwa [moved_other m] at q
end Graupel.Adaptive.Keygen.Wire.Hide
