import Ml87.Glaze.Groups.Proof.Argument.Argues.Real
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Desk` for keys on small groups.
/-! # The distributions that the simulator and the board give -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {α β σ Q : Type} {R : Q → Type}
attribute [local irreducible] HashTree.grow each grind

/-- The distribution of a program with no call. -/
def shut (p : Closed α) : PMF α := fixed (V := Nothing) (fun e => e.elim) p
theorem shut_bind (p : Closed α) (f : α → Closed β) : shut (p >>= f) = (shut p).bind fun a => shut (f a) := KeyOnly.fixed_bind ..
theorem shut_map (f : α → β) (p : Closed α) : shut (f <$> p) = (shut p).map f := KeyOnly.fixed_map ..
theorem shut_pure (a : α) : shut (pure a) = .pure a := rfl
theorem shut_sample (p : PMF α) : shut (sample p) = p := fixed_sample ..
theorem shut_eq (p : Closed α) : shut p = (lawWith (fun x (_ : Unit) => x.elim) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind, ← ih]; rfl
  | ask x k ih => exact x.elim
theorem pure_map' (f : α → β) (a : α) : PMF.map f (pure a) = .pure (f a) := PMF.pure_map f a
def written : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Table₃ Γ → PMF (Two Ora₃.Ans (fun _ => Unit) y × Table₃ Γ)
  | .inl z, T => drawn z T
  | .inr z, T => .pure ((), update T z.1 (some z.2))
variable (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) (d : Desk Γ)
theorem law_on (p : Pen Γ α) (T) : lawWith H (p.on T) s = (lawWith written p T).map (·, s) := by
  rw [Pen.on, lawWith_serve, ← lawWith_abs (h := written) (fun T => (T, s)), PMF.map_comp]; · rfl
  rintro (z | z) T
  · simp only [written, drawn, Env.random]
    cases T z <;> simp only [Option.elim_none, Option.elim_some, lawWith_map, lawWith_sample, lawWith_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  · simp only [written, lawWith_pure, PMF.pure_map]
theorem shut_pen (p : Pen Γ α) : shut (d.pen p) = (lawWith written p d.table).map fun r => (r.1, { d with table := r.2 }) := by
  rw [shut_eq, Desk.pen, lawWith_map, law_on, PMF.map_comp, PMF.map_comp]; rfl
theorem law_pen (p : Pen Γ α) : lawWith H (d.pen p) s = (shut (d.pen p)).map (·, s) := by
  rw [shut_pen, Desk.pen, lawWith_map, law_on, PMF.map_comp, PMF.map_comp]; rfl
theorem law_made (id i K x) : lawWith H (d.made id i K x) s = (shut (d.made id i K x)).map (·, s) := by
  simp only [Desk.made, lawWith_map, law_pen, shut_map, PMF.map_comp]; rfl
theorem law_look (id l K x) : lawWith H (d.look id l K x) s = (shut (d.look id l K x)).map (·, s) := by
  simp only [Desk.look, lawWith_map, law_pen, shut_map, PMF.map_comp]; rfl
theorem law_opening (id i c τ) : lawWith H (d.opening id i c τ) s = (shut (d.opening id i c τ)).map (·, s) := by
  unfold Desk.opening; cases d.faked (id, i)
  · exact (PMF.pure_map (·, s) _).symm
  · exact law_pen ..
theorem law_tying (id i c) : lawWith H (d.tying id i c) s = (shut (d.tying id i c)).map (·, s) := by
  unfold Desk.tying; cases d.faked (id, i)
  · exact (PMF.pure_map (·, s) _).symm
  · exact law_pen ..
variable {d}
theorem mem_pen {p : Pen Γ α} {P : α → Prop} (h : Leaves P p) {r} (hr : r ∈ (shut (d.pen p)).support) : P r.1 ∧ r.2.faked = d.faked := by
  rw [shut_pen] at hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨lawWith_leaves h _ x hx, rfl⟩
theorem pen_faked {p : Pen Γ α} {r} (hr : r ∈ (shut (d.pen p)).support) : r.2.faked = d.faked :=
  (mem_pen (P := fun _ => True) (by simpa using leaves_seq (p := p) (f := pure) fun _ => trivial) hr).2
theorem mem_made {id i K x d'} (h : d' ∈ (shut (d.made id i K x)).support) :
    ∃ m, d'.faked = update d.faked (id, i) (some m) ∧ m.K = K ∧ m.listed = x ∧ ∀ b < x.1.length, m.page b ≠ none := by
  rw [Desk.made, shut_map] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨y.1, rfl, (mem_pen (P := fun m : Faked => m.K = K ∧ m.listed = x ∧ ∀ b < x.1.length, m.page b ≠ none) ?_ hy).1⟩
  unfold fakePool
  iterate 3 refine leaves_seq fun _ => ?_
  exact ⟨rfl, rfl, fun b hb => by simp [padWith, hb]⟩
theorem look_faked {id l K x y} (h : y ∈ (shut (d.look id l K x)).support) : y.2.faked = d.faked := by
  rw [Desk.look, shut_map] at h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact pen_faked (r := x) hx
theorem mem_opening {id i c τ m x} (e : d.faked (id, i) = some m) (hb : m.page (c.n / m.K) ≠ none)
    (h : x ∈ (shut (d.opening id i c τ)).support) : x.1.isSome ∧ x.2.faked = d.faked := by
  rw [Desk.opening, e] at h
  refine mem_pen (P := (·.isSome)) ?_ h
  obtain ⟨⟨y, leaves, f⟩, e⟩ := Option.ne_none_iff_exists'.1 hb
  simp only [Faked.prove, e, Option.elim_some]
  iterate 6 refine leaves_seq fun _ => ?_
  rfl
theorem mem_tying {id i c m x} (e : d.faked (id, i) = some m) (h : x ∈ (shut (d.tying id i c)).support) : x.1.isSome ∧ x.2.faked = d.faked := by
  rw [Desk.tying, e] at h
  refine mem_pen (P := (·.isSome)) (leaves_seq (f := fun π => pure (some π)) fun _ => ?_) h
  rfl

/-! ## The board -/
variable (C : Finset (Party Γ.ρ))
abbrev boardAt (c : Option (Party Γ.ρ)) (x : Post Γ) (b : Board Γ) : PMF (x.Ans × Board Γ) := board realTest (· ∈ C) c x b
def bindAs (b : Board Γ) (id : Sid) (l : Party Γ.ρ) (x : Listed) (y : ℕ → Option Sheet) (k : Option ((Fin 128 → ℤ) × Four)) : Board Γ := { b with
  bound := fun r => if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (b.bound r).or ((y r.2.2.1).map fun y => some (none, y)) else b.bound r
  keyed := update b.keyed (id, l, x.key) ((b.keyed (id, l, x.key)).or (k.map fun k => some (none, k))) }
def acceptAs (b : Board Γ) (id : Sid) (l : Party Γ.ρ) (x : Listed) : Board Γ := { b with
  bound := fun r => if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (b.bound r).or (some none) else b.bound r
  keyed := update b.keyed (id, l, x.key) ((b.keyed (id, l, x.key)).or (some none)) }
theorem board_bind (id l x y k b) : boardAt C none (.bind id l x y k) b = .pure ((), bindAs b id l x y k) := rfl
theorem board_take (c id l x b) : boardAt C c (.accept id l x) b = .pure ((), acceptAs b id l x) := by cases c <;> rfl
theorem bind_accept (b : Board Γ) (id) {l l'} (h : l ≠ l') (x x' y k) : bindAs (acceptAs b id l' x') id l x y k = acceptAs (bindAs b id l x y k) id l' x' := by
  have ne : (id, l, x.key) ≠ (id, l', x'.key) := fun e => h (congrArg (·.2.1) e)
  simp only [bindAs, acceptAs, update_of_ne ne, update_of_ne ne.symm, update_comm ne]
  congr 1; funext r
  by_cases a : r.2.1 = l
  · simp [a, h]
  · simp [a]
/-- The statements that the board holds as proved. -/
def seen (b : Board Γ) (r : Node Γ) (s : FullClaim Γ) : Bool := decide (b.proved (r, s.shown) ≠ none)
def seenKey (b : Board Γ) (r : KeyRoot Γ) (s : KeyClaim) : Bool := decide ((r, s) ∈ b.tied)
theorem board_seen (c r s b) : boardAt C c (.verify r s) b = .pure (seen b r s, b) := by cases c <;> rfl
theorem board_seenKey (c r s b) : boardAt C c (.verifyKey r s) b = .pure (seenKey b r s, b) := by cases c <;> rfl
variable {C} in
theorem prove_other {c r s radius b y} (h : y ∈ (boardAt C c (.prove r s radius none) b).support) {r'} (ne : r' ≠ r) (s') : seen y.2 r' s' = seen b r' s' := by
  have note (t : Option Trial) : seen (if t = none then b else { b with proved := update b.proved (r, s.shown) (some radius) }) r' s' = seen b r' s' := by
    split; · rfl
    simp only [seen, update_of_ne (show (r', s'.shown) ≠ (r, s.shown) from fun e => ne (congrArg Prod.fst e))]
  simp only [boardAt, board] at h
  split at h <;> split at h
  all_goals first
    | (obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact note t)
    | (rw [(PMF.mem_support_pure_iff ..).1 h]; exact note _)
variable {C} in
theorem tie_other {c r s b y} (h : y ∈ (boardAt C c (.proveKey r s) b).support) {r'} (ne : r' ≠ r) (s') : seenKey y.2 r' s' = seenKey b r' s' := by
  simp only [boardAt, board] at h
  rw [(PMF.mem_support_pure_iff ..).1 h]
  dsimp only; split
  · simp [seenKey, ne]
  · rfl
variable (n : Noted Γ) (d) (b : Board Γ)
theorem board_commit (id i K B k e) : shut (boarding C n (.commit id i K B k e) (d, b)) = (boardAt C (some i) (.commit id B k.1 k.2 e) b).bind fun x =>
    (shut (d.made id i K x.1)).map fun d' => (x.1, d', x.2) := by
  simp only [boarding, shut_bind, shut_sample, shut_pure]; rfl
theorem board_accept (id l K x) : shut (boarding C n (.accept id l K x) (d, b)) =
    (shut (d.look id l K x)).map fun y => ((), y.2, acceptAs (bindAs b id l x y.1.1 y.1.2) id l x) := by
  simp only [boarding, shut_bind, shut_sample, board_bind, board_take, PMF.pure_bind, shut_pure]; rfl
theorem board_prove (id i s r) : shut (boarding C n (.prove id i s r) (d, b)) = (boardAt C (some i) (.prove (d.node id i s.n) s r none) b).bind fun x =>
    x.1.elim (.pure (none, d, x.2)) fun τ => (shut (d.opening id i s.shown τ)).map fun o => (o.1.map (τ, ·), o.2, x.2) := by
  simp only [boarding, shut_bind, shut_sample]
  congr 1; funext ⟨τ, z⟩; cases τ
  · rfl
  · exact shut_map ..
theorem board_tie (id i s) : shut (boarding C n (.proveKey id i s) (d, b)) = (boardAt C (some i) (.proveKey (d.key id i) s) b).bind fun x =>
    if x.1 then (shut (d.tying id i s)).map fun o => (o.1, o.2, x.2) else .pure (none, d, x.2) := by
  simp only [boarding, shut_bind, shut_sample]
  congr 1; funext ⟨ok, z⟩; cases ok
  · rfl
  · exact shut_map ..
theorem board_verify (r s o) : shut (boarding C n (.verify r s o) (d, b)) =
    (shut (d.pen (reading (o.check r ((n.size r.1).getD 0) s.shown)))).bind fun x =>
      if x.1 then (boardAt C none (.prove r s (radiusFor (x.2.found r).join s) none) b).map fun y => (seen y.2 r s, x.2, y.2) else .pure (false, x.2, b) := by
  simp only [boarding, shut_bind]
  congr 1; funext x
  by_cases h : x.1
  · simp only [h, if_true, shut_bind, shut_sample, shut_map, board_seen, PMF.pure_map]; rfl
  · simp only [h, if_false]; rfl
theorem board_verifyKey (r s π) : shut (boarding C n (.verifyKey r s π) (d, b)) = (shut (d.pen (reading (π.checkKey r s)))).bind fun x =>
      if x.1 then (boardAt C none (.proveKey r s) b).map fun y => (seenKey y.2 r s, x.2, y.2) else .pure (false, x.2, b) := by
  simp only [boarding, shut_bind]
  congr 1; funext x
  by_cases h : x.1
  · simp only [h, if_true, shut_bind, shut_sample, shut_map, board_seenKey, PMF.pure_map]; rfl
  · simp only [h, if_false]; rfl

end Glaze.Game.Joined.Arguing
