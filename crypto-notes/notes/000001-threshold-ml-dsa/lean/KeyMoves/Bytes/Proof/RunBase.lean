import KeyMoves.Bytes.Proof.Prims

/-! # Leaves in the memory of a run, and loops over related lists -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
theorem lookup_of_nodup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {a b} (m : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨c, d⟩ := y
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with e | m'
    · cases e; simp
    · have : a ≠ c := fun e => h.1 (List.mem_map.2 ⟨_, m', e⟩)
      rw [List.lookup_cons, show (a == c) = false by simpa using this]; exact ih h.2 m'
theorem rising_length {S : Finset ℕ} (h : ∀ j ∈ S, 1 ≤ j ∧ j ≤ 128) : (rising S).length ≤ 128 := by
  have nd : (rising S).Nodup := List.nodup_range.filter _
  have := (List.subperm_of_subset nd (l₂ := lines) fun j m => by
    have := h j (mem_rising.1 m); simp only [lines, List.mem_range'_1]; omega).length_le
  simpa [lines] using this
theorem Scene.host_some (G : Scene F) {K : Com (On T)} {j q : ℕ} : G.host K j = some q ↔ K.line j = some (q, q) ∧ q < F.n := by
  unfold Scene.host
  rcases K.line j with _ | ⟨a, b⟩
  · simp
  · simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, c⟩, rfl⟩; exact ⟨⟨rfl, rfl⟩, c⟩
    · rintro ⟨⟨rfl, rfl⟩, c⟩; exact ⟨⟨rfl, c⟩, rfl⟩
/-- The key under a label toward a line, for a ciphertext that was made toward this line. -/
theorem Scene.recv_own (G : Scene F) {K : Com (On T)} {j : ℕ} {c : Ct (On T)} (h : ∃ x ∈ K.line j, c.target = x.1) : G.recv K j c = c.secret := by
  unfold Scene.recv
  split
  · next q e =>
    obtain ⟨x, hx, t⟩ := h
    rw [(G.host_some.1 e).1] at hx; cases hx
    exact if_pos t
  · rfl
theorem Scene.recv_line (G : Scene F) {K : Com (On T)} {j p : ℕ} {c : Ct (On T)} (h : K.line j = some (p, p)) (hp : p < F.n) : G.recv K j c = c.open p := by
  simp only [Scene.recv, G.host_some.2 ⟨h, hp⟩]
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {b : Book F} {a a' : Leaf (On T)} {p n : ℕ} {r' : KeyMoves.Run (On T)}
theorem own_parts (h : X.Stays b (·.own X.G a) a') : X.Stays b (·.ct X.G a.ct) a'.ct ∧ X.Key b a.half a'.half ∧ X.Key b a.tagKey a'.tagKey :=
  ⟨fun c l f => congrArg Leaf.ct (h c l f), fun c l f => congrArg Leaf.half (h c l f), fun c l f => congrArg Leaf.tagKey (h c l f)⟩
theorem came_parts (h : X.Stays b (·.came X.G a) a') : X.Stays b (·.ct X.G a.ct) a'.ct ∧ X.Key b a.half a'.half ∧ X.Key b a.tagKey a'.tagKey :=
  ⟨fun c l f => congrArg Leaf.ct (h c l f), fun c l f => congrArg Leaf.half (h c l f), fun c l f => congrArg Leaf.tagKey (h c l f)⟩
theorem fine_lt (f : r'.Fine X.G.D p n) : p < F.n := by simpa using f.named
theorem Gives.mapM₂ {A B α : Type} {l : List A} {l' : List B} {P : A → B → Prop} {f : A → Code F α} {j : B → α} {Q : B → Book F → Prop}
    (hl : List.Forall₂ P l l') (up : ∀ y, Up (Q y)) (h : ∀ u', X.Next S u u' → ∀ x y, y ∈ l' → P x y → X.Gives S u' (f x) (j y) (Q y)) :
    X.Gives S u (l.mapM f) (l'.map j) fun b => ∀ y ∈ l', Q y b := by
  induction hl generalizing u with
  | nil => exact .pure nofun
  | @cons x y l l' e _ ih =>
    refine .intro fun w g => ?_
    rw [List.mapM_cons]
    refine (h u (.refl w g.toGood) x y (by simp) e).bind fun u₁ n q =>
      (ih fun u' n' x' y' m => h u' (n.trans n') x' y' (by simp [m])).bind fun u₂ n' q' => .pure fun z m => ?_
    exact (List.mem_cons.1 m).elim (fun e => e ▸ up y _ _ n'.le q) (q' z)
theorem Sim.cond {α : Type} {c : Code F α} {R} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : X.Sim S u c (if p then some () else none) R) (e : p ↔ q) :
    X.Sim S u c (if q then some () else none) R := by rwa [← if_congr e rfl rfl]
theorem Gives.sim {α : Type} {c : Code F α} {a Q} (h : X.Gives S u c a Q) : X.Sim S u c (some a) fun _ => Eq := fun w g => by
  obtain ⟨w', gr, m⟩ := h w g
  refine ⟨w', gr, ?_⟩
  revert m; rcases (X.run c u).1 with _ | x <;> intro m
  exacts [m, ⟨m.1, m.2.1⟩]
/-- The two terms of a run key. -/
theorem mates_of_fine (f : r'.Fine X.G.D p n) (h2 : 2 ≤ r'.step) {l a c} (ea : r'.out l = some a) (ec : r'.got l = some c) :
    let x := KeyMoves.Key.prf a.half (X.G.H (.pair r'.me l r'.rid c.ct)); let y := KeyMoves.Key.prf c.half (X.G.H (.pair l r'.me r'.rid a.ct))
    (X.G.Mates x y ∧ r'.key X.G.D l = .both x y) ∨ (X.G.Mates y x ∧ r'.key X.G.D l = .both y x) := by
  obtain ⟨t, -, rid, -⟩ := f.task h2
  obtain ⟨nd, -, me⟩ := f.list (by omega)
  obtain ⟨-, -, -, tgt, -, ha⟩ := f.out l a ea
  obtain ⟨-, peer, -, -, -, -, nc, hn, hc⟩ := f.got l c ec
  have e1 : KeyMoves.Key.prf a.half (X.G.H (.pair r'.me l r'.rid c.ct)) = X.G.side t r'.invite r'.list r'.me l a.ct c.ct := by
    rw [Scene.side, X.G.recv_own tgt, lookup_of_nodup nd me, show a.half = _ from congrArg Prod.fst ha, rid]; rfl
  have e2 : KeyMoves.Key.prf c.half (X.G.H (.pair l r'.me r'.rid a.ct)) = X.G.side t r'.invite r'.list l r'.me c.ct a.ct := by
    rw [Scene.side, X.G.recv_line f.line (fine_lt f), lookup_of_nodup nd hn, show c.half = _ from congrArg Prod.fst hc, rid]; rfl
  intro x y
  by_cases o : ordered r'.me l
  · exact .inl ⟨⟨_, _, _, _, _, _, _, o, e1, e2⟩, by simp only [KeyMoves.Run.key, ea, ec]; exact if_pos o⟩
  · refine .inr ⟨⟨_, _, _, _, _, _, _, ?_, e2, e1⟩, by simp only [KeyMoves.Run.key, ea, ec]; exact if_neg o⟩
    have ne := (mem_peers.1 peer).2.1
    generalize r'.me = m at o ne
    obtain ⟨_ | _, i⟩ := l <;> obtain ⟨_ | _, j⟩ := m <;> simp_all [ordered] <;> omega
end Case

end KeyMoves.Bytes
