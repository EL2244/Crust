import Flurry.Proof.QuantumSim
/-! # The tables of the simulator grow by at most one entry for each call of a party's step -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Hop
variable {G : Setting} {I Q α I' Q' α' I'' Q'' α'' σ τ β Z Z₀ J φ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V₀ : Z₀ → Type} {o : Q → Bool} {o' : Q' → Bool}

/-! ## Layers -/
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind' h fun _ h => h
theorem leaves_right {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Leaves P p) : Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact fun r => ih r (h r)
theorem leaves_first {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind' (leaves_true' (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_grows {c : Q → Bool} {size : σ → ℕ∞} {g : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Leaves (fun r => size r.2 ≤ size s + (g * (c x).toNat : ℕ)) (h x s)) {p : Prog Q R β} {m : ℕ} (hp : p.Calls c m)
    (s : σ) : Leaves (fun r => size r.2 ≤ size s + (g * m : ℕ)) (p.serve h s) := by
  induction p generalizing s m with
  | ret a => exact le_self_add
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    refine leaves_bind' (hh x s) fun r hr => leaves_mono (ih r.1 (hp.2 r.1) r.2) fun y hy => hy.trans ?_
    refine (add_le_add hr le_rfl).trans_eq ?_
    rw [add_assoc, ← Nat.cast_add, ← Nat.mul_add, Nat.add_sub_cancel' hp.1]
/-- The first step leaves size 0, and a move that `o` does not mark adds at most `g`. -/
structure Fills (L : Layer I R α I' R' α') (o : Q → Bool) (size : L.σ → ℕ∞) (g : ℕ) : Prop where
  first : ∀ i, Leaves (fun y => size y.2 = 0) (L.first i)
  host : ∀ x s, Leaves (fun y => size y.2 ≤ size s + (g * (!o x).toNat : ℕ)) (L.host x s)
/-- The first step sends no message below, a marked call sends none, and each other move sends at most `m`. -/
structure Sending (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (m : ℕ) : Prop where
  first : ∀ i, (L.first i).Calls (onBelow (!o' ·)) 0
  host : ∀ x s, (L.host x s).Calls (onBelow (!o' ·)) (m * (!o x).toNat)
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
theorem Fills.upper {size : L.σ → ℕ∞} {g} (h : Fills L o size g) : Fills (L.comp L') o (fun s => size s.1) g :=
  ⟨fun _ => leaves_bind' (leaves_true' _) fun y _ => leaves_map (leaves_first (h.first y.1) _ _),
    fun x s => leaves_map (leaves_first (h.host x s.1) _ _)⟩
theorem Fills.lower {size : L'.σ → ℕ∞} {g m} (h : Sending L o o' m) (h' : Fills L' o' size g) :
    Fills (L.comp L') o (fun s => size s.2) (g * m) := by
  have inner (y : Q' ⊕ L.Z) (t : L'.σ) :
      Leaves (fun r => size r.2 ≤ size t + (g * (onBelow (!o' ·) y).toNat : ℕ)) (L'.inner L.V y t) := by
    cases y with
    | inl x => exact leaves_right (h'.host x t)
    | inr z => exact fun _ => le_self_add
  refine ⟨fun i => leaves_bind' (leaves_right (h'.first i)) fun y hy => leaves_map
    (leaves_mono (leaves_grows inner (h.first y.1) y.2) fun r hr => ?_), fun x s => leaves_map
    (leaves_mono (leaves_grows inner (h.host x s.1) s.2) fun r hr => ?_)⟩
  · simpa [hy] using hr
  · rwa [Nat.mul_assoc]
theorem Fills.run {size : L.σ → ℕ∞} {g} (h : Fills L o size g) (A : I → Prog Q R β) {N : ℕ} (hA : ∀ i, (A i).Calls (!o ·) N) (i : I') :
    Leaves (fun r => size r.2 ≤ g * N) (L.first i >>= fun y => (A y.1).serve L.host y.2) :=
  leaves_bind' (h.first i) fun y hy => leaves_mono (leaves_grows h.host (hA y.1) y.2) fun r hr => by simpa [hy] using hr
/-- A marked call is answered alike from data that are the same at its point. -/
def Local {T : Type} (L : Layer I R α I' R' α') (o : Q → Bool) (data : L.σ → T) (same : Q → T → T → Prop) : Prop :=
  ∀ x s s', o x → same x (data s) (data s') → ∃ u, data u = data s' ∧ Prod.fst <$> L.host x s = Prod.fst <$> L.host x u
theorem right_map {γ : Type} (f : β → γ) (p : Prog (Q ⊕ Z) (Two R V) β) : right (V₀ := V₀) (f <$> p) = f <$> right p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
theorem Local.upper {T : Type} {data : L.σ → T} {same} (h : Local L o data same) : Local (L.comp L') o (fun s => data s.1) same :=
  fun x s s' hx e => by
    obtain ⟨u, a, b⟩ := h x s.1 s'.1 hx e
    have k (t : L.σ) : Prod.fst <$> (L.comp L').host x (t, s.2) = Prod.fst <$> (Prod.fst <$> L.host x t).serve (L'.inner L.V) s.2 := by
      rw [serve_map, Functor.map_map]; exact Functor.map_map ..
    exact ⟨(u, s.2), a, (k s.1).trans (b ▸ (k u).symm)⟩
theorem Local.lower {T : Type} {data : L'.σ → T} {same same'} (fwd : ∀ x, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧
    (∀ t t', same x t t' → same' y t t') ∧ ∀ s, L.host x s = .ask (.inl y) fun v => .ret (e v, s)) (h : Local L' o' data same') :
    Local (L.comp L') o (fun s => data s.2) same := fun x s s' hx e => by
  obtain ⟨y, f, hy, i, E⟩ := fwd x hx
  obtain ⟨u, a, b⟩ := h y s.2 s'.2 hy (i _ _ e)
  have k (t : L'.σ) : Prod.fst <$> (L.comp L').host x (s.1, t) = f <$> right (Prod.fst <$> L'.host y t) := by
    show Prod.fst <$> (_ <$> (L.host x s.1).serve _ t) = _
    rw [E, right_map]
    exact ((Functor.map_map ..).trans ((_root_.map_bind ..).trans (bind_pure_comp ..))).trans (Functor.map_map ..).symm
  exact ⟨(s.1, u), a, (k s.2).trans (b ▸ (k u).symm)⟩
theorem Local.answers {T : Type} {data : L.σ → T} {same} (h : Local L o data same) {ans : T → (x : Q) → Prog _ _ (R x)}
    (r : ∀ s x, o x → L.host x s = (·, s) <$> ans (data s) x) (x s s') (hx : o x) (e : same x (data s) (data s')) :
    ans (data s) x = ans (data s') x := by
  obtain ⟨u, a, b⟩ := h x s s' hx e
  rw [r s x hx, r u x hx, Functor.map_map, Functor.map_map, a] at b
  exact (id_map _).symm.trans (b.trans (id_map _))
theorem calls_inLayer_all {c : Q' → Bool} {p : Prog Q' R' β} {n : ℕ} (h : p.Calls c n) : (inLayer p).Calls (onBelow c) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem sending_layerOf {first : I' → Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' α'}
    {m : ℕ} (h1 : ∀ i, (first i).Calls (!o' ·) 0) (h2 : ∀ x s, (host x s).Calls (!o' ·) (m * (!o x).toNat)) :
    Sending (layerOf first host last) o o' m := ⟨fun i => calls_inLayer_all (h1 i), fun x s => calls_inLayer_all (h2 x s)⟩

/-! ## Acts -/
/-- From size at most `k` the act leaves size at most `k'`. -/
abbrev Moves' (size : σ → ℕ∞) (k k' : ℕ∞) (p : Act σ R α) : Prop := ALeaves (size · ≤ k) p fun _ s => size s ≤ k'
/-- The act adds at most `n`. -/
def Writes (size : σ → ℕ∞) (n : ℕ) (α : Type) (p : Act σ R α) : Prop := ∀ k, Moves' size k (k + n) p
theorem graded_writes (size : σ → ℕ∞) : Graded (R := R) (Writes size) := by
  refine ⟨fun _ o k => .need o fun _ h => h.trans le_self_add, fun _ _ p f a b hp hf k => (hp k).bind (fun x => ?_) fun s h => ?_,
    fun _ _ a b h l k => (h k).conseq (fun _ h => h) fun _ _ h => h.trans (by gcongr)⟩
  · exact (hf x (k + a)).conseq (fun _ h => h) fun _ _ h => h.trans_eq (by rw [Nat.cast_add, add_assoc])
  · exact h.trans (by gcongr; omega)
section
variable {size : σ → ℕ∞} {n : ℕ}
theorem Writes.up (p : Prog Q R α) : Writes size n α (up p) := fun _ => .up p fun _ _ h => h.trans le_self_add
theorem Writes.modify {f : σ → σ} (h : ∀ s, size (f s) ≤ size s + n) : Writes (R := R) size n _ (modify f) :=
  fun _ => .modify f fun s hs => (h s).trans (by gcongr)
theorem Writes.same {f : σ → σ} (h : ∀ s, size (f s) = size s) : Writes (R := R) size 0 _ (_root_.modify f) :=
  .modify fun s => (h s).trans_le le_self_add
theorem moves_get {k k' : ℕ∞} {f : σ → Act σ R α} (h : ∀ s, size s ≤ k → Moves' size k k' (f s)) : Moves' size k k' (get >>= f) :=
  fun s hs => by rw [act_run_bind]; exact h s hs s hs
theorem Writes.get {f : σ → Act σ R α} (h : ∀ s, Writes size n α (f s)) : Writes size n α (get >>= f) :=
  fun k => moves_get fun s _ => h s k
theorem Writes.act {p : σ → Prog Q R (α × σ)} (h : ∀ s, Leaves (fun r => size r.2 = size s) (p s)) : Writes size n α (act p) :=
  fun _ s hs => leaves_map (leaves_mono (h s) fun _ e => (e.trans_le hs).trans le_self_add)
end

/-! ## The simulator -/
abbrev held (K : Kept G) : ℕ∞ := (tables K).size
theorem encard_update {X Y : Type} [DecidableEq X] (t : X → Option Y) (x : X) (v : Option Y) :
    {y | update t x v y ≠ none}.encard ≤ {y | t y ≠ none}.encard + 1 :=
  (Set.encard_le_encard (t := insert x {y | t y ≠ none}) fun y hy => by
    by_cases e : y = x
    · exact .inl e
    · exact .inr (by simpa [update_of_ne e] using hy)).trans (Set.encard_insert_le _ _)
theorem size_cell (t : Tables G) (x v) : Tables.size (G := G) (update t.1 x v, t.2) ≤ t.size + (1 : ℕ) :=
  max_le ((encard_update ..).trans (add_le_add (le_max_left ..) le_rfl)) ((le_max_right ..).trans le_self_add)
theorem size_both (t : Tables G) (x v y u) : Tables.size (G := G) (update t.1 x v, update t.2 y u) ≤ t.size + (1 : ℕ) :=
  max_le ((encard_update ..).trans (add_le_add (le_max_left ..) le_rfl))
    ((encard_update ..).trans (add_le_add (le_max_right ..) le_rfl))
/-- The three acts of a core leave the tables as they are. -/
def Still (core : Core G V) : Prop := (∀ t K, Leaves (fun r => tables r.2 = tables K) (core.key t K)) ∧
  (∀ i K, Leaves (fun r => tables r.2 = tables K) (core.early i K)) ∧ ∀ τ i c K, Leaves (fun r => tables r.2 = tables K) (core.last τ i c K)
theorem sim_writes (A : Mat) {core : Core G V} (hc : Still core) (M : Mem G) :
    Parts (Writes held) (sim A core) ⟨0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩ M := by
  have H := graded_writes (R := Over G V) (held (G := G))
  have n {α} (x : Option α) := H.need α x
  have z {α} (y : α) (k) : Writes (R := Over G V) (held (G := G)) k α (pure y) := H.mono _ _ _ _ (H.pure y) (Nat.zero_le _)
  have u {α} (p : Prog _ (Over G V) α) : Writes (held (G := G)) 0 α (up p) := .up p
  have e {m α} {f : Fin m → Act (Kept G) (Over G V) α} (h : ∀ i, Writes held 0 α (f i)) : Writes held 0 _ (each m f) := H.each h
  have b (i j x) : Writes (held (G := G)) 0 _ (byPair (V := V) M i j x) := .up _
  have a {α} {p : Kept G → Prog _ (Over G V) (α × Kept G)} (h : ∀ K, Leaves (fun r => tables r.2 = tables K) (p K)) :
      Writes held 0 α (act p) := .act fun K => leaves_mono (h K) fun _ h => congrArg Tables.size h
  have base (k g sum) : Writes (held (G := G)) 0 _ (baseOf (V := V) M k g sum) :=
    H.front (e fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.pure _
  exact {
    h := fun x => ⟨fun _ K hK => leaves_map' _ fun v => by cases mark x v <;> exact hK.trans le_self_add,
      .act fun K => leaves_map' _ fun _ => rfl⟩
    f := fun y => ⟨fun _ K hK => by
        rw [lift_run, Code.callH, Functor.map_map]; exact leaves_map' _ fun _ => hK.trans le_self_add,
      .act fun K => leaves_map' _ fun _ => rfl⟩
    offer := fun _ _ => H.front (u _) fun _ => H.front (e fun _ => Graded.ite _ (b _ _ _) (u _)) fun _ =>
      H.front (.same fun _ => by rfl) fun _ => H.pure _
    «open» := fun _ _ => H.front (u _) fun _ => Graded.ite _ (H.front (H.map (u _) _) fun _ => .get fun _ =>
      H.front (e fun _ => Graded.ite _ (u _) (z _ _)) fun _ => H.front (a (hc.1 _)) fun _ =>
      H.back (.modify fun K => by exact size_cell (tables K) _ _) _)
      (H.front (u _) fun _ => H.back (.modify fun K => by exact size_cell (tables K) _ _) _)
    keep := fun _ _ _ _ _ => H.front (base _ _ _) fun _ => H.front (.same fun _ => by rfl) fun _ => b _ _ _
    enter := fun _ _ _ _ _ _ => H.front (base _ _ _) fun _ => .get fun _ => H.front (b _ _ _) fun _ =>
      H.front (n _) fun _ => H.front (.same fun _ => by rfl) fun _ => u _
    commit := fun _ => H.front (u _) fun _ => H.front (.same fun _ => by rfl) fun _ => H.pure _
    reveal := fun _ _ _ _ => H.front (u _) fun _ => H.front (H.map (u _) _) fun _ => Graded.ite _
      (H.front (n _) fun _ => .get fun _ => H.front (n _) fun _ => H.front
        (e fun _ => Graded.ite _ (u _) (.get fun _ => z _ _)) fun _ => H.front (u _) fun _ => .get fun _ =>
        H.front (u _) fun _ => H.front (a (hc.2.2 _ _ _)) fun _ => H.front (.same fun _ => by rfl) fun _ => H.front (n _) fun _ =>
        H.back (.modify fun K => by exact size_both (tables K) _ _ _ _) _)
      (H.front (a (hc.2.1 _)) fun _ => H.back (.modify fun K => by exact size_cell (tables K) _ _) _)
    answer := fun _ _ _ _ _ _ _ => .get fun _ => H.front (n _) fun _ => H.front
      (e fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.front (H.map (u _) _) fun _ k => moves_get fun K hK =>
      ALeaves.ite _ (fun _ => z _ 0 k) fun _ => (u _ k).bind (fun _ _ _ => hK.trans le_self_add) fun _ h => h
    give := fun _ _ _ => b _ _ _
    take := fun _ _ _ _ => H.back (b _ _ _) _ }
theorem adds_sim {A : J → Mat} {core : J → Core G V} (hc : ∀ j, Still (core j)) (last : J → Last G φ (Kept G) (Over G V) α) :
    Fills (playL Own.law A (fun j => guard (sim (A j) (core j))) (fun _ => pure .empty) last) Call.isHash (fun s => held s.2.2) 1 := by
  have e : held (Kept.empty (G := G)) = 0 := by simp [held, tables, Tables.size, Kept.empty]
  refine ⟨fun j _ => e, fun x s => leaves_map ?_⟩
  rw [show s.2 = (s.2.1, s.2.2) from rfl, step_run]
  refine leaves_map (leaves_mono ((graded_writes held).inner ((sim_writes _ (hc _) _).guard (graded_writes held)) _ _ x _ s.2.2 le_rfl)
    fun r hr => hr.trans (add_le_add le_rfl (Nat.cast_le.2 ?_)))
  cases x <;> simp [Costs.step, Call.isHash]
/-- Agreement at the point of a call of the game below the set-up. -/
def sameAt : Call G → Tables G → Tables G → Prop
  | .g (.commit st sd), t, t' => t.1 (st, sd) = t'.1 (st, sd)
  | .h y, t, t' => t.2 y = t'.2 y
  | _, _, _ => True
theorem kept (p : Prog Q R α) (a : σ) (b : τ) :
    Prod.fst <$> (fun r : Option α × τ => (r.1, a, r.2)) <$> (fun v => (some v, b)) <$> p = some <$> p := by
  simp only [Functor.map_map]
theorem local_sim {A : J → Mat} {core : J → Core G V} (last : J → Last G φ (Kept G) (Over G V) α) :
    Local (playL Own.law A (fun j => guard (sim (A j) (core j))) (fun _ => pure .empty) last) Call.isHash (fun s => tables s.2.2)
      sameAt := fun x s s' hx e => by
  refine ⟨(s.1, s.2.1, s'.2.2), rfl, ?_⟩
  cases x with
  | g x =>
    have k : readG (V := V) x s.2.2 = readG x s'.2.2 := by
      cases x with
      | commit st sd => exact congrArg (Option.elim · _ pure) e
      | _ => rfl
    show _ <$> _ <$> (fun v => (some v, s.2)) <$> readG x s.2.2 = _ <$> _ <$> (fun v => (some v, s.2.1, s'.2.2)) <$> readG x s'.2.2
    rw [k]
    exact (kept _ _ _).trans (kept _ _ _).symm
  | h y =>
    have k : readH (core s.1.1).h y s.2.2 = readH (core s.1.1).h y s'.2.2 := congrArg (Option.elim · _ pure) e
    show _ <$> _ <$> (fun v => (some v, s.2)) <$> readH (core s.1.1).h y s.2.2 =
      _ <$> _ <$> (fun v => (some v, s.2.1, s'.2.2)) <$> readH (core s.1.1).h y s'.2.2
    rw [k]
    exact (kept _ _ _).trans (kept _ _ _).symm
  | _ => cases hx
theorem putOff_still (i : Slot G) (K : Kept G) : Leaves (fun r => tables r.2 = tables K) (putOff (R := R) i K) := fun _ => rfl
theorem ownKey_still (make rest) (K : Kept G) : Leaves (fun r => tables r.2 = tables K) (ownKey (R := R) make rest K) :=
  fun _ _ => rfl
theorem ownHint_still (τ) (i : Slot G) (c) (K : Kept G) : Leaves (fun r => tables r.2 = tables K) (ownHint (R := R) τ i c K) :=
  fun _ => rfl
theorem still_leaking (A : Mat) (τ : ℕ) (t : Vec 6 Fq) : Still (leaking (G := G) A τ t) :=
  ⟨fun _ K => by dsimp only [leaking]; split_ifs; exacts [rfl, ownKey_still _ _ K], putOff_still,
    fun _ _ _ K => by dsimp only [leaking]; split_ifs; exacts [fun _ => rfl, ownHint_still _ _ _ K]⟩
end Flurry.Setup
