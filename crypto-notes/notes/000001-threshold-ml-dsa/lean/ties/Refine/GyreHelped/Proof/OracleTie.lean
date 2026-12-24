import Refine.GyreHelped.Proof.OracleChain
import Refine.GyreHelped.Proof.OraclePads
/-! # The tables of the host between against those of the reduction and the model -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ} {C : Finset (Fin N)}

/-- The signers of the record at a place. -/
def setAt (ns : List (Layer.NonceRec lock N)) (n : ℕ) : Option (Finset (Fin N)) := ns[n]?.map (·.S)
/-- The model has drawn pads for the values `t`. -/
def Used (m : Layer.State lock N) (t : Tr) : Prop :=
  (∃ τ, t = tr1 τ ∧ m.pads1 τ ≠ none) ∨ (∃ τ, t = tr2 τ ∧ m.pads2 τ ≠ none) ∨ ∃ τ, t = tr3 τ ∧ m.pads3 τ ≠ none
/-- Each entry of a table of pads comes from the streams under the digest of its values. -/
def From {K Γ : Type} (T : Table N) (ids : List Name) (U : Tab (Spot.V (C := C))) (tr : K → Tr) (pads : K → Option Γ)
    (rel : K → (Hon C → Blk N) → Γ → Prop) : Prop :=
  ∀ τ p, pads τ = some p → ∃ d u, link T ids (tr τ) = some d ∧ U (.grp d) = some u ∧ rel τ u p
def rel1 (C : Finset (Fin N)) (ns : List (Layer.NonceRec lock N)) (τ : Layer.D1) (u : Hon C → Blk N) (p : Fin N → Fin 308 → Fq) : Prop :=
  ∃ A ∈ setAt ns τ.1, p = padsOf (A \ C) (conv1 u)
def rel2 (C : Finset (Fin N)) (ns : List (Layer.NonceRec lock N)) (τ : Layer.D2) (u : Hon C → Blk N)
    (p : Fin N → Vec 5 Fq × Vec 6 Fq) : Prop :=
  ∃ A ∈ setAt ns τ.1, p = padsOf (A \ C) (conv2 u)
def rel3 (C : Finset (Fin N)) (ns : List (Layer.NonceRec lock N)) (ids : List Name) (L : Name → List (Fin N)) (τ : Layer.D3)
    (u : Hon C → Blk N) (p : Fin N → Third N) : Prop :=
  ∃ A ∈ setAt ns τ.1, ∃ id ∈ ids[τ.1]?, Agree (L id) p (padsOf (A \ C) (conv3 (L id) u))

structure Tie (L : Name → List (Fin N)) (ids : List Name) (T : Table N) (U : Tab (Spot.V (C := C))) (m : Layer.State lock N) : Prop where
  nodup : ids.Nodup
  clash : NoClash T
  dig : ∀ z, U (.pub (.dig z)) = T (.dig z)
  tail : ∀ z, U (.pub (.tail z)) = T (.tail z)
  head : ∀ z v, U (.pub (.head z)) = some v ↔ T (.head z) = some v ∨ ∃ x, Names T ids x z ∧ m.table x = some v
  named : ∀ x, m.table x ≠ none → ∃ z, Names T ids x z
  grp : ∀ d, U (.grp d) ≠ none → ∃ t, link T ids t = some d ∧ Used m t
  one : From T ids U tr1 m.pads1 (rel1 C m.nonces)
  two : From T ids U tr2 m.pads2 (rel2 C m.nonces)
  three : From T ids U tr3 m.pads3 (rel3 C m.nonces ids L)
  seed : ∀ d j, U (.seed d j) ≠ none → ∃ τ, link T ids (tr3 τ) = some d ∧ ∃ r ∈ m.nonces[τ.1]?, r.v3 j ≠ none

variable {L : Name → List (Fin N)} {ids : List Name} {T : Table N} {U : Tab (Spot.V (C := C))} {m : Layer.State lock N}

theorem From.mono {K Γ : Type} {tr : K → Tr} {pads : K → Option Γ} {rel rel' T₂ ids₂} {U₂ : Tab (Spot.V (C := C))}
    (h : From T ids U tr pads rel) (g : Grows T T₂) (i : ids <+: ids₂) (e : ∀ d u, U (.grp d) = some u → U₂ (.grp d) = some u)
    (r : ∀ τ u p, rel τ u p → rel' τ u p) : From T₂ ids₂ U₂ tr pads rel' := fun τ p k => by
  obtain ⟨d, u, a, b, c⟩ := h τ p k
  exact ⟨d, u, link_mono g i a, e _ _ b, r _ _ _ c⟩
/-- Longer chains and more names give no value of `G` a new point. -/
theorem Tie.mirror (h : Tie L ids T U m) {T₂ ids₂} (g : Grows T T₂) (i : ids <+: ids₂) (z v) :
    (∃ x, Names T₂ ids₂ x z ∧ m.table x = some v) ↔ ∃ x, Names T ids x z ∧ m.table x = some v := by
  refine ⟨fun ⟨x, n, e⟩ => ?_, fun ⟨x, n, e⟩ => ⟨x, n.mono g i, e⟩⟩
  obtain ⟨z', n'⟩ := h.named x (by simp [e])
  exact ⟨x, (n'.mono g i).right n ▸ n', e⟩
/-- Both sides take a new value at a public point that hashes no values of an attempt. -/
theorem Tie.put (h : Tie L ids T U m) {z : Point} (e : T z = none) (v : z.V N)
    (c : NoClash (update T z (some v))) (free : ∀ y, z = .head y → ∀ x, Names T ids x y → m.table x = none ∨ HEq (m.table x) (some v)) :
    Tie L ids (update T z (some v)) (update U (.pub z) (some v)) m := by
  have g := Grows.update T e v
  have same (y : Point) (k : U (.pub y) = T y) : update U (.pub z) (some v) (.pub y) = update T z (some v) y := by
    by_cases t : y = z
    · subst t; simp only [update_self]
    · rw [update_of_ne t, update_of_ne (by exact fun s => t (Spot.pub.inj s)), k]
  refine ⟨h.nodup, c, fun y => same _ (h.dig y), fun y => same _ (h.tail y), fun y w => ?_,
    fun x k => (h.named x k).imp fun _ n => n.mono g List.prefix_rfl, fun d k => ?_,
    h.one.mono g List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.two.mono g List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.three.mono g List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id, fun d j k => ?_⟩
  · rw [h.mirror g List.prefix_rfl]
    by_cases t : Point.head y = z
    · subst t
      simp only [update_self]
      refine ⟨.inl, fun k => k.elim id fun ⟨x, n, k⟩ => ?_⟩
      rcases free y rfl x n with s | s
      · rw [s] at k; cases k
      · exact (eq_of_heq s).symm.trans k
    · rw [update_of_ne t, update_of_ne (by exact fun s => t (Spot.pub.inj s)), h.head]
  · rw [update_of_ne (by simp)] at k
    exact (h.grp d k).imp fun t k => ⟨link_mono g List.prefix_rfl k.1, k.2⟩
  · rw [update_of_ne (by simp)] at k
    exact (h.seed d j k).imp fun t k => ⟨link_mono g List.prefix_rfl k.1, k.2⟩
theorem noClash_other (c : NoClash T) {z : Point} (h : isDig z = false) (v) : NoClash (update T z v) := fun y y' w a b => by
  rw [update_of_ne (by rintro rfl; cases h)] at a b
  exact c _ _ _ a b
/-- The model takes a new value of `G`, and the host between takes it at the point that hashes its values. -/
theorem Tie.mirrored [Wide] [inst : DecidableEq (Layer.D3 × Fin N × lock.F)] (hN : N ≤ 1024) (h : Tie L ids T U m) {x z} (n : Names T ids x z) (e : T (.head z) = none) (v : Head) :
    Tie L ids T (update U (.pub (.head z)) (some v)) { m with table := update m.table x (some v) } := by
  refine ⟨h.nodup, h.clash, fun y => by rw [update_of_ne (by simp), h.dig], fun y => by rw [update_of_ne (by simp), h.tail], fun y w => ?_,
    fun y k => ?_, fun d k => h.grp d (by rwa [update_of_ne (by simp)] at k),
    h.one.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.two.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.three.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    fun d j k => h.seed d j (by rwa [update_of_ne (by simp)] at k)⟩
  · by_cases t : y = z
    · subst t
      simp only [update_self, e]
      refine ⟨fun k => .inr ⟨x, n, by rwa [update_self]⟩, fun k => k.elim nofun fun ⟨x', n', k⟩ => ?_⟩
      rwa [n'.left hN h.clash h.nodup n, update_self] at k
    · rw [update_of_ne (by exact fun s => t (Point.head.inj (Spot.pub.inj s))), h.head]
      refine or_congr_right (exists_congr fun x' => and_congr_right fun n' => ?_)
      simp only [update_of_ne (show x' ≠ x from fun s => t ((s ▸ n').right n))]
  · by_cases t : y = x
    · exact ⟨z, t ▸ n⟩
    · exact h.named y (by simpa only [update_of_ne t] using k)
/-- At a point that hashes the values `x` and that the reduction lacks, the host between holds the model's value. -/
theorem Tie.at_lock [Wide] (hN : N ≤ 1024) (h : Tie L ids T U m) {x z} (n : Names T ids x z) (e : T (.head z) = none) :
    U (.pub (.head z)) = m.table x := by
  refine Option.ext fun v => (h.head z v).trans ⟨fun k => k.elim (by simp [e]) fun ⟨x', n', k⟩ => ?_, fun k => .inr ⟨x, n, k⟩⟩
  rwa [n'.left hN h.clash h.nodup n] at k
theorem Tie.at_free (h : Tie L ids T U m) {z : Point} (free : ∀ y, z = .head y → ∀ x, ¬ Names T ids x y) : U (.pub z) = T z := by
  rcases z with z | z | z
  · exact h.dig z
  · exact Option.ext fun v => (h.head z v).trans ⟨fun k => k.elim id fun ⟨x, n, _⟩ => absurd n (free z rfl x), .inl⟩
  · exact h.tail z
/-- The records change, and keep their signers and the marks of round 3. -/
theorem Tie.recs (h : Tie L ids T U m) {ns : List (Layer.NonceRec lock N)} (e : ∀ n A, setAt m.nonces n = some A → setAt ns n = some A)
    (k : ∀ (n : ℕ) j (r : Layer.NonceRec lock N), r ∈ m.nonces[n]? → r.v3 j ≠ none →
      ∃ r' : Layer.NonceRec lock N, r' ∈ ns[n]? ∧ r'.v3 j ≠ none) : Tie L ids T U { m with nonces := ns } :=
  ⟨h.nodup, h.clash, h.dig, h.tail, h.head, h.named, h.grp,
    h.one.mono (.refl _) List.prefix_rfl (fun _ _ => id) fun _ _ _ ⟨A, a, b⟩ => ⟨A, e _ _ a, b⟩,
    h.two.mono (.refl _) List.prefix_rfl (fun _ _ => id) fun _ _ _ ⟨A, a, b⟩ => ⟨A, e _ _ a, b⟩,
    h.three.mono (.refl _) List.prefix_rfl (fun _ _ => id) fun _ _ _ ⟨A, a, b⟩ => ⟨A, e _ _ a, b⟩,
    fun d j t => (h.seed d j t).imp fun _ ⟨a, r, b, c⟩ => ⟨a, k _ _ r b c⟩⟩
theorem setAt_set {ns : List (Layer.NonceRec lock N)} {n r r'} (h : ns[n]? = some r) (e : r'.S = r.S) : setAt (ns.set n r') = setAt ns := by
  funext k
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  by_cases c : n = k
  · subst c; simp [setAt, lt, e]
  · simp [setAt, c]
theorem Tie.set (h : Tie L ids T U m) {n r r'} (e : m.nonces[n]? = some r) (eS : r'.S = r.S) (k : ∀ j, r.v3 j ≠ none → r'.v3 j ≠ none) :
    Tie L ids T U { m with nonces := m.nonces.set n r' } := h.recs (fun _ _ t => by rwa [setAt_set e eS]) fun i j w hw t => by
  by_cases c : n = i
  · subst c
    exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, k j (Option.some.inj (e.symm.trans hw) ▸ t)⟩
  · exact ⟨w, by rwa [Option.mem_def, List.getElem?_set_ne c], t⟩
/-- A new name. -/
theorem Tie.name (h : Tie L ids T U m) {id} (new : id ∉ ids) (S r) :
    Tie (update L id S) (ids ++ [id]) T U { m with nonces := m.nonces ++ [r] } := by
  have i : ids <+: ids ++ [id] := List.prefix_append _ _
  have h' := h.recs (ns := m.nonces ++ [r]) (fun n A t => by
    obtain ⟨w, a, rfl⟩ := Option.map_eq_some_iff.1 t
    rw [setAt, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a]; rfl) fun n j w a t =>
      ⟨w, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], t⟩
  refine ⟨List.Nodup.append h.nodup (List.nodup_singleton _) fun a b c => new (List.mem_singleton.1 c ▸ b), h.clash, h.dig, h.tail,
    fun z v => by rw [h.mirror (.refl _) i]; exact h.head z v, fun x k => (h.named x k).imp fun _ n => n.mono (.refl _) i,
    fun d k => (h.grp d k).imp fun t k => ⟨link_mono (.refl _) i k.1, k.2⟩, h'.one.mono (.refl _) i (fun _ _ => _root_.id) fun _ _ _ => _root_.id,
    h'.two.mono (.refl _) i (fun _ _ => _root_.id) fun _ _ _ => _root_.id,
    h'.three.mono (.refl _) i (fun _ _ => _root_.id) fun τ u p ⟨A, a, y, b, c⟩ => ⟨A, a, y, ?_, ?_⟩,
    fun d j k => (h'.seed d j k).imp fun t k => ⟨link_mono (.refl _) i k.1, k.2⟩⟩
  · rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1, b]
  · rwa [update_of_ne (by exact fun t => new (t ▸ List.mem_of_getElem? b))]
/-- Where the model has drawn no pads for the values `t`, the streams under their digest are not drawn. -/
theorem Tie.fresh [Wide] (h : Tie L ids T U m) {t d} (e : link T ids t = some d) (k : ¬ Used m t) : U (.grp d) = none := by
  by_contra c
  obtain ⟨t', e', u⟩ := h.grp d c
  exact k (link_inj h.clash h.nodup e e' ▸ u)
theorem From.put [Wide] {K Γ : Type} {tr : K → Tr} {pads : K → Option Γ} {rel} (h : From T ids U tr pads rel) {τ d u p}
    (e : link T ids (tr τ) = some d) (k : U (.grp d) = none) (r : rel τ u p) :
    From T ids (update U (.grp d) (some u)) tr (update pads τ (some p)) rel := fun τ' p' t => by
  by_cases c : τ' = τ
  · subst c
    rw [update_self] at t
    exact ⟨d, u, e, update_self .., Option.some.inj t ▸ r⟩
  · obtain ⟨d', u', a, b, c⟩ := h τ' p' (by rwa [update_of_ne c] at t)
    exact ⟨d', u', a, by rwa [update_of_ne (by intro s; rw [Spot.grp.inj s, k] at b; cases b)], c⟩
theorem grp_keep {d u} (k : U (.grp d) = none) (d' u') (b : U (.grp d') = some u') : update U (.grp d) (some u) (.grp d') = some u' := by
  rwa [update_of_ne (by intro s; rw [Spot.grp.inj s, k] at b; cases b)]
/-- The streams under a digest are drawn, with the model's pads. -/
theorem Tie.draw (h : Tie L ids T U m) {t d} (u) (e : link T ids t = some d) {m' : Layer.State lock N}
    (e1 : m'.nonces = m.nonces) (e2 : m'.table = m.table) (used : Used m' t) (more : ∀ t, Used m t → Used m' t)
    (one : From T ids (update U (.grp d) (some u)) tr1 m'.pads1 (rel1 C m.nonces))
    (two : From T ids (update U (.grp d) (some u)) tr2 m'.pads2 (rel2 C m.nonces))
    (three : From T ids (update U (.grp d) (some u)) tr3 m'.pads3 (rel3 C m.nonces ids L)) :
    Tie L ids T (update U (.grp d) (some u)) m' := by
  refine ⟨h.nodup, h.clash, fun z => by rw [update_of_ne (by simp), h.dig], fun z => by rw [update_of_ne (by simp), h.tail],
    fun z v => by rw [update_of_ne (by simp), e2, h.head], e2 ▸ h.named, fun d' c => ?_, e1 ▸ one, e1 ▸ two, e1 ▸ three,
    fun d' j c => e1 ▸ h.seed d' j (by rwa [update_of_ne (by simp)] at c)⟩
  by_cases s : d' = d
  · exact ⟨t, s ▸ e, used⟩
  · exact (h.grp d' (by rwa [update_of_ne (by exact fun x => s (Spot.grp.inj x))] at c)).imp fun t k => ⟨k.1, more t k.2⟩
/-- The seed under the digest of round 3 is drawn, once the record bears the mark. -/
theorem Tie.sow (h : Tie L ids T U m) {τ d} {j : {j // j ∉ C}} (v) (e : link T ids (tr3 τ) = some d)
    (k : ∃ r ∈ m.nonces[τ.1]?, r.v3 j ≠ none) : Tie L ids T (update U (.seed d j) (some v)) m := by
  refine ⟨h.nodup, h.clash, fun z => by rw [update_of_ne (by simp), h.dig], fun z => by rw [update_of_ne (by simp), h.tail],
    fun z v => by rw [update_of_ne (by simp), h.head], h.named, fun d' c => h.grp d' (by rwa [update_of_ne (by simp)] at c),
    h.one.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.two.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id,
    h.three.mono (.refl _) List.prefix_rfl (fun _ _ k => by rwa [update_of_ne (by simp)]) fun _ _ _ => id, fun d' j' c => ?_⟩
  by_cases s : Spot.seed d' j' = .seed d j
  · obtain ⟨rfl, rfl⟩ := Spot.seed.inj s
    exact ⟨τ, e, k⟩
  · exact h.seed d' j' (by rwa [update_of_ne s] at c)
theorem Tie.unsown [Wide] (h : Tie L ids T U m) {τ d r} {j : {j // j ∉ C}} (e : link T ids (tr3 τ) = some d)
    (hr : m.nonces[τ.1]? = some r) (k : r.v3 j = none) : U (.seed d j) = none := by
  by_contra c
  obtain ⟨τ', e', r', a, b⟩ := h.seed d j c
  obtain rfl := tr3_inj (link_inj h.clash h.nodup e e')
  exact b (Option.some.inj (hr.symm.trans a) ▸ k)
end Refine.GyreHelped
