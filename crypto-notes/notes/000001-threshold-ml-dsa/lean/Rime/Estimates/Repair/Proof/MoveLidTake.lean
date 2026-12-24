import Rime.Estimates.Repair.Proof.MoveLidCalm
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : Fix T} {t : Still.State T} {U U' : Tb G} {d : ℝ≥0∞} {s : Over G} {m : List Made}
  {k n n' : ℕ} {gid : Dig} {q : Party G} {P P' : Public G} {sd : ℕ → PieceSet G → Key}
theorem Loads.none (h : Loads g t P gid q n) : t.spared True n Option.none q = some ((held q).map (sdOf t n)) := by
  obtain ⟨a, e, -, i, -⟩ := h
  simp [Still.State.spared, e, i, common_self, sdOf]
theorem Loads.gap (h : Loads g t P gid q n) (h' : Loads g t P' gid q n') (f : Prop) :
    t.spared f n (some n') q = some ((held q).map fun C => xor (sdOf t n C) (sdOf t n' C)) := by
  obtain ⟨a, e, c, i, -⟩ := h
  obtain ⟨a', e', c', i', -⟩ := h'
  simp [Still.State.spared, e, e', c, c', i, i', common_self, sdOf]
theorem cover_left (h : Loads g t P gid q n) (F : _ → Wd T → ℝ≥0∞) : Hop.val (KL g) F (cover' 6 s k gid q n) (t, U) =
    Hop.val (KL g) (fun y u => F (if xorBytes (secret (sdOf t) q n) y.1.2.bytes = secret (sdOf t) q n then ((none, (held q).map (sdOf t n)), y.2)
      else ((some (xorBytes (secret (sdOf t) q n) y.1.2.bytes, y.1.1), []),
        { y.2 with lids := s.lids ++ [⟨k, gid, q, n, xorBytes (secret (sdOf t) q n) y.1.2.bytes, y.1.1⟩] })) u)
      (shut 6 s k gid (number q) (secret (sdOf t) q n)) (t, U) := by
  rw [cover', if_neg (by norm_num), val_bind, val_bl, show hostL g (.spare n none q) t = .pure (t.spared True n none q, t) from rfl,
    avg_pure, h.none]
  simp only [val_bind, val_pure, Option.getD_some, secret]
  congr!
theorem first_of {lids : List (Lid G)} {p r} (e : lids.find? p = r) (h : ∀ o, p o = true ↔ o.k = k ∧ o.gid = gid ∧ o.q = q) :
    first lids k gid q n = r.elim n (·.n) := by
  rw [first, ← e]; congr 2; funext o; exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (h o).symm)
theorem cover_right (h : Loads g t P gid q n) (l : ∀ o ∈ s.lids, ∃ P, Loads g t P o.gid o.q o.n) (F : _ → Wd T → ℝ≥0∞) :
    Hop.val (KR g) F (cover' 7 s k gid q n) (t, U) = Hop.val (KR g) (fun (w : Dig × B (32 * G.width)) u =>
      F ((some (w.2.bytes.take (32 * secretLength q), w.1), []),
        { s with lids := s.lids ++ [⟨k, gid, q, n, w.2.bytes.take (32 * secretLength q), w.1⟩] }) u)
      (side (.lid k gid q (gap (sdOf t) s.lids k gid q n))) (t, U) := by
  rw [cover', if_pos le_rfl]
  dsimp only
  rcases e : s.lids.find? _ with _ | o <;> rw [gap, first_of e fun _ => decide_eq_true_iff]
  · rw [Option.elim_none, show (fun C => xor (sdOf t n C) (sdOf t n C)) = fun _ => 0 from funext fun _ => xor_self _]
    simp only [val_bind, val_pure]
  · obtain ⟨P', a⟩ := l o (List.mem_of_find?_eq_some e)
    obtain ⟨-, rfl, rfl⟩ : o.k = k ∧ o.gid = gid ∧ o.q = q := by simpa using List.find?_some e
    simp only [val_bind, val_pure, Option.elim_some, val_map]
    rw [val_bl, show hostR g (.spare n (some o.n) o.q) t = .pure (t.spared (¬ Honest o.q) n (some o.n) o.q, t) from rfl,
      avg_pure, h.gap a]
    rfl
theorem Boxes.home {far lids made} (b : Boxes sd far lids made m U U') (f : ¬ Foreign G far gid (number q)) {x v}
    (h : (k, gid, number q, x, v) ∈ made) : ∃ o ∈ lids, o.k = k ∧ o.gid = gid ∧ o.q = q ∧ secret sd q o.n = x ∧ o.b.2 = v := by
  obtain ⟨o, a, e⟩ := ((b.split _).1 h).resolve_left fun a => f (b.abroad _ a)
  simp only [entry, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, e, rfl, rfl⟩ := e
  cases num_inj e; exact ⟨o, a, rfl, rfl, rfl, rfl, rfl⟩
theorem secret_le : (secret sd q n).length ≤ 32 * G.width := by
  rw [secret_length]; exact Nat.mul_le_mul_left _ (held_le q)
theorem cover_le (le_n : G.t ≤ G.n) (b : Boxes (sdOf t) s.far s.lids s.made m U U') (h : Loads g t P gid q n)
    (l : ∀ o ∈ s.lids, ∃ P, Loads g t P o.gid o.q o.n) (f : ¬ Foreign G s.far gid (number q)) {F F' : _ → Wd T → ℝ≥0∞}
    (one : ∀ r u, F r u ≤ 1) (dead : ∀ r u, r.2.lost → F r u = 0)
    (le : ∀ a z X X', Boxes (sdOf t) s.far (s.lids ++ [⟨k, gid, q, n, a⟩]) (z :: s.made) m X X' →
      F ((some a, []), { s with made := z :: s.made, lids := s.lids ++ [⟨k, gid, q, n, a⟩] }) (t, X) ≤
      F' ((some a, []), re { s with lids := s.lids ++ [⟨k, gid, q, n, a⟩] } m) (t, X') + d) :
    Hop.val (KL g) F (cover' 6 s k gid q n) (t, U) ≤ Hop.val (KR g) F' (cover' 7 (re s m) k gid q n) (t, U') + (d + unit) := by
  rw [cover_left h, cover_right (s := re s m) h l]
  rcases e : U (macAt k gid (number q) (secret (sdOf t) q n)) with _ | v
  · refine (shut_new b e fun r u a => by split_ifs <;> exact dead _ _ a).trans ?_
    rw [side_new (b.none_lid e)]
    refine le_trans ?_ (add_le_add (avg_pair _).ge le_rfl)
    refine avg_slack fun v _ => ?_
    refine le_trans ?_ (add_le_add (avg_xor (fill _ (secret (sdOf t) q n)) _).le le_rfl)
    dsimp only
    rw [← add_assoc]
    refine le_trans ?_ (add_le_add le_rfl (zero_rare (x := secret (sdOf t) q n) ?_ secret_le))
    swap; · have := held_pos le_n q; rw [secret_length, secretLength]; omega
    rw [← avg_const (unif (B (32 * G.width))) d, ← avg_add, ← avg_add]
    refine avg_le_avg fun y _ => ?_
    split_ifs with c z
    · exact (one _ _).trans le_add_self
    · have a := take_fill (secret (sdOf t) q n) y
      rw [secret_length] at a
      simpa only [a, add_zero] using le _ _ _ _ (b.take_new e c z a)
    all_goals exact zero_le
  · obtain ⟨o, a, rfl, rfl, rfl, c, rfl⟩ := b.home f ((b.macL ..).1 e)
    obtain ⟨y, y₁, y₂, y₃⟩ := b.lidL o a
    obtain ⟨w, w₁, w₂⟩ := b.lidR o a
    rw [← (gap_eq a).2 c.symm] at w₁
    rw [shut_old e y₁, side_old w₁]
    dsimp only
    rw [← c, ← y₂, if_neg y₃, after_free (z := (o.k, o.gid, number o.q, secret (sdOf t) o.q o.n, o.b.2)) fun _ z h => b.apart z h _ (b.lid a), ← w₂]
    exact (le o.b _ _ _ (b.take_old a c.symm)).trans (add_le_add le_rfl le_self_add)

theorem unshut_home (b : Boxes sd s.far s.lids s.made m U U') (f : ¬ Foreign G s.far gid (number q)) {a : Box}
    (len : a.1.length = 32 * secretLength q) {p r} (e : s.lids.find? p = r)
    (hp : ∀ o, p o = true ↔ o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.b = a) (F : _ → Wd T → ℝ≥0∞) :
    Hop.val (KL g) F (unshut 6 s k gid (number q) a []) (t, U) = F (r.map fun o => secret sd q o.n) (t, U) := by
  rcases r with _ | o
  · by_cases c : ∃ x, (k, gid, number q, x, a.2) ∈ s.made
    swap; · rw [unshut_none le_rfl (not_exists.1 c), val_pure]; rfl
    obtain ⟨x, c⟩ := c
    obtain ⟨o, h, rfl, rfl, rfl, rfl, v⟩ := b.home f c
    obtain ⟨y, y₁, y₂, -⟩ := b.lidL o h
    rw [val_unshut le_rfl c (v ▸ y₁), if_neg fun z => ?_]; · rfl
    have := b.apart _ z _ c rfl rfl
    simp only [List.append_nil, Prod.mk.injEq, true_and, and_true] at this
    rw [← this, xor_twice _ _ (by simpa [len, B.bytes, secretLength] using held_le o.q)] at y₂
    exact List.find?_eq_none.1 e o h ((hp o).2 ⟨rfl, rfl, rfl, Prod.ext y₂ v⟩)
  · have h := List.mem_of_find?_eq_some e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (hp o).1 (List.find?_some e)
    obtain ⟨y, y₁, y₂, -⟩ := b.lidL o h
    rw [val_unshut le_rfl (b.lid h) y₁, y₂, xor_twice _ _ (by simpa [B.bytes] using secret_le), List.append_nil]
    exact congrArg (F · _) (if_pos (b.lid h))
theorem adopted_home {c : Group G} {r : RecoveryData G} (h : Loads g t r.publicValues c.gid q n) :
    adopted g t c r q ((held q).zip ((keys (secret (sdOf t) q n)).map .inl)) = adopted g t c r q ((held q).map (·, .inr (n, 0))) ∧
    (adopted g t c r q ((held q).map (·, .inr (n, 0)))).1.1 = true := by
  obtain ⟨a, e, i, -, ok⟩ := h
  have sd : sdOf t n = a.2.seed := by simp [sdOf, e]
  have z : (held q).zip ((keys (secret (sdOf t) q n)).map (.inl : Key → Key ⊕ ℕ × Key)) = (held q).map fun C => (C, .inl (a.2.seed C)) := by
    rw [secret, keys_flat, sd, List.map_map]
    simpa [comp_def] using List.zip_map' (f := id) (g := Sum.inl ∘ a.2.seed) (l := held q)
  have room : (held q).length ≤ G.n * G.width := (held_le q).trans (Nat.le_mul_of_pos_left _ q.pos)
  have v : ((held q).map fun C => (C, .inl (a.2.seed C))).filterMap (t.value c.gid) = (held q).map fun C => (C, a.2.seed C) := by
    simp [List.filterMap_map, comp_def, Still.State.value]
  have v' : ((held q).map (·, .inr (n, 0))).filterMap (t.value c.gid) = (held q).map fun C => (C, a.2.seed C) := by
    simp [List.filterMap_map, comp_def, Still.State.value, e, i, xor_zero, Option.filter]
  simp only [adopted, z, List.length_map, room, if_true, v, v', ok, and_self]
end Rime.Estimates.Repair.Moves.Lidded
