import Refine.FrazilLarge.Statement.Binds
import Refine.FrazilLarge.Proof.Rules.Moves
import Refine.FrazilLarge.Proof.Profile.Sets
/-! # Digests and labels fix what they name -/
noncomputable section
namespace Refine.FrazilLarge.Binding
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.list (Signer Position)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Holder Holder.Rule

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem value_length (x : Hashed) : x.value.length = 64 := by simp [Hashed.value, digest, Mldsa.read]
theorem name_length {x : Ident} (h : View.Short x) : (nameBytes 64 x).length = 66 := by simp [nameBytes, h.1]
theorem name_inj {x y : Ident} (hx : View.Short x) (hy : View.Short y) (h : nameBytes 64 x = nameBytes 64 y) : x = y := by
  unfold nameBytes at h
  rw [List.take_of_length_le hx.1.le, List.take_of_length_le hy.1.le] at h
  obtain ⟨a, b⟩ := List.append_inj h (hx.1.trans hy.1.symm)
  exact Prod.ext a (le_inj (by simpa using hx.2) (by simpa using hy.2) b)
theorem items_inj : ∀ (l l' : List (Bytes × Ident)), l.length = l'.length → (∀ x ∈ l, x.1.length = 64 ∧ View.Short x.2) →
    (∀ x ∈ l', x.1.length = 64 ∧ View.Short x.2) →
    (l.flatMap fun x => x.1 ++ nameBytes 64 x.2) = (l'.flatMap fun x => x.1 ++ nameBytes 64 x.2) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, e, _, _, _ => by simp at e
  | _ :: _, [], e, _, _, _ => by simp at e
  | x :: l, y :: l', e, h, h', z => by
    have hx := h x (by simp); have hy := h' y (by simp)
    rw [List.flatMap_cons, List.flatMap_cons] at z
    obtain ⟨a, b⟩ := List.append_inj z (by simp [hx.1, hy.1, name_length hx.2, name_length hy.2])
    obtain ⟨a1, a2⟩ := List.append_inj a (hx.1.trans hy.1.symm)
    rw [Prod.ext a1 (name_inj hx.2 hy.2 a2),
      items_inj l l' (by simpa using e) (fun z hz => h z (by simp [hz])) (fun z hz => h' z (by simp [hz])) b]
theorem head_mem (v : View) : v.input ∈ v.inputs := by cases v <;> simp [View.inputs]

theorem views (n : ℕ) : ∀ (v v' : View), v.Sized n → v'.Sized n → v.tag = v'.tag →
    v = v' ∨ ∃ x ∈ v.inputs, ∃ y ∈ v'.inputs, x ≠ y ∧ x.value = y.value := by
  intro v
  induction v with
  | list kid S μ coin items =>
    intro v' h h' e
    by_cases z : (View.list kid S μ coin items).input = v'.input
    · left
      cases v' with
      | list kid' S' μ' coin' items' =>
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
        have z := (Prod.ext_iff.1 z).2
        simp only [View.input] at z
        obtain ⟨z, a6⟩ := List.append_inj z (by simp [h1, h2, h3, g1, g2, g3, name_length h4, name_length g4])
        obtain ⟨z, a5⟩ := List.append_inj' z (by simp)
        obtain ⟨z, a4⟩ := List.append_inj' z (by rw [name_length h4, name_length g4])
        obtain ⟨z, a3⟩ := List.append_inj' z (h3.trans g3.symm)
        obtain ⟨a1, a2⟩ := List.append_inj z (h1.trans g1.symm)
        rw [a1, a2, a3, name_inj h4 g4 a4, items_inj _ _ (le_inj (n := 1) (by simpa using h5) (by simpa using g5) a5) h6 g6 a6]
      | number => simp [View.input] at z
      | release => simp [View.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩
  | number u κ c ih =>
    intro v' h h' e
    by_cases z : (View.number u κ c).input = v'.input
    · cases v' with
      | number u' κ' c' =>
        have z := (Prod.ext_iff.1 z).2
        simp only [View.input] at z
        obtain ⟨z, a3⟩ := List.append_inj z (by simp [value_length, h.2, h'.2])
        obtain ⟨a1, a2⟩ := List.append_inj z (by simp [value_length])
        rcases ih u' h.1 h'.1 a1 with rfl | ⟨x, hx, y, hy, r⟩
        · left; rw [a2, a3]
        · exact .inr ⟨x, by simp [View.inputs, hx], y, by simp [View.inputs, hy], r⟩
      | list => simp [View.input] at z
      | release => simp [View.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩
  | release u c t ih =>
    intro v' h h' e
    by_cases z : (View.release u c t).input = v'.input
    · cases v' with
      | release u' c' t' =>
        have z := (Prod.ext_iff.1 z).2
        simp only [View.input] at z
        obtain ⟨z, a3⟩ := List.append_inj z (by simp [value_length])
        obtain ⟨a1, a2⟩ := List.append_inj z (by simp [value_length])
        rcases ih u' h.1 h'.1 a1 with rfl | ⟨x, hx, y, hy, r⟩
        · left; rw [le_inj (n := 1) (by simpa using h.2) (by simpa using h'.2) a2, a3]
        · exact .inr ⟨x, by simp [View.inputs, hx], y, by simp [View.inputs, hy], r⟩
      | list => simp [View.input] at z
      | number => simp [View.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩

theorem binds : Binds := ⟨views, fun _ _ => rfl, fun _ _ _ _ hx hy h =>
  let ⟨a, b⟩ := List.append_inj h (by rw [name_length hx, name_length hy]); ⟨name_inj hx hy a, b⟩⟩

theorem find_short {m : Memory} {b x} (h : m.find b = some x) : View.Short (ident x.2) := by
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨by simp [ident], ?_⟩
  have t := number_lt ((b.drop 8).take 2)
  have u : 256 ^ ((b.drop 8).take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by simp)
  have v : (word (number ((b.drop 8).take 2))).val ≤ number ((b.drop 8).take 2) := by
    simp only [word, UScalar.val, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  simp only [ident]; omega

theorem bodies_d {s : Signer} {o : Opened} {c b y} (h : (o.bodies s c b).run = some (.ok y)) :
    y.1.d = releaseDigest o.d c b ∧ y.1.told = o.told ∧ y.1.keys.length - o.keys.length = c := by
  have k : y.1.keys.length = o.keys.length + c := congrArg Row.sent (bodies_row h).1
  refine and_assoc.1 ⟨?_, by omega⟩
  unfold Opened.bodies at h
  obtain ⟨_, -, h⟩ := bind_ok h
  suffices g : ∀ (l : List ℕ) (a y : Opened × Bytes), (l.foldlM (fun a _ => do let b ← a.1.body s; pure (b.1, a.2 ++ b.2)) a : Try _).run = some (.ok y) →
      y.1.d = a.1.d ∧ y.1.told = a.1.told from g _ _ _ h
  intro l
  induction l with
  | nil => intro a y h; rw [pure_ok h]; exact ⟨rfl, rfl⟩
  | cons i l ih =>
    intro a y h
    rw [List.foldlM_cons] at h
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, h1⟩ := bind_ok h1
    have e : z.1.d = a.1.d ∧ z.1.told = a.1.told := by
      unfold Opened.body at h2
      obtain ⟨_, -, h2⟩ := bind_ok h2
      obtain ⟨_, -, h2⟩ := bind_ok h2
      rw [pure_ok h2]
      split <;> exact ⟨rfl, rfl⟩
    have := ih _ _ h
    rw [pure_ok h1] at this
    exact ⟨this.1.trans e.1, this.2.trans e.2⟩
theorem byte_lt (b : Bytes) (i : ℕ) : byteAt b i < 256 := by unfold byteAt; exact Fin.is_lt _

theorem right_of {α β : Type} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) {b} (m : b ∈ r) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at m
  | cons x _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, by simp, x⟩
    · obtain ⟨a, ha, z⟩ := ih m; exact ⟨a, by simp [ha], z⟩

theorem tracks : Tracks := by
  intro s p n
  refine ⟨fun m A b x e => ?_, fun o v b y hv hd => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · unfold Memory.start at e
    obtain ⟨_, hn, e⟩ := ebind e
    obtain ⟨S, hS, e⟩ := ebind e
    obtain ⟨_, hA, e⟩ := ebind e
    obtain ⟨coin, h1, e⟩ := obind (orElse_ok e)
    obtain ⟨κ, h2, e⟩ := obind e
    obtain ⟨items, h3, e⟩ := obind e
    obtain ⟨positions, h4, e⟩ := obind e
    obtain ⟨_, h5, e⟩ := obind e
    cases e
    have hS := orElse_ok hS
    unfold signersOf at hS
    split at hS <;> rename_i t
    swap; · cases hS
    have set : setBytes p S = bytes A.set.val := by rw [← Option.some.inj hS, Proof.setBytes_setOf t.1, (test_ok hA).2.1]
    have len : positions.length < 256 := by
      have a := (omapM _ _ _ h4).length_eq; have c := (omapM _ _ _ h3).length_eq; have d := (test_ok hn).2.1
      rw [List.length_range] at c
      split at d <;> omega
    have kits : ∀ y ∈ positions, View.Short (kitName y) := fun y hy => by
      obtain ⟨x, hx, e⟩ := right_of (omapM _ _ _ h4) hy
      obtain ⟨u, -, e⟩ := obind e
      obtain ⟨w, -, e⟩ := obind e
      cases e
      obtain ⟨i, e⟩ := left_of (omapM _ _ _ h3).flip hx
      obtain ⟨u', -, e⟩ := obind e
      obtain ⟨v', hv, e⟩ := obind e
      cases e
      exact find_short hv
    refine ⟨_, rfl, set, ⟨by simp, by rw [(test_ok hA).2.1]; exact t.1, by simp, find_short h1, by simpa [starts] using len, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨by simp, kits y hy⟩
    · rw [(test_ok hA).1, ← set]; rfl
  · unfold Opened.number at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨picks, -, h⟩ := bind_ok h
    rw [pure_ok h]
    exact ⟨⟨hv, (need_ok h1).1⟩, by simp only [hd]; rfl⟩
  · unfold Opened.release at h
    obtain ⟨_, -, h⟩ := bind_ok h
    have c : (if s.share.group.profile.chain = true then byteAt b 0 else 1) < 256 := by split; exacts [byte_lt _ _, by norm_num]
    by_cases a : s.share.group.profile.absent = true
    · rw [if_pos a] at h
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨d, t, k⟩ := bodies_d h
      intro rest values
      have e : values = rest.drop 32 := if_pos a
      exact ⟨⟨⟨hv, by rw [k]; exact c⟩, by rw [d, k, e]; simp only [hd]; rfl⟩, by rw [t, if_pos a, e]⟩
    · rw [if_neg a] at h
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨d, t, k⟩ := bodies_d h
      intro rest values
      have e : values = rest.take (8 * o.positions.length) := if_neg a
      exact ⟨⟨⟨hv, by rw [k]; exact c⟩, by rw [d, k, e]; simp only [hd]; rfl⟩, by rw [t, if_neg a, e]⟩
  · unfold Opened.next at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨d, -, k⟩ := bodies_d h
    exact ⟨⟨hv, by rw [k]; exact byte_lt _ _⟩, by rw [d, k, hd]; rfl⟩

theorem labels : Labels := by
  refine ⟨fun s o => ⟨fun use i terms => by simp [Opened.padded, padLabel, List.map_map, Function.comp_def], fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro kid kid' d d' x x' u u' i i' a a' b b' hl hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl hb
  obtain ⟨l1, l2, l3, l4⟩ := hl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  have one {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : le 1 a = le 1 b) : a = b := le_inj (n := 1) (by simpa using ha) (by simpa using hb) h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h, e6⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e5⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e4⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e3⟩ := List.append_inj' h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj h (l1.trans l2.symm)
    rw [e1, e2, one b1 b2 e3, one b3 b4 e4, one b5 b6 e5, one b7 b8 e6]
  · obtain ⟨h, e5⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e4⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e3⟩ := List.append_inj' h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj h (l1.trans l2.symm)
    rw [e1, e2, one b1 b2 e3, one b3 b4 e4, one b5 b6 e5]
  · obtain ⟨h, e5⟩ := List.append_inj h (by simp [l1, l2, l3, l4])
    obtain ⟨h, e4⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e3⟩ := List.append_inj' h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj h (l1.trans l2.symm)
    rw [e1, e2, one b5 b6 e3, one b7 b8 e4, e5]

theorem apart : Apart := ⟨"frazil-large/chain", "frazil-large/next", "frazil-large/wrap", "frazil-large/lock", "frazil-large/body", by decide, by decide,
  fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, by simp [short, Mldsa.read]⟩⟩

theorem named_holds : Named := ⟨binds, tracks, labels, apart⟩

end Refine.FrazilLarge.Binding
