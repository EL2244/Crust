import Refine.FrazilRobust.Statement.Binds
import Refine.FrazilRobust.Proof.Party.Begin
import Refine.Frazil.Witness.Keys
/-! # Digests and labels fix what they name -/
noncomputable section
namespace Refine.FrazilRobust.Binding
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Common (Bytes)
open Refine.FrazilRobust.Proof Refine.FrazilRobust.Proof.Fits Refine.FrazilRobust.Proof.Lists
open Refine.Frazil.Proof.Lists (try_inj pure_ok)

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem value_length (x : Hashed) : x.value.length = 64 := by simp [Hashed.value, digest, Mldsa.read]
theorem name_length {x : Ident} (h : Sight.Short x) : (nameBytes 64 x).length = 66 := by simp [nameBytes, h.1]
theorem name_inj {x y : Ident} (hx : Sight.Short x) (hy : Sight.Short y) (h : nameBytes 64 x = nameBytes 64 y) : x = y := by
  unfold nameBytes at h
  rw [List.take_of_length_le hx.1.le, List.take_of_length_le hy.1.le] at h
  obtain ⟨a, b⟩ := List.append_inj h (hx.1.trans hy.1.symm)
  exact Prod.ext a (le_inj (by simpa using hx.2) (by simpa using hy.2) b)
theorem items_inj : ∀ (l l' : List (Bytes × Ident)), l.length = l'.length → (∀ x ∈ l, x.1.length = 64 ∧ Sight.Short x.2) →
    (∀ x ∈ l', x.1.length = 64 ∧ Sight.Short x.2) →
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
theorem head_mem (v : Sight) : v.input ∈ v.inputs := by cases v <;> simp [Sight.inputs]

theorem binds : Binds := by
  intro v
  induction v with
  | list kid S μ coin items =>
    intro v' h h' e
    by_cases z : (Sight.list kid S μ coin items).input = v'.input
    · left
      cases v' with
      | list kid' S' μ' coin' items' =>
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
        have z := (Prod.ext_iff.1 z).2
        simp only [Sight.input] at z
        obtain ⟨z, a6⟩ := List.append_inj z (by simp [h1, h3, g1, g3, name_length h4, name_length g4])
        obtain ⟨z, a5⟩ := List.append_inj' z (by simp)
        obtain ⟨z, a4⟩ := List.append_inj' z (by rw [name_length h4, name_length g4])
        obtain ⟨z, a3⟩ := List.append_inj' z (h3.trans g3.symm)
        obtain ⟨a1, a2⟩ := List.append_inj z (h1.trans g1.symm)
        rw [a1, le_inj (n := 4) (by simpa using h2) (by simpa using g2) a2, a3, name_inj h4 g4 a4,
          items_inj _ _ (le_inj (n := 1) (by simpa using h5) (by simpa using g5) a5) h6 g6 a6]
      | step => simp [Sight.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩
  | step u c t r ih =>
    intro v' h h' e
    by_cases z : (Sight.step u c t r).input = v'.input
    · cases v' with
      | step u' c' t' r' =>
        have z := (Prod.ext_iff.1 z).2
        simp only [Sight.input, List.append_assoc] at z
        obtain ⟨a1, z1⟩ := List.append_inj z (by simp [value_length])
        obtain ⟨a2, z2⟩ := List.append_inj z1 (by simp)
        obtain rfl := le_inj (n := 1) (by simpa using h.2.1) (by simpa using h'.2.1) a2
        obtain ⟨a3, a4⟩ := List.append_inj z2 (h.2.2.trans h'.2.2.symm)
        rcases ih u' h.1 h'.1 a1 with rfl | ⟨x, hx, y, hy, q⟩
        · left; rw [a3, a4]
        · exact .inr ⟨x, by simp [Sight.inputs, hx], y, by simp [Sight.inputs, hy], q⟩
      | list => simp [Sight.input] at z
    · exact .inr ⟨_, head_mem _, _, head_mem _, z, e⟩

theorem labels : Labels := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro kid kid' d d' x x' u u' i i' a a' b b' hl hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl hb
  obtain ⟨l1, l2, l3, l4⟩ := hl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  have one {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : le 1 a = le 1 b) : a = b := le_inj (n := 1) (by simpa using ha) (by simpa using hb) h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h, e6⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e5⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e4⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e3⟩ := List.append_inj' h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj h (l1.trans l2.symm)
    rw [e1, e2, one b1 b2 e3, one b3 b4 e4, one b5 b6 e5, one b7 b8 e6]
  · obtain ⟨h, e5⟩ := List.append_inj h (by simp [l3, l4])
    obtain ⟨h, e4⟩ := List.append_inj' h (by simp)
    obtain ⟨h, e3⟩ := List.append_inj' h (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj' h (by simp)
    rw [e1, one b3 b4 e2, one b5 b6 e3, one b1 b2 e4, e5]

theorem items_short {M : Memory} {b names} (e : M.itemsIn b = .ok names) : ∀ x ∈ names, x.2 < 2 ^ 16 := by
  unfold Memory.itemsIn need at e
  dsimp only at e
  split at e
  swap; · cases e
  suffices h : ∀ (L : List ℕ) (f : ℕ → Bytes) t names, L.mapM (fun i => M.itemIn t (f i)) = .ok names → ∀ x ∈ names, x.2 < 2 ^ 16 from h _ _ _ _ e
  intro L f t
  induction L with
  | nil => intro _ e; cases e; nofun
  | cons a L ih =>
    intro names e
    rw [List.mapM_cons] at e
    cases e1 : M.itemIn t (f a) <;> rw [e1] at e
    · cases e
    cases e2 : L.mapM (fun i => M.itemIn t (f i)) <;> rw [e2] at e <;> cases e
    refine List.forall_mem_cons.2 ⟨?_, ih _ e2⟩
    unfold Memory.itemIn need at e1
    split at e1
    · cases e3 : M.shelf.held _ <;> rw [e3] at e1 <;> cases e1
      exact (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 2 _))
    · cases e1
theorem entered_fold (M : Memory) : ∀ (L : List (Ident × Ident)) (y : Tale × List (Bytes × Ident)),
    (∀ x ∈ L, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) → let z := L.foldl M.entered y
    z.1.steps = y.1.steps ∧ z.1.signers = y.1.signers ∧ z.2 = y.2 ++ L.map fun x => ((M.shelf.attempt x.1).elim [] (bytes ·.1.d.val), x.2)
  | [], y, _ => by simp
  | x :: L, y, h => by
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 (h x (by simp)).1
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 (h x (by simp)).2
    obtain ⟨u, v, w⟩ := entered_fold M L (M.entered y x) fun z hz => h z (by simp [hz])
    rw [List.foldl_cons]
    refine ⟨u.trans ?_, v.trans ?_, w.trans ?_⟩ <;> simp only [Memory.entered, ha, hk, Tale.enter]
    · split <;> split <;> rfl
    · split <;> split <;> rfl
    · simp [ha]
theorem picks_bytes {h m} {o : Opened} {l : List ℕ} {y} (e : o.inTurn (Opened.pickAt h m) l = some (.ok y)) :
    ∃ a, y.1.picks = o.picks ++ a ∧ y.1.tale = o.tale ∧ y.2 = a.flatMap (fun t => t.ct ++ le 4 t.offset) ∧ y.2.length = 52 * l.length := by
  refine inTurn_ind (fun n y => ∃ a, y.1.picks = o.picks ++ a ∧ y.1.tale = o.tale ∧ y.2 = a.flatMap (fun t => t.ct ++ le 4 t.offset) ∧ y.2.length = 52 * n)
    ?_ ⟨[], by simp, rfl, rfl, rfl⟩ e
  rintro n ⟨_, _⟩ i y ⟨a, h1, h2, h3, h4⟩ e
  simp only [Opened.pickAt, tbind_ok, pure_ok, must_ok] at e
  obtain ⟨_, -, _, -, _, -, x, ex, rfl⟩ := e
  dsimp only at h1 h2 h3 h4
  exact ⟨a ++ [takenOf x], by simp [h1], h2, by rw [List.flatMap_append, ← h3, List.flatMap_singleton]; rfl, by simp [h4, challengeBytes, chosen_ct ex]; omega⟩

theorem tracked [frazil_robust.Ext] : Tracked := by
  refine fun aes => ⟨fun M N b x hp e => ?_, fun h m o v c reply y ho hv hd e => ?_⟩
  · suffices g : Ends (begins aes b) M fun r N => match r with
        | .ok _ => ∃ A ∈ M.word, ∃ o, N.lists = M.lists ++ [o] ∧
          let v := Sight.list (bytes A.key.1.val) o.tale.signers (bytes A.mu.val) o.coin
            (o.positions.map fun y => ((M.shelf.attempt y.1).elim [] (bytes ·.1.d.val), y.2))
          v.Sized ∧ o.tale.d = v.tag
        | .error _ => True from g _ _ e
    unfold begins
    refine .get (.test (fun _ => trivial) fun _ => .inside (fun _ => trivial) fun A eA => .inside (fun _ => trivial) fun names en =>
      .inside (fun _ => trivial) fun i ei => .test (fun _ => trivial) fun ⟨t1, _, t2, t3, t4, t5⟩ => .inside (fun _ => trivial) fun x ex => .becomes (.pure ?_))
    obtain ⟨w1, w2⟩ := Option.filter_eq_some_iff.1 (Fits.orElse_ok (ok_inj eA))
    obtain ⟨s1, s2, s3, s4, s5⟩ := of_decide_eq_true w2
    obtain ⟨n1, n2, n3⟩ := itemsIn_facts (ok_inj en)
    have n4 := items_short (ok_inj en)
    obtain ⟨_, ex, ⟨⟩⟩ := rich_ok ex
    obtain ⟨f1, -⟩ := starts_facts ex
    simp only [Prod.mk.injEq] at f1
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := f1
    have at' {k} (hk : k < names.length) : Sight.Short names[k]! := by
      rw [getElem!_pos names k hk]; exact ⟨n3 _ (List.getElem_mem hk), n4 _ (List.getElem_mem hk)⟩
    obtain ⟨u1, u2, u3⟩ := entered_fold M _ ({ (M.shelf[i]?.elim (0, Tale.empty (number (b.take 4))) fun x => (Tale.empty (number (b.take 4))).enter x.source).2 with
      coin := ((M.shelf[i]?.elim (0, Tale.empty (number (b.take 4))) fun x => (Tale.empty (number (b.take 4))).enter x.source).1, names[0]!.2) }, []) t4
    have k1 : x.1.tale.steps = [] := by rw [c5]; exact u1.trans (by cases M.shelf[i]? <;> simp [Tale.enter, Tale.empty])
    have k2 : x.1.tale.signers = number (b.take 4) := by rw [c5]; exact u2.trans (by cases M.shelf[i]? <;> simp [Tale.enter, Tale.empty])
    refine ⟨A, w1, x.1, rfl, ⟨by simp, ?_, by simp, c1 ▸ at' (by omega), by rw [c2]; simp; omega, fun z hz => ?_⟩, ?_⟩
    · rw [k2]; exact (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 4 _))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rw [c2] at hy
      obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 (t4 y hy).1
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      have := List.mem_range.1 hk
      exact ⟨by rw [ha]; simp, at' (by omega)⟩
    · rw [Tale.d, k1, k2, c1, c2, s4, ← List.nil_append (List.map _ _), ← u3, c5]
      have three : Three M.holder.share.group.profile := hp.kind.1
      simp only [List.getLast?_nil, Option.elim_none, Sight.tag, Sight.input, Hashed.value, listDigest, if_pos three]
  · simp only [step_eq, tbind_ok] at e
    obtain ⟨told, e1, x, e2, -, -, e3⟩ := e
    obtain ⟨a, p1, p2, p3, p4⟩ := picks_bytes e2
    obtain ⟨z, ch, s, e4, -⟩ := message_shape e3
    have len : Lengths o c reply := by
      by_contra q
      have := try_inj.1 e1
      unfold Lists.toldOf at this
      rw [need_neg q] at this
      cases this
    have c16 : c < 256 := by have := len.2.1; omega
    rw [List.length_range'] at p4
    have pk : y.2.1.picks.drop o.picks.length = a := by rw [e4]; simp [noted, p1, shownAt]
    rw [pk, ← p3]
    refine ⟨⟨hv, c16, p4⟩, ?_⟩
    have d : x.1.tale.d = v.tag := by rw [p2, ← hd]; rfl
    rw [e4]
    have last (y : Tale) (t : Stride) (l l') : ({ y with steps := y.steps ++ [t], hashes := l, numbers := l' } : Tale).d = t.d := by simp [Tale.d]
    exact (last _ _ _ _).trans (by rw [d]; rfl)

theorem soundMet : SoundMet := fun w aes => let ⟨X, a, b⟩ := Refine.Frazil.Witness.aligned_met w aes; ⟨{ toFrazil := X }, a, b⟩

theorem named_holds : Named := ⟨binds, labels, ⟨"frazil/chain", "frazil/keeper", "frazil/reject", "frazil/lock", "frazil/body", by decide, by decide,
  fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, tracked, soundMet⟩

end Refine.FrazilRobust.Binding
