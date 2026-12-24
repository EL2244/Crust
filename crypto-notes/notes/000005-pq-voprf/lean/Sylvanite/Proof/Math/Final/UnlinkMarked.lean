import Sylvanite.Proof.Math.Final.ClientUnlink
import Sylvanite.Proof.Math.Final.UnlinkPick
/-! UNLINK with deviations: the hidden place is named with probability at most `1/m`, plus `n/m` for each marked
session. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α σ : Type}
  {ok : (∀ q, R q) → Prop} {S : Scheme Q R Leak} {X : S.ClientSim}

theorem SimLaws.kept {H} (h : SimLaws X H) : SimLaws X.kept H where
  det := h.det
  devs ck t lens l req st m resp l' d st' m' := by
    simp only [ClientSim.kept, May, eval_map] at m m'
    obtain ⟨⟨l₀, _ | ⟨r, u⟩⟩, n, e⟩ := (PMF.mem_support_map_iff ..).1 m <;> cases e
    obtain ⟨⟨o, v⟩, n', e⟩ := (PMF.mem_support_map_iff ..).1 m'
    cases e
    exact h.devs _ _ _ _ _ _ n _ _ _ _ n'
  once st resp o st' m resp' o' st'' m' := by
    simp only [ClientSim.kept, May, eval_map] at m m'
    obtain ⟨⟨a, u⟩, n, e⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨⟨b, v⟩, n', e'⟩ := (PMF.mem_support_map_iff ..).1 m'
    cases e; cases e'
    exact h.once _ _ _ _ n _ _ _ n'

abbrev Kepts (X : S.ClientSim) := List (Option (X.St × Option (List X.Dev)))
abbrev KCanon (X : S.ClientSim) := SimCanon X.kept
def ks (c : KCanon X) : Kepts X := xsOf c
def keptAt (l : Kepts X) (j : ℕ) : Option (List X.Dev) := (l[j]?.bind id).bind (·.2)
def devAt (l : Kepts X) (n p : ℕ) : X.Dev := ((keptAt l (p / n)).getD []).getD (p % n) X.one

section steps
variable {H : ∀ q, R q} {lim : ℕ∞}

/-- A session that accepted accepts no more. -/
def Dead (H : ∀ q, R q) (l : Kepts X) : Prop := ∀ x, some x ∈ l → x.2.isSome →
  ∀ r o st, May H (X.finish x.1 r) (o, st) → o.2 = none

/-- What is kept stays, and the number of marked sessions does not fall. -/
def Grows (l l' : Kepts X) : Prop :=
  (∀ j d, keptAt l j = some d → keptAt l' j = some d) ∧ devMarks l ≤ devMarks l'

theorem Grows.refl (l : Kepts X) : Grows l l := ⟨fun _ _ => id, le_rfl⟩

theorem Grows.dev {l l' : Kepts X} (h : Grows l l') {n p} (k : (keptAt l (p / n)).isSome) :
    devAt l' n p = devAt l n p := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 k
  rw [devAt, devAt, e, h.1 _ _ e]

theorem keptAt_lt {l : Kepts X} {j d} (h : keptAt l j = some d) : j < l.length := by
  by_contra c; simp [keptAt, List.getElem?_eq_none (not_lt.1 c)] at h

theorem ks_load {l} {c : KCanon X} {o} (m : May H (simCanon X.kept false lim (.load l) c) o) :
    ks o.2 = ks c := by
  cases l <;> simp only [simCanon, canon, May] at m
  · rw [eval_map, PMF.mem_support_map_iff] at m
    obtain ⟨_, -, rfl⟩ := m; rfl
  · split_ifs at m
    · rw [eval_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, -, rfl⟩ := m; rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl

theorem ks_start {k t xs} {c : KCanon X} {o} (m : May H (simCanon X.kept false lim (.start k t xs) c) o) :
    ∃ y, ks o.2 = ks c ++ [y] ∧ ∀ a, y = some a → a.2 = none := by
  simp only [simCanon, canon, May] at m
  split at m
  · rw [eval_map, eval_simBl] at m
    simp only [eval_map, PMF.map_comp, PMF.mem_support_map_iff] at m
    obtain ⟨⟨l, _ | u⟩, -, rfl⟩ := m
    · exact ⟨none, by simp [ks, xsOf], by simp⟩
    · exact ⟨some (u.2, none), by simp [ks, xsOf], by rintro _ ⟨⟩; rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨none, by simp [ks, xsOf], by simp⟩

theorem grows_snoc (l : Kepts X) {y} (h : ∀ a, y = some a → a.2 = none) : Grows l (l ++ [y]) :=
  ⟨fun j d e => by rwa [keptAt, List.getElem?_append_left (keptAt_lt e)], (marks_snoc l h).ge⟩

theorem ks_finish (hX : SimLaws X H) {j r} {c : KCanon X} {o}
    (m : May H (simCanon X.kept false lim (.finish j r) c) o) : (ks o.2 = ks c ∧ o.1.2 = none) ∨
    ∃ a i st k u, c.sessions[j]? = some (some (a, i, st, k)) ∧ May H (X.finish st r) u ∧
      ks o.2 = (ks c).set j (some (u.2, k.or u.1.2)) ∧ o.1.2 = u.1.2.map (simOuts X.kept H false i) := by
  simp only [simCanon, canon, May] at m
  split at m
  · rename_i a st e
    obtain ⟨i, st, k⟩ := st
    split_ifs at m
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact .inl ⟨rfl, rfl⟩
    rw [eval_map, eval_finalize hX.kept] at m
    simp only [ClientSim.kept, eval_map, PMF.map_comp, PMF.mem_support_map_iff] at m
    obtain ⟨u, mu, rfl⟩ := m
    exact .inr ⟨a, i, st, k, u, e, mu, by simp [ks, xsOf, List.map_set], rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact .inl ⟨rfl, rfl⟩

theorem ks_get {c : KCanon X} {j : ℕ} {a i st k} (e : c.sessions[j]? = some (some (a, i, st, k))) :
    (ks c)[j]? = some (some (st, k)) := by
  simp only [ks, xsOf, List.getElem?_map]; erw [e]; rfl

theorem keptAt_set {l : Kepts X} {j x} (e : l[j]? = some (some x)) (y i) :
    keptAt (l.set j (some y)) i = if i = j then y.2 else keptAt l i := by
  split_ifs with c
  · subst c; simp [keptAt, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]
  · rw [keptAt, List.getElem?_set_ne (Ne.symm c), keptAt]

theorem grows_set {l : Kepts X} {j st k} (e : l[j]? = some (some (st, k))) (st' d) :
    Grows l (l.set j (some (st', k.or d))) := by
  refine ⟨fun i x h => ?_, (marks_set e _).2.2 fun ⟨x, h, y⟩ => ⟨x, by cases h; rfl, y⟩⟩
  rw [keptAt_set e]
  split_ifs with c
  · subst c
    obtain rfl : k = some x := by simpa [keptAt, e] using h
    rfl
  · exact h

theorem grows_finish (hX : SimLaws X H) {j r} {c : KCanon X} {o}
    (m : May H (simCanon X.kept false lim (.finish j r) c) o) :
    Grows (ks c) (ks o.2) ∧ (o.1.2.isSome → (keptAt (ks o.2) j).isSome) := by
  rcases ks_finish hX m with ⟨e, n⟩ | ⟨a, i, st, k, u, e, -, x, y⟩
  · exact ⟨e ▸ .refl _, by simp [n]⟩
  · rw [x, y, keptAt_set (ks_get e), if_pos rfl]
    exact ⟨grows_set (ks_get e) .., by cases k <;> cases u.1.2 <;> simp⟩
end steps

section worlds
variable (X) (H : ∀ q, R q) (lim : ℕ∞) (D : Head → PMF Bytes) (n m : ℕ) (len : Head → ℕ)

noncomputable abbrev withDevs := unlinkC (simCanon X.kept false lim) D n m
noncomputable abbrev blanksK :=
  withDevs X lim (fun hd => PMF.pure (List.replicate (len hd) 0)) n m

noncomputable def tokD (z : Late X.kept) (j : ℕ) (x : Bytes) (d : X.Dev) : Token :=
  (x, ((z.1.1.head n j).1.bind (z.1.2.tbl.lookup ·)).elim [] fun k =>
    fnAt X.kept H k.2 d (z.1.1.head n j).2.1 x)

open Classical in
noncomputable def lateK : ∀ q : Unlink, Late X.kept → Comp Q R (q.Ans Leak × Late X.kept)
  | .show j, z => if z.1.1.Open n j then
      (fun x => (some (tokD X H n z j x (devAt (ks z.1.2) n j)), shownOne _ z j)) <$>
        coin (D (z.1.1.head n j))
      else .pure (none, z)
  | .challenge j js, z => if ¬ z.1.1.Ready n m j (j :: js) then .pure ([], z) else
      coin (pattern (devAt (ks z.1.2) n) X.one (j :: js)) >>= fun r =>
      (fun xs => (List.zipWith (tokD X H n z j) xs r, asked _ z j js)) <$>
        coin (draws (D (z.1.1.head n j)) (js.length + 1))
  | q, z => (fun o => (o.1, o.2, z.2)) <$> blanksK X lim n m len q z.1

open Classical in
noncomputable def tapedK : ∀ q : Unlink, Late X.kept × Tape → Comp Q R (q.Ans Leak × Late X.kept × Tape)
  | .show j, (z, x) => if z.1.1.Open n j then
      (fun o => (some (tokD X H n z j o.1 (devAt (ks z.1.2) n j)), shownOne _ z j, o.2, x.2)) <$>
        coin (take (D (z.1.1.head n j)) j x.1)
      else .pure (none, z, x)
  | .challenge j js, (z, x) => if ¬ z.1.1.Ready n m j (j :: js) then .pure ([], z, x) else
      coin (pick j js) >>= fun p => coin (patOf (devAt (ks z.1.2) n) X.one (j :: js) p) >>= fun r =>
      (fun o => (List.zipWith (tokD X H n z j) o.1 r, asked _ z j js, o.2, some p.1)) <$>
        coin (takes (D (z.1.1.head n j)) (p.1 :: p.2) x.1)
  | .start k t c, (z, x) => coin (draws (D (z.1.1.refs.getD k none, t, c)) n) >>= fun xs =>
      (fun o => (o.1, (o.2, z.2), x.1 ++ xs, x.2)) <$> blanksK X lim n m len (.start k t c) z.1
  | q, (z, x) => (fun o => (o.1, (o.2, z.2), x)) <$> blanksK X lim n m len q z.1

theorem late_tapedK (hn : 0 < n) (q) (z : Late X.kept) :
    ((lateK X H lim D n m len q z).eval H).bind (fun o => (fill _ D n o.2).map fun x => (o.1, o.2, x)) =
      (fill _ D n z).bind fun x => (tapedK X H lim D n m len q (z, x)).eval H := by
  classical
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [lateK, tapedK]
  · simp only [unlinkC, eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    exact comm_map _ (fill _ D n z) _
  · simp only [unlinkC, eval_map, eval_bind, eval_coin, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, fill, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_singleton, indep_append, PMF.bind_bind, PMF.map_bind, draws_pure]
    rw [PMF.bind_comm]
    congr; funext l
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    congr; funext xs
    exact PMF.bind_comm ..
  · simp only [unlinkC, eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Eq.trans ?_ (comm_map ..)
    congr; funext o
    congr 1
    split_ifs <;> rfl
  · split_ifs
    · have := congrArg (PMF.bind · fun o => (hid z.2).map fun i =>
        ((some (tokD X H n z j o.1 (devAt (ks z.1.2) n j)), shownOne _ z j, o.2, i) : Option Token × _ × Tape))
        (indep_take _ D _ j fun a h => congrArg D (law_at hn z.1.1 j a h))
      simp only [eval_map, eval_coin, fill, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp,
        Function.comp_def] at this ⊢
      refine this.symm.trans ?_
      congr; funext l
      exact PMF.bind_comm ..
    · simp only [eval_pure, PMF.pure_bind]; rfl
  · split_ifs with g
    swap; · simp only [eval_pure, PMF.pure_bind]; rfl
    -- both sides draw the order and the hidden place, then fresh inputs and a fresh tape
    set I := indep D ((z.1.1.sessions.map Prod.fst).flatMap (List.replicate n))
    let K (a : List X.Dev × ℕ) : PMF (List Token × Late X.kept × Tape) :=
      (draws (D (z.1.1.head n j)) (js.length + 1)).bind fun xs => I.map fun l =>
        (List.zipWith (tokD X H n z j) xs a.1, asked _ z j js, l, some a.2)
    have c := congrArg (PMF.bind · K) (pick_pattern (devAt (ks z.1.2) n) X.one j js)
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at c
    simp only [eval_map, eval_bind, eval_coin, fill, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
      PMF.map_comp, Function.comp_def, PMF.bind_const, hid, asked]
    refine Eq.trans ?_ (c.symm.trans ?_)
    · congr; funext r
      conv_rhs => rw [PMF.bind_comm]
      congr; funext xs
      exact PMF.bind_comm ..
    · conv_rhs => rw [PMF.bind_comm]
      refine bind_congr_support _ fun p hp => ?_
      conv_rhs => rw [PMF.bind_comm]
      congr; funext r
      have := congrArg (PMF.map fun o => ((List.zipWith (tokD X H n z j) o.1 r, asked _ z j js, o.2,
          some p.1) : List Token × _ × Tape))
        (indep_takes _ D _ (p.1 :: p.2) fun i hi a h => congrArg D ((law_at hn z.1.1 i a h).trans
          (g.2.2.2 i ((pick_perm hp).subset hi)).2))
      rw [(pick_perm hp).length_eq] at this
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
      exact this.symm

theorem late_invK (q) (z : Late X.kept) (h : z.2.Nodup ∧ (z.2 = [] ∨ m ≤ z.2.length)) (o)
    (ho : May H (lateK X H lim D n m len q z) o) : o.2.2.Nodup ∧ (o.2.2 = [] ∨ m ≤ o.2.2.length) := by
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [lateK, May] at ho
  iterate 3
    rw [eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho; exact h
  · split_ifs at ho
    · rw [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho; exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; exact h
  · split_ifs at ho with c
    · rw [eval_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨_, -, ho⟩ := ho
      rw [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho; exact ⟨c.2.2.1, .inr c.2.1⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; exact h

/-- The hidden place is marked. -/
def HitMark (s : Issued × KCanon X) : Prop := ∃ p, s.1.hidden = some p ∧ devAt (ks s.2) n p ≠ X.one

/-- Accepted sessions, and the one of the hidden place, have their deviations. -/
def Held (s : Issued × KCanon X) : Prop := (∀ j, (s.1.outs j).isSome → (keptAt (ks s.2) j).isSome) ∧
  ∀ p, s.1.hidden = some p → (keptAt (ks s.2) (p / n)).isSome

variable {X H lim D n m len}

theorem devs_step (hX : SimLaws X H) (q) (s : Issued × KCanon X) (o)
    (h : May H (withDevs X lim D n m q s) o) : Grows (ks s.2) (ks o.2.2) ∧
      (Held X n s → Held X n o.2) ∧ (s.1.hidden.isSome → o.2.1.hidden = s.1.hidden) := by
  have keep : ∀ {l l' : Kepts X}, Grows l l' → ∀ j, (keptAt l j).isSome → (keptAt l' j).isSome :=
    fun g j k => by obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 k; rw [g.1 _ _ e]; rfl
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [unlinkC, May] at h
  · rw [eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨u, mu, rfl⟩ := h
    simp only [Held, ks_load mu]; exact ⟨.refl _, id, fun _ => trivial⟩
  · simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨xs, -, u, mu, rfl⟩ := h
    obtain ⟨y, e, z⟩ := ks_start mu
    have g : Grows (ks s.2) (ks u.2) := e ▸ grows_snoc _ z
    exact ⟨g, fun i => ⟨fun j a => keep g _ (i.1 j a), fun p a => keep g _ (i.2 p a)⟩, fun _ => rfl⟩
  · rw [eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨u, mu, rfl⟩ := h
    obtain ⟨g, a⟩ := grows_finish hX mu
    refine ⟨g, fun i => ?_, fun _ => by dsimp only; split_ifs <;> rfl⟩
    dsimp only [Held]
    split_ifs with c
    · refine ⟨fun b x => ?_, fun p a => keep g _ (i.2 p a)⟩
      by_cases e : b = j
      · exact e ▸ a c
      · exact keep g _ (i.1 b (by simpa [e] using x))
    · exact ⟨fun j a => keep g _ (i.1 j a), fun p a => keep g _ (i.2 p a)⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    split_ifs <;> exact ⟨.refl _, id, fun _ => rfl⟩
  · split_ifs at h with c
    · rw [eval_map, eval_coin, PMF.mem_support_map_iff] at h
      obtain ⟨p, mp, rfl⟩ := h
      refine ⟨.refl _, fun i => ⟨i.1, ?_⟩, fun x => by have := c.1; cases e : s.1.hidden <;> simp_all⟩
      rintro _ ⟨⟩
      exact i.1 _ (c.2.2.2 _ ((pick_perm mp).subset (by simp))).1.1
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h
      exact ⟨.refl _, id, fun _ => rfl⟩

theorem HitMark.keeps (hX : SimLaws X H) (q) (s : Issued × KCanon X) (b : HitMark X n s) (o)
    (h : May H (withDevs X lim D n m q s) o) : HitMark X n o.2 := by
  obtain ⟨p, e, d⟩ := b
  obtain ⟨g, -, k⟩ := devs_step hX q s o h
  refine ⟨p, (k (by simp [e])).trans e, ?_⟩
  rwa [g.dev]
  by_contra c
  simp [devAt, Option.not_isSome_iff_eq_none.1 c] at d

open Classical in
noncomputable def hitPot (a : ℝ≥0∞) (n : ℕ) (s : Issued × KCanon X) : ℝ≥0∞ :=
  if s.1.hidden.isSome then (if HitMark X n s then 1 else 0) + (1 - min 1 (devMarks (ks s.2) * a)) else 1

theorem hit_step (hX : SimLaws X H) (hn : 0 < n) (q) (s : Issued × KCanon X) (i : Held X n s) :
    Ex ((withDevs X lim D n m q s).eval H) (fun o => hitPot (n * (m : ℝ≥0∞)⁻¹) n o.2) ≤
      hitPot (n * (m : ℝ≥0∞)⁻¹) n s := by
  classical
  by_cases hd : s.1.hidden.isSome
  · refine ex_le_of_le _ fun o ho => ?_
    obtain ⟨g, -, k⟩ := devs_step hX q s o ho
    have : HitMark X n o.2 → HitMark X n s := fun ⟨p, e, d⟩ =>
      ⟨p, (k hd).symm.trans e, by rwa [g.dev (i.2 p ((k hd).symm.trans e))] at d⟩
    simp only [hitPot, k hd, hd, if_true]
    refine add_le_add ?_ (tsub_le_tsub_left (by gcongr; exact g.2) _)
    split_ifs with a b <;> simp_all
  have same : ∀ q, (∀ o, May H (withDevs X lim D n m q s) o → o.2.1.hidden = s.1.hidden) →
      Ex ((withDevs X lim D n m q s).eval H) (fun o => hitPot (n * (m : ℝ≥0∞)⁻¹) n o.2) ≤
        hitPot (n * (m : ℝ≥0∞)⁻¹) n s := fun q e =>
    ex_le_of_le _ fun o ho => by simp only [hitPot, e o ho, hd]; exact le_rfl
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩
  · refine same _ fun o h => ?_
    simp only [unlinkC, May, eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, rfl⟩ := h; rfl
  · refine same _ fun o h => ?_
    simp only [unlinkC, May, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  · refine same _ fun o h => ?_
    simp only [unlinkC, May, eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, rfl⟩ := h; dsimp only; split_ifs <;> rfl
  · refine same _ fun o h => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    split_ifs <;> rfl
  by_cases c : s.1.Ready n m j (j :: js)
  swap
  · refine same _ fun o h => ?_
    simp only [unlinkC, May, if_pos c] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h; rfl
  simp only [unlinkC, if_neg (not_not.2 c), eval_map, eval_coin, ex_map, hitPot, hd, Option.isSome_some,
    if_true, Bool.false_eq_true, if_false, ex_add, ex_const]
  have p : Pr (pick j js) (fun p => devAt (ks s.2) n p.1 ≠ X.one) ≤
      min 1 (devMarks (ks s.2) * (n * (m : ℝ≥0∞)⁻¹)) := by
    refine le_min (Pr_le_one ..) ((pick_count c.2.2.1 (devAt (ks s.2) n · ≠ X.one)).trans ?_)
    rw [← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul' (Nat.cast_le.2 (places_le hn (c.2.2.1.filter _) _ _ fun p hp => ?_))
      (ENNReal.inv_le_inv.2 (by exact_mod_cast c.2.1))
    have d : devAt (ks s.2) n p ≠ X.one := by simpa using (List.mem_filter.1 hp).2
    unfold devAt keptAt at d
    rcases e : (ks s.2)[p / n]? with _ | _ | ⟨st, _ | x⟩ <;> simp only [e] at d
    iterate 3 exact absurd rfl d
    refine ⟨_, rfl, decide_eq_true ⟨_, rfl, x, rfl, _, ?_, d⟩⟩
    by_contra k
    rcases e' : x[p % n]? with _ | y
    · exact d (by simp [e'])
    · exact k (by simpa [e'] using List.mem_of_getElem? e')
  rw [pr_eq_ex] at p
  refine (add_le_add ((ex_congr _ fun p _ => ?_).le.trans p) le_rfl).trans
    (add_tsub_cancel_of_le (min_le_left ..)).le
  simp [HitMark]

structure TapedK (X : S.ClientSim) (H : ∀ q, R q) (n : ℕ) (s : Issued × KCanon X)
    (w : Late X.kept × Tape) : Prop where
  twin : Twin H s.2 w.1.1.2
  refs : s.1.refs = s.2.refs
  refs' : w.1.1.1.refs = s.1.refs
  heads : w.1.1.1.sessions.map Prod.fst = s.1.sessions.map Prod.fst
  len : s.1.sessions.length = s.2.sessions.length
  len' : w.2.1.length = s.1.sessions.length * n
  size : ∀ x ∈ s.1.sessions, x.2.length = n
  tape : ∀ p ∉ s.1.shown, w.2.1[p]? = s.1.sessions[p / n]?.bind (·.2[p % n]?)
  shown : w.1.1.1.shown = s.1.shown
  outs : ∀ j, (w.1.1.1.outs j).isSome = (s.1.outs j).isSome
  hidden : w.2.2 = s.1.hidden
  flag : w.1.1.1.hidden.isNone = s.1.hidden.isNone
  dead : Dead H (ks s.2)
  given : ∀ j v, s.1.outs j = some v → ∃ a d, info s.2 j = some a ∧ keptAt (ks s.2) j = some d ∧
    d.length = a.2.2.length ∧ v = simOuts X.kept H false a d
  link : ∀ j a, info s.2 j = some a → ∃ ρ pk c,
    s.1.sessions[j]? = some ((some ρ, a.2.1, c), a.2.2) ∧ s.2.tbl.lookup ρ = some (pk, a.1)

variable {s : Issued × KCanon X} {w : Late X.kept × Tape}

theorem TapedK.head (h : TapedK X H n s w) (j) : w.1.1.1.head n j = s.1.head n j := by
  have := congrArg (·.getD (j / n) (default : Head × List Bytes).1) h.heads
  simpa only [List.getD_map, Issued.head] using this

theorem TapedK.open (h : TapedK X H n s w) (j) : w.1.1.1.Open n j ↔ s.1.Open n j := by
  rw [Issued.Open, Issued.Open, h.outs, h.shown]

theorem TapedK.ready (h : TapedK X H n s w) (j js) :
    w.1.1.1.Ready n m j js ↔ s.1.Ready n m j js := by
  simp only [Issued.Ready, h.flag, h.open, h.head]

theorem TapedK.same (h : TapedK X H n s w) : ks w.1.1.2 = ks s.2 := h.twin.xs.symm

theorem TapedK.token (hn : 0 < n) (h : TapedK X H n s w) {i j} (o : s.1.Open n i)
    (e : s.1.head n i = s.1.head n j) : w.2.1[i]? = some (s.1.token n i).1 ∧
      tokD X H n w.1 j (s.1.token n i).1 (devAt (ks w.1.1.2) n i) = s.1.token n i := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 o.1
  obtain ⟨a, d, ha, hd, l, rfl⟩ := h.given _ v hv
  obtain ⟨ρ, pk, c, e1, e2⟩ := h.link _ a ha
  have g : s.1.sessions.getD (i / n) default = ((some ρ, a.2.1, c), a.2.2) := by simp [e1]
  have lt : i % n < a.2.2.length :=
    (Nat.mod_lt i hn).trans_eq (h.size _ (List.mem_of_getElem? e1)).symm
  refine ⟨by rw [h.tape i o.2, e1, Issued.token, g]; simp [lt], ?_⟩
  rw [tokD, h.head, ← e, Issued.token, Issued.head, g, hv, ← h.twin.tbl, h.same, devAt, hd]
  have lt' := l ▸ lt
  simp only [Option.bind_some, e2, Option.elim, Option.getD_some, simOuts, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt']
  erw [List.getElem?_eq_getElem (l := a.2.2.zip d) (by simp; omega)]
  simp

theorem taped_stepK (hn : 0 < n) (hX : SimLaws X H)
    (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) (q) (s w) (h : TapedK X H n s w) :
    Lift (fun o o' => HitMark X n o.2 ∨ (o.1 = o'.1 ∧ TapedK X H n o.2 o'.2)) 0
      ((withDevs X lim D n m q s).eval H) ((tapedK X H lim D n m len q w).eval H) := by
  classical
  obtain ⟨u, c⟩ := s
  obtain ⟨⟨⟨u', c'⟩, cand⟩, tape, hd⟩ := w
  rcases q with l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩ <;> simp only [unlinkC, tapedK]
  · simp only [eval_map, PMF.map_comp]
    refine Lift.map_iff ((twin_load l h.twin).mono_support ?_)
    rintro o mo o' - ⟨e, tw, e1, e2, e3⟩
    have gi : ∀ j, info o.2 j = info c j := fun j => by rw [info, e2]; rfl
    have gk : ks o.2 = ks c := ks_load mo
    have tb : c.tbl <+: o.2.tbl := by
      cases l <;> simp only [simCanon, canon] at mo
      · rw [eval_map, PMF.mem_support_map_iff] at mo
        obtain ⟨_, -, rfl⟩ := mo; simp
      · split_ifs at mo
        · rw [eval_map, PMF.mem_support_map_iff] at mo
          obtain ⟨_, -, rfl⟩ := mo; simp
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 mo; simp
    refine .inr ⟨e, { h with
      twin := tw, refs := by rw [e1, ← h.refs], refs' := by simp [← e, show u'.refs = u.refs from h.refs']
      len := e2 ▸ h.len, dead := gk ▸ h.dead
      given := fun j v x => by simpa only [Function.comp, gi, gk] using h.given j v x
      link := fun j a x => ?_ }⟩
    obtain ⟨ρ, pk, y, a1, a2⟩ := h.link j a (gi j ▸ x)
    obtain ⟨ex, tb⟩ := tb
    exact ⟨ρ, pk, y, a1, tb ▸ lookup_append_of a2⟩
  · have hr : u'.refs = u.refs := h.refs'
    simp only [eval_bind, eval_coin, eval_map, PMF.pure_bind, PMF.map_comp, draws_pure, hr]
    refine Lift.bind_same _ fun xs mx => ?_
    obtain ⟨d1, d2⟩ := length_draws _ mx
    refine Lift.map_iff ((twin_start hX.kept (k := k) (k' := k) (t := t) (xs := xs) h.twin (h.twin.key rfl)
      (by simpa [SameLengths, List.eq_replicate_iff, d1] using fun y my => hD _ y (d2 y my))).mono_support
      ?_)
    rintro o mo o' - ⟨e, tw, st, st'⟩
    obtain ⟨l1, i1, i2⟩ := st.info
    obtain ⟨y0, gk, y1⟩ := ks_start mo
    have hl := h.len; have hl' := h.len'
    dsimp only at hl hl'
    refine .inr ⟨e, { h with
      twin := tw, refs := h.refs.trans st.1.symm, refs' := rfl, heads := by simp [← h.heads]
      len := by simp [l1, hl], len' := by simp [hl', d1, add_mul], tape := fun j nj => ?_
      size := fun y my => (List.mem_append.1 my).elim (h.size y) fun e => by
        rw [List.mem_singleton.1 e]; exact d1
      dead := fun a ma => (List.mem_append.1 (gk ▸ ma :)).elim (h.dead a) fun e k => by
        simp [y1 a (List.mem_singleton.1 e).symm] at k
      given := fun j v y => (h.given j v y).imp fun a => .imp fun d p =>
        ⟨st.keeps _ _ p.1, (gk ▸ grows_snoc _ y1 :
          Grows (ks c) (ks o.2)).1 _ _ p.2.1, p.2.2⟩
      link := fun j a y => ?_ }⟩
    · have := h.tape j nj
      have dm := Nat.div_add_mod' j n
      have ml := Nat.mod_lt j hn
      simp only [Function.comp, List.getElem?_append, hl', Nat.div_lt_iff_lt_mul hn] at this ⊢
      split_ifs with g
      · exact this
      · have : u.sessions.length ≤ j / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le this
        rw [hr, add_mul] at dm
        rw [hr, Nat.add_sub_cancel_left]
        cases r with
        | zero => rw [show j - u.sessions.length * n = j % n by omega]; rfl
        | succ r => rw [List.getElem?_eq_none (by rw [add_mul r] at dm; omega)]; rfl
    · by_cases ej : j = c.sessions.length
      · subst ej
        obtain ⟨k1, k2⟩ := i2 a y
        obtain ⟨y, k1, ey⟩ := Option.map_eq_some_iff.1 k1
        obtain ⟨ρ, k0, k1⟩ := Option.bind_eq_some_iff.1 k1
        refine ⟨ρ, y.1, x, ?_, by rw [st.2.1, ← ey]; exact k1⟩
        have := h.refs
        dsimp only at this
        simp only [← hl, List.getElem?_concat_length, k2, this, k0]
      · obtain ⟨ρ, pk, z, a1, a2⟩ := h.link j a (i1 j ej ▸ y)
        exact ⟨ρ, pk, z, by
          dsimp only
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a1).1]; exact a1,
          by rw [st.2.1]; exact a2⟩
  · simp only [eval_map, PMF.map_comp]
    refine Lift.map_iff ((twin_finish hX.kept j r h.twin).mono_support ?_)
    rintro o mo o' - ⟨e1, e2, tw, f, -⟩
    obtain ⟨f1, f2, f3, f4, -⟩ := f
    have lk := fun j a x => f2 ▸ h.link j a (f4 j ▸ x)
    have gr := (grows_finish hX mo).1
    have ex : ∀ i v, u.outs i = some v → ∃ a d, info o.2 i = some a ∧ keptAt (ks o.2) i = some d ∧
        d.length = a.2.2.length ∧ v = simOuts X.kept H false a d := fun i v y =>
      (h.given i v y).imp fun a => .imp fun d p => ⟨(f4 i).trans p.1, gr.1 _ _ p.2.1, p.2.2⟩
    have dd : Dead H (ks o.2) := by
      rcases ks_finish hX mo with ⟨e, -⟩ | ⟨a, i, st, k, v, e, mv, y, -⟩
      · exact e ▸ h.dead
      · intro z mz
        rcases List.mem_or_eq_of_mem_set (y ▸ mz :) with mz | mz
        · exact h.dead z mz
        · cases mz; exact fun _ r' _ _ m' => hX.once st r v.1 v.2 mv r' _ _ m'
    refine .inr ⟨by simp [e1, e2], ?_⟩
    simp only [Function.comp, ← e2]
    split_ifs with g
    · refine { h with
        twin := tw, refs := h.refs.trans f1.symm, len := h.len.trans f3.symm, link := lk, dead := dd
        outs := fun i => ?_, given := fun i v hv => ?_ }
      · by_cases ei : i = j
        · simp [ei, e2]
        · simpa [ei] using h.outs i
      · by_cases ei : i = j
        swap; · exact ex i v (by simpa [ei] using hv)
        subst ei
        have hv : o.1.2 = some v := by simpa using hv
        rcases ks_finish hX mo with ⟨-, e⟩ | ⟨a, b, st, k, ⟨⟨l, d⟩, st'⟩, e, mv, y, z⟩
        · simp [e] at hv
        obtain ⟨d, rfl, rfl⟩ := Option.map_eq_some_iff.1 (z.symm.trans hv)
        obtain rfl : k = none := by
          by_contra c
          cases h.dead _ (List.mem_of_getElem? (ks_get e)) (Option.isSome_iff_ne_none.2 c) r _ _ mv
        refine ⟨b, d, (f4 i).trans (by simp only [info]; erw [e]; rfl),
          by rw [y, keptAt_set (ks_get e), if_pos rfl]; rfl, ?_, rfl⟩
        refine h.twin.fine _ (List.mem_of_getElem? e) r l d (st', some d) ?_
        simp only [May, ClientSim.kept, eval_map]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, mv, rfl⟩
    · exact { h with
        twin := tw, refs := h.refs.trans f1.symm, len := h.len.trans f3.symm, link := lk, given := ex
        dead := dd }
  · have := h.open j
    dsimp only at this
    simp only [this]
    split_ifs with g
    · obtain ⟨t1, t2⟩ := h.token hn (j := j) g rfl
      refine Lift.of_forall fun a ha b hb => ?_
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      rw [eval_map, eval_coin, PMF.mem_support_map_iff] at hb
      obtain ⟨o, mo, rfl⟩ := hb
      obtain ⟨o1, o2, o3⟩ := mem_take t1 mo
      refine .inr ⟨by rw [o1, t2], { h with
        len' := o2.trans h.len', shown := congrArg (j :: ·) h.shown, tape := fun i ni => ?_ }⟩
      simp only [List.mem_cons, not_or] at ni
      exact (o3 i ni.1).trans (h.tape i ni.2)
    · exact Lift.pure (.inr ⟨rfl, h⟩)
  · have := h.ready (m := m) j (j :: js)
    dsimp only at this
    simp only [this]
    split_ifs with g
    · simp only [eval_bind, eval_coin, eval_map]
      refine Lift.bind_same _ fun p mp => Lift.of_forall fun a ha b hb => ?_
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      by_cases mk : devAt (ks c') n p.1 = X.one
      swap; · exact .inl ⟨p.1, rfl, (h.same ▸ mk :)⟩
      rw [patOf, if_pos mk, PMF.pure_bind] at hb
      obtain ⟨o, mo, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      have pp := pick_perm mp
      have tk := fun i hi => h.token hn (g.2.2.2 i (pp.subset hi)).1 (g.2.2.2 i (pp.subset hi)).2
      obtain ⟨o1, o2, o3⟩ := mem_takes (pp.nodup_iff.2 g.2.2.1) (fun i => (u.token n i).1)
        (fun i hi => (tk i hi).1) mo
      refine .inr ⟨?_, { h with
        len' := o2.trans h.len', shown := congrArg (j :: js ++ ·) h.shown, tape := fun i ni => ?_
        hidden := rfl, flag := rfl }⟩
      · rw [o1, List.zipWith_map, List.zipWith_self]
        exact List.map_congr_left fun i hi => (tk i hi).2.symm
      · rw [List.mem_append, not_or] at ni
        exact (o3 i fun c => ni.1 (pp.subset c)).trans (h.tape i ni.2)
    · exact Lift.pure (.inr ⟨rfl, h⟩)
end worlds

theorem serve_potential {G τ} {RG : G → Type} {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)
    {h : ∀ q, σ → Comp Q R (RG q × σ)} (φ : σ → ℝ≥0∞) (I : σ → Prop)
    (hI : ∀ q s, I s → ∀ o, May H (h q s) o → I o.2)
    (step : ∀ q s, I s → Ex ((h q s).eval H) (fun o => φ o.2) ≤ φ s) (A : M.Adv G RG α) {s} (hs : I s) :
    Ex ((M.at H e t).run (serve (M := M) h A s)) (fun o => φ o.2) ≤ φ s := by
  have e1 : ∀ q s u, exec (M := M.at H e t) (fun q s => hon (h q s)) (.inr q) (s, u) =
      ((h q s).eval H).map fun o => (o.1, o.2, u) := fun q s u =>
    (congrArg _ (at_hon' H e t (h q s) u)).trans (PMF.map_comp ..)
  have := run_potential (w := fun _ => 0) (ε := 0) (h := exec (M := M.at H e t) fun q s => hon (h q s))
    (fun s => φ s.1) (fun s => I s.1) ?_ ?_ (Cost.zero A) (s, t) hs
  · simp only [serve_at H e t, serve_eq_drive, at_run]
    simp only [run_drive (M := M.at H e t), ex_map]
    simpa using this
  · rintro (q | q) ⟨s, u⟩ i o ho
    · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact i
    · rw [e1] at ho
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact hI q s i x hx
  · rintro (q | q) ⟨s, u⟩ i
    · simp only [exec, ex_map, ex_const]; exact le_self_add
    · rw [e1, ex_map]; exact (step q s i).trans le_self_add

theorem pr_flips (c : M.Prog α) (f : α → ℝ≥0∞) :
    Pr (M.run (c >>= fun a => coin (flip (f a)))) (· = true) = Ex (M.run c) fun a => min 1 (f a) := by
  simp only [Model.run, run_bind, PMF.map_bind, pr_bind_ex, ex_bind, ex_map, run_coin, PMF.map_comp,
    Pr_map, Function.comp_def, pr_flip]

/-- In the world with deviations, the hidden place is named with probability at most `1/m`, plus the mean of
`n/m` times the number of marked sessions, capped at 1. -/
theorem unlink_marked (hM : M.Pointwise ok) (hX : ∀ H, ok H → SimLaws X H) {D : Head → PMF Bytes}
    {len : Head → ℕ} (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) {n} (hn : 0 < n)
    (lim : ℕ∞) (m : ℕ) (A : M.Adv Unlink (Unlink.Ans Leak) ℕ) :
    Pr (M.run (serve (withDevs X lim D n m) A ({}, {}))) (fun o => o.2.1.hidden = some o.1) ≤
      Ex (M.run (serve (withDevs X lim D n m) A ({}, {})))
        (fun o => min 1 (devMarks (ks o.2.2) * (n * (m : ℝ≥0∞)⁻¹))) + (m : ℝ≥0∞)⁻¹ := by
  classical
  rw [← pr_flips]
  refine hM.pr_le fun H o τ e t => ?_
  erw [pr_flips (M := M.at H e t)]
  have l := serve_until_bad e t (TapedK X H n) (HitMark X n) (fun _ => False)
    (HitMark.keeps (lim := lim) (D := D) (m := m) (hX H o)) (by simp)
    (fun q s w h _ _ => (taped_stepK hn (hX H o) hD q s w h).mono (by tauto) le_rfl) A
    (s := ({}, {})) (s' := ((({}, {}), []), [], none))
    ⟨.init, rfl, rfl, rfl, rfl, by simp, by simp, by simp, rfl, by simp, rfl, rfl,
      fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => by simp [info] at h⟩
  rw [← serve_at, ← serve_at] at l
  refine (Pr_mono _ (F := fun o => HitMark X n o.2 ∨ (o.2.1.hidden = some o.1 ∧ ¬ HitMark X n o.2))
    fun _ _ _ => by tauto).trans ((Pr_or ..).trans (add_le_add ?_ ?_))
  · have p := serve_potential e t (hitPot (n * (m : ℝ≥0∞)⁻¹) n) (Held X n)
      (fun q s i x h => (devs_step (lim := lim) (D := D) (m := m) (hX H o) q s x h).2.1 i)
      (hit_step (hX H o) hn) A (s := ({}, {})) ⟨by simp, by simp⟩
    generalize (M.at H e t).run (serve (M := M) (withDevs X lim D n m) A ({}, {})) = P at p ⊢
    have fin : Ex P (fun o => 1 - min 1 (devMarks (ks o.2.2) * (n * (m : ℝ≥0∞)⁻¹))) ≠ ⊤ :=
      ne_top_of_le_ne_top one_ne_top (ex_le_of_le _ fun _ _ => tsub_le_self)
    rw [← ENNReal.add_le_add_iff_right fin, pr_eq_ex, ← ex_add, ← ex_add]
    refine ((ex_mono _ fun a _ => ?_).trans p).trans (le_of_eq ?_)
    · unfold hitPot
      split_ifs with x y z
      · exact le_rfl
      · obtain ⟨_, x, -⟩ := x; simp [x] at y
      · exact le_rfl
      · simp
    · simp only [add_tsub_cancel_of_le (min_le_left (1 : ℝ≥0∞) _), ex_const]; simp [hitPot]
  refine (l.pr_le (E' := fun o => o.2.2.2 = some o.1) ?_).trans ?_
  · rintro a b (x | x | ⟨x, y⟩) z
    exacts [absurd x z.2, x.elim, by rw [y.hidden, ← x]; exact z.1]
  have k := serve_kernel e t (fill _ D n) (late_tapedK X H lim D n m len hn) A (({}, {}), [])
  rw [show fill X.kept D n (({}, {}), []) = PMF.pure ([], none) by simp [fill, indep, hid, PMF.pure_map],
    PMF.pure_bind] at k
  rw [add_zero, ← k]
  refine Pr_bind_le _ _ _ fun a ha => ?_
  rw [Pr_map, fill]
  refine Pr_bind_le _ _ _ fun _ _ => ?_
  rw [Pr_map]
  exact hid_le m (serve_inv e t (fun z : Late X.kept => z.2.Nodup ∧ (z.2 = [] ∨ m ≤ z.2.length))
    (late_invK X H lim D n m len) A (by simp) a (serve_at H e t _ A _ ▸ ha)) a.1

theorem kept_eq (hM : M.Pointwise ok) (lim) (A : Env M Leak α) :
    (S.simulated X.kept false).withClients lim A = (S.simulated X false).withClients lim A := by
  refine map_eq hM (fun _ (s : KeptClients X) (s' : S.PlainClients X) => s' =
    { s with sessions := s.sessions.map (Option.map (Prod.map id fun o => (o.1, o.2.1))) })
    (fun H _ q s _ e => e ▸ (S.client_step (S.simulated X.kept false).blind
      (S.simulated X.kept false).finalize (S.simulated X false).blind (S.simulated X false).finalize
      (fun o => (o.1, o.2.1)) (fun _ => False) H lim ?_ ?_ q s).mono
        (fun _ _ x => x.resolve_left fun ⟨_, _, y⟩ => y) le_rfl) A
    (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
  · intro k t x
    simp only [simulated, Functor.map_map]
    congr 1; funext o; rcases o with ⟨l, _ | o⟩ <;> rfl
  · rintro ⟨b, st, fl⟩ r
    simp only [simulated, bind_map_left, eval_bind]
    refine Lift.bind_same _ fun o _ => ?_
    rcases o with ⟨⟨l, _ | d⟩, st'⟩
    · exact Lift.pure (.inr ⟨rfl, rfl⟩)
    simp only [eval_bind]
    exact Lift.bind_same _ fun _ _ => Lift.pure (.inr ⟨rfl, rfl⟩)

theorem kept_canon (hM : M.Pointwise ok) (lim) (A : Env M Leak α) :
    (S.simulated X false).withCanon lim A =
      M.run (Prod.fst <$> serve (simCanon X.kept false lim) A {}) :=
  (withCanon_eq hM ..).trans ((kept_eq hM ..).symm.trans
    (withCanon_eq (S := S.simulated X.kept false) hM ..).symm)

theorem kept_marks (hM : M.Pointwise ok) (lim) (A : Env M Leak α) (f : Kepts X → ℝ≥0∞) :
    Ex (M.run (serve (simCanon X.kept false lim) A {})) (fun o => f (ks o.2)) =
      Ex (M.run (serve ((S.simulated X.kept false).clients lim)
        (Prod.fst <$> wrap S.unshort A ([], [], 0)) {})) fun o => f (kepts o.2.sessions) := by
  have := congrArg (Ex · f) (serve_canon (S.simulated X.kept false) hM lim A fun _ l => kepts (X := X) l)
  simp only [run_map', ex_map] at this
  exact this

theorem serve_unlink' {β} (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ)) (D n m)
    (A : M.Adv Unlink (Unlink.Ans Leak) α) (s : σ) (f : σ → β) :
    (fun o => f o.2) <$> serve h (wrap (unlink D n m) A {}) s =
      (fun o => f o.2.2) <$> serve (unlinkC h D n m) A ({}, s) := by
  rw [serve_wrap_of _ h (unlinkC h D n m)]
  · simp
  · rintro (l | ⟨k, t, x⟩ | ⟨j, r⟩ | j | ⟨j, js⟩) s <;> simp only [unlink, unlinkC, loadRef]
    · simp
    · simp
    · simp
    · split_ifs <;> rfl
    · split_ifs
      · simp
      · rfl

variable {D : Head → PMF Bytes} {len : Head → ℕ}
  (hD : ∀ hd, ∀ x ∈ (D hd).support, x.length = len hd) {m qH qL qS qF : ℕ}
include hD

/-- **UNLINK**, with the gain from errors divided by `m`. -/
theorem ClientHyp.unlink_tight {good cL cB cF cV εs εk ε δ}
    (h : ClientHyp S X M ok good cL cB cF cV εs εk) (hn : 0 < S.nOut)
    {A : M.Adv Unlink (Unlink.Ans Leak) ℕ} (hH : Model.Hashes A qH)
    (hL : Calls A Unlink.wLoad qL) (hS : Calls A Unlink.wStart qS) (hF : Calls A Unlink.wFinish qF)
    (d : S.CountCore X M ε δ) (lim : ℕ) :
    S.unlinkProb lim D m A ≤ (1 + S.nOut * (lim * ε)) / m + (ClientHyp.key εk cL cB cF qH qL qS qF +
      εs (qH + cL * qL) qL qS qF + δ (qH + cL * qL) qF) := by
  have b := envBound_unlink (D := D) (n := S.nOut) (m := m) hH hL hS hF
  have c := (h.close_sim (b.map fun o => decide (o.2.hidden = some o.1)) lim (· = true)).1
  rw [pr_true_eq, kept_canon h.avg, serve_unlink, run_map', Pr_map] at c
  simp only [decide_eq_true_eq] at c
  have u := unlink_marked h.avg (fun H o => (h.sim H o).1) hD hn lim m A
  have k := d _ _ lim _ _ _ _ (S.nOut * (m : ℝ≥0∞)⁻¹) 
    ((S.envBound_unshort b h.costs.stored ([], [], 0)).map Prod.fst)
  rw [← kept_marks h.avg lim _ fun l => min 1 (devMarks l * (S.nOut * (m : ℝ≥0∞)⁻¹))] at k
  have e := congrArg (fun c => Ex (M.run c) fun l => min 1 (devMarks l * (S.nOut * (m : ℝ≥0∞)⁻¹)))
    (serve_unlink' (simCanon X.kept false lim) D S.nOut m A {} ks)
  simp only [run_map', ex_map] at e
  refine c.trans ((add_le_add (u.trans (add_le_add (e.symm.trans_le k) le_rfl)) le_rfl).trans
    (le_of_eq ?_))
  rw [div_eq_mul_inv]; ring

end Sylvanite.Final.Scheme
