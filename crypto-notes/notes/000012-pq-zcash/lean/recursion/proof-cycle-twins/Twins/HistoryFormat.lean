import Twins.HistoryDefinitions
import Twins.LazyProbability
import Twins.ProofReadout
/-! History format: budget, order, read-out. -/
open Classical
namespace LazyTwins.HSys
open Sys
variable {T : Ty} {U : HTy} {H : HSys T U} {S : Sys T} {D D' : L T}
theorem parse_enc (F : H.Form S) {k b c} (h : H.enc k b = some c) : H.parse c = some (k, b) := by
  have e : ∃ e : U.K × U.B, H.enc e.1 e.2 = some c := ⟨(k, b), h⟩
  rw [parse, dif_pos e]; exact congrArg _ (F.inj _ _ _ _ _ e.choose_spec h)
theorem enc_parse {c e} (h : H.parse c = some e) : H.enc e.1 e.2 = some c := by
  unfold parse at h; split_ifs at h with x; cases h; exact x.choose_spec
/-- the entry (k, b) is logged with value v -/
def Has (H : HSys T U) (D : L T) (k : U.K) (b : U.B) (v : T.V) : Prop := ∃ c, (c, v) ∈ D ∧ H.parse c = some (k, b)
theorem Has.mono {k b v} (s : D ⊆ D') (h : H.Has D k b v) : H.Has D' k b v := let ⟨c, a, e⟩ := h; ⟨c, s a, e⟩
theorem ask_has (F : H.Form S) {k b v} (h : run (get D) (H.ask k b) = some v) : H.Has D k b v := by
  unfold ask at h; split at h
  · rename_i c x; exact ⟨c, get_mem (by simpa using h), parse_enc F x⟩
  · cases h
theorem find_some {x e} (h : H.find S D x = some e) : H.Has D x.1 e.1 e.2 ∧ S.dg e.2 = x.2 := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    unfold find at h; split_ifs at h with i
    · obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [a] at i
      exact ⟨⟨_, List.mem_cons_self, by rw [a, ← Option.some.inj i.1]⟩, i.2⟩
    · exact ⟨(ih h).1.mono (List.subset_cons_self _ _), (ih h).2⟩
/-- the lookup of a logged entry, in a history format -/
theorem Has.find (h : Free (H.Clash S) D) {k b v} (m : H.Has D k b v) : H.find S D (k, S.dg v) = some (b, v) := by
  obtain ⟨c, m, e⟩ := m
  induction D with
  | nil => cases m
  | cons p D ih =>
    rcases List.mem_cons.1 m with rfl | m
    · simp [HSys.find, e]
    · unfold HSys.find; rw [if_neg fun i => h.2.1 ⟨_, m, ?_⟩]
      · exact ih h.tail m
      · obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 i.1
        simp [bar, e, a, i.2]
/-- look-ups under the names of entries in Y agree on D and D' -/
structure Agree (H : HSys T U) (S : Sys T) (D D' : L T) (Y : U.K → U.B → Prop) : Prop where
  eq : ∀ k b j g, Y k b → H.wn k b j = some g → H.find S D' (j, g) = H.find S D (j, g)
  rc : ∀ n b, Y (H.stp n) b → H.ls = some n → H.rcd S D' (H.lam b) = H.rcd S D (H.lam b)
  up : ∀ k b v, H.Has D k b v → Y k b
section
variable {Y} (A : H.Agree S D D' Y)
include A
theorem Agree.walk {k b} (r) (y : Y k b) : H.walk S D' k b r = H.walk S D k b r := by
  induction r generalizing k b with
  | nil => rfl
  | cons j r ih =>
    unfold HSys.walk
    refine Option.bind_congr fun g e => ?_
    rw [A.eq _ _ _ _ y e]
    exact Option.bind_congr fun x f => by rw [ih (A.up _ _ _ (find_some f).1)]
theorem Agree.side {n b} (y : Y (H.stp n) b) : H.side S D' n b = H.side S D n b := by
  unfold HSys.side
  simp only [fun r => A.walk r y]
  split_ifs with e
  · rw [A.rc _ _ y e]
  · rfl
theorem Agree.pre {n b} (y : Y (H.stp n) b) : H.pre S D' n b = H.pre S D n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    unfold HSys.pre
    refine Option.bind_congr fun g e => ?_
    rw [A.eq _ _ _ _ y e]
    exact Option.bind_congr fun x f => by
      have := A.up _ _ _ (find_some f).1
      rw [ih this, A.side this]
end
theorem agree_one (F : H.Form S) {c v} (h : ¬ H.Clash S D c v) :
    H.Agree S D ((c, v) :: D) fun k b => ∃ w, H.Has ((c, v) :: D) k b w := by
  refine ⟨fun k b j g ⟨w, z, m, e⟩ x => ?_, fun n b ⟨w, z, m, e⟩ x => ?_,
    fun k b w m => ⟨w, m.mono (List.subset_cons_self _ _)⟩⟩
  · have ne : k ≠ j := fun q => (F.low _ _ _ _ x).ne' (by rw [q])
    rw [find, if_neg]
    rintro ⟨i1, i2⟩
    obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 i1
    rcases List.mem_cons.1 m with q | m
    · cases q; rw [a] at e; cases e; exact ne rfl
    · exact h ⟨_, m, by simp [bar, e, a, ne, x, i2]⟩
  · unfold rcd
    rw [Sys.find, if_neg]
    intro i
    obtain ⟨i1, i2⟩ := Prod.mk.inj i
    have a : H.parse c = none := by
      cases a : H.parse c with
      | none => rfl
      | some y => exact absurd i1 (F.apart _ _ _ (enc_parse a))
    rcases List.mem_cons.1 m with q | m
    · cases q; rw [a] at e; cases e
    · exact h ⟨_, m, by simp [bar, e, a, i1, i2, x]⟩
theorem agree_suf (F : H.Form S) (h : Free (H.Clash S) D') (s : D <:+ D') : H.Agree S D D' fun k b => ∃ w, H.Has D k b w := by
  obtain ⟨E, rfl⟩ := s
  induction E with
  | nil => exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ w m => ⟨w, m⟩⟩
  | cons p E ih =>
    have A := agree_one F h.2.1
    have B := ih h.tail
    have u : ∀ {k b}, (∃ w, H.Has D k b w) → ∃ w, H.Has ((p.1, p.2) :: (E ++ D)) k b w := fun ⟨w, m⟩ =>
      ⟨w, m.mono fun _ x => List.mem_cons_of_mem _ (List.mem_append_right _ x)⟩
    exact ⟨fun k b j g y x => (A.eq k b j g (u y) x).trans (B.eq k b j g y x),
      fun n b y x => (A.rc n b (u y) x).trans (B.rc n b y x), B.up⟩
/-- the reading of a logged cell is the reading at its first call -/
theorem agree_at (F : H.Form S) (h : Free (H.Clash S) D) {c v} (m : (c, v) ∈ D) :
    H.Agree S (older D c) D fun k b => ∃ w, H.Has ((c, v) :: older D c) k b w := by
  have A := agree_one F (h.at m)
  have B := agree_suf F h (older_cons (h.get m))
  exact ⟨fun k b j g y x => (B.eq k b j g y x).trans (A.eq k b j g y x),
    fun n b y x => (B.rc n b y x).trans (A.rc n b y x), A.up⟩
theorem freeClash (h : Free (H.Ev S) D) : Free (H.Clash S) D := h.mono fun _ _ _ => .inl
theorem tab_fixed (F : H.Form S) (h : Free (H.Clash S) D') (s : D <:+ D') {c w} (a : H.tab S D c = some w) :
    H.tab S D' c = some w := by
  simp only [tab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at a ⊢
  obtain ⟨b, a1, v, a2, t, a3, rfl⟩ := a
  have A := agree_suf F h s
  exact ⟨b, a1, v, run_mono (h.get_mono s) a2, t, (A.pre ⟨v, ask_has F a2⟩).trans a3, by rw [A.side ⟨v, ask_has F a2⟩]⟩
/-- a clear transcript with its side readings -/
noncomputable def deco (H : HSys T U) (S : Sys T) (D : L T) : HCt T U → HTr T U
  | [] => []
  | r :: t => (r.1, H.side S D t.length r.1, r.2) :: deco H S D t
theorem deco_clear (t) : (H.deco S D t).map (fun r => (r.1, r.2.2)) = t := by
  induction t with
  | nil => rfl
  | cons r t ih => simp [deco, ih]
theorem deco_len (t) : (H.deco S D t).length = t.length := by simpa using congrArg List.length (deco_clear (H := H) t)
theorem deco_nth (t n) : nth (H.deco S D t) n = (nth t n).map fun r => (r.1, H.side S D n r.1, r.2) := by
  induction t with
  | nil => rfl
  | cons r t ih => simp only [deco, nth, deco_len]; split_ifs with e <;> simp [e, ih]
theorem chain_rd (F : H.Form S) (h : Free (H.Ev S) D) {bs t} (a : run (get D) (H.chain S bs) = some t) :
    t.map (·.1) = bs ∧ H.NoBad (H.deco S D t) ∧ ∀ r t', t = r :: t' →
      run (get D) (H.ask (H.stp t'.length) r.1) = some r.2 ∧ H.pre S D t'.length r.1 = some (H.deco S D t') := by
  induction bs generalizing t with
  | nil => cases a; exact ⟨rfl, trivial, fun _ _ e => nomatch e⟩
  | cons b bs ih =>
    simp only [chain, run_bind_some, run_test, run_ret, Option.some.injEq] at a
    obtain ⟨t, a1, -, a2, v, a3, rfl⟩ := a
    obtain ⟨rfl, i2, i3⟩ := ih a1
    rw [List.length_map] at a2 a3
    have p : H.pre S D t.length b = some (H.deco S D t) := by
      cases t with
      | nil => rfl
      | cons r t =>
        obtain ⟨j1, j2⟩ := i3 r t rfl
        have := a2 r rfl
        simp only [List.length_cons, Nat.add_sub_cancel] at this
        simp [pre, this, (ask_has F j1).find (freeClash h), j2, deco]
    refine ⟨rfl, ⟨fun x => ?_, i2⟩, by rintro _ _ ⟨⟩; exact ⟨a3, p⟩⟩
    obtain ⟨c, m, e⟩ := ask_has F a3
    have A := agree_at F (freeClash h) m
    have y : ∃ w, H.Has ((c, v) :: older D c) (H.stp t.length) b w := ⟨v, c, List.mem_cons_self, e⟩
    exact h.at m (.inr ⟨_, _, e, _, (A.pre y).symm.trans p, A.side y ▸ x⟩)
theorem down_walk (F : H.Form S) (h : Free (H.Clash S) D) {k b r es} (a : run (get D) (H.down S k b r es) = some ()) :
    H.walk S D k b r = some es := by
  induction r generalizing k b es with
  | nil => cases es <;> first | rfl | cases a
  | cons j r ih =>
    cases es with
    | nil => cases a
    | cons e es =>
      simp only [down, run_bind_some, run_test] at a
      obtain ⟨v, a1, -, a2, a3⟩ := a
      simp [walk, a2, (ask_has F a1).find h, ih a3]
theorem nth_lt {α} {l : List α} {n} (h : n < l.length) : ∃ a, nth l n = some a := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    unfold nth; split_ifs with e
    exacts [⟨a, rfl⟩, ih (by simp at h; omega)]
/-- **Readout in a history format.** In a full twin the record under λ is logged and v0 is true. -/
theorem readout (Z : H.Sound S) (h : Free (H.Ev S) D) {c t} (a : run (get D) (H.ver S c) = some t)
    (r : ∀ l ∈ H.link c t, ∃ R ∈ H.rcd S D l.lam, l.v0 = S.ev R l.xi) :
    ∃ w ∈ H.tab S D c, H.valid c.x w ∧ (H.ls ≠ none → ∃ l ∈ H.link c t, H.rcd S D l.lam = some (H.Lam w)) := by
  have F := Z.toForm
  simp only [ver, run_bind_some, run_test, run_each, run_ret, Option.some.injEq] at a
  obtain ⟨-, a1, t', a2, -, a3, -, a4, rfl⟩ := a
  obtain ⟨e, nb, i⟩ := chain_rd F h a2
  have l : t'.length = H.len + 1 := by rw [← a1, ← e, List.length_map]
  have k : H.ls ≠ none → ∃ x ∈ H.link c t', x.xi = H.xi t' ∧ x.v0 = c.v0 ∧
      (H.ls.bind (nth (H.deco S D t'))).bind (·.2.1.1) = H.rcd S D x.lam := fun n => by
    obtain ⟨n, e'⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨y, hy⟩ := nth_lt (l := t') (n := n) (by have := F.ls n e'; omega)
    exact ⟨⟨H.hid, H.lam y.1, H.xi t', c.v0⟩, by simp [link, e', ← e, nth_map, hy], rfl, rfl, by simp [e', deco_nth, hy, side]⟩
  have := Z.HProof c.x (H.deco S D t') c.v0
  simp only [deco_clear, deco_len] at this
  obtain ⟨v1, v2⟩ := this l (by
    convert a4 using 1
    refine List.map_congr_left fun q hq => ?_
    have := a3 q hq
    rw [← e, nth_map] at this
    rw [deco_nth]
    cases g : nth t' q.1 with
    | none => simp [g] at this
    | some y =>
      simp only [g, Option.map_some] at this
      simp [side, down_walk F (freeClash h) this]) (fun n => by
    obtain ⟨x, x1, x2, x3, x4⟩ := k n
    obtain ⟨R, r1, r2⟩ := r x x1
    rw [x4, r1, ← x2, ← x3, r2]; rfl) nb
  refine ⟨_, ?_, v1, fun n => let ⟨x, x1, _, _, x4⟩ := k n; ⟨x, x1, x4.symm.trans (v2 n)⟩⟩
  cases t' with
  | nil => cases l
  | cons y t' =>
    obtain ⟨i1, i2⟩ := i y t' rfl
    rw [Nat.succ.inj l] at i1 i2
    simp [tab, ← e, i1, i2, deco, Nat.succ.inj l]
/-- **The history term of the event bound**: Q ε + Q² p / 2, alone. -/
theorem budget [Fintype T.V] [Nonempty T.V] (F : H.Form S) {p ε : ℝ} (dg : ∀ g, dens (fun v => S.dg v = g) ≤ p)
    (e0 : 0 ≤ ε) (bad : ∀ t b x, dens (H.bad t b x) ≤ ε) {α} (P : P T α) {D0 : L T} (f : Free (H.Ev S) D0) (Q : ℕ) :
    pr P D0 (fun E => ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤ Q * ε + Q ^ 2 * p / 2 := by
  have p0 : 0 ≤ p := (dens_nonneg _).trans (dg S.zero)
  by_cases q : H.size S D0 ≤ Q
  swap
  · rw [pr_zero]; · positivity
    rintro r E e ⟨D, a, b, c⟩
    rcases List.suffix_or_suffix_of_suffix a e.suffix with x | x
    exacts [c (f.suffix x), q (x.sublist.countP_le.trans b)]
  have top : ∀ D : L T, H.size S D ≤ Q → H.size S D * ε + (H.size S D) ^ 2 * p / 2 ≤ Q * ε + Q ^ 2 * p / 2 :=
    fun D h => by gcongr
  refine (LazyTwins.budget (fun c => H.parse c ≠ none ∨ (H.ls ≠ none ∧ S.cls c = .rcd))
    (fun D => H.size S D * ε + (H.size S D) ^ 2 * p / 2) Q _ (fun D c v _ _ => ?_) top f (top _ q)).trans
    (sub_le_self _ (by positivity))
  by_cases i : H.parse c ≠ none ∨ (H.ls ≠ none ∧ S.cls c = .rcd)
  · have h1 : dens (H.Clash S D c) ≤ H.size S D * p := by
      clear * - dg p0
      induction D with
      | nil => rw [dens_false (by simp [Clash])]; positivity
      | cons y D ih =>
        cases x : H.bar S c y with
        | none =>
          refine (dens_mono (F := H.Clash S D c) fun v => by simp [Clash, x]).trans (ih.trans ?_)
          gcongr; exact (List.sublist_cons_self _ _).countP_le
        | some g =>
          have : H.size S (y :: D) = H.size S D + 1 := List.countP_cons_of_pos (by
            obtain ⟨e, x, -⟩ := Option.bind_eq_some_iff.1 x
            simp [x])
          rw [this]; push_cast
          exact (dens_or_le (fun v => by simp [Clash, x, eq_comm]) (dg g) ih).trans (by linarith)
    have h2 : dens (H.BadCoin S D c) ≤ ε := by
      by_cases x : ∃ v, H.BadCoin S D c v
      · obtain ⟨_, n, b, x1, t, x2, -⟩ := x
        refine le_trans (dens_mono fun v ⟨n', b', y1, t', y2, y3⟩ => ?_) (bad t b (H.side S D n b))
        obtain ⟨z1, rfl⟩ := Prod.mk.inj (Option.some.inj (x1.symm.trans y1))
        cases F.stp z1
        cases x2.symm.trans y2
        exact y3
      · rw [dens_false (not_exists.1 x)]; exact e0
    have h3 := dens_or_le (G := H.Ev S D c) (fun _ => id) h1 h2
    have : H.size S ((c, v) :: D) = H.size S D + 1 := List.countP_cons_of_pos (by simpa using i)
    rw [this]; push_cast; nlinarith
  · have : H.size S ((c, v) :: D) = H.size S D := List.countP_cons_of_neg (by simpa using i)
    rw [this, dens_false, add_zero]
    rw [not_or, not_not] at i
    rintro w (⟨y, -, x⟩ | ⟨_, _, x, -⟩)
    · obtain ⟨e, -, x⟩ := Option.bind_eq_some_iff.1 x
      simp only [i.1] at x
      split_ifs at x with j
      exact i.2 ⟨fun n => by simp [n] at j, j.1⟩
    · rw [i.1] at x; cases x
end LazyTwins.HSys
