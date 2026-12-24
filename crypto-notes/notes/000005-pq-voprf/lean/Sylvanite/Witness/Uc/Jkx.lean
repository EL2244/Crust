import Sylvanite.Witness.Uc
import Sylvanite.Spec.Uc.JkxClaims
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
/-!
Fig. 3 of JKX18 as transcribed is one-more unpredictable, whatever the simulator and with either amendment: without
Compromise and OfflineEval, `n` calls of SndrComplete give at most `n` values of the server's function. A scheme whose
output does not depend on the key is therefore far from it.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx.Witness
open Model Privacy
open Sylvanite.Comp hiding pure

/-- Among the inputs `D`, those that were read at the server's function (`has`) or are recorded as OK, the tickets
and the waiting sub-sessions of the server number at most `b`. -/
structure Paid (D has : Bytes → Prop) (b : ℕ) (s : State) : Prop where
  safe : s.compromised = false
  count : ∃ (P : List Bytes) (w : List (ℕ × Bool)), (∀ x, D x → has x → x ∈ P) ∧
    (∀ k x, D x → s.user k = .record x none → x ∈ P) ∧ (∀ k, s.sender k = .waiting → k ∈ w) ∧
    P.length + s.tx + w.length ≤ b
  used : ∀ k x p, s.user k = .record x (some p) → p ∈ s.used
  once : ∀ k k' x x' p, s.user k = .record x (some p) → s.user k' = .record x' (some p) → k = k'
  quiet : ∀ y, Out.offline y ∉ s.out

namespace Paid
variable {D D' has has' : Bytes → Prop} {b b' : ℕ} {s : State}

theorem mono (h : Paid D has b s) (hD : ∀ x, D' x → D x) (hh : ∀ x, D' x → has' x → has x) (hb : b ≤ b') :
    Paid D' has' b' s := by
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  exact ⟨h.safe, ⟨P, w, fun x d e => h₁ x (hD x d) (hh x d e), fun k x d => h₂ k x (hD x d), h₃, h₄.trans hb⟩,
    h.used, h.once, h.quiet⟩

theorem evalBy (h : Paid D has b s) (k x) : Paid D has b (s.evalBy k x) := by
  unfold State.evalBy; split_ifs; swap; · exact h
  have e : ∀ k' y p, Function.update s.user k (.waiting x) k' = .record y p → s.user k' = .record y p := by
    intro k' y p; by_cases c : k' = k <;> simp [c]
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  exact ⟨h.safe, ⟨P, w, h₁, fun k y d r => h₂ k y d (e _ _ _ r), h₃, h₄⟩, fun _ _ _ r => h.used _ _ _ (e _ _ _ r),
    fun _ _ _ _ _ r r' => h.once _ _ _ _ _ (e _ _ _ r) (e _ _ _ r'), h.quiet⟩

theorem sndrBy (h : Paid D has b s) (k) : Paid D has (b + 1) (s.sndrBy k) := by
  unfold State.sndrBy; split_ifs; swap; · exact h.mono (fun _ => id) (fun _ _ => id) (by omega)
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  refine ⟨h.safe, ⟨P, k :: w, h₁, h₂, fun k' e => ?_, by simp only [List.length_cons]; omega⟩, h.used, h.once, h.quiet⟩
  by_cases c : k' = k
  · simp [c]
  · exact List.mem_cons_of_mem _ (h₃ k' (by simpa [c] using e))

theorem prefixU (h : Paid D has b s) (k p) : Paid D has b (s.prefixU k p) := by
  unfold State.prefixU; split; swap; · exact h
  rename_i x _
  by_cases c : p ∈ s.used
  · simpa [c] using h
  simp only [c, if_false]
  have e : ∀ k' y q, Function.update s.user k (.record x (some p)) k' = .record y q →
      k' = k ∧ q = some p ∨ s.user k' = .record y q := by
    intro k' y q; by_cases c : k' = k <;> simp +contextual [c, eq_comm]
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  refine ⟨h.safe, ⟨P, w, h₁, fun k y d r => h₂ k y d ((e _ _ _ r).resolve_left (by simp)), h₃, h₄⟩,
    fun _ _ _ r => ?_, fun _ _ _ _ _ r r' => ?_, fun y m => ?_⟩
  · rcases e _ _ _ r with ⟨-, r⟩ | r
    · cases r; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.used _ _ _ r)
  · rcases e _ _ _ r with ⟨k₁, g⟩ | g <;> rcases e _ _ _ r' with ⟨k₂, g'⟩ | g'
    · exact k₁.trans k₂.symm
    · cases g; exact absurd (h.used _ _ _ g') c
    · cases g'; exact absurd (h.used _ _ _ g) c
    · exact h.once _ _ _ _ _ g g'
  · rcases List.mem_append.1 m with m | m
    · exact h.quiet y m
    · split_ifs at m <;> simp at m

theorem prefixS (h : Paid D has b s) (k p) : Paid D has b (s.prefixS k p) := by
  unfold State.prefixS
  by_cases c : s.sender k ≠ .waiting
  · simpa [c] using h
  rw [if_neg c]
  have e : ∀ u y q, (if u.2 then s.user u else (s.user u).ok p) = .record y q →
      s.user u = .record y q ∨ q = none ∧ u.2 = false ∧ s.user u = .record y (some p) := by
    intro u y q r
    split_ifs at r with c
    · exact .inl r
    rcases e : s.user u with _ | _ | ⟨z, q'⟩ <;> rw [e] at r <;> simp only [User.ok, reduceCtorEq] at r
    split_ifs at r with c' <;> cases r
    exacts [.inr ⟨rfl, by simpa using c, by rw [c']⟩, .inl rfl]
  have e' : ∀ u y q, (if u.2 then s.user u else (s.user u).ok p) = .record y (some q) →
      s.user u = .record y (some q) := fun u y q r => (e u y _ r).resolve_right (by simp)
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  have hk := h₃ k (not_not.1 c)
  have hl := List.length_erase_of_mem hk
  have hp := List.length_pos_of_mem hk
  have hw : ∀ k', Function.update s.sender k .done k' = .waiting → k' ∈ w.erase k := fun k' r => by
    by_cases c : k' = k
    · simp [c] at r
    · exact (List.mem_erase_of_ne c).2 (h₃ k' (by simpa [c] using r))
  refine ⟨h.safe, ?_, fun _ _ _ r => List.mem_cons_of_mem _ (h.used _ _ _ (e' _ _ _ r)),
    fun _ _ _ _ _ r r' => h.once _ _ _ _ _ (e' _ _ _ r) (e' _ _ _ r'), fun y m => ?_⟩
  · by_cases g : ∃ n x, s.user (n, false) = .record x (some p)
    · obtain ⟨n, x, g'⟩ := id g
      refine ⟨x :: P, w.erase k, fun y d r => List.mem_cons_of_mem _ (h₁ y d r), fun u y d r => ?_, hw, ?_⟩
      · rcases e _ _ _ r with r | ⟨-, -, r⟩
        · exact List.mem_cons_of_mem _ (h₂ u y d r)
        · obtain rfl := h.once _ _ _ _ _ r g'
          cases r.symm.trans g'; exact List.mem_cons_self
      · simp only [if_pos g, List.length_cons]; omega
    · refine ⟨P, w.erase k, h₁, fun u y d r => ?_, hw, by simp only [if_neg g]; omega⟩
      rcases e _ _ _ r with r | ⟨-, f, r⟩
      · exact h₂ u y d r
      · exact absurd ⟨u.1, y, by rw [← f]; exact r⟩ g
  · rcases List.mem_append.1 m with m | m
    · exact h.quiet y m
    · split_ifs at m <;> simp at m

theorem rcv (h : Paid D has b s) {srv k i x s'} (e : s.rcv srv k i = some (x, s')) :
    Paid D (fun y => has y ∨ i = srv ∧ y = x) b s' := by
  unfold State.rcv at e; split at e; swap; · cases e
  rename_i z p r
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  split_ifs at e with c c' <;> cases e
  · have : s.tx ≠ 0 := fun t => c ⟨c'.1, t, c'.2⟩
    refine ⟨h.safe, ⟨x :: P, w, fun y d r => ?_, fun u y d r => List.mem_cons_of_mem _ (h₂ u y d r), h₃, ?_⟩,
      h.used, h.once, h.quiet⟩
    · rcases r with r | ⟨-, rfl⟩
      exacts [List.mem_cons_of_mem _ (h₁ y d r), List.mem_cons_self]
    · simp only [List.length_cons]; omega
  · refine ⟨h.safe, ⟨P, w, fun y d r' => ?_, h₂, h₃, h₄⟩, h.used, h.once, h.quiet⟩
    rcases r' with r' | ⟨i', rfl⟩
    · exact h₁ y d r'
    · obtain rfl : p = none := by_contra fun n => c' ⟨i', n⟩
      exact h₂ k y d r

theorem out (h : Paid D has b s) {l} (hl : ∀ y, Out.offline y ∉ l) : Paid D has b { s with out := l } :=
  ⟨h.safe, h.count, h.used, h.once, hl⟩

/-- An input that was read is taken out of the count. -/
theorem drop (h : Paid D has b s) {x} (d : D x) (r : has x) (hD : ∀ y, D' y → D y ∧ y ≠ x) :
    ∃ c, b = c + 1 ∧ Paid D' has c s := by
  obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
  have hx := h₁ x d r
  have hl := List.length_erase_of_mem hx
  have hp := List.length_pos_of_mem hx
  exact ⟨b - 1, by omega, h.safe, ⟨P.erase x, w, fun y d r => (List.mem_erase_of_ne (hD y d).2).2 (h₁ y (hD y d).1 r),
    fun k y d r => (List.mem_erase_of_ne (hD y d).2).2 (h₂ k y (hD y d).1 r), h₃, by omega⟩, h.used, h.once, h.quiet⟩
end Paid

variable {Q O : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {free : Q → Prop} {len : ℕ}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O] [Nonempty O] {bytes : O → Bytes}
  (a : Amend) (srv : Idx) (X : Simulator (World.rom Q R bytes) M Leak) {D : Bytes → Prop} {b : ℕ}

/-- The table of the ideal world, and the inputs at which it holds the server's function. -/
abbrev Table (Q O : Type) (R : Q → Type) := Log (Q ⊕ Point) (SumR R fun _ => O)
def Has (L : Table Q O R) (x : Bytes) : Prop := L.get (.inr (srv.1, srv.2, x)) ≠ none

theorem has_step (q : Q ⊕ Point) (L : Table Q O R) :
    ∀ o ∈ ((World.rom Q R bytes).M.step (.inr q) L).support, ∀ x, Has srv o.2 x →
      Has srv L x ∨ q = .inr (srv.1, srv.2, x) := by
  intro o ho x h
  rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
  · exact .inl h
  · by_cases c : q = .inr (srv.1, srv.2, x)
    · exact .inr c
    · exact .inl (by rwa [Has, Log.get_cons_ne (Ne.symm c)] at h)

theorem run_read (p : Point) (L) : (read (W := World.rom Q R bytes) p).run (World.rom Q R bytes).M.step L =
    (World.rom Q R bytes).M.step (.inr (.inr p)) L := run_ask (World.rom Q R bytes).M.step (.inr (.inr p)) L

theorem run_hash (q : Q) (L) : (hash (W := World.rom Q R bytes) q).run (World.rom Q R bytes).M.step L =
    (World.rom Q R bytes).M.step (.inr (.inl q)) L := run_ask (World.rom Q R bytes).M.step (.inr (.inl q)) L

theorem has_hash {q : Q} {L : Table Q O R} {o}
    (ho : o ∈ ((hash (W := World.rom Q R bytes) q).run (World.rom Q R bytes).M.step L).support) (x)
    (h : Has srv o.2 x) : Has srv L x :=
  (has_step srv (.inl q) L o (by erw [run_hash] at ho; exact ho) x h).resolve_right nofun

theorem has_read {p : Point} {L : Table Q O R} {o}
    (ho : o ∈ ((read (W := World.rom Q R bytes) p).run (World.rom Q R bytes).M.step L).support) (x)
    (h : Has srv o.2 x) : Has srv L x ∨ (p.1, p.2.1) = srv ∧ x = p.2.2 :=
  (has_step srv (.inr p) L o (by erw [run_read] at ho; exact ho) x h).imp id fun e => by cases e; exact ⟨rfl, rfl⟩

theorem step_new {p : Point} {L : Table Q O R} (e : L.get (.inr p) = none) :
    (World.rom Q R bytes).M.step (.inr (.inr p)) L =
      (PMF.uniformOfFintype O).map fun y => (y, (⟨.inr p, y⟩ :: L : Table Q O R)) := ro_of_none _ e

theorem step_old {p : Point} {L : Table Q O R} {y} (e : L.get (.inr p) = some y) :
    (World.rom Q R bytes).M.step (.inr (.inr p)) L = PMF.pure (y, L) := ro_of_some _ e

theorem mem_map {G σ α β : Type} {RG : G → Type} {h : ∀ q, σ → PMF (RG q × σ)} {f : α → β} {c : Comp G RG α} {s o}
    (ho : o ∈ ((f <$> c).run h s).support) : ∃ a ∈ (c.run h s).support, (f a.1, a.2) = o := by
  rwa [run_map, PMF.mem_support_map_iff] at ho

theorem act_paid (q : Act (World.rom Q R bytes)) (s : State) (L : Table Q O R) (h : Paid D (Has srv L) b s) :
    ∀ o ∈ ((act a srv q s).run (World.rom Q R bytes).M.step L).support, Paid D (Has srv o.2) b o.1.2 := by
  intro o ho
  rcases q with q | ⟨_, e⟩ | (⟨i, x⟩ | _ | _ | _ | _ | ⟨n, c, i⟩) <;> simp only [act] at ho
  · obtain ⟨o, h', rfl⟩ := mem_map ho
    exact h.mono (fun _ => id) (fun x _ r => has_hash srv h' x r) le_rfl
  · exact e.elim
  · split_ifs at ho with c
    · obtain ⟨o, h', rfl⟩ := mem_map ho
      refine h.mono (fun _ => id) (fun y _ r => (has_read srv h' y r).resolve_right fun e => ?_) le_rfl
      exact c.elim (fun c => c e.1) (by simp [h.safe])
    · cases (PMF.mem_support_pure_iff ..).1 ho; exact h
  · cases (PMF.mem_support_pure_iff ..).1 ho; exact h.evalBy ..
  · cases (PMF.mem_support_pure_iff ..).1 ho; exact h.prefixU ..
  · cases (PMF.mem_support_pure_iff ..).1 ho; simpa [h.safe] using h
  · cases (PMF.mem_support_pure_iff ..).1 ho; exact h.prefixS ..
  · rcases e : s.rcv srv (n, c) i with _ | ⟨x, s'⟩ <;> rw [e] at ho <;> dsimp only at ho
    · cases (PMF.mem_support_pure_iff ..).1 ho; exact h
    obtain ⟨o, h', rfl⟩ := mem_map ho
    have := (h.rcv e).mono (has' := Has srv o.2) (fun _ => id) (fun y _ r => has_read srv h' y r) le_rfl
    cases c
    · exact this.out fun y m => (List.mem_append.1 m).elim (this.quiet y) (by simp)
    · exact this

theorem sim_paid (q) (t : X.σ) (s : State) (L : Table Q O R) (h : Paid D (Has srv L) b s) :
    ∀ o ∈ ((sim a srv X q (t, s)).run (World.rom Q R bytes).M.step L).support, Paid D (Has srv o.2) b o.1.2.2 := by
  intro o ho
  obtain ⟨_, h₁, rfl⟩ := mem_map ho
  obtain ⟨o, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((run_sim (act a srv) _ (X.step q t) s _).symm ▸ h₁)
  refine run_inv _ (fun u : State × Table Q O R => Paid D (Has srv u.2) b u.1) (fun q u hu o ho => ?_) _ (s, L) h o h₂
  obtain ⟨o, h₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact act_paid a srv q u.1 u.2 hu o h₃

/-- Calls of SndrComplete; calls of Compromise and OfflineEval. -/
def wSndr : Call free len → ℕ | .party (.sndr _) => 1 | _ => 0
def wOpen : Call free len → ℕ | .party (.offline _) => 1 | .adv .compromise => 1 | _ => 0

theorem flush_paid {c : (World.rom Q R bytes).M.Prog (Msg Leak × X.σ × State)} {L : Table Q O R}
    (h : ∀ o ∈ (c.run (World.rom Q R bytes).M.step L).support, Paid D (Has srv o.2) b o.1.2.2) :
    ∀ o ∈ ((flush <$> c).run (World.rom Q R bytes).M.step L).support, Paid D (Has srv o.2) b o.1.2.2 := by
  intro o ho
  obtain ⟨o, h', rfl⟩ := mem_map ho
  exact (h o h').out nofun

theorem step_paid (q : (M.E ⊕ Q) ⊕ Call free len) (hq : Sum.elim (fun _ => 0) wOpen q = 0) (t : X.σ) (s : State)
    (L : Table Q O R) (h : Paid D (Has srv L) b s) :
    ∀ o ∈ ((step a srv X q (t, s)).run (World.rom Q R bytes).M.step L).support,
      Paid D (Has srv o.2) (b + Sum.elim (fun _ => 0) wSndr q) o.1.2.2 := by
  have same : ∀ {b'}, b ≤ b' → ∀ o ∈ ((Pure.pure ((([], []) : Msg Leak), t, s) :
      (World.rom Q R bytes).M.Prog _).run (World.rom Q R bytes).M.step L).support, Paid D (Has srv o.2) b' o.1.2.2 := by
    intro b' hb o ho
    cases (PMF.mem_support_pure_iff ..).1 ho
    exact h.mono (fun _ => id) (fun _ _ => id) hb
  rcases q with q | q | (_ | _ | ⟨n, v, _⟩ | n) | m
  · exact sim_paid a srv X (.inl q) t s L h
  · intro o ho
    obtain ⟨o, h', rfl⟩ := mem_map ho
    exact h.mono (fun _ => id) (fun x _ r => has_hash srv h' x r) le_rfl
  · refine flush_paid srv X ?_
    simp only [receive]; split_ifs
    · exact same le_rfl
    · obtain ⟨P, w, h₁, h₂, h₃, h₄⟩ := h.count
      exact sim_paid a srv X (.inr .init) t _ L ⟨h.safe, ⟨P, w, h₁, h₂, h₃, show _ + 0 + _ ≤ b by omega⟩,
        h.used, h.once, h.quiet⟩
  · cases hq
  · refine flush_paid srv X ?_
    simp only [receive]; split_ifs
    exacts [same le_rfl, sim_paid a srv X (.inr (.eval n v)) t _ L (h.evalBy ..)]
  · refine flush_paid srv X ?_
    simp only [receive]; split_ifs
    exacts [same (Nat.le_add_right ..), sim_paid a srv X (.inr (.sndr n)) t _ L (h.sndrBy _)]
  · have := flush_paid srv X (sim_paid a srv X (.inr (.net m)) t s L h)
    rcases m with _ | _ | _ | _
    exacts [(by cases hq), this, this, this]

theorem run_paid {α} {Z : Env M free len Leak α} {n} (hn : Calls Z wSndr n) (h₀ : Calls Z wOpen 0) (b)
    (u : X.σ × State) (L : Table Q O R) (h : Paid D (Has srv L) b u.2) :
    ∀ o ∈ ((Z.sim (step a srv X) u).run (World.rom Q R bytes).M.step L).support,
      Paid D (Has srv o.2) (b + n) o.1.2.2 := by
  unfold Calls at hn h₀
  induction hn generalizing b u L with
  | pure x n =>
    intro o ho
    cases (PMF.mem_support_pure_iff ..).1 ho
    exact h.mono (fun _ => id) (fun _ _ => id) (Nat.le_add_right ..)
  | query q k n _ ih =>
    intro o ho
    erw [sim_query, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, hr, ho⟩ := ho
    rw [← Nat.add_assoc]
    exact ih _ (by simpa using h₀.of_query.2 r.1.1) _ _ _
      (step_paid a srv X q (Nat.le_zero.1 h₀.of_query.1) u.1 u.2 L h r hr) o ho
  | sample p k n _ ih =>
    intro o ho
    erw [sim_sample, run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, -, ho⟩ := ho
    exact ih _ (h₀.of_sample r) _ _ _ h o ho

/-- The server's offline evaluation confirms every pair. -/
def confirm : List (Input len × Bytes) → Env M free len Leak Bool
  | [] => pure true
  | p :: l => do
    let r ← call (RG := Call.Ans R Leak) (.party (.offline p.1))
    if r.1.any (fun | .offline y => y = p.2 | _ => false) then confirm l else pure false

theorem confirm_le (hb : Function.Injective bytes) (l : List (Input len × Bytes)) (nd : (l.map (·.1.1)).Nodup)
    (b) (hl : b < l.length) (u : X.σ × State) (L : Table Q O R)
    (h : Paid (· ∈ l.map (·.1.1)) (Has srv L) b u.2) :
    Pr (((confirm (M := M) (free := free) (Leak := Leak) l).sim (step a srv X) u).run (World.rom Q R bytes).M.step L)
      (·.1.1 = true) ≤ (Fintype.card O : ℝ≥0∞)⁻¹ := by
  induction l generalizing b u L with
  | nil => cases hl
  | cons p l ih =>
    obtain ⟨t, s⟩ := u
    have none : ∀ {l' : List Out}, (∀ y, Out.offline y ∉ l') →
        l'.any (fun | .offline y => y = p.2 | _ => false) = false := fun {l'} q =>
      List.any_eq_false.2 fun o m => by
        rcases o with y | _ | _ | _ <;> simp
        exact absurd m (q y)
    have last : ∀ (m : Msg Leak) (t : X.σ) (s : State) (L : Table Q O R),
        Paid (· ∈ (p :: l).map (·.1.1)) (Has srv L) b s →
        Pr (((World.rom Q R bytes).M.step (.inr (.inr (srv.1, srv.2, p.1.1))) L).bind fun o =>
          ((if (s.out ++ [Out.offline (bytes o.1)]).any (fun | .offline y => y = p.2 | _ => false) then
            confirm (M := M) (free := free) (Leak := Leak) l else pure false).sim (step a srv X)
              (t, { s with out := [] })).run (World.rom Q R bytes).M.step o.2) (·.1.1 = true) ≤
          (Fintype.card O : ℝ≥0∞)⁻¹ := by
      intro m t s L h
      rcases e : L.get (.inr (srv.1, srv.2, p.1.1)) with _ | y
      · erw [step_new e, PMF.bind_map, pr_bind_ex]
        refine le_trans ?_ (Hidden.pr_unif_unique (α := O) (E := fun y => bytes y = p.2) fun y y' g g' => hb (g.trans g'.symm))
        rw [pr_eq_ex]
        refine ex_mono _ fun y _ => ?_
        by_cases g : bytes y = p.2
        · rw [if_pos g]; exact Pr_le_one ..
        · rw [if_neg g]
          simp only [Function.comp, List.any_append, none h.quiet, List.any_cons, g, decide_false, List.any_nil, Bool.or_false, Bool.false_eq_true, if_false]
          exact (pr_eq_zero fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).le
      · erw [step_old e, PMF.pure_bind]
        obtain ⟨c, rfl, h'⟩ := h.drop (D' := (· ∈ l.map (·.1.1))) (x := p.1.1) (by simp) (by simp [Has, e]) fun y m =>
          ⟨List.mem_cons_of_mem _ m, fun g => (List.nodup_cons.1 nd).1 (by subst g; exact m)⟩
        split_ifs
        · exact ih (List.nodup_cons.1 nd).2 c (by simpa using hl) _ L (h'.out nofun)
        · exact (pr_eq_zero fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).le.trans zero_le
    simp only [confirm, call, sim_bind, sim_ask, step, receive]
    split_ifs with i n
    · simp only [pure_def, map_def, pure_bind', flush, none h.quiet]
      exact (pr_eq_zero fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).le.trans zero_le
    · simp only [map_def, bind_assoc', pure_bind', pure_def]
      erw [run_bind]
      refine Pr_bind_le _ _ _ fun o ho => ?_
      erw [run_bind, run_read]
      exact last o.1.1 o.1.2.1 o.1.2.2 o.2 (sim_paid a srv X (.inr .offline) t s L h o ho)
    · simp only [map_def, bind_assoc', pure_bind', pure_def]
      erw [run_bind, run_read]
      exact last ([], []) t s L h

/-- The environment names pairs of input and output, and wins if more than `n` distinct inputs are confirmed. -/
def oneMore (n : ℕ) (Z : Env M free len Leak (List (Input len × Bytes))) : Env M free len Leak Bool := do
  let l ← Z
  if (l.map (·.1.1)).Nodup ∧ n < l.length then confirm l else pure false

/-- **One-more unpredictability of Fig. 3**, for every simulator. -/
theorem ideal_one_more (hb : Function.Injective bytes) {Z : Env M free len Leak (List (Input len × Bytes))} {n}
    (hn : Calls Z wSndr n) (h₀ : Calls Z wOpen 0) :
    ideal a srv X (oneMore n Z) true ≤ (Fintype.card O : ℝ≥0∞)⁻¹ := by
  rw [← pr_true_eq, ideal, run_def]
  erw [PMF.pure_bind, Pr_map, run_map, Pr_map, oneMore, sim_bind, run_bind]
  refine Pr_bind_le _ _ _ fun o ho => ?_
  have := run_paid a srv X (D := fun _ => True) hn h₀ 0 (X.init, {}) [] ⟨rfl, ⟨[], [], fun _ _ h => (h rfl).elim,
    nofun, nofun, le_rfl⟩, nofun, nofun, nofun⟩ o ho
  split_ifs with c
  · exact confirm_le a srv X hb o.1.1 c.1 _ (by simpa using c.2) o.1.2 o.2
      (this.mono (fun _ _ => trivial) (fun _ _ => id) le_rfl)
  · exact (pr_eq_zero fun o ho => by cases (PMF.mem_support_pure_iff ..).1 ho; simp).le.trans zero_le

/-! ### A scheme whose output does not depend on the key -/

/-- Init, and the guess that the output at `x` is the empty string. -/
def guess (x : Input len) : Env M free len Leak (List (Input len × Bytes)) := do
  let _ ← call (RG := Call.Ans R Leak) (.party .init)
  pure [(x, [])]

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem toy_guess (x : Input len) (tag shown) : real (Uc.Witness.toy Q R) ⊤
    (Prod.fst <$> under id tag shown (oneMore 0 (guess (M := M) (free := free) x))) true = 1 := by
  have e : M.run (.pure true) true = 1 := by simp
  have : oneMore 0 (guess (M := M) (free := free) (Leak := Unit) x) =
      (call (RG := Call.Ans R Unit) (.party .init) >>= fun _ => confirm [(x, [])]) := by
    simp [oneMore, guess]
  rw [this]
  exact (congrFun (congrArg DFunLike.coe ((run_coin_bind (M := M) (PMF.pure []) fun _ => .pure true).trans
    (PMF.pure_bind ..))) true).trans e

/-- No simulator brings `toy` close to Fig. 3. -/
theorem toy_fails (hb : Function.Injective bytes) (X : Simulator (World.rom Q R bytes) M Unit) (x : Input len) (tag shown) :
    1 ≤ gap (real (Uc.Witness.toy Q R) ⊤ (Prod.fst <$> under id tag shown (oneMore 0 (guess (M := M) (free := free) x))) true)
      (ideal a srv X (oneMore 0 (guess (free := free) x)) true) + (Fintype.card O : ℝ≥0∞)⁻¹ := by
  rw [toy_guess]
  refine le_tsub_add.trans (add_le_add le_sup_left (ideal_one_more a srv X hb ?_ ?_)) <;>
    exact (Calls.call _ _).bind fun _ => .pure _ _ 0

end Sylvanite.Final.Uc.Jkx.Witness
