import Twins.ToyHonestProver
import Twins.UnfoldingNestedTwins
import Twins.VerifierCells
/-! The ends of the unfolding theorem on the toy: met, and not empty. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] {a : Par K} {D : L (T K)}
/-- a caller with m calls whose every run from D ends in G -/
def Win (a : Par K) (G : L (T K) → Prop) (m : ℕ) (D : L (T K)) : Prop :=
  ∃ W : World (T K), W.Bound m 0 ∧ ∀ r E, Ends (W.prog (S a)) D r E → G E
def lost (a : Par K) (G : L (T K) → Prop) (Q : ℕ) : Wld a Q where
  P n D := Free (fun _ _ _ => False) D ∧ Sub (D0 a) D ∧ ¬ Win a G (Q - n) D
  su h := h.2.1
  ext {n D} h q c := by
    obtain ⟨v, x⟩ : ∃ v, ¬ Win a G (Q - (n + 1)) (if get D c = none then (c, v) :: D else D) := by
      by_contra x
      choose W b e using fun v => not_not.1 (not_exists.1 x v)
      refine h.2.2 ⟨.call c W, ⟨by omega, b⟩, fun r E y => ?_⟩
      cases y with
      | old g y => exact e _ r E (by simpa [g] using y)
      | new g y => exact e _ r E (by simpa [g] using y)
    cases g : get D c with
    | none =>
      have s : Sub D ((c, v) :: D) := fun _ _ => get_cons_new g
      exact ⟨(c, v) :: D, v, ⟨⟨g, id, h.1⟩, h.2.1.trans s, by simpa [g] using x⟩, s, by simp [LazyTwins.get]⟩
    | some w => exact ⟨D, w, ⟨h.1, h.2.1, by simpa [g] using x⟩, .rfl, g⟩
/-- a path of m slots in the extracted tables -/
def Down (a : Par K) (D : L (T K)) : ℕ → Node (T K) → Prop
  | 0, _ => True
  | m + 1, u => ∃ c, (S a).Child D u c ∧ Down a D m c
/-- the twin verifier accepts, on the log, an object with the derivation's root whose unfolding has its depth -/
def Made (a : Par K) (d : Der K) (E : L (T K)) : Prop :=
  ∃ u, (S a).AccTV E u ∧ run (get E) d.root = some u.root ∧ Down a E d.depth u
/-- **Completeness.** For distinct keys, an honest caller with cost(d) calls: every run without event ends accepted. -/
theorem honest_world (h : a.k1 ≠ a.k2) (d : Der K) : Win a (fun E => Free (S a).Ev E → Made a d E) d.cost (D0 a) := by
  by_contra x
  obtain ⟨E, X, u, p, s, -, F, k, -, r⟩ := honest (w := lost a _ d.cost) d (n := 0) (X := [])
    ⟨freeStart.mono fun _ _ _ => False.elim, .rfl, x⟩ (by omega) (fun _ m => nomatch m)
  refine p.2.2 ⟨.stop, trivial, fun _ _ y f => ?_⟩
  cases y
  have ky : (S a).Keys E := ⟨(keys h).inj, fun d => run_mono s ((keys h).key d), List.nil_subset _⟩
  obtain ⟨R, -, o, h1, h2, h3⟩ := k.sett
  refine ⟨u, ⟨_, TV_ok F (fun x hx y hy e => (Hashed.uniq ky (freeClash f) (F x hx).1 (e ▸ (F y hy).1)).2)
    (run_mono Sub.rfl.le h1) h2 h3⟩, r, ?_⟩
  generalize d.depth = m at k
  clear h1 h2 h3 r
  induction k with
  | zero => trivial
  | succ k c _ ih =>
    obtain ⟨-, o, h1, h2, h3⟩ := k
    obtain ⟨⟨v, g1, g2⟩, g3, g4, -⟩ := F _ h3
    obtain ⟨W, z, fi, rfl, -⟩ := step sound ky f ⟨run_mono Sub.rfl.le h1, h2⟩ g1 g2 g3 g4
    exact ⟨_, ⟨W, fi.tab, c⟩, ih⟩
theorem adds7 : (S a).Adds 7 := adds fun _ _ => le_of_eq rfl
theorem size0 : (S a).size (D0 a) = 0 := by
  have c : ∀ b, (S a).cls (.inl (.kdf a.reg b)) = .free := fun b => by
    rw [cls, parse_kdf]; exact if_neg (by rintro (⟨_, _, e⟩ | ⟨_, e⟩) <;> cases e)
  simp [size, D0, c]
/-- An unfolding's root is the digest of a logged ledger call. -/
theorem unf_app {u} (h : (S a).Unf D u) : ∃ x y v, (.inl (.app x y), v) ∈ D ∧ v.1 = u.root := by
  induction h with
  | @mk u W z f _ ih =>
    have e := f.app
    have c : ∀ {x y}, run (get (older D z)) (.call (.inl (.app x y)) fun v => .ret v.1) = some u.root →
        ∃ x y v, (.inl (.app x y), v) ∈ D ∧ v.1 = u.root := fun e =>
      let ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 e; ⟨_, _, v, (older_suffix D z).subset (get_mem a), Option.some.inj b⟩
    generalize ((S a).frame u.id W).kids = ks at e ih
    generalize u.id = i at e
    cases i <;> rcases ks with _ | ⟨k, _ | ⟨_, _ | _⟩⟩ <;> first | exact c e | cases e | skip
    exact Option.some.inj e ▸ ih k List.mem_cons_self
/-- **A false root** is refused, or an event has shown. -/
theorem false_root (k : (S a).Keys D) {u} (n : ∀ x y v, (.inl (.app x y), v) ∈ D → v.1 ≠ u.root) :
    ¬ (S a).AccTV D u ∨ ¬ Free (S a).Ev D :=
  not_and_or.1 fun ⟨⟨_, r⟩, f⟩ => let ⟨x, y, v, m, e⟩ := unf_app (unf sound k f r); n x y v m e
theorem not_unf (u) : ¬ (S a).Unf (D0 a) u := fun h => by simpa [D0] using unf_app h
/-- **A loop.** For any root r, the twin verifier passes a re-mask whose record holds itself, on a log with distinct
cells and no ledger call. Any log that holds these calls, in any order, and no ledger digest r has an event. -/
theorem loop (h : a.k1 ≠ a.k2) (r : K) : ∃ (D : L (T K)) (u : Node (T K)) (R : Rec K), D0 a <:+ D ∧
    Free (fun _ _ _ => False) D ∧ (∀ x y v, (.inl (.app x y), v) ∉ D) ∧ u.root = r ∧ (cvF R.fr : Frame (T K)).kids = [u] ∧
    run (get D) ((S a).TV u [(u.lam, R)]) = some () ∧
    ∀ E, Sub D E → (∀ x y v, (.inl (.app x y), v) ∈ E → v.1 ≠ r) → ¬ Free (S a).Ev E := by
  let u : Node (T K) := nd .mask r 0 0 (a.mu .mask) (a.mu .mask) (.inl 0) 0 0 1
  let o : K × Ct (T K) := (0, [(.com 0, 0), (.one .mask 0 (.inl 0) 0, 0)])
  let D1 : L (T K) := (.inl (.step (some a.k2) 0 0 (fm [u] (fun _ => o) 0 0)), 0) :: (.inl (.fc 0), 0) :: (.inl (.fp 0), 0) ::
    (.inl (.step (some a.k1) 1 0 (.com 0)), 0) :: (.inl (.step (some a.k1) 0 0 (.one .mask 0 (.inl 0) 0)), 0) ::
    (.inl (.root (some a.k1) [0, 0]), 0) :: (.inl (.node (some a.k1) 0 0 0), 0) :: (.inl (.leaf (some a.k1) 1), 0) ::
    (.inl (.hdr .mask 0 a.reg r 0), 0) :: D0 a
  have f1 : Free (fun _ _ _ => False) D1 := by simp [D1, D0, Free, LazyTwins.get, fm]
  have sf : D0 a <:+ D1 := ⟨[_, _, _, _, _, _, _, _, _], rfl⟩
  have su : Sub (D0 a) D1 := f1.get_mono sf
  have g : ∀ {c}, (.inl c, 0) ∈ D1 → B0 D1 (.inl c) = some 0 := fun m => Sub.rfl.inl (f1.get m)
  have hx : run (B0 D1) ((S a).stm a.reg .mask 0 r 0) = some (.inl 0) := stm_ok (v := 0) (f1.get (by simp [D1]))
  have V : run (B0 D1) ((S a).ver a.reg u) = some o := ver_ok (k := some a.k1) (v1 := 0) (v2 := 0) (v3 := 0) (v4 := 0) (v5 := 0)
    (key_ok su (.inl false)) hx (g (by simp [D1])) (g (by simp [D1])) (g (by simp [D1])) (g (by simp [D1])) (g (by simp [D1])) (by simp)
  have e : facc a [u] (fun _ => o) ((0 : K × K).2 + 0) = 0 := by
    change (0 : Cl K) + ((0:K) + 0) • _ = 0
    simp
  obtain ⟨c1, c2, c3⟩ := chk_ok (i := .mask) (ks := [u]) (ks' := [u]) (y := 0) (v := 0) (z := 0) (s := 0) (π := 0) (root := r) (out := fun _ => o) su
    ⟨.mask, by simp, rfl⟩ (by simpa using ⟨rfl, V⟩) rfl (f1.get (by simp [D1])) (f1.get (by simp [D1])) (f1.get (by simp [D1]))
    (e ▸ hx) rfl (.inl rfl) (by simp [D1, D0]) rfl
  generalize hR : Rec.mk _ _ _ _ = R at c1 c2 c3
  have n : get D1 (.inr (.mask, R)) = none := by simp [D1, D0, LazyTwins.get]
  have s : Sub D1 ((.inr (.mask, R), 0) :: D1) := fun _ _ => get_cons_new n
  have A : run (get ((.inr (.mask, R), 0) :: D1)) ((S a).TV u [(u.lam, R)]) = some () := by
    refine TV_ok (X := [((S a).link u o.2, R)]) (fun x hx => ?_) (by simp) (run_mono s.le V) ⟨fun c hc => ?_, fun _ => ?_⟩ List.mem_cons_self
    · obtain rfl := List.mem_singleton.1 hx
      refine ⟨⟨0, call_ok (show get ((.inr (.mask, R), 0) :: D1) (.inr (.mask, R)) = some 0 by simp [LazyTwins.get]), rfl⟩, ?_, fun q hq => ⟨q.2, s _ _ (f1.get (proj_mem (by subst hR; exact hq)).1), rfl⟩,
        fun l hl => ⟨R, ?_⟩⟩
      · change a.mu .mask = R.word + if chk a ⟨.mask, 0, .inl 0⟩ R then 0 else _
        rw [if_pos c1, ← hR, add_zero]
      · change l ∈ linksOf a .mask R at hl
        rw [c2] at hl
        obtain rfl := List.mem_singleton.1 hl
        exact List.mem_cons_self
    · obtain rfl := List.mem_singleton.1 hc
      change ∑ j, _ = _
      simp [Pi.single_apply, u, nd]
    · change ∑ j, (0 : K) * _ = 0
      simp
  refine ⟨_, u, R, sf.trans (List.suffix_cons _ _), ⟨n, id, f1⟩, by simp [D1, D0], rfl, c3, A, fun E t m => ?_⟩
  exact (false_root ⟨(keys h).inj, fun d => run_mono ((su.trans s).trans t) ((keys h).key d), List.nil_subset _⟩ m).resolve_left
    fun x => x ⟨_, run_mono t A⟩
end LazyTwins.Toy
