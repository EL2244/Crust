import NistP.GoSmall.Trace.Sound
import NistP.GoSmall.Check.ModelMap
/-! # From the check to a statement on the calls -/
namespace NistP.GoSmall.Trace
variable {p : ℕ}

/-- The meaning of an expected tree. -/
def real (p : ℕ) (D : Ideal) (ι : ℕ → List ℕ) : Sig (ZMod p) (List ℕ) where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  cast d := (d.headD 0 : ℕ)
  get a := [a.val]
  call f j l := (D.fn f l).getD j []
  num n := [n]
  inp := ι

structure SigHom {α δ β ε : Type} (S : Sig α δ) (T : Sig β ε) (f : α → β) (g : δ → ε) : Prop extends Hom S.toOps T.toOps f where
  cast : ∀ d, f (S.cast d) = T.cast (g d)
  get : ∀ a, g (S.get a) = T.get (f a)
  call : ∀ n j l, g (S.call n j l) = T.call n j (l.map g)
  num : ∀ n, g (S.num n) = T.num n
  inp : ∀ n, g (S.inp n) = T.inp n

abbrev Expected := ∀ {α δ : Type}, Sig α δ → RTree δ
def Expected.Natural (E : Expected) : Prop := ∀ {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {f g}, SigHom S T f g → (E S).map g = E T

variable {D : Ideal} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p} {κ : ℕ → List (List ℕ)} {O : Oracle}

abbrev BothD (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)) := {x : DT × List ℕ // x.1.good → x.1.eval ι ρ κ = x.2}

theorem both_list : ∀ {l : List (BothD ι ρ κ)}, (l.map (·.1.1)).all (·.good) → (l.map (·.1.1)).map (·.eval ι ρ κ) = l.map (·.1.2)
  | [], _ => rfl
  | a :: _, e => by simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at e ⊢; rw [a.2 e.1, both_list e.2]

theorem call_good (G : ∀ {f l y}, O.look (.call f l) = some y → l.all (·.good)) {f j l} (g : (callOf O f j l).good) : l.all (·.good) := by
  unfold callOf at g
  split at g
  · rename_i e; unfold plain at e; split at e <;> first | rfl | cases e
  · split at g; exacts [G ‹_›, nomatch g]

def bothSig [NeZero p] (H : O.Right D ι ρ κ) (B : D.Basic p) : Sig (Both ρ) (BothD ι ρ κ) where
  toOps := twins H
  cast d := ⟨((O.sig p).cast d.1.1, (d.1.2.headD 0 : ℕ)), fun q e => by
    rw [castOf_eval H e, d.2 (by revert e; cases d.1.1 <;> simp [Oracle.sig, castOf, DT.good])]⟩
  get a := ⟨((O.sig p).get a.1.1, [a.1.2.val]), fun g => by
    have := a.2; revert g this; cases a.1.1 <;> simp +contextual [Oracle.sig, DT.good, DT.eval]⟩
  call f j l := ⟨((O.sig p).call f j (l.map (·.1.1)), (D.fn f (l.map (·.1.2))).getD j []), fun g => by
    rw [← both_list (call_good H.good g)]; exact callOf_eval H B g⟩
  num k := ⟨(.num k, [k]), fun _ => rfl⟩
  inp h := ⟨(.inp h, ι h), fun _ => rfl⟩

theorem needed_sound (H : O.Right D ι ρ κ) : ∀ (l : List (String × List (BothD ι ρ κ))) (k : ℕ), Needed D ι ρ κ O k → (∀ x ∈ l, D.pre x.1 (x.2.map (·.1.2))) →
    Needed D ι ρ κ O ((l.map fun x => (x.1, x.2.map (·.1.1))).foldl (needed O) k)
  | [], _, h, _ => h
  | x :: l, k, h, N => needed_sound H l _ (by
    simp only [needed, Bool.cond_eq_ite]
    split; · exact h
    split; swap; · exact h
    rename_i y hy
    intro f r z a b
    rcases Bool.or_eq_true _ _ ▸ (Nat.testBit_or k (1 <<< y.1) z.1 ▸ b : _) with b | b
    · exact h f r z a b
    · obtain ⟨rfl, rfl⟩ := H.once a hy (by rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at b; exact (of_decide_eq_true b).symm)
      rw [both_list (H.good hy)]; exact N x List.mem_cons_self) fun y hy => N y (List.mem_cons_of_mem _ hy)

theorem sets_sound (H : O.Right D ι ρ κ) {r} : ∀ T : RTree (BothD ι ρ κ), (T.map (·.1.2)).Holds D r → ((T.map (·.1.1)).sets O).Holds D ι ρ κ O r
  | .more, h => h
  | .ret n _, h => ⟨needed_sound H n 0 (fun _ _ _ _ b => by simp at b) fun x hx => h.1 _ (List.mem_map_of_mem hx), fun g => (both_list g).trans h.2⟩
  | .fork n c a b, ⟨N, k, hk, h⟩ => ⟨needed_sound H n 0 (fun _ _ _ _ b => by simp at b) fun x hx => N _ (List.mem_map_of_mem hx), k, fun g => (c.2 g).trans hk, by
      split <;> rename_i z
      · exact sets_sound H a (by simpa [z] using h)
      · exact sets_sound H b (by simpa [z] using h)⟩

theorem start_env (h : ℕ) (h0 : h < 65536) : ∀ (l : List ℕ) (e : Tab DT 16), (∀ x ∈ l, x < 1000) →
    Tab.get 16 (l.foldl (fun e h => withDatum e h (.inp h)) e) h = if h ∈ l then .inp h else Tab.get 16 e h
  | [], _, _ => by simp
  | x :: l, e, c => by
    have := c x List.mem_cons_self
    rw [List.foldl_cons, start_env h h0 l _ fun y hy => c y (List.mem_cons_of_mem _ hy), withDatum_eq, withDatumC, Tab.get_set_lt _ _ (by omega) h0]
    by_cases a : h = x <;> by_cases b : h ∈ l <;> simp [a, b]

/-- STATUS: if the check passes, the calls give what the expected tree gives. -/
theorem check_sound [NeZero p] {I : Impl p} (B : D.Basic p) {L : Ways} (W : L.Right D) (e : I.toLayout = L.toLayout) {T keep out inputs t} {E : Expected} (N : E.Natural)
    (c : check L T keep out inputs t E = true) {Q : List (List ℕ) → Prop} (h : ∃ r, (E (real p D ι)).Holds D r ∧ Q r) : Gives I D t keep out inputs ι Q := by
  intro Φ M s K inp
  have hp : L.p = p := e ▸ I.prime
  simp only [check, hp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Option.any_eq_true, Option.isSome_iff_exists] at c
  obtain ⟨⟨c1, c2⟩, u, st, n, run⟩ := c
  obtain ⟨ρ, κ, H⟩ := exists_values (p := p) D ι T c2
  replace H := right_of D ι ρ κ H
  obtain ⟨r, h, q⟩ := h
  have a := N (S := bothSig H B) (T := (T.oracle p).sig p) (f := (·.1.1)) (g := (·.1.1)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  have b := N (S := bothSig H B) (T := real p D ι) (f := (·.1.2)) (g := (·.1.2)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  have none (a : ℕ) : Mem.get (Tab.const 0 7) a = 0 := by rw [Mem.get_eq, Tab.get_const]; split <;> simp [Mem.dig]
  obtain ⟨w0, w1, w2, w3⟩ := write_cells H e (m := s.mem) (fun _ => []) st Nat.one_pos (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 K))) fun a _ => by simp only [none]; exact .none
  obtain ⟨vs, t', e1, e2, e3⟩ := tree_sound H e B hp W M run (a ▸ sets_sound H _ (b ▸ h)) (t := s) ⟨w0, fun k hk => by
    simp only [datum_eq, w1, w2] at hk ⊢
    split at hk; swap; · cases hk
    rw [if_pos ‹_›]
    rw [start_env _ ‹_› _ _ c1, Tab.get_const] at hk ⊢
    split at hk; swap; · cases hk
    rw [if_pos ‹_›]; exact ⟨c1 k ‹_›, inp k ‹_›⟩, w3 ▸ fun _ _ _ _ b => by simp at b, w2 ▸ (by decide : 1000 ≤ 65536)⟩
  exact ⟨vs, t', r, e1, e2, e3, q⟩

end NistP.GoSmall.Trace
