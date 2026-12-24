import Twins.ToyJoins
/-! The signed branch in a light twin: application, F, F' and the signer's hash are code. -/
open Classical
noncomputable section
namespace LazyTwins.LightBranchToy
open Sys JoinToy
variable {K : Type} [Field K] (ha hs F' : K → K) (F : K → K × K)
def su (s : K) : P (T K) (K × K) := .ret (hs s, s)
def Z (k : K) : Signed (T K) K K K :=
  ⟨(), fun _ W _ => .ret (ha W.x), fun _ W => W.br, fun s => test (F s = F 0), fun s => .ret (k - F' 0 + F' s),
    fun k r g => test (r = 0 ∧ hs g = k), 0, k⟩
def ap (k : K) (W : Rec K) : P (T K) K := match W.br with
  | none => .ret (ha W.x)
  | some x => (test (() = ())).bind fun _ => ((Z ha hs F' F k).chk x.1).bind fun _ => ((Z ha hs F' F k).kf x.1).bind fun j =>
      ((Z ha hs F' F k).vf j W.root x.2).bind fun _ => .ret W.root
def chk (k r : K) (R : Rec K) : Prop := R.root = r ∧ run (fun _ => none) (ap ha hs F' F k R) = some R.root
def S (k : K) : Sys (T K) :=
  { JoinToy.S 0 with
    ev := fun R x => if chk ha hs F' F k x.1 R then 0 else x.2
    bad := fun _ _ m s v => (∃ R ∈ s.1, ¬ chk ha hs F' F k m.1 R) ∧ v.2 = 0
    valid := fun s W => ∃ r, s.x = .inr r ∧ chk ha hs F' F k r W
    pairs := fun _ _ => [], app := fun _ W _ => ap ha hs F' F k W, trap := fun _ _ => False, isApp := fun _ => False, cst := [] }
variable {ha hs F' F} {k : K}
theorem plants : (Z ha hs F' F k).Plants (S ha hs F' F k) where
  key := congrArg some (sub_add_cancel _ _)
  app i W rs := by rcases W with ⟨_, _, _, _ | _⟩ <;> rfl
theorem sound : (S ha hs F' F k).Sound where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ d := d.elim
  HGates := by
    rintro O s W - ⟨r, e, rfl, c⟩ t
    exact ⟨⟨fun _ => (0, []), by rw [e]; rfl, fun _ => rfl, rfl, fun _ m => (nomatch m), rfl, fun n => (n rfl).elim⟩,
      .inl (run_mono (B := fun _ => none) (fun _ _ e => nomatch e) c)⟩
  norec _ _ _ m := nomatch m
  HProof s lam R t v0 _ l g d e _ n := by
    rcases t with _ | ⟨⟨m, ⟨_, o⟩, v⟩, _ | _⟩ <;> cases l
    cases g; cases d
    exact ⟨⟨_, rfl, by_contra fun x => n.1 ⟨⟨_, rfl, x⟩, (e.trans (if_neg x)).symm⟩⟩, rfl⟩
theorem keys {D} : (S ha hs F' F k).Keys D := ⟨(JoinToy.keys (b := 0) fun _ => id).inj, fun _ => rfl, List.nil_subset _⟩
/-- with the signature s, the root 0 is accepted for every function O -/
theorem branch (s : K) (O : (T K).C → K × K) : ∃ u Rs, u.root = 0 ∧ run (some ∘ O) ((S ha hs F' F (hs s)).TV u Rs) = some () := by
  let R : Rec K := ⟨[], 0, 0, some (0, s)⟩
  have c : chk ha hs F' F (hs s) 0 R := ⟨rfl, by simp [R, ap, Z, test]⟩
  let m := O (.inr R); let z := O (.inl (.step 0 0 (0, m.1)))
  refine ⟨⟨(), 0, 0, (), m.1, 0, (), [(0, m.1)], fun _ => [], fun _ => ((), [])⟩, _, rfl,
    TV_ok (o := (z.1, [((0, m.1), z)])) (X := [(⟨(), m.1, (0, z.2), 0⟩, R)]) (List.forall_mem_cons.2 ⟨⟨⟨m, rfl, rfl⟩,
      (if_pos c).symm, fun _ m => (nomatch m), fun _ m => nomatch m⟩, by simp⟩)
      (by simp) ?_ ⟨fun _ _ => trivial, fun _ => trivial⟩ List.mem_cons_self⟩
  exact run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩, run_bind_some.2 ⟨_,
    rfl, run_bind_some.2 ⟨(), rfl, run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩⟩⟩
variable [Fintype K]
theorem rare : (S ha hs F' F k).RareRows id (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 :=
  have R := JoinToy.rare (K := K) (b := 0)
  ⟨R.dg, R.ok, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ e => e.elim,
    fun _ _ _ _ => Toy.dens_snd {0} (fun _ e => Finset.mem_singleton.2 e.2) (by simp), R.fbad, R.root, R.kn, R.pos⟩
/-- **Signed branch, light, closed** for parties that first ask for the one signable root, F injective:
both machine terms are 0, so each accepted root is a value of ha or the signed root. -/
theorem closed_signed (hF : F.Injective) {Γ : Type} {q : ℕ} (A : K → K → Game (T K).C (K × K) K K Γ) (hq : ∀ b a, (A b a).Calls [] q)
    (bl : Γ → List (Node (T K))) : game (su hs) dv (fun b => .dev 0 (A b)) (fun b x E =>
      (∀ u ∈ bl x.1, (S ha hs F' F b).AccM E u) ∧ ∃ u ∈ bl x.1, u.root ∉ x.2.map (·.1) ∧ ∀ y, ha y ≠ u.root) ≤
      q * (3 * q + 7) / Fintype.card K := by
  have := signed (su hs) dv (S ha hs F' F) (fun _ => []) (Z ha hs F' F) (fun _ => plants) (fun _ => twin_of sound rare (kap_le q))
    (fun _ _ _ _ _ _ x p m => by cases x; exact .inl m) bl (fun b => .dev 0 (A b)) (by positivity) fun s o D x r E y D' z _ => by
      cases x
      exact List.countP_le_length.trans (z.length_le.trans (by simpa using (play_ends _ y).2 (hq _) (by simp)))
  have z := (game_zero (su hs) dv (fun b => .dev 0 (A b)) fun _ _ _ => not_false).le
  refine le_trans (game_or _ dv _ fun b x E y => .inl ?_) ((add_le_add (add_le_add (this.trans (add_le_add (add_le_add
    (add_le_add le_rfl (?_ : _ ≤ (0:ℝ))) (?_ : _ ≤ (0:ℝ))) (game_zero _ dv _ ?_).le)) z) z).trans_eq (by ring))
  · obtain ⟨y, u, m, n, e⟩ := y
    refine ⟨y, fun ⟨_, _, ⟨_, g⟩, l⟩ => ?_⟩
    obtain ⟨r, r1, r2⟩ := g u m
    exact (l r r1).elim (fun a => e _ ((Option.some.inj a).trans r2.2.2)) fun a => n (r2.2.2 ▸ a.2)
  · exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun s _ => (if_pos ⟨⟨keys, fun _ => id, fun _ m => nomatch m⟩, trivial⟩).le)
      (by positivity)
  · refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun s _ => ?_) (by positivity)
    change prr _ _ _ ≤ 0
    refine ex_le fun r E y => (if_neg ?_).le
    rintro ⟨a, m, f, -, f1, f2⟩
    exact f1 (List.mem_map.2 ⟨_, (play_ends (l := []) (n := 0) (Game.forger _ (A _ _) _ _) y).1 a m List.mem_cons_self,
      (run_test.1 f2).1.symm⟩)
  · rintro b x E ⟨-, f, -, n, e⟩
    exact n (hF (run_test.1 e))
end LazyTwins.LightBranchToy
