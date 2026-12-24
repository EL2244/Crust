import RangeKeys.Proof.Plan
import RangeKeys.Proof.GuardsBase
/-! # The game whose log shows a clash

It takes the steps of the unguarded game. A test also reads the digest of the lot, and the last step reads `H` at the
forged message and at another message that was held under the same digest. -/
noncomputable section
namespace RangeKeys.Guard
open Common Common.Hop ShortLived Classical Finset Function Clash
open scoped ENNReal
variable {G : Setting} {Q' α : Type} {R' : Q' → Type} (E : Fin G.f ↪ Party G)

def watched : Cell G → Bool | .inl _ | .inr (.cm ..) | .inr (.sealed _) => true | _ => false
/-- The 64 bytes that an answer begins with. -/
def marked : (z : Cell G) → Cell.Ans G z → Bytes
  | .inl _, o => take 64 o | .inr (.cm ..), d => List.ofFn d | .inr (.sealed _), o => List.ofFn o.1 | _, _ => []
/-- `answerG` on private oracles. -/
def answerAt (u : Shown G) (e : Label G) (op : Op) : Under R' (Cell.Ans G) (Dig × Cover G) :=
  match (u e).filter (·.1 = op) with
  | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> cell (.sealed e)
  | none => (cell (.cm e op) : Under R' (Cell.Ans G) Dig) >>= fun d => (d, ·) <$> cell (.pad e d)
theorem answerG_route (u : Shown G) (e : Label G) (op : Op) :
    (answerG e op u).via (route (R' := R')) = (·, u) <$> answerAt u e op := by
  unfold answerG answerAt
  show Prog.via route ((match (u e).filter (·.1 = op) with
    | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> own (.sealed e)
    | none => do let d : Dig ← own (.cm e op); pure (d, ← own (.pad e d)) : Sim G _) u) = _
  cases (u e).filter (·.1 = op) <;> rfl
abbrev Ideal (G : Setting) := Meet G Nothing (Cell.Ans G) (Shown G)
def plain : Ideal G := fun A x u => (simulated E A none x u).via route
def meetI (guard : Bool) : Ideal G := fun A x u => match guard, x with
  | false, .test e op => ((some <$> answerG e op : Sim G _) u).via route
  | _, x => (simulated E A none x u).via route
theorem idealGame_eq (guard : Bool) : idealGame E guard = judged (Cell.law G) cellH (fun _ => none) (meetI E guard) guard := rfl
def meetS : Ideal G := fun A x u => match x with
  | .test e op => (fun o => (some o, u)) <$> (cell (.sealed e) >>= fun _ => answerAt u e op)
  | x => plain E A x u
/-- Another message that was held under the key with the digest `mu`, if there is one. -/
def twin (a : Rho × Mat) (f : Forgery G) (s : State G) (mu : Bytes) : Bytes := epsilon fun m => m ≠ f.msg ∧
  ∃ κ l v r t, (s.proc κ l).req v = some r ∧ r.msg = m ∧ r.mu = mu ∧ (s.proc κ l).t = some t ∧
    (PK.of a t).encode = f.pk.encode
def lastS (a : Rho × Mat) (f : Forgery G) (s : State G) : Under Nothing (Cell.Ans G) Bool := do
  let tr ← cellH f.pk.encode; let o ← cellH (take 64 tr ++ f.msg); let _ ← cellH (take 64 tr ++ twin a f s (take 64 o))
  pure false
def spyGame : Verdict G :=
  around (Cell.law G) (fun _ => sample (unif _)) cellH (fun _ => none) (meetS E) fun a _ f s => lastS a f s

def isTest : Need G ⊕ Party G × Bytes → Bool | .inl (.test ..) => true | _ => false
theorem meetI_test (A e op u) : meetI E false A (.test e op) u = (·, u) <$> (some <$> answerAt u e op) := by
  show Prog.via route ((fun r : _ × Shown G => (some r.1, r.2)) <$> answerG e op u) = _
  rw [Common.via_map, answerG_route]; simp
theorem meetG_test (A e op u) : meetI E true A (.test e op) u =
    (·, u) <$> if e.2.1 ∈ G.C ∨ (u e).map (·.1) = some op then some <$> answerAt u e op else pure none := by
  show Prog.via route ((if e.2.1 ∈ G.C ∨ (u e).map (·.1) = some op then some <$> answerG e op else pure none : Sim G _) u) = _
  split
  · exact meetI_test E A e op u
  · rfl
theorem meetS_test (A e op u) : meetS E A (.test e op) u =
    (·, u) <$> (some <$> (cell (.sealed e) >>= fun _ => answerAt u e op)) := by simp [meetS]
theorem meetI_plain (b A) {x : Need G} (h : isTest (.inl x) = false) : meetI E b A x = plain E A x := by
  cases b <;> cases x <;> first | rfl | simp [isTest] at h
theorem meetS_plain (A) {x : Need G} (h : isTest (.inl x) = false) : meetS E A x = plain E A x := by
  cases x <;> first | rfl | simp [isTest] at h
theorem around_host {Z σ I' α' : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h start)
    (M : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α') (x : Move G) (u) :
    (around ν src h start M last).host x u = (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
      (host u.1.1 x u.2.1).serve (meetAll h M u.1.1.2 u.1.2) u.2.2 := by
  simp only [around, Law.nest, Functor.map_map]

/-! ## Marks are spread, and the game's calls are counted -/
theorem ofReal_half : ENNReal.ofReal (1 / 2 ^ 512) = 1 / 2 ^ 512 := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
theorem mean_dig (b : Bytes) : mean (unif Dig) (fun d => ind (List.ofFn d = b)) ≤ 1 / 2 ^ 512 := by
  have := mean_ind_mem_le (unif Dig) (ε := 1 / 2 ^ 512) (fun d => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul,
      Nat.cast_pow, Nat.cast_ofNat, one_div]) {d | List.ofFn d = b} 1 (Set.encard_le_one_iff.2 fun _ _ h h' => List.ofFn_injective (h.trans h'.symm))
  simpa using this
theorem spread : Spread (spyGame E) watched marked (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, ofReal_half]
  match z, w with
  | .inl x, _ =>
    show mean (unif Out) (fun o => ind (take 64 o = marked z' y')) ≤ _
    simpa using mean_take_set 64 (by norm_num) {marked z' y'} 1 (by simp)
  | .inr (.cm e op), _ => exact mean_dig _
  | .inr (.sealed e), _ =>
    show mean (unif (Dig × Cover G)) (fun o => ind (List.ofFn o.1 = marked z' y')) ≤ _
    rw [mean_unif_prod]; simpa using mean_dig _
theorem weigh_answerAt (u : Shown G) (e op k) : Weigh (fun _ : Empty => false) k (answerAt (R' := Nothing) u e op) 2 := by
  unfold answerAt; split
  · exact weigh_map _ (weigh_side _ (by norm_num))
  · exact weigh_bind (n := 1) (m := 1) (weigh_side _ le_rfl) fun _ => weigh_map _ (weigh_side _ le_rfl)
theorem spy_profile : (spyGame E).Profile Move.isHash (fun _ => false) fun _ => 2 := by
  intro x s h
  cases x with
  | hash y => exact ⟨cellH y, rfl, fun _ => weigh_side _ (by norm_num)⟩
  | commit e op =>
    refine ⟨answerAt s.2.2 e op, ?_, weigh_answerAt _ e op⟩
    refine (around_host ..).trans ?_
    simp only [host, serve_map, serve_call, meetAll, meetS, plain, simulated, answerG_route, Functor.map_map]
    rfl
  | ask => simp [Move.isHash] at h
  | sign => simp [Move.isHash] at h
end RangeKeys.Guard
