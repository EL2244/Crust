import Refine.Flat203.Proof.Model.Open
/-! # The opening of two tables against the listing in the order of the code -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner (point)
open Aggregate.Iop.Inner.Open (Level Code ringClaim ringWeight)
open Aggregate.Iop.Fields (K E4 cm)
open Aggregate.Flat (cat)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Registered (through bindThen switched switchSteps Table Coins places OnEntries classes3 classes1)

section
variable [F : Frame] {g : Cell Srt → Val} {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coder E)
theorem runs_bindThen (low : ℕ) : ∀ (m : ℕ) (h : E) pt, Runs g (bindThen low m h pt)
    (bindSteps c.el m ++ [.msg (c.el.pair c.el), .draw (c.el.pair c.el)]) (List.replicate (m + 1) 0)
    (bindAt (c.tape g) low (m + 1) (h, pt) >>= fun o => (c.tape g).drawE >>= fun u => pure (o, u))
  | 0, h, pt => by
    refine (Runs.send (c.el.pair c.el) fun _ => .draw (c.el.pair c.el) fun _ => .ret _).congr ?_
    rw [c.two_eq (g := g), via_pair (source_bare g), c.draw_eq, bindAt_succ, plain]
    simp only [bind_assoc, pure_bind, bindAt, List.range'_zero, List.reverse_nil, along]
    rfl
  | m + 1, h, pt => by
    refine ((Runs.send (c.el.pair c.el) fun _ => .draw c.el fun _ => runs_bindThen low m _ _).steps
      (congrArg (· ++ _) (c.rounds_succ m _)).symm rfl).congr ?_
    rw [c.two_eq (g := g), c.draw_eq, bindAt_succ (m := m + 1), plain]
    simp only [bind_assoc, pure_bind]
    rfl
/-- What a table hands to the first boundary. -/
def wordOf (t : Table) (ids : Finset ℕ) (pr pc : ℕ → E) (ch : E × E) (h : E) (x : ℕ → E) : Word' E :=
  ⟨h, fun r => ringWeight (t.code.n + t.kappa) ch (cat t.code.n pr pc) (Inner.Open.mix t.code.n r (patch t.code.n t.kappa x 0)),
    fun row => ∑ col ∈ ids, eqv t.kappa (drop t.code.n (patch t.code.n t.kappa x 0)) col * row col, t.code⟩
theorem runs_switched (t : Table) (h1 : 1 ≤ t.kappa) (ids pr pc sl) : Runs g (switched Fields.β t ids pr pc sl)
    (switchSteps c.el t) (List.replicate (1 + t.kappa) 0)
    ((c.tape g).drawE >>= fun a => (c.tape g).drawE >>= fun b =>
      bindAt (c.tape g) 0 t.kappa (ringClaim Fields.β (a, b) sl, 0) >>= fun o => (c.tape g).drawE >>= fun u =>
        pure (wordOf t ids pr pc (a, b) o.1 o.2, u)) := by
  refine ((Runs.draw (c.el.pair c.el) fun _ => (runs_bindThen c _ _ _ _).map _).steps rfl
    (by rw [Nat.sub_add_cancel h1, Nat.add_comm, List.replicate_succ])).congr ?_
  rw [via_pair (source_bare g), c.draw_eq, Nat.sub_add_cancel h1]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun a => bind_congr fun b => ?_
  rw [bindAt_patch _ _ _ _ 0 0]
  rfl
theorem group_weight' (y : Layout) (ch : E × E) (h : E) (rho x r : ℕ → E) :
    ringWeight (y.rows + y.columns) ch rho (Inner.Open.mix y.rows r (patch y.rows y.columns x 0)) =
      Group.weight ⟨rho, x, ch, h⟩ y r :=
  (group_weight y ch h rho x r r le_rfl).trans (congrArg _ (funext fun _ => ite_self _))
end

theorem positions_places {cd cd' : Code} (h : cd.n + cd.rate ≤ 32) (h' : cd'.n + cd'.rate ≤ 32) {w : List Word}
    (hw : w.length = (cd.queries + cd'.queries + 1) / 2) :
    (positions w 0 cd.queries (cd.n + cd.rate) = List.ofFn fun q => ((rd (places cd cd') fun i => w.getD i 0).1 q).val) ∧
    positions w cd.queries cd'.queries (cd'.n + cd'.rate) =
      List.ofFn fun q => ((rd (places cd cd') fun i => w.getD i 0).2 q).val := by
  constructor <;> refine List.ext_getElem (by simp [positions]) fun q h1 h2 => ?_ <;>
    simp only [List.length_ofFn] at h2 <;>
    simp only [positions, List.getElem_map, List.getElem_range', List.getElem_ofFn, rd, places, WordReading.map, Decode.rows,
      StreamProof.cut, Nat.zero_add, Nat.one_mul, Fin.val_castAdd, Fin.val_natAdd] <;>
    rw [half_eq (by omega), hw, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ‹_›)]

section
variable [F : Frame] {g : Cell Srt → Val} {E B : Type} [Field E] [Algebra K E] [Fintype E] (c : Coder E) {p : Plan}
  {roots : ℕ → Dig} {f : ℕ → F.Row → ℕ → E} {rt : Decode Unit} (k : Soft St B)
/-- The boundary at which the second table joins, and the later ones. -/
theorem walk_first (hrt : rt.w = F.hw) (hz : c.e (fun _ => 0) = 0) {i₀ i₁ j listed g₀ : ℕ} {gs : List ℕ} {v : Level}
    {vs : List Level} {R G : Word' E} {c₀ c₁ : Commit E} (zj : E) (n₀ : i₀ ≠ j) (n₁ : i₁ ≠ j)
    (s₀ : Serves (g := g) c f p roots i₀ c₀ R.fold) (s₁ : Serves (g := g) c f p roots i₁ c₁ G.fold)
    (e₀ : c₀.size = R.code.n ∧ c₀.rate = R.code.rate ∧ c₀.queries = R.code.queries ∧ R.code.n + R.code.rate ≤ 32)
    (e₁ : c₁.size = G.code.n ∧ c₁.rate = G.code.rate ∧ c₁.queries = G.code.queries ∧ G.code.n + G.code.rate ≤ 32)
    (h₀ : g₀ ≠ 0) (hg : ∀ b ∈ gs, b ≠ 0) (hl : gs.length = vs.length + 1) (f1 : 1 ≤ v.fold) (f2 : v.fold ≤ R.code.n + 1)
    (hli : listed ≤ 2 ^ v.fold) (p1 : (F.tree j).val = 16 + 0) (p2 : p.depth j = R.code.n + 1 - v.fold + v.rate)
    (p3 : p.width j = c.d * listed) (p4 : ∀ row i, f j (F.row j row) i = c.e (wordsAt row (c.d * i)))
    (hp : Planned c f p j 1 (R.code.n + 1 - v.fold) vs) :
    walkOn g p (fun _ _ => k) (through f (Aggregate.Registered.joined cm i₀ i₁ j (g₀ :: gs) (v :: vs) R G zj))
      (.msg rt :: .draw c.el :: .msg c.el :: .draw (Decode.word.pair ((places R.code G.code).pair c.el)) ::
        (bindSteps c.el v.fold ++ boundarySteps c.el c.lst rt vs (v.code (R.code.n + 1))))
      (0 :: g₀ :: (List.replicate v.fold 0 ++ boundaryGrinds gs vs (R.code.n + 1 - v.fold))) roots =
    Opened.level (c.tape g) ⟨R.h + zj * G.h, R.code.n + 1, 0, [], []⟩ 0 v g₀ c₀ (some c₁) listed >>= fun x =>
      levels (c.tape g) 1 vs gs x >>= fun x => last (c.tape g) (gs.getD vs.length 0) x >>= fun e =>
      Soft.need (Closes g (c.tape g) e.1 (R.code.n + 1) (fun i => if i = 0 then 1 + e.1.point R.code.n else if i = 1 then
          e.1.point R.code.n * ∏ b ∈ Ico G.code.n R.code.n, (1 + e.1.point b) else 1)
        ((1 + e.1.point R.code.n) * R.w e.1.point +
          e.1.point R.code.n * (∏ b ∈ Ico G.code.n R.code.n, (1 + e.1.point b)) * zj * G.w e.1.point) e.2) >>= fun _ => k := by
  rw [Aggregate.Registered.joined, through, walk_commit, Opened.level, hrt]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun w => ?_
  rw [through_after, walk_draw, c.draw_eq]
  refine bind_congr fun z => ?_
  rw [through, walk_send, c.read_eq (g := g)]
  refine bind_congr fun vd => ?_
  rw [through_after, walk_ground _ h₀, via_pair (source_bare g), c.draw_eq, via, Opened.query]
  simp only [bind_assoc, pure_bind, Option.elim]
  refine bind_congr fun _ => ?_
  rw [e₀.2.2.1, e₁.2.2.1]
  refine (source_bare g).congr _ fun iw hw => bind_congr fun γ => (need_true _).symm.trans ?_
  obtain ⟨x₀, x₁⟩ := positions_places e₀.2.2.2 e₁.2.2.2 hw
  have up : ∀ {i c' fold}, i ≠ j → Serves (g := g) c f p roots i c' fold →
      Serves (g := g) c f p (Function.update roots j (digOf w)) i c' fold := fun n s =>
    ⟨s.tree, s.depth, s.width, by rw [Function.update_of_ne n, s.root], s.fold⟩
  refine walk_add c (up n₀ s₀) _ (by rw [Commit.depth, e₀.1, e₀.2.1, e₀.2.2.1]; exact x₀) γ _ _ _ _
    fun rows a₀ v₀ w₀ => ?_
  refine (walk_add c (up n₁ s₁) _ (first := R.code.queries) (by rw [Commit.depth, e₁.1, e₁.2.1, e₁.2.2.1]; exact x₁) γ 0 _ _ _
    fun rows' a₁ v₁ w₁ => ?_).trans (by rw [pow_zero, mul_one])
  rw [pow_zero] at v₁ w₁
  simp only [one_mul, e₀.1, e₁.1] at v₁ w₀ w₁
  dsimp only
  rw [through_after, walk_bind, bindAt_patch _ (R.code.n + 1 - v.fold) _ _ 0 0, v₀, v₁,
    show ∀ A B C D : E, A + B + (C + D) = A + C + D + B from fun _ _ _ _ => by ring]
  refine need_step fun x => ?_
  rw [through_after, walk_check, Soft.need_and_bind]
  have top : ∀ r, Inner.Open.mix (R.code.n + 1 - v.fold) r (patch (R.code.n + 1 - v.fold) v.fold x.2 0) R.code.n =
      patch (R.code.n + 1 - v.fold) v.fold x.2 0 R.code.n := fun r => if_neg (by omega)
  exact walk_boundaries (total := R.code.n + 1) (factor := fun pt i => if i = 0 then 1 + pt R.code.n else if i = 1 then
      pt R.code.n * ∏ b ∈ Ico G.code.n R.code.n, (1 + pt b) else 1)
    (switched := fun pt => (1 + pt R.code.n) * R.w pt + pt R.code.n * (∏ b ∈ Ico G.code.n R.code.n, (1 + pt b)) * zj * G.w pt)
    c k hrt vs gs j 1 _
    ⟨x.1, R.code.n + 1 - v.fold, patch (R.code.n + 1 - v.fold) v.fold x.2 0, [] ++ [a₀] ++ [a₁], [] ++ [(γ, z, R.code.n + 1)]⟩
    ⟨16 + 0, digOf w, R.code.n + 1 - v.fold, v.rate, v.queries, min listed (2 ^ v.fold),
      eqv v.fold (drop (R.code.n + 1 - v.fold) (patch (R.code.n + 1 - v.fold) v.fold x.2 0))⟩
    ⟨x.1, fun r => Aggregate.Registered.joinedWeight cm R G zj z (rd (places R.code G.code) fun i => iw.getD i 0, γ)
        (Inner.Open.mix (R.code.n + 1 - v.fold) r (patch (R.code.n + 1 - v.fold) v.fold x.2 0)),
      fun row => Inner.Open.ext v.fold (fun k => row k) (drop (R.code.n + 1 - v.fold) (patch (R.code.n + 1 - v.fold) v.fold x.2 0)),
      v.code (R.code.n + 1)⟩ _ hl hg
    ⟨p1, p2, by rw [p3, Commit.width, if_neg (by simp), min_eq_left hli]; rfl, Function.update_self .., fun row hr => by
      simp only [Commit.width, if_neg (show ¬ 16 + 0 < 16 by decide), min_eq_left hli] at hr
      simp only [Inner.Open.ext, Commit.fold, if_neg (show ¬ 16 + 0 < 16 by decide), min_eq_left hli, p4]
      refine (sum_subset (range_subset_range.2 hli) fun i _ hi => ?_).symm
      have : c.d * listed ≤ c.d * i := Nat.mul_le_mul_left _ (by simpa using hi)
      rw [show wordsAt row (c.d * i) = fun _ => 0 from funext fun l =>
        List.getD_eq_default _ _ (by rw [hr]; exact this.trans (Nat.le_add_right _ _)), hz, mul_zero]⟩ hp
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _, fun r => by
      simp only [Aggregate.Registered.joinedWeight, Opened.weight, w₀, w₁, oodTerm_eq _ _ fun _ _ => rfl]
      simp [sum_range_succ]
      ring,
      fun pt i hi => by rw [if_neg (by simp at hi; omega), if_neg (by simp at hi; omega)], fun r => by
      simp only [if_true, top, Nat.lt_succ_iff, List.nil_append, List.forall_mem_append, List.forall_mem_singleton]
      tauto⟩
end

variable {E B : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (c : Coins E) [Fact (c.hw ≤ 8)]
/-- Elements as the words of their limbs. -/
def coderOf : Coder E where
  d := c.d
  e w := c.limbs fun i => w i
  el := c.el
  lst := c.list
  el_w := Nat.mul_one _
  el_rd f := congrArg c.limbs (funext fun j => congrArg f (by simp [Decode.word]))
  lst_w _ := rfl
  lst_rd n f i := congrArg c.limbs (funext fun j => congrArg f (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))
/-- The three claims on the second table: the sample at p, and the claims k and r. -/
def foldClaims (n : ℕ) (p : ℕ → E) (v : E) (k r : OnEntries E) (t : ℕ) : Claim E :=
  if t = 0 then ⟨p, drop (n + 6) p, fun b => algebraMap K E (Fields.word (2 ^ b)), v⟩
  else if t = 1 then ⟨k.entry, k.word, eqv 6 k.bit, k.val⟩ else ⟨r.entry, r.word, eqv 6 r.bit, r.val⟩
theorem limbs_three : Aggregate.Registered.three.limbs (fun _ => 0) = 0 := by
  show Fields.of4 0 0 0 0 = 0
  simp [Fields.of4, Fields.word]
theorem limbs_one : Aggregate.Registered.one.limbs (fun _ => 0) = 0 := by
  show Aggregate.Registered.of3 (fun _ => 0) = 0
  simp [Aggregate.Registered.of3, Fields.word]

variable {y : Aggregate.Registered.Sys} (P : Aggregate.Registered.Pub) {v : Level} {vs : List Level}
theorem class_facts (hm : y ∈ classes3 ++ classes1) (hv : y.levels = v :: vs) : letI := Aggregate.Registered.frame c
    (y.first.n = y.lo + 13 ∧ y.lo < y.n ∧ y.second.n ≤ y.n + 6 ∧ y.first.n + y.first.rate ≤ 32 ∧
      y.second.n + y.second.rate ≤ 32 ∧ 1 ≤ v.fold ∧ v.fold ≤ y.first.n + 1 ∧
      2 ^ (v.fold - 1) + 2 ^ (y.second.n + v.fold - (y.first.n + 1)) ≤ 2 ^ v.fold ∧
      8 * ((2 ^ (y.n + 6) + 2 ^ y.second.n - 1) / 2 ^ y.second.n) = 2 ^ (y.n + 9 - y.second.n) ∧
      y.pow.length = vs.length + 2 ∧ ∀ b ∈ y.pow, b ≠ 0) ∧
    Planned (coderOf c) c.row (Aggregate.Registered.trees c y P) 3 1 (y.first.n + 1 - v.fold) vs := by
  simp only [classes3, classes1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hv <;> refine ⟨by decide, ?_⟩ <;>
    repeat first | exact trivial | refine ⟨by decide, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩

/-- The coin that opens the code's listing is drawn in the model's run before. -/
theorem walk_joined (hz : c.limbs (fun _ => 0) = 0) (hm : y ∈ classes3 ++ classes1) (hv : y.levels = v :: vs) :
    letI := Aggregate.Registered.frame c
    ∀ (g : Cell Srt → Val) (k : Soft St B) (roots : ℕ → Dig) (zo q : ℕ → E) (val : E) (p₂ : ℕ → E) (v₂ : E) (a b : OnEntries E),
    (((coderOf c).tape g).drawE >>= fun _ => walkOn g (Aggregate.Registered.trees c y P) (fun _ _ => k)
      (through c.row (y.opening P.slots ⟨drop y.lo zo, drop 13 q, cat y.lo zo q, val⟩ p₂ v₂ a b)) (c.openSteps y)
      y.openGrinds roots) =
    openingJoined g ((coderOf c).tape g) ⟨y.n, 13, y.lo, 0, 1⟩ ⟨y.n + 6, 3, y.second.n, 3, 8⟩ P.slots y.first.rate
      y.first.queries y.second.rate y.second.queries (2 ^ (v.fold - 1) + 2 ^ (y.second.n + v.fold - (y.first.n + 1))) v vs
      y.pow (roots 1) (roots 2) ⟨zo, q, eqv 6 (drop 13 q), val⟩ (foldClaims y.n p₂ v₂ a b) >>= fun _ => k := by
  let _ := Aggregate.Registered.frame c
  intro g k roots zo q val p₂ v₂ a b
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩, hp⟩ := class_facts c P hm hv
  obtain ⟨g₀, gs, hg⟩ : ∃ g₀ gs, y.pow = g₀ :: gs := List.exists_cons_of_length_pos (by omega)
  set y₁ : Layout := ⟨y.n, 13, y.lo, 0, 1⟩ with e₁
  set y₂ : Layout := ⟨y.n + 6, 3, y.second.n, 3, 8⟩ with e₂
  have r1 : y₁.rows = y.t₁.code.n := f1.symm
  have c1 : y₁.columns = y.t₁.kappa := by show y.n + 13 - (y.lo + 13 - 0) = y.n - y.lo; omega
  have r2 : y₂.rows = y.t₂.code.n := rfl
  have c2 : y₂.columns = y.t₂.kappa := rfl
  have lead : List.replicate y.lead 0 = List.replicate (1 + y.t₁.kappa) 0 ++
      (List.replicate (6 + y.t₂.kappa + y.t₂.code.n) 0 ++ List.replicate (1 + y.t₂.kappa) 0) := by
    rw [← List.replicate_add, ← List.replicate_add]
    congr 1
    show 1 + y.t₁.kappa + (y.n + 15) + (1 + y.t₂.kappa) = 1 + y.t₁.kappa + (6 + (y.n + 9 - y.second.n) + y.second.n + (1 + y.t₂.kappa))
    omega
  simp only [openingJoined, group, single, aligned, if_true, if_neg (show ¬ 3 = 1 by decide), bind_assoc, pure_bind]
  refine bind_congr fun _ => ?_
  rw [Aggregate.Registered.Sys.opening, Aggregate.Registered.openingOf, through_after, Coins.openSteps, hv, hg,
    Aggregate.Registered.openingSteps, Aggregate.Registered.bothSteps, Aggregate.Registered.Sys.openGrinds, lead, hv, hg,
    boundaryGrinds, Aggregate.Registered.both, Iop.after]
  simp only [List.append_assoc, List.cons_append]
  refine (walk_send _ ((coderOf c).lst 64) ..).trans ((coderOf c).list_eq (g := g) 64 fun sl => ?_)
  rw [walk_check, sum_point, point_fin, after_bind]
  refine bind_congr fun _ => (runs_switched (coderOf c) y.t₁ (by show 1 ≤ y.n - y.lo; omega) _ _ _ _ ..).trans ?_
  simp only [bind_assoc, pure_bind, c1]
  refine bind_congr fun a₁ => bind_congr fun b₁ => bind_congr fun o₁ => bind_congr fun u => ?_
  rw [after_bind]
  refine ((coderOf c).runs_bind (g := g) 0 _ _ 0 ..).trans ?_
  rw [Fin.sum_univ_three, sum_range_succ, sum_range_succ, sum_range_one]
  refine bind_congr fun o => ?_
  refine (walk_send _ ((coderOf c).lst 64) ..).trans ((coderOf c).list_eq (g := g) 64 fun sl₂ => ?_)
  rw [walk_check, point_fin]
  refine Soft.need_congr_bind ?_ fun _ => ?_
  · have e : ∀ (s w bt : ℕ → E) (x : E), eqPt y₂.rows (y₂.rowOf ⟨s, w, bt, x⟩) (drop (6 + y₂.columns) o.2) *
        eqPt y₂.columns (y₂.columnOf ⟨s, w, bt, x⟩) (drop 6 o.2) = eqPt y.t₂.code.n s (drop (6 + y.t₂.kappa) o.2) *
          Inner.Open.ext y.t₂.kappa (eqv y.t₂.kappa (cat 3 w (drop y.second.n s))) (drop 6 o.2) := fun s w bt x => by
      rw [ext_eqv]
      exact congrArg₂ _ (eqPt_agree (fun b hb => if_pos hb) fun _ _ => rfl)
        (eqPt_agree (fun b _ => by simp [Layout.columnOf, e₂, cat, drop]) fun _ _ => rfl)
    rw [eq_comm, Flat.ext, show 2 ^ 6 = 64 from rfl, sum_point, Fin.sum_univ_three, sum_range_succ, sum_range_succ,
      sum_range_one]
    simp only [foldClaims, if_true, if_neg (show ¬ 1 = 0 by decide), if_neg (show ¬ 2 = 0 by decide),
      if_neg (show ¬ 2 = 1 by decide), e, mul_assoc]
    rfl
  rw [Aggregate.Circuit.Rounds.Prot.map, after_bind]
  refine (runs_switched (coderOf c) y.t₂ (by show 1 ≤ y.n + 9 - y.second.n; omega) _ _ _ _ ..).trans ?_
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun a₂ => bind_congr fun b₂ => bind_congr fun o₂ => bind_congr fun join => ?_
  rw [hg] at f10 f11
  have := walk_first (g := g) (p := Aggregate.Registered.trees c y P) (roots := roots) (f := c.row) (rt := c.root) (coderOf c) k
    (Nat.mul_one _) hz (i₀ := 1) (i₁ := 2) (j := 3) (g₀ := g₀) (gs := gs) (v := v) (vs := vs)
    (R := wordOf y.t₁ (range (y.cols P.slots)) (cat y.lo zo q) (drop y.lo zo) (a₁, b₁) o₁.1 o₁.2)
    (G := wordOf y.t₂ (range (2 ^ y.t₂.kappa)) (drop (6 + y.t₂.kappa) o.2) (drop 6 o.2) (a₂, b₂) o₂.1 o₂.2)
    (c₀ := Group.commit ⟨cat y₁.rows (cat y.lo zo q) (drop y.lo zo), o₁.2, (a₁, b₁), o₁.1⟩ y₁ 1 (roots 1) P.slots y.first.rate
      y.first.queries)
    (c₁ := Group.commit ⟨cat y₂.rows (drop (6 + y₂.columns) o.2) (drop 6 o.2), o₂.2, (a₂, b₂), o₂.1⟩ y₂ 2 (roots 2)
      (2 ^ y₂.slotBits) y.second.rate y.second.queries) join (by decide) (by decide)
    ⟨rfl, by rw [Commit.depth, Group.commit, r1]; rfl,
      by simp [Aggregate.Registered.trees, Aggregate.Registered.Sys.width, Aggregate.Registered.Sys.cols, Commit.width,
        Group.commit, Layout.listed, e₁], rfl, fun row _ => by
      simp only [wordOf, Commit.fold, Group.commit, Layout.listed, Layout.column, e₁, Nat.one_mul, Nat.mod_one, Nat.div_one,
        pow_zero, Nat.mul_one, Nat.zero_add, if_pos (show 1 < 16 by decide)]
      exact sum_congr rfl fun j _ => by rw [eqv_agree (drop_patch _ _ o₁.2), ← c1]; rfl⟩
    ⟨rfl, rfl, f9.symm, rfl, fun row _ => by
      simp only [wordOf, Commit.fold, Group.commit, Layout.listed, Layout.column, e₂, f9, if_pos (show 2 < 16 by decide)]
      refine sum_congr rfl fun j _ => ?_
      rw [eqv_agree (drop_patch _ _ o₂.2), show j % 8 + j / 8 * 2 ^ 3 = j by omega]
      rfl⟩
    ⟨r1, rfl, rfl, f4⟩ ⟨rfl, rfl, rfl, f5⟩ (f11 _ (by simp)) (fun b hb => f11 b (by simp [hb])) (by simpa using f10) f6 f7 f8 rfl
    (by simp [Aggregate.Registered.trees, Aggregate.Registered.Sys.treeCodes, hv, codes, codes_zero, Level.code]; rfl)
    (by simp [Aggregate.Registered.trees, Aggregate.Registered.Sys.width, hv]; rfl) (fun _ _ => rfl) hp
  have W₁ : (wordOf y.t₁ (range (y.cols P.slots)) (cat y.lo zo q) (drop y.lo zo) (a₁, b₁) o₁.1 o₁.2).w =
      Group.weight ⟨cat y₁.rows (cat y.lo zo q) (drop y.lo zo), o₁.2, (a₁, b₁), o₁.1⟩ y₁ := funext fun r => by
    rw [wordOf, ← r1, ← c1]
    exact group_weight' ..
  have W₂ : (wordOf y.t₂ (range (2 ^ y.t₂.kappa)) (drop (6 + y.t₂.kappa) o.2) (drop 6 o.2) (a₂, b₂) o₂.1 o₂.2).w =
      Group.weight ⟨cat y₂.rows (drop (6 + y₂.columns) o.2) (drop 6 o.2), o₂.2, (a₂, b₂), o₂.1⟩ y₂ :=
    funext fun r => group_weight' y₂ ..
  rw [W₁, W₂] at this
  refine this.trans ?_
  rw [show (wordOf y.t₁ (range (y.cols P.slots)) (cat y.lo zo q) (drop y.lo zo) (a₁, b₁) o₁.1 o₁.2).code.n = y₁.rows from r1.symm]
  rfl

end Refine.Flat203
