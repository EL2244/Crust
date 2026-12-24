import Selection.Proof.Sdith.Keys
import Selection.Proof.Sdith.Tree
import Selection.Proof.Sdith.Rec
/-! Correctness, for real and for simulated triples. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure ev_lift lift_det det_bind det_ask det_lift)
variable {P : Params} {α : Type}

theorem admissible_le {x} {i : Indices P} (h : admissible x = some i) : i.cover.length ≤ P.tOpen := by
  unfold admissible at h
  split at h
  · dsimp only at h
    split at h
    · cases h; assumption
    · cases h
  · cases h

theorem challengeAt_le (f : Fns P) {row ctr} {i : Indices P} (h : ev (S := O P) f (challengeAt row ctr) = some i) :
    i.cover.length ≤ P.tOpen := by
  unfold challengeAt at h
  split at h
  · simp only [ev_bind] at h
    split at h
    · exact admissible_le h
    · cases h
  · simp only [ev_bind, ev_pure] at h
    split at h
    · exact admissible_le h
    · cases h

theorem search_spec (f : Fns P) {row n ctr i} (h : ev (S := O P) f (search row n) = some (ctr, i)) :
    ev (S := O P) f (challengeAt row ctr) = some i := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [search, ev_bind] at h
    split at h
    · cases h; assumption
    · exact ih h

theorem det_sample (row) : Deterministic (sampleChallenge (P := P) row) := det_search _ _
theorem sample_spec (f : Fns P) {row ctr i} (h : ev (S := O P) f (sampleChallenge row) = some (ctr, i)) :
    ev (S := O P) f (challengeAt row ctr) = some i := search_spec f (n := 2 ^ 32) h

/-! Orders on the wire. -/

theorem rearrange_map [Inhabited α] {names names' : List Nat} (h : ∀ v ∈ names', v ∈ names) (g : Nat → α) (pad : List α) :
    rearrange names names' (names.map g ++ pad) = names'.map g := by
  refine List.map_congr_left fun v hv => ?_
  have : names.zip (names.map g ++ pad) = names.map fun v => (v, g v) := by
    clear h
    induction names with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [this, lookup_map, ite_eq_left (h v hv)]; rfl

theorem exists_map [Inhabited α] {names : List Nat} (hn : names.Nodup) {xs : List α} (h : xs.length = names.length) :
    ∃ g : Nat → α, xs = names.map g := by
  induction names generalizing xs with
  | nil => exact ⟨fun _ => default, List.eq_nil_of_length_eq_zero h⟩
  | cons a l ih =>
    match xs, h with
    | x :: xs, h =>
      have ⟨ha, hl⟩ := List.nodup_cons.1 hn
      obtain ⟨g, rfl⟩ := ih hl (Nat.succ.inj h)
      refine ⟨fun v => if v = a then x else g v, ?_⟩
      rw [List.map_cons, ite_eq_left rfl]
      exact congrArg _ (List.map_congr_left fun v hv => (ite_eq_right (by rintro rfl; exact ha hv)).symm)

theorem toList_pad {n : Nat} {l : List Block} (h : l.length ≤ n) :
    (Vector.ofFn fun j : Fin n => l.getD j 0).toList = l ++ List.replicate (n - l.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  by_cases e : j < l.length
  · simp [e, List.getElem_append_left]
  · simp [List.getElem_append_right (Nat.not_lt.1 e), List.getElem?_eq_none (Nat.not_lt.1 e)]

theorem pathOrder_perm (i : Indices P) : (pathOrder i).Perm i.cover := List.mergeSort_perm _ _
theorem leafOrder_perm (i : Indices P) : (leafOrder i).Perm i.leaves := List.mergeSort_perm _ _

theorem coms_back (i : Indices P) (coms : Vector Com P.leaves) (c : Vector Com P.tau)
    (h : ∀ e : Fin P.tau, coms[i.get e * P.tau + e]? = some c[e]) :
    (Vector.ofFn fun e : Fin P.tau => (rearrange (leafOrder i) i.leaves (Vector.ofFn fun j : Fin P.tau =>
      coms.getD ((leafOrder i).getD j 0 - P.leaves) (0, 0)).toList).getD e (0, 0)) = c := by
  have hl := (leafOrder_perm i).length_eq.trans (length_leaves i)
  have : (Vector.ofFn fun j : Fin P.tau => coms.getD ((leafOrder i).getD j 0 - P.leaves) (0, 0)).toList =
      (leafOrder i).map (fun v => coms.getD (v - P.leaves) (0, 0)) ++ [] := by
    refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
    have : j < (leafOrder i).length := by simpa using h2
    simp [this]
  rw [this, rearrange_map fun v hv => (leafOrder_perm i).symm.subset hv]
  ext e he : 1
  have := h ⟨e, he⟩
  simp only [Fin.getElem_fin] at this
  simp [Indices.leaves, Nat.add_assoc, Vector.getD, this]

variable (F : (scheme P).Functions)

def othersOf : Fns P := fun q => F (.other q)

theorem ev_others (p : Prog (O P) α) : ev F ((scheme P).others p) = ev (S := O P) (othersOf F) p := ev_lift _ p
theorem det_others {p : Prog (O P) α} (hp : Deterministic p) : Deterministic ((scheme P).others p) :=
  det_lift (fun q => det_ask (S := (scheme P).All) (.other q)) hp
theorem withFns_others (p : Prog (O P) α) : withFns F ((scheme P).others p) = withFns (othersOf F) p := by
  simp only [withFns, Scheme.others, lift_lift]; rfl

def lastOf (ι μ : Bits) : BitVec 256 := F (.last ι μ 0)

theorem ev_inp (pub a) : ev F ((scheme P).inp pub a) = link pub (vecBits a) := rfl
theorem det_inp (pub a) : Deterministic ((scheme P).inp pub a) := trivial
theorem ev_row (ι μ) : ev F ((scheme P).row ι μ) = (#v[lastOf F ι μ] : Vector (BitVec 256) 1) := rfl
theorem det_row (ι μ) : Deterministic ((scheme P).row ι μ) := fun _ => trivial
theorem det_challenge (pub a μ) : Deterministic ((scheme P).challenge pub a μ) :=
  det_bind (det_inp _ _) fun _ => det_bind (det_row _ _) fun _ => det_bind (det_others (det_search _ _)) fun _ => trivial
theorem det_encode (pub a row z) : Deterministic (encode (P := P) pub a row z) := by
  refine det_bind (det_search _ _) fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => trivial
theorem det_verify (pk σ) : Deterministic (verify (P := P) pk σ) := by
  cases σ with
  | none => trivial
  | some σ =>
    have h {α : Type} {p : Prog (O P) α} :=
      det_lift (p := p) fun q => det_ask (S := VerSig (O P) 0 256 1 256) (.other q)
    refine det_bind (h (det_challengeAt _ _)) fun r => ?_
    cases r with
    | none => trivial
    | some i =>
      dsimp only
      split
      · trivial
      · exact det_bind (h (det_recompute ..)) fun _ => det_bind (det_ask _) fun _ => trivial
theorem det_check (pk μ σ) : Deterministic ((scheme P).check pk μ σ) :=
  det_lift (fun q => by cases q <;> exact det_ask (S := (scheme P).All) _) (det_verify _ _)
theorem det_fin (p μ) : Deterministic ((scheme P).fin p μ) :=
  det_bind (det_challenge _ _ _) fun _ => det_others (det_encode _ _ _ _)

attribute [local irreducible] sampleChallenge recompute challengeAt preFrom link preWith

theorem check_encode (pk : PK) (μ salt) {z : List Block} (c y free) {row : BitVec 256} {n} {i : Indices P}
    (h : ev (S := O P) (othersOf F) (sampleChallenge row) = some (n, i)) (hz : z.length = i.cover.length) :
    let r := rebuilt (othersOf F) pk salt i z c y free
    ev F ((scheme P).check pk μ (ev (S := O P) (othersOf F) (encode r.1 r.2 row (z.map (⟨·⟩))))) =
      (lastOf F (link r.1 (vecBits r.2)) μ == row) := by
  intro r
  have hc := sample_spec _ h
  have hle := challengeAt_le _ hc
  obtain ⟨g, rfl⟩ := exists_map (nodup_cover i) hz
  have hp : rearrange i.cover (pathOrder i) (i.cover.map g) = (pathOrder i).map g := by
    simpa using rearrange_map (fun v hv => (pathOrder_perm i).subset hv) g []
  have hl := (pathOrder_perm i).length_eq
  have hpad := toList_pad (n := P.tOpen) (l := (pathOrder i).map g) (by simpa [hl] using hle)
  rw [Scheme.check, ev_lift]
  generalize hG : (fun q => ev F _) = G
  have h1 {α : Type} (p : Prog (O P) α) :
      ev G (p.lift fun q => ask (S := VerSig (O P) 0 256 1 256) (.other q)) = ev (S := O P) (othersOf F) p := by
    rw [ev_lift, ← hG]; rfl
  show ev G (verify pk _) = _
  simp only [encode, ev_bind, h, ev_pure, List.map_map, Function.comp_def, hp]
  rw [verify, ev_bind, h1, hc]
  dsimp only
  rw [hpad, ite_eq_right (by simp [← hl]), ev_bind, h1, rearrange_map fun v hv => (pathOrder_perm i).symm.subset hv,
    coms_back i _ c (rebuilt_coms _ pk salt i _ c y free), rebuilt_salt, rebuilt_masked]
  have := rebuilt_free (othersOf F) pk salt i (i.cover.map g) c y free
  rw [freeOf] at this
  rw [this]
  subst hG; rfl

theorem leafOf_split (o : Blocks 128 11) : leafOf (commitment o) (.ofFn fun b => o[b.val + 2]) = o := by
  ext b hb : 1
  match b with
  | 0 | 1 => rfl
  | b + 2 => exact (Vector.getElem_append_right (n := 2) (m := 9) hb (by omega)).trans (by simp)

theorem preFrom_signed (f : Fns P) (pk w salt root) (i : Indices P) : ∃ c θ,
    signed f pk w salt i (i.cover.map (value f salt root)) c θ =
      ((ev (S := O P) f (preFrom pk w salt root)).1, (ev (S := O P) f (preFrom pk w salt root)).2.1) := by
  let o (e : Fin P.tau) := leafValue f salt root (P.leaves + i.get e * P.tau + e)
  refine ⟨.ofFn fun e => commitment (o e), .ofFn fun e => .ofFn fun b => (o e)[b.val + 2], ?_⟩
  have : openingOf i (i.cover.map (value f salt root)) (.ofFn fun e => commitment (o e))
      (.ofFn fun e => .ofFn fun b => (o e)[b.val + 2]) =
      ⟨i.cover.map fun v => (v, value f salt root v), i.leaves.map fun v => (v, leafValue f salt root v)⟩ := by
    rw [openingOf]
    congr 1
    · exact List.ext_getElem (by simp) fun _ _ _ => by simp
    · refine List.ext_getElem (by simp [length_leaves]) fun e h1 h2 => ?_
      simp [leafOf_split, o, Indices.leaves]
  rw [signed, this, ev_preFrom, preWith, ev_bind, leaves_opening i f salt root fun _ => .rfl]

theorem ev_challenge (pub : Pub P) (a : Vector K 4) (μ) : ev F ((scheme P).challenge pub a μ) =
    (#v[lastOf F (link pub (vecBits a)) μ],
      ev (S := O P) (othersOf F) (sampleChallenge (lastOf F (link pub (vecBits a)) μ))) := by
  simp only [Scheme.challenge, ev_bind, ev_pure, ev_others, ev_inp, ev_row]; rfl

theorem correct_preFrom {pk w} (hk : KeyPair (othersOf F) pk w) (salt root μ) :
    let p := ev (S := O P) (othersOf F) (preFrom pk w salt root)
    ((ev F ((scheme P).challenge p.1 p.2.1 μ)).2.isNone || ev F ((scheme P).check pk μ (ev F ((scheme P).fin p μ)))) =
      true := by
  intro p
  rw [Scheme.fin, ev_bind, ev_challenge]
  dsimp only
  rw [ev_others]
  generalize hs : ev (S := O P) (othersOf F) (sampleChallenge _) = ch
  match ch with
  | none => rfl
  | some (n, i) =>
    obtain ⟨c, θ, hp⟩ := preFrom_signed (othersOf F) pk w salt root i
    have hr := rec_of_signer _ pk w salt i (i.cover.map (value (othersOf F) salt root)) c hk θ
    have := check_encode F pk μ salt (z := i.cover.map (value (othersOf F) salt root)) c p.1.masked (freeOf p.2.1) hs
      (by simp)
    rw [hp] at hr
    rw [hr, List.map_map] at this
    rw [phi_preFrom]
    exact Bool.or_eq_true_iff.2 (.inr (this.trans (beq_self_eq_true _)))

theorem prob_one {p : Prog (scheme P).All Bool} (h : All (· = true) (withFns F p)) : (scheme P).probWith F p = 1 :=
  (expect_congr_on h fun _ e => ite_eq_left e).trans (expect_const _ _)

theorem all_any' {β : Type} {Q : β → Prop} {x : Prog Sig.empty α} {g : α → Prog Sig.empty β} (h : ∀ a, All Q (g a)) :
    All Q (x.bind g) := all_bind.2 (all_of_forall h _)

theorem withFns_det' {p : Prog (scheme P).All α} (hp : Deterministic p) : withFns F p = .pure (ev F p) := lift_det hp

theorem correct : Correct := by
  intro P F μ
  apply prob_one
  simp only [bind_eq, Ratio.withFns_bind, withFns_others, pre, withFns_det (det_preFrom ..), pure_bind', bind_assoc',
    withFns_det' F (det_challenge _ _ _), withFns_det' F (det_fin _ _), withFns_det' F (det_check _ _ _)]
  exact (all_gen _).bind fun k hk => all_any' fun salt => all_any' fun root => correct_preFrom F hk salt root μ

theorem simulatedVerifies : SimulatedVerifies := by
  intro P F pk μ R
  apply prob_one
  simp only [bind_eq, Ratio.withFns_bind, withFns_others, sim, withFns_det (det_recompute ..), pure_bind', bind_assoc',
    withFns_det (det_sample _), withFns_det' F (det_inp _ _), withFns_det' F (det_row _ _),
    withFns_det (det_encode ..), withFns_det' F (det_check _ _ _), Ratio.withFns_coinsOnly, pure_eq, Ratio.withFns_pure]
  generalize hs : ev (S := O P) (othersOf F) (sampleChallenge _) = ch
  match ch with
  | none => exact all_any' fun _ => all_any' fun _ => all_any' fun _ => all_any' fun _ => all_any' fun _ =>
      all_any' fun _ => rfl
  | some (n, i) =>
    show All _ (Prog.bind (withFns (othersOf F) (bits 128)) _)
    refine all_any' fun salt => (Ratio.all_withFns _ (all_mapList_length _ _)).bind fun z hz => all_any' fun c =>
      all_any' fun y => all_any' fun free => ?_
    refine Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((check_encode F pk μ salt c y free hs hz).trans ?_)))
    rw [ev_inp, ev_row, Vector.getElem?_eq_getElem Nat.zero_lt_one, Vector.getElem?_eq_getElem Nat.zero_lt_one]
    rfl

end Selection.Sdith
