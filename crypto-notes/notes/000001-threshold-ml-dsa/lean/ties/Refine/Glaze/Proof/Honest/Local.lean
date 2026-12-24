import Refine.Glaze.Proof.Honest.Read
import Refine.Glaze.Proof.History.Folds
import Refine.Glaze.Proof.Keeps
/-! # The steps of one party on well-made requests -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

open Parse
variable {α β σ : Type}

theorem ok_bind (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem lift_bind (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
theorem need_true {p : Prop} {e : Abort} (h : p) : need p e = .ok () := need_ok.2 h
theorem keep_ok (s : σ) (r : α) (s' : σ) : Run.keep s (liftM (Except.ok (r, s') : Except Abort _)) = some (.ok r, s') := rfl
/-- The run x refuses with e. -/
def Refuses (x : Run α) (e : Abort) : Prop := x.run = some (.error e)
theorem err_bind {x : Run α} {f : α → Run β} {e} : Refuses (x >>= f) e ↔ Refuses x e ∨ ∃ a, x.Gives a ∧ Refuses (f a) e := by
  unfold Refuses Run.Gives
  rw [ExceptT.run_bind]
  rcases x.run with _ | _ | a <;> simp [bind, Option.bind, pure]
theorem err_pure {a : α} {e} : Refuses (pure a : Run α) e ↔ False := by
  simp [Refuses, pure, ExceptT.pure, ExceptT.run, ExceptT.mk]
theorem err_except {x : Except Abort α} {e} : Refuses (liftM x : Run α) e ↔ x = .error e := by
  simp [Refuses, liftM, monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk, pure]
theorem err_option {x : Option α} {e} : Refuses (liftM x : Run α) e ↔ False := by
  cases x <;> simp [Refuses, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map]
theorem err_call {x : Option (Option α)} {e e'} : Refuses (Run.call x e) e' ↔ x = some none ∧ e = e' := by
  rcases x with _ | _ | _ <;> simp [Refuses, Run.call, ExceptT.run, ExceptT.mk, orElse]
theorem err_need {p : Prop} {e e'} : need p e = .error e' ↔ ¬ p ∧ e = e' := by
  unfold need; split <;> simp [*]
theorem keep_split {s s' : σ} {x : Run (α × σ)} {r} (h : Run.keep s x = some (r, s')) :
    (∃ e, r = .error e ∧ Refuses x e) ∨ ∃ a, r = .ok a ∧ x.Gives (a, s') := by
  unfold Run.keep at h
  unfold Run.Gives Refuses
  rcases hx : x.run with _ | e | ⟨a, t⟩ <;> simp [hx] at h
  · exact .inl ⟨e, h.1.symm, rfl⟩
  · exact .inr ⟨a, h.1.symm, by rw [h.2]⟩
theorem err_mapM {f : α → Run β} {e} : ∀ {l : List α}, Refuses (l.mapM f) e → ∃ a ∈ l, Refuses (f a) e
  | [], h => by rw [List.mapM_nil, err_pure] at h; exact h.elim
  | a :: l, h => by
    rw [List.mapM_cons] at h
    simp only [err_bind, err_pure, and_false, exists_false, or_false] at h
    rcases h with h | ⟨_, -, h⟩
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := err_mapM h
      exact ⟨b, by simp [hb], h⟩
theorem err_foldlM {f : σ → α → Run σ} {e} : ∀ {l : List α} {s}, Refuses (l.foldlM f s) e → ∃ a ∈ l, ∃ t, Refuses (f t a) e
  | [], _, h => by rw [List.foldlM_nil, err_pure] at h; exact h.elim
  | a :: l, s, h => by
    rw [List.foldlM_cons, err_bind] at h
    rcases h with h | ⟨_, -, h⟩
    · exact ⟨a, by simp, s, h⟩
    · obtain ⟨b, hb, h⟩ := err_foldlM h
      exact ⟨b, by simp [hb], h⟩
theorem mapM_get [Inhabited β] {f : ℕ → Run β} {n : ℕ} {y : List β} (h : ((List.range n).mapM f).Gives y) :
    ∀ k < n, (f k).Gives y[k]! := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.mapM_append] at h
    simp only [run_bind, run_pure, List.mapM_cons, List.mapM_nil] at h
    obtain ⟨a, ha, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩ := h
    intro k hk
    rcases History.snoc_get (x := b) ((mapM_length ha).trans List.length_range) hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
    · exact ih ha k hk
    · exact hb

variable {O : Outside} {Γ : Setting} {κ : Key} {p : Pool}

/-- What Pool1 made, leaf by leaf. -/
structure MadeBy (O : Outside) (Γ : Setting) (κ : Key) (p : Pool) : Prop where
  toss : p.tossSecret.length = 32 ∧ p.tossCommit = digest O.H "glaze/toss-commit" [p.id, two κ.id, p.tossSecret]
  check : p.checkSecret.length = 32 ∧ p.checkCommit = digest O.H "glaze/check-toss-commit" [p.id, two κ.id, p.checkSecret]
  digests : p.digests.length = p.blocks ∧ ∀ b < p.blocks, ∃ c s x, O.blockCommit c s x = some (some p.digests[b]!)
  salts : ∀ k < p.coins.length, (p.salts[k]!).length = Γ.salt
  leaves : ∃ leaves : List Bytes, leaves.length = p.coins.length ∧ p.tree = levels O.H (p.digests ++ leaves) ∧
    ∀ k < p.coins.length, ∃ values, O.leaf (context p.id κ.id (k / Γ.perBlock)) p.seeds[k / Γ.perBlock]!
      (κ.before p.fixed[k]! p.coins[k]!) = some (some values) ∧
      leaves[k]! = O.leafDigest (context p.id κ.id (k / Γ.perBlock)) (k % Γ.perBlock) values p.salts[k]!
theorem made_by {id set place blocks coins seed} (h : (Pool.make O Γ κ id set place blocks coins seed).Gives p) : MadeBy O Γ κ p := by
  unfold Pool.make at h
  obtain ⟨⟨fixed, i⟩, -, h⟩ := run_bind.1 h
  obtain ⟨digests, h2, h⟩ := run_bind.1 h
  obtain ⟨leaves, h3, h⟩ := run_bind.1 h
  obtain rfl := run_pure.1 h
  refine ⟨⟨read_length _ _ _, rfl⟩, ⟨read_length _ _ _, rfl⟩, ⟨by simpa using mapM_length h2, fun b hb => ⟨_, _, _,
    run_call.1 (mapM_get h2 b hb)⟩⟩, fun k hk => ?_, leaves, by simpa using mapM_length h3, rfl, fun k hk => ?_⟩
  · have hk : k < coins.length := hk
    simp [getElem!_pos, hk, read_length]
  · obtain ⟨values, h1, h⟩ := run_bind.1 (mapM_get h3 k hk)
    exact ⟨values, run_call.1 h1, (run_pure.1 h).symm⟩
theorem make_err {id set place blocks coins seed e} (h : Refuses (Pool.make O Γ κ id set place blocks coins seed) e) :
    let f := stream O.H "glaze/pool" [seed, id, two κ.id]
    coins.length = blocks * Γ.perBlock → e = .nobody ∧ ∃ x ∈ draws (O.fix f) coins.length 0, ∃ b < blocks,
      O.blockCommit (context id κ.id b) (read f (x.2 + 32 * b) 32) (κ.kappa.toList.take 128) = some none ∨
      ∃ k < coins.length, k / Γ.perBlock = b ∧
        O.leaf (context id κ.id b) (read f (x.2 + 32 * b) 32) (κ.before x.1[k]! coins[k]!) = some none := by
  intro f hl
  unfold Pool.make at h
  simp only [err_bind, err_option, false_or, err_pure, and_false, exists_false, or_false] at h
  obtain ⟨x, d, h | ⟨_, -, h⟩⟩ := h
  · obtain ⟨b, hb, h⟩ := err_mapM h
    have hb := List.mem_range.1 hb
    refine ⟨(err_call.1 h).2.symm, x, run_option.1 d, b, hb, .inl ?_⟩
    simpa [getElem!_pos, hb] using (err_call.1 h).1
  · obtain ⟨k, hk, h⟩ := err_mapM h
    have hk := List.mem_range.1 hk
    have hb : k / Γ.perBlock < blocks := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hl ▸ hk)
    simp only [err_bind, err_pure, and_false, exists_false, or_false] at h
    refine ⟨(err_call.1 h).2.symm, x, run_option.1 d, _, hb, .inr ⟨k, hk, rfl, ?_⟩⟩
    simpa [getElem!_pos, hb] using (err_call.1 h).1

theorem admit_eq {s : Signer} {id : Bytes} {set : List ℕ} {blocks : ℕ} {shares} (hid : id.length = 32)
    (h1 : set.length = Γ.signers) (h2 : set.length < 2 ^ 16) (h3 : set.Pairwise (· < ·)) (h4 : ∀ j ∈ set, j < Γ.n ∧ j < 2 ^ 16)
    (hb : blocks < 2 ^ 16) (hk : κ.set = set) (hf : κ.Fits O Γ) (hz : κ.Sound Γ) (hi : κ.id ∈ set)
    (hc : s.coins = some ⟨id, set, κ.id, κ.group, Γ.chain, Γ.far, Γ.tag, shares⟩) (hl : shares.length = blocks * Γ.perBlock)
    (h0 : blocks * Γ.perBlock ≠ 0) (hs : s.last ≠ some id) :
    admit O Γ κ s (id ++ two set.length ++ (set.map two).flatten ++ two blocks) = .ok (id, set, blocks, shares) := by
  have e : (set.map two).map number = set := by
    rw [List.map_map]
    exact (List.map_congr_left fun j hj => (number_le _ _).trans (Nat.mod_eq_of_lt (by have := (h4 j hj).2; omega))).trans
      (List.map_id _)
  unfold admit
  rw [(Parse.all_ok (x := (id, set, blocks))).2 (by
    simp only [List.append_assoc, bind_some, pure_some, guard_some]
    exact ⟨_, _, take_app hid, _, _, two_app h2, (), _, ⟨h1, rfl⟩, _, _, many_app (by simp) (by simp [two_length]), _, _,
      by simpa using two_app (s := []) hb, by rw [e], rfl⟩)]
  simp only [ok_bind, need_true (⟨h3, fun j hj => (h4 j hj).1⟩ : _ ∧ _), need_true hk.symm, need_true hf, need_true hz, need_true hi, hc, orElse,
    Option.elim, true_and, need_true trivial, need_true (⟨hl, h0, hs⟩ : _ ∧ _ ∧ _)]
  rfl

theorem echo_eq {set : List ℕ} (a b c : ℕ → Bytes) (hs : p.set = set) (hl : p.link = .started)
    (hw : ∀ i ∈ set, (a i).length = 64 ∧ (b i).length = 64 ∧ (c i).length = 64) {i} (hi : i ∈ set) (hp : p.place = set.idxOf i)
    (h : a i = root p.tree ∧ b i = p.tossCommit ∧ c i = p.checkCommit) :
    p.echo (set.map fun i => a i ++ b i ++ c i).flatten = .ok (p.tossSecret,
      { p with roots := set.map a, tossCommits := set.map b, checkCommits := set.map c, link := .echoed }) := by
  have e : (set.map fun i => a i ++ b i ++ c i).flatten = (set.flatMap fun i => [a i, b i, c i]).flatten := by
    clear hs hw hi hp
    induction set with
    | nil => rfl
    | cons x set ih => rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons, List.flatten_append]; simp
  have t0 := thirds (set := set) a b c 0
  have t1 := thirds (set := set) a b c 1
  have t2 := thirds (set := set) a b c 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val] at t0 t1 t2
  unfold Pool.echo
  rw [e, hs, all_many (by simp [List.length_flatMap, Nat.mul_comm]) (by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨j, hj, rfl | rfl | rfl⟩
    exacts [(hw j hj).1, (hw j hj).2.1, (hw j hj).2.2])]
  simp only [hl, ok_bind, t0, t1, t2, hp, map_place _ hi, need_true h]
  rfl
theorem secrets_eq {set : List ℕ} (l : String) (x : ℕ → Bytes) (hs : p.set = set) (hw : ∀ i ∈ set, (x i).length = 32) :
    p.secrets O l (set.map fun i => digest O.H l [p.id, two i, x i]) (set.map x).flatten = .ok (set.map x) := by
  unfold Pool.secrets
  rw [hs, all_many (by simp) (by simpa using hw), ok_bind, opens_ok p fun l hl => ?_]
  · rfl
  · rw [range_map _ (fun i => digest O.H _ [p.id, two i, x i]) fun l hl => by rw [map_at x hl]]
theorem putFours_eq (x : List Four) : putFours x = putF (x.flatMap List.ofFn) := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [putFours, List.flatMap_cons, List.flatMap_cons, putF_append, ← ih, putFours]
theorem fours_length (x : List Four) : (x.flatMap List.ofFn).length = 4 * x.length := by
  simp [List.length_flatMap, Nat.mul_comm]
theorem fours_get (x : List Four) {k : ℕ} (hk : k < x.length) (j : Fin 4) : (x.flatMap List.ofFn)[4 * k + j.val]! = x[k]! j := by
  have e := chunk (w := 4) (x.map List.ofFn) k (by simp) (by simpa using hk)
  have : (x.flatMap List.ofFn)[4 * k + j.val]! = ((((x.map List.ofFn).flatten).drop (4 * k)).take 4)[j.val]! := by
    simp [List.flatMap, List.getElem!_eq_getElem?_getD, j.isLt]
  rw [this, e]
  fin_cases j <;> simp [getElem!_pos, hk]
theorem regroup (x : List Four) : (List.range x.length).map (fun k => four ((x.flatMap List.ofFn).drop (4 * k))) = x :=
  List.ext_getElem (by simp) fun k h1 h2 => by
    funext j
    have := fours_get x h2 j
    simp only [List.getElem_map, List.getElem_range, four]
    rw [getElem!_pos x k h2] at this
    rw [← this]
    simp [List.getElem!_eq_getElem?_getD]
theorem openLinks_eq {t : Toss} (hl : p.link = .tossed t) {links : List Four} (hn : links.length = t.links.length) :
    p.openLinks (putFours links) = .ok (p.checkSecret, { p with link := .opened { t with links } }) := by
  unfold Pool.openLinks
  simp only [hl]
  rw [putFours_eq, all_elements (by rw [fours_length, hn]), ok_bind, ← hn, regroup]
  rfl
theorem sumLinks_eq {set : List ℕ} (n : ℕ) (x : ℕ → List Four) (h : ∀ i ∈ set, (x i).length = n) :
    sumLinks n (set.map fun i => putFours (x i)) = some (putFours ((List.range n).map fun k => (set.map fun i => (x i)[k]!).sum)) := by
  unfold sumLinks
  rw [mapM_some _ _ (fun i => (x i).flatMap List.ofFn) fun i hi => by
    rw [putFours_eq, all_elements (by rw [fours_length, h i hi])]; rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, putFours_eq, List.map_map]
  refine congrArg (fun z => some (putF z)) (List.ext_getElem (by rw [fours_length]; simp) fun m h1 h2 => ?_)
  have hm : m < 4 * n := by simpa using h1
  obtain ⟨k, j, rfl⟩ : ∃ k, ∃ j : Fin 4, m = 4 * k + j.val := ⟨m / 4, ⟨m % 4, by omega⟩, by simp; omega⟩
  have hk : k < n := by omega
  rw [← getElem!_pos (List.flatMap List.ofFn _) _ h2, fours_get _ (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range, getElem!_pos, List.length_map, List.length_range, hk]
  rw [Pi.list_sum_apply, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i hi => fours_get (x i) (by rw [h i hi]; exact hk) j)
theorem settle_eq {set : List ℕ} {t share salt} (c : ℕ → Bytes) (hs : p.set = set) {i} (hi : i ∈ set) (hp : p.place = set.idxOf i)
    (hl : p.link = .committed t share salt (c i)) (hw : ∀ i ∈ set, (c i).length = 64) :
    p.settle (set.map c).flatten = .ok (putF3 share ++ salt, { p with link := .settling t (set.map c) }) := by
  unfold Pool.settle
  simp only [hl]
  rw [hs, all_many (by simp) (by simpa using hw), ok_bind, need_true (by rw [hp, map_place _ hi])]
  rfl
theorem three_ofFn (x : F3) : three (List.ofFn (Moulin.coords x)) = x := by
  rw [three, LinearEquiv.symm_apply_eq]
  funext j
  fin_cases j <;> simp
theorem opened_eq {set : List ℕ} {t} (share : ℕ → F3) (salt : ℕ → Bytes) (hs : p.set = set) (hw : ∀ i ∈ set, (salt i).length = 32)
    (hl : p.link = .settling t (set.map fun i => checkCommit O.H p.id i (share i) (salt i))) :
    p.opened O (set.map fun i => putF3 (share i) ++ salt i).flatten = .ok (t, (set.map share).sum) := by
  unfold Pool.opened
  simp only [hl]
  rw [hs, all_many (by simp) (by
    simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩
    simp [putF3, putF_len, hw i hi]), ok_bind, mapM_ok _ _ (fun i => (share i, salt i)) fun i hi => Parse.all_ok.2 (by
      simp only [bind_some, pure_some]
      exact ⟨_, _, elements_app (by simp), _, _, by simpa using take_app (s := []) (hw i hi), by rw [three_ofFn], rfl⟩),
    ok_bind, opens_ok p fun l hl => ?_]
  · simp [ok_bind, pure, Except.pure, Function.comp_def]
  · rw [range_map _ (fun i => checkCommit O.H p.id i (share i) (salt i)) fun l hl => by rw [map_at _ hl]]

end Refine.Glaze.Honest
