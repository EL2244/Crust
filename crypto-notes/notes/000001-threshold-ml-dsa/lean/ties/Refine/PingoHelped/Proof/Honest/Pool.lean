import Refine.PingoHelped.Proof.Honest.Base
/-! # Name, Start, Toss and Ready pass -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Pingo.Signer (pooling kappaWidths)
open List (range finRange ofFn)
variable {Γ : Family}

namespace Po
variable {α β ι : Type}
theorem read_len (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem signers_count (K : Signer Γ) : K.signers.length = Γ.row.T := by
  have inj : Function.Injective K.party := fun a b e => K.S.injective (Fin.ext e)
  have nd : K.signers.Nodup := List.nodup_range.filter _
  rw [((List.perm_ext_iff_of_nodup nd (List.nodup_ofFn.2 inj)).2 fun i => by rw [mem_signers, List.mem_ofFn']; rfl).length_eq, List.length_ofFn]
/-- A piece of a list of pieces of one length. -/
theorem chunk (n : ℕ) : ∀ (l : List (List α)), (∀ y ∈ l, y.length = n) → ∀ i (h : i < l.length), (l.flatten.drop (n * i)).take n = l[i]
  | a :: l, hl, 0, _ => by simp [List.take_left' (hl a (by simp))]
  | a :: l, hl, i + 1, h => by
    rw [List.flatten_cons, show n * (i + 1) = a.length + n * i by rw [hl a (by simp)]; ring, ← List.drop_drop, List.drop_left]
    exact chunk n l (fun y m => hl y (by simp [m])) i (by simpa using h)
theorem flat_len (n : ℕ) : ∀ (l : List (List α)), (∀ y ∈ l, y.length = n) → l.flatten.length = n * l.length
  | [], _ => rfl
  | a :: l, hl => by rw [List.flatten_cons, List.length_append, hl a (by simp), flat_len n l fun y m => hl y (by simp [m]), List.length_cons]; ring
/-- All messages but that of p. -/
theorem erase_flat : ∀ {n : ℕ} (f : Fin n → List α) (p : Fin n), ((ofFn f).eraseIdx p).flatten = (finRange n).flatMap fun q => if q = p then [] else f q
  | n + 1, f, p => by
    rw [List.ofFn_succ, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun p => ?_) p
    · simp [List.ofFn_eq_map, List.flatMap_def]
    · rw [Fin.val_succ, List.eraseIdx_cons_succ, List.flatten_cons, erase_flat (fun i => f i.succ) p, if_neg (Fin.succ_ne_zero p).symm]
      simp
theorem range_get' [Inhabited β] (n : ℕ) (f : ℕ → β) (i : ℕ) (h : i < n) : ((range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem mapM_yields {f : ι → P β} {R : ι → β → Prop} : ∀ l : List ι, (∀ i ∈ l, Yields (f i) (R i)) → Yields (l.mapM f) (List.Forall₂ R l)
  | [], _ => .pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact .then (h a (by simp)) fun y hy => .then (mapM_yields l fun i m => h i (by simp [m])) fun z hz => .pure (.cons hy hz)
/-- Pieces that are read one by one, with c bytes at the marked places and none elsewhere. -/
theorem pieces {g : ι → P β} {A : ι → Prop} {c : ℕ} {l : List ι} {r : List Bytes}
    (h : List.Forall₂ (fun i y => (∃ v, Eats (g i) y v) ∧ y.length = if A i then c else 0) l r) :
    (∃ v, Eats (l.mapM g) r.flatten v) ∧ r.flatten.length = c * (l.filter (A ·)).length := by
  induction h with
  | nil => exact ⟨⟨_, .pure _⟩, rfl⟩
  | @cons i y l r h _ ih =>
    obtain ⟨⟨v, e⟩, n⟩ := h
    obtain ⟨⟨w, e'⟩, n'⟩ := ih
    refine ⟨⟨_, by rw [List.mapM_cons, List.flatten_cons]; exact e.bind e'.last⟩, ?_⟩
    rw [List.flatten_cons, List.length_append, n, n', List.filter_cons]
    by_cases a : A i <;> simp [a, Nat.mul_add, Nat.add_comm]
theorem need_yields (c : Prop) (e) : Yields (need c e) fun _ => c := fun s r h => by
  rw [run_need] at h
  by_contra n; rw [if_neg n] at h; cases h
/-- What Roots sends has its length and is read. -/
theorem planted (K : Signer Γ) (O pid c fresh) : Yields (K.plant O pid c fresh) fun r => ∀ x o, r.2 = .rooted x o →
    (x.pid = pid ∧ x.digest = c.2 ∧ x.coins = c.1) ∧ r.1.length = K.rootsLength K.j ∧ ∃ M, Eats (K.readRoots K.j) r.1 M := by
  have pos : ∀ n ∈ kappaWidths Γ, 1 ≤ n := fun n h => by rw [List.eq_of_mem_replicate h, Relation.kappaSize]; omega
  unfold Signer.plant
  refine .then (mapM_yields (R := fun n y => (∃ v, Eats (if K.Active n K.j then signed (kappaWidths Γ) else pure []) y v) ∧
    y.length = if K.Active n K.j then ((kappaWidths Γ).sum + 7) / 8 else 0) _ fun n _ => ?_) fun κ hκ =>
    .then (mapM_yields (R := fun b y => (∃ v, Eats (if K.Active b K.j then take 64 else pure (.replicate 64 0)) y.1 v) ∧
    y.1.length = if K.Active b K.j then 64 else 0) _ fun b _ => ?_) fun y hy => .pure ?_
  · split
    · refine .bind fun part => .then (need_yields _ _) fun _ fit => .pure ⟨⟨_, (Eats.take (putSigned_length ..)).bind1
        (.orElse ((getSigned_iff _ _ _ pos).2 ⟨by rw [List.length_ofFn, kappaWidths, List.length_replicate], fun i hi => ?_, rfl⟩))⟩, putSigned_length ..⟩
      have hi : i < 128 := by simpa [kappaWidths] using hi
      rw [show i = (⟨i, hi⟩ : Fin 128).val from rfl, Ho.ofFn_get, kappaWidths, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
      exact fit ⟨i, hi⟩
    · exact .pure ⟨⟨_, .pure _⟩, rfl⟩
  · split
    · exact .bind fun _ => .pure ⟨⟨_, .take (by simp)⟩, by simp⟩
    · exact .pure ⟨⟨_, .pure _⟩, rfl⟩
  · rintro x o ⟨⟩
    obtain ⟨⟨v, e⟩, n⟩ := pieces hκ
    obtain ⟨⟨w, e'⟩, n'⟩ := pieces (r := y.map (·.1)) (List.forall₂_map_right_iff.2 hy)
    exact ⟨⟨rfl, rfl, rfl⟩, by rw [List.length_append, n, n']; rfl, _, e.bind e'.last⟩
theorem eat {p : P α} {f : α → P β} {m v s t} (h : Eats p m v) (e : t = m ++ s) : ((p >>= f) t).run = (f v s).run := by
  rw [e, run_bind, h]; rfl
theorem getF_put (x : F) : getF (putF x) = some x := ((oneForm [] _).2.2 x (putF_length x)).2 rfl
theorem getF_all : ∀ l : List F, (l.map putF).mapM getF = some l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.mapM_cons, getF_put, getF_all l]; rfl
end Po
open Po

theorem namesPass : NamesPass := by
  intro Γ C O D most fresh K q _ on h1 h2 h3 h4 h5 h6
  let x (p : Place Γ) := read (stream cshake "pingo/fresh" [fresh p]) 0 32
  have lx : ∀ y ∈ ofFn x, y.length = 32 := fun y h => by obtain ⟨p, rfl⟩ := (List.mem_ofFn' ..).1 h; exact read_len ..
  have twos (l : List ℕ) : (l.flatMap two).length = 2 * l.length := by simpa [input] using input_length [] l
  have er : q = K.signers.flatMap two ++ (two K.blocks ++ (two K.size ++ K.active.flatMap two)) := by simp [q, Signer.request, request]
  refine ⟨x, (ofFn x).flatten, { D with pid := poolName K.kid q (ofFn x).flatten }, fun p => ?_, ?_, fun p => ?_⟩
  · have fin : Eats (do
        need (q = (C.at p).request K.blocks K.size ∧ (C.at p).online ∧ 0 < K.blocks * K.size ∧ K.blocks * K.size ≤ 2 ^ 16 ∧ K.blocks ≤ most.1 ∧ K.size ≤ most.2) .Refused
        pure (x p, (K.blocks, K.size), Stage.named q (x p))) [] (x p, (K.blocks, K.size), Stage.named q (x p)) :=
      (Eats.need ⟨rfl, on, h3, h4, h5, h6⟩).bind0 (.pure _)
    unfold Signer.opens
    rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    refine (eat (Eats.take (by rw [twos, signers_count])) er).trans ?_
    refine (eat (Eats.num h1) rfl).trans ?_
    refine (eat (Eats.num h2) rfl).trans ?_
    refine (eat (Eats.take (twos _)) (List.append_nil _).symm).trans ?_
    rw [run_bind, run_done, if_pos rfl]
    exact fin []
  · unfold Signer.listed
    rw [Q.must_bind, if_pos ⟨by simp, lx⟩]; rfl
  · unfold Refine.Pingo.Signer.pooling Refine.Pingo.Signer.start
    dsimp only
    rw [run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [run_bind, run_need, if_pos (by rw [flat_len 32 _ lx]; simp), Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [run_bind, run_need, if_pos (show ((ofFn x).flatten.drop (32 * (C.at p).j.val)).take 32 = x p from (chunk 32 _ lx p (by simp)).trans (by simp)), Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [run_bind, run_ends]
    show Option.map _ (Option.map _ ((O p).start (poolName K.kid q (ofFn x).flatten) K.blocks K.size) >>= _) = _
    cases (O p).start (poolName K.kid q (ofFn x).flatten) K.blocks K.size <;> rfl

theorem tossPasses : TossPasses := by
  intro Γ C O D fresh out x t hr hπ full h
  have hf := Ho.facts hr
  have g p := planted (C.at p) (O p) D.pid (D.coins, D.digest) (fresh p) _ _ (h p) _ _ rfl
  choose M hM using fun p => (g p).2.2
  let lst := digest cshake "pingo/list" (D.pid :: ofFn out)
  let pc (U : Sets Γ.row.T Γ.row.f) := drawF (C.K.ofSet "pingo/toss" lst U) 0
  let y := Γ.places.point pc
  let c := (range (Γ.row.f + 1)).flatMap fun i => putF ((Seeds.poly Γ.places pc).coeff i)
  refine ⟨(range Γ.row.T).map fun p => ((ofFn out).eraseIdx p).flatten, { D with lst }, { D with lst, tr := turnName lst D.digest D.coins c }, y,
    (finRange _).map M, c, ?_, fun p => ?_, ?_, fun p => ?_⟩
  · unfold Signer.rooted
    rw [Q.get_bind, Q.must_bind, if_pos full, Q.must_bind, if_pos ⟨by simp, fun p => by rw [Ho.ofFn_get]; exact (g p).2.1⟩]; rfl
  · rw [range_get' _ _ _ p.2, erase_flat]
    have e : Ends ((C.at p).toss (.rooted (x p) (out p))) ((finRange _).flatMap fun q => if q = p then [] else out q) _ :=
      Eats.done (v := (finRange _).map fun q => (out q, M q)) (.mapM _ _ _ fun q _ => by
        have r := (hM q).within.last (f := fun v => (out q, v))
        show Eats (if q = p then _ else _ : P _) _ _
        split
        · subst q; exact (Eats.pure _).bind0 r
        · exact (Eats.take (g q).2.1).bind1 r) (.pure ..)
    rw [e.pooling]
    simp only [List.map_map, (g p).1.1]
    rw [show ((fun z : Bytes × Roots => z.1) ∘ fun q => (out q, M q)) = out from rfl, ← List.ofFn_eq_map]
    rfl
  · obtain ⟨d, -, ev, -⟩ := Seeds.onePolynomial _ _ F Γ.places pc
    have ys : (ofFn fun p => putF (y p)).take (Γ.row.f + 1) = ((ofFn y).take (Γ.row.f + 1)).map putF := by
      rw [List.map_take, List.map_ofFn]; rfl
    have xs (i) (hi : i < Γ.row.f + 1) : Γ.places.x ⟨i, by omega⟩ = (i + 1 : F) := by rw [hπ]; push_cast; rfl
    have ip : Seeds.poly Γ.places pc = Lagrange.interpolate (Finset.range (Γ.row.f + 1)) (fun i => (i + 1 : F)) (((ofFn y).take (Γ.row.f + 1))[·]!) := by
      refine Lagrange.eq_interpolate_of_eval_eq _ (fun i hi j hj e => ?_) (d.trans_lt ?_) fun i hi => ?_
      · have := Γ.places.inj ((xs i (by simpa using hi)).trans (e.trans (xs j (by simpa using hj)).symm))
        exact congrArg Fin.val this
      · rw [Finset.card_range]; exact_mod_cast Nat.lt_succ_self _
      · have hi : i < Γ.row.f + 1 := by simpa using hi
        rw [← xs i hi, ev, getElem!_pos _ _ (by simp; omega)]; simp [y]
    unfold Signer.tossed
    rw [Q.get_bind, Q.must_bind, if_pos ⟨by simp, fun z hz => by obtain ⟨p, rfl⟩ := (List.mem_ofFn' ..).1 hz; exact putF_length _⟩,
      Q.orFail_bind, ys, getF_all]
    dsimp only [Option.elim]
    rw [← ip]; rfl
  · have e : Ends ((C.at p).ready (.tossed (x p) lst (y p) ((finRange _).map M))) c _ :=
      .get ((Eats.many _ _ (fun i => (Seeds.poly Γ.places pc).coeff i) fun i => .element _).done ((Eats.need (by
        have := (Seeds.fixes _ _ F Γ.places pc).1 p
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
        dsimp only
        rw [range_get' _ _ _ k.2]; rfl)).then0 (.pure ..)))
    rw [e.pooling]
    simp only [(g p).1.2.1, (g p).1.2.2]

end Refine.PingoHelped
