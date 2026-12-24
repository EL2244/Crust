import Refine.MoulinUnaided.Statement.HonestMet
import Refine.MoulinUnaided.Proof.BoxesMet
import Refine.MoulinUnaided.Proof.HonestNet
/-! # The lattice engine's messages have their form, and the programs go along -/
noncomputable section
namespace Refine.MoulinUnaided.Met
open Classical Common _root_.Moulin moulin_unaided moulin_mpc Wire Wire.Run
open _root_.MoulinUnaided.Layout (Kind placing steps View)
open _root_.Moulin.Engine (Setup Scene Party Cell Rounds Results co nth size rnd QK O E2)
open Refine.MoulinUnaided.Engine (shape forms sent bt prBits modOf coefs Held)
open Refine.MoulinUnaided.Ring (packed residueBytes)
variable {G : Setup}

theorem pack_append {b m : ℕ} {x y : List ℕ} (hx : ∀ a ∈ x, a < 2 ^ b) (hy : ∀ a ∈ y, a < 2 ^ b) (e : x.length * b = 8 * m) :
    pack b (x ++ y) = pack b x ++ pack b y := by
  have all : ∀ a ∈ x ++ y, a < 2 ^ b := fun a h => (List.mem_append.1 h).elim (hx a) (hy a)
  have lx : (pack b x).length = m := by rw [length_pack, e]; omega
  have num : Nat.ofDigits 256 ((pack b (x ++ y)).map Fin.val) = Nat.ofDigits 256 ((pack b x ++ pack b y).map Fin.val) := by
    rw [number_pack all, List.map_append, Nat.ofDigits_append, Nat.ofDigits_append, number_pack hx, number_pack hy, List.length_map, lx,
      ← pow_mul, mul_comm b, e, pow_mul]; rfl
  have small (l : Bytes) : ∀ a ∈ l.map Fin.val, a < 256 := by simp
  refine List.ext_getElem (by rw [List.length_append, lx, length_pack, length_pack, List.length_append, add_mul, e]; omega) fun i h1 h2 => Fin.ext ?_
  have a := ofDigits_at (small (Wire.pack b (x ++ y))) i (by rwa [List.length_map])
  have c := ofDigits_at (small (pack b x ++ pack b y)) i (by rwa [List.length_map])
  rw [num, c] at a
  simpa only [List.getElem_map] using a.symm
theorem fits_list {b m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a < 2 ^ b ∧ (m = 0 ∨ a < m)) : Fits [⟨l.length, b, m⟩] (pack b l) := by
  have := unpack_pack fun a ha => (h a ha).1
  exact fits_one.2 ⟨by rw [Form.read, this], fun a ha => (h a (by rwa [Form.read, this] at ha)).2⟩
theorem fits_packed {b m n : ℕ} {x : ℕ → ℤ} (h : ∀ i < n, x i < 2 ^ b ∧ (m = 0 ∨ x i < m)) (pos : m ≠ 0 → 0 < m := by omega) :
    Fits [⟨n, b, m⟩] (packed b n x) := by
  have := fits_list (b := b) (m := m) (l := List.ofFn fun i : Fin n => (x i).toNat) fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨h1, h2⟩ := h i i.2
    have : (0 : ℤ) < 2 ^ b := by positivity
    refine ⟨by zify; omega, h2.elim .inl fun h2 => if z : m = 0 then .inl z else .inr (by omega)⟩
  rwa [List.length_ofFn] at this
theorem fits_res (m n x) : Fits (forms m n) (residueBytes m n x) := by
  unfold forms residueBytes
  induction List.range (Ring.count m) with
  | nil => exact fits_nil
  | cons g l ih =>
    have p := (@Ring.prime_range (Ring.first m + g)).1
    have lt (i) : x i % Ring.prime (Ring.first m + g) < Ring.prime (Ring.first m + g) := Int.emod_lt_of_pos _ (by omega)
    exact fits_app (a := [_]) (fits_packed fun i _ => ⟨(lt i).trans (by exact_mod_cast Nat.lt_size_self _), .inr (lt i)⟩) ih
theorem fit (m d k v) {n} (e : 16384 / d * k = n) : Fits (forms m n) (Engine.res m d k v) := e ▸ fits_res ..
theorem fits_blocks {b : ℕ} {x : ℕ → ℕ → ℤ} (h : ∀ p i, x p i < 2 ^ b) (n : ℕ) :
    Fits [⟨16384 * n, b, 2 ^ b⟩] ((List.range n).flatMap fun p => packed b 16384 (x p)) := by
  let l (p : ℕ) := List.ofFn fun i : Fin 16384 => (x p i).toNat
  have small p : ∀ a ∈ l p, a < 2 ^ b := fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    have := h p i
    have : (0 : ℤ) < 2 ^ b := by positivity
    zify; omega
  have whole n : ∀ a ∈ (List.range n).flatMap l, a < 2 ^ b := fun a ha => let ⟨p, _, m⟩ := List.mem_flatMap.1 ha; small p a m
  have len n : ((List.range n).flatMap l).length = 16384 * n := by
    simp only [List.length_flatMap, l, List.length_ofFn, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_comm]
  have e : ∀ n, ((List.range n).flatMap fun p => packed b 16384 (x p)) = pack b ((List.range n).flatMap l) := fun n => by
    induction n with
    | zero => simp [Wire.pack]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton, ih,
        pack_append (m := 2048 * n * b) (whole n) (small n) (by rw [len]; ring)]
      rfl
  rw [e, ← len n]
  exact fits_list fun a ha => ⟨whole n a ha, .inr (whole n a ha)⟩
theorem cut_lt (y : O) {k : ℕ} (hk : k = 41 ∨ k = 47) (i : ℕ) : co (Moulin.Engine.cut k y) i / 2 ^ k < 2 ^ (118 - k) := by
  have qk : (0 : ℤ) < QK ∧ (QK : ℤ) + 2 ^ 46 ≤ 2 ^ 118 := by decide +kernel
  have hi := Int.emod_lt_of_pos (co y i) qk.1
  rw [Moulin.Engine.cut, Moulin.Engine.co_onCo]
  split_ifs
  · rw [Int.mul_ediv_cancel _ (by positivity), rnd]
    rcases hk with rfl | rfl <;> norm_num at qk ⊢ <;> omega
  · simp
/-- The message d has the form of the fields fs. -/
abbrev InForm (fs : List Field) (d : List Bytes) : Prop := List.Forall₂ (fun (f : Field) x => Fits f.entry x) fs d
theorem InForm.app {a b x y} (h : InForm a x) (h' : InForm b y) : InForm (a ++ b) (x ++ y) := List.rel_append h h'
theorem InForm.one {r fs a x y} (h : Fits fs x) (h' : InForm a y) : InForm (Engine.field r fs :: a) (x :: y) := .cons h h'
theorem in_claims (f : Fin 36 → O) : InForm ((List.range 36).map fun c => Engine.field .summed (forms (modOf c) 128))
    (List.ofFn fun c : Fin 36 => Engine.single (modOf c) 128 (f c)) :=
  List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact fit _ _ _ _ rfl⟩
variable {D E : Scene G} {opened : ℕ} {held : List ℕ} {j : Party G}
theorem upload_form (L : E.L = D.L) (m pr) : InForm (shape D opened held .upload) (sent E j m pr .upload) := by
  simp only [shape, sent, L, Engine.lines, Engine.single]
  refine .app (.app (.app (.one ?_ ?_) (.one ?_ (.one ?_ .nil))) (.one ?_ (.one ?_ (.one ?_ .nil)))) (.one ?_ .nil)
  any_goals exact fit _ _ _ _ rfl
  exact List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_replicate]; exact fit _ _ _ _ rfl⟩
theorem third_lt (y p c) : co (E.third j y p) c < 2 ^ bt E.T := by
  unfold Scene.third bt; dsimp only
  by_cases h : p ∈ E.pairs
  · rw [if_pos h, Moulin.Engine.co_onCo]; split
    · exact Int.emod_lt_of_pos _ (by positivity)
    · positivity
  · rw [if_neg h]; simp [co]
theorem multiply_form (t : E.t = D.t) (L : E.L = D.L) {m pr} (hm : ∀ p c, co (m (.x p)) c < 2 ^ bt E.T) (e2 : E2 1 pr) :
    InForm (shape D opened held .multiply) (sent E j m pr .multiply) := by
  have T : E.T = D.T := by unfold Scene.T; rw [t]
  rw [T] at hm
  simp only [shape, sent, T, L]
  refine .one (fits_blocks (fun p c => ?_) _) (List.forall₂_iff_get.2 ⟨by simp, fun c h1 h2 => ?_⟩)
  · unfold nth; split_ifs
    exacts [hm _ _, by simp [co]]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine fits_packed fun r hr => ⟨?_, .inl rfl⟩
  have hc : c < 3 := by simpa using h2
  have := (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ ⟨r, hr⟩)).trans (e2 ⟨c, hc⟩)
  rw [nth, dif_pos hr]
  generalize pr ⟨c, hc⟩ ⟨r, hr⟩ = z at this ⊢
  interval_cases c <;> simp only [prBits] <;> norm_num at this ⊢ <;> nlinarith
theorem commit_form {m pr} (h : ∀ c, co (m (.tau (.ko 0))) c / 2 ^ 47 < 2 ^ 71) : InForm (shape D opened held .commit) (sent E j m pr .commit) := by
  simp only [shape, sent, Engine.lines, Engine.single]
  refine .app (.app (in_claims _) (.one ?_ (.one ?_ (.one ?_ (.one ?_ .nil))))) (.one (fits_packed fun c _ => ⟨h c, .inl rfl⟩) (in_claims _))
  all_goals exact fit _ _ _ _ rfl
theorem respond_form {m pr} (rk : ∀ i, Moulin.Engine.size (m (.z (.rk j i))) ≤ 4600) (ck : Moulin.Engine.size (m (.z .ck)) ≤ 4600) :
    InForm (shape D opened held .respond) (sent E j m pr .respond) := by
  have le (x : O) (h : Moulin.Engine.size x ≤ 4600) (c) : co x c + 2 ^ (14 - 1) < 2 ^ 14 := by have := Moulin.Engine.natAbs_le_size x c; omega
  simp only [shape, sent]
  refine .one (fits_packed fun c _ => ⟨le _ ?_ _, .inl rfl⟩) (.one (fits_packed fun c _ => ⟨le _ ck c, .inl rfl⟩) .nil)
  unfold nth; split_ifs
  exacts [rk _, by simp [Moulin.Engine.size, co]]
theorem passes_check {α} {a p} {f : Unit → Except Abort α} {R} (t : Tested a) (h : p → Passes (f ()) R) : Passes (check a p >>= f) R := by
  unfold check; split_ifs with c
  exacts [h c, t]
theorem passes_pure {α} {y : α} {R : α → Prop} (h : R y) : Passes (pure y) R := h
theorem multiply_passes {H} {s : Held G} (e : s.D.t = D.t ∧ s.D.L = D.L) (l a t f) :
    Passes (s.multiply H j l a t f) fun x => InForm (shape D opened held .multiply) x.2.1 := by
  refine passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun e2 => passes_pure ?_
  dsimp only
  exact multiply_form (by exact e.1) (by exact e.2) (fun p c => third_lt _ p c) e2
theorem upload_keeps' (H x f l a f' z) : let s := (Held.jointKey H j (Held.upload H j f { D with s := x }).1 l a f' z).1
    s.D.t = D.t ∧ s.D.L = D.L := by
  simp only [Held.jointKey, Held.upload, Engine.took, and_self]
theorem formed (H shown) (held : ℕ → ℕ → List ℕ) (i : Party G) (n) :
    (Engine.lattice H i D shown held).Formed (Engine.lattice H j D shown held) n := by
  refine ⟨rfl, fun crs S k f => ⟨upload_form (D := D) (E := { D with s := Engine.strOf H crs })
    (opened := shown.length) (held := (List.range n).map fun i => (held i n).length) rfl _ 0, fun l a f' pad => ⟨?_, fun l' a' t f'' => ?_⟩⟩,
    fun e l a => ?_, fun e t w f => ?_, fun e l a t => ?_, fun e l a => ?_⟩
  · exact .cons (fits_packed fun c _ => ⟨cut_lt _ (.inl rfl) c, .inl rfl⟩) .nil
  · exact multiply_passes (s := (Held.jointKey H i _ l a f' _).1) (upload_keeps' ..) l' a' t f''
  · exact passes_check (by simp [Tested]) fun _ => trivial
  · refine passes_check (by simp [Tested]) fun _ => passes_pure ?_
    dsimp only [Wire.Engine.Sends, Engine.lattice]
    exact commit_form fun c => cut_lt _ (.inr rfl) c
  · refine passes_check (by simp [Tested]) fun ok => passes_pure ?_
    obtain ⟨-, own, -, -, ck, -⟩ := ok
    dsimp only [Wire.Engine.Sends, Engine.lattice]
    exact respond_form (fun e => (own i (Finset.mem_singleton_self i) e).1) (by simpa using ck)
  · exact passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun _ => by
      unfold check; split_ifs; exacts [trivial, by simp [Passes, Tested]]
attribute [local irreducible] shown shownSlots in
theorem forms_met : Forms := fun k G D j σ ps H hk S e => ⟨fun s f hf => by
  have n : ps.signers.length = D.T := e ▸ S.length
  have pairs : 0 < k.pairs.length ∧ k.pairs.length ≤ 192 := by
    rcases MoulinUnaided.Proof.Placing.ten hk with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel
  have fine := shape_fine (D := D) (opened := (shown k).length) (held := counts k ps.signers.length) (ps := ps) ⟨S.count ▸ pairs.2, S.signers.2⟩
    (by simp [counts]) (fun m hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · have := Prog.shown_few (k := k); rw [shown_eq, List.length_map] at this; omega
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
        rw [Met.held, List.length_map]
        unfold hidden
        exact (List.length_filter_le ..).trans (by rw [List.length_range']; omega)) s f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := plain_shape s i f hi
  split_ifs at this
  · subst this
    exact ⟨rfl, fine, .inr (.inr ⟨rfl, _, rfl, by rw [S.count]; exact Nat.mul_pos (by norm_num) pairs.1⟩)⟩
  · exact ⟨this.src, fine, this.route.imp id .inl⟩, fun i => formed H _ _ i _⟩

variable {β ω : Type} {read : List (Moulin.Engine.Form × Fp) → ω} {S : List ℕ}
theorem walk_along {h : ℕ → Holder} {hc why Q} {keep : Holder → Results → β} {End : (ℕ → β × ω) → β × ω → Prop} (t : ∀ s, Tested (why s))
    (e : ∀ o w, End (fun j => (keep (h j) o, w)) (keep hc o, w)) : ∀ (F : Rounds G (Option Results)) seen, Runs.Fine Q F →
      Along S End (fun j => Runs.walk read (h j) why (keep (h j)) F seen) (Runs.walk read hc why (keep hc) F seen)
  | .done none, _, _ => .stop (t _)
  | .done (some o), _, _ => .done (fun _ _ => rfl) (e o _)
  | .step _ _ v next, _, f => .round (fun _ _ => ⟨rfl, by simp⟩) (by rw [List.length_map]; exact f.1.trans (by norm_num))
      (walk_along t e _ _ (f.2 _))
theorem pub_eq (h h' o nb) : (Runs.batchOf h o nb).1.pub = (Runs.batchOf h' o nb).1.pub := by dsimp only [Runs.batchOf, rowsOf]
theorem taken_eq (h h' o nb) : (Runs.batchOf h o nb).2 = (Runs.batchOf h' o nb).2 := by rw [Runs.batchOf, Runs.batchOf]
theorem passes_ite {α} {c : Prop} [Decidable c] {y : α} {a R} (t : Tested a) (h : c → R y) : Passes (if c then .ok y else .error a) R := by
  split_ifs with e
  exacts [h e, t]
set_option maxRecDepth 20000 in
theorem alongs : Alongs := by
  refine ⟨fun G nb size S fresh products opened => walk_along (keep := fun h o => Runs.batchOf h o nb) (fun _ => by simp [Tested])
    (fun o w => ⟨fun _ _ => ⟨taken_eq .., pub_eq ..⟩, (List.length_filter_le ..).trans (by decide), trivial⟩) _ _ (Runs.fine_rounds ..), @fun X G size S fresh products opened t => ?_⟩
  have why s : Tested (keygenAbort s) := by unfold keygenAbort; split_ifs <;> simp [Tested]
  simp only [Runs.keyRun]
  generalize (fun l : Fin 6 => (draw P 5895 (t.stream calls (l + 1) 0)).getD 0) = g
  have fine := Runs.fine_rounds (G := G) (k := .keygen) (Runs.row size) (Runs.cells .keygen opened) g
  have first : ∀ a b v next, rounds .keygen G (Runs.row size) (Runs.cells .keygen opened) g = .step a b v next → 6 ≤ v.length := fun a b v next e => by
    change (if _ then _ else _) = _ at e
    split_ifs at e
    obtain ⟨l, hl⟩ := Prog.sums_first (V := Prog.view₀ .keygen (Runs.row size) (Runs.cells .keygen opened) g) (.inl rfl)
    rw [show Kind.keygen.last - 3 = (Kind.keygen.last - 4) + 1 from rfl, steps] at e
    cases e
    rw [List.length_map]
    refine le_of_le_of_eq ?_ (congrArg List.length hl).symm
    rw [List.length_append]
    exact Nat.le_add_right 6 _
  generalize rounds .keygen G (Runs.row size) (Runs.cells .keygen opened) g = F at fine first
  rcases F with (_ | o) | ⟨a, b, v, next⟩ <;> simp only [Runs.walk]
  · simp [Passes, Tested]
  · simp [Passes, Tested]
  refine passes_ite (by simp [Tested]) fun some => ⟨_, _, fun _ _ => ⟨if_pos some, by simp⟩, by simpa using first _ _ _ _ rfl,
    by rw [List.length_map]; exact fine.1.trans (by norm_num), fun y => walk_along why (fun _ _ => trivial) _ _ (fine.2 _)⟩
theorem honest : Honest := ⟨forms_met, alongs⟩
end Refine.MoulinUnaided.Met
