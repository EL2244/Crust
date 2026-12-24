import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsScriptPhaseWave
import MoulinMajority.Witness.OnBytes.RunWalkAll
/-! # The online phase at the new committee ends in a signature -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (outOf Sc)
open MoulinMajority.Witness
open MoulinMajority.Witness.More
open MoulinMajority.Linking.Core
open Shared.Gauss
namespace Script
variable {α β : Type}

/-- The messages of the steps meet the tests of the list, in order. -/
def Marks : List (Outgoing Tri OutputShares → Prop) → PostCommit Tri β → Prop
  | ks, .done _ => ks = []
  | _, .fail => True
  | ks, .send m k => ∃ P ks', ks = P :: ks' ∧ P m ∧ ∀ r l, Marks ks' (k r l)
  | ks, .ask _ k => ∀ y, Marks ks (k y)
theorem Marks.bind : ∀ {ks ks'} {p : PostCommit Tri α} {f : α → PostCommit Tri β}, Marks ks p → (∀ a, Marks ks' (f a)) → Marks (ks ++ ks') (p >>= f)
  | _, _, .done a, _, hp, hf => by obtain rfl : _ = [] := hp; exact hf a
  | _, _, .fail, _, _, _ => trivial
  | _, ks', .send .., _, ⟨b, ks₀, rfl, t, h⟩, hf => ⟨b, ks₀ ++ ks', rfl, t, fun r l => Marks.bind (h r l) hf⟩
  | _, _, .ask .., _, hp, hf => fun y => Marks.bind (hp y) hf
theorem Marks.served (g) {ks} {p : PostCommit Tri β} (h : Marks ks p) : Marks ks (servedW g p).2 := by
  induction p with
  | ask x k ih => exact ih _ (h _)
  | _ => exact h
theorem marks_fitted (s f l) : Marks [] (fitted s f l : PostCommit Tri _) := by unfold fitted; cases fit Tri.point s f l; exacts [trivial, rfl]
theorem marks_require {c : Prop} {ks} {f : Unit → PostCommit Tri β} (h : c → Marks ks (f ())) : Marks ks (require c >>= f) := by
  unfold require; split_ifs with u
  exacts [h u, trivial]
/-- The kind of the message of round n + 1, but for the test on its challenges. -/
def Like (n : ℕ) (m : Outgoing Tri OutputShares) : Prop := m.spread = decide (n = 1) ∧ m.lists = decide (1 ≤ n ∧ n ≤ 4) ∧ m.echo = (if n = 5 then ∅ else new) ∧
  (n = 4 → ∃ y, m.step = .accept y ∧ (List.range 32).countP (y · ≠ none) = 1)
def likes : List (Outgoing Tri OutputShares → Prop) := [Like 0, Like 1, Like 2, Like 3, Like 4, Like 5]
theorem marks_listing {i : Sit} {x z} {P} (h : P { body := fun o => { entry := fun _ => if i ∈ new then x o else 0 }, echo := new, lists := i ∈ new, step := z }) :
    Marks [P] (MoulinMajority.listing i new new x z : PostCommit Tri _) := ⟨P, [], rfl, h, fun _ _ => rfl⟩
theorem marks_signing (key : KeyInfo) (i : Sit) (hi : i ∈ new) (p m) : Marks likes (signing (tB key) i p [0] m) := by
  have opened {x z P} (h : P { body := fun o => { entry := fun _ => if i ∈ new then x o else 0 }, echo := new, lists := i ∈ new, step := z }) :
      Marks [P] (openChecked (tB key) i x z) := (marks_listing h).bind (ks' := []) fun _ => (marks_fitted ..).bind (ks' := []) fun _ => rfl
  have yes : decide (i ∈ new) = true := decide_eq_true hi
  unfold signing
  refine Marks.bind (ks := []) (fun _ => rfl) fun mu => Marks.bind (ks := [Like 0]) ⟨_, [], rfl, ⟨rfl, rfl, rfl, nofun⟩, fun _ _ => rfl⟩ fun _ =>
    Marks.bind (ks := [Like 1, Like 2]) (ks' := [Like 3, Like 4, Like 5]) ?_ fun ⟨w, _⟩ => Marks.bind (ks := []) (fun _ => rfl) fun pick => ?_
  · exact Marks.bind (ks := [Like 1]) ⟨_, [], rfl, ⟨rfl, rfl, rfl, nofun⟩, fun _ _ => rfl⟩ fun ⟨_, _⟩ => (marks_fitted ..).bind (ks' := [Like 2]) fun _ =>
      (marks_listing (P := Like 2) ⟨rfl, yes, rfl, nofun⟩).bind (ks' := []) fun _ => (marks_fitted ..).bind (ks' := []) fun _ => rfl
  refine marks_require fun live => (opened (P := Like 3) ⟨rfl, yes, rfl, nofun⟩).bind (ks' := [Like 4, Like 5]) fun v =>
    (opened (P := Like 4) ⟨rfl, yes, rfl, fun _ => ⟨_, rfl, ?_⟩⟩).bind (ks' := [Like 5]) fun _ =>
      marks_require fun _ => ⟨_, [], rfl, ⟨rfl, rfl, rfl, nofun⟩, fun _ _ => trivial⟩
  have e : ([0].filter fun τ => (pick τ).map (·.c) ≠ none) = [0] := by
    by_cases c : (pick 0).map (·.c) ≠ none
    · exact List.filter_cons_of_pos (by simpa using c)
    · exact absurd (List.filter_cons_of_neg (by simpa using c)) live
  rw [e, show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp), List.countP_eq_zero.2]
  intro τ u; obtain ⟨x, -, rfl⟩ := List.mem_map.1 u; simp
theorem count_one {l : Sit → Vals} {c : ℕ → Vals} (h : fit Tri.point new 1 l = some c) (v : ∀ j, Van (1, 0) (l j)) (one : (c 0 0).1 = 1) :
    (List.range 32).countP (fun n => (c 0 n).1 = 1) = 1 := by
  have lies (j) (hj : j ∈ new) : l j = curve 1 c (Tri.point j) := by
    unfold fit at h; split_ifs at h with u
    cases h; exact u.choose_spec j hj
  have e := fit_unique (x := Tri.point) (s := new) (trio2_inj 1) (trio2_le 1) three h (c' := fun k => cut (1, 0) (c k)) (fun j hj => by
    rw [(v j).cut, lies j hj]
    funext n; refine Prod.ext ?_ ?_
    · by_cases u : n < 1 <;> simp [cut, u, curve, Finset.sum_apply, Prod.fst_sum]
    · simp [cut, curve, Finset.sum_apply, Prod.snd_sum]) 0 (Nat.zero_le _)
  rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simpa using one), List.countP_eq_zero.2]
  intro τ u; obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
  rw [e]; simp [cut]
attribute [local irreducible] NoDraw in
theorem still_pick (r : Row) (A mu wt) : NoDraw (pickOffset r hash A mu wt : X _) := by
  have each' {γ : Type} (f : _ → γ) (y : Fin 16 → Bytes) : NoDraw (each 16 fun j => f <$> (hash (y j) : X _)) :=
    Common.Hop.noDraw_each fun _ => Common.Hop.noDraw_map _ (Common.Hop.noDraw_call _)
  rw [pickOffset]
  exact Common.Hop.noDraw_bind (each' _ _) fun _ => Common.Hop.noDraw_bind (each' _ _) fun _ => Common.Hop.noDraw_pure _
theorem fit_on {l l' : Sit → Vals} (h : ∀ j ∈ new, l j = l' j) : fit Tri.point new 1 l = fit Tri.point new 1 l' := by
  have e : (fun c : ℕ → Vals => ∀ a ∈ new, l a = curve 1 c (Tri.point a)) = fun c => ∀ a ∈ new, l' a = curve 1 c (Tri.point a) :=
    funext fun c => propext (forall₂_congr fun a u => by rw [h a u])
  unfold fit
  simp only [e]
end Script
open Script

attribute [local irreducible] pickOffset least
theorem phasePart : PhasePart := fun U cy bt fine hT0 c0 hv => by
  obtain ⟨K, hK, hu0, hn0, h0, hj⟩ := fine.lined
  let j₀ : Sit := ⟨3, by decide⟩
  have hj₀ : j₀ ∈ new := by decide
  set key := U.key
  let own (j : Sit) : OutputShares := if j ∈ new then U.own j else 0
  let pool (j : Sit) : ReadyBatch := U.pool (if j ∈ new then j else j₀)
  have ow (j) (h : j ∈ new) : own j = U.own j := if_pos h
  have po (j) (h : j ∈ new) : pool j = U.pool j := congrArg U.pool (if_pos h)
  have inn (j : Sit) : (if j ∈ new then j else j₀) ∈ new := by split_ifs with h; exacts [h, hj₀]
  have hA (j) : (pool j).A = 0 := (fine.pool _ (inn j)).2.1
  have hq0 (j k) : (own j (.nonce 0) k).2 = 0 := by
    by_cases h : j ∈ new
    · rw [ow j h]; exact fine.nonce j h k
    · simp only [own, if_neg h]; rfl
  let K' (m : ℕ) : OutputShares := withKey (K m) (cy m)
  have onc (j) (h : j ∈ new) : ∀ x ∈ read4, own j x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [ow j h]
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hK j h _ (.inr (.inl rfl)), hK j h _ (.inl rfl), hK j h _ (.inr (.inr rfl)), by rw [Sequel.own, update_self, hv j h]; rfl]
  obtain ⟨V⟩ := wave_values key own pool hA hq0 fun j =>
    wave_fits_fine (tB key) new own pool (fun j => muAt fineTable (pool j) []) [] (fun _ => rfl) Subset.rfl (trio2_inj 1) (trio2_le 1)
      (by rw [tB_f]; exact three) hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j h => by rw [tB_f]; exact onc j h _ (by simp [read4]))
      (fun j h => by rw [tB_f]; exact onc j h _ (by simp [read4])) (fun j => (fine.pool _ (inn j)).2.2 j₀ hj₀)
      (fun j h => by rw [tB_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j h)) ((gv_at _ _ _ hu0 hn0 c0).trans h0) hj _ (fun _ => rfl) j
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tB key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tB key).row 0 (enc' 14 0) 0))
  have opens (j) : (servedW fineTable ((fun _ => none) <$> signing (tB key) j (pool j) [0] [] : PostCommit Tri (Option ReadyBatch))).2 = V.q 0 j := by
    obtain ⟨k, e', hk⟩ := signing_start (tB key) j (pool j) [0] []
    obtain ⟨f, k', a, -⟩ := hk (muAt fineTable (pool j) [])
    rw [V.first]
    simp only [waveQ, e']
    show (servedW fineTable (k (muAt fineTable (pool j) []))).2 = _
    rw [a]; rfl
  have marks (n) (hn : n ≤ 5) (j) (h : j ∈ new) : Marks (likes.drop n) (V.q n j) := by
    induction n with
    | zero => rw [← opens]; exact ((marks_signing key j h (pool j) []).bind (ks' := []) (f := fun _ => .done none) fun _ => rfl).served _
    | succ n ih =>
      obtain ⟨m, k, a, -⟩ := V.flies n (by omega) j
      have w := ih (by omega)
      rw [a] at w
      obtain ⟨P, ks, e₁, -, w⟩ := w
      rw [← List.drop_drop, e₁, ← (V.late n (by omega) j h m k a {}).2]
      exact (w _ _).served _
  have blind (n) (hn : n ≤ 5) (j) (h : j ∈ new) (m k) (a : V.q n j = .send m k) : Like n m := by
    have w := marks n hn j h
    rw [a] at w
    obtain ⟨P, ks, e₁, w, -⟩ := w
    interval_cases n <;> (cases e₁; exact w)
  refine ⟨V.B, V.q, σ, fun j h => po j h ▸ opens j, fun n hn j h => ?_, ⟨V.cb, V.taken.1, count_one V.taken.1 (fun j => ?_) V.taken.2⟩, fun w₂ w₆ h₂ h₆ => ?_,
    fun msg => accepted_fine key hT0 _ msg _ fun _ => rfl⟩
  · obtain ⟨m, k, a, b, c⟩ := V.flies n hn j
    obtain ⟨sp, ls, ec, ac⟩ := blind n hn j h m k a
    refine ⟨m, k, a, (ow j h ▸ b :), ⟨sp, ls, ec, c, ac⟩, fun lt => ?_⟩
    have got : gotW key (V.B n) n j = if m.spread then handOf (tB key) (FW key n) (V.B n) j false else listOf (tB key) (FW key n) (V.B n) := by
      unfold gotW; rw [sp]
      by_cases v : n = 1
      · subst v; rfl
      · rw [if_neg v, if_neg (by simpa using v)]
    exact ⟨fun v => got ▸ (V.late n lt j h m k a {}).1 v, fun r _ => got ▸ (V.late n lt j h m k a r).2⟩
  · unfold listOf
    rcases h : MoulinMajority.ByteMove.Hand.listed (tB key) (FW key 4) j with _ | f
    · exact van_zero _
    · obtain rfl := List.mem_singleton.1 (List.mem_of_find?_eq_some h)
      exact (van_cut _ _).mono (by simp only [Field.entry, ite_self, List.append_nil]; simp [MoulinMajority.Form.span, span]) (by simp only [Field.entry, ite_self, List.append_nil]; simp [MoulinMajority.Form.span, span])
  · obtain ⟨c₂, hc₂⟩ := fit_zero_some Tri.point new 1
    have z₂ : c₂ 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ three (fun _ _ => rfl) hc₂
    have zl (j) (h : j ∈ new) : zPoints (own j) = curve 1 (fun m => zPoints (K' m)) (Tri.point j) := lin_keep lin_zPoints z_reads (onc j h)
    obtain ⟨cz, hcz⟩ := fit_of_curve zl
    have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
      have e := fit_unique (x := Tri.point) (s := new) (trio2_inj 1) (trio2_le 1) (f := 1) three hc₂
        (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2) (fun j h => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
          have := congrArg (fun v => (v k).2) (onc j h (.nonce 0) (by simp [read4]))
          rw [vals_curve_snd] at this ⊢
          exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
      exact congrArg (fun v => (v k).2) (e.symm.trans z₂)
    have z₆ : cz 0 = 0 := by rw [fit_unique (trio2_inj 1) (trio2_le 1) three hcz zl 0 (Nat.zero_le _), z_at _ nx0 c0]
    have y₂ : fit Tri.point new 1 (fun i => MoulinMajority.unpack [(true, 1536)] (w₂ i)) = some c₂ := (fit_on fun i h => by
      obtain ⟨z, e⟩ := h₂ i h
      rw [e, MoulinMajority.Byte.unpack_append, MoulinMajority.ByteMove.Run.Walk.unpack_pack', show (V.B 1 i).toCoordinator = 0 from (V.values i).1]
      funext k; simp [cut]).trans hc₂
    have y₆ : fit Tri.point new 1 (fun i => MoulinMajority.unpack [(true, 1280)] (w₆ i)) = some cz := (fit_on fun i h => by
      rw [h₆ i h, MoulinMajority.ByteMove.Run.Walk.unpack_pack', show (V.B 5 i).toCoordinator = zPoints (own i) from (V.values i).2]
      refine (Van.cut fun k => ⟨fun _ => rfl, fun v => ?_⟩).symm
      have v : 1280 ≤ k := v
      simp only [zPoints, ofQ, byTry_one]; exact if_neg (by omega)).trans hcz
    show fixed fineTable (finish (tB key) key [] w₂ w₆) = .pure (some σ)
    unfold finish
    rw [tB_f, show (tB key).parties = new from rfl, y₂, y₆]
    dsimp only
    rw [Common.Hop.fixed_eval fineTable (Common.Hop.noDraw_bind (Common.Hop.noDraw_call _) fun A => Common.Hop.noDraw_bind (noDraw_digest _ _) fun mu =>
      Common.Hop.noDraw_bind (still_pick ..) fun _ => Common.Hop.noDraw_pure _)]
    simp only [eval_bind, eval_pure, z₂, z₆, steer_fine fine_h, Option.map_some]
    exact congrArg (fun v => PMF.pure (some (Correct.assemble _ _ _ v))) (zero_add _)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
