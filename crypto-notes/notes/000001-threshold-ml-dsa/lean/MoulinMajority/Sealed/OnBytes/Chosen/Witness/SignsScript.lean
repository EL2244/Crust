import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsPlan
import MoulinMajority.Sealed.OnBytes.Keys.Witness.SignsScriptKey
/-! # The values of the batch and of the online phase -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (outOf)
open MoulinMajority.Witness
open MoulinMajority.Witness.More
open MoulinMajority.Linking.Core (Van van_cut)
open Shared.Gauss
namespace Script
variable {α β : Type}

theorem served_eq (g : Oracles) {p : PostCommit Tri β} (h : ∀ x k, (servedLog g p).2 ≠ .ask x k) : (servedW g p).2 = (servedLog g p).2 := by
  induction p with
  | ask x k ih => cases x <;> first | exact ih _ h | exact (h _ _ rfl).elim
  | _ => rfl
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
def Like (n : ℕ) (m : Outgoing Tri OutputShares) : Prop := m.spread = decide (n = 1) ∧ m.lists = decide (1 ≤ n ∧ n ≤ 4) ∧ m.echo = (if n = 5 then ∅ else univ) ∧
  (n = 4 → ∃ y, m.step = .accept y ∧ (List.range 32).countP (y · ≠ none) = 1)
def likes : List (Outgoing Tri OutputShares → Prop) := [Like 0, Like 1, Like 2, Like 3, Like 4, Like 5]
theorem marks_listing {i : Sit} {x z} {P} (h : P { body := fun o => { entry := fun _ => if i ∈ (univ : Finset Sit) then x o else 0 }, echo := univ, lists := i ∈ (univ : Finset Sit), step := z }) :
    Marks [P] (listing i univ univ x z : PostCommit Tri _) := ⟨P, [], rfl, h, fun _ _ => rfl⟩
theorem marks_signing (key : KeyInfo) (i : Sit) (p m) : Marks likes (signing (tB key) i p [0] m) := by
  have opened {x z P} (h : P { body := fun o => { entry := fun _ => if i ∈ (univ : Finset Sit) then x o else 0 }, echo := univ, lists := i ∈ (univ : Finset Sit), step := z }) :
      Marks [P] (openChecked (tB key) i x z) := (marks_listing h).bind (ks' := []) fun _ => (marks_fitted ..).bind (ks' := []) fun _ => rfl
  have yes : decide (i ∈ (univ : Finset Sit)) = true := decide_eq_true (mem_univ i)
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
theorem count_one {l : Sit → Vals} {c : ℕ → Vals} (h : fit Tri.point univ 1 l = some c) (v : ∀ j, Van (1, 0) (l j)) (one : (c 0 0).1 = 1) :
    (List.range 32).countP (fun n => (c 0 n).1 = 1) = 1 := by
  have three : 1 + 1 ≤ #(univ : Finset Sit) := by rw [Finset.card_fin]; simp [trio]
  have lies (j) : l j = curve 1 c (Tri.point j) := by
    unfold fit at h; split_ifs at h with u
    cases h; exact u.choose_spec j (mem_univ j)
  have e := fit_unique (x := Tri.point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) three h (c' := fun k => cut (1, 0) (c k)) (fun j _ => by
    rw [(v j).cut, lies j]
    funext n; refine Prod.ext ?_ ?_
    · by_cases u : n < 1 <;> simp [cut, u, curve, Finset.sum_apply, Prod.fst_sum]
    · simp [cut, curve, Finset.sum_apply, Prod.snd_sum]) 0 (Nat.zero_le _)
  rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simpa using one), List.countP_eq_zero.2]
  intro τ u; obtain ⟨x, -, rfl⟩ := List.mem_map.1 u
  rw [e]; simp [cut]
/-- The steps read the entries of each reply and nothing else of it. -/
def Deaf : PostCommit Tri β → Prop
  | .send _ k => (∀ r r' l, k r l = k r' l) ∧ ∀ r l, Deaf (k r l)
  | .ask _ k => ∀ y, Deaf (k y)
  | _ => True
theorem Deaf.bind {p : PostCommit Tri α} {f : α → PostCommit Tri β} (h : Deaf p) (h' : ∀ a, Deaf (f a)) : Deaf (p >>= f) := by
  show Deaf (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨fun r r' l => by simp only [h.1 r r' l], fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem Deaf.served (g) {p : PostCommit Tri β} (h : Deaf p) : Deaf (servedW g p).2 := by
  induction p with
  | ask x k ih => exact ih _ (h _)
  | _ => exact h
theorem deaf_fitted (s f l) : Deaf (fitted s f l : PostCommit Tri _) := by unfold fitted; cases fit Tri.point s f l <;> trivial
theorem deaf_require (c : Prop) : Deaf (require c : PostCommit Tri _) := by unfold require; split_ifs <;> trivial
theorem deaf_listing (i s e x z) : Deaf (listing i s e x z : PostCommit Tri _) := ⟨fun _ _ _ => rfl, fun _ _ => trivial⟩
theorem deaf_signing (t : Task Tri) (i p ts m) : Deaf (signing t i p ts m) := by
  have opened (x z) : Deaf (openChecked t i x z) := (deaf_listing ..).bind fun _ => (deaf_fitted ..).bind fun _ => trivial
  unfold signing
  refine fun mu => ⟨fun _ _ _ => rfl, fun _ _ => Deaf.bind (p := openBatched t i _ _ _ _) ⟨fun _ _ _ => rfl, fun _ _ => ?_⟩ fun ⟨w, _⟩ pick => ?_⟩
  · exact (deaf_fitted ..).bind fun _ => (deaf_listing ..).bind fun _ => (deaf_fitted ..).bind fun _ => trivial
  · exact (deaf_require _).bind fun _ => (opened ..).bind fun _ => (opened ..).bind fun _ => (deaf_require _).bind fun _ => ⟨fun _ _ _ => rfl, fun _ _ => trivial⟩
attribute [local irreducible] NoDraw in
theorem still_pick (r : Row) (A mu wt) : NoDraw (pickOffset r hash A mu wt : X _) := by
  have each' {γ : Type} (f : _ → γ) (y : Fin 16 → Bytes) : NoDraw (each 16 fun j => f <$> (hash (y j) : X _)) :=
    Common.Hop.noDraw_each fun _ => Common.Hop.noDraw_map _ (Common.Hop.noDraw_call _)
  rw [pickOffset]
  exact Common.Hop.noDraw_bind (each' _ _) fun _ => Common.Hop.noDraw_bind (each' _ _) fun _ => Common.Hop.noDraw_pure _
end Script
open Script

attribute [local irreducible] pickOffset least
theorem scriptPart : ScriptPart := by
  obtain ⟨T, B, key, cy, ⟨κ, A, q, ⟨pl, -, p, e, p0, pd, pe⟩, -, home, ⟨l0, e', ll⟩, st⟩, hT0, c0⟩ := MoulinMajority.ByteMove.Run.keyRun_fine
  let S : Plot := ⟨fineTable, T, B, key, κ, A, q, p⟩
  have ok : S.Ok := by
    refine ⟨pl, p0, pd, fun n hn j => ?_, l0, fun n hn j => ?_, fun n hn j m k a => ?_, fun j => (st j).2.1.imp fun _ h => h.1⟩
    · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j
      exact ⟨m, k, a, b, c, d.2.1, f⟩
    · rcases hn.lt_or_eq with hn | rfl
      · obtain ⟨m, k, a, b, -⟩ := ll n hn j; exact ⟨m, k, a, b⟩
      · exact (st j).2.2
    · obtain ⟨m', k', a', -, c, d⟩ := ll n hn j
      cases a.symm.trans a'
      exact ⟨c.2.1, d⟩
  obtain ⟨R, κ', pool, x, hg, ht, hN, -, -, -, -, hκ, hfin, F, own, -, -, ⟨K, hK, hu0, hn0, h0, hj⟩, -, hq0, hp⟩ :=
    MoulinMajority.ByteMove.Run.Sign.batch_run key (fun j => curve 1 cy (Tri.point j)) home fun _ => rfl
  obtain ⟨early, late, -, -, -, ends, -⟩ := F
  rw [ht] at early late own; rw [hg, hN] at late; rw [hN, hfin] at ends
  obtain ⟨pl', -, p', _, p0', pd', pe'⟩ := early
  obtain ⟨l0', _, ll'⟩ := late
  let D₀ : Transcript Tri := ⟨tb key, []⟩
  let u (j : Sit) : ℕ × OutputShares := (0, R.own j)
  let j₀ : Sit := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (cy m)
  have onc (j) : ∀ x ∈ read4, R.own j x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hK j _ (.inl rfl), hK j _ (.inr (.inl rfl)), hK j _ (.inr (.inr rfl)), by rw [own, update_self]; rfl]
  have three : 1 + 1 ≤ #(univ : Finset Sit) := by rw [Finset.card_fin]; simp [trio]
  have hgo : ∀ j, WaveGo fineTable u pool D₀ [0] [] j := fun j =>
    wave_fits_fine (tb key) univ R.own pool (fun j => muAt fineTable (pool j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; exact three) (fun j => (hp j).2.1) (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j => (hp j).2.2.2 j₀)
      (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ((gv_at _ _ _ hu0 hn0 c0).trans h0) hj _ (fun _ => rfl) j
  obtain ⟨V⟩ := MoulinMajority.ByteMove.Run.Sign.wave_values u pool D₀ [] (.inr ⟨key, home, rfl⟩) (fun j => (hp j).2.1) hq0 hgo
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  let U : Sequel := ⟨fun j => curve 1 cy (Tri.point j), R.T, R.B, R.κ, p', R.q, pool, V.B, V.q, σ⟩
  have ow (j) : U.own S j = R.own j := (own j).symm
  have done (j) : R.q 2 j = .done (some (pool j)) := (ends j).resolve_right fun h => nomatch h.1
  have calm (n) (hn : n ≤ 2) (j x k) : R.q n j ≠ .ask x k := by
    rcases hn.lt_or_eq with hn | rfl
    · obtain ⟨m, k, a, -⟩ := ll' n hn j; rw [a]; nofun
    · rw [done]; nofun
  have opens (j) : (servedW fineTable ((fun _ => none) <$> signing (tB key) j (pool j) [0] [] : PostCommit Tri (Option ReadyBatch))).2 = V.q 0 j := by
    obtain ⟨f, k', a, -⟩ := waveQ₀_fly fineTable pool D₀ [0] [] j
    obtain ⟨k, e', -⟩ := signing_start (tb key) j (pool j) [0] []
    rw [V.first, a]
    simp only [D₀, waveQ₀, waveQ, e'] at a
    erw [e']
    show (servedW fineTable (k (muAt fineTable (pool j) []))).2 = _
    rw [a]; rfl
  have marks (n) (hn : n ≤ 5) (j) : Marks (likes.drop n) (V.q n j) := by
    induction n with
    | zero => rw [← opens]; exact ((marks_signing key j (pool j) []).bind (ks' := []) (f := fun _ => .done none) fun _ => rfl).served _
    | succ n ih =>
      obtain ⟨m, k, a, -⟩ := V.flies n (by omega) j
      have h := ih (by omega)
      rw [a] at h
      obtain ⟨P, ks, e₁, -, h⟩ := h
      have nx := (V.late n (by omega) j m k a { list := listOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) } rfl).2
      rw [← List.drop_drop, e₁, show V.q (n + 1) j = _ from (congrArg Prod.snd nx).symm]
      exact (h _ _).served _
  have deaf (n) (hn : n ≤ 5) (j) : Deaf (V.q n j) := by
    induction n with
    | zero => rw [← opens]; exact ((deaf_signing (tB key) j (pool j) [0] []).bind (f := fun _ => .done none) fun _ => trivial).served _
    | succ n ih =>
      obtain ⟨m, k, a, -⟩ := V.flies n (by omega) j
      have h := ih (by omega)
      rw [a] at h
      have nx := (V.late n (by omega) j m k a { list := listOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) } rfl).2
      rw [show V.q (n + 1) j = _ from (congrArg Prod.snd nx).symm]
      exact (h.2 _ _).served _
  have blind (n) (hn : n ≤ 5) (j m k) (a : V.q n j = .send m k) : Like n m := by
    have h := marks n hn j
    rw [a] at h
    obtain ⟨P, ks, e₁, h, -⟩ := h
    interval_cases n <;> (cases e₁; exact h)
  refine ⟨S, U, ok, rfl, home, fun n hn j => ?_, fun j => ?_, pl', p0', pd', fun n hn j => ?_, fun j => ?_, fun n hn j => ?_, fun j => ⟨done j, (hp j).2.2.1⟩, opens,
    fun n hn j => ?_, ⟨V.cb, tb_f key ▸ V.taken.1, count_one (tb_f key ▸ V.taken.1) (fun j => ?_) V.taken.2⟩, fun w₂ w₆ h₂ h₆ => ?_,
    fun msg => accepted_fine key hT0 _ msg _ fun _ => rfl⟩
  · rw [firstOf, show ByteMove.Run.stores (S.A n j) = [] from (st j).1 n hn]; rfl
  · obtain ⟨sh, a, b⟩ := (st j).2.1
    rw [firstOf, show ByteMove.Run.stores (S.A 4 j) = _ from a]
    exact congrArg (fun v => some (key, v)) b
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe' n hn j
    exact ⟨m, k, a, b, c, d.2.1, f⟩
  · have e := congrArg Prod.snd (l0' j)
    show (servedW fineTable (some <$> openMaskedKey (tb key) j key 0 (R.κ j).revealed)).2 = R.q 0 j
    rw [hκ]
    exact (served_eq _ fun x k h => calm 0 (by omega) j x k (e.symm.trans h)).trans e
  · obtain ⟨m, k, a, b, c, d⟩ := ll' n hn j
    refine ⟨m, k, a, ow j ▸ b, c.2.1, fun r fit => ?_⟩
    have e := congrArg Prod.snd (d r fit)
    exact (served_eq _ fun x k h => calm (n + 1) hn j x k (e.symm.trans h)).trans e
  · obtain ⟨m, k, a, b, c⟩ := V.flies n hn j
    obtain ⟨sp, ls, ec, ac⟩ := blind n hn j m k a
    refine ⟨m, k, a, ow j ▸ b, ⟨sp, ls, ec, c, ac⟩, fun lt => ?_⟩
    have got : gotW key (V.B n) n j = if m.spread then handOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) j false
        else listOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) := by
      unfold gotW; rw [sp]
      by_cases v : n = 1
      · subst v; rfl
      · rw [if_neg v, if_neg (by simpa using v)]; rfl
    have nx := V.late n lt j m k a { list := listOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) } rfl
    dsimp only at nx
    refine ⟨fun v => got ▸ nx.1 v, fun r _ => ?_⟩
    have d := deaf n hn j
    rw [a] at d
    show (servedW fineTable (k r (gotW key (V.B n) n j))).2 = V.q (n + 1) j
    rw [got, d.1 r { list := listOf (tb key) (MoulinMajority.ByteMove.Run.Sign.wf (tb key) n) (V.B n) }]
    exact congrArg Prod.snd nx.2
  · unfold listOf
    rcases h : MoulinMajority.ByteMove.Run.listed D₀.task (MoulinMajority.ByteMove.Run.Sign.wf D₀.task 4) j with _ | f
    · exact MoulinMajority.Linking.Core.van_zero _
    · obtain rfl := List.mem_singleton.1 (List.mem_of_find?_eq_some h)
      exact (van_cut _ _).mono (by simp [Field.entry, MoulinMajority.Form.span, span]) (by simp [Field.entry, MoulinMajority.Form.span, span])
  · obtain ⟨c₂, hc₂⟩ := fit_zero_some Tri.point univ 1
    have z₂ : c₂ 0 = 0 := fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _ three (fun _ _ => rfl) hc₂
    have zl (j) (_ : j ∈ univ) : zPoints (R.own j) = curve 1 (fun m => zPoints (K' m)) (Tri.point j) := lin_keep lin_zPoints z_reads (onc j)
    obtain ⟨cz, hcz⟩ := fit_of_curve zl
    have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
      have e := fit_unique (x := Tri.point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) three hc₂
        (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2) (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
          have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
          rw [vals_curve_snd] at this ⊢
          exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
      exact congrArg (fun v => (v k).2) (e.symm.trans z₂)
    have z₆ : cz 0 = 0 := by rw [fit_unique trio_point_inj (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _), z_at _ nx0 c0]
    have y₂ : (fun i => MoulinMajority.unpack [(true, 1536)] (w₂ i)) = fun _ => 0 := funext fun i => by
      obtain ⟨z, e⟩ := h₂ i
      rw [e, MoulinMajority.Byte.unpack_append, MoulinMajority.ByteMove.Run.Walk.unpack_pack', show (U.BW 1 i).toCoordinator = 0 from (V.values i).1]
      funext k; simp [cut]
    have y₆ : (fun i => MoulinMajority.unpack [(true, 1280)] (w₆ i)) = fun i => zPoints (R.own i) := funext fun i => by
      rw [h₆ i, MoulinMajority.ByteMove.Run.Walk.unpack_pack', show (U.BW 5 i).toCoordinator = zPoints (R.own i) from (V.values i).2.2]
      refine (Van.cut fun k => ⟨fun _ => rfl, fun v => ?_⟩).symm
      have v : 1280 ≤ k := v
      simp only [zPoints, ofQ, byTry_one]; exact if_neg (by omega)
    show fixed fineTable (finish (tb key) key [] w₂ w₆) = .pure (some σ)
    unfold finish
    rw [y₂, y₆, tb_f, show (tb key).parties = univ from rfl, hc₂, hcz]
    dsimp only
    rw [Common.Hop.fixed_eval fineTable (Common.Hop.noDraw_bind (Common.Hop.noDraw_call _) fun A => Common.Hop.noDraw_bind (noDraw_digest _ _) fun mu =>
      Common.Hop.noDraw_bind (still_pick ..) fun _ => Common.Hop.noDraw_pure _)]
    simp only [eval_bind, eval_pure, z₂, z₆, steer_fine fine_h, Option.map_some]
    exact congrArg (fun v => PMF.pure (some (Correct.assemble _ _ _ v))) (zero_add _)
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
