import Refine.Pingo.Witness.Eats
/-! # A line of requests on which an idle signer replies to the end -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Witness
open Signer
variable {Γ : Family} (K : Signer Γ) (O : Outside)

/-- The step on a middle reply of the engine replies on some short request. -/
def Goes (s s' : Stage) : Prop := ∃ r y : Bytes, r.length < 2 ^ 32 ∧ pooling (coins O) r s = some (.ok y, s')
/-- The rotations of the first attempt under tr end and are not void. -/
def Turns (tr : Bytes) : Prop := ∀ p, ∃ w ∈ O.twist tr 0 0 (K.party p), O.void w = false
/-- Short requests on which Name, Start, the rounds of the engine, Roots, Toss, Ready and Reveal reply in turn, in a pool of one block
and one attempt, and then Answer if the rotations of this pool end and are not void. -/
def Line (fresh seed : Bytes) : Prop := ∃ (r₀ r₁ r₂ r₃ r₄ r₅ y₀ y₁ y₂ y₃ y₄ y₅ t : Bytes) (s₀ s₁ s s₂ s₃ s₄ s₅ : Stage),
  (∀ r ∈ [r₀, r₁, r₂, r₃, r₄, r₅], r.length < 2 ^ 32) ∧ (opens K (1, 1) fresh r₀).run = some (.ok ((y₀, (1, 1), s₀), t)) ∧
  let K := { K with blocks := 1, size := 1 }
  pooling (K.start O) r₁ s₀ = some (.ok y₁, s₁) ∧ Relation.ReflTransGen (Goes O) s₁ s ∧ pooling (K.roots O seed) r₂ s = some (.ok y₂, s₂) ∧
  pooling K.toss r₃ s₂ = some (.ok y₃, s₃) ∧ pooling K.ready r₄ s₃ = some (.ok y₄, s₄) ∧
  blocking (fun y tr _ b => K.reveal y tr b [] []) r₅ s₄ = some (.ok y₅, s₅) ∧
  ∃ x tr m, s₅ = .ready x tr m ∧ (Turns K O tr → ∃ r₆ y₆ s₆, r₆.length < 2 ^ 32 ∧
    blocking (fun y tr r b => K.answer O y tr r b) r₆ s₅ = some (.ok y₆, s₆) ∧ y₆ ≠ [])

theorem flat_le {ι : Type} (l : List ι) (m : ι → Bytes) (n : ℕ) (h : ∀ i, (m i).length ≤ n) : (l.flatMap m).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem read_length (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem range_get {β : Type} [Inhabited β] (n : ℕ) (g : ℕ → β) (i : ℕ) (h : i < n) : ((List.range n).map g)[i]! = g i := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem fin_get {β : Type} [Inhabited β] {n : ℕ} (g : Fin n → β) (i : Fin n) : ((List.finRange n).map g)[i.val]! = g i := by
  rw [getElem!_pos _ _ (by simp)]; simp

/-- The masked entries, the proof and the root that the line uses. -/
def masked₀ (Γ : Family) : List ℤ := .replicate (entryWidths Γ).length 0
def proof₀ (Γ : Family) : Bytes :=
  .replicate 32 0 ++ ([] ++ (putSigned (entryWidths Γ) (masked₀ Γ) ++ (List.range 19).flatMap fun _ => putF 0))
def root₀ (pid : Bytes) (p : Place Γ) : Bytes := leafName (input pid [0, K.party p]) 0 (.replicate 32 0) ((masked₀ Γ).take 258)
def kappa₀ (Γ : Family) : List ℤ := .replicate (kappaWidths Γ).length 0
def sent₀ (pid : Bytes) (p : Place Γ) : Bytes := if Γ.Active 0 p then putSigned (kappaWidths Γ) (kappa₀ Γ) ++ root₀ K pid p else []
def roots₀ (pid : Bytes) (p : Place Γ) : Roots :=
  if Γ.Active 0 p then ([kappa₀ Γ], [root₀ K pid p]) else ([[]], [.replicate 64 0])
theorem root_length (pid p) : (root₀ K pid p).length = 64 := read_length ..

variable {K O} (hb : K.blocks = 1) (hs : K.size = 1) {d} (hr : OnRow d Γ.row)
include hb hr in
theorem min_one : min K.blocks Γ.turns = 1 := by have := turns_le hr; omega
include hr in
theorem widths_pos : (∀ n ∈ kappaWidths Γ, 1 ≤ n ∧ n ≤ 70) ∧ ∀ n ∈ entryWidths Γ, 1 ≤ n ∧ n ≤ 119 := by
  have := hr.bounds.extra
  refine ⟨fun n h => ?_, fun n h => ?_⟩
  · rw [List.eq_of_mem_replicate h, Relation.kappaSize]; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    have := sizes_small k hk; omega
include hb hr in
theorem roots_eats (pid p) : Eats (K.readRoots p) (sent₀ K pid p) (roots₀ K pid p) := by
  unfold readRoots sent₀ roots₀
  rw [min_one hb hr, hb, List.range_one]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  split
  · exact (Eats.signed _ fun n h => ((widths_pos hr).1 n h).1).bind (Eats.take (root_length ..)).last
  · simp only [pure_bind]; exact .pure _
include hb hr in
theorem sent_length (pid p) : (sent₀ K pid p).length = K.rootsLength p := by
  unfold sent₀ rootsLength
  rw [min_one hb hr, hb, List.range_one]
  split <;> simp [*, root_length]
include hs in
theorem depth_zero : K.depth = 0 := by simp [depth, hs]
include hs in
theorem proof_length : (proof₀ Γ).length = K.proofLength := by
  simp [proof₀, proofLength, depth_zero hs, List.length_flatMap, putF_length]; omega

include hs hr in
theorem check_eats {tr} (ht : Turns K O tr) (x : Pool) (ct hash o) (a : Slot Γ) :
    ∃ v, Eats (K.check O x tr ((List.finRange _).map (roots₀ K x.pid)) 0 none ct 0 hash o a (proof₀ Γ)) [] v := by
  unfold check
  refine (Eats.within (v := (List.replicate 32 0, [], masked₀ Γ, (List.range 19).map fun _ => 0)) ?_).some0 ((Eats.need ?_).some0 ?_)
  · rw [depth_zero hs]
    exact (Eats.take (by simp)).bind ((Eats.pure []).bind ((Eats.signed _ fun n h => ((widths_pos hr).2 n h).1).bind
      (Eats.many 19 _ _ fun _ => .element 0).last))
  · rw [fin_get, roots₀, if_pos ⟨a, rfl⟩]; rfl
  · dsimp only
    rw [ite_self]
    obtain ⟨w, hw, hv⟩ := ht (Γ.seat K.j 0 a)
    exact (Eats.ends hw).some0 ((Eats.need hv).some0 ((Eats.pure w).some0 ⟨_, .pure _⟩))

include hs hr in
theorem answer_ends {tr} (ht : Turns K O tr) (x : Pool) (hx : x.coins = [0]) (ct) :
    ∃ m, m.length < 2 ^ 31 ∧ EndsIn (K.answer O x tr ((List.finRange _).map (roots₀ K x.pid)) 0 (.approved ct)) m (·.1 ≠ []) := by
  have hw := hr.bounds.sizes.window; have hT := hr.bounds.T; have ha := hr.bounds.sizes.active
  let g (i : ℕ) := if i = 0 then Γ.row.v0 else 0
  choose Δ hΔ using fun a => check_eats hs hr ht x ct (.replicate 48 0) ((List.range Γ.row.active).map g)[a.val]! a
  refine ⟨two 0 ++ (.replicate 48 0 ++ ((List.range Γ.row.active).flatMap (two ∘ g) ++ (List.finRange Γ.row.active).flatMap fun _ => proof₀ Γ)), ?_, ?_⟩
  rotate_left
  · unfold Signer.answer
    refine (Eats.pure (ct, none)).then0In (.get ?_)
    have at0 : Eats K.attempt (two 0) 0 :=
      (Eats.num (by norm_num)).bind1 (Eats.bind0 (f := fun _ => Pure.pure 0) (Eats.need (show 0 < K.size by omega)) (.pure 0))
    refine at0.thenIn ?_
    refine (Eats.take (by simp)).thenIn ((Eats.many _ _ g fun i => .score (by dsimp only [g]; split <;> omega)).thenIn ?_)
    refine Eats.doneIn (v := (List.finRange _).map fun _ => proof₀ Γ) (.mapM _ _ _ fun a _ => ?_) ((Eats.need ?_).then0In
      ((Eats.mapM0 _ Δ fun a _ => ?_).then0In (.pure fun e => ?_)))
    · rw [ite_self]; exact .take (proof_length hs)
    · have e : Coin.total (x.coins[0 * K.size + 0]! : Coin.Score) Finset.univ
          (fun a : Slot Γ => (((List.range Γ.row.active).map g)[a.val]! : Coin.Score)) = Γ.row.v0 := by
        rw [Coin.total, hx, Finset.sum_eq_single (⟨0, by omega⟩ : Slot Γ) (fun a _ h => by
          rw [range_get _ _ _ a.2]; simp [g, show a.val ≠ 0 from fun e => h (Fin.ext e)]) (by simp), range_get _ _ _ (by omega)]
        simp [g]
      unfold Window Coin.Row.InWindow
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [fin_get]; exact hΔ a
    · have := List.flatMap_eq_nil_iff.1 e ⟨0, by omega⟩ (by simp [Keeps])
      simpa [putF_length] using congrArg List.length this
  · have h1 := flat_le (List.range Γ.row.active) (two ∘ g) 2 fun i => (two_length _).le
    have h3 := List.sum_le_card_nsmul _ 119 fun n h => ((widths_pos hr).2 n h).2
    rw [show (entryWidths Γ).length = 311 from (List.length_map ..).trans sizes_length, smul_eq_mul] at h3
    have h2 := flat_le (List.finRange Γ.row.active) (fun _ => proof₀ Γ) 8000 fun _ => by
      rw [proof_length hs, proofLength, depth_zero hs]; omega
    rw [List.length_range] at h1
    rw [List.length_finRange] at h2
    rw [List.length_append, List.length_append, List.length_append, two_length, List.length_replicate]
    omega

/-- The name of the pool on this line. -/
def pidOf (K : Signer Γ) (fresh : Bytes) : Bytes := poolName K.kid (request (List.ofFn K.party) 1 1) (.replicate (32 * K.j) 0 ++
  (read (stream cshake "pingo/fresh" [fresh]) 0 32 ++ .replicate (32 * (Γ.row.T - 1 - K.j)) 0))
def Steps (O : Outside) (e e' : engine.Engine) : Prop := O.verdict e = false ∧ ∃ r y : Bytes, r.length < 2 ^ 32 ∧ O.step e r = some (.ok (.inl (e', y)))
/-- With an engine that passes, a signer that is idle in the first block replies along the line. -/
theorem line {d} (hr : OnRow d Γ.row) (idle : ¬ Γ.Active 0 K.j) {e₀' e out dg m fresh}
    (h1 : O.start (pidOf K fresh) 1 1 = some (e₀', out)) (h0 : Relation.ReflTransGen (Steps O) e₀' e) (h2 : O.verdict e = true)
    (hm : m.length < 2 ^ 32) (h3 : O.step e m = some (.ok (.inr ([0], dg)))) (seed : Bytes) : Line K O fresh seed := by
  have hT := hr.bounds.T; have ha := hr.bounds.sizes.active
  let L : Signer Γ := { K with blocks := 1, size := 1 }
  let r₀ := request (List.ofFn K.party) 1 1
  let x₀ := read (stream cshake "pingo/fresh" [fresh]) 0 32
  have l₀ : ((List.ofFn K.party).flatMap two).length = 2 * Γ.row.T := by
    have := input_length [] (List.ofFn K.party)
    rwa [input, List.nil_append, List.length_nil, Nat.zero_add, List.length_ofFn] at this
  obtain ⟨t, e₀⟩ : Ends (opens K (1, 1) fresh) r₀ (x₀, (1, 1), .named r₀ x₀) := by
    refine .get ?_
    rw [show r₀ = (List.ofFn K.party).flatMap two ++ (two 1 ++ two 1) from List.append_assoc ..]
    refine (Eats.take l₀).then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).done ((Eats.need ?_).then0 (.pure ..))))
    exact ⟨(List.append_assoc ..).symm, by norm_num⟩
  let r₁ : Bytes := .replicate (32 * K.j) 0 ++ (x₀ ++ .replicate (32 * (Γ.row.T - 1 - K.j)) 0)
  have lx : x₀.length = 32 := read_length ..
  have l₁ : r₁.length = 32 * Γ.row.T := by have := K.j.2; simp [r₁, lx]; omega
  let pid := poolName K.kid r₀ r₁
  have e₁ : Ends (L.start O (.named r₀ x₀)) r₁ (out, .coins pid e₀') :=
    .get ((Eats.need l₁).then0 ((Eats.need (by
      show (r₁.drop (32 * K.j)).take 32 = x₀
      rw [List.drop_left' (by simp), List.take_left' lx])).then0 ((Eats.ends h1).then0 (.pure ..))))
  have e₁' : Relation.ReflTransGen (Goes O) (.coins pid e₀') (.coins pid e) := h0.lift (Stage.coins pid) fun a b ⟨v, r, y, l, h⟩ =>
    ⟨r, y, l, (show Ends (coins O (.coins pid a)) r (y, .coins pid b) from
      (Eats.need v).then0 (.get ((Eats.ends h).then0 (.pure ..)))).pooling⟩
  let x : Pool := ⟨pid, dg, [0], [.idle], [false]⟩
  have e₂ : Ends (L.roots O seed (.coins pid e)) m ([], .rooted x []) := by
    refine (Eats.need h2).then0 (.get ((Eats.ends h3).then0 ?_))
    show Ends (L.plant O pid ([0], dg) seed) m _
    unfold plant
    rw [min_one (K := L) rfl hr]
    simp only [L, List.range_one, List.mapM_cons, List.mapM_nil, if_neg idle, pure_bind]
    exact .pure ..
  obtain ⟨y₃, e₃, lst, y, q₃⟩ : EndsIn (L.toss (.rooted x [])) ((List.finRange _).flatMap (sent₀ L pid))
      fun r => ∃ lst y, r.2 = .tossed x lst y ((List.finRange _).map (roots₀ L pid)) := by
    refine Eats.doneIn (v := (List.finRange _).map fun p => (sent₀ L pid p, roots₀ L pid p)) (.mapM _ _ _ fun p _ => ?_)
      (.pure ⟨_, _, congrArg (Stage.tossed x _ _) (List.map_map ..)⟩)
    have r := (roots_eats (K := L) rfl hr pid p).within.last (f := fun v => (sent₀ L pid p, v))
    dsimp only
    split
    · have z : sent₀ L pid p = [] := by subst p; exact if_neg idle
      rw [z] at r ⊢
      exact (Eats.pure []).bind0 r
    · exact (Eats.take (sent_length (K := L) rfl hr pid p)).bind1 r
  let g (i : ℕ) : F := if i = 0 then y else 0
  obtain ⟨y₄, e₄, tr, q₄⟩ : EndsIn (L.ready y₃.2) ((List.range (Γ.row.f + 1)).flatMap (putF ∘ g))
      fun r => ∃ tr, r.2 = .ready x tr ((List.finRange _).map (roots₀ L pid)) := by
    rw [q₃]
    refine .get ((Eats.many _ _ g fun i => .element _).doneIn ((Eats.need ?_).then0In (.pure ⟨_, rfl⟩)))
    unfold Seeds.Passes
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by dsimp only; rw [range_get _ _ _ k.succ.2]; simp [g]]
    dsimp only
    rw [range_get _ _ _ (by simp)]; simp [g]
  obtain ⟨y₅, e₅, ct, q₅⟩ : EndsIn (L.reveal x tr 0 [] [] .idle) (.replicate (64 * Γ.row.active) 0 ++ .replicate 64 0)
      fun r => ∃ ct, r.2 = .approved ct :=
    (Eats.need (by simp)).then0In ((Eats.take (by simp)).thenIn ((Eats.take (by simp)).doneIn (.pure ⟨_, rfl⟩)))
  refine ⟨r₀, r₁, m, _, _, two 0 ++ _, _, _, _, _, _, _, t, _, _, _, _, _, _, _, ?_, e₀, e₁.pooling, e₁', e₂.pooling,
    e₃.pooling, e₄.pooling, q₄ ▸ Ends.blocking (f := fun y tr _ b => L.reveal y tr b [] []) rfl e₅, _, _, _, rfl, fun ht => ?_⟩
  swap
  · obtain ⟨r₆, l₆, y₆, e₆, q₆⟩ := answer_ends (K := L) rfl hr ht { x with blocks := [.approved ct] } rfl ct
    exact ⟨two 0 ++ r₆, _, _, by rw [List.length_append, two_length]; omega,
      q₅ ▸ Ends.blocking (f := fun y tr r b => L.answer O y tr r b) rfl e₆, q₆⟩
  have hk := List.sum_le_card_nsmul _ 70 fun n h => ((widths_pos hr).1 n h).2
  rw [show (kappaWidths Γ).length = 128 from List.length_replicate, smul_eq_mul] at hk
  have l₃ := flat_le (List.finRange Γ.row.T) (sent₀ L pid) 2000 fun p => by
    unfold sent₀; split <;> simp [root_length]; omega
  have l₄ := flat_le (List.range (Γ.row.f + 1)) (putF ∘ g) 32 fun i => (putF_length _).le
  simp only [List.length_finRange, List.length_range] at l₃ l₄
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, r₀, request, List.length_append, l₀, l₁, two_length,
    List.length_replicate, List.length_nil]
  omega

end Witness

end Refine.Pingo
