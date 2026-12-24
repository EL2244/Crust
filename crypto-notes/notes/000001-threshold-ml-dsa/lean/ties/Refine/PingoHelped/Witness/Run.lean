import Refine.Pingo.Witness.Run
import Refine.PingoHelped.Statement.Steps
import Refine.PingoHelped.Proof.Low
/-! # A line of requests on which an idle signer replies to the end, in either role -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (pooling coins kappaWidths entryWidths)
variable {Γ : Family} (K : Signer Γ) (O : Outside)

/-- What the caller brings to Reveal: mu of the empty message at an approver, and nothing at a helper. -/
def brought (a : Bool) : Option Bytes := if a then muOf K.tr [] [] else none
/-- Short requests on which Name, Start, the rounds of the engine, Roots, Toss, Ready and Reveal in the role a reply in turn, in a pool of
one block and one attempt, and then Answer if the rotations of this pool end and are not void. -/
def Line (a : Bool) (fresh seed : Bytes) : Prop := ∃ (r₀ r₁ r₂ r₃ r₄ r₅ y₀ y₁ y₂ y₃ y₄ y₅ t : Bytes) (s₀ s₁ s s₂ s₃ s₄ s₅ : Stage),
  (∀ r ∈ [r₀, r₁, r₂, r₃, r₄, r₅], r.length < 2 ^ 32) ∧ (K.opens (1, 1) fresh r₀).run = some (.ok ((y₀, (1, 1), s₀), t)) ∧
  let K := { K with blocks := 1, size := 1 }
  pooling (K.start O) r₁ s₀ = some (.ok y₁, s₁) ∧ Relation.ReflTransGen (Goes O) s₁ s ∧ pooling (K.roots O seed) r₂ s = some (.ok y₂, s₂) ∧
  pooling K.toss r₃ s₂ = some (.ok y₃, s₃) ∧ pooling K.ready r₄ s₃ = some (.ok y₄, s₄) ∧
  blocking (fun y tr _ b => K.reveal y tr b a (brought K a)) r₅ s₄ = some (.ok y₅, s₅) ∧
  ∃ x tr m, s₅ = .ready x tr m ∧ (Turns K.toSigner O tr → ∃ r₆ y₆ s₆, r₆.length < 2 ^ 32 ∧
    blocking (fun y tr r b => K.answer O y tr r b) r₆ s₅ = some (.ok y₆, s₆) ∧ y₆ ≠ [])

def sent₀ (pid : Bytes) (p : Place Γ) : Bytes := if K.Active 0 p then putSigned (kappaWidths Γ) (kappa₀ Γ) ++ root₀ K.toSigner pid p else []
def roots₀ (pid : Bytes) (p : Place Γ) : Roots :=
  if K.Active 0 p then ([kappa₀ Γ], [root₀ K.toSigner pid p]) else ([[]], [.replicate 64 0])

variable {K O} (hb : K.blocks = 1) (hs : K.size = 1) {d} (hr : OnRow d Γ.row)
include hb hr in
theorem min_one : min K.blocks K.turns = 1 := by have := turns_le hr; unfold Signer.turns; split <;> omega
include hr in
theorem widths_pos : (∀ n ∈ kappaWidths Γ, 1 ≤ n ∧ n ≤ 70) ∧ ∀ n ∈ entryWidths Γ, 1 ≤ n ∧ n ≤ 119 := by
  have := hr.bounds.extra
  refine ⟨fun n h => ?_, fun n h => ?_⟩
  · rw [List.eq_of_mem_replicate h, Relation.kappaSize]; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    have := sizes_small k hk; omega
include hb hr in
theorem roots_eats (pid p) : Eats (K.readRoots p) (sent₀ K pid p) (roots₀ K pid p) := by
  unfold Signer.readRoots sent₀ roots₀
  rw [min_one hb hr, hb, List.range_one]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  split
  · exact (Eats.signed _ fun n h => ((widths_pos hr).1 n h).1).bind (Eats.take (root_length ..)).last
  · simp only [pure_bind]; exact .pure _
include hb hr in
theorem sent_length (pid p) : (sent₀ K pid p).length = K.rootsLength p := by
  unfold sent₀ Signer.rootsLength
  rw [min_one hb hr, hb, List.range_one]
  split <;> simp [*, root_length]
include hs hr in
theorem check_eats {tr} (ht : Turns K.toSigner O tr) (x : Pool) (ct hash o) (a : Slot Γ) :
    ∃ v, Eats (K.check O x tr ((List.finRange _).map (roots₀ K x.pid)) 0 none ct 0 hash o a (proof₀ Γ)) [] v := by
  unfold Signer.check
  refine (Eats.within (v := (List.replicate 32 0, [], masked₀ Γ, (List.range 19).map fun _ => 0)) ?_).some0 ((Eats.need ?_).some0 ?_)
  · rw [depth_zero hs]
    exact (Eats.take (by simp)).bind ((Eats.pure []).bind ((Eats.signed _ fun n h => ((widths_pos hr).2 n h).1).bind
      (Eats.many 19 _ _ fun _ => .element 0).last))
  · rw [fin_get, roots₀, if_pos ⟨a, rfl⟩]; rfl
  · dsimp only
    rw [ite_self]
    obtain ⟨w, hw, hv⟩ := ht (K.seat 0 a)
    exact (Eats.ends hw).some0 ((Eats.need hv).some0 ((Eats.pure w).some0 ⟨_, .pure _⟩))

include hs hr in
theorem answer_ends {tr} (ht : Turns K.toSigner O tr) (x : Pool) (hx : x.coins = [0]) (ct) :
    ∃ m, m.length < 2 ^ 31 ∧ EndsIn (K.answer O x tr ((List.finRange _).map (roots₀ K x.pid)) 0 (.approved ct)) m (·.1 ≠ []) := by
  have hw := (by decide : ∀ r ∈ rows, r.v0 < r.v1 ∧ r.v1 < 2 ^ 12) _ hr.2; have hT := hr.bounds.T; have ha := hr.bounds.sizes.active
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
          rw [Pingo.Witness.range_get _ _ _ a.2]; simp [g, show a.val ≠ 0 from fun e => h (Fin.ext e)]) (by simp), Pingo.Witness.range_get _ _ _ (by omega)]
        simp [g]
      unfold Pingo.Signer.Window Coin.Row.InWindow
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [fin_get]; exact hΔ a
    · have := List.flatMap_eq_nil_iff.1 e ⟨0, by omega⟩ (by simp [Keeps])
      simpa [putF_length] using congrArg List.length this
  · have h1 := flat_le (List.range Γ.row.active) (two ∘ g) 2 fun i => (two_length _).le
    have h3 := List.sum_le_card_nsmul _ 119 fun n h => ((widths_pos hr).2 n h).2
    rw [show (entryWidths Γ).length = 311 from (List.length_map ..).trans sizes_length, smul_eq_mul] at h3
    have h2 := flat_le (List.finRange Γ.row.active) (fun _ => proof₀ Γ) 8000 fun _ => by
      rw [proof_length hs, Pingo.Signer.proofLength, depth_zero hs]; omega
    rw [List.length_range] at h1
    rw [List.length_finRange] at h2
    rw [List.length_append, List.length_append, List.length_append, two_length, List.length_replicate]
    omega

theorem after {β δ : Type} {p : P β} {f : β → P δ} {m v Q} (h : Ends p m v) (h' : ∀ s, EndsIn (f v) s Q) : EndsIn (p >>= f) m Q := by
  obtain ⟨s, e⟩ := h
  obtain ⟨w, ⟨s', e'⟩, q⟩ := h' s
  exact ⟨w, ⟨s', by rw [run_bind, e]; exact e'⟩, q⟩
theorem message_ends (K : Signer Γ) (a : Bool) : ∃ mu, Ends (Signer.message a (brought K a)) (if a then [] else .replicate 64 0) mu := by
  cases a
  · exact ⟨_, (Eats.take (n := 64) (m := .replicate 64 0) (by simp)).done (f := fun x _ => pure x) (.pure ..)⟩
  · exact ⟨_, (Eats.orElse (e := .Refused) (x := muOf K.tr [] []) (if_pos (by simp))).done (f := fun x _ => pure x) (.pure ..)⟩
theorem signers_count : K.signers.length = Γ.row.T := by
  have : K.signers.toFinset = Finset.univ.image K.party := by
    ext i; simp only [Signer.signers, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(·.2), fun ⟨p, e⟩ => ⟨e ▸ (K.S p).2, p, e⟩⟩
  rw [← List.toFinset_card_of_nodup (show K.signers.Nodup from List.nodup_range.filter _), this,
    Finset.card_image_of_injective _ (show K.party.Injective from fun a b e => K.S.injective (Fin.ext e)), Finset.card_univ, Fintype.card_fin]
/-- The name of the pool on this line. -/
def pidOf (K : Signer Γ) (fresh : Bytes) : Bytes := poolName K.kid (K.request 1 1) (.replicate (32 * K.j) 0 ++
  (read (stream cshake "pingo/fresh" [fresh]) 0 32 ++ .replicate (32 * (Γ.row.T - 1 - K.j)) 0))
/-- With an engine that passes, a signer that is idle in the first block replies along the line. -/
theorem line {d} (hr : OnRow d Γ.row) (idle : ¬ K.Active 0 K.j) {e₀' e out dg m fresh}
    (h1 : O.start (pidOf K fresh) 1 1 = some (e₀', out)) (h0 : Relation.ReflTransGen (Steps O) e₀' e) (h2 : O.verdict e = true)
    (hm : m.length < 2 ^ 32) (h3 : O.step e m = some (.ok (.inr ([0], dg)))) (on : K.online) (a : Bool) (V : ℕ) (hV : V < 2 ^ 64)
    (role : K.Admits V ∧ V.testBit (K.party K.j) = a) (seed : Bytes) : Line K O a fresh seed := by
  have hT := hr.bounds.T; have ha := hr.bounds.sizes.active
  let L : Signer Γ := { K with blocks := 1, size := 1 }
  let r₀ := K.request 1 1
  let x₀ := read (stream cshake "pingo/fresh" [fresh]) 0 32
  have twos (l : List ℕ) : (l.flatMap two).length = 2 * l.length := by simpa [input] using input_length [] l
  have l₀ : (K.signers.flatMap two).length = 2 * Γ.row.T := by rw [twos, signers_count]
  have la : K.active.length ≤ 17 := by unfold Signer.active; split <;> simp; omega
  have er : r₀ = K.signers.flatMap two ++ (two 1 ++ (two 1 ++ K.active.flatMap two)) := by simp [r₀, Signer.request, request]
  obtain ⟨t, e₀⟩ : Ends (K.opens (1, 1) fresh) r₀ (x₀, (1, 1), .named r₀ x₀) := by
    refine .get ?_
    rw [er]
    refine (Eats.take l₀).then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).then
      ((Eats.take (twos _)).done ((Eats.need ?_).then0 (.pure ..)))))
    exact ⟨er.symm, on, by norm_num⟩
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
    unfold Signer.plant
    rw [min_one (K := L) rfl hr]
    have idle' : ¬ L.Active 0 L.j := idle
    rw [show L.blocks = 1 from rfl]
    simp only [List.range_one, List.mapM_cons, List.mapM_nil, if_neg idle', pure_bind]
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
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by dsimp only; rw [Pingo.Witness.range_get _ _ _ k.succ.2]; simp [g]]
    dsimp only
    rw [Pingo.Witness.range_get _ _ _ (by simp)]; simp [g]
  let told : Bytes := if a then [] else .replicate 64 0
  obtain ⟨y₅, e₅, ct, q₅⟩ : EndsIn (L.reveal x tr 0 a (brought L a) .idle) (le 8 V ++ (.replicate (64 * Γ.row.active) 0 ++ (.replicate 64 0 ++ told)))
      fun r => ∃ ct, r.2 = .approved ct := by
    have eV : Eats (number <$> take 8) (le 8 V) V := by
      have := (Eats.take (le_length 8 V)).last (f := number)
      rwa [number_le, Nat.mod_eq_of_lt (by omega), bind_pure_comp] at this
    refine eV.thenIn ((Eats.need role).then0In ((Eats.take (by simp)).thenIn ((Eats.take (by simp)).thenIn ?_)))
    obtain ⟨mu, em⟩ := message_ends L a
    exact after em fun _ => .pure ⟨_, rfl⟩
  refine ⟨r₀, r₁, m, _, _, two 0 ++ _, _, _, _, _, _, _, t, _, _, _, _, _, _, _, ?_, e₀, e₁.pooling, e₁', e₂.pooling,
    e₃.pooling, e₄.pooling, q₄ ▸ Ends.blocking (f := fun y tr _ b => L.reveal y tr b a (brought L a)) rfl e₅, _, _, _, rfl, fun ht => ?_⟩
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
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, er, List.length_append, l₀, l₁, two_length,
    List.length_replicate, twos K.active, le_length]
  have : told.length ≤ 64 := by unfold told; split <;> simp
  omega

end Refine.PingoHelped.Witness
