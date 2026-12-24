import MoulinHelped.Adaptive.Proof.MoreLevel
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
/-! # The calls of the simulators and the levels of attempts -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {A : Mat} {lev lev' : ℕ → ℕ} {δ δ' v : OutputShares} {t : Task G} {Rv : ℕ → Prop} {a a' : OnlineRun G} {x : Step}

theorem hidden_nonce {k : ℕ} {y : ℕ → Fq} (h1 : 1 ≤ lev k → imageOf A y = 0) (h3 : lev k < 3) : Hidden A lev (Pi.single (.nonce k) (ofQ y)) := by
  refine ⟨fun x a _ => Pi.single_eq_of_ne (a k) _, fun τ => ?_, fun τ => ?_⟩
  · by_cases e : τ = k
    · subst e; rw [Pi.single_eq_same]; exact ⟨fun _ => rfl, h1, fun q => absurd q h3.not_ge⟩
    · rw [Pi.single_eq_of_ne (by simpa using e)]; exact ⟨fun _ => rfl, fun _ => image_zero A, fun _ => rfl⟩
  · rw [Pi.single_eq_of_ne (by simp)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem hidden_noise {k : ℕ} {y : ℕ → Moulin.Fp} (h2 : 2 ≤ lev k → y 0 = 0) (h3 : lev k < 3) : Hidden A lev (Pi.single (.noise k) (ofP y)) := by
  refine ⟨fun x _ a => Pi.single_eq_of_ne (a k) _, fun τ => ?_, fun τ => ?_⟩
  · rw [Pi.single_eq_of_ne (by simp)]; exact ⟨fun _ => rfl, fun _ => image_zero A, fun _ => rfl⟩
  · by_cases e : τ = k
    · subst e; rw [Pi.single_eq_same]; exact ⟨h2, fun q => absurd q h3.not_ge⟩
    · rw [Pi.single_eq_of_ne (by simpa using e)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem within_single {x : Output} {y : Vals} (h : ∀ k, ((room t Rv x).1 ≤ k → (y k).1 = 0) ∧ ((room t Rv x).2 ≤ k → (y k).2 = 0)) :
    Within t Rv (Pi.single x y) := within_iff.2 fun x' k => by
  by_cases e : x' = x
  · subst e; rw [Pi.single_eq_same]; exact h k
  · rw [Pi.single_eq_of_ne e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem flat_far {V : Type} [Zero V] (v : Both V) {k : ℕ} (h : 2816 ≤ k) : flat v k = 0 := by
  rw [flat, if_neg (by omega), nth, dif_neg (by omega)]
theorem within_nonce (ht : t.attempts ≠ 0) {k : ℕ} (h : Rv k) (y : Both Fq) : Within t Rv (Pi.single (.nonce k) (ofQ (flat y))) :=
  within_single fun i => ⟨fun _ => rfl, fun e => flat_far y (by simpa [room.eq_def, ht, h] using e)⟩
theorem within_noise (ht : t.attempts ≠ 0) {k m : ℕ} (h : Rv k) (lt : m < 121) (y : Moulin.Fp) : Within t Rv (Pi.single (.noise k) (ofP (Pi.single m y))) :=
  within_single fun i => ⟨fun e => Pi.single_eq_of_ne (by have : 121 ≤ i := by simpa [room.eq_def, ht, h] using e
                                                          omega) _, fun _ => rfl⟩
/-- What the call for attempt k does, in terms of its level f. -/
def Did (A : Mat) (t : Task G) (Rv : ℕ → Prop) (ts : List ℕ) (x : Step) (f : List KeyState → ℕ) (k : ℕ) (v : OutputShares) (la lb : List KeyState) : Prop :=
  (∀ lev : ℕ → ℕ, (Names ts x k → lev k ≤ f la) → Hidden A lev v) ∧ (∀ lev : ℕ → ℕ, lev k ≤ f la → raise lev ts x k ≤ f lb) ∧
    (t.attempts ≠ 0 → (Names ts x k → Rv k) → Within t Rv v)
theorem did_idle {ts : List ℕ} {f k} (h : ¬ Names ts x k) : Did A t Rv ts x f k 0 l l := by
  refine ⟨fun _ _ => .zero, fun lev le => le_of_eq_of_le ?_ le, fun _ _ => .zero⟩
  cases x <;> simp only [Names] at h <;> simp [raise, h]
theorem goes_step {key : KeyInfo} {y : OutputShares} {M : Mat} {req : List ℕ × Bytes} (hM : ∀ c, x = .accept c → M = A)
    (h : Goes (box G g) (Sim.step key a req y x M) l τ v l₁) (sg : Signer l) : let ts := req.1
    Signer l₁ ∧ Climbs G ⊤ l l₁ ∧ (∀ lev : ℕ → ℕ, (∀ k, Names ts x k → lev k ≤ level G l key.keyNo a.own.1 k) → Hidden A lev v) ∧
    (∀ lev ≤ level G l key.keyNo a.own.1, raise lev ts x ≤ level G l₁ key.keyNo a.own.1) ∧ (t.attempts ≠ 0 → (∀ τ, Names ts x τ → Rv τ) → Within t Rv v) := by
  intro ts
  unfold Sim.step at h
  obtain ⟨τ₁, τ₂, u, l₂, -, go, h⟩ := goes_bind.1 h
  obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
  let f (k : ℕ) (l : List KeyState) := levelAt G l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k)
  have := goes_each (I := Signer) (U := Climbs G ⊤) Climbs.refl Climbs.trans 32 _ (fun k => Did A t Rv ts x (f k) k) ?_ _ _ _ _ sg go
  · obtain ⟨sg', up, did⟩ := this
    have lv (l) (k : Fin 32) : level G l key.keyNo a.own.1 k = f k l := by rw [level_eq, if_neg (by omega)]
    have mono {l l'} (h : Climbs G ⊤ l l') (k) : f k l ≤ f k l' := h _ _ _ (ENat.natCast_lt_top _)
    refine ⟨sg', up, fun lev le => Hidden.sum _ fun k _ => ?_, fun lev le k => ?_, fun ht hR => Within.sum _ fun k _ => ?_⟩
    · obtain ⟨la, lb, u1, -, d⟩ := did k
      exact d.1 _ fun nm => (le k nm).trans ((lv _ k).trans_le (mono u1 k))
    · by_cases e : k < 32
      · obtain ⟨la, lb, u1, u2, d⟩ := did ⟨k, e⟩
        exact ((d.2.1 lev ((le k).trans ((lv _ ⟨k, e⟩).trans_le (mono u1 k)))).trans (mono u2 k)).trans (lv _ ⟨k, e⟩).ge
      · have far (l) : level G l key.keyNo a.own.1 k = 3 := by rw [level_eq, if_pos (by omega)]
        have : lev k ≤ 3 := far _ ▸ le k
        refine le_of_le_of_eq (show raise lev ts x k ≤ 3 from ?_) (far _).symm
        unfold raise
        split <;> first | exact this | (split_ifs <;> omega)
    · obtain ⟨la, lb, -, -, d⟩ := did k
      exact d.2.2 ht (hR k)
  clear go sg
  clear h
  intro k l τ v l' sg go
  have idle (n : ¬ Names ts x k) (go : Goes (box G g) (pure 0) l τ v l') : Signer l' ∧ Climbs G ⊤ l l' ∧ Did A t Rv ts x (f k) k v l l' := by
    obtain ⟨-, rfl, rfl⟩ := goes_pure.1 go
    exact ⟨sg, .refl _, did_idle n⟩
  cases x with
  | other | commit | release | tag => exact idle id go
  | w B img =>
    change Goes _ (if k.val ∈ ts then _ else _) _ _ _ _ at go
    by_cases n : k.val ∈ ts
    swap
    · exact idle n (by rwa [if_neg n] at go)
    rw [if_pos n] at go
    obtain ⟨o, go', rfl⟩ := goes_map.1 go
    clear go; have go := go'
    obtain ⟨up, at', next⟩ := goes_spot (m := 0) sg rfl (by omega) go
    refine ⟨signer_under sg go, up, fun lev le => ?_, fun lev le => ?_, fun ht hR => ?_⟩
    · cases o with
      | none => exact .zero
      | some w => have : f k l = 0 := at' rfl
                  have := le n
                  exact hidden_nonce (by omega) (by omega)
    · have : 0 < f k l' := next (Nat.zero_le _)
      have : f k l ≤ f k l' := up _ _ _ (ENat.natCast_lt_top _)
      simp only [raise, if_pos n]; omega
    · cases o with
      | none => exact .zero
      | some w => exact within_nonce ht (hR n) _
  | testValue c =>
    rcases n : c k with _ | c'
    · exact idle (fun q => q n) (by simpa only [n, Option.elim] using go)
    simp only [n, Option.elim_some] at go
    obtain ⟨o, go', rfl⟩ := goes_map.1 go
    clear go; have go := go'
    obtain ⟨up, at', next⟩ := goes_spot (m := 1) sg rfl (by omega) go
    refine ⟨signer_under sg go, up, fun lev le => ?_, fun lev le => ?_, fun ht hR => ?_⟩
    · cases o with
      | none => exact .zero
      | some w => have : f k l = 1 := at' rfl
                  have := le (by simp [Names, n])
                  exact hidden_noise (by omega) (by omega)
    · have : 1 ≤ f k l → 1 < f k l' := next
      have : f k l ≤ f k l' := up _ _ _ (ENat.natCast_lt_top _)
      simp only [raise]; split_ifs <;> omega
    · cases o with
      | none => exact .zero
      | some w => exact within_noise ht (hR (by simp [Names, n])) (by omega) _
  | accept c =>
    obtain rfl := hM c rfl
    rcases n : c k with _ | c'
    · exact idle (fun q => q n) (by simpa only [n, Option.elim] using go)
    simp only [n, Option.elim_some] at go
    obtain ⟨o, go', rfl⟩ := goes_map.1 go
    clear go; have go := go'
    obtain ⟨up, at', next⟩ := goes_spot (m := 2) sg rfl (by omega) go
    refine ⟨signer_under sg go, up, fun lev le => ?_, fun lev le => ?_, fun ht hR => ?_⟩
    · rcases o with _ | _ | z
      · exact .zero
      · exact .zero
      have : f k l = 2 := at' rfl
      have := le (by simp [Names, n])
      refine (hidden_nonce (fun _ => by rw [imageOf, @both_flat ⟨fun _ => False⟩, add_neg_cancel]) (by omega)).add ?_
      cases List.find? _ (List.range 120) with
      | none => exact .zero
      | some m => exact hidden_noise (fun _ => Pi.single_eq_of_ne (by omega) _) (by omega)
    · have : 2 ≤ f k l → 2 < f k l' := next
      have : f k l ≤ f k l' := up _ _ _ (ENat.natCast_lt_top _)
      simp only [raise]; split_ifs <;> omega
    · rcases o with _ | _ | z
      · exact .zero
      · exact .zero
      have R := hR (by simp [Names, n])
      refine (within_nonce ht R _).add ?_
      rcases e : List.find? _ (List.range 120) with _ | m
      · exact .zero
      · have := List.mem_range.1 (List.mem_of_find?_eq_some e)
        exact within_noise ht R (by omega) _
/-- What these calls do. -/
theorem Goes.pull {m : List (Moved G)} (h : Goes (box G g) (pull a m x) l τ v l₁) (sg : Signer l) (has : a.own.1 < m.length) :
    let t := a.transcript.task; let ts := (a.transcript.past.getD 1 {}).request.1
    Signer l₁ ∧ (∀ k, Rises G k l l₁) ∧ (∀ lev : ℕ → ℕ, (∀ k, Names ts x k → lev k ≤ levels l t a.own.1 k) → Hidden (mat g t) lev v) ∧
    (∀ lev ≤ levels l t a.own.1, raise lev ts x ≤ levels l₁ t a.own.1) ∧ (t.Ok → (∀ τ, Names ts x τ → Rv τ) → Within t Rv v) := by
  intro t ts
  have top (lev : ℕ → ℕ) (le : lev ≤ fun _ => 3) : raise lev ts x ≤ fun _ => 3 := fun k => by
    have : lev k ≤ 3 := le k
    show raise lev ts x k ≤ 3
    unfold raise
    split <;> first | exact this | (split_ifs <;> omega)
  unfold More.pull at h
  rcases e : a.transcript.task with _ | ⟨S, key, K⟩ | _
  case batch =>
    simp only [e, List.getElem?_eq_getElem has] at h
    have : ∃ M τ', (∀ c, x = .accept c → M = g (Ora.a key.rho)) ∧ Goes (box G g) (Sim.step key a (a.transcript.past.getD 1 {}).request m[a.own.1].secret x M) l τ' v l₁ := by
      cases x
      case accept =>
        obtain ⟨_, τ', M, _, -, g₁, g₂⟩ := goes_bind.1 h
        obtain ⟨rfl, q⟩ := g₁.via
        exact ⟨M, τ', fun _ _ => by simpa only [Moulin.Proof.Up.fixed_call, PMF.mem_support_pure_iff] using q, g₂⟩
      all_goals
        simp only [Bool.false_eq_true, if_false, pure_bind] at h
        exact ⟨0, τ, nofun, h⟩
    obtain ⟨M, τ', hM, go⟩ := this
    obtain ⟨h1, h2, h3, h4, h5⟩ := goes_step (t := t) (Rv := Rv) hM go sg
    simp only [t, e] at h5 ⊢
    exact ⟨h1, fun k => h2.rises le_top, h3, h4, fun ok => h5 (by obtain ⟨K, k, w, T3⟩ := K; have := ok.2.2.2.1; show K ≠ 0; omega)⟩
  all_goals
    simp only [e] at h
    obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
    simp only [t, e]
    exact ⟨sg, fun _ => .refl, fun _ _ => .zero, top, fun _ _ => .zero⟩
theorem within_secrets [Bad] {b : PrepRun G} {κ : PrepResult G} (old : b.transcript.task.receivers = ∅) (h : ∀ i o, Within t Rv (κ.out i o)) :
    Within t Rv (w.secrets b κ) := by
  have : w.secrets b κ = secretOf b.transcript.task.holders b.transcript.task.f fun j => (w.peerRun b.transcript j).elim 0 fun a => κ.out j (w.own a) := by
    funext x; simp only [World.secrets, old, ne_eq, not_true, and_false, if_false]
  rw [this, secretOf, through]
  refine Within.sum _ fun i _ => Within.smul ?_ _
  cases w.peerRun b.transcript i with
  | none => exact .zero
  | some a => exact h _ _
theorem nth_far {V : Type} [Zero V] {n k : ℕ} (v : Fin n → V) (h : n ≤ k) : nth v k = 0 := dif_neg (by omega)
/-- What the calls at a first commit do. -/
theorem Goes.opening {b : PrepRun G} {κ : PrepResult G} {k : ℕ} {c : Coins G} {y : Moved G}
    (h : Goes (box G g) (@Sim.opening G (Bad.of D) w b κ k c) l τ y l₁) (sg : Signer l) (ok : b.transcript.task.Ok) : let t := b.transcript.task
    Signer l₁ ∧ Rises G w.committed.length l l₁ ∧ y.k = k ∧ y.crew = t.holders ∧ (y.first = y.total ∧ cut (1301, 1301) y.own = y.own) ∧ (t.receivers ≠ ∅ → y.total = 0) ∧
    ((t.receivers = ∅ → ∀ i o, Within t (fun τ => (κ.revealed τ).isSome) (κ.out i o)) → Within t (fun τ => (κ.revealed τ).isSome) y.total) := by
  intro t
  let _ := Bad.of D
  have nil : cut (1301, 1301) (0 : Vals) = 0 := by funext k; simp [cut]
  have sec := fun (h : t.receivers = ∅ → ∀ i o, Within t (fun τ => (κ.revealed τ).isSome) (κ.out i o)) (e : t.receivers = ∅) =>
    within_secrets (w := w) (b := b) e (h e)
  unfold Sim.opening at h
  dsimp only at h
  split at h
  swap
  · obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
    exact ⟨sg, .refl, rfl, rfl, ⟨rfl, nil⟩, fun _ => rfl, fun _ => .zero⟩
  split at h
  · rename_i ρ e
    obtain ⟨_, _, of, l1, -, g1, h⟩ := goes_bind.1 h
    obtain ⟨_, _, a2, l2, -, g2, h⟩ := goes_bind.1 h
    obtain ⟨_, _, a3, l3, -, g3, h⟩ := goes_bind.1 h
    obtain ⟨_, _, a4, l4, -, g4, h⟩ := goes_bind.1 h
    obtain ⟨_, _, a5, l5, -, g5, h⟩ := goes_bind.1 h
    obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
    obtain ⟨s1, c1⟩ := goes_key (m := ⊤) sg g1
    have s2 := signer_under s1 g2; have s3 := signer_under s2 g3; have s4 := signer_under s3 g4
    have up := Climbs.trans _ _ _ (Climbs.trans _ _ _ (Climbs.trans _ _ _ (Climbs.trans _ _ _ c1 (climbs_other s1 g2 nofun))
      (climbs_other s2 g3 nofun)) (climbs_other s3 g4 nofun)) (climbs_other s4 g5 nofun)
    have old : t.receivers = ∅ := by simp only [t, e]; rfl
    refine ⟨signer_under s4 g5, up.rises le_top, rfl, rfl, ⟨rfl, funext fun n => ?_⟩, fun n => absurd old n,
      fun hw => Within.sub (within_iff.2 fun x n => ?_) (sec hw old)⟩
    · simp only [cut]
      split_ifs with q q'
      · rfl
      · rfl
      · omega
      · rw [nth_far _ (by omega), Int.cast_zero]; rfl
    have r : t.attempts = 0 := by simp only [t, e]; rfl
    cases x <;> simp only [room.eq_def, r, if_true] <;> refine ⟨fun q => ?_, fun q => ?_⟩ <;>
      first | rfl | exact nth_far _ q | exact if_neg (by omega) | simp [ofP, nth_far _ q]
  · rename_i S key K e
    obtain ⟨_, _, u, l1, -, g1, h⟩ := goes_bind.1 h
    obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
    have few : 4 ≤ K.attempts ∧ K.attempts ≤ 32 := by rw [e] at ok; obtain ⟨K, k, w, T3⟩ := K; exact ⟨ok.2.2.2.1, ok.2.2.2.2.1⟩
    obtain ⟨s1, up, -⟩ := goes_each (I := Signer) (U := Climbs G (8 * w.committed.length : ℕ)) Climbs.refl Climbs.trans _ _ (fun _ _ _ _ => True)
      (fun i l τ a l' sg go => by
        obtain ⟨o, go, -⟩ := goes_map.1 go
        exact ⟨signer_under sg go, climbs_block go (Nat.cast_le.2 (Nat.le_add_right _ _)), trivial⟩) _ _ _ _ sg g1
    have old : t.receivers = ∅ := by simp only [t, e]; rfl
    refine ⟨s1, up.rises le_rfl, rfl, rfl, ⟨rfl, nil⟩, fun n => absurd old n, fun hw => Within.sub (within_iff.2 fun x n => ?_) (sec hw old)⟩
    have r : t.attempts ≠ 0 := by simp only [t, e]; show K.attempts ≠ 0; omega
    have tot := within_iff.1 (sec hw old)
    cases x
    case keyMask => simp only [room.eq_def, r, if_false]; exact ⟨fun q => if_neg (by omega), fun _ => by simp [cut]⟩
    case nonce i =>
      have := (tot (.nonce i) n).2
      by_cases q : (κ.revealed i).isSome
      · simp only [room.eq_def, r, q, if_false, if_true] at this ⊢
        exact ⟨fun _ => rfl, fun far => by simp only [ofQ, this far, flat_far _ far, Int.cast_zero, sub_zero]⟩
      · simp only [q]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    all_goals exact ⟨fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨-, rfl, rfl⟩ := goes_pure.1 h
    exact ⟨sg, .refl, rfl, rfl, ⟨rfl, nil⟩, fun _ => rfl, fun _ => .zero⟩
end MoulinHelped.Adaptive.More
