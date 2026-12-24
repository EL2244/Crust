import Rime.Estimates.Proof.KeyGeneration.CountTac
import Rime.Estimates.Repair.Proof.MovePlan
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Count
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Cost CostO cost_call cost_pure cost_run costO_lift costO_bind costO_map costO_pure costO_failure costO_ite costO_elim costO_mk costO_forM costO_mapM costO_discard)
variable {G : Setting} {T : Signer G} [M : Caps] {α β ι : Type}

theorem cost_H' (x : Point G) : CostO (H (T := T) x) 1 := costO_lift (cost_call _)
theorem cost_expand' (x : Key) : CostO (expandA (T := T) x) 1 := costO_lift (cost_call _)
theorem cost_test' (p : Prop) : CostO (test (T := T) p) 0 := by unfold test; split_ifs <;> trivial
theorem len_seats' : (parties G).length ≤ G.n := by simp [parties]
theorem cost_all' {l : List ι} {f : ι → Y T Unit} {k n : ℕ} (hl : l.length ≤ k) (h : ∀ i, CostO (f i) n) :
    CostO (all l f) (k * n) := costO_forM hl h
theorem cost_check' (p : Description G) (r : RecoveryData G) : CostO (check (T := T) p r) (G.n + 4) := by
  unfold check; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H' _ | exact cost_expand' _ | exact cost_test' _ | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | apply costO_bind | apply costO_map | apply costO_ite | apply costO_elim | apply cost_all'
      | exact len_seats'
    | intro _ | dsimp only | split
  omega
theorem cost_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) :
    CostO (stream (T := T) gid q key j ct) 2 := by
  unfold stream
  apply CostO.le
  · apply costO_bind (cost_H' _)
    intro _
    exact cost_H' _
  · norm_num
theorem cost_value (z : Root G) : CostO (z.value (T := T)) 1 := by cases z <;> exact cost_H' _
theorem cost_gid (w : Abroad G) : CostO (w.gid (T := T)) 2 := by
  cases w with
  | foreign z V pub =>
    show CostO (z.value >>= fun a => H (.group a V pub)) 2
    apply CostO.le
    · apply costO_bind (cost_value _)
      intro _
      exact cost_H' _
    · norm_num
  | corrupt gid => exact (costO_pure _).le (Nat.zero_le _)
theorem cost_bare (k : Key) (x : Bare) : CostO (x.answer (T := T) k) 1 := by cases x <;> exact cost_H' _

def Light : Still.Call T → Bool | .name _ | .start _ | .away .. => true | _ => false
def Loads : Still.Call T → Bool | .step .. | .recover .. | .request .. => true | _ => false
structure Marks (c : Still.Call T ⊕ Spot G → Bool) (e τ a b d s : ℕ) : Prop where
  side : ∀ z, (c (.inr z)).toNat ≤ e
  hash : ∀ x : Point G, (c (.inl (.ora (.h x)))).toNat ≤ e
  check : ∀ hm p r, Law.Calls c (text hm (check (T := T) p r)) (τ * (G.n + 4))
  stream : ∀ hm gid q key j ct, Law.Calls c (text hm (stream (T := T) gid q key j ct)) (τ * 2)
  gid : ∀ hm (w : Abroad G), Law.Calls c (text hm (w.gid (T := T))) (τ * 2)
  bare : ∀ hm k (x : Bare), Law.Calls c (text hm (x.answer (T := T) k)) (τ * 1)
  light : ∀ x : Still.Call T, Light x → (c (.inl x)).toNat ≤ a
  loads : ∀ x : Still.Call T, Loads x → (c (.inl x)).toNat ≤ b
  adopt : ∀ r q l, (c (.inl (.adopt r q l))).toNat ≤ d
  spare : ∀ n o q, (c (.inl (.spare n o q))).toNat ≤ s
section
variable {c : Still.Call T ⊕ Spot G → Bool} {e τ a b d s' : ℕ} (m : Marks c e τ a b d s') (lv : ℕ) (s : Over G)
include m
theorem calls_side (z : Spot G) : Law.Calls c (side z : Mid T z.Ans) e := calls_call _ (m.side z)
theorem calls_hash (x : Point G) : Law.Calls c (hash x : Mid T x.Ans) e := calls_call _ (m.hash x)
theorem calls_pairOf (k : ℕ) (gid : Dig) (q : Party G) : Law.Calls c (pairOf (T := T) k gid q) e :=
  Law.calls_map.2 (calls_side m _)
theorem calls_checked (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G)) {K : ℕ}
    (hf : ∀ gid s', Law.Calls c (f gid s') K) : Law.Calls c (checked lv s r no f) (τ * (G.n + 4) + K) := by
  unfold checked
  refine calls_add ?_ fun o => ?_
  · cases s.params with
    | none => exact calls_pure _
    | some p => exact m.check _ p r
  · split
    · split
      · exact calls_pure _
      · exact hf _ _
    · exact calls_pure _
theorem calls_shut (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) : Law.Calls c (shut (T := T) lv s k gid j secret) (e + e) :=
  calls_add (calls_side m _) fun _ => calls_add (n := e) (m := 0) (calls_side m _) fun _ => calls_pure _
theorem calls_unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Law.Calls c (unshut (T := T) lv s k gid j b tail) (e + e) := by
  unfold unshut
  split
  · exact calls_pure _
  · exact calls_add (calls_side m _) fun _ => calls_ite (calls_pure _) (Law.calls_map.2 (calls_side m _))
theorem calls_cover (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : Law.Calls c (cover' (T := T) lv s k gid q n) (e + e + s') := by
  unfold cover'
  split
  · dsimp only
    split
    · exact calls_le (n := s') (m := e + 0) (Law.calls_map.2 (calls_call _ (m.spare ..)))
        (fun _ => calls_add (calls_side m _) fun _ => calls_pure _) (by omega)
    · exact calls_le (n := 0) (m := e + 0) (calls_pure _) (fun _ => calls_add (calls_side m _) fun _ => calls_pure _) (by omega)
  · dsimp only
    exact calls_le (n := s') (m := e + e + 0) (calls_call _ (m.spare ..)) (fun _ => calls_add (calls_shut m lv s ..) fun _ =>
      calls_pure _) (by omega)
theorem calls_labour (hm : Home G) (gid : Dig) (x : Work G) : Law.Calls c (labour (T := T) lv s hm gid x) (e + e) := by
  cases x
  · exact Law.calls_mono (Law.calls_map.2 (calls_side m _)) (by omega)
  · exact Law.calls_map.2 (calls_shut m lv s ..)
  · exact Law.calls_map.2 (calls_unshut m lv s ..)
theorem calls_streamOf (o : Sent G) (j : Party G) : Law.Calls c (streamOf (T := T) lv o j) (e + e + e) := by
  unfold streamOf
  split
  · exact Law.calls_mono (calls_side m _) (by omega)
  · dsimp only
    split
    · exact calls_le (n := e) (m := e) (calls_side m _) (fun _ => calls_hash m _) (by omega)
    · exact calls_le (n := e) (m := e + e) (calls_side m _) (fun _ => calls_add (calls_hash m _) fun _ => calls_hash m _) (by omega)
theorem calls_plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Law.Calls c (plain (T := T) key gid j q ct) (τ * 2) :=
  Law.calls_map.2 (m.stream ..)
theorem calls_give (n : ℕ) (hm : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (g k : ℕ) :
    Law.Calls c (give (T := T) lv s n hm gid i q ek g k) (e + (e + e + e + τ * 2 + s')) := by
  unfold give
  split
  · refine calls_add (calls_side m _) fun _ => ?_
    dsimp only
    split
    · refine calls_le (n := e) (m := s' + 0) (calls_side m _) (fun _ => ?_) (by omega)
      split
      · exact calls_add (Law.calls_map.2 (calls_call _ (m.spare ..))) fun _ => calls_pure _
      · exact calls_add (n := s') (calls_pure _) fun _ => calls_pure _
    · refine calls_le (n := s') (m := e + e + e + τ * 2 + 0) (calls_call _ (m.spare ..)) (fun _ => ?_) (by omega)
      split
      · exact calls_add (Law.calls_mono (calls_streamOf m lv _ _) (by omega)) fun _ => calls_pure _
      · exact calls_add (Law.calls_mono (calls_plain m ..) (by omega)) fun _ => calls_pure _
  · exact calls_pure _
theorem calls_offers (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Law.Calls c (offers (T := T) lv s k gid q dk b) (e + e + e + τ * 2) := by
  unfold offers
  dsimp only
  split
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (calls_side m _) (by omega)))
      (Law.calls_map.2 (Law.calls_mono (calls_streamOf m lv _ _) (by omega)))
  · exact Law.calls_map.2 (Law.calls_mono (calls_plain m ..) (by omega))
end
theorem calls_mapM' {Q : Type} {R : Q → Type} {c : Q → Bool} {l : List ι} {f : ι → Prog Q R α} {n : ℕ}
    (h : ∀ i ∈ l, Law.Calls c (f i) n) : Law.Calls c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Law.calls_mono (calls_add (h i (by simp)) fun _ => calls_add (m := 0) (ih fun j hj => h j (by simp [hj])) fun _ =>
      calls_pure _) (by simp [Nat.succ_mul]; omega)
theorem calls_elim' {Q : Type} {R : Q → Type} {c : Q → Bool} {o : Option ι} {p : Prog Q R α} {f : ι → Prog Q R α} {n : ℕ}
    (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) n) : Law.Calls c (o.elim p f) n := by
  cases o
  exacts [h, h' _]
abbrev bound (G : Setting) (e τ a b d s : ℕ) : ℕ := e * (3 * G.n + 4) + τ * (3 * G.n + 4) + max (max a b) (d + s)
section
variable {c : Still.Call T ⊕ Spot G → Bool} {e τ a b d s' : ℕ} (m : Marks c e τ a b d s') (lv : ℕ) (s : Over G)
include m
theorem act_calls (x : Call T) (hx : x.isOra = false) : Law.Calls c (act lv x s) (bound G e τ a b d s') := by
  have la : a ≤ max (max a b) (d + s') := le_trans (le_max_left a b) (le_max_left _ _)
  have lb : b ≤ max (max a b) (d + s') := le_trans (le_max_right a b) (le_max_left _ _)
  have lds : d + s' ≤ max (max a b) (d + s') := le_max_right _ _
  unfold bound
  cases x
  case ora z => cases hx
  case name p =>
    dsimp only [act]
    split
    · exact Law.calls_mono (Law.calls_map.2 (calls_call _ (m.light (.name p) rfl))) (by omega)
    · exact calls_pure _
  case start i => exact Law.calls_mono (Law.calls_map.2 (calls_call _ (m.light (.start i) rfl))) (by omega)
  case step k r => exact Law.calls_mono (Law.calls_map.2 (calls_call _ (m.loads (.step k r) rfl))) (by omega)
  case recover i r =>
    dsimp only [act]
    split
    · exact Law.calls_mono (calls_checked m lv s r _ _ fun _ _ => Law.calls_map.2 (calls_call _ (m.loads (.recover ..) rfl)))
        (by ring_nf; omega)
    · exact calls_pure _
  case request n k y =>
    exact Law.calls_map.2 (calls_elim' (calls_pure _) fun _ =>
      Law.calls_mono (calls_call _ (m.loads (.request ..) rfl)) (by omega))
  case away i y => exact Law.calls_mono (Law.calls_map.2 (calls_call _ (m.light (.away i y) rfl))) (by omega)
  case publish k r q =>
    dsimp only [act]
    split
    · exact Law.calls_mono (calls_checked m lv s r _ _ (K := e) fun _ _ => calls_elim' (calls_pure _) fun _ =>
        Law.calls_map.2 (calls_pairOf m ..)) (by ring_nf; omega)
    · exact calls_pure _
  case give n q ek =>
    dsimp only [act]
    split
    · split
      · split
        · exact Law.calls_mono (calls_give m lv _ ..) (by ring_nf; omega)
        · exact calls_pure _
      · exact Law.calls_mono (calls_give m lv _ ..) (by ring_nf; omega)
    · exact calls_pure _
  case take k r q l' =>
    dsimp only [act]
    split
    · refine Law.calls_mono (calls_checked m lv s r _ _
        (K := e + (G.n * (e + e + e + τ * 2) + (d + (e + e + s')))) fun gid s'' => ?_) (by ring_nf; omega)
      split
      · rename_i cc heq
        have hl : l'.length ≤ G.n := by
          split at heq
          · exact ‹_ ∧ _›.1
          · cases heq
        refine calls_add (calls_pairOf m ..) fun _ => calls_add (Law.calls_mono (calls_mapM' fun b _ => calls_offers m lv _ ..)
          (Nat.mul_le_mul ((List.length_filter_le _ _).trans hl) le_rfl)) fun _ => calls_add (calls_call _ (m.adopt ..))
            fun _ => calls_ite (Law.calls_map.2 (calls_cover m lv ..)) (calls_pure _)
      · exact calls_pure _
    · exact calls_pure _
  case reload k r q b =>
    dsimp only [act]
    split
    · refine Law.calls_mono (calls_checked m lv s r _ _ (K := e + e + d) fun gid s'' => ?_) (by ring_nf; omega)
      refine calls_ite (calls_pure _) (calls_ite (Law.calls_mono (calls_elim' (calls_pure _) fun _ =>
        Law.calls_map.2 (calls_call _ (m.adopt ..))) (by omega)) ?_)
      exact calls_add (calls_unshut m lv ..) fun _ => calls_elim' (calls_pure _) fun _ =>
        Law.calls_map.2 (calls_call _ (m.adopt ..))
    · exact calls_pure _
  case other hm w wk =>
    dsimp only [act]
    refine calls_ite ?_ (calls_pure _)
    refine Law.calls_mono (calls_add (m.gid hm w) fun _ => calls_ite (calls_pure _) (calls_labour m lv _ hm _ wk)) ?_
    ring_nf; omega
  case bare k y =>
    exact Law.calls_map.2 (Law.calls_mono (calls_ite (m.bare _ 0 y) (calls_pure _)) (by ring_nf; omega))
theorem refused_calls (x : Call T) (hx : x.isOra = false) : Law.Calls c (refused (T := T) x) 0 := by
  cases x <;> first | exact calls_pure _ | cases hx
theorem host_calls (x : Call T) (hx : x.isOra = false) : Law.Calls c ((moves lv T).host x s) (bound G e τ a b d s') := by
  show Law.Calls c (if s.lost then _ else _) _
  exact calls_ite (Law.calls_map.2 (Law.calls_mono (refused_calls m x hx) (Nat.zero_le _))) (act_calls m lv s x hx)
end
theorem steps_of {c : Still.Call T ⊕ Spot G → Bool} {e τ a b d s w : ℕ} (m : Marks c e τ a b d s) (lv : ℕ)
    (hw : bound G e τ a b d s ≤ w) : (moves lv T).Steps Call.isOra c (fun _ => True) w :=
  ⟨fun _ => trivial, fun x s hx _ => spends_of (Law.calls_mono (host_calls m lv s x (by simpa using hx)) hw) (leaves_true _),
    fun _ _ _ => calls_pure _⟩

theorem calls_false {Q : Type} {R : Q → Type} (p : Prog Q R β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret _ => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨le_rfl, fun r => ih r⟩
theorem text_none {c : Still.Call T ⊕ Spot G → Bool} (ho : ∀ z, c (.inl (.ora z)) = false) (hs : ∀ z, c (.inr z) = false)
    (hm : Home G) (p : Y T α) (n : ℕ) : Law.Calls c (text hm p) n := by
  refine Law.calls_mono (calls_via (c := fun _ => false) (k := 0) (calls_false _) fun z => ?_) (by simp)
  unfold route
  split <;> first | exact calls_call _ (by rw [hs]; exact Nat.zero_le _) | exact calls_call _ (by rw [ho]; exact Nat.zero_le _)
theorem marks_none {c : Still.Call T ⊕ Spot G → Bool} {a b d s : ℕ} (ho : ∀ z, c (.inl (.ora z)) = false)
    (hs : ∀ z, c (.inr z) = false) (hl : ∀ x, Light x → (c (.inl x)).toNat ≤ a) (hb : ∀ x, Loads x → (c (.inl x)).toNat ≤ b)
    (hd : ∀ r q l, (c (.inl (.adopt r q l))).toNat ≤ d) (hp : ∀ n o q, (c (.inl (.spare n o q))).toNat ≤ s) :
    Marks (T := T) c 0 0 a b d s :=
  ⟨fun z => by simp [hs], fun x => by simp [ho], fun _ _ _ => text_none ho hs .., fun _ _ _ _ _ _ => text_none ho hs ..,
    fun _ _ => text_none ho hs .., fun _ _ _ => text_none ho hs .., hl, hb, hd, hp⟩
theorem text_all (hm : Home G) {p : Y T α} {n : ℕ} (hp : CostO p n) : Law.Calls (fun _ => true) (text hm p) (1 * n) :=
  calls_via hp fun z => by
    unfold route
    split <;> exact calls_one _
theorem marks_all : Marks (T := T) (fun _ => true) 1 1 1 1 1 1 :=
  ⟨fun _ => Bool.toNat_le _, fun _ => Bool.toNat_le _, fun _ _ _ => text_all _ (cost_check' ..),
    fun _ _ _ _ _ _ => text_all _ (cost_stream ..), fun _ _ => text_all _ (cost_gid _), fun _ _ _ => text_all _ (cost_bare ..),
    fun _ _ => Bool.toNat_le _, fun _ _ => Bool.toNat_le _, fun _ _ _ => Bool.toNat_le _, fun _ _ _ => Bool.toNat_le _⟩
theorem marks_msgs : Marks (T := T) (onBelow (!Still.Call.isOra ·)) 0 0 1 1 1 1 :=
  marks_none (fun _ => rfl) (fun _ => rfl) (fun _ _ => Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) (fun _ _ _ => Bool.toNat_le _)
    fun _ _ _ => Bool.toNat_le _
theorem marks_heavy : Marks (T := T) (onBelow Heavy) 0 0 0 1 1 0 :=
  marks_none (fun _ => rfl) (fun _ => rfl) (fun x hx => by cases x <;> simp_all [Light, Heavy]) (fun _ _ => Bool.toNat_le _)
    (fun _ _ _ => Bool.toNat_le _) fun _ _ _ => le_rfl
end Rime.Estimates.Repair.Moves.Count

namespace Rime.Estimates.Repair.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Count Count
variable [M : Caps]
theorem counts : Counts := by
  intro G T lv
  dsimp only
  refine ⟨⟨fun (s : Over G) x h => ?_, fun t x k h => ?_⟩, steps_of marks_all lv (by simp only [bound]; omega),
    steps_of marks_msgs lv (by simp only [bound]; omega), steps_of marks_heavy lv (by simp only [bound]; omega),
    fun _ => calls_pure _, fun _ _ => calls_pure _⟩
  · cases x <;> (try cases h)
    show (if s.lost then _ else _) = _
    cases s.lost <;> rfl
  · cases x <;> (try cases h)
    exact weigh_below rfl le_rfl
end Rime.Estimates.Repair.Moves
