import Refine.OgiveGame.Witness.Draws
import Refine.OgiveGame.Witness.Tests
import Refine.OgiveGame.Witness.Statement
import AllLive.Witness.Zeros
import Common.Hops.Proof.Eval
/-! # A table on which all draws end and each place has a pick -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Function
open Common hiding part fixed
open _root_.Ogive (Hash Key Salt padsOf unless')
open Rime.Live (fine)
open Rime.Live.Sign (mem_unif mem_each)
variable {f : Shape} {Y : Setup f}

def calm (h : Y.Fit) : Y.Tables
  | .inl _ => fine
  | .inr (.inl (.commit ..)) => (0, fun _ => some 0)
  | .inr (.inl (.shift ..)) => some 0
  | .inr (.inl (.stream _ _ _ (.nonce ..))) => (nonce_some h.row).choose
  | .inr (.inl (.stream _ _ _ (.noise ..))) => (noise_some _).choose
  | .inr (.inl (.stream _ _ _ (.accept _))) => 0
  | z => z.law.support_nonempty.some
theorem mem_unless {β : Type} {out : PMF Bool} (o : false ∈ out.support) {p : PMF β} {b : β} (h : b ∈ p.support) : some b ∈ (unless' out p).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨false, o, (PMF.mem_support_map_iff ..).2 ⟨b, h, rfl⟩⟩
theorem calm_drawn (h : Y.Fit) : Drawn (calm h) := by
  rintro (y | x | x)
  · exact mem_unif _
  · cases x with
    | commit => exact (PMF.mem_support_bind_iff ..).2 ⟨0, mem_unif _, (PMF.mem_support_bind_iff ..).2
        ⟨_, mem_each _ _ fun _ => mem_unless (enough h.row).1 (mem_unif _), (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    | shift => exact mem_unless (enough h.row).2 ((PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, mem_unif _, by funext i; rfl⟩)
    | stream _ _ _ u => cases u with
      | nonce => exact (nonce_some h.row).choose_spec.1
      | noise => exact (noise_some _).choose_spec.1
      | accept => exact mem_unif _
      | _ => exact Set.Nonempty.some_mem _
    | _ => exact Set.Nonempty.some_mem _
  · exact Set.Nonempty.some_mem _
theorem least_some {α : Type} (a : α) (l : List α) (F : α → ℤ) : (Rime.least (a :: l) F).isSome := by
  rw [Rime.least, List.foldl_cons]
  generalize Option.elim none a _ = b
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => exact ih _
theorem steers (h : Y.Fit) (g : Group) (mu w) : (@Group.steer g (shake (calm h)) mu w).isSome := by
  have e (y) : @fips (shake (calm h)) y = fine := funext fun i => dif_pos i.2
  simp only [Group.steer, e, Option.isSome_map]
  split
  · rw [AllLive.Row.choose, List.filter_eq_self.2 fun _ _ => decide_eq_true AllLive.Witness.fine_filter, List.finRange_succ]
    exact least_some ..
  · simp only [Rime.choose, Rime.Live.fine_admissible, List.filter_true, List.finRange_succ (n := 7)]
    exact least_some ..
variable {h : Y.Fit} {φ : Fns} {n : ℕ} (R : Reads φ n (calm h)) (ρ : Rho) (t : Vec 6 Fq)
include R
theorem picks {coin d : Bytes} (hc : coin.length = 32 * f.groups) (hd : d.length = 64) (mu w) :
    (@pick φ (Y.group (ρ, 0) t) (shake (calm h)) mu w coin d 0).isSome := by
  obtain ⟨c, rfl⟩ := joined_surj (n := 256) (m := f.groups) (k := 32) rfl hc
  obtain ⟨d, rfl⟩ := bits_surj (n := 512) (b := d) (by omega)
  have e : lateShift φ (Y.group (ρ, 0) t) (joined c) (bits d) 0 = some 0 := R.1 (.shift c d 0) (by decide)
  obtain ⟨p, k⟩ := Option.isSome_iff_exists.1 (steers h (Y.group (ρ, 0) t) mu (w + (Y.group (ρ, 0) t).A.app (modq 0)))
  simp only [pick, e, k, Option.bind_eq_bind, Option.bind_some]
  rfl
theorem pads (pid : Hash) (l : Y.Party) {sd : Bytes} (hs : sd.length = 48) :
    (commitment φ (Y.group (ρ, 0) t) (bits pid) 0 1 (l + 1) sd).2.isSome := by
  obtain ⟨x, rfl⟩ := bits_surj (n := 384) (b := sd) (by omega)
  have e : commitment φ (Y.group (ρ, 0) t) (bits pid) 0 1 (l + 1) (bits x) = _ := R.1 (.commit pid 0 1 l x) (by decide) (by decide)
  rw [e, Option.isSome_map]; simp only [calm, padsOf, Option.isSome_some, implies_true, if_true]
omit R in
theorem link_eq (h : Y.Fit) {s : Signer} {i : Y.Party} (hs : s.g.τ = Y.τ ∧ s.i = i + 1) (l : Y.Party) (pid : Hash) :
    ∃ key, s.link φ (l + 1) (bits pid) = link key pid {i, l} := by
  obtain ⟨key, e⟩ := bits_surj (n := 256) (b := φ.F (s.key (l + 1)) POOL 0 (bits pid) 32) (by rw [F_len _ _ _ _ _ (by decide)])
  exact ⟨key, by rw [Signer.link, link, hs.1, hs.2, e, setOf_pair h.small]; rfl⟩
theorem draws (key pid) (G : Finset Y.Party) (toss : Hash) : ∃ d, draw φ (Y.group (ρ, 0) t) (link key pid G) (bits toss) 0 = some d ∧ (f ≠ .three → d.1.coins = 0) := by
  have a := congrArg Option.isSome (R.1 (.stream key pid G (.nonce toss 0)) (by decide) 0)
  rw [Option.isSome_map, Option.isSome_map] at a
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (a.trans (nonce_some h.row).choose_spec.2)
  have hx : nonce φ (Y.group (ρ, 0) t).τ.row (Y.group (ρ, 0) t).A (link key pid G) (bits toss) 0 = some x := hx
  unfold draw
  simp only [hx, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i z
    have z : f = .three := formOf_three.1 z
    have b := R.1 (.stream key pid G (.noise toss 0)) z (by decide)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (noise_some (model Y.ρ)).choose_spec.2
    rw [show calm h (.inr (.inl (.stream key pid G (.noise toss 0)))) = some v from hv] at b
    generalize noise φ _ _ _ = o at b
    cases b
    exact ⟨_, rfl, fun k => absurd z k⟩
  · exact ⟨_, rfl, fun _ => R.1 (.stream key pid G (.accept 0)) (by decide)⟩
theorem to_list {s : Signer} {a : Pool} {S : Ogive.Seats f Y.Γ} {p : Fin f.places} {pid toss : Hash} (names : List Bytes)
    (hS : _root_.Ogive.Seated f S) (hs : s.g = Y.group (ρ, 0) t ∧ s.i = S p + 1)
    (ha : a.pid = bits pid ∧ a.toss = bits toss ∧ a.set = seats S ∧ a.places = Y.τ.places (seats S) ∧ a.p = p ∧ a.next = 0 ∧ 1 ≤ a.J ∧ a.link = none)
    (hl : a.links ≠ [] ∧ ∀ G ∈ a.links, ∃ key, ∃ E : Finset Y.Party, G = link key pid E) {k : ℕ} (hk : f.Slots k) :
    ∃ x₁ b₂ b₃ r₀ r₁ r₃ K₁ K₂ K₃ a' d1 mu y, Keeper.commit φ ⟨s, [a], [], [], [], names⟩ (head a) = (K₁, .ok r₀) ∧
      K₁.open φ (head a ++ x₁) = (K₂, .ok r₁) ∧ K₂.take φ b₂ = (K₃, .ok ()) ∧
      @Keeper.list φ K₃ (shake (calm h)) b₃ Y.did Y.gid (S p + 1) (seats S) [] [] = (⟨s, [a'], [], [],
        [⟨nameOf d1, a'.id, d1, mu, k, [y], .listed, [], d1, 0, .new d1, .new⟩], names⟩, .ok r₃) ∧
      d1.length = 64 ∧ a'.p = a.p ∧ a'.counter = a.counter ∧ a'.kits = a.kits ∧ a'.shares = a.shares ∧ a'.links = a.links ∧ a'.places = a.places ∧
      (f ≠ .three → a'.link.isSome ∧ (y.drawn[0]!).coins = 0) := by
  obtain ⟨pd, ts, se, pl, pp, nx, hJ, hn⟩ := ha
  rw [places_seats h hS] at pl
  have lp : a.pid.length = 64 := by simp [pd]
  have ln : a.places.length = f.places := by simp [pl]
  have ls : (seed φ s a.pid).length = 48 := F_len _ _ _ _ _ (by decide)
  have dr (G) (k : G ∈ a.links) : ∃ d, draw φ s.g G a.toss 0 = some d ∧ (f ≠ .three → d.1.coins = 0) := by
    obtain ⟨key, E, rfl⟩ := hl.2 G k
    rw [hs.1, ts]; exact draws R ρ t key pid E toss
  obtain ⟨y, r₀, ey, e₀⟩ := commit_ok φ (s := s) (n := names) lp nx hJ (fun G k => by obtain ⟨d, e, -⟩ := dr G k; rw [e]; rfl)
    (by rw [hs.1, hs.2, pd]; exact pads R ρ t pid _ (pd ▸ ls))
  let sd (l : ℕ) := if l = a.p then seed φ s a.pid else zeros 48
  have lsd (l) : (sd l).length = 48 := by simp only [sd]; split; exacts [ls, by simp [zeros]]
  let cm (l : ℕ) := (commitment φ s.g a.pid 0 1 a.places[l]! (sd l)).1
  have lcm (l) : (cm l).length = 64 := by simp [cm, commitment, Mldsa.read]
  have len {m} {F : ℕ → Bytes} (k : ∀ l, (F l).length = m) : (upTo a.places.length F).flatten.length = m * a.places.length := by
    simp [upTo, List.length_flatten, Function.comp_def, k, Nat.mul_comm]
  obtain ⟨x₁, lk', tk, v, ct, r₁, hlk, e₁⟩ := open_ok φ (s := s) (n := names) (a := { a with next := 1 }) lp hn (seed φ s a.pid)
    (commitment φ s.g a.pid 0 1 s.i (seed φ s a.pid)).1 (y.map (·.1)) (len lcm) (by
      rw [part_upTo (fun l _ => lcm l) (by rw [ln, pp]; exact p.2)]
      simp only [cm, sd, if_true, pl, pp, places_get, hs.2])
  obtain ⟨w, e₂⟩ := take_ok φ (s := s) (n := names) (a := { a with next := 1, link := lk', taken := tk }) lp (seed φ s a.pid)
    (commitment φ s.g a.pid 0 1 s.i (seed φ s a.pid)).1 (y.map (·.1)) _ v ct (len lsd) fun l k => by
      dsimp only at k ⊢
      rw [part_upTo (fun l _ => lsd l) k, part_upTo (fun l _ => lcm l) k]
      refine ⟨rfl, ?_⟩
      rw [hs.1, pd, pl, places_get S ⟨l, ln ▸ k⟩]; exact pads R ρ t pid _ (lsd l)
  obtain ⟨A, sub, card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.image S) (n := Y.T) (by
    rw [Finset.card_image_of_injective _ (seated_injective hS), Finset.card_univ, Fintype.card_fin]
    have := h.1.2
    clear * - this
    rcases f with _ | _ | _ <;> simp [Setup.τ, formOf, _root_.Ogive.Form.places] at this ⊢ <;> omega)
  have three : s.g.τ.form = .three ↔ f = .three := hs.1 ▸ formOf_three
  letI := shake (calm h)
  obtain ⟨b₃, mu, d1, r₃, ld, e₃⟩ := list_ok φ (s := s) (n := names) (a := { a with next := 1, link := lk', taken := tk }) lp ct w
    (y.map (·.1)) (A := setOf A) (k := k) (se ▸ seats_lt h S) (setOf_le h.small _) (fun i m => by
      obtain ⟨j, hj, rfl⟩ := (has_setOf' h.small A i).1 m
      exact se ▸ (has_setOf h.small _ j).2 (sub hj)) (by rw [size_setOf h.small, card, hs.1]; rfl) (hs.1 ▸ (slots_iff k).1 hk)
    (or_iff_not_imp_left.2 hlk)
  rw [← se, show Y.did = s.g.did from hs.1 ▸ rfl, show Y.gid = s.g.gid from hs.1 ▸ rfl, ← hs.2]
  refine ⟨x₁, _, b₃, r₀, r₁, r₃, _, _, _, _, d1, mu, _, e₀, e₁, e₂, e₃, ld, rfl, rfl, rfl, rfl, rfl, rfl, fun z => ⟨hlk (mt three.1 z), ?_⟩⟩
  obtain ⟨G, l, e⟩ := List.exists_cons_of_ne_nil hl.1
  obtain ⟨d, ed, c⟩ := dr G (by simp [e])
  simp only [e, List.mapM_cons, ed, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff] at ey
  obtain ⟨_, -, ⟨⟩⟩ := ey
  exact c z
omit R
attribute [local irreducible] w1Encode Common.sampleInBall fine take useHint PK.encode in
theorem wins_calm (G : Goal) (k : PK) (T : 2 ≤ Y.T) : Wins G (calm h) k [] ([], ⟨take 48 fine, 0, fun _ => false⟩) := by
  refine ⟨?_, ?_⟩
  · have e (y) : Hop.eval (calm h) (_root_.Ogive.fips y) = fine := rfl
    rw [Hop.fixed_eval _ (by unfold accepts verify recompute digest _root_.Ogive.fips; exact fun _ _ _ _ => trivial)]
    simp only [accepts, verify, recompute, digest, Hop.eval_bind, Hop.eval_pure, e]
    simp [Common.size, centred, weight]
  · cases G
    · simp only [Goal.New, List.not_mem_nil, false_and, exists_false, or_false, Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton]
      omega
    · simp [Goal.New]
end Refine.Ogive.Play.Lives
