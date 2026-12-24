import MoulinMajority.Strong.Proof.WrapHost
import MoulinMajority.Proof.Simulation.Box
import MoulinMajority.Proof.Reduction.OneMid
import Moulin.Proof.Chain.OneKey
/-! # The strong win as one of two wins of the first game -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (omega0 lookup_put fixed_play lazy_le_cover avg_le_maps)
open Shared.Gauss.Core (support_fixed)
open Common.Hop (leaves_map leaves_bind)
attribute [local irreducible] pickOffset least Moulin.Proof.moved first weigh
variable (C : Caps)

/-- A step of key generation changes the runs alone, and the caller sees the coins of the seed. -/
def Seen (x : IdealSigner.Step) (k : KeyState) (y : x.Value × KeyState) : Prop := y.2 = { k with runs := y.2.runs } ∧
  ∀ X κ c key, learnAt X ⟨c, omega0 k, key⟩ (.under κ x) (some y.1) = ⟨c, omega0 y.2, key⟩
theorem seen_mask {j sid k D} (h : List.lookup j k.runs = none) :
    Seen (.mask j sid) k (D, { k with runs := k.runs ++ [(j, ⟨sid, D, none, none⟩)] }) := by
  refine ⟨rfl, fun X κ c key => congrArg (Held.mk c · key) ?_⟩
  simp only [omega0, List.lookup_append]
  rcases e : List.lookup 0 k.runs with _ | x
  · rcases j with _ | j <;> rfl
  · rfl
theorem seen_seed {j k x ω} (h : List.lookup j k.runs = some x) : Seen (.seed j) k (ω, k.put j { x with ω := ω }) := by
  refine ⟨rfl, fun X κ c key => ?_⟩
  show (if j = 0 then _ else _) = _
  simp only [omega0, KeyState.put, lookup_put]
  split_ifs with a b b
  · subst a; simp [h]
  · exact (b a.symm).elim
  · exact (a b.symm).elim
  · rfl
theorem seen_sums {j k x Xi} (h : List.lookup j k.runs = some x) : Seen (.sums j) k (Xi, k.put j { x with Xi := Xi }) := by
  refine ⟨rfl, fun X κ c key => congrArg (Held.mk c · key) ?_⟩
  simp only [omega0, KeyState.put, lookup_put]
  split_ifs with a
  · subst a; simp [h]
  · rfl
theorem step_seen {x} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (k) : Leaves (fun r => ∀ y ∈ r, Seen x k y) (IdealSigner.step C x k) := by
  cases x with
  | publish => exact (h rfl).elim
  | use u => exact (h' u rfl).elim
  | mask j sid => simp only [IdealSigner.step]; split_ifs with c; exacts [fun _ => by rintro _ ⟨⟩; exact seen_mask c.1, nofun]
  | seed j => simp only [IdealSigner.step]; split; exacts [leaves_map _ fun _ => by rintro _ ⟨⟩; exact seen_seed ‹_›, nofun]
  | sums j => simp only [IdealSigner.step]; split; exacts [leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ => leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ => fun _ e => Option.some.inj e ▸ seen_sums ‹_›, nofun]
theorem free_seen {Q : Type} {R : Q → Type} (ω x k) : Leaves (fun r => ∀ y ∈ r, Seen x k y) (keygenFree C ω x k : Prog Q R _) := by
  cases x with
  | publish => exact nofun
  | use u => exact nofun
  | mask j sid => simp only [keygenFree]; split_ifs with c; exacts [leaves_map _ fun _ => by rintro _ ⟨⟩; exact seen_mask c.1, nofun]
  | seed j =>
    simp only [keygenFree]; split
    · exact leaves_map _ fun _ => by rintro _ ⟨⟩; exact seen_seed ‹_›
    · exact nofun
  | sums j => simp only [keygenFree]; split; exacts [fun _ => by rintro _ ⟨⟩; exact seen_sums ‹_›, nofun]
theorem note_other {x : IdealSigner.Step} (h' : ∀ u, x ≠ .use u) (H H' w κ r) : noteAt H H' w (.under κ x) r = w.2 := by
  cases x <;> first | rfl | exact (h' _ rfl).elim
theorem learn_none (X w κ x) : learnAt X w (.under κ x) none = w := by cases x <;> rfl
theorem note_none (H H' w κ x) : noteAt H H' w (.under κ x) none = w.2 := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> rfl
theorem shown_none (l κ x) : shown l (.under κ x) none = [] := by rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> rfl

/-! ## The book and the list of releases -/
def pickedOn : Box.Stage → Option Bytes | .opened mu _ (some _) => some mu | .gated mu _ (some _) .. => some mu | _ => none
structure Tally (t : Attempts) (B : Book) (rel : List (ℕ × Bytes)) : Prop where
  same : B.released.map (fun x => (0, x.take 64)) = rel
  opened : ∀ a τ mu, t.get a.1 a.2 = some τ → pickedOn τ.stage = some mu → ∃ x ∈ B.opened a, x.take 64 = mu
  cap : t.mus.length ≤ C.opens
  count : ∃ S D : Finset (ℕ × Fin 4), D ⊆ S ∧ S.card ≤ t.mus.length ∧ rel.length ≤ D.card ∧
    (∀ a ∈ D, ∃ τ ∈ t.get a.1 a.2, τ.stage = .done) ∧ ∀ a τ, t.get a.1 a.2 = some τ → τ.stage ≠ .made → a ∈ S
variable {C}
theorem get_put {t : Attempts} {no i τ τ₀} (h : t.get no i = some τ₀) (a : ℕ × Fin 4) (mus) :
    ({ t.put no i τ with mus := mus } : Attempts).get a.1 a.2 = if a = (no, i) then some τ else t.get a.1 a.2 := by
  refine (tries_get_put t no a.1 i a.2 τ).trans ?_
  rw [h]
  simp only [Prod.ext_iff, Option.map_some]
theorem Tally.moved {t : Attempts} {B B' rel rel' no i τ τ' mus} (T : Tally C t B rel) (h : t.get no i = some τ) (nd : τ.stage ≠ .done)
    (same : B'.released.map (fun x => (0, x.take 64)) = rel') (off : ∀ a ≠ (no, i), B'.opened a = B.opened a)
    (hon : ∀ mu, pickedOn τ'.stage = some mu → ∃ x ∈ B'.opened (no, i), x.take 64 = mu) (cap : mus.length ≤ C.opens)
    (grow : t.mus.length + (if τ.stage = .made then 1 else 0) ≤ mus.length)
    (rl : rel'.length ≤ rel.length + if τ.stage ≠ .made ∧ τ'.stage = .done then 1 else 0) :
    Tally C { t.put no i τ' with mus := mus } B' rel' := by
  obtain ⟨S, D, sub, cs, cd, dn, st⟩ := T.count
  have nD : (no, i) ∉ D := fun m => by obtain ⟨x, hx, e⟩ := dn _ m; rw [Option.mem_def, h] at hx; cases hx; exact nd e
  refine ⟨same, fun a x mu hx e => ?_, cap, insert (no, i) S, if τ.stage ≠ .made ∧ τ'.stage = .done then insert (no, i) D else D, ?_, ?_, ?_,
    fun a ha => ?_, fun a x hx e => ?_⟩
  · rw [get_put h] at hx
    split_ifs at hx with c
    · cases hx; exact c ▸ hon mu e
    · rw [off a c]; exact T.opened a x mu hx e
  · split_ifs; exacts [Finset.insert_subset_insert _ sub, sub.trans (Finset.subset_insert ..)]
  · by_cases c : τ.stage = .made
    · rw [if_pos c] at grow; exact (Finset.card_insert_le ..).trans (by dsimp only; omega)
    · rw [Finset.insert_eq_of_mem (st _ τ h c)]; dsimp only; omega
  · split_ifs at rl ⊢
    · rw [Finset.card_insert_of_notMem nD]; omega
    · omega
  · rw [get_put h]
    by_cases c : a = (no, i)
    · subst c; split_ifs at ha with d
      · exact ⟨τ', by simp, d.2⟩
      · exact (nD ha).elim
    · rw [if_neg c]; split_ifs at ha
      exacts [dn a ((Finset.mem_insert.1 ha).resolve_left c), dn a ha]
  · rw [get_put h] at hx
    split_ifs at hx with c
    exacts [c ▸ Finset.mem_insert_self .., Finset.mem_insert_of_mem (st a x hx e)]
theorem Tally.block {t : Attempts} {B rel no τ} (T : Tally C t B rel) (h : ∀ i, (τ i : Attempt).stage = .made) :
    Tally C { t with blocks := t.blocks ++ [(no, τ)] } B rel := by
  have get (a : ℕ × Fin 4) (x) (e : ({ t with blocks := t.blocks ++ [(no, τ)] } : Attempts).get a.1 a.2 = some x) :
      t.get a.1 a.2 = some x ∨ x.stage = .made := by
    simp only [Attempts.get, List.lookup_append] at e ⊢
    rcases hl : t.blocks.lookup a.1 with _ | b
    · rw [hl, Option.none_or, List.lookup_cons] at e
      split at e
      · cases e; exact .inr (h _)
      · cases e
    · rw [hl] at e; exact .inl e
  obtain ⟨S, D, sub, cs, cd, dn, st⟩ := T.count
  refine ⟨T.same, fun a x mu hx e => ?_, T.cap, S, D, sub, cs, cd, fun a ha => ?_, fun a x hx e => st a x ((get a x hx).resolve_right e) e⟩
  · rcases get a x hx with hx | hx
    · exact T.opened a x mu hx e
    · rw [hx] at e; cases e
  · obtain ⟨x, hx, e⟩ := dn a ha
    refine ⟨x, ?_, e⟩
    simp only [Attempts.get, List.lookup_append, Option.mem_def, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, by rw [hb]; rfl, rfl⟩
variable (C) (g : (z : Ora) → z.Ans)
def Follows (σ : List KeyState × List (ℕ × Bytes)) (s : Notes × List KeyState) : Prop := s.2 = σ.1 ∧
  (σ = ([], []) ∧ s.1 = start ∨ ∃ k, σ.1 = [k] ∧ s.1.1 = ⟨some k.cls, omega0 k, k.live⟩ ∧ InRange k.s ∧
    (∀ x ∈ k.live, Finds x.1.A x.2 k.s) ∧ Tally C k.tries s.1.2 σ.2)
theorem use_tally {k : KeyState} {pk T B rel} (hl : k.live = some (pk, T)) (a : Tally C k.tries B rel) (u) :
    ∀ r ∈ (fixed g (IdealSigner.use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries)).support, ∀ y ∈ r,
      Tally C y.2 (noteAt (fun y => g (.h y)) (fun y => g (.h y)) (⟨some k.cls, omega0 k, k.live⟩, B) (.under 0 (.use u)) (some y.1))
        (shown [k] (.under 0 (.use u)) (some y.1) ++ rel) := by
  intro r hr
  cases u with
  | block no x =>
    simp only [IdealSigner.use] at hr
    revert r; refine support_fixed g ?_
    split_ifs
    · exact fun _ _ => by rintro _ ⟨⟩; exact a.block fun _ => rfl
    · exact nofun
  | commit no i m W =>
    simp only [IdealSigner.use] at hr
    split at hr
    swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact nofun
    rename_i h
    split_ifs at hr with c
    swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact nofun
    rw [fixed_bind, fixed_mu (H := fun y => g (.h y)) fun _ => rfl, PMF.pure_bind, fixed_bind, ← Chain.SetAt.via_steer,
      OneKey.fixed_via' g (fun y => g (.h y)) fun _ => rfl,
      show fixed _ (pickOffset _ call _ _ _) = _ from Chain.Dither.fixed_steer _ _ _ (fun _ => none) _ _, PMF.pure_bind] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rintro _ ⟨⟩
    simp only [noteAt, hl, Option.elim, Option.getD_some]
    refine a.moved h nofun a.same (fun b hb => update_of_ne hb ..) (fun mu e => ?_) c (by simp) (by simp [shown])
    simp only [Book.put, update_self]
    revert e
    generalize pickOf _ _ _ _ _ _ = p
    rcases p with _ | p
    · nofun
    · rintro ⟨⟩; exact ⟨_, rfl, List.take_left' (Shared.Gauss.Core.length_muOf ..)⟩
  | test no i c =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    split
    swap; · exact nofun
    rename_i mu w p h
    rintro _ ⟨⟩
    refine a.moved (mus := k.tries.mus) h nofun a.same (fun _ _ => rfl) (fun mu e => a.opened (no, i) _ mu h ?_) a.cap (by simp) (by simp [shown])
    cases p
    · cases e
    · exact e
  | release no i =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    split
    swap; · exact nofun
    rename_i mu w p c v h
    split_ifs
    · rintro _ ⟨⟩
      obtain ⟨x, hx, e⟩ := a.opened (no, i) _ mu h rfl
      refine a.moved (mus := k.tries.mus) h nofun ?_ (fun _ _ => rfl) nofun a.cap (by simp) ?_
      · simp only [noteAt, Book.show, show B.opened (no, i) = some x from hx, shown, List.getElem?_cons_zero, Option.bind_some, h,
          Option.map_some, Option.toList_some, List.map_append, a.same, List.map_cons, List.map_nil, e]
      · simp [shown, h]
    · rintro _ ⟨⟩
      exact a.moved (mus := k.tries.mus) h nofun a.same (fun _ _ => rfl) nofun a.cap (by simp) (by simp [shown])
    · exact nofun
theorem follows (hC : C.keys = 1) (x : Call) {σ s} (h : Follows C σ s) :
    ∀ r ∈ (fixed g (IdealSigner.answer C (IdealSigner.step C) x σ.1)).support, Follows C (r.2, shown σ.1 x r.1 ++ σ.2)
      ((learnAt (fun r => g (.a r)) s.1.1 x r.1, noteAt (fun y => g (.h y)) (fun y => g (.h y)) s.1 x r.1), r.2) := by
  obtain ⟨l, rel⟩ := σ
  obtain ⟨⟨w, B⟩, _⟩ := s
  have same (κ y) : Follows C (l, shown l (.under κ y) none ++ rel) ((learnAt (fun r => g (.a r)) w (.under κ y) none,
      noteAt (fun y => g (.h y)) (fun y => g (.h y)) (w, B) (.under κ y) none), l) := by
    rw [learn_none, note_none, shown_none]; exact ⟨rfl, h.2⟩
  intro r hr
  rcases x with z | cls | ⟨κ, y⟩
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, h.2⟩
  · simp only [IdealSigner.answer, hC] at hr
    rcases h.2 with ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, e⟩
    · rw [if_pos (by simp), fixed_map, PMF.mem_support_map_iff, OneKey.fixed_sample'] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      exact ⟨rfl, .inr ⟨_, rfl, rfl, OneKey.key_range s hs, nofun, rfl, nofun, Nat.zero_le _, ∅, ∅, by simp, le_rfl, le_rfl, nofun, nofun⟩⟩
    · rw [if_neg (by simp)] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, .inr ⟨k, rfl, e⟩⟩
  rcases h.2 with ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, ⟨⟩, hs, hf, a⟩
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact same ..
  rcases κ with _ | κ
  swap; · cases (PMF.mem_support_pure_iff ..).1 hr; exact same ..
  simp only [IdealSigner.answer, List.getElem?_cons_zero, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨_ | v, hv, rfl⟩ := hr
  · exact same ..
  by_cases h0 : y ≠ .publish ∧ ∀ u, y ≠ .use u
  · obtain ⟨e, e'⟩ := support_fixed g (step_seen C h0.1 h0.2 k) _ hv v rfl
    have : shown [k] (.under 0 y) (some v.1) = [] := by cases y <;> first | rfl | exact (h0.2 _ rfl).elim
    refine ⟨rfl, .inr ⟨v.2, rfl, ?_, by rw [e]; exact hs, by rw [e]; exact hf, ?_⟩⟩
    · dsimp only; rw [e', show v.2.cls = k.cls by rw [e], show v.2.live = k.live by rw [e]]
    · dsimp only; rw [note_other h0.2, this, e]; exact a
  by_cases h1 : y = .publish
  · subst h1
    simp only [IdealSigner.step] at hv
    split at hv
    swap; · cases (PMF.mem_support_pure_iff ..).1 hv
    rename_i ω _ e _
    simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    obtain ⟨A, hA, qm, -, ⟨⟩⟩ := hv
    cases (PMF.mem_support_pure_iff ..).1 hA
    have o : omega0 k = some ω := by simp [omega0, e]
    refine ⟨rfl, .inr ⟨_, rfl, ?_, hs, fun x hx => ?_, a⟩⟩
    · show Held.mk _ _ (keyFrom (rhoOf ((omega0 k).getD 0)) _ (g (.a (rhoOf ((omega0 k).getD 0))))) = _
      rw [o]; exact congrArg (Held.mk _ · _) o.symm
    · dsimp only at hx
      split_ifs at hx with c
      · cases hx; exact ⟨hs, ((OneKey.opened_live _ hs).choose_spec.1 qm c.2).1.symm⟩
      · cases hx
  · obtain ⟨u, rfl⟩ : ∃ u, y = .use u := by simpa [h1] using h0
    simp only [IdealSigner.step] at hv
    split at hv
    swap; · cases (PMF.mem_support_pure_iff ..).1 hv
    rename_i pk T hl
    rw [fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_ | y, hy, ⟨⟩⟩ := hv
    exact ⟨rfl, .inr ⟨_, rfl, rfl, hs, hf, use_tally C g hl a u _ hy y rfl⟩⟩
theorem val_add {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f f' : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => f a s + f' a s) p s = val h f p s + val h f' p s := mean_add ..
theorem enters (hC : C.keys = 1) (B : Caller) : (idealGame C).chance B ≤
    (IdealSigner.idealGame C).chance (wrap C (fun B => Off B.released) B) + (IdealSigner.idealGame C).chance (wrap C (fun _ => Twins) B) := by
  rw [idealGame, IdealSigner.idealGame, chance_on, chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine le_of_le_of_eq (Hop.lazy_le _ _ _ _ 1 0 fun g => ?_) (by rw [one_mul, add_zero])
  have F : Fits (fun x l => fixed g (IdealSigner.answer C (IdealSigner.step C) x l)) (fun _ y => g (.h y)) fun _ r => g (.a r) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [fixed_play, fixed_pure, avg_pure, one_mul, add_zero]
  rw [val_wrap C _ F, val_wrap C _ F]
  rw [← val_add]
  refine val_le_rel (Follows C) (fun o σ s h => ?_) (fun x σ s F F' h le => ?_) _ _ _ ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  swap
  · rw [fixed_map, noted, h.1]; exact avg_le_maps _ _ le fun r hr => ⟨rfl, follows C g hC x h r hr⟩
  obtain ⟨l, rel⟩ := σ
  obtain ⟨⟨w, B⟩, _⟩ := s
  obtain ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩ | ⟨k, ⟨⟩, ⟨⟩, hs, hf, a⟩⟩ := h
  · exact pure_le nofun
  obtain ⟨_ | κ, o⟩ := o
  swap; · exact pure_le nofun
  rcases hl : k.live with _ | x
  · simp only [List.getElem?_cons_zero, Option.bind_some, hl]; exact pure_le nofun
  simp only [List.getElem?_cons_zero, Option.bind_some, hl, Option.elim]
  rw [fixed_outnumber (H := fun y => g (.h y)) fun _ => rfl]
  refine pure_le fun e => ?_
  obtain ⟨ok, nd, more⟩ := of_decide_eq_true e
  have won (E) (c : Checks C (fun y => g (.h y)) (E B) x.1 o) : 1 ≤ fixed g (verdict (guess ⟨some k.cls, omega0 k, some x⟩
      (decide (Tests C E (fun y => g (.h y)) (0, o) (⟨some k.cls, omega0 k, some x⟩, B)))) [k]) true := by
    rw [OneKey.fixed_verdict, if_pos]
    rw [decide_eq_true (show Tests C E _ (0, o) _ from ⟨rfl, x, rfl, c⟩)]
    exact ⟨_, List.mem_singleton_self _, k, rfl, x, hl, Classical.epsilon_spec ⟨k.s, hf x hl⟩⟩
  obtain ⟨S, D, sub, cs, cd, -⟩ := a.count
  have cnt : B.released.countP (·.take 64 = muOf (fun y => g (.h y)) x.1 o.1) ≤ rel.count (0, muOf (fun y => g (.h y)) x.1 o.1) := by
    rw [← show _ = rel from a.same, List.count, List.countP_map]
    exact List.countP_mono_left fun y _ e => by simpa using e
  rcases pigeon C ok nd ((List.count_le_length.trans cd).trans ((Finset.card_le_card sub).trans (cs.trans a.cap))) cnt
    (by exact_mod_cast more) with c | c
  exacts [(won _ c).trans le_self_add, (won (fun _ => Twins) c).trans le_add_self]
end MoulinMajority.Strong
