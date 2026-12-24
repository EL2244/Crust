import Graupel.Flat.Proof.Mirror.All
import Graupel.Proof.Tamper.Late
/-! # Flat Graupel after a change: the relation between both games, for parties that hold any handle -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map)
open Graupel.Proof.Up (avg_under)
open Graupel.Tamper (mm mb)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} (k : Digest)

/-- The state with the handle k. -/
def hand (s : State E) : State E := { s with secrets := { s.secrets with handle := k } }
section
variable {Q α β γ : Type} {R : Q → Type} {f : α → β}
theorem ite_map {c : Prop} {i i' : Decidable c} {a b : Prog Q R β} {a' b' : Prog Q R α} (h : a = f <$> a') (h' : b = f <$> b') :
    @ite _ c i a b = f <$> @ite _ c i' a' b' := by
  by_cases e : c
  exacts [by rwa [if_pos e, if_pos e], by rwa [if_neg e, if_neg e]]
theorem then_map {p : Prog Q R γ} {g : γ → Prog Q R β} {g' : γ → Prog Q R α} (h : ∀ x, g x = f <$> g' x) :
    p >>= g = f <$> (p >>= g') := (bind_congr h).trans (mb ..).symm
end
/-- All steps but P1 leave the handle unread. -/
theorem step_hand {Q : Type} {R : Q → Type} (X : Acts R E) (s : State E) (r x) (h : s.run r = .idle → ∀ t, x ≠ .start t) :
    step X (hand k s) r x = (fun y => (y.1, hand k y.2)) <$> step X s r x := by
  unfold step
  rw [show (hand k s).run r = s.run r from rfl, show (hand k s).batch = s.batch from rfl]
  cases e : s.run r <;> cases x <;> dsimp only
  case idle.start => exact (h e _ rfl).elim
  case bound.sums =>
    split
    exacts [ite_map (Eq.symm ((mm ..).trans rfl)) rfl, rfl]
  case idle.sign =>
    split
    exacts [ite_map (then_map fun _ => then_map fun _ => then_map fun _ => rfl) rfl, rfl]
  case coinOpened.coinOpeners =>
    refine ite_map rfl (then_map fun c => ?_)
    cases c
    exacts [rfl, then_map fun _ => then_map fun _ => then_map fun _ => then_map fun _ => ite_map (then_map fun _ => rfl) rfl]
  case coinCommitted.coinCommitments => exact ite_map (Eq.symm ((mm ..).trans rfl)) rfl
  case opened.keys => exact ite_map rfl (ite_map rfl (then_map fun _ => then_map fun _ => Eq.symm ((mm ..).trans rfl)))
  case told.values => exact ite_map rfl (ite_map rfl (then_map fun _ => Eq.symm ((mm ..).trans rfl)))
  all_goals rfl
namespace Ground
variable {G : Ground F T N C} {w : Log (scheme F T N)} {s : Party → State E} {num : Party → ℕ → ℕ} {l : Seen E} {cl : Closed}
  {u : Lots} {o : Owners}
theorem keeps_hand {ev i} {s : State E} {num r c x next} (h : G.Before ev u o i s num r c x next) :
    G.Tri i (G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u) (step (G.own i) (hand k s) r x)
      (step (G.asked i (numberOf x next (num r))) (hand k (bare (G.d.z i) s)) r x) fun y y' l w => ∃ a a',
        y = (a.1, hand k a.2) ∧ y' = (a'.1, hand k a'.2) ∧
          G.Post ev u o i r c num (numberOf x next (num r)) (next + blocksOf x) a a' l w := by
  by_cases first : s.run r = .idle → ∀ t, x ≠ .start t
  · rw [step_hand k _ s r x first, step_hand k _ _ r x fun e => first (by
      have : bareRun (s.run r) = .idle := e
      cases v : s.run r <;> rw [v] at this <;> cases this)]
    exact (keeps h).map fun a a' _ _ p => ⟨a, a', rfl, rfl, p⟩
  obtain ⟨e, t, rfl⟩ : s.run r = .idle ∧ ∃ t, x = .start t := by simpa using first
  unfold step
  rw [show (hand k (bare (G.d.z i) s)).run r = .idle from congrArg bareRun e, show (hand k s).run r = .idle from e]
  dsimp only [hand]
  rw [h.shows, h.member.secrets]
  split_ifs with a b b
  rotate_left
  · exact (b a).elim
  · exact (a b).elim
  · exact .pure fun _ _ v => ⟨_, _, by rw [← h.member.secrets], by rw [← h.shows], h.refuse v⟩
  obtain rfl := input_start h.input
  have cap : next + (t.extra + 1) ≤ 2 ^ 64 := h.cap
  have lt : next < 2 ^ 64 := by omega
  have hd : handle next = some ((), ⟨next, lt⟩) := dif_pos lt
  refine (Par.sample _).same fun string => hash_then _ ((tri_commit h.honest hd (h.fresh _ le_rfl) _ _ _).bind fun y y' => ?_)
  refine .pure fun l w ⟨same, at'⟩ => ?_
  subst same
  have f : Frame u o (setAt u ((), ⟨next, lt⟩) (.sealed y.1)) (update o ((), ⟨next, lt⟩) (i, r)) (i, r) := fun k x v _ => by
    have ne : k ≠ ((), ⟨next, lt⟩) := by rintro rfl; rw [h.fresh _ le_rfl] at v; cases v
    exact ⟨(if_neg ne).trans v, update_of_ne ne ..⟩
  refine ⟨(_, s.put r (.coinCommitted t string _ y.1 y.2)), (_, (bare (G.d.z i) s).put r (.coinCommitted t string _ 0 y.2)),
    by rw [← h.member.secrets]; rfl, by rw [← h.shows]; rfl,
    congrArg _ (bare_put _ s r (.coinCommitted t string _ y.1 y.2)).symm, fun _ m => (List.not_mem_nil m).elim, _, _,
    at'.mono fun _ a e b => (a e b).mono (List.subset_cons_self ..), h.member.put (List.subset_cons_self ..) f
      ⟨a, ⟨_, _, _, List.mem_cons_self ..⟩, _, hd, if_pos rfl, update_self ..⟩, f, fun k v => (if_neg ?_).trans (h.later k v)⟩
  rintro rfl
  exact absurd (show next + (t.extra + 1) ≤ next from v) (by omega)
theorem hand_update (i : Party) (x : State E) : update (fun j => hand k (s j)) i (hand k x) = fun j => hand k (update s i x j) :=
  (comp_update (hand k) s i x).symm
theorem both_update (i : Party) (x : State E) : update (fun j => bare (G.d.z j) (hand k (s j))) i (bare (G.d.z i) (hand k x)) =
    fun j => bare (G.d.z j) (hand k (update s i x j)) :=
  (bare_update (s := fun j => hand k (s j)) i (hand k x)).trans (by rw [hand_update])
theorem move_hand (h : G.Rel w s num cl u o) (x : Move (scheme F T N)) (Φ Φ')
    (next : ∀ r w s num l cl u o, G.Rel w s num cl u o →
      Φ (r, G.leftState w (fun i => hand k (s i)) l) ≤ Φ' (r, G.rightState w (fun i => hand k (s i)) num l cl u)) :
    avg ((leftGame F T N C G.g).host x (G.leftState w (fun i => hand k (s i)) l)) Φ ≤
      avg ((rightGame F T N C G.g).host x (G.rightState w (fun i => hand k (s i)) num l cl u)) Φ' := by
  refine le_of_le_of_eq ?_ (avg_under ..).symm
  cases x with
  | oracle z =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact (val_map _ _ (op (.ora z)) (·, _) _).trans ((op_ora z).val _)
  | corrupt i =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact val_pure ..
  | ideal _ x => exact x.elim
  | step i r c =>
    show avg (fixed _ (raise (if _ then _ else _))) _ ≤ val _ _ (if _ then _ else _) _
    by_cases ok : ¬ w.Corrupt i ∧ (model F T N).allows w i r c ∧ (c.isLeft → ∀ t, ¬ w.Started i r t)
    swap
    · refine (congrArg (fun q => avg (fixed G.g (raise q)) Φ) (if_neg ok)).trans_le (le_of_le_of_eq ?_
        (congrArg (val _ _ · _) (if_neg ok)).symm)
      refine ((avg_pure ..).trans_le (next _ _ _ _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
      exact val_pure ..
    refine (congrArg (fun q => avg (fixed G.g (raise q)) Φ) (if_pos ok)).trans_le (le_of_le_of_eq ?_
      (congrArg (val _ _ · _) (if_pos ok)).symm)
    have hi : i ∉ C := fun m => ok.1 ((h.corrupt i).2 m)
    have m := h.members i hi
    refine (congrArg (avg · Φ) ((congrArg _ (Hop.raise_map ..)).trans (Hop.fixed_map ..))).trans_le
      ((avg_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm))
    dsimp only
    rw [show (bare (G.d.z i) (hand k (s i))).secrets = { G.shown i with handle := k } by rw [shown, ← m.secrets]; rfl,
      show (hand k (s i)).secrets = { G.secrets i with handle := k } by rw [← m.secrets]; rfl,
      show input { G.shown i with handle := k } c = input (G.secrets i) c from rfl,
      show input { G.secrets i with handle := k } c = input (G.secrets i) c from rfl]
    cases e : input (G.secrets i) c with
    | none =>
      refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
      have := next (some (.refused, [])) _ _ _ l _ _ _ (h.after (y := (.refused, s i)) ok.2.2 nofun
        (fun e v => (h.entered e v).mono (List.subset_cons_self ..))
        (m.frame (who := (i + 1, r)) (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) (by simp)) (fun _ _ a _ => ⟨a, rfl⟩)
        fun k v => h.fresh k ((blocks_le ..).trans v))
      rw [update_eq_self i num, rightState, ← both_update, ← hand_update] at this
      exact this
    | some y =>
      have size := blocks_input w i r .refused [] e
      have keep := keeps_hand k (G := G) (ev := w.events) (u := u) (o := o) (num := num i) (r := r) (next := blocks F T N .own w)
        ⟨hi, m, e, fun a _ _ _ b => ok.2.2 a _ ⟨_, _, b⟩, h.fresh, size.trans ok.2.1.1⟩
      refine (congrArg (avg · _) ((congrArg _ (Hop.raise_map ..)).trans (Hop.fixed_map ..))).trans_le
        ((avg_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm))
      refine (congrArg (avg · _) ((congrArg _ (Hop.raise_serve ..)).trans (Up.fixed_serve ..))).trans_le ?_
      rw [left_listing]
      refine keep l _ (fun (a : Output × State E) l' => Φ (some (a.1, notes a.1),
        G.leftState (w.add (.step i r c a.1 (notes a.1))) (update (fun i => hand k (s i)) i a.2) l')) _ ⟨cl, h.entered, rfl⟩ ?_
      rintro _ _ l' _ ⟨a, _, rfl, rfl, rfl, signs, u', o', ⟨cl', entered, rfl⟩, me, frame, fresh⟩
      have := next (some (a.1, notes a.1)) _ _ _ l' _ _ _ (h.after ok.2.2 signs entered me frame
        fun k v => fresh k ((size.trans_eq (blocks_add ..)).trans v))
      rw [rightState, ← both_update, ← hand_update] at this
      exact this
theorem run_hand (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) (h : G.Rel w s num cl u o) :
    val (leftGame F T N C G.g).host (leftGame F T N C G.g).fin p (G.leftState w (fun i => hand k (s i)) l) ≤
      val (rightGame F T N C G.g).host (rightGame F T N C G.g).fin p (G.rightState w (fun i => hand k (s i)) num l cl u) := by
  induction p generalizing w s num l cl u o with
  | ret f =>
    rw [Hop.val_ret, Hop.val_ret]
    exact ((left_fin f).trans (left_fin f).symm).trans_le (last_le h f)
  | draw q f ih => rw [Hop.val_draw, Hop.val_draw]; exact avg_le_avg fun b _ => ih b h
  | ask x f ih => rw [Hop.val_ask, Hop.val_ask]; exact move_hand k h x _ _ fun r _ _ _ _ _ _ _ h => ih r h
end Ground
end Graupel.Flat.Mirror
