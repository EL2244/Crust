import Graupel.Flat.Proof.Mirror.Last
import Graupel.Flat.Proof.Mirror.Step
/-! # Flat Graupel: each move of the adversary keeps the relation -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val avg_le_avg raise)
open Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure avg_map)
open Graupel.Proof.Up (avg_under)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

section
variable (v : Log (scheme F T N)) (i : Party) (r : ℕ) (c : Command types ⊕ Input) (y y' : Output) (n n' : List (Note types))
theorem blocks_add : blocks F T N .own (v.add (.step i r c y n)) = blocks F T N .own (v.add (.step i r c y' n')) := by
  rcases c with (_ | _ | _ | _ | (_ | _)) | _ <;> rfl
theorem blocks_le : blocks F T N .own v ≤ blocks F T N .own (v.add (.step i r c y n)) := Nat.le_add_left ..
variable {c}
theorem blocks_input {p x} (e : input p c = some x) :
    blocks F T N .own v + blocksOf x ≤ blocks F T N .own (v.add (.step i r c y n)) := by
  cases x
  case start => rw [input_start e]; exact (Nat.add_comm ..).le
  all_goals exact blocks_le ..
end
namespace Ground
variable {G : Ground F T N C} {w : Log (scheme F T N)} {s : Party → State E} {num : Party → ℕ → ℕ} {l : Seen E} {cl : Closed}
  {u : Lots} {o : Owners}
theorem Rel.after (h : G.Rel w s num cl u o) {i : Party} {r : ℕ} {c : Command types ⊕ Input}
    (once : c.isLeft → ∀ t, ¬ w.Started i r t) {y : Output × State E} {k : ℕ → ℕ} {cl' u' o'}
    (signs : ∀ m ∈ notes y.1, ∃ rid I μ S, G.Signs w.events i r rid I μ S)
    (entered : ∀ e ∈ cl', G.Entered (.step i r c y.1 (notes y.1) :: w.events) e)
    (me : G.Member (.step i r c y.1 (notes y.1) :: w.events) u' o' i y.2 k) (frame : Frame u o u' o' (i, r))
    (fresh : ∀ h, blocks F T N .own (w.add (.step i r c y.1 (notes y.1))) ≤ h.2.val → u' h = .new) :
    G.Rel (w.add (.step i r c y.1 (notes y.1))) (update s i y.2) (update num i k) cl' u' o' := by
  refine ⟨h.pub, fun j => Iff.trans ?_ (h.corrupt j), fun j a b o n m => ?_, ?_, ?_, fresh, fun j hj => ?_, entered⟩
  · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; rfl
    · exact h.noted _ _ _ _ _ m
  · rintro j a t t' ⟨o, n, m⟩ ⟨o', n', m'⟩
    rcases List.mem_cons.1 m with e | z <;> rcases List.mem_cons.1 m' with e' | z'
    · cases e; cases e'; rfl
    · cases e; exact (once rfl _ ⟨_, _, z'⟩).elim
    · cases e'; exact (once rfl _ ⟨_, _, z⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, z⟩ ⟨_, _, z'⟩
  · rintro j a m ⟨x, z, n, ev, v⟩
    have old : ∃ rid I μ S, G.Signs w.events j a rid I μ S := by
      rcases List.mem_cons.1 ev with e | ev
      · cases e; exact signs m v
      · exact h.released j a m ⟨x, z, n, ev, v⟩
    obtain ⟨rid, I, μ, S, q⟩ := old
    exact ⟨rid, I, μ, S, q.mono (List.subset_cons_self ..)⟩
  · by_cases e : j = i
    · subst e; rw [update_self, update_self]; exact me
    · rw [update_of_ne e, update_of_ne e]; exact (h.members j hj).frame (List.subset_cons_self ..) frame e
theorem left_listing (g : Tables) (p : Secrets) : (fun x l => fixed g (raise (listing F C
    (fun z => call (Sum.inr (Sum.inl z))) freshly p x l))) = left F C g p := by
  funext x t
  cases x with
  | oracle z => rfl
  | hash x => rfl
  | prf j x => exact (congrArg _ (Hop.raise_map ..)).trans (Hop.fixed_map ..)
theorem bare_update (i : Party) (x : State E) : update (fun j => bare (G.d.z j) (s j)) i (bare (G.d.z i) x) =
    fun j => bare (G.d.z j) (update s i x j) := funext fun j => by
  by_cases e : j = i
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]
/-- A move keeps the relation. -/
theorem move_le (h : G.Rel w s num cl u o) (x : Move (scheme F T N)) (Φ Φ')
    (next : ∀ r w s num l cl u o, G.Rel w s num cl u o → Φ (r, G.leftState w s l) ≤ Φ' (r, G.rightState w s num l cl u)) :
    avg ((leftGame F T N C G.g).host x (G.leftState w s l)) Φ ≤
      avg ((rightGame F T N C G.g).host x (G.rightState w s num l cl u)) Φ' := by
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
    rw [show input (bare (G.d.z i) (s i)).secrets c = input (s i).secrets c from rfl, m.secrets]
    cases e : input (G.secrets i) c with
    | none =>
      refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
      have := next (some (.refused, [])) _ _ _ l _ _ _ (h.after (y := (.refused, s i)) ok.2.2 nofun
        (fun e v => (h.entered e v).mono (List.subset_cons_self ..))
        (m.frame (who := (i + 1, r)) (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) (by simp)) (fun _ _ a _ => ⟨a, rfl⟩)
        fun k v => h.fresh k ((blocks_le ..).trans v))
      rw [update_eq_self i num, rightState, ← bare_update] at this
      exact this
    | some y =>
      have size := blocks_input w i r .refused [] e
      have k := keeps (G := G) (ev := w.events) (u := u) (o := o) (num := num i) (r := r) (next := blocks F T N .own w)
        ⟨hi, m, e, fun a _ _ _ b => ok.2.2 a _ ⟨_, _, b⟩, h.fresh, size.trans ok.2.1.1⟩
      refine (congrArg (avg · _) ((congrArg _ (Hop.raise_map ..)).trans (Hop.fixed_map ..))).trans_le
        ((avg_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm))
      refine (congrArg (avg · _) ((congrArg _ (Hop.raise_serve ..)).trans (Up.fixed_serve ..))).trans_le ?_
      rw [left_listing, show (bare (G.d.z i) (s i)).secrets = G.shown i by rw [shown, ← m.secrets]; rfl]
      refine k l _ (fun (a : Output × State E) l' => Φ (some (a.1, notes a.1),
        G.leftState (w.add (.step i r c a.1 (notes a.1))) (update s i a.2) l')) _ ⟨cl, h.entered, rfl⟩ ?_
      rintro a _ l' _ ⟨rfl, signs, u', o', ⟨cl', entered, rfl⟩, me, frame, fresh⟩
      have := next (some (a.1, notes a.1)) _ _ _ l' _ _ _ (h.after ok.2.2 signs entered me frame
        fun k v => fresh k ((size.trans_eq (blocks_add ..)).trans v))
      rw [rightState, ← bare_update] at this
      exact this
end Ground
end Graupel.Flat.Mirror
