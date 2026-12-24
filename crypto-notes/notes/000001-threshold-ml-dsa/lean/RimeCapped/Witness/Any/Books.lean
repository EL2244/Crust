import RimeCapped.Witness.Any.Premises
import RimeCapped.Proof.Counts.Game
/-! # The game moves the books of each party by their steps alone -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row Relation Counts
variable {G : Sharing} {D : Draws G}

/-- Each attempt with a set flag has a challenge under the peak. -/
def Peaked : Session G → Prop
  | .flagged _ ready => ∀ j, ∀ r ∈ ready j, Peak G.ρ.P r.1.c
  | _ => True
/-- The books came by their steps, and all flagged challenges lie under the peak. -/
def Sound (s : State G) : Prop := (∀ i, ReflTransGen Books.Step .empty (s.books i)) ∧ ∀ u ∈ s.sessions, Peaked u.2
theorem Sound.put {s : State G} (hs : Sound s) (h : ℕ) {i u b} (hu : Peaked u) (hb : ReflTransGen Books.Step .empty b) : Sound (s.put h i u b) := by
  refine ⟨fun l => ?_, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hs.2 x) fun e => e ▸ hu⟩
  show ReflTransGen _ _ (update s.books i b l)
  by_cases c : l = i
  · rwa [c, update_self]
  · rw [update_of_ne c]; exact hs.1 l
theorem sound_take {β : Type} {s : State G} (hs : Sound s) (h : ℕ) {step : Party G → Session G → Step D (β × State G)}
    (ok : ∀ i u, Peaked u → Yields (fun r => Sound r.2) (step i u)) : Leaves (fun r => Sound r.2) (s.take D h step) := by
  unfold State.take
  cases e : s.sessions[h]? with
  | none => exact hs
  | some x =>
    exact leaves_map (leaves_mono (ok x.1 x.2 (hs.2 x (List.mem_of_getElem? e))) fun
      | none, _ => hs.put h trivial ((hs.1 _).tail (.close _ _))
      | some r, a => a r rfl)
theorem sign_peaked (ad : ∀ I c, G.ρ.admits I c → Peak G.ρ.P c) (i A gid key) (s : Revealed G) (sds tags) :
    Yields (fun v => ∀ j, ∀ r ∈ v j, Peak G.ρ.P r.1.c) (sign D i A gid key s sds tags) := by
  refine yields_any _ fun _ => yields_any _ fun _ =>
    yields_lift (leaves_each (P := fun _ o => ∀ r : Ready G.ρ × Bytes, r ∈ o → Peak G.ρ.P r.1.c) fun j => ?_)
  refine yields_any (P := fun r : Ready G.ρ × Bytes => Peak G.ρ.P r.1.c) _ fun _ => ?_
  refine yields_any _ fun _ => ?_
  refine yields_any _ fun ⟨_, c⟩ => ?_
  refine yields_any _ fun _ => ?_
  exact yields_bind (yields_test fun t => yields_pure (ad _ _ t.1))
theorem sound_answer (ad : ∀ I c, G.ρ.admits I c → Peak G.ρ.P c) (a : Rho × Mat) (key : Key G) (m : Move G) (s : State G)
    (hs : Sound s) : Leaves (fun r => Sound r.2) (answer D a key m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => hs) _)
  | ask c => exact leaves_map (leaves_all (fun _ => hs) _)
  | deal rest => show Sound (Prod.snd (ite _ _ _)); split_ifs <;> exact hs
  | name gid => show Sound (ite _ _ _); split_ifs <;> exact hs
  | commit i =>
    show Leaves _ ((s.gid.filter _).elim _ _)
    cases s.gid.filter fun _ => i ∉ G.C.1 with
    | none => exact hs
    | some gid =>
      refine leaves_map (leaves_all (fun r => ⟨hs.1, fun u hu => (List.mem_append.1 hu).elim (hs.2 u) fun hu => ?_⟩) _)
      cases r with
      | none => exact nomatch hu
      | some r => exact List.mem_singleton.1 hu ▸ trivial
  | «open» h S list sums =>
    rw [answer]
    refine sound_take (D := D) hs h fun i u _ => ?_
    cases u with
    | committed u =>
      refine yields_any _ fun gid => yields_bind (yields_mono
        (P := fun _ => (s.books i).att + G.ρ.K ≤ G.ρ.Qa ∧ (s.books i).Holds G.ρ.ns) ?_ fun v t =>
        yields_pure (hs.put h trivial ((hs.1 i).tail (.open _ t.1 t.2))))
      exact yields_bind (yields_test fun t => yields_all (fun _ => t.2) _)
    | _ => exact yields_failure
  | refine h sds es =>
    rw [answer]
    refine sound_take (D := D) hs h fun i u _ => ?_
    cases u with
    | opened u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure (hs.put h trivial (hs.1 i))
    | _ => exact yields_failure
  | reveal h msg live =>
    rw [answer]
    refine sound_take (D := D) hs h fun i u _ => ?_
    cases u with
    | refined u => exact yields_any _ fun _ => yields_any _ fun r => yields_pure (hs.put h (u := .revealed r.2) trivial (hs.1 i))
    | _ => exact yields_failure
  | sign h sds tags =>
    rw [answer]
    refine sound_take (D := D) hs h fun i u _ => ?_
    cases u with
    | revealed u =>
      exact yields_any _ fun gid => yields_bind (yields_mono (sign_peaked ad i _ gid key u sds tags) fun r hr =>
        yields_pure (hs.put h (u := .flagged u.toOpened r) hr (hs.1 i)))
    | _ => exact yields_failure
  | respond h j =>
    rw [answer]
    refine sound_take (D := D) hs h fun i u hu => ?_
    cases u with
    | flagged u ready =>
      exact yields_bind (yields_need fun r hr => yields_bind (yields_test fun t => yields_any _ fun _ =>
        yields_pure (hs.put h hu ((hs.1 i).tail (.answer _ _ _ _ t (hu j r hr))))))
    | _ => exact yields_failure
  | expire h => exact leaves_map (sound_take hs h fun _ _ _ => yields_failure)

theorem booksKeep : BooksKeep := fun _ ad _ a key p =>
  leaves_mono (leaves_serve (sound_answer ad a key) p ⟨fun _ => .refl, fun _ h => nomatch h⟩) fun _ h i =>
    ⟨h.1 i, fun L => Books.within_of_reach L (h.1 i)⟩
end RimeCapped.Any.Wit
