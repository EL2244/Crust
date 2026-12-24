import Rime.Proof.Identity.Form
import Rime.Proof.Identity.Game.ShakeTokenBase
import Rime.Proof.Shake.ForgeHeld
import Rime.Proof.Shake.SwingKeys
open Common.Hop Rime.Identity
noncomputable section
namespace Rime.Shake.Identity.Token
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge
open Rime.Identity (Todo todo finish plan_todo)
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
def em (x : Mark σ) : Mark σ := ((x.1.1, 0), x.2)
def mk (y : Rime.Signed) (t : Key) : Mark σ := ((y, t), none)
def ei : Rime.Run (Gm W₀ lab σ) → Rime.Run (Gm W₀ lab σ)
  | .two a b c d x => .two a b c d (x.1, em x.2) | a => a
def ef (f : Forged (Gm W₀ lab σ)) : Forged (Gm W₀ lab σ) := (f.1, f.2.1, em f.2.2)
abbrev Runs (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := List (Party (Gm W₀ lab σ) × Option (Rime.Run (Gm W₀ lab σ)))
def er (I : Runs W₀ lab σ) : Runs W₀ lab σ := I.map fun y => (y.1, y.2.map ei)
def en (s : Now (Tm W₀ lab σ)) : Now (Tm W₀ lab σ) := ({ s.1 with runs := er s.1.runs }, ⟨[], s.2.signed, s.2.forged.map ef⟩)
def held : Option (Rime.Run (Gm W₀ lab σ)) → Option (Mark σ) | some (.two _ _ _ _ x) => some x.2 | _ => none
def markAt (s : Now (Tm W₀ lab σ)) (m : ℕ) : Option (Mark σ) := s.1.runs[m]?.bind fun y => held y.2
def Less (s u : Now (Tm W₀ lab σ)) : Prop := ∀ m z, markAt u m = some z → markAt s m = some z
def Keeps (s s' u u' : Now (Tm W₀ lab σ)) : Prop := en u = en u' ∧ Less s u ∧ Less s' u'
def Sets (m : ℕ) (x : Mark σ) (s u : Now (Tm W₀ lab σ)) : Prop :=
  ∀ k z, markAt u k = some z → k ≠ m ∧ markAt s k = some z ∨ k = m ∧ z = x
theorem Less.refl (s : Now (Tm W₀ lab σ)) : Less s s := fun _ _ h => h
theorem en_form {s s' : Now (Tm W₀ lab σ)} (h : en s = en s') : ∃ I P f, s' = ({ s.1 with runs := I }, ⟨P, s.2.signed, f⟩) ∧
    er s.1.runs = er I ∧ s.2.forged.map ef = f.map ef := by
  obtain ⟨⟨a, b, c, d, I, e, k, l⟩, ⟨P, u, f⟩⟩ := s
  obtain ⟨⟨a', b', c', d', I', e', k', l'⟩, ⟨P', u', f'⟩⟩ := s'
  simp only [en, Prod.mk.injEq, Rime.State.mk.injEq, Ghost.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, i, rfl, rfl, rfl⟩, -, rfl, j⟩ := h
  exact ⟨_, _, _, rfl, i, j⟩
theorem en_of {s : Rime.State (Tm W₀ lab σ)} {I I' P P' u f f'} (i : er I = er I') (j : Option.map ef f = Option.map ef f') :
    en (({ s with runs := I }, ⟨P, u, f⟩) : Now (Tm W₀ lab σ)) = en ({ s with runs := I' }, ⟨P', u, f'⟩) := by
  simp only [en, i, j]
theorem er_seats {I I' : Runs W₀ lab σ} (h : er I = er I') : I.map (·.1) = I'.map (·.1) := by
  simpa [er, comp_def] using congrArg (List.map (·.1)) h
theorem er_set {I I' : Runs W₀ lab σ} (h : er I = er I') (m i) {o o'} (e : Option.map ei o = Option.map ei o') :
    er (I.set m (i, o)) = er (I'.set m (i, o')) := by
  simp only [er, List.map_set] at h ⊢; rw [h, e]
theorem mark_set (s : Now (Tm W₀ lab σ)) (m i o G' k z)
    (h : markAt (({ s.1 with runs := s.1.runs.set m (i, o) }, G') : Now (Tm W₀ lab σ)) k = some z) :
    k ≠ m ∧ markAt s k = some z ∨ k = m ∧ held o = some z := by
  unfold markAt at h ⊢
  by_cases e : k = m
  · subst e
    refine .inr ⟨rfl, ?_⟩
    obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 h
    rw [List.getElem?_set_self'] at a
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
    exact b
  · exact .inl ⟨e, by rwa [List.getElem?_set_ne (Ne.symm e)] at h⟩

structure Stamps (K : Swing.Reading (Tm W₀ lab σ) V) : Prop where
  sign : ∀ c, K (.inl c) = .ret (some (c.2, none))
  draw : ∀ i s U, Swing.own K i (.h (.draw s U .sig)) = sample (unif Key)
variable {K : Swing.Reading (Tm W₀ lab σ) V} {g : (z : Z) → V z}
def Quiet : Call (Tm W₀ lab σ) → Prop | .name _ | .start _ | .recover .. | .request .. => True | _ => False
theorem cp_refused (x : Call (Tm W₀ lab σ)) {β : Type} {R : x.Reply × β → x.Reply × β → Prop} {u u' : β} (h : ∀ r, R (r, u) (r, u')) :
    Cp g R (((·, u) <$> refused x).via K) (((·, u') <$> refused x).via K) := by
  rw [Hop.via_map, Hop.via_map]; exact cp_maps _ h
theorem spot_eq (s : Rime.State (Tm W₀ lab σ)) (I P P' u f f') (l) :
    Shell.spot (({ s with runs := I }, ⟨P', u, f'⟩) : Now (Tm W₀ lab σ)) l = Shell.spot (s, ⟨P, u, f⟩) l := rfl
abbrev Begun (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := Option (Option (Message (Gm W₀ lab σ) × Rime.Run (Gm W₀ lab σ)))
def added (k : Party (Gm W₀ lab σ)) (o : Begun W₀ lab σ) : Runs W₀ lab σ := (o.map fun r => (k, r.map (·.2))).toList
theorem start_form (s : Rime.State (Tm W₀ lab σ)) (k) : ∃ q : X (Tm W₀ lab σ) (Begun W₀ lab σ),
    Leaves (fun o => ∀ y ∈ added k o, held y.2 = none) q ∧ ∀ J : Runs W₀ lab σ, J.map (·.1) = s.runs.map (·.1) →
    Rime.answer (.start k) { s with runs := J } = (fun o => (o.bind (·.map (·.1)), { s with runs := J ++ added k o })) <$> q := by
  have idle (J : Runs W₀ lab σ) : (pure (none, { s with runs := J }) : X (Tm W₀ lab σ) (Option (Message (Gm W₀ lab σ)) × Rime.State (Tm W₀ lab σ))) =
      (fun o : Begun W₀ lab σ => (o.bind (·.map (·.1)), { s with runs := J ++ added k o })) <$> pure none :=
    congrArg (fun J => Prog.ret (none, ({ s with runs := J } : Rime.State _))) (List.append_nil J).symm
  cases e : s.description with
  | none => exact ⟨pure none, nofun, fun J _ => by simp only [Rime.answer, e]; exact e ▸ idle J⟩
  | some p =>
    by_cases c : Honest k ∧ s.runs.length < (Gm W₀ lab σ).W.qRun ∧ (k = (Gm W₀ lab σ).W.h → s.runs.countP (·.1 = k) < (Gm W₀ lab σ).W.qG)
    all_goals
      have same (J : Runs W₀ lab σ) (h : J.map (·.1) = s.runs.map (·.1)) :
          J.length = s.runs.length ∧ J.countP (·.1 = k) = s.runs.countP (·.1 = k) :=
        ⟨by simpa using congrArg List.length h, by simpa [List.countP_map, comp_def] using congrArg (List.countP (· = k)) h⟩
    · refine ⟨some <$> (Rime.start p (s.seed k) k).run, leaves_fmap ?_, fun J h => ?_⟩
      · have : Identity.Ends (fun y => held (some y.2) = none) (Rime.start (T := Tm W₀ lab σ) p (s.seed k) k) := by
          unfold Rime.start
          repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
          exact Identity.ends_pure rfl
        refine Keygen.leaves_mono this fun o h y m => ?_
        obtain rfl := List.mem_singleton.1 m
        cases o; exacts [rfl, h _ rfl]
      · simp only [Rime.answer, e, (same J h).1, (same J h).2, if_pos c, Functor.map_map]; rfl
    · exact ⟨pure none, nofun, fun J h => by simp only [Rime.answer, e, (same J h).1, (same J h).2, if_neg c]; exact e ▸ idle J⟩
theorem mark_more {J : Runs W₀ lab σ} (n : ∀ y ∈ J, held y.2 = none) (s : Rime.State (Tm W₀ lab σ)) (a b) :
    Less ((s, a) : Now (Tm W₀ lab σ)) ({ s with runs := s.runs ++ J }, b) := fun m z h => by
  obtain ⟨y, c, d⟩ := Option.bind_eq_some_iff.1 h
  by_cases l : m < s.runs.length
  · exact Option.bind_eq_some_iff.2 ⟨y, (List.getElem?_append_left l).symm.trans c, d⟩
  · rw [List.getElem?_append_right (not_lt.1 l)] at c
    rw [n y (List.mem_of_getElem? c)] at d; cases d
theorem cp_quiet {x : Call (Tm W₀ lab σ)} (q : Quiet x) {s s' : Now (Tm W₀ lab σ)} (h : en s = en s') :
    Cp g (fun r r' => r.1 = r'.1 ∧ Keeps s s' r.2 r'.2) ((Shell.serve x s).via K) ((Shell.serve x s').via K) := by
  obtain ⟨I, P', f', rfl, i, j⟩ := en_form h
  obtain ⟨s, P, u, f⟩ := s
  have o : x.isOra = false := by cases x <;> first | rfl | exact q.elim
  have same : Keeps (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩) (s, ⟨P, u, f⟩) ({ s with runs := I }, ⟨P', u, f'⟩) :=
    ⟨h, Less.refl _, Less.refl _⟩
  unfold Shell.serve
  rcases f with _ | f <;> rcases f' with _ | f' <;> try cases j
  swap
  · rw [if_pos (.inr rfl), if_pos (.inr rfl)]; exact cp_refused x fun _ => ⟨rfl, same⟩
  rw [if_neg (by simp [o]), if_neg (by simp [o]), Hop.via_bind, Hop.via_bind]
  have b : brought { s with runs := I } x = brought s x := by cases x <;> first | rfl | exact q.elim
  rw [b]
  refine cp_both _ fun l => ?_
  rw [spot_eq s I P P' u none none]
  cases Shell.spot ((s, ⟨P, u, none⟩) : Now (Tm W₀ lab σ)) l with
  | some y => exact cp_refused x fun _ => ⟨rfl, en_of (s := s) i rfl, Less.refl _, Less.refl _⟩
  | none =>
    have plain (p : X (Tm W₀ lab σ) (x.Reply × Rime.State (Tm W₀ lab σ))) (w : ∀ t : Now (Tm W₀ lab σ), work' x t =
        (fun r => (r.1, r.2, t.2)) <$> Shell.low (answer₁ x t.1)) (k : Party (Gm W₀ lab σ)) (hk : ∀ t, partyOf t x = k)
        (e : ∀ I, Rime.answer x { s with runs := I } = (fun r => (r.1, { r.2 with runs := I })) <$> p) :
        Cp g (fun r r' => r.1 = r'.1 ∧ Keeps (s, ⟨P, u, none⟩) ({ s with runs := I }, ⟨P', u, none⟩) r.2 r'.2)
          ((work' x (s, ⟨P, u, none⟩)).via K) ((work' x ({ s with runs := I }, ⟨P', u, none⟩)).via K) := by
      rw [w, w]
      simp only [answer₁, o, hk, Bool.false_eq_true, if_false]
      rw [e I, show Rime.answer x s = _ from e s.runs]
      simp only [Hop.via_map, low_map, Functor.map_map]
      exact cp_maps _ fun r => ⟨rfl, en_of (s := r.2) i rfl, fun _ _ h => h, fun _ _ h => h⟩
    cases x with
    | name p =>
      refine plain (Rime.answer (.name p) s) (fun _ => rfl) _ (fun _ => rfl) fun I => ?_
      simp only [Rime.answer]; split_ifs <;> rfl
    | recover k r =>
      refine plain (Rime.answer (.recover k r) s) (fun _ => rfl) _ (fun _ => rfl) fun I => ?_
      simp only [Rime.answer]; split
      · split_ifs
        · simp only [_root_.map_bind, Functor.map_map]
        · rfl
      · rfl
    | request n l y =>
      refine plain (Rime.answer (.request n l y) s) (fun _ => rfl) _ (fun _ => rfl) fun I => ?_
      simp only [Rime.answer]; split
      · rw [Functor.map_map]
      · rfl
    | start k =>
      obtain ⟨p, l, e⟩ := start_form s k
      simp only [work', answer₁, Call.isOra, Bool.false_eq_true, if_false]
      rw [e I (er_seats i).symm, show Rime.answer (.start k) s = _ from e s.runs rfl]
      simp only [Hop.via_map, low_map, Functor.map_map]
      refine (cp_same (Keygen.leaves_via _ (Keygen.leaves_via _ (Keygen.leaves_via _ l)))).map ?_
      rintro o _ ⟨rfl, n⟩
      refine ⟨rfl, ?_, mark_more n _ _ _, mark_more n _ _ _⟩
      simp only [en, er, List.map_append, show List.map _ s.runs = List.map _ I from i]
      split <;> split <;> rfl
    | _ => exact q.elim
end Rime.Shake.Identity.Token
