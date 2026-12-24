import Refine.Nilas.Proof.Game.Frames
/-! # The moves that run no step of a party: oracle calls, other signatures and corruptions -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)

theorem follows_point (x : Nilas.Point Bytes Y.row.b) : Follows C g a ps (.point x) := fun s t m r => by
  have e1 : onCode C g a (.point x) s = PMF.pure (g x, s) := rfl
  have e2 : onModel g a (keysOf ps) (.point x) (t, m) = PMF.pure (g x, t, m) := PMF.pure_map _ _
  rw [e1, e2]; exact Coupled.pure ⟨rfl, r⟩

theorem keysOf_get (p : ℕ) : (keysOf ps)[p]? = ps[p]?.map fun x => (x.key, x.kept) := List.getElem?_map
/-- The law of a signature in the model's game. -/
theorem fixed_signBy (good : Good C g a ps) {p : ℕ} {x : Party} (hx : ps[p]? = some x) (m : Bytes) :
    Common.fixed g ((Nilas.signBy Y.P Y.I p m).via (Nilas.signing Y.P Y.I (keysOf ps))) =
      (unif Coins).map fun rnd => x.id.bind fun i =>
        ((C.O g a).sign Y.set (bytes i.secret.val) m rnd).map (List.ofFn rnd ++ ·) := by
  show Common.fixed g (Prog.bind (Nilas.signing Y.P Y.I (keysOf ps) (.inr (p, m))) .ret) = _
  rw [fixed_bind]
  refine (PMF.bind_pure _).trans ?_
  simp only [Nilas.signing, keysOf_get, hx, Option.map_some]
  refine congrArg (PMF.bind _) (funext fun rnd => ?_)
  obtain ⟨seed, lasting, _ | i⟩ := x
  · rfl
  · show Common.fixed g (Prog.via Nilas.hashH (Prog.bind (Y.K.sign (bytes i.secret.val) m rnd) _)) = _
    rw [via_bind, fixed_bind, show Common.fixed g (Prog.via Nilas.hashH (Y.K.sign (bytes i.secret.val) m rnd)) = _ from
      (good _ (List.mem_of_getElem? hx) i rfl).2.2 m rnd, PMF.pure_bind]
    rfl

theorem fix_head {n : ℕ} (f : Fin n → Fin 256) (y : Bytes) : fix n (List.ofFn f ++ y) = f := funext fun i => by
  rw [fix, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt)]
  exact congrFun (fix_ofFn f) i
theorem signed_eq (t : NotesE) (p : ℕ) (rnd : Coins) (σ : Bytes) :
    t.signed p (List.ofFn rnd ++ σ) = (σ, { t with coins := (p, rnd) :: t.coins }) := by
  rw [NotesE.signed, fix_head, List.drop_left' List.length_ofFn]
theorem follows_other (H : Claim) (good : Good C g a ps) (p : ℕ) (ctx M : Slice U8) : Follows C g a ps (.other p ctx M) := by
  intro s t m r
  have model : onModel g a (keysOf ps) (.other p ctx M) (t, m) = (Common.fixed g ((Nilas.host Y.P Y.I a
      (.other p (bytes ctx.val) (bytes M.val)) m).via (Nilas.signing Y.P Y.I (keysOf ps)))).bind
      fun w => PMF.pure (w.1.map fun v => (t.signed p v).1, w.1.elim t fun v => (t.signed p v).2, w.2) :=
    (below_ask g a (keysOf ps) _ _ m).trans (congrArg _ (funext fun ⟨v, _⟩ => by cases v <;> exact below_pure ..))
  rw [model]
  simp only [onCode, host, Nilas.host, r.keys, r.parties, r.corrupt, keysOf_get]
  rcases hx : ps[p]? with _ | x
  · exact (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, r⟩
  have signed : Common.fixed g (Prog.via (Nilas.signing Y.P Y.I (keysOf ps)) ((·, m) <$> Nilas.signBy Y.P Y.I p
      (Nilas.formatted (bytes ctx.val) (bytes M.val)))) = (unif Coins).map fun rnd => (x.id.bind fun i =>
        ((C.O g a).sign Y.set (bytes i.secret.val) (Nilas.formatted (bytes ctx.val) (bytes M.val)) rnd).map
          (List.ofFn rnd ++ ·), m) := by
    refine (congrArg (Common.fixed g) (via_bind ..)).trans ((fixed_bind ..).trans ?_)
    rw [fixed_signBy C g a ps good hx, PMF.bind_map]; rfl
  simp only [Option.map_some]
  obtain ⟨seed, lasting, _ | i⟩ := x
  · dsimp only
    split
    · rw [signed, PMF.bind_map]
      exact coupled_right _ fun _ => Coupled.pure ⟨rfl, r⟩
    · exact (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, r⟩
  dsimp only
  have spec := fun rnd => WP.spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 0 Y.P
    ⟨0, 0, 0, []⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.X (C.O g a)) i ctx M (arr 32#usize rnd) (C.runs g a).1)
  have hs : i.set = Y.ids := (good _ (List.mem_of_getElem? hx) i rfl).1
  by_cases c : p ∉ m.corrupt ∧ ¬ Nilas.Reserved Y.T (bytes ctx.val) (bytes M.val)
  swap
  · rw [if_neg c, if_neg fun h => c ⟨h.1, h.2.2⟩]; exact (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, r⟩
  rw [if_pos c]
  show Coupled _ 1 0 ((unif Coins).bind fun rnd => PMF.pure _) _
  by_cases l : ctx.val.length ≤ 255
  · rw [if_pos ⟨c.1, by rwa [bytes_length], c.2⟩, signed, PMF.bind_map]
    refine coupled_each _ fun rnd => ?_
    obtain ⟨v, e, post⟩ := spec rnd
    rw [value_ok e]
    rw [if_pos l, hs, show Rust.fixed 32 (arr 32#usize rnd).val = rnd from fixed_arr 32#usize _] at post
    simp only [comp, Option.bind_some]
    revert post
    cases (C.O g a).sign (setNo Y.ids) (bytes i.secret.val) _ rnd <;> cases v <;> intro post <;> try exact post.elim
    · exact Coupled.pure ⟨rfl, r⟩
    · simp only [Option.map_some, Option.elim_some, signed_eq]
      exact Coupled.pure ⟨congrArg some post, r.sound, r.keys, rfl, r.noted, r.next, r.counted, r.log, r.runs, rfl,
        congrArg _ r.coins⟩
  · rw [if_neg fun h => l (by simpa only [bytes_length] using h.2.1)]
    refine coupled_left _ fun rnd => ?_
    obtain ⟨v, e, post⟩ := spec rnd
    rw [value_ok e]
    rw [if_neg l] at post
    cases v
    · exact post.elim
    · exact (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, r⟩

theorem shown_eq {O : Oracles} {s : State} {t : NotesE} {m : Nilas.State Y.P Y.I} (r : Rel O ps s t m) (p : ℕ) (l : List ℕ) :
    (l.filterMap fun ℓ => ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)) = List.zipWith NoteE.drawn
      (l.filterMap fun ℓ => (t.runs ℓ).filter (·.p = p)) (l.filterMap fun ℓ => (m.runs ℓ).filter (·.p = p)) := by
  induction l with
  | nil => rfl
  | cons ℓ l ih =>
    have h := r.runs ℓ
    simp only [List.filterMap_cons]
    rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : t.runs ℓ with _ | y <;> rcases e3 : m.runs ℓ with _ | z <;>
      rw [e1, e2, e3] at h <;> try exact h.elim
    · exact ih
    · have h' : RunRel O ps x y z := h
      by_cases c : x.p = p
      · simp [Option.filter_some, c, h'.1, h'.2.1, ih, h'.2.2.2.1.2.2.2.1]
      · simp [Option.filter_some, c, h'.1, h'.2.1, ih]

theorem follows_corrupt (p : ℕ) : Follows C g a ps (.corrupt p) := fun s t m r => by
  have seq : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β), p >>= f = p.bind f := fun _ _ => rfl
  simp only [onCode, onModel, host, early, ask, call, seq, Prog.bind, Prog.serve, Nilas.host, r.keys, r.parties, keysOf_get]
  cases ps[p]? with
  | none => exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, r⟩
  | some k =>
    refine (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨?_, r.sound, rfl, congrArg _ r.corrupt, congrArg _ r.noted,
      r.next, r.counted, r.log, r.runs, rfl, r.coins⟩
    dsimp only
    rw [shown_eq ps r, r.next, r.counted, r.coins]
end Refine.Nilas.Code
