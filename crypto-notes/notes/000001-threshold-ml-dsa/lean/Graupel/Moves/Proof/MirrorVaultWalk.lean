import Graupel.Moves.Proof.MirrorVaultTouch
/-! # Across resharing: a step of signing over the hidden stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (go_bind go_map go_pure go_call hashes_bind stepWith_cases noDraw_step noDraw_stepWith)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## The fresh string -/
theorem fed_still (z : Seed) {p : Prog Q R α} (n : NoDraw p) : fed z p = p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact n.elim
  | ask x k ih => exact congrArg _ (funext fun r => ih r (n r))
theorem fed_bind (z : Seed) (p : Prog Q R α) (f : α → Prog Q R β) : fed z (p >>= f) = fed z p >>= fun a => fed z (f a) := by
  show fed z (p.bind f) = (fed z p).bind _
  induction p with
  | ret a => rfl
  | draw d k ih =>
    simp only [Prog.bind, fed]; split_ifs
    exacts [ih _, congrArg _ (funext ih)]
  | ask x k ih => exact congrArg _ (funext ih)
theorem fed_map (z : Seed) (f : α → β) (p : Prog Q R α) : fed z (f <$> p) = f <$> fed z p := fed_bind z p _
theorem fed_via (z : Seed) {f : (x : Q) → Prog Q' R' (R x)} (n : ∀ x, NoDraw (f x)) (p : Prog Q R α) : fed z (p.via f) = (fed z p).via f := by
  induction p with
  | ret a => rfl
  | draw d k ih =>
    simp only [Prog.via, fed]; split_ifs
    exacts [ih _, congrArg _ (funext ih)]
  | ask x k ih => exact (fed_bind z (f x) _).trans (by rw [fed_still z (n x)]; exact congrArg _ (funext ih))
theorem fed_step (z : Seed) (s : State E) (r x) : fed z (Graupel.step s r x) = stepWith s r x z := by
  rcases stepWith_cases s r x with ⟨t, e, rfl⟩ | ⟨h, e⟩
  · simp only [stepWith, Graupel.step, e]; split_ifs
    · exact (dif_pos rfl).trans (fed_still z fun _ _ _ => trivial)
    · rfl
  · rw [(e z).1]; exact fed_still z (noDraw_step s r h)

theorem served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  show (p.bind _).serve h s = (p.serve h s).bind _
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (bind_assoc (h x s) _ _).symm

/-! ## The trace only grows -/
variable {F : Prims E L kem.CT}
theorem leaves_go {P : α → Prop} (h : (x : Q) → σ → R x × σ) {p : Prog Q R α} (u : Leaves P p) : ∀ s, P (go h p s).1 := by
  induction p with
  | ret a => exact fun _ => u
  | draw d k ih => exact ih _ (u _)
  | ask x k ih => exact fun s => ih _ (u _) _
theorem serving_grows (handle s ek mark) (p : Reshare.Steps E L kem.CT α) : ∀ l : Trace E L,
    Leaves (fun r => l.hashed <:+ r.2.hashed ∧ l.strings <:+ r.2.strings) (p.serve (serving F handle s ek mark) l) := by
  induction p with
  | ret a => exact fun l => ⟨List.suffix_rfl, List.suffix_rfl⟩
  | draw q k ih => exact fun l b => ih b l
  | ask x k ih =>
    refine fun l => leaves_bind (P := fun r => l.hashed <:+ r.2.hashed ∧ l.strings <:+ r.2.strings) ?_ fun r u =>
      Wide.leaves_weak (ih r.1 r.2) fun _ v => ⟨u.1.trans v.1, u.2.trans v.2⟩
    cases x
    · exact leaves_map _ fun _ => ⟨List.suffix_rfl, List.suffix_rfl⟩
    · exact ⟨List.suffix_cons .., List.suffix_rfl⟩
    · refine leaves_map _ fun _ => ?_
      dsimp only; split
      exacts [⟨List.suffix_rfl, List.suffix_cons ..⟩, ⟨List.suffix_rfl, List.suffix_cons ..⟩, ⟨List.suffix_rfl, List.suffix_rfl⟩]
theorem alive_mono {l l' : Trace E L} {handle} (a : l'.Alive F handle) (s : l.hashed <:+ l'.hashed ∧ l.strings <:+ l'.strings) :
    l.Alive F handle :=
  ⟨fun x u y v => a.1 x (s.1.subset u) y (s.1.subset v), a.2.1.sublist s.2.sublist, fun h e view k u => a.2.2 h e view k (s.1.subset u)⟩

/-! ## One read -/
variable {G : World E L kem} {v₀ v : Vault L kem} {l : List (Mark L kem.CT)} {i : Seat L}
theorem ledger_sub (x y) {v v' : Vault L kem} : l ⊆ ledger F l v v' x y := List.subset_append_right ..
theorem ledger_new (x y) {v v' : Vault L kem} {new} (e : v'.log = new ++ v.log) {u} (m : u ∈ new) : .event u ∈ ledger F l v v' x y := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ?_)))
  rw [e, List.length_append, Nat.add_sub_cancel, List.take_left']; exacts [m, rfl]
theorem secret_twin (t : v₀.Twin v) (h k x) : G.D.secret v h k x = G.D.secret v₀ h k x := by
  unfold Data.secret
  simp only [tabled, means, secret, t.inside]
theorem keyed_twin (t : v₀.Twin v) (e : ∀ k x, v.shown k x = v₀.shown k x) : G.D.keyed v i = G.D.keyed v₀ i := by
  funext j y
  simp only [Data.keyed, Data.read, Data.known, t.label, t.hidden, t.ring, e, secret_twin t]
theorem shelf_sign (ek j y) : let k := (v.ring i).held j; let h := naming v i j
    let v' := if v.Hidden h then v.note (.used h k (.base y) true) else (v.note (.used h k (.base y) false)).note (.asked k (.base y))
    shelf F G.D.spot (.key i ek (.sign j y)) (v, l) = (G.D.keyed v i j y, v', ledger F l v v' (.key i ek (.sign j y)) (G.D.keyed v i j y)) := by
  intro k h v'
  have : eval G.D.spot (stores F (tabled call) (.key i ek (.sign j y)) v) = (G.D.keyed v i j y, v') := by
    have r : eval G.D.spot (supply (tabled call) i ek (.prf (.held j) k (.base y)) v) = (G.D.keyed v i j y, v') := by
      show Hop.eval _ (ite (v.Hidden h) _ _) = _
      by_cases c : v.Hidden h
      · rw [if_pos c, keyed_hidden c, eval_map]; simp only [v', if_pos c]; rfl
      · rw [if_neg c, keyed_known c, eval_map, Vault.ask, eval_map, Vault.shown_note fun _ _ _ q => (by cases q), Data.known]; simp only [v', if_neg c]
        cases v.shown k (.base y) <;> rfl
    refine (eval_map ..).trans ?_
    erw [eval_bind, r]
    refine Prod.ext rfl ?_
    simp only [v']; split_ifs <;> exact congrArg (fun g => { (_ : Vault L kem) with ring := g }) (update_eq_self i v.ring)
  simp only [shelf, this]

/-! ## The whole code -/
theorem walk (ek mark handle) {p : Graupel.Code E α} (n : NoDraw p) : ∀ (tr : Trace E L) v l, v₀.Twin v → (∀ k x, v.shown k x = v₀.shown k x) →
    let r := go (beneath G.F G.D.spot G.D.oracles) ((p.via signing).serve (serving G.F handle i ek mark) tr) (v, l)
    r.1.2.Alive G.F handle → r.1.1 = eval (G.code v₀ i) p ∧ r.1.2.hashed = (hashes (G.code v₀ i) p).map .inl ++ tr.hashed ∧
      r.1.2.strings = begun (G.code v₀ i) p ++ tr.strings ∧ v₀.Twin r.2.1 ∧ l ⊆ r.2.2 ∧
      (∀ j y, .prf j y ∈ asked (G.code v₀ i) p → Used r.2.2 v₀ i j y) ∧
      ∀ h k x, .used h k x true ∈ r.2.1.log → .used h k x true ∈ v.log ∨ ∃ j y, .prf j y ∈ asked (G.code v₀ i) p ∧
        h ∈ (v₀.label i (.held j)).filter v₀.Hidden ∧ k = (v₀.ring i).held j ∧ x = .base y := by
  induction p with
  | ret a => exact fun tr v l t _ _ => ⟨rfl, rfl, rfl, t, List.Subset.refl _, nofun, fun _ _ _ => .inl⟩
  | draw d k ih => exact n.elim
  | ask x k ih =>
    intro tr v l t e r alive
    have hs : hashes (G.code v₀ i) (.ask x k) = hashes (G.code v₀ i) (k (G.code v₀ i x)) ++ hashes (G.code v₀ i) (call x) := hashes_bind (call x) k
    have bg : begun (G.code v₀ i) (.ask x k) = begun (G.code v₀ i) (k (G.code v₀ i x)) ++ begun (G.code v₀ i) (call x) := List.filterMap_append
    have more {y} (u : y ∈ asked (G.code v₀ i) (k (G.code v₀ i x))) : y ∈ asked (G.code v₀ i) (.ask x k) := List.mem_append_left _ u
    rw [hs, bg, List.map_append, List.append_assoc, List.append_assoc]
    cases x with
    | oracle z =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ (n _) tr v l t e alive
      exact ⟨a1, a2, a3, a4, a5, fun j y u => a6 j y ((List.mem_append.1 u).resolve_right (by simp)),
        fun h k x u => (a7 h k x u).imp_right fun ⟨j, y, c, d⟩ => ⟨j, y, more c, d⟩⟩
    | hash z =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ (n _) { tr with hashed := .inl z :: tr.hashed } v l t e alive
      exact ⟨a1, a2, a3, a4, a5, fun j y u => a6 j y ((List.mem_append.1 u).resolve_right (by simp)),
        fun h k x u => (a7 h k x u).imp_right fun ⟨j, y, c, d⟩ => ⟨j, y, more c, d⟩⟩
    | prf j y =>
      let tr' : Trace E L := ⟨tr.hashed, begun (G.code v₀ i) (call (.prf j y)) ++ tr.strings⟩
      obtain ⟨d, first⟩ : ∃ d, serving G.F handle i ek mark (.key (.sign j y)) tr = (·, tr') <$>
          if tr'.Alive G.F handle then door (.key i ek (.sign j y)) else pure d := by
        rcases y with _ | _ | ⟨_, _, u, _⟩ <;> (try cases u) <;> exact ⟨_, rfl⟩
      have run : r = let s := go (beneath G.F G.D.spot G.D.oracles) (serving G.F handle i ek mark (.key (.sign j y)) tr) (v, l)
          go (beneath G.F G.D.spot G.D.oracles) (((k s.1.1).via signing).serve (serving G.F handle i ek mark) s.1.2) s.2 := go_bind ..
      rw [first, go_map] at run
      have ok : tr'.Alive G.F handle := alive_mono (run ▸ alive) (leaves_go _ (serving_grows ..) _)
      rw [if_pos ok] at run
      erw [go_call, beneath, shelf_sign, keyed_twin t e] at run
      have nm : naming v i j = naming v₀ i j := Option.some.inj (t.label i (.held j))
      rw [nm, t.ring, t.hidden] at run
      generalize hv : (if v₀.Hidden (naming v₀ i j) then _ else _ : Vault L kem) = v' at run
      have facts : v.Twin v' ∧ (∀ k x, v'.shown k x = v.shown k x) ∧ (∃ new, v'.log = new ++ v.log ∧
          .used (naming v₀ i j) ((v₀.ring i).held j) (.base y) (v₀.Hidden (naming v₀ i j)) ∈ new) ∧ ∀ h k x, .used h k x true ∈ v'.log →
          .used h k x true ∈ v.log ∨ h ∈ (v₀.label i (.held j)).filter v₀.Hidden ∧ k = (v₀.ring i).held j ∧ x = .base y := by
        subst hv; split_ifs with c
        · refine ⟨v.twin_note nofun, Vault.shown_note fun _ _ _ q => by cases q; exact t.hidden ▸ c, ⟨[_], rfl, by simp [c]⟩,
            fun h k x u => (List.mem_cons.1 u).symm.imp_right fun q => ?_⟩
          cases q; exact ⟨Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true c⟩, rfl, rfl⟩
        · refine ⟨.trans (v.twin_note ?_) (Vault.twin_note _ ?_), fun _ _ => .trans (Vault.shown_note ?_ ..) (Vault.shown_note ?_ ..),
            ⟨[_, _], rfl, by simp [c]⟩, fun h k x u => .inl (by simpa [Vault.note] using u)⟩ 
          exacts [nofun, nofun, nofun, fun _ _ _ q => by cases q]
      obtain ⟨f1, f2, ⟨new, f3, f4⟩, f5⟩ := facts
      clear_value r; subst run
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ (n _) tr' v' _ (t.trans f1) (fun k x => (f2 k x).trans (e k x)) alive
      refine ⟨a1, a2, a3, a4, List.Subset.trans (ledger_sub ..) a5, fun j' y' u => (List.mem_append.1 u).elim (a6 j' y') fun q => ?_,
        fun h k x u => (a7 h k x u).elim (fun u => (f5 h k x u).imp_right fun q => ⟨j, y, List.mem_append_right _ List.mem_cons_self, q⟩)
          fun ⟨j, y, c, d⟩ => .inr ⟨j, y, more c, d⟩⟩
      cases List.mem_singleton.1 q
      rintro _ ⟨⟩; exact a5 (ledger_new _ _ f3 f4)
theorem walks : Walks := fun _ _ _ G s i run x y z st act held alive => by
  let ek := (rolled s.g.log s.g.roll x).1
  have none : told x = ∅ := by
    rcases x with (_ | ⟨_, _, _ | _⟩ | _ | _ | _) | _ <;> first | rfl | skip
    · cases act
    · simp only [action] at act; split_ifs at act; cases act
  have code : fed z ((knowing G.F ek (s.g.core i)).step run x) =
      (fun r => (.inl r.1, { knowing G.F ek (s.g.core i) with held := some r.2 })) <$> (stepWith st run y z).via signing := by
    have act' : action (knowing G.F ek (s.g.core i)) x = some (.sign y) := act
    have held' : (knowing G.F ek (s.g.core i)).held = some st := held
    simp only [Core.step, act', held', Option.elim_some]
    rw [fed_map, fed_via z (fun x => by cases x <;> exact noDraw_call _), fed_step]
  have w := walk (G := G) (v₀ := s.v) (i := i) ek (s.g.marks.holds i) s.g.handle (noDraw_stepWith st run y z) s.g.trace s.v s.l (.refl _) fun _ _ => rfl
  have e : G.after s i run x z = let r := go (beneath G.F G.D.spot G.D.oracles) (((stepWith st run y z).via signing).serve
      (serving G.F s.g.handle i ek (s.g.marks.holds i)) s.g.trace) (s.v, s.l)
      (.inl r.1.1.1, s.stepped i run x z (.inl r.1.1.1) { knowing G.F ek (s.g.core i) with held := some r.1.1.2 } r.1.2 r.2.1 r.2.2) := by
    simp only [World.after]
    erw [code, none, Finset.toList_empty, served, go_map]
    rfl
  rw [e] at alive ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := w alive
  exact ⟨_, _, _, ⟨a2, a3, a4, a5, a6, a7⟩, by rw [← a1]⟩
end Graupel.Reshare.Moves.Mirror
