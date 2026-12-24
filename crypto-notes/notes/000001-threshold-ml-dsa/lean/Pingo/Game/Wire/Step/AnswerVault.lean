import Pingo.Game.Wire.Step.AnswerMid
import Pingo.Game.Wire.Step.AnswerReal
import Pingo.Game.Wire.Tables.Calls

/-! # Pingo: the view, the response and the parts in the mirror -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s s' : Mir Γ} {L L' : Rec Γ} {v : Vault Γ} {vw : Dig} {sc : Scene Γ} {T : Tapes Γ}

/-- What holds once the view is named. -/
structure On (X : Ctx Γ) (h : Ghost Γ) (c : Config (scheme Γ)) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (x : Pool Γ)
    (m : Place Γ → Roots Γ) (tr : Dig) (b : Serial) (v : Vault Γ) (vw : Dig) (sc : Scene Γ) (T : Tapes Γ) (s : Mir Γ) (L : Rec Γ) : Prop where
  mid : Mid X h c n Y j x m tr b s L v
  scene : s.ledger.scene vw = some sc
  bound : Bound s Y j x.pid b sc.ct
  tapes : s.truth.tapes = T
theorem alters (l : Ledger Γ) (y : Inner Γ) (t : Truth Γ) (no : ∀ pid b k j, y ≠ .leaf pid b k j) : Alters l y t t :=
  ⟨rfl, rfl, fun _ _ _ _ => .inl rfl, fun _ _ _ _ e => (no _ _ _ _ e).elim, fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl,
    fun _ _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ => .inl⟩

namespace On
variable (O : On X h c n Y j x m tr b v vw sc T s L)
include O
theorem step (ch : Change X.C (Late vw sc j) s L h s' L' h) (fine : ¬ s'.truth.bad) (tabs : Tabs X.g X.C X.p.key s' L')
    (book : s'.book = s.book) : On X h c n Y j x m tr b v vw sc T s' L' :=
  have hs := ch.legal.scene_later ch.suffix O.scene
  ⟨late O.mid ch fine tabs hs O.bound (by rw [book]) (by rw [book]) (by rw [book]) (by rw [book]) (by simp [O.scene]), hs,
    O.bound.frame ch, ch.tapes.trans O.tapes⟩

/-- One part. -/
theorem part {p : Slot Γ} (k : Keeps p) (new : ¬ s.ledger.Has (.part vw j p)) (act : Γ.Active b j → s.ledger.Has (.respond vw j)) :
    X.Tri (M.inner X.C X.p.key X.part (.part vw j p)) s L fun a s' L' => a = sc.partAt T Y vw (Γ.seat j b p) j ∧
      s'.ledger = ⟨.part vw j p, a⟩ :: s.ledger ∧ On X h c n Y j x m tr b v vw sc T s' L' := by
  refine .unbroken (fun nb => ?_) (Steady.inner ..)
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.part vw j p) := by
    refine ⟨new, k, sc, O.scene, O.bound.2, _, O.bound.1, act, fun cl clear => ?_⟩
    refine releasable X.row X.few O.mid.tabs O.mid.names (fun f => nb (.inl f)) O.scene O.bound.1 (fun i hi a => ?_) clear
    by_cases e : i = j
    · subst e; exact ⟨O.bound.2, act a⟩
    · obtain ⟨y, hy, bd, z, hz, r⟩ := O.mid.names.part vw i p (cl i hi e)
      obtain rfl : sc = y := Option.some.inj (O.scene.symm.trans hy)
      obtain rfl : (x.pid, b, Y) = z := Option.some.inj (O.bound.1.symm.trans hz)
      exact ⟨bd, r a⟩
  refine .inner_sure ok trivial (a := sc.partAt T Y vw (Γ.seat j b p) j) (t := s.truth) ?_ ⟨rfl, rfl, ?_⟩
  · simp only [Game.truth, O.scene, O.bound.1, O.tapes, Option.bind_some, Option.map_some, Option.elim_some]
  · exact O.step (.push _ O.mid.names.lawful ok (alters _ _ _ nofun) (by simp) List.suffix_rfl) O.mid.fine
      (O.mid.tabs.on_part rfl rfl rfl) rfl

/-- All parts. -/
theorem parts {r : Option (Vec 5 Fq)} (new : ∀ p, ¬ s.ledger.Has (.part vw j p)) (act : Γ.Active b j → s.ledger.Has (.respond vw j)) :
    X.Tri (do
      let l ← (List.finRange _).mapM fun p => if Keeps p then some <$> M.inner X.C X.p.key X.part (.part vw j p) else pure none
      pure (fun p : Slot Γ => l.getD p none, r)) s L fun a s' L' =>
      (fun p => if Keeps p then some (sc.partAt T Y vw (Γ.seat j b p) j) else none, r) = a ∧ Mid X h c n Y j x m tr b s' L' v := by
  refine .bind (.mapM_range (β := Option F) (fun i u s L => On X h c n Y j x m tr b v vw sc T s L ∧ (Γ.Active b j → s.ledger.Has (.respond vw j)) ∧
    (∀ p : Slot Γ, i ≤ p.val → ¬ s.ledger.Has (.part vw j p)) ∧
    ∀ p : Slot Γ, p.val < i → u p = if Keeps p then some (sc.partAt T Y vw (Γ.seat j b p) j) else none)
    (v := fun _ => none) ⟨O, act, fun p _ => new p, nofun⟩ ?_ ?_ fun p => by
      split_ifs; exacts [.fmap (Steady.inner ..), .pure _]) fun _ => .pure _
  · rintro i u s L ⟨O, act, new, val⟩
    have val' {a : Option F} (e : a = if Keeps i then some (sc.partAt T Y vw (Γ.seat j b i) j) else none) : ∀ p : Slot Γ, p.val < i + 1 →
        update u i a p = if Keeps p then some (sc.partAt T Y vw (Γ.seat j b p) j) else none := fun p lt => by
      by_cases q : p = i
      · subst q; rw [update_self, e]
      · rw [update_of_ne q, val p (by have := Fin.val_ne_of_ne q; omega)]
    split_ifs with k
    · refine .map ((O.part k (new i le_rfl) act).mono ?_)
      rintro a s' L' ⟨rfl, e, O'⟩
      refine ⟨O', fun a => e ▸ (act a).cons, fun p le => ?_, val' (if_pos k).symm⟩
      have : p ≠ i := fun q => by subst q; omega
      simpa [e, this] using new p (by omega)
    · exact .pure ⟨O, act, fun p le => new p (by omega), val' (if_neg k).symm⟩
  · rintro u s L ⟨O, -, -, val⟩
    refine .pure ⟨?_, O.mid⟩
    congr 1; funext p
    exact (val p p.2).symm.trans ((List.getD_eq_getElem (List.ofFn u) none (by simp)).trans (List.getElem_ofFn _)).symm

/-- The response. -/
theorem respond {p : Slot Γ} (mute : Mute s j sc.ct) (hp : (sc.item p).p = j) (own : s.ledger.Own x.pid b sc.ct sc.k j (sc.item p)) :
    X.Tri (M.inner X.C X.p.key X.part (.respond vw j)) s L fun a s' L' =>
      a = responseAt T Y j vw b (lockOn X.g T Y j vw b) ((v.att b sc.k).elim 0 (·.nonce)) (sc.item p).P.c
        (X.part (Y.S j) (Y.team b)).share ∧
      s'.ledger = ⟨.respond vw j, a⟩ :: s.ledger ∧ On X h c n Y j x m tr b v vw sc T s' L' := by
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.respond vw j) :=
    ⟨sc, O.scene, fun y z hz e => (mute y z hz e).1, _, O.bound.1, p, hp, own⟩
  obtain ⟨⟨w, o, -, sco, -⟩, -⟩ := own
  have alt (u : Vec 5 Fq) : Alters s.ledger (.respond vw j) s.truth
      { s.truth with lock := fun v j' => if (v, j') = (vw, j) then some u else s.truth.lock v j' } :=
    { alters s.ledger (.respond vw j) s.truth nofun with
      lock := fun v j' => by
        by_cases e : (v, j') = (vw, j)
        · cases e; exact .inr rfl
        · exact .inl (if_neg e) }
  obtain rfl := O.tapes
  refine .inner ok ?_
  unfold M.truth
  simp only [O.scene, O.bound.1, Option.bind_some, Option.map_some, Option.elim_some]
  refine .get_seq ?_
  rw [sco, ← O.mid.vault.1]
  split_ifs with k
  · refine .bind (.mint O.mid.fine (.alter_seq (.pure ⟨?_, rfl, ?_⟩))) fun _ => .seq (.alter fun _ => ⟨rfl, rfl, id⟩) fun _ => inferInstance
    · rw [lockOn_pos k]; rfl
    · exact O.step (.push _ O.mid.names.lawful ok (alt _) (by simp) (List.suffix_cons _ _)) O.mid.fine
        (O.mid.tabs.on_lock O.mid.names.legal ok O.scene O.bound.1 k rfl rfl rfl) rfl
  · refine .after rfl (.alter_seq (.pure ⟨?_, rfl, ?_⟩))
    · rw [lockOn_neg k]; rfl
    · exact O.step (.push _ O.mid.names.lawful ok (alt _) (by simp) List.suffix_rfl) O.mid.fine
        (O.mid.tabs.on_respond O.scene O.bound.1 k rfl rfl rfl) rfl

/-- The response, if the signer is active, and the parts. -/
theorem rest {cc} (mute : Mute s j sc.ct) (own : Γ.Active b j → ∃ p, (sc.item p).p = j ∧ (sc.item p).P.c = cc ∧
      s.ledger.Own x.pid b sc.ct sc.k j (sc.item p)) :
    X.Tri (do
      let r ← if Γ.Active b j then some <$> M.inner X.C X.p.key X.part (.respond vw j) else pure none
      let l ← (List.finRange _).mapM fun p => if Keeps p then some <$> M.inner X.C X.p.key X.part (.part vw j p) else pure none
      pure (fun p : Slot Γ => l.getD p none, r)) s L fun a s' L' =>
      (fun p => if Keeps p then some (sc.partAt T Y vw (Γ.seat j b p) j) else none,
        if Γ.Active b j then some (responseAt T Y j vw b (lockOn X.g T Y j vw b) ((v.att b sc.k).elim 0 (·.nonce)) cc
          (X.part (Y.S j) (Y.team b)).share) else none) = a ∧ Mid X h c n Y j x m tr b s' L' v := by
  have no := (mute vw sc O.scene rfl).2
  dsimp only
  split_ifs with a
  · obtain ⟨p, hp, rfl, own'⟩ := own a
    refine .bind (.map ((O.respond mute hp own').mono ?_)) fun _ => .seq (.maps (fun p => by
      split_ifs; exacts [.fmap (Steady.inner ..), .pure _]) _) fun _ => .pure _
    rintro r s' L' ⟨rfl, e, O'⟩
    exact O'.parts (fun p => by simpa [e] using no p) fun _ => by simp [e]
  · exact .after rfl (O.parts no fun a' => (a a').elim)
end On

theorem steady_rest {r : M Γ (Option (Vec 5 Fq))} (st : Steady r) {P : Prop} [Decidable P] : Steady (do
    let r ← if P then r else pure none
    let l ← (List.finRange _).mapM fun p => if Keeps p then some <$> M.inner X.C X.p.key X.part (.part vw j p) else pure none
    pure (fun p : Slot Γ => l.getD p none, r) : M Γ _) := by
  have : Steady ((List.finRange _).mapM fun p : Slot Γ =>
      if Keeps p then some <$> M.inner X.C X.p.key X.part (.part vw j p) else pure none : M Γ _) := .maps (fun p => by
    split_ifs; exacts [.fmap (Steady.inner ..), .pure _]) _
  dsimp only
  split_ifs
  exacts [.seq st fun _ => .seq this fun _ => .pure _, .seq (.pure _) fun _ => .seq this fun _ => .pure _]

/-- The vault of the mirror in the step Answer. -/
theorem vault (M₀ : Mid X h c n Y j x m tr b s L v) {u : View Γ} {γ item cc y z msg} (B : Bound s Y j x.pid b u.ct)
    (mute : Mute s j u.ct) (lt : u.k < Y.size) (win : Passes x b u.k u.o) (S : Shown L Y x.pid tr m b u vw γ item)
    (own : Γ.Active b j → ∃ p, (item p).p = j ∧ (item p).P.c = cc ∧ s.ledger.Own x.pid b u.ct u.k j (item p)) :
    X.Tri (M.vault X.C X.p.key X.part Y j y z msg (.answer vw u.ct b u.k cc γ item)) s L fun a s' L' =>
      (fun p => if Keeps p then some (Scene.partAt s.truth.tapes Y ⟨u.ct, u.k, γ, item⟩ vw (Γ.seat j b p) j) else none,
        if Γ.Active b j then some (responseAt s.truth.tapes Y j vw b (lockOn X.g s.truth.tapes Y j vw b) ((v.att b u.k).elim 0 (·.nonce)) cc
          (X.part (Y.S j) (Y.team b)).share) else none) = a ∧ Mid X h c n Y j x m tr b s' L' v := by
  refine .unbroken (fun nb => ?_) (Steady.vault ..)
  have P := plain M₀.tabs fun f => nb (.inl f)
  obtain ⟨mu, cm, d, e⟩ := content M₀ B
  have w := M₀.names.lawful
  unfold M.vault
  refine .book_seq ?_
  dsimp only
  by_cases seen : s.book.viewed vw
  · -- the view is known
    rw [if_neg (not_not.2 seen)]
    obtain ⟨sc, hs⟩ := Option.ne_none_iff_exists'.1 ((M₀.names.viewed vw).1.1 seen)
    obtain ⟨_, -, u', _, _, hv, uc, uk, -, -, -, -, it⟩ := (M₀.names.viewed vw).2 sc hs
    obtain ⟨rfl, rfl⟩ := P.view S.view hv
    obtain rfl : item = sc.item := funext fun p => (P.reads (S.item p).1 (it p).1).2
    have eq : sc = ⟨u.ct, u.k, sc.γ, sc.item⟩ := by rw [uc, uk]
    rw [← eq]; rw [uc] at B mute own; rw [uk] at own ⊢
    have ch : Change X.C (Late vw sc j) s L h { s with book := { s.book with viewed := fun c => s.book.viewed c ∨ c = vw } } L h :=
      .book w (viewed := fun c => ⟨.inl, fun q => q.imp_right fun q => ⟨sc, by simp [q]⟩⟩)
    exact .change_seq (On.rest ⟨late M₀ ch M₀.fine (M₀.tabs.alike rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl) hs B
      rfl rfl rfl rfl (by simp [hs]), hs, B, rfl⟩ mute own)
  · -- the view is new
    rw [if_pos seen]
    have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.view vw ⟨u.ct, u.k, γ, item⟩) :=
      ⟨not_not.1 (mt (M₀.names.viewed vw).1.2 seen), _, B.1, lt, fun p =>
        have := P.reads_on (S.item p).1 M₀.own.2.2.2.2.2.2.1 e; ⟨this.2.1, _, this.2.2.1⟩⟩
    refine .after (M.run_sure _ _ ok trivial rfl) (.bind (.again (P := onLock vw) M₀.tabs.once fun s₂ R => ?_)
      fun _ => .seq inferInstance fun _ => steady_rest (.fmap (Steady.inner ..)))
    have c₁ : Change X.C (· = .call (.view vw ⟨u.ct, u.k, γ, item⟩)) s L h _ L h :=
      .push () w ok (alters _ _ _ nofun) (.inr rfl) List.suffix_rfl
    have c₂ := c₁.trans (.quiet (R.quiet L) c₁.lawful)
    have c₃ : Change X.C _ s L h { s₂ with book := { s₂.book with viewed := fun c => s₂.book.viewed c ∨ c = vw } } L h :=
      c₂.trans (.book c₂.lawful (viewed := fun c => ⟨.inl, fun q => q.imp_right fun q => by rw [q]; exact ⟨_, rfl⟩⟩))
    have hs : s₂.ledger.scene vw = some ⟨u.ct, u.k, γ, item⟩ := by rw [(R.quiet L).scene]; simp
    refine .change_seq (On.rest (sc := ⟨u.ct, u.k, γ, item⟩) ⟨late M₀ (c₃.mono fun _ => .inl) R.fine
      ((M₀.tabs.on_view M₀.names.legal ok (by rfl) (by rfl) (by rfl) R).alike rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl) hs B
      ?_ ?_ ?_ ?_ fun _ => ⟨.inr rfl, u, rfl, rfl, win, S⟩, hs, B.frame c₃, c₃.tapes⟩ (mute.frame c₃)
      fun a => (own a).imp fun p q => ⟨q.1, q.2.1, c₃.legal.own_later c₃.suffix q.2.2⟩)
    all_goals dsimp only; rw [R.book]
end Pingo.Game.Answer
