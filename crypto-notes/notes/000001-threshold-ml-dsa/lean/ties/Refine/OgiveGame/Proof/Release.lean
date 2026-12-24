import Refine.OgiveGame.Proof.Release.Step
/-! # Release -/
noncomputable section
namespace Refine.Ogive.Play.Release.Three
open Classical Function Common
open Common.Hop
open Rust (le)
open _root_.Ogive (Hash Key Counts Word below)
open Single Play.Three
variable {Y : Play.Three.Setup} {i : Y.Party} {W : World Y} {φ : Fns} {T : Keeper} {k : Kept Y} {l : Listing} {rest : List Listing} {b : Bytes}

/-- A request that passes is well formed. -/
theorem formed (h : Holds W i T k) (m : l ∈ T.lists) {y} (e : releaseStep φ b { T with lists := rest } l = .ok y) :
    ∃ told, Asks (Y := Y) 1 l.stage.places.length (.release (num b 16 1) told) (b.drop 16) := by
  simp only [releaseStep, bind_ok, need_ok] at e
  obtain ⟨_, -, -, len, -, fit, _, cl, -⟩ := e
  obtain ⟨d, ⟨pid, mu, places, pb, phase⟩, P, -, -, -, -, -, -, -, -, -, -, -, more⟩ := h.lists l m
  cases phase with
  | listed => exact absurd (more.1.symm.trans fit.2.1) (by simp)
  | released => exact absurd (more.1.symm.trans fit.2.1) (by simp)
  | scored =>
    have s : l.stage.places.length ≤ 64 := by rw [more.2.2.2.2.2.2.2.1, List.length_map]; exact more.2.2.2.2.2.2.1
    obtain ⟨told, a, c⟩ := Scores.claim_told (Y := Y) s cl (by rw [h.signer.1]; rfl)
    exact ⟨told, rfl, num_lt .., a, by rw [← c]; exact (split_byte len).2⟩
set_option maxRecDepth 4000 in
theorem release_step (hφ : Reads φ 1 W.g) (h : Holds W i T k) (t : Tidy T) {id} (e : takeOut T.lists (·.id = id) = some (l, rest))
    (hb : 16 ≤ b.length) {q} (eq : T.pool l.pool = .ok q) {m : ℕ} {told : Counts Y.Γ}
    (ask : Asks 1 l.stage.places.length (.release m told) (b.drop 16)) :
    let r := eval W.g (Ogive.Three.release W.a.2 W.s i k (hashOf l.d1) m told)
    (r.1 = none ∧ (∀ y, releaseStep φ b { T with lists := rest } l ≠ .ok y) ∧ Holds W i { T with lists := rest } r.2) ∨
    ∃ z l', r.1 = some z ∧ bareL l' = { bareL l with last := .released, stage := noted [] l.stage.places[m - 1]! } ∧
      let T' := { T with lists := rest ++ [l'] }
      releaseStep φ b { T with lists := rest } l =
        .ok (T', pack 20 (vals z.1) ++ (partners .three T.pools[q]!.p).flatMap (bits <| z.2 <| .ofNat 3 ·)) ∧ Holds W i T' r.2 := by
  obtain ⟨mem, sub, ne, -⟩ := taken t e
  obtain ⟨d, ⟨pid, mu, places, pb, phase⟩, P, e1, e2, e3, has, h1, h2, h3, att, set, sl, ch, more⟩ := h.lists l mem
  have rest' := rest_holds h sub (d := d) fun y my => e2 ▸ ne y my
  obtain ⟨hk, hd, ht⟩ := asks_release ask
  have len : 17 ≤ b.length := by
    have := congrArg List.length ask.2.2.2; rw [List.length_drop, List.length_append, Rust.le_length] at this; omega
  have p := has.at t.base.ids eq
  have eq' : ({ T with lists := rest } : Keeper).pool l.pool = .ok q := eq
  have no (c : ¬ (l.last = .tested ∧ 1 ≤ m ∧ m ≤ l.stage.places.length)) (y) : releaseStep φ b { T with lists := rest } l ≠ .ok y := fun a => by
    simp only [releaseStep, bind_ok, need_ok, hk] at a
    obtain ⟨_, -, -, -, -, fit, -⟩ := a
    exact c fit.2
  rw [e1, hashOf_bits]
  simp only [Ogive.Three.release, Scores.ev_orElse, eval_optionBind, Scores.ev_need, e3, has.1, Option.bind_some]
  cases phase with
  | listed => exact .inl ⟨rfl, no fun c => absurd (more.1.symm.trans c.1) (by simp), rest' none⟩
  | released => exact .inl ⟨rfl, no fun c => absurd (more.1.symm.trans c.1) (by simp), rest' none⟩
  | scored coin d₂ d' done st =>
    obtain ⟨last, -, -, -, sd, spb, s64, pl, picks, at', kits, os, zero, -⟩ := more
    have ls : l.stage.places.length = st.places.length := by rw [pl, List.length_map]
    simp only [eval_optionBind, Scores.ev_test, Scores.ev_need]
    by_cases m1 : 1 ≤ m
    swap; · rw [if_neg m1]; exact .inl ⟨rfl, no fun c => m1 c.2.1, rest' none⟩
    by_cases m2 : m ≤ st.places.length
    swap; · rw [if_pos m1, List.getElem?_eq_none (by omega)]; exact .inl ⟨rfl, no fun c => m2 (ls ▸ c.2.2), rest' none⟩
    have lt : m - 1 < st.places.length := by omega
    rw [ls] at ht hd ask
    obtain ⟨e', c1, c2⟩ := Scores.claim_same hφ (⟨sd, ⟨s64, ls⟩, kits, os, zero⟩ : Scores.StageIs W.g pid P l.stage d' st) told ht
      (fun e => if e.val + 1 = m then 1 else 0) m2
    rw [show (fun e : Fin 64 => if e.val + 1 = m then (1 : ZMod 2) else 0) = fun e => if e = ⟨m - 1, by omega⟩ then 1 else 0 from
      funext fun e => by simp only [Fin.ext_iff, show e.val + 1 = m ↔ e.val = m - 1 by omega], wordNat_single] at c2
    have place : l.stage.places[m - 1]! = st.places[m - 1].1 := by rw [pl, getElem!_pos _ _ (by simpa using lt), List.getElem_map]
    have pick : (l.stage.picks[m - 1]!).c = st.places[m - 1].2.2.c := by
      have a := picks.length_eq
      rw [List.length_map] at a
      have := (List.forall₂_iff_get.1 picks).2 (m - 1) (by omega) (by simpa using lt)
      rw [getElem!_pos _ _ (by omega)]
      simpa using this.2.1
    rw [if_pos m1, List.getElem?_eq_getElem lt]
    simp only [Option.bind_some, eval_optionBind, c1, Scores.ev_up, eval_bind, eval_pure, Scores.ev_H, Scores.ev_F, Option.elim]
    set lb := W.g (.inr (.inl (.call e' m))) with elb
    set pb' := W.g (.inr (.inl (.asked pb (.release m told)))) with epb
    set sealed := eval W.g (Ogive.Three.sealOf P.S P.p lb)
    have a1 : φ.H .three "call" [bits e', le 2 m] = bits lb := hφ.1 (.call e' m) (by omega)
    have a2 : asked φ (bits pb) b = bits pb' := by
      rw [← List.take_append_drop 16 b]; exact hφ.1 (.asked pb _) _ _ _ s64 (by simp; omega) ask
    have a3 : sealing φ (bits pb') (i + 1) (bits sealed) = vals (W.g (.inr (.inl (.mask pb' i sealed)))) := hφ.1 (.mask pb' i sealed)
    refine .inr ⟨_, { l with last := .released, stage := { Stage.new (bits pb') with d := bits lb, sealed := bits sealed, called := l.stage.places[m - 1]! } },
      rfl, rfl, ?_, snoc_holds (rest' _) ⟨d, ⟨pid, mu, places, pb', .released sealed st.places[m - 1].1⟩, P, e1, e2, update_self ..,
        has, h1, h2, h3, att, set, sl, ch, rfl, rfl, place, rfl⟩⟩
    have form : T.s.g.τ.form = .three ∧ T.s.g.τ.row = Y.ρ := by rw [h.signer.1]; exact ⟨rfl, rfl⟩
    simp only [releaseStep, eq', bind, Except.bind, need, if_pos len, hk, form.1, form.2, last, m1, ls, m2, and_self, if_true, hd, p.set.2.2.2.1, c2,
      a1, spb, a2, h.signer.2.1, pure, Except.pure]
    rw [← p.set.2.2.2.1, seal_is hφ h.signer.2.2.1 p, covers_are hφ h.signer.2.2.1 p, a3,
      coded_is hφ p lb pick (place ▸ nonces p att set (at' _ (List.getElem_mem lt))), plus_vals]
    rfl

theorem same_release (b : Bytes) : Play.Three.Same (.release b) := by
  intro Y K g a x fit drawn s n σ i R hi z y
  have h := R.holds i hi
  have t := R.tidy i
  have ey {r} (p : (s.keepers i).onList b (releaseStep (K.φ g 1) b) = r) : @Request.run (shake g) (K.φ g) (s.keepers i) (.release b) = said r :=
    congrArg said p
  have ez : z = eval g ((after a n.t i (bare (s.keepers i)) (.release b)).serve (handler a x) σ) := by rw [← R.notes i]; rfl
  simp only [after] at ez
  rcases both_split Bytes (Listing × ℕ × ℕ × Counts Y.Γ) (s.keepers i) b with ⟨p, q⟩ | ⟨hb, l, rest, e, p, q⟩
  · obtain ⟨w, p⟩ := p (releaseStep (K.φ g 1) b)
    obtain ⟨w', q⟩ := q _
    exact ends R _ (ey p) (by rw [ez, q]; rfl) (.inl ⟨rfl, h⟩)
  replace p := p (releaseStep (K.φ g 1) b)
  obtain ⟨_, _, _, -, -, -, hp, -⟩ := h.lists l (taken t e).1
  obtain ⟨u, eu⟩ := hp.found
  obtain ⟨all, key, -⟩ := R.keyed eu
  rw [q, pool_bare, show ({ s.keepers i with lists := rest } : Keeper).pool (bareL l).pool = .ok u from eu] at ez
  cases c : anyOf fun r : ℕ × Counts Y.Γ => Asks 1 l.stage.places.length (.release r.1 r.2) (b.drop 16) with
  | none =>
    obtain ⟨w, p'⟩ := refuses (left := { s.keepers i with lists := rest }) (z := releaseStep (K.φ g 1) b { s.keepers i with lists := rest } l)
      fun y k => (formed h (taken t e).1 k).elim fun told => anyOf_none c (_, told)
    erw [c] at ez
    exact ends R _ (ey (p.trans p')) ez (.inl ⟨rfl, less_holds h (taken t e).2.1⟩)
  | some mv =>
    obtain ⟨m, told⟩ := mv
    have ask := anyOf_some (p := fun r : ℕ × Counts Y.Γ => Asks 1 l.stage.places.length (.release r.1 r.2) (b.drop 16)) c
    have r := ev_reply g (handler a x) (bare { s.keepers i with lists := rest }) (.release i (hashOf l.d1) m told) id
      (fun z => let N := bare { s.keepers i with lists := rest }
        (pack 20 (vals z.1) ++ (partners .three N.pools[u]!.p).flatMap (bits <| z.2 <| .ofNat 3 ·),
          { N with lists := N.lists ++ [{ bareL l with last := .released, stage := noted [] l.stage.places[m - 1]! }] })) σ
      (move (.release i (hashOf l.d1) m told)) (ev_send ..)
    have step := release_step (K.reads g 1 drawn) h t e hb eu ask
    have em : eval g (handler a x (.inr (.release i (hashOf l.d1) m told)) σ) = (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 }))
        (eval g (Ogive.Three.release a.2 (σ.key.getD 0) i (σ.keepers i) (hashOf l.d1) m told)) := by
      simp only [handler, Ogive.Three.answer, key, Option.elim, Option.getD_some]; exact key ▸ Play.Three.ev_at ..
    rw [em] at r
    erw [c] at ez
    replace ez := ez.trans r
    simp only [id, bare_at] at ez
    rcases step with ⟨v, k, hh⟩ | ⟨o, l', v, el, k, hh⟩ <;> erw [v] at ez
    · obtain ⟨w, p'⟩ := refuses (left := { s.keepers i with lists := rest }) k
      exact ends R _ (ey (p.trans p')) ez (.inr ⟨_, rfl, hh⟩)
    · rw [k] at p
      have eb : bare { s.keepers i with lists := rest ++ [l'] } = { bare { s.keepers i with lists := rest } with lists := rest.map bareL ++
          [{ bareL l with last := .released, stage := noted [] l.stage.places[m - 1]! }] } := by rw [← el]; simp only [bare, List.map_append]; rfl
      exact ends R _ (ey p) (ez.trans (by dsimp only [outcome]; rw [eb]; rfl)) (.inr ⟨_, rfl, hh⟩)
end Refine.Ogive.Play.Release.Three
