import Refine.GlazeLasting.Proof.History
import Refine.GlazeLasting.Statement.Written
/-! # Marks reach the disk before a verdict shows: the proofs -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Marked
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open Aeneas.Std.WP
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Words64 Runs cshake)
open GlazeJoined (setting keyOf)
open GlazeLasting.Sign.Rules (sure_ok draw_ok pure_ok throw_ok need_ok orElse_ok test_ok ran_some some_ran)

theorem admits_owed {l : Loaded} (h : l.owed) (load set) : l.admits load set = .error (if load = l.load then .Unwritten else .Task) := by
  by_cases e : load = l.load <;> simp [Loaded.admits, need, h, e, Bind.bind, Except.bind]
theorem start_owed [Ext] {Γ κ} {l l' : Loaded} (h : l.owed) (h' : l'.owed) (n : names l = names l') (a t c u) :
    ∃ e, Pool.start Γ κ l a t c u = .error e ∧ Pool.start Γ κ l' a t c u = .error e := by
  obtain ⟨n1, n2, -⟩ : l.store.name = l'.store.name ∧ l.keys = l'.keys ∧ l.load = l'.load := by simpa [names] using n
  unfold Pool.start
  rw [admits_owed h, admits_owed h', n1, n2, if_pos rfl, if_pos rfl]
  simp only [need, Bind.bind, Except.bind]
  repeat' split
  all_goals exact ⟨_, rfl, rfl⟩
theorem stored_owed {O : Relation.Fns} {s s' : Signer O.Part} {l l' : Loaded} (h : l.owed) (h' : l'.owed) (f : s.face = s'.face) (n : names l = names l') (e g e' g') :
    ∃ x, s.stored l e g = some (.error x, s, l) ∧ s'.stored l' e' g' = some (.error x, s', l') := by
  have n3 : l.load = l'.load := congrArg (·.2.2) n
  unfold Signer.stored
  rcases hp : s.pool with _ | p <;> rcases hp' : s'.pool with _ | p' <;> simp only [Signer.face, hp, hp', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at f
  · exact ⟨_, rfl, rfl⟩
  · simp only [admits_owed h, admits_owed h', f.1, n3]
    split_ifs <;> exact ⟨_, rfl, rfl⟩

theorem unshown : Unshown := by
  intro _ H S C O Γ κ s s' l l' c h h' f n
  have st {e g e' g'} : ∃ r t t', s.stored l e g = some (r, t, l) ∧ s'.stored l' e' g' = some (r, t', l') ∧ t.face = t'.face ∧
      (r = .ok .done ∨ ∃ e, r = .error e) :=
    let ⟨x, a, b⟩ := stored_owed h h' f n e g e' g'; ⟨_, _, _, a, b, f, .inr ⟨x, rfl⟩⟩
  cases c
  case start a t k u =>
    obtain ⟨e, a, b⟩ := start_owed (Γ := Γ) (κ := κ) h h' n a t k u
    exact ⟨.error e, s, s', by simp only [Signer.step, a], by simp only [Signer.step, b], f, .inr ⟨e, rfl⟩⟩
  case «end» => exact ⟨_, _, _, rfl, rfl, rfl, .inl rfl⟩
  case retire b =>
    simp only [Signer.step]
    rcases hp : s.pool with _ | p <;> rcases hp' : s'.pool with _ | p' <;>
      simp only [Signer.face, hp, hp', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at f
    · exact ⟨_, _, _, rfl, rfl, by simp only [Signer.face, hp, hp'], .inr ⟨_, rfl⟩⟩
    · have w : p.waiting.isNone = p'.waiting.isNone := by rw [← Option.not_isSome, ← Option.not_isSome, f.2.2.2]
      simp only [f.2.1, f.2.2.1, w]
      split_ifs
      · exact ⟨_, _, _, rfl, rfl, by simp [Signer.face, Signer.holding, Pool.spend, Pool.wipe, Pool.put, Pool.Run.wipe, f], .inl rfl⟩
      · exact ⟨_, _, _, rfl, rfl, by simp [Signer.face, hp, hp', f], .inr ⟨_, rfl⟩⟩
  all_goals exact st

theorem mute {r : core.result.Result (Option sign.Step) Abort} {y} (a : Alike OutIs r y) :
    (y = .ok .done → r = .Ok none) ∧ ∀ e, y = .error e → r = .Err e := by
  refine ⟨?_, fun e => ?_⟩ <;> rintro rfl
  · rcases r with (_ | x) | e
    · rfl
    · cases x <;> exact a.elim
    · exact a.elim
  · rcases r with x | e'
    · exact a.elim
    · exact congrArg _ a
theorem gives {α β : Type} {x : Result α} {y : β} {R} (h : Runs x (some y) R) : ∃ a, x = .ok a ∧ R a y := by
  unfold Glaze.Runs at h
  exact spec_imp_exists h

theorem quiet (sg : Signed) : Quiet := by
  intro _ w t g A Φ K P s σ s' σ' L l L' l' I I' hL hL' on on' h h' f n a ok
  obtain ⟨r, t₁, t₂, e, e', -, m⟩ := unshown cshake pools checks Relation.spec (setting g A Φ) (keyOf g A K) σ σ' l l' a.call' h h' f n
  have S := (sg w t g A Φ K P).2
  obtain ⟨⟨x, u, M⟩, q, z, -⟩ := gives (e ▸ (S s σ I).2.2 L l hL on a ok)
  obtain ⟨⟨x', u', M'⟩, q', z', -⟩ := gives (e' ▸ (S s' σ' I').2.2 L' l' hL' on' a ok)
  rcases m with m | ⟨k, m⟩
  · obtain rfl := (mute z).1 m; obtain rfl := (mute z').1 m; exact ⟨_, _, _, _, _, q, q', .inl rfl⟩
  · obtain rfl := (mute z).2 k m; obtain rfl := (mute z').2 k m; exact ⟨_, _, _, _, _, q, q', .inr ⟨k, rfl⟩⟩

theorem wrote {r : core.result.Result (Option sign.Step) Abort} {w} (a : Alike OutIs r (.ok (.write w))) : ∃ W, r = .Ok (some (.Write W)) ∧ IsWrite W w := by
  rcases r with (_ | x) | e
  · exact a.elim
  · cases x <;> first | exact ⟨_, rfl, a⟩ | exact a.elim
  · exact a.elim

theorem moves (sg : Signed) (pl : Pooled) : Moves := by
  rintro _ w t L l r L' ⟨g, A, Φ, K, s, σ, s', a, P, I, hL, on, ok, run⟩
  have _ : Pool.Laws pools := (pl w).2.2 t
  obtain ⟨⟨y, σ', l'⟩, st, al, -, hL', -⟩ := ran_some (((sg w t g A Φ K P).2 s σ I).2.2 L l hL on a ok) run
  suffices h : l' = l ∨ ∃ parties failed, y = .ok (.write (l.mark parties failed).1) ∧ l' = (l.mark parties failed).2 by
    rcases h with rfl | ⟨ps, fl, rfl, rfl⟩
    · exact .inl hL'
    · obtain ⟨W, e, hW⟩ := wrote al
      exact .inr ⟨ps, fl, W, e, hW, hL'⟩
  obtain ⟨-, guarded, spent, gated, -⟩ := Rules.rules
  rcases y with e | x
  · exact .inl (spent _ _ _ _ _ _ _ _ _ _ _ _ st e rfl).1
  have G := guarded _ _ _ _ _ _ _ _ _ _ _ _ st
  cases a
  case answer m =>
    obtain ⟨p, -, b, ww, k, -, -, ss, -, tt, write, ss', ht, rfl, -⟩ := (gated _ _ _ _ _ _ _ _ _ _ _ _ st).2.1 _ x rfl rfl
    simp only [Check.text, Check.test, GlazeLasting.Sign.Rules.bind_ok, pure_ok, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, fl, -, ⟨-, e⟩, -⟩ := ht
    exact .inr ⟨_, fl, by rw [e], by rw [e]⟩
  case round y =>
    obtain ⟨p, hp, next, ρ, hx, hw⟩ := (G.2 x rfl).2.2.2.2.2.2 _ rfl
    obtain ⟨p', hp', ad, wt⟩ := (G.2 x rfl).1 (.inr (.inr ⟨_, rfl⟩))
    obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
    have wt := wt nofun
    have pool := I.pool
    rw [show σ.pool = some p from hp] at pool
    generalize s.pool = z at pool
    cases pool with | some G => ?_
    have same : l.load = p.run.load := by
      simp only [Loaded.admits, test_ok, need_ok, exists_const] at ad
      exact ad.1.symm
    have o : p.run.On l := ⟨same, fun n => by rw [on p hp same n, Pool.Run.party, getElem!_def, G.key.2.2.1]⟩
    have rc : p.run.record = none := by
      by_contra c
      simp only [Ask.call', Signer.step, Signer.round, Signer.admitted, Signer.stored, show σ.pool = some p from hp, ad, wt] at st
      simp [Option.isSome_iff_ne_none.2 c] at st
    have tn := G.turn
    rw [wt] at tn
    have := Pool.Laws.take K (keyOf g A K).nonce s.last y G.run (tn rc) hL o fun v hv => ((P.2.2 G.key.1).kappa v hv).trans (by norm_num)
    rw [I.last, show GlazeJoined.keyWith K (keyOf g A K).nonce = keyOf g A K from rfl, hx] at this
    obtain ⟨z, hz, -⟩ := some_ran this
    rcases z with ⟨_ | _, _⟩ <;> simp only [Alike] at hz
    have th := hz.2.2.2.2.2
    cases next
    · exact .inl th.2
    · obtain ⟨-, ps, fl, e⟩ := th
      exact .inr ⟨ps, fl, by rw [← e, (hw _).2 rfl], by rw [← e]⟩
    · exact .inl th.2.1
  all_goals exact .inl (G.1 nofun nofun)

theorem same {L l l'} (a : IsLoaded L l) (b : IsLoaded L l') : l.marks = l'.marks ∧ l.owed = l'.owed ∧ l.store.record = l'.store.record := by
  refine ⟨a.marks.1.symm.trans b.marks.1, a.marks.2.symm.trans b.marks.2, ?_⟩
  funext m
  simp only [Store.record, ← a.store.strings.2.1, ← a.store.strings.2.2.2, ← a.store.numbers.1, ← b.store.strings.2.1, ← b.store.strings.2.2.2, ← b.store.numbers.1]
theorem grows (x : List (ℕ × Bool)) (m j : ℕ) (h : m.testBit j) : (x.foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) m).testBit j := by
  induction x generalizing m with
  | nil => exact h
  | cons a x ih => refine ih _ ?_; dsimp only; split <;> simp [h]

theorem durable (sg : Signed) (pl : Pooled) (sd : Stored) : Durable := by
  intro _ w t m L D h
  induction h with
  | owing a b c => exact ⟨_, a, c ▸ fun _ x => x, fun n => absurd b n⟩
  | call _ u ih =>
    obtain ⟨l₀, a, b, c⟩ := ih
    obtain ⟨e1, e2, e3⟩ := same a (let ⟨_, _, _, _, _, _, _, _, _, _, x, _⟩ := u; x)
    rcases moves sg pl w t _ _ _ _ u with x | ⟨ps, fl, W, -, -, x⟩
    · exact ⟨_, x, e1 ▸ b, e1 ▸ e2 ▸ e3 ▸ c⟩
    · exact ⟨_, x, fun j hj => grows _ _ j (e1 ▸ b j hj), fun n => absurd rfl n⟩
  | @write L D W L' _ e ih =>
    obtain ⟨l, a, b, -⟩ := ih
    have laws := (sd w).1
    have h := laws.written (W := W) (w := ⟨bytes W.1.val, W.2.id⟩) a ⟨rfl, rfl⟩
    rw [e, spec_ok] at h
    obtain ⟨q, x⟩ := h
    unfold Loaded.written at q x
    split at q
    · rename_i c
      rw [if_pos c] at x
      exact ⟨_, x, b, fun _ => c.2.2⟩
    · cases q

theorem sure_error {α β : Type} {x : Except Abort α} {f : α → Go β} {e} (h : ((liftM x : Go α) >>= f).run = some (.error e)) :
    x = .error e ∨ ∃ a, x = .ok a ∧ (f a).run = some (.error e) := by
  rcases x with e' | a
  · exact .inl (by cases h; rfl)
  · exact .inr ⟨a, rfl, h⟩
theorem blind : Blind := by
  refine ⟨fun σ l dg y i e h => ?_, fun σ l c y e h => ?_⟩
  · rcases sure_error h with h | ⟨_, -, h⟩
    · exact .inl h
    rcases sure_error h with h | ⟨_, -, h⟩
    · exact .inr (.inl h)
    rcases sure_error h with h | ⟨_, -, h⟩
    · exact .inr (.inr (.inl h))
    rcases sure_error h with h | ⟨_, -, h⟩
    · refine .inr (.inr (.inr ?_))
      rcases x : σ.early with _ | w
      · rfl
      · rw [x] at h; cases h
    · cases h
  · rcases sure_error h with h | ⟨_, -, h⟩
    · exact .inl h
    rcases sure_error h with h | ⟨m, -, h⟩
    · exact .inr h
    generalize List.mapM (m := Option) _ (List.range m.length) = z at h
    cases z <;> cases h

theorem written (sg : Signed) (pl : Pooled) (sd : Stored) : Written := ⟨unshown, quiet sg, moves sg pl, durable sg pl sd, blind⟩

theorem shows : Shows := by
  intro _ H S C O Γ κ s l p hp wt ad j hj
  have hp : s.pool = some p := hp
  refine ⟨by simp only [Signer.step, Signer.resume, Signer.stored, hp, ad, wt, Option.map], ?_⟩
  have a := ad
  simp only [Loaded.admits, test_ok, need_ok, exists_const] at a
  have : Loaded.admits { l with marks := l.marks ||| 2 ^ j } p.run.load p.run.ask.set = .error .Marked := by
    have n : ¬ ∀ i ∈ p.run.ask.set, ¬ (l.marks ||| 2 ^ j).testBit i := fun c => c j hj (by simp)
    simp only [Loaded.admits, need, if_pos a.1, if_pos a.2.1, if_pos a.2.2.1, if_neg n, Bind.bind, Except.bind]
  simp [Signer.step, Signer.resume, Signer.stored, hp, this, wt]

end Refine.GlazeLasting.Sign.Marked
