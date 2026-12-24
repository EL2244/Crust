import Refine.RangeKeys.Proof.Signed.Judged
/-! # The coordinator's program, call by call -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label terms)
open Refine.Nilas.Code (value value_ok)
open Witness (Reach reach_pure start asks got okay text drive Drive)
open Honest (Published Run fill ok_of facts bytes_sentTo fill_at rising_mem)
variable {P : Published} {grp : shape.Group}

/-- The program can end, from the state s, in a value and a state that meet Φ. -/
def Drives (P : Published) (grp : shape.Group) {α : Type} (p : Drive quad α) (s : State quad) (Φ : α → State quad → Prop) : Prop :=
  ∃ v s', Reach (p.run.serve (host (T P) P.a k grp) s) (some v, s') ∧ Φ v s'
section
variable {α β : Type} {s : State quad} {Φ : β → State quad → Prop} {f : α → Drive quad β}
theorem goes_bind {p : Drive quad α} {v s'} (h : Reach (p.run.serve (host (T P) P.a k grp) s) (some v, s'))
    (h' : Drives P grp (f v) s' Φ) : Drives P grp (p >>= f) s Φ := by
  obtain ⟨w, s'', a, b⟩ := h'
  refine ⟨w, s'', ?_, b⟩
  rw [OptionT.run_bind, Option.elimM, serve_seq]
  exact h.bind a
theorem goes_got {r : Result α} {v} (e : r = ok v) (h : Drives P grp (f v) s Φ) : Drives P grp (got r >>= f) s Φ :=
  goes_bind (by rw [got, value_ok e]; exact reach_pure _) h
theorem goes_okay {ε : Type} {r : Result (core.result.Result α ε)} {v} (e : r = ok (.Ok v)) (h : Drives P grp (f v) s Φ) :
    Drives P grp (okay r >>= f) s Φ := goes_bind (by rw [okay, value_ok e]; exact reach_pure _) h
theorem goes_asks {f : alloc.vec.Vec Text → Drive quad β} {A B c r} (l : Leads P grp A c r B) (a : A s)
    (h : ∀ v s', owned v.deref.val = fill (g P) [1, 2, 3] r → B s' → Drives P grp (f v) s' Φ) :
    Drives P grp (asks (Y := quad) grp κ c >>= f) s Φ :=
  let ⟨v, s', e, o, b⟩ := l s a; goes_bind e (h v s' (by rw [deref_val]; exact o) b)
theorem goes_pure {v : β} (h : Φ v s) : Drives P grp (pure v) s Φ := ⟨v, s, reach_pure _, h⟩
end
theorem bytes_text (hw : Wide) {x : Bytes} (h : x.length ≤ 2 ^ 62) : bytes (text x).deref.val = x := by
  obtain ⟨v, hv, e⟩ := spec_imp_exists (vec_spec x (h.trans hw))
  rw [text, value_ok hv, Option.getD_some, deref_val, e]

/-- The coordinator signs nothing. -/
theorem unsigned (O : Oracles) (s) (g : Group) : let O' : Oracles := { O with sign := s }
    Opened.check O g = Opened.check O' g ∧ Checking.count O g = Checking.count O' g ∧ Counted.plan O g = Counted.plan O' g ∧
    Planned.open O g = Planned.open O' g ∧ Key.card O g = Key.card O' g ∧ Key.request O g = Key.request O' g ∧
    Key.open O g = Key.open O' g ∧ Key.combine O g = Key.combine O' g := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem new_based (g : Group) : Opened.new (based quad P.a) g = Opened.new (O P) g := by
  have e : ∀ s : String, label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" →
      dig (based quad P.a) s = dig (O P) s := fun s h => funext fun x => by
    simp only [dig, O, Q, tabled, if_neg h.1, if_neg h.2]
  funext sh τ ls js
  simp only [Opened.new, admitted, sessionId, keyDig, joinDig, e "range-keys/session" (by decide), e "range-keys/ek" (by decide),
    e "range-keys/join" (by decide)]
  rfl

theorem drives (hw : Wide) (S : Setup P) (hg : GroupIs grp (g P)) (E : Early P grp) (L : Late P grp) :
    Drives P grp (drive (T P) P.a grp κ u) (start quad) fun o s => ∃ c σ, o = ⟨c, u.ctx, u.M, [σ]⟩ ∧ bytes c.val = (R P).card ∧
      Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used (R P).pk [] (bytes σ.val) [] = some (some true) ∧
      ∃ x : ℕ → Signer, (∀ l, (x l).pk = (R P).pk) ∧ At P (fun l => .signer (x l)) (fun _ => Asked P) s := by
  have F := facts (R P)
  have V := S.vouches
  have G := F.greets V.toFair
  have I := F.invites V.toJoins
  have K := F.checks V.toDeals
  have Pl := F.plans V.toDeals
  have Y := F.keys V.toDeals
  have W := F.answers V.toDeals
  have B := F.combines V.toFair
  have U : Under (quad.X (Q P (zeros 64))) (Q P (zeros 64)) grp (g P) :=
    ⟨hw, S.ok.runs _ ((plain_tabled ..).lengths S.ok), hg⟩
  have C₀ := coordinates (based quad P.a) (g P) (X := quad.X (based quad P.a)) grp (under_based hw S hg)
  have C := coordinates (Q P (zeros 64)) (g P) (X := quad.X (Q P (zeros 64))) grp U
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := unsigned (Q P (zeros 64)) marked.sign (g P)
  have mem : ∀ l : Fin 4, l ≠ 3 → l.val + 1 ∈ (R P).S := (by decide : ∀ l : Fin 4, l ≠ 3 → l.val + 1 ∈ [1, 2, 3])
  have gate : ∀ {α : Type} {x : coordinator.Opened} (r : Except Fault α), coOpenedOf x = (R P).opened → (coOpenedOf x).gate (g P) r = r :=
    fun r e => by rw [e]; exact if_pos rfl
  have gated : ∀ {α : Type} {x : coordinator.Opened} (r : Except Stop α), coOpenedOf x = (R P).opened → (coOpenedOf x).gated (g P) r = r :=
    fun r e => by rw [e]; exact if_pos rfl
  have tags : ∀ (v : alloc.vec.Vec Text) d, owned v.deref.val = fill (g P) [1, 2, 3] (fun l => ((R P).links l).echo (O P) d) → ∃ t,
      coordinator.relay grp v.deref = ok t ∧ ∀ l, bytes (sentTo t l).val = (R P).tags d l := fun v d h => by
    obtain ⟨t, e, b⟩ := spec_imp_exists (C v.deref (u.seed 0 1)).2.1
    exact ⟨t, e, fun l => by rw [bytes_sentTo, b, h]; rfl⟩
  unfold drive
  dsimp only
  -- Hello and Join
  refine goes_asks E.hello rfl fun v₁ s₁ o₁ a₁ => ?_
  obtain ⟨ls, e₁, b₁⟩ := spec_imp_exists (C₀ v₁.deref (u.seed 0 1)).1
  replace b₁ : bytes ls.deref.val = (R P).lives := by rw [deref_val, b₁, o₁]; rfl
  refine goes_got e₁ (goes_asks (E.join _ b₁) a₁ fun v₂ s₂ o₂ a₂ => ?_)
  obtain ⟨c₂, e₂, b₂, g₂⟩ := ok_of ((C₀ v₂.deref (u.seed 0 2)).2.2.1 quad.sh u.τ ls.deref (Nat.zero_le _))
    (by rw [new_based, b₁, o₂]; exact I.opens)
  replace b₂ := Prod.mk.inj b₂
  refine goes_okay e₂ ?_
  rw [show bytes c₂.1.sid.val = zeros 64 from (congrArg Opened.sid b₂.1).trans S.sid]
  -- Deal and Check
  refine goes_asks (E.deal (fun l => sentTo c₂.2 (l.val + 1)) fun l hl => by
    rw [bytes_sentTo, b₂.2]; exact (fill_at _ (rising_mem V.rising (mem l hl))).trans (if_pos (mem l hl))) a₂ fun v₃ s₃ o₃ a₃ => ?_
  rw [deref_val] at o₃
  obtain ⟨⟨c₃, r₃⟩, e₃, b₃, g₃⟩ := ok_of (spec_mono ((C v₃.deref (u.seed 0 3)).2.2.2.1 c₂.1 v₃ fun _ => g₂) fun _ => And.left)
    (by rw [gated _ b₂.1, o₃, b₂.1, n1]; exact K.cuts.2.2)
  have k₃ : checkingOf c₃ = (R P).checking := (congrArg Prod.fst b₃).trans K.cuts.1
  refine goes_okay e₃ (goes_asks (E.check (fun l => sentTo r₃ (l.val + 1)) fun l hl => by
    rw [bytes_sentTo, show owned r₃.val = _ from congrArg Prod.snd b₃]; exact K.cuts.2.1 _ (mem l hl)) a₃ fun v₄ s₄ o₄ a₄ => ?_)
  obtain ⟨c₄, e₄, b₄, g₄⟩ := ok_of (spec_mono ((C v₄.deref (u.seed 0 4)).2.2.2.2.1 c₃ (alloc.vec.Vec.new U8).deref u.salt fun _ => g₃) fun _ => And.left)
    (by rw [gated _ (congrArg Checking.opened k₃), k₃, o₄, n2]; exact K.count)
  replace b₄ := Prod.mk.inj b₄
  -- The deal and the plan
  refine goes_okay e₄ (goes_asks (L.echoDeal _ (by rw [deref_val, b₄.2])) a₄ fun v₅ s₅ o₅ a₅ => ?_)
  obtain ⟨t₅, e₅, q₅⟩ := tags v₅ _ o₅
  refine goes_got e₅ (goes_asks (L.spares (fun l => sentTo t₅ (l.val + 1)) fun l _ => q₅ _) a₅ fun v₆ s₆ o₆ a₆ => ?_)
  obtain ⟨c₆, e₆, b₆, g₆⟩ := ok_of (spec_mono ((C v₆.deref (u.seed 0 6)).2.2.2.2.2.1 c₄.1 fun _ => g₄) fun _ => And.left)
    (by rw [gated _ (congrArg Counted.opened b₄.1), b₄.1, o₆, n3]; exact Pl.plan)
  replace b₆ := Prod.mk.inj b₆
  refine goes_okay e₆ (goes_asks (L.echoPlan _ (by rw [deref_val, b₆.2])) a₆ fun v₇ s₇ o₇ a₇ => ?_)
  obtain ⟨t₇, e₇, q₇⟩ := tags v₇ _ o₇
  refine goes_got e₇ (goes_asks (L.openKey (fun l => sentTo t₇ (l.val + 1)) fun l _ => q₇ _) a₇ fun v₈ s₈ o₈ a₈ => ?_)
  -- The key and the card
  obtain ⟨key, e₈, b₈, g₈⟩ := ok_of (spec_mono ((C v₈.deref (u.seed 0 8)).2.2.2.2.2.2.1 c₆.1 fun _ => g₆) fun _ => And.left)
    (by rw [gated _ (congrArg (·.counted.opened) b₆.1), b₆.1, o₈, n4]; exact Y.key)
  replace b₈ := Prod.mk.inj b₈
  have ko : coOpenedOf key.1.counted.opened = (R P).opened := congrArg (·.counted.opened) b₈.1
  refine goes_okay e₈ (goes_asks (L.vouch _ (by rw [deref_val, b₈.2])) a₈ fun v₉ s₉ o₉ a₉ => ?_)
  obtain ⟨c, e₉, b₉, -⟩ := ok_of ((C v₉.deref (u.seed 0 9)).2.2.2.2.2.2.2 key.1 fun _ => g₈)
    (by rw [gate _ ko, b₈.1, o₉, n5]; exact (F.cards V).card)
  -- Signing
  have D := combines (Q P (zeros 64)) (g P) (X := quad.X (Q P (zeros 64))) grp U key.1 fun _ => g₈
  obtain ⟨a, ea, ba, ga⟩ := ok_of (D.1 u.v u.ctx u.M (Nat.two_pow_pos _)) (by rw [gate _ ko, b₈.1, n6]; exact W.request)
  replace ba := Prod.mk.inj ba
  refine goes_okay e₉ (goes_okay ea (goes_asks (L.request _ (by rw [deref_val]; exact ba.2)) a₉ fun w₁ z₁ p₁ c₁ => ?_))
  obtain ⟨t, et, qt⟩ := tags w₁ _ p₁
  refine goes_got et (goes_asks (L.opens (fun l => (text (le 4 u.v.val ++ bytes (sentTo t (l.val + 1)).val)).deref) fun l hl => by
    have := G.hold (R P).requestDig _ (mem l hl)
    unfold Links.hold at this
    beta_reduce
    rw [qt, bytes_text hw]
    · rfl
    split at this
    · cases this
    · rename_i n; rw [List.length_append, le_length, not_not.1 n]; exact (by decide : 4 + 32 * 4 ≤ 2 ^ 62)) c₁ fun w₂ z₂ p₂ c₂' => ?_)
  obtain ⟨⟨r, b⟩, eb, b1, b2, b3⟩ := spec_imp_exists (D.2.1 a.1 w₂.deref (u.seed 0 11) ga).1
  have asks : (Refine.RangeKeys.keyOf key.1).open (Q P (zeros 64)) (g P) (attemptOf (g P).b a.1) (owned w₂.deref.val)
      (bytes (u.seed 0 11).val) = (.ok ((R P).ops (R P).places), (R P).asked) := by
    rw [p₂, b₈.1, show attemptOf (g P).b a.1 = (R P).attempt from ba.1, n7]; exact W.asks _
  rw [gate _ ko, asks] at b1
  rw [ko, if_pos (show (R P).opened.group = (g P).mark from rfl), asks] at b2
  obtain ⟨ops, rfl, bo⟩ : ∃ ops, r = .Ok ops ∧ bytes ops.val = (R P).ops (R P).places := by
    cases r with
    | Ok v => exact ⟨v, rfl, (Except.ok.inj b1.1).symm⟩
    | Err j => cases b1
  refine goes_got eb ?_
  dsimp only
  refine goes_asks (L.answer _ (by
    rw [bytes_text hw, bo]
    · rfl
    · rw [List.length_append, le_length, List.length_cons, bo, ((F.gathers V.toDeals).ops _ (F.lays V.toFair).nonce.1).1]
      have := (group_sizes V.ok).2.2.2.2.1
      omega)) c₂' fun w₃ z₃ p₃ c₃' => ?_
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (B.quiet S.plain.quiet)
  obtain ⟨o, eo, ho, -⟩ := ok_of (b := .signed σ []) (D.2.1 b w₃.deref (u.seed 0 12) b3).2 (by
    rw [gate _ ko, p₃, b₈.1, show attemptOf (g P).b b = (R P).asked from b2, n8]
    exact (B.combine _ _ W.response.1).trans (by rw [W.response.2, hσ]; rfl))
  cases o with
  | Missed => cases ho
  | Signed s l =>
    obtain ⟨rfl, -⟩ := Outcome.signed.inj ho
    refine goes_okay eo (goes_pure ⟨_, _, rfl, by rw [deref_val]; exact b₉, ?_, c₃'⟩)
    rw [deref_val]; exact B.verifies _ _ hσ

theorem soundSigns (setup : Wide → ∀ P, Setup P) (early : Wide → ∀ P grp, Setup P → GroupIs grp (g P) → Early P grp)
    (late : Wide → ∀ P grp, Setup P → GroupIs grp (g P) → Late P grp) : Witness.SoundSigns := fun hw => by
  obtain ⟨P⟩ := Honest.published
  have S := setup hw P
  obtain ⟨grp, hg⟩ := S.group
  obtain ⟨_, s, go, c, σ, rfl, hc, hv, last⟩ := drives hw S hg (early hw P grp S hg) (late hw P grp S hg)
  obtain ⟨j1, j2⟩ := judged hw S hg c σ s hc hv last
  obtain ⟨sk, hk⟩ := P.key
  obtain ⟨-, -, b, -⟩ := last
  refine ⟨quad, T P, P.a, k, grp, κ, u, S.ok, rfl, rfl, hg, S.drawn, fun _ _ => rfl, P.expands, _, s, go.fixed, b.sound, b.whole,
    j1, j2, (R P).pk, sk, σ, S.plain.pk ▸ hk, ?_, rfl, hv⟩
  show (bytes c.val).take 1952 = _
  rw [hc, Run.card, List.append_assoc, List.append_assoc]
  exact List.take_left' (Honest.pk_length _)

end Refine.RangeKeys.Signed
