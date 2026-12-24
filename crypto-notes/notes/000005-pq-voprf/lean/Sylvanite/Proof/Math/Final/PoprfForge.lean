import Sylvanite.Proof.Math.Final.ForgeCost
import Sylvanite.Proof.Math.Final.ForgeRel
/-! A refusal in the last hybrid world is a forgery. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {L : S.Last}
  {X : S.ClientSim} {E : S.Echo X} {M : Model Q R} {α β τ : Type} {H : ∀ q, R q}
  {all : List S.Drawn}

theorem lift_bind0 {α β α' β' : Type} {Φ : α → β → Prop} {Ψ : α' → β' → Prop} {p p'}
    {k : α → PMF α'} {k' : β → PMF β'} (h : Lift Φ 0 p p')
    (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b → Lift Ψ 0 (k a) (k' b)) :
    Lift Ψ 0 (p.bind k) (p'.bind k') := by simpa using h.bind hk

theorem valW_rand {c : S.Cfg} (hc : c.mode ≠ .real) (K p f) :
    (S.valW L c K p f).eval H = S.rand p f := by
  unfold valW
  rcases K.getD p.1 none with _ | k
  · simp
  dsimp only
  rw [eval_bind, ← PMF.bind_const ((L.point k.1 p.2.1 p.2.2).eval H) (S.rand p f)]
  congr 1; funext o; cases o <;> simp [hc]

theorem valsW_rands {c : S.Cfg} (hc : c.mode ≠ .real) (K i t xs f) :
    (S.valsW L c K i t xs f).eval H = S.rands i t xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [valsW, rands, valW_rand hc, ih]

theorem InStep.frame {w w' : S.World X} {f f' : S.Forging X} {b b' : Book} (h : S.InStep X H all w f b)
    (a1 : w'.keys = w.keys) (a2 : w'.book.cnt = w.book.cnt) (a3 : w'.book.corrupt = w.book.corrupt)
    (a4 : w'.fn.used = w.fn.used ∧ w'.fn.refused = w.fn.refused) (a5 : f'.book = w'.book)
    (a6 : f'.fn = w'.fn) (a7 : f'.live = f.live) (a8 : f'.found = f.found)
    (a9 : f'.forgery = f.forgery) (b1 : b'.cnt = b.cnt) (b2 : b'.given = b.given)
    (b3 : b'.corrupt = b.corrupt) : S.InStep X H all w' f' b' :=
  ⟨a9 ▸ h.none, a4.2 ▸ h.open_, a5, a6, by rw [a7, a1, h.live], by rw [a2, b1, h.cnt], b2 ▸ h.given,
    by rw [b3, a3, a1]; exact h.corrupt, by rw [a1, a2]; exact h.idle, by rw [a8, a4.1, h.found],
    a4.1 ▸ h.nodup, by rw [a4.1, a2]; exact h.count, a8 ▸ h.valid⟩

variable (E H all) in
/-- The server's answer to any request with this image is public. -/
def Echoes (r : Triple × Bytes) : Prop :=
  ∀ k, S.nth all r.1.1 = some k → ∀ req, S.reqId req = r.1.2.2 →
    (S.blindEval k.1 r.1.2.1 req).eval H = (E.again k.2.1 r.1.2.1 req r.2).eval H

variable (E H all) in
structure Forges (w : S.World X) (f : S.Forging X) (z : S.fresh.OmuState) : Prop where
  paid : S.InStep X H all w f z.1
  srv : z.2.keys = S.keysOf all
  labels : ∀ x, x ∈ f.labels ↔ x ∈ w.labels
  sessions : f.sessions = w.sessions
  sub : ∀ i k, w.keys.getD i none = some k → S.nth all i = some k
  nkeys : w.book.keys = w.keys.length
  replies : ∀ r ∈ f.replies, r.1 ∈ w.book.seen ∧ Echoes E H all r
  seen : ∀ r, r ∉ f.replies.map Prod.fst → (r ∈ w.book.seen ↔ r ∈ z.1.seen)

theorem onKey_nth {z : S.fresh.Servers} (hz : z.keys = S.keysOf all) {i k} (h : S.nth all i = some k)
    (d : β) (c) : S.fresh.onKey z i d c = (·, z) <$> c k.1 k.2.1 := by
  have : z.keys[i]? = some (some (k.1, k.2.1)) := hz ▸ keysOf_get h
  unfold onKey; rw [this]

theorem not_mem_of_lookup {κ ν} [BEq κ] [LawfulBEq κ] {l : List (κ × ν)} {a}
    (h : l.lookup a = none) : a ∉ l.map Prod.fst := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne] at h
  intro m; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact h x hx rfl

theorem pair_mem_of_lookup {κ ν} [BEq κ] [LawfulBEq κ] {l : List (κ × ν)} {a b}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

theorem getD_snoc {γ} {l : List (Option γ)} {a i k} (h : (l ++ [a]).getD i none = some k) :
    l.getD i none = some k ∨ (i = l.length ∧ a = some k) := by
  rcases lt_trichotomy i l.length with c | rfl | c
  · left; rwa [List.getD_append _ _ _ _ c] at h
  · right; simpa using h
  · rw [List.getD_eq_default _ _ (by simp; omega)] at h; cases h

theorem getD_snoc' {γ} {l : List (Option γ)} {a i k} (h : l.getD i none = some k) :
    (l ++ [a]).getD i none = some k := by
  rwa [List.getD_append]
  by_contra c; rw [List.getD_eq_default _ _ (by omega)] at h; cases h

/-- A new key number on both sides keeps the relation. -/
theorem Forges.key {w f z} (h : Forges E H all w f z) (a : Option S.Key)
    (ha : ∀ k, a = some k → S.nth all w.keys.length = some k) {l l'} (hl : ∀ x, x ∈ l' ↔ x ∈ l) :
    Forges E H all { w with keys := w.keys ++ [a], labels := l, book := { w.book with keys := w.book.keys + 1 } }
      { f with live := f.live ++ [a.map fun k => (k.2.1, S.ref k.1)], labels := l'
               book := { f.book with keys := f.book.keys + 1 } } z :=
  { h with
    labels := hl
    nkeys := by simp [h.nkeys]
    sub := fun i k e => (getD_snoc e).elim (h.sub i k) fun c => c.1 ▸ ha k c.2
    paid := { h.paid with
      book := by rw [h.paid.book]
      live := by simp [h.paid.live]
      corrupt := fun i hi => ⟨(h.paid.corrupt i hi).1, by
        obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (h.paid.corrupt i hi).2
        exact Option.isSome_iff_exists.2 ⟨k, getD_snoc' e⟩⟩
      idle := fun i t e => h.paid.idle i t (by
        cases c : w.keys.getD i none with
        | none => rfl
        | some k => exact absurd ((getD_snoc' c).symm.trans e) (by simp)) } }

variable {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ : τ}

/-- The forger makes the same request as the world, and records a reply from which the server's answer can be
recomputed (`Echoes`). -/
theorem forge_request (hE : S.EchoLaw X E H) {k : S.Key} {i} (hk : S.nth all i = some k)
    (hon : S.Honest H k.1 k.2.1) (t lens) (f : S.Forging X) :
    Lift (fun o o' => o.1 = o'.1.1 ∧ (o.2 = none ∧ o'.1.2 = none ∧ o'.2 = f ∨
        ∃ req st resp, o.2 = some (req, st) ∧ o'.1.2 = some (req, st, resp) ∧
          o'.2 = { f with replies := ((i, t, S.reqId req), resp) :: f.replies } ∧
          Echoes E H all ((i, t, S.reqId req), resp))) 0
      ((S.requestW X k t lens).eval H)
      ((S.forgeRequest X E i t lens (k.2.1, S.ref k.1) f).eval H) := by
  unfold requestW forgeRequest
  simp only [eval_bind]
  refine Lift.bind_same _ ?_
  rintro ⟨l₀, _ | ck⟩ h0
  · exact Lift.pure ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  simp only [eval_bind, eval_map]
  rw [← PMF.bind_pure_comp]
  refine Lift.bind_same _ ?_
  rintro ⟨l₁, _ | ⟨req, st⟩⟩ h1
  · exact Lift.pure ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  simp only [eval_bind]
  refine Lift.bind_right fun resp hr => Lift.pure ⟨rfl, .inr ⟨req, st, resp, rfl, rfl, rfl, ?_⟩⟩
  intro k' hk' req' e
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
  exact hE _ _ hon _ _ h0 _ _ _ _ _ h1 _ hr _ e

/-- The state after a simulated request with image `r`. -/
theorem Forges.reply {w f z} (h : Forges E H all w f z) {r resp} (hr : Echoes E H all (r, resp))
    {g : Fn} (hg : g.used = w.fn.used ∧ g.refused = w.fn.refused) (gv cl ss) :
    Forges E H all
      { w with fn := g, claims := cl, sessions := ss
               book := { w.book with seen := [r] ++ w.book.seen, given := gv ++ w.book.given } }
      { f with fn := g, sessions := ss, replies := (r, resp) :: f.replies
               book := { f.book with seen := [r] ++ f.book.seen, given := gv ++ f.book.given } } z :=
  { h with
    sessions := rfl
    paid := h.paid.frame rfl rfl rfl hg (by rw [h.paid.book]) rfl rfl rfl rfl rfl rfl rfl
    replies := List.forall_mem_cons.2 ⟨⟨by simp, hr⟩, fun x hx =>
      ⟨by simp [(h.replies x hx).1], (h.replies x hx).2⟩⟩
    seen := fun x hx => by
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simpa [hx.1] using h.seen x hx.2 }

/-- Changes that the relation does not see. -/
theorem Forges.quiet {w f z} (h : Forges E H all w f z)
    {g : Fn} (hg : g.used = w.fn.used ∧ g.refused = w.fn.refused) (gv ts cl ss) :
    Forges E H all
      { w with fn := g, claims := cl, sessions := ss
               book := { w.book with given := gv ++ w.book.given, tested := ts ++ w.book.tested } }
      { f with fn := g, sessions := ss
               book := { f.book with given := gv ++ f.book.given, tested := ts ++ f.book.tested } } z :=
  { h with
    sessions := rfl
    paid := h.paid.frame rfl rfl rfl hg (by rw [h.paid.book]) rfl rfl rfl rfl rfl rfl rfl }

set_option maxHeartbeats 800000 in
theorem forge_call (hE : S.EchoLaw X E H) (hon : ∀ i k, S.nth all i = some k → S.Honest H k.1 k.2.1)
    {w f z} (h : Forges E H all w f z) (q : Srv) (t : τ) :
    Lift (fun o o' => o'.2 = t ∧ o.1 = o'.1.1.1 ∧
        Forges E H all { o.2 with book := S.note w.book q o.1 }
          { o'.1.1.2 with book := S.note f.book q o'.1.1.1 } o'.1.2) 0
      ((S.callW L X (S.ahead .out true all) q w).eval H)
      (ev H S.fresh e t₀ (S.forgeCall L X E (S.namedOf all) q f) z t) := by
  have hm : (S.ahead .out true all).mode ≠ .real := by simp [ahead]
  obtain ⟨lv, lb, rp, fd, fg, hf⟩ : ∃ lv lb rp fd fg,
      f = ⟨w.book, lv, lb, w.sessions, rp, w.fn, fd, fg⟩ :=
    ⟨_, _, _, _, _, by rw [← h.paid.book, ← h.sessions, ← h.paid.fn]⟩
  subst hf
  set f : S.Forging X := ⟨w.book, lv, lb, w.sessions, rp, w.fn, fd, fg⟩ with hf
  have q0 := h.quiet ⟨rfl, rfl⟩
  -- calls on a key
  have on : ∀ {γ γ' : Type} {Ψ : γ × S.World X → ((γ' × S.Forging X) × S.fresh.OmuState) × τ → Prop}
      {w' : S.World X} {f' : S.Forging X} (_ : w'.keys = w.keys) (_ : f'.live = f.live) (i) (d : γ)
      {d' : γ'} {c c'}, (w.keys.getD i none = none → Ψ (d, w') (((d', f'), z), t)) →
      (∀ k, w.keys.getD i none = some k → S.nth all i = some k →
        Lift Ψ 0 ((c k).eval H) (ev H S.fresh e t₀ (c' (k.2.1, S.ref k.1)) z t)) →
      Lift Ψ 0 ((S.onW w' i d c).eval H) (ev H S.fresh e t₀ (S.onLive X f' i d' c') z t) := by
    intro γ γ' Ψ w' f' e1 e2 i d d' c c' h0 h1
    unfold onW onLive
    rw [e1, e2, h.paid.live, live_getD]
    cases c : w.keys.getD i none with
    | none => exact Lift.pure (h0 c)
    | some k => exact h1 k c (h.sub i k c)
  cases q with
  | key src =>
    rw [callW, forgeCall]
    have e1 : src.any (· ∈ f.labels) = src.any (· ∈ w.labels) := by simp only [h.labels]
    have e2 : f.live.length = w.keys.length := by rw [h.paid.live, List.length_map]
    rw [e1, e2]
    split_ifs with c
    · refine Lift.pure ⟨by trivial, by trivial, h.key none (by simp) fun x => ?_⟩
      rcases src with _ | y
      · simp at c
      · simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, h.labels]
        exact ⟨fun m => m.elim (fun e => e ▸ by simpa using c) id, .inr⟩
    · have e3 : ((S.namedOf all).map Prod.fst).getD w.keys.length ([], none) =
          ((all[w.keys.length]?.map Prod.fst).toList,
            (all[w.keys.length]?.bind Prod.snd).map fun k => (k.2.1, S.ref k.1)) := by
        simp only [namedOf, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases all[w.keys.length]? <;> rfl
      rw [e3]
      refine Lift.pure ⟨by trivial, by trivial, h.key _ (fun k e => ?_) fun x => by simp [h.labels]⟩
      simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_map]
      revert e; cases all[w.keys.length]? <;> simp
  | corrupt i =>
    have base : ∀ z' : S.fresh.OmuState, z'.2 = z.2 → z'.1.seen = z.1.seen → z'.1.cnt = z.1.cnt →
        z'.1.given = z.1.given → (∀ j ∈ z'.1.corrupt, j ∈ z.1.corrupt ∨
          j = i ∧ (w.keys.getD i none).isSome) → ∀ r,
        Forges E H all { w with book := S.note w.book (.corrupt i) r }
          { f with book := S.note f.book (.corrupt i) r } z' := by
      intro z' a1 a2 a3 a4 a5 r
      have b1 : (S.note w.book (.corrupt i) r).seen = w.book.seen ∧
          (S.note w.book (.corrupt i) r).cnt = w.book.cnt ∧
          (S.note w.book (.corrupt i) r).keys = w.book.keys ∧
          (∀ j ∈ w.book.corrupt, j ∈ (S.note w.book (.corrupt i) r).corrupt) ∧
          (i < w.book.keys → i ∈ (S.note w.book (.corrupt i) r).corrupt) := by
        rw [note]; split_ifs <;> simp_all
      exact { h with
        srv := a1 ▸ h.srv
        nkeys := b1.2.2.1.trans h.nkeys
        replies := b1.1 ▸ h.replies
        seen := by dsimp only; rw [b1.1, a2]; exact h.seen
        paid := { h.paid with
          book := by rw [h.paid.book]
          cnt := by dsimp only; rw [b1.2.1, a3, h.paid.cnt]
          given := a4 ▸ h.paid.given
          idle := b1.2.1 ▸ h.paid.idle
          count := b1.2.1 ▸ h.paid.count
          corrupt := fun j hj => (a5 j hj).elim
            (fun m => ⟨b1.2.2.2.1 j (h.paid.corrupt j m).1, (h.paid.corrupt j m).2⟩) fun m => by
              obtain ⟨rfl, m⟩ := m
              refine ⟨b1.2.2.2.2 ?_, m⟩
              by_contra c
              rw [List.getD_eq_default _ _ (by rw [← h.nkeys]; omega)] at m; cases m } }
    rw [callW, forgeCall]
    refine on rfl rfl i _ (fun _ => ⟨by trivial, by trivial, base z rfl rfl rfl rfl (fun _ m => .inl m) _⟩)
      fun k hk hn => ?_
    rw [ev_map, ev_call, entered, servers, onKey_nth h.srv hn]
    simp only [eval_map, pure_def, eval_pure, PMF.pure_map]
    refine Lift.pure ⟨by trivial, by trivial, base
      (S.fresh.note z.1 (.corrupt i) (some (S.secret k.1)), z.2) rfl ?_ ?_ ?_ ?_ _⟩ <;> dsimp only <;> rw [note] <;>
      split_ifs <;> simp_all
  | upkeep i =>
    rw [callW, forgeCall]
    refine on rfl rfl i _ (fun _ => ⟨by trivial, by trivial, h⟩) fun k hk hn => ?_
    rw [ev_map, ev_call, entered, servers, onKey_nth h.srv hn]
    simp only [eval_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨by trivial, by trivial, h⟩
  | eval i tg req =>
    rw [callW, forgeCall]
    refine on rfl rfl i _ (fun _ => ⟨by trivial, by trivial, h⟩) fun k hk hn => ?_
    cases c : f.replies.lookup (i, tg, S.reqId req) with
    | some resp =>
      obtain ⟨m, ec⟩ := h.replies _ (pair_mem_of_lookup c)
      dsimp only
      rw [ev_map, ev_hon, eval_map, ec k hn req rfl, PMF.map_comp]
      refine Lift.of_map _ _ _ fun r _ => ⟨by trivial, by trivial, ?_⟩
      have : ∀ b : Book, b = w.book → S.note b (.eval i tg req) ([r.1], r.2) = b := by
        rintro _ rfl; rw [note, Book.answer, if_pos m, ite_self]
      simp only [Function.comp_def]
      rw [this _ rfl]; exact h
    | none =>
      have m := h.seen _ (not_mem_of_lookup c)
      dsimp only
      rw [ev_map, ev_call, entered, servers, onKey_nth h.srv hn]
      simp only [eval_map, PMF.map_comp]
      refine Lift.of_map _ _ _ fun r _ => ⟨by trivial, by trivial, ?_⟩
      simp only [Function.comp_def, note, h.paid.book]
      have e0 : S.fresh.reqId = S.reqId := rfl
      rw [e0]
      split_ifs
      swap
      · exact h
      unfold Book.answer
      by_cases g : (i, tg, S.reqId req) ∈ w.book.seen
      · rw [if_pos g, if_pos (m.1 g)]; exact h
      rw [if_neg g, if_neg (m.not.1 g)]
      exact { h with
        replies := fun x hx => ⟨List.mem_cons_of_mem _ (h.replies x hx).1, (h.replies x hx).2⟩
        seen := fun x hx => by simp [h.seen x hx]
        paid := { h.paid with
          book := rfl
          cnt := by simp only [h.paid.cnt]
          idle := fun j t' n => by
            have : j ≠ i := by rintro rfl; exact absurd (hk.symm.trans n) (by simp)
            simp [h.paid.idle j t' n, this]
          count := fun j t' => (h.paid.count j t').trans
            (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) } }
  | value i tg x =>
    rw [callW, forgeCall]
    refine on rfl rfl i _ (fun _ => ⟨by trivial, by trivial, q0 [_] [] _ _⟩)
      fun k hk hn => ?_
    rw [ev_hon]
    refine Lift.map_right ?_
    simp only [eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨l, _ | _⟩ -
    · exact Lift.pure ⟨by trivial, by trivial, q0 [_] [] _ _⟩
    simp only [Bool.not_true, Bool.false_eq_true, if_false, eval_map, valW_rand hm, eval_coin]
    exact Lift.of_map _ _ _ fun o ho =>
      ⟨by trivial, by trivial, h.quiet (rand_fn ho) [_] [] _ _⟩
  | check i tg x y =>
    rw [callW, forgeCall, eval_bind, valW_rand hm, ev_bind, ev_hon, eval_coin, PMF.bind_map]
    refine Lift.bind_same _ fun o ho => ?_
    simp only [Function.comp_def]
    refine on (w' := { w with fn := o.2 }) (f' := { f with fn := o.2 }) rfl rfl i _
      (fun _ => ⟨by trivial, by trivial, h.quiet (rand_fn ho) [] [_] _ _⟩) fun k hk hn => ?_
    rw [ev_hon]
    refine Lift.map_right ?_
    simp only [eval_bind, eval_map]
    exact Lift.bind_same _ fun _ _ => Lift.of_map _ _ _ fun _ _ =>
      ⟨by trivial, by trivial, h.quiet (rand_fn ho) [] [_] _ _⟩
  | session i tg xs shown =>
    rw [callW, forgeCall]
    refine on rfl rfl i _ (fun _ => ⟨by trivial, by trivial, q0 _ [] _ _⟩)
      fun k hk hn => ?_
    rw [ev_hon]
    refine Lift.map_right ?_
    simp only [eval_bind]
    refine lift_bind0 (forge_request hE hn (hon i k hn) tg _ f) ?_
    rintro ⟨l, o⟩ - ⟨⟨l', o'⟩, f'⟩ - ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨req, st, resp, rfl, rfl, rfl, ec⟩⟩
    · exact Lift.pure ⟨by trivial, by trivial, q0 _ [] _ _⟩
    have r0 := h.reply ec ⟨rfl, rfl⟩
    simp only [eval_bind]
    rw [ec k hn req rfl]
    refine Lift.bind_same _ ?_
    rintro ⟨l₂, _ | resp'⟩ -
    · exact Lift.pure ⟨by trivial, by trivial, r0 _ _ _⟩
    simp only [eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l₃, d⟩, st'⟩ -
    dsimp only
    split_ifs
    · exact Lift.pure ⟨by trivial, by trivial, r0 _ _ _⟩
    simp only [eval_map, valsW_rands hm, eval_coin]
    exact Lift.of_map _ _ _ fun o ho =>
      ⟨by trivial, by trivial, h.reply ec (rands_fn ho) _ _ _⟩
  | start i tg xs =>
    rw [callW, forgeCall, eval_map, ev_map]
    refine Lift.map_iff (on rfl rfl i _
      (fun _ => ⟨by trivial, by trivial, q0 [] [] _ _⟩) fun k hk hn => ?_)
    rw [ev_hon, eval_map]
    refine Lift.map_iff ((forge_request hE hn (hon i k hn) tg _ f).mono ?_ le_rfl)
    rintro ⟨l, o⟩ ⟨⟨l', o'⟩, f'⟩ ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨req, st, resp, rfl, rfl, rfl, ec⟩⟩
    · exact ⟨by trivial, by trivial, q0 [] [] _ _⟩
    · exact ⟨by trivial, by trivial, h.reply ec ⟨rfl, rfl⟩ [] _ _⟩
  | finish j resp =>
    rw [callW, forgeCall, h.sessions]
    rcases w.sessions[j]? with _ | _ | st
    · exact Lift.pure ⟨rfl, rfl, h⟩
    swap
    · dsimp only
      rw [ev_map, ev_hon, eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨by trivial, by trivial, q0 [] [] _ _⟩
    · exact Lift.pure ⟨by trivial, by trivial, h⟩

/-- After the forgery nothing changes. -/
theorem forge_frozen {made f} (hf : f.forgery.isSome) (A : M.Adv Srv (Srv.Ans Leak) α) (z t) :
    ∀ o ∈ (ev H S.fresh e t₀ (A.sim (S.forgeStep L X E made) f) z t).support,
      o.1.1.2 = f ∧ o.1.2 = z := by
  induction A generalizing t with
  | pure a => intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
  | sample p k ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih b t o ho
  | query q k ih =>
    intro o ho
    rw [sim_query, ev_bind] at ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have : a.1.1.2 = f ∧ a.1.2 = z := by
      rcases q with (x | q) | q
      · rw [forgeStep, ev_map, ev, serve_alone] at ha
        rw [show ((·, z) <$> _ : M.Prog _).run (M.at H e t₀).step t = _ from run_map ..,
          PMF.map_comp] at ha
        obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
        exact ⟨rfl, rfl⟩
      · rw [forgeStep, if_pos hf, ev_map, ev_hon, PMF.map_comp] at ha
        obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
        exact ⟨rfl, rfl⟩
      · rw [forgeStep, if_pos hf] at ha
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
        exact ⟨rfl, rfl⟩
    rw [this.1, this.2] at ho
    exact ih _ _ o ho

theorem forge_run (hL : S.LastLaws L H) (hE : S.EchoLaw X E H)
    (hon : ∀ i k, S.nth all i = some k → S.Honest H k.1 k.2.1) (A : M.Adv Srv (Srv.Ans Leak) α)
    {w f z} (h : Forges E H all w f z) (t : τ) :
    Lift (fun o o' => o.1.2.fn.refused →
        S.Won X H all o'.1.1.2 o'.1.2.1 ∧ o'.1.2.2.keys = S.keysOf all) 0
      ((serve (S.stepW L X (S.ahead .out true all)) (expose A) w).run (M.at H e t₀).step t)
      (ev H S.fresh e t₀ (A.sim (S.forgeStep L X E (S.namedOf all)) f) z t) := by
  induction A generalizing w f z t with
  | pure a => exact Lift.pure fun r => absurd (h.paid.open_.symm.trans r) (by simp)
  | sample p k ih => exact Lift.bind_same p fun b _ => ih b h t
  | query q k ih =>
    have nf : ¬ f.forgery.isSome := by simp [h.paid.none]
    rw [sim_query, ev_bind, expose, subst_query, serve_bind]
    rw [show (_ >>= _ : M.Prog _).run (M.at H e t₀).step t = _ from run_bind ..]
    rcases q with (x | q) | q
    · rw [forgeStep, ev_map, ev, serve_alone, serve_alone]
      rw [show ((·, w) <$> _ : M.Prog _).run (M.at H e t₀).step t = _ from run_map ..,
        show ((·, z) <$> _ : M.Prog _).run (M.at H e t₀).step t = _ from run_map ..,
        PMF.map_comp, PMF.bind_map, PMF.bind_map]
      exact Lift.bind_same _ fun o _ => ih _ h _
    · rw [forgeStep, if_neg nf, serve_call, at_hon, PMF.bind_map]
      refine lift_bind0 (hash_step (S' := S.fresh) hL h.paid (fun i t x y k hk => ?_) q t) ?_
      · rw [entered, servers, onKey_nth h.srv hk]
        simp only [eval_map, PMF.map_comp]; rfl
      rintro ⟨r, w'⟩ - ⟨⟨⟨r', f'⟩, z'⟩, t'⟩ - ⟨rfl, hz, won | ⟨rfl, pd, sn, ⟨g, fp, rfl⟩, g', fd, rfl⟩⟩
      · refine Lift.of_forall fun _ _ o ho _ => ?_
        obtain ⟨e1, e2⟩ := forge_frozen (by obtain ⟨_, c, -⟩ := won; exact c ▸ rfl) _ _ _ o ho
        rw [e1, e2]; exact ⟨won, hz ▸ h.srv⟩
      · exact ih _ { h with paid := pd, srv := hz ▸ h.srv, seen := sn ▸ h.seen } _
    · rw [forgeStep, if_neg nf, serve_call, at_hon, PMF.bind_map, ev_map, PMF.bind_map, stepW,
        eval_map, PMF.bind_map]
      refine lift_bind0 (forge_call hE hon h q t) ?_
      rintro ⟨r, w'⟩ - ⟨⟨⟨r', f'⟩, z'⟩, t'⟩ - ⟨rfl, rfl, h'⟩
      exact ih _ h' _

theorem keysOf_snoc (all : List S.Drawn) (k) :
    S.keysOf (all ++ [k]) = S.keysOf all ++ [k.2.map fun k => (k.1, k.2.1)] := List.map_append

theorem forge_keys (u : ℕ) (t : τ) :
    Lift (fun all o => o.2 = t ∧ o.1.1 = S.namedOf all ∧ o.1.2.2.keys = S.keysOf all ∧
        o.1.2.1 = { keys := u } ∧ ∀ k, some k ∈ all.map Prod.snd → S.Honest H k.1 k.2.1) 0
      ((S.tape L u).eval H) (ev H S.fresh e t₀ (S.makeKeys L u) ({}, {}) t) := by
  induction u with
  | zero => exact Lift.pure ⟨rfl, rfl, rfl, rfl, by simp⟩
  | succ u ih =>
    rw [tape, makeKeys, eval_bind, ev_bind]
    refine lift_bind0 ih ?_
    rintro all - ⟨⟨made, b, sv⟩, t'⟩ - ⟨rfl, rfl, hk, rfl, ho⟩
    rw [ev_bind, ev_call, entered, servers, newSeed, gen]
    simp only [eval_map, eval_bind, eval_coin, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
      Function.comp_def, ev_map, ev_hon, pure_def, eval_pure, PMF.pure_map, PMF.pure_bind]
    refine Lift.bind_same _ fun s hs => Lift.bind_same _ ?_
    rintro ⟨l, _ | ⟨sk, pk⟩⟩ hl
    · change Lift _ 0 ((PMF.pure _).map _) (((PMF.pure none).map _).map _)
      simp only [PMF.pure_map]
      refine Lift.pure ?_
      exact ⟨rfl, by simp [namedOf]; rfl, (congrArg₂ List.append hk rfl).trans (keysOf_snoc all (l, none)).symm, rfl, by simpa using ho⟩
    change Lift _ 0 (((_ <$> L.name (S.ref sk)).eval H).map _)
      ((((some <$> L.name (S.ref sk)).eval H).map _).map _)
    simp only [eval_map, PMF.map_comp]
    refine Lift.of_map _ _ _ fun n _ => ?_
    refine ⟨rfl, by simp [namedOf]; rfl, (congrArg₂ List.append hk rfl).trans (keysOf_snoc all (l, some (sk, pk, n))).symm, rfl, fun k m => ?_⟩
    simp only [Function.comp_def, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, Option.some.injEq] at m
    rcases m with m | rfl
    exacts [ho k m, ⟨s, hs, l, hl⟩]

/-- The final tests pass. -/
theorem checks_pass {sv : S.fresh.Servers} (hk : sv.keys = S.keysOf all) (i tg) (l : List (Bytes × Bytes))
    (hl : ∀ io ∈ l, S.Passes H all (i, tg, io.1) io.2) (t : τ) :
    (serve (M := M) S.fresh.servers (every (l.map fun io => Prod.snd <$>
      call (RG := Srv.Ans Leak) (.check i tg io.1 io.2))) sv).run (M.at H e t₀).step t =
      PMF.pure ((true, sv), t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, l', h1, h2⟩ := hl a (by simp)
    rw [List.map_cons, every_cons, serve_bind, serve_map, serve_call, servers, onKey_nth hk h1]
    rw [show (_ >>= _ : M.Prog _).run (M.at H e t₀).step t = _ from run_bind ..,
      show (_ <$> _ : M.Prog _).run (M.at H e t₀).step t = _ from run_map .., at_hon, eval_map,
      eval_map, show (S.fresh.verify _ _ _ _).eval H = _ from h2]
    simp only [PMF.pure_map, PMF.pure_bind, serve_bind]
    rw [show (_ >>= _ : M.Prog _).run (M.at H e t₀).step t = _ from run_bind ..,
      ih fun io m => hl io (by simp [m]), PMF.pure_bind]
    rfl

open Classical in
theorem omu_run (F : Forger M Leak Forgery) :
    (M.at H e t₀).run
      (Prod.fst <$> serve (M := M) S.fresh.servers (S.fresh.omu (M := M) F) {} : M.Prog _) =
      (ev H S.fresh e t₀ F ({}, {}) t₀).bind fun o => ((serve (M := M) S.fresh.servers
        (if S.fresh.OneMore o.1.2.1 o.1.1 then every (o.1.1.2.2.map fun io => Prod.snd <$>
          call (M := M) (RG := Srv.Ans Leak) (.check o.1.1.1 o.1.1.2.1 io.1 io.2)) else pure false)
        o.1.2.2).run (M.at H e t₀).step o.2).map (·.1.1) := by
  rw [at_run, omu, serve_bind, serve_entered]
  refine (congrArg _ (run_map ..)).trans ?_
  rw [PMF.map_comp]
  refine (congrArg _ (run_bind ..)).trans ?_
  rw [PMF.map_bind]
  refine (congrArg (PMF.bind · _) (run_map ..)).trans ?_
  rw [PMF.bind_map]; rfl

theorem refused_le_at (hL : S.LastLaws L H) (hE : S.EchoLaw X E H) (u : ℕ)
    (A : M.Adv Srv (Srv.Ans Leak) α) :
    Pr ((M.at H e t₀).run (S.guarded (M := M) L X u (S.ahead .out true) A))
        (fun o => ∃ a, o = some a ∧ a.2.fn.refused) ≤
      Pr ((M.at H e t₀).run (Prod.fst <$> serve (M := M) S.fresh.servers
        (S.fresh.omu (M := M) (S.forger (M := M) L X E u A)) {} : M.Prog _)) (· = true) := by
  refine le_of_le_of_eq (Lift.pr_le (ε := 0)
    (Φ := fun o b => (∃ a, o = some a ∧ a.2.fn.refused) → b = true) ?_ fun _ _ x => x) (add_zero _)
  rw [guarded, show (M.at H e t₀).run ((hon (S.tape L u) : M.Prog _) >>= _) = _ from at_run_hon_bind H e t₀ ..,
    omu_run, forger, ev_bind, PMF.bind_bind]
  refine lift_bind0 (forge_keys u t₀) ?_
  rintro all - ⟨⟨made, b, sv⟩, t'⟩ - ⟨rfl, rfl, hk, rfl, ho⟩
  split_ifs
  swap
  · refine Lift.of_forall fun o m _ _ c => ?_
    rw [show (M.at H e t').run (pure none) = _ from run_pure' (M := M.at H e t') _] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    simp at c
  have hon : ∀ i k, S.nth all i = some k → S.Honest H k.1 k.2.1 := fun i k c => ho k (by
    by_cases g : i < (all.map Prod.snd).length
    · rw [nth, List.getD_eq_getElem _ _ g] at c; exact c ▸ List.getElem_mem g
    · rw [nth, List.getD_eq_default _ _ (by omega)] at c; cases c)
  have h0 : Forges E H all {} {} (({ keys := u }, sv) : S.fresh.OmuState) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, rfl, by simp, by simp, by simp⟩,
      hk, by simp, rfl, by simp, rfl, by simp, by simp⟩
  rw [show (M.at H e t').run (some <$> _) = _ from run_map' (M := M.at H e t') .., at_run, world,
    ev_map, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
  refine lift_bind0 (forge_run hL hE hon A h0 t') ?_
  rintro o - o' - hw
  refine Lift.of_forall fun a ha b hb c => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  obtain ⟨⟨fg, e1, e2, e3⟩, e4⟩ := hw (by simpa using c)
  obtain rfl : o'.1.1.2.forgery.getD (0, [], []) = fg := by rw [e1]; rfl
  dsimp only [Function.comp_def] at hb
  rw [if_pos (show S.fresh.OneMore _ _ from e2)] at hb
  replace hb := (congrArg (fun p => b ∈ (PMF.map (·.1.1) p).support)
    (checks_pass (e := e) (t₀ := t') e4 _ _ _ e3 o'.2)).mp hb
  rw [PMF.pure_map] at hb
  exact (PMF.mem_support_pure_iff _ _).1 hb

variable (L X E) in
/-- A refusal in the last hybrid world is a forgery. -/
theorem refused_le_omu {ok} (hM : M.Pointwise ok) (hL : ∀ H, ok H → S.LastLaws L H)
    (hE : ∀ H, ok H → S.EchoLaw X E H) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.refusedAdv L X .out true u A ≤ S.fresh.omuAdv (S.forger L X E u A) := by
  have := hM.pr_le (ε := 0) (c := S.guarded L X u (S.ahead .out true) A)
    (c' := Prod.fst <$> serve S.fresh.servers (S.fresh.omu (S.forger L X E u A)) {})
    fun H h τ e t => (refused_le_at (hL H h) (hE H h) u A).trans_eq (add_zero _).symm
  rwa [add_zero, pr_true_eq] at this

end Sylvanite.Final.Scheme
