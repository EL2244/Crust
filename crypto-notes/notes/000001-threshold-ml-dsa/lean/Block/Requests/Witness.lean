import Block.Requests.Proof.Top
import Block.Witness.ManyKeys
/-! # The game with lists can be played -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- **A request goes out.** On a loaded block, a list of unspent attempts without a repeat is taken: the party notes its release
and spends each listed attempt, whatever the oracles and the board answer. -/
def Takes : Prop := ∀ [Kit] i n (s : State) h S msg sid l, (∃ b ∈ s.1.loaded sid, b.hold = hold h ∧ b.task.S = S) → l ≠ [] → l.Nodup →
  (∀ a ∈ l, (sid, a) ∉ s.1.spent) →
  Leaves (fun r => r.1.2 = [.release []] ∧ ∀ a ∈ l, (sid, a) ∈ r.2.1.spent) (step i n s (.inl (.sign ⟨h, S, msg, .inr (sid, l)⟩)))
/-- **A control.** A list with a repeat or with a spent attempt is refused, and spends nothing. -/
def Refuses : Prop := ∀ [Kit] i n (s : State) h S msg sid l, (¬ l.Nodup ∨ ∃ a ∈ l, (sid, a) ∈ s.1.spent) →
  step i n s (.inl (.sign ⟨h, S, msg, .inr (sid, l)⟩)) = pure ((none, []), s)
/-- The moves of key generation in run 0, as moves against the scheme with lists. -/
def toLists : (x : Move (scheme Witness.caps)) → Prog (Move (lists Witness.caps)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := lists Witness.caps) z)
  | .step i _ x => Option.map (·.1, []) <$> call (Move.step (S := lists Witness.caps) i 0
      (x.elim (fun _ => .inl (.keygen (lift Witness.com) (.inl (.keygen 0)))) fun y => .inr (.inl y)))
  | .corrupt _ => pure none
  | .ideal c (.inl y) => call (Move.ideal (S := lists Witness.caps) c (.inl y))
  | .ideal c (.inr (.inr (.sum a))) => Option.map (Option.map (·.1)) <$> call (Move.ideal (S := lists Witness.caps) c (.inr (.inr (.sum (Sum.inl a.1, a.2)))))
  | .ideal c (.inr (.inr (.offer i σ p))) => call (Move.ideal (S := lists Witness.caps) c
      (.inr (.inr (.offer i (σ.map fun x => ((Sum.inl x.1.1, x.1.2), x.2)) (p.map fun x => (Sum.inl x.1, x.2))))))
  | .ideal .. => pure none
/-- The forger of `Witness.forger`, which bets on the key. -/
def forger (msg : Bytes) : Adversary (lists Witness.caps) (Forgery τ') := fun _ =>
  (fun f => ⟨raise f.origin, f.msg, f.sig⟩) <$> (Witness.forger msg (seen {1})).via toLists
/-- **The goal of the claims is no empty event.** -/
def Forges : Prop := ∀ [Kit] msg, 0 < forgery' Witness.caps {1} (forger msg)
omit kit in
theorem refuses : Refuses := fun _ _ _ _ _ _ _ _ h => dif_neg fun ok => h.elim (· ok.1) fun ⟨a, m, e⟩ => ok.2 a m e
theorem leaves_via {Z Z' α : Type} {R : Z → Type} {R' : Z' → Type} {P : α → Prop} {q : Prog Z R α} (l : Leaves P q) (h : (x : Z) → Prog Z' R' (R x)) :
    Leaves P (q.via h) := by
  induction q with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_then fun r => ih r (l r)
omit kit in
theorem takes : Takes := fun i n s h S msg sid l ld ne nd fresh => by
  have all (l : List Slot) (m : Machine) (ld : ∃ b ∈ m.loaded sid, b.hold = hold h ∧ b.task.S = S) (nd : l.Nodup) (fresh : ∀ a ∈ l, (sid, a) ∉ m.spent) :
      Leaves (fun r => (l ≠ [] → sends r.1 ≠ []) ∧ m.spent ⊆ r.2.spent ∧ ∀ a ∈ l, (sid, a) ∈ r.2.spent)
        (turns (fun a m => caught (m.step i (run n a) (.inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)))) l m) := by
    induction l generalizing m with
    | nil => exact ⟨fun e => (e rfl).elim, .rfl, nofun⟩
    | cons a l ih =>
      obtain ⟨b, e, hb⟩ := ld
      have one : Leaves (fun r => (∃ p v, r.1 = [.follow b.run, .send p v]) ∧ r.2.loaded = m.loaded ∧ r.2.spent = insert (sid, a) m.spent)
          (caught (m.step i (run n a) (.inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)))) := by
        simp only [Machine.step, Machine.start]
        rw [if_pos ⟨⟨b, e, hb⟩, fresh a List.mem_cons_self⟩, caught_eq]; unfold Machine.online
        rw [show Machine.loaded _ sid = some b from e]
        exact fun _ => ⟨⟨_, _, rfl⟩, rfl, rfl⟩
      rw [turns]
      refine one.bind ?_
      rintro ⟨_, m'⟩ ⟨⟨p, v, rfl⟩, a₁, a₂⟩
      refine (ih m' (a₁ ▸ ⟨b, e, hb⟩) nd.of_cons fun c hc => ?_).bind fun r ⟨_, b₂, b₃⟩ => ⟨fun _ => nofun, fun _ x => b₂ (a₂ ▸ .inr x), fun c hc => ?_⟩
      · rw [a₂]; rintro (x | x)
        exacts [(List.nodup_cons.1 nd).1 ((Prod.mk.inj x).2 ▸ hc), fresh c (List.mem_cons_of_mem _ hc) x]
      · rcases List.mem_cons.1 hc with rfl | hc
        exacts [b₂ (a₂ ▸ .inl rfl), b₃ c hc]
  rw [step, dif_pos ⟨nd, fresh⟩, round]
  refine (leaves_via (all l s.1 ld nd fresh) _).bind fun ⟨z, m⟩ ⟨a, _, b⟩ => ?_
  obtain ⟨e, z', c⟩ := List.exists_cons_of_ne_nil (a ne)
  simp only [show sends z = _ from c, placeOf, List.head?_cons, Option.map_some]
  cases follows z
  exacts [fun _ => ⟨rfl, b⟩, fun _ _ => ⟨rfl, b⟩]
/-- The replies without their notes. -/
def bare : (x : Move (scheme Witness.caps)) → Prog (Move (scheme Witness.caps)) Move.Reply x.Reply
  | .step i k x => Option.map (·.1, []) <$> call (Move.step (S := scheme Witness.caps) i k x)
  | x => call x
def Strays : Move (scheme Witness.caps) → Prop
  | .oracle _ | .step _ 0 (.inr _) | .ideal none (.inl (.name ..)) | .ideal none (.inr (.inr (.offer ..))) => False
  | .step _ k (.inl c) => ¬ (k = 0 ∧ c = .keygen Witness.com (.keygen 0))
  | .ideal none (.inr (.inr (.sum a))) => a.1.attempt ≠ none
  | _ => True
structure Twins (bad : ℕ → Prop) (w : Config (lists Witness.caps)) (r : Config (scheme Witness.caps)) : Prop where
  corrupt : w.log.Corrupt = bad ∧ r.log.Corrupt = bad
  state : ∀ i, (w.state i).1 = r.state i
  near : w.shared.1 = r.shared.1 ∧ Wide w.shared.2 r.shared.2 ∧ w.shared.2.heads = r.shared.2.heads.map (widen id)
  known : ∀ i, Known r.shared.1.1.named i (r.state i) ∧ Offline ((r.state i).runs 0)
  started : ∀ i n c, w.log.Started i n c ↔ n = 0 ∧ c = .keygen (lift Witness.com) (.inl (.keygen 0)) ∧ r.log.Started i 0 (.keygen Witness.com (.keygen 0))
  only : ∀ i n c, r.log.Started i n c → n = 0 ∧ c = .keygen Witness.com (.keygen 0)
  keys : ∀ i y, r.log.Noted i 0 (.key y) → w.log.Noted i 0 (.key y)
theorem twins_move {bad w r} (H : Twins bad w r) (x) (ok : ¬ Strays x) : Sim (fun a b => a.1 = b.1 ∧ Twins bad a.2 b.2)
    ((toLists x).serve (model' _).answer w) ((bare x).serve (model _).answer r) := by
  rcases x with z | ⟨i, k, x⟩ | _ | ⟨_ | _, y⟩
  · exact .ask z fun _ => .ret ⟨rfl, H⟩
  · obtain ⟨rfl, hx⟩ : k = 0 ∧ ∀ c, x = .inl c → c = .keygen Witness.com (.keygen 0) := by
      rcases x with c | _
      · exact (not_not.1 (by cases k <;> exact ok) : _ ∧ _).imp_right fun e _ d => by cases d; exact e
      · cases k; exacts [⟨rfl, nofun⟩, (ok trivial).elim]
    simp only [toLists, bare, Common.serve_map, serve_call]
    set X : Command τ' ⊕ In ⊕ Reply := x.elim (fun _ => .inl (.keygen (lift Witness.com) (.inl (.keygen 0)))) fun y => .inr (.inl y) with hX
    have gr : (¬ r.log.Corrupt i ∧ (model _).allows r.log i 0 x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i 0 c)) ↔ Guard w.log i 0 X := by
      refine and_congr (H.corrupt.1 ▸ H.corrupt.2 ▸ .rfl) (and_congr (iff_of_true (le_trans (Set.encard_le_encard (t := ∅) ?_) (by simp))
        (le_trans (Set.encard_le_encard (t := ∅) ?_) (by simp))) (by
          cases x <;> simp only [hX, Sum.elim_inl, Sum.elim_inr, Sum.isLeft, H.started, forall_true_left, Bool.false_eq_true, false_imp_iff]
          exact ⟨fun a _ b => a _ b.2.2, fun a c b => a _ ⟨trivial, rfl, (H.only _ _ _ b).2 ▸ b⟩⟩))
      · rintro _ ⟨_, _, _, d | ⟨_, _, d⟩⟩
        · cases hx _ d
        · cases (H.only _ _ _ d).2
      · rintro _ ⟨_, _, _, _, -, d | ⟨_, _, d⟩⟩
        · cases x <;> cases hX.symm.trans d
        · cases ((H.started ..).1 d).2.1
    by_cases g : Guard w.log i 0 X
    swap; · rw [Model.answer, Model.answer, if_neg g, if_neg (gr.not.2 g)]; exact .ret ⟨rfl, H⟩
    have st : step i 0 (w.state i) X = aside i 0 (w.state i) x := by
      rcases x with c | _; exacts [by cases hx c rfl; rfl, rfl]
    rw [lists_step H.corrupt.1 g, one_step H.corrupt.2 (gr.2 g), st, aside, Common.serve_map, serve_via, H.state]
    refine .draw _ fun _ => ?_
    show Sim _ (_ <$> _ <$> _ <$> _) (_ <$> _ <$> _)
    simp only [Functor.map_map]
    refine ((solo_step (i := i) (k := 0) ⟨(H.known i).1, rfl, fun _ _ => rfl, (H.known i).2⟩ x fun q e => nomatch hx _ e).serve
      (wide_call (H.corrupt.1 ▸ g.1) (w₀ := (w.shared.1, { w.shared.2 with heads := [] })) (z₀ := r.shared)) (s := w.shared) (s' := r.shared)
      ⟨H.near.1, rfl, H.near.2.1, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, H.near.2.2⟩).map fun ⟨ρ, z'⟩ ⟨_, z⟩ ⟨⟨e, K, _⟩, B⟩ => ?_
    cases (e : ρ = _)
    refine ⟨rfl, ⟨corrupt_add.trans H.corrupt.1, corrupt_add.trans H.corrupt.2⟩, fun j => by by_cases c : j = i <;> simp [c, H.state],
      ⟨B.1, B.2.2.1, B.2.2.2.2⟩, fun j => ?_, fun j n c => ?_, fun j n c a => ?_, fun j y a => noted_add.2 ((noted_add.1 a).imp (H.keys j y)
        fun a => ⟨a.1, rfl, List.mem_filterMap.2 ⟨_, a.2.2, rfl⟩⟩)⟩
    · show Known z.1.1.named j _ ∧ _
      rw [B.2.1]
      by_cases c : j = i
      exacts [by subst c; simp only [update_self]; exact ⟨K.known, K.off⟩, by simp only [update_of_ne c]; exact H.known j]
    · rcases x with d | _
      · cases hx d rfl; simp only [started_add, H.started, hX, Sum.elim_inl, Sum.inl.injEq]; grind
      · simp [started_add, H.started, hX]
    · exact (started_add.1 a).elim (H.only j n c) fun a => ⟨a.2.1, hx _ a.2.2⟩
  · exact (ok trivial).elim
  swap; · rcases y with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> exact (ok trivial).elim
  rcases y with (⟨sid, t, N⟩ | _ | _ | _) | _ | a | _ | _ | ⟨i, σ, p⟩ <;> first | exact (ok trivial).elim | simp only [toLists, bare, Common.serve_map, serve_call]
  · rw [lists_ideal H.corrupt.1 (c := none) nofun (v := ((), (w.shared.1.1.name _ bad sid t N, w.shared.1.2), w.shared.2)) rfl, model,
      ideal_yes H.corrupt.2 (c := none) nofun (v := ((), (r.shared.1.1.name _ bad sid t N, r.shared.1.2), r.shared.2)) rfl]
    have up (o x) (a : r.shared.1.1.named o = some x) : (r.shared.1.1.name Witness.caps bad sid t N).named o = some x := by
      simp only [name_eq]; split_ifs with e
      exacts [(update_of_ne (fun d => nomatch (d ▸ e.1).symm.trans a) ..).trans a, a]
    have b {i s t' o k} (a : Batch r.shared.1.1.named i s t' o k) : Batch (r.shared.1.1.name Witness.caps bad sid t N).named i s t' o k :=
      ⟨⟨a.1.1.imp fun _ => up _ _, a.1.2⟩, a.2⟩
    exact .ret ⟨rfl, { H with
      near := ⟨by rw [H.near.1], H.near.2⟩
      known := fun i => ⟨⟨fun s x a => b ((H.known i).1.1 s x a), fun k s t o x L a => b ((H.known i).1.2 k s t o x L a)⟩, (H.known i).2⟩ }⟩
  · rw [lists_ideal H.corrupt.1 (c := none) nofun rfl, model, ideal_yes H.corrupt.2 (c := none) nofun rfl]
    refine .ret ⟨congrArg some ?_, H⟩
    simp only [Board.look, Channels.total, H.near.2.1.sent, if_pos (not_not.1 ok), Option.isSome_map]
    split_ifs
    · exact congrArg some ((Prod.fst_sum ..).trans (Finset.sum_congr rfl fun j _ => by cases r.shared.2.sent a j <;> rfl))
    · rfl
  · rw [lists_ideal H.corrupt.1 (c := none) nofun rfl, model, ideal_yes H.corrupt.2 (c := none) nofun rfl]
    have W := H.near.2.1
    refine .ret ⟨rfl, { H with near := ⟨H.near.1, ⟨W.1, W.2, W.3, W.4, fun j => ?_, fun j => ?_⟩, H.near.2.2⟩ }⟩
    · by_cases e : j = i <;> cases σ <;> simp [Board.look, e, W.offer, narrow]
    · by_cases e : j = i <;> cases p <;> simp [Board.look, e, W.leave, narrow]
open Witness in
theorem tame (msg x) : (Witness.forger msg x).Calls (Strays ·) 0 ∧ (Witness.forger msg x).via bare = Witness.forger msg x := by
  have one {y : Move (scheme caps)} (h : ¬ Strays y) : (call y : Relay _).Calls (Strays ·) 0 := .call_zero (o := (Strays ·)) (decide_eq_false h) 0
  have g (y) : (go 0 (.inr y)).Calls (Strays ·) 0 := (one id).map
  have r {y t L} (h : (go 0 y).Calls (Strays ·) 0) : (Witness.round 0 y ⟨0, t, none, L⟩).Calls (Strays ·) 0 :=
    .bind h fun _ => .bind (one (by exact fun e => e rfl)) fun _ => .pure _ 0
  have v {y p} : (vow 0 y p).Calls (Strays ·) 0 := .bind (g ..) fun _ => .bind (one id) fun _ => .bind (g ..) fun _ => .pure _ 0
  have k : keygen.Calls (Strays ·) 0 := .bind (one id).map fun _ => .bind (r (one (by exact fun e => e ⟨rfl, rfl⟩)).map) fun _ => .bind (r (g ..)) fun _ =>
    .bind v fun _ => .bind (r (g ..)) fun _ => .bind v fun _ => .bind (g ..) fun _ => .pure _ 0
  have o (z) : (oracle z).Calls (Strays ·) 0 := one id
  refine ⟨.bind k fun _ => .bind (o _) fun _ => .bind (.via (k := 0) (o := fun _ => false) o (.none _ 0)) fun _ => .bind (o _) fun _ => .pure _ 0, ?_⟩
  have g' (n y) : (go n y).via bare = go n y := by
    simp only [go, via_map, via_call, bare, Functor.map_map]; congr; funext r; cases r <;> rfl
  have o' (z) : (oracle z).via bare = oracle z := via_call ..
  have l' (y) : (Witness.look y).via bare = Witness.look y := via_call ..
  simp only [Witness.forger, keygen, Witness.round, vow, Witness.name, via_bind, via_map, via_pure, via_via, g', o', l', via_call, bare]
theorem Twins.wins {bad w r} (H : Twins bad w r) (f : Forgery τ) :
    ((model _).unanswered 4 f r).Le ((model' _).unanswered 4 ⟨raise f.origin, f.msg, f.sig⟩ w) := by
  simp only [Model.unanswered, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  refine .bind fun _ => .bind fun _ => .ret fun ⟨⟨ok, b, fit⟩, _⟩ => ?_
  have hon {c} : (model' _).Honest w.log (raise f.origin) c ↔ (model _).Honest r.log f.origin c := by
    simp only [Model.Honest, party₁, party', H.corrupt.1, H.corrupt.2, model, model', capped, Model.static, false_and]
  have fit' : (model' _).Fit w.log (raise f.origin) := by have := fit _ .first; simp only [Model.Fit, hon] at this ⊢; exact this
  have few {P : ℕ → Prop} (n : ∀ c, ¬ P c) : ¬ (model' _).Enough w.log (raise f.origin) P := fun e =>
    absurd (le_trans e (Finset.card_le_card fun c a => by rw [@Finset.mem_filter _ _ (_)] at a ⊢; exact ⟨a.1, a.2.resolve_left (n c)⟩)) (not_le.2 fit'.1)
  have still {new} : ¬ (model' _).Agreed w.log true (raise f.origin) new := fun ⟨_, a⟩ =>
    few (fun c p => let ⟨_, p⟩ := party'.1 p; nomatch ((H.started ..).1 p).2.1) a
  have line {h} (l : (model' _).Line w.log true (raise f.origin) h) : h = raise f.origin := by
    induction l with
    | first => rfl
    | next _ a _ _ ih => exact absurd (ih ▸ a) still
  refine ⟨⟨ok, ⟨?_, fun h a => ?_⟩⟩, fun h l ⟨q, _, a, _⟩ => ?_⟩
  · obtain ⟨i, m, b⟩ := b.resolve_left id
    obtain ⟨n, _, st, nt⟩ := party₁.1 b
    obtain ⟨rfl, c⟩ := H.only _ _ _ st
    refine .inr ⟨i, m, party'.2 ⟨0, .inl (.keygen 0), (H.started ..).2 ⟨rfl, ?_, c ▸ st⟩, H.keys _ _ nt⟩⟩
    rw [← (Command.keygen.inj c).1]; rfl
  · obtain rfl : h = raise f.origin := by
      induction a with
      | first => rfl
      | next _ a ih => exact absurd (ih ▸ a) still
    exact fit'
  · cases line l
    exact few (fun c ⟨_, p⟩ => let ⟨_, p, _⟩ := party'.1 p; nomatch ((H.started ..).1 p).2.1) a
omit kit in
theorem forges : Forges := fun msg => by
  refine (Witness.forges msg).trans_le (.trans (Prog.Le.pr _ ?_) (larger ..))
  have e : (model' _).play {1} (forger msg) = .draw Stock.key fun s => (forger msg (seen' {1})).serve (model' _).answer
      ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), .init _⟩ := rfl
  have P : Sim (fun a b => a.1 = ⟨raise b.1.origin, b.1.msg, b.1.sig⟩ ∧ Twins (· ∈ ({1} : Finset ℕ)) a.2 b.2) ((model' _).play {1} (forger msg))
      ((model _).play {1} (Witness.forger msg)) := by
    rw [e, scheme_play]
    refine .draw _ fun s => ?_
    obtain ⟨t₁, t₂⟩ := tame msg (seen {1})
    rw [forger]
    generalize Witness.forger msg (seen {1}) = p at t₁ t₂ ⊢
    have e {r} : p.serve (model _).answer r = id <$> p.serve (fun x r => (bare x).serve (model _).answer r) r := by rw [id_map, ← serve_via, t₂]
    rw [Common.serve_map, serve_via, e]
    refine (Sim.serve (Rel := Twins (· ∈ ({1} : Finset ℕ))) (fun x w r l H => twins_move H x (by simpa using l)) _ t₁ ?_).map fun _ _ t => ⟨by rw [t.1]; rfl, t.2⟩
    exact ⟨⟨by funext; simp [Log.Corrupt], by funext; simp [Log.Corrupt]⟩, fun _ => rfl, ⟨rfl, ⟨fun _ _ _ => (ite_self _).symm, fun _ _ => rfl,
      fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩, fun _ => ⟨⟨nofun, nofun⟩, nofun⟩, by simp [Log.Started], by simp [Log.Started], by simp [Log.Noted]⟩
  refine P.2 _ _ ?_
  rintro ⟨f, r⟩ ⟨_, w⟩ ⟨rfl, H⟩
  exact H.wins f
end Block.Requests
