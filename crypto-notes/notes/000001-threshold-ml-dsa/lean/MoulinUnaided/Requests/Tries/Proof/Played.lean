import MoulinUnaided.Requests.Tries.Proof.One
import MoulinUnaided.Requests.Tries.Witness
import MoulinUnaided.Requests.Played
import MoulinUnaided.Refused.Keyed.Proof.Path
/-! # The path of the relay, behind the screen -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active (Ora)
set_option linter.unusedSectionVars false
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Common.Channels hiding Fine
open Active.Keyed (Fine)
open IdealSigner (Oracle)
namespace Screen
open MoulinUnaided.Played
open OneKey (seat)
open OneKey.Played (G₃ trio limits made loaded stored fine0 origin0)
open MoulinUnaided.Requests.Played (caps Moves Net Codes relay forger opening signing inEngine resource oracle go need paths handing isStored)
open Bare (opened)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open Active.Keyed (any members seated turn_fine unvoided_pos)
open Active.Played (unvia only no_extra read_walk)
open MoulinUnaided.Witness (table mem_unif)
variable {T : Tools G₃} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Cfg 1 caps T limits 4}
theorem keyFor_of {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {sid t a b i j} (hi : seat (C := C) (R := R) t a = some i) (hj : seat (C := C) (R := R) t b = some j) :
    keyFor T ((sid, t), min a b, max a b) = .inl (match t with
      | .keygen _ => .inr (T.name sid)
      | .batch old k .. => .inl (k.com.label, old)
      | .reshare old k S _ => if a ∈ S ∧ b ∈ S then .inl (k.com.label, old) else .inr (T.name sid), min i j, max i j) := by
  rcases le_total a b with c | c
  · simp only [keyFor, min_eq_left c, max_eq_right c, hi, hj]; cases t <;> rfl
  · simp only [keyFor, min_eq_right c, max_eq_left c, hi, hj, min_comm j i, max_comm j i, and_comm]; cases t <;> rfl
section
open OneKey.Played (first)
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem active_walk (hF : EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] {a b : Fin σ.n}
    {win : Goal (Requests.heard caps T limits 4).onBoard α} {win' : Goal (opened caps T limits 4).onBoard α}
    (e : ∀ a w, (Requests.logged win a w).via (forget T) = Bare.logged win' a (across w)) {p : Moves T α}
    (h : Played.Reaches table (Bare.logged win').onWire p) (ct G) : Walk (Crossed.onPath (π := plan T) (Z := X) (K := Octets 32) table (flat T)
      ((made, nonces made 0), 0, 1) a b ct G) (Requests.game (κ := κ) win (handing a b p)) 0 True 2 := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) hF hR e g fun _ => p
  replace w := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) ((hR τ' _ _ _ _ _ rounds' _ T.suite (Requests.board caps T limits 4) {2} _).2 _)) no_extra
  have root {k : PairKey T} (q : k = .inl first ∨ k = .inl (stored old)) : (keys T).root k = some (s, isStored k) := by
    rcases q with rfl | rfl
    exacts [rfl, by show some ((T.name old, _), true) = _; rw [name]; rfl]
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
      .ask (.inr ((s, true), b, σ.host a, c)) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ') (Requests.board caps T limits 4) {2} (Requests.logged win) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ') (A := fun _ => p.via Requests.up) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
  · refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun _ => ?_))))
    show (p.via _).via _ = (p.via _).via _
    rw [via_via, via_via]
    exact congrArg p.via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact .ask (ct a) 0 (.call ⟨rfl, rfl⟩) (.ask (ct b) 0 (.call ⟨rfl, rfl⟩) (.ask () 1 (.call (.inl ⟨rfl, rfl, rfl⟩))
      (.ask () 2 (.call (.inr ⟨rfl, rfl, rfl⟩)) (.ret _ _))))
  suffices ∃ u, Walk _ _ 2 True u ∧ u = 2 by obtain ⟨_, m, rfl⟩ := this; exact m
  refine w.sim (I := fun _ u => u = 2) ?_ 2 rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨2, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ 2 ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root (ok.imp (congrArg _) (congrArg _)), rfl⟩ (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root ok, rfl⟩ (.ret _ _)
end
abbrev first (T : Tools G₃) : (plan T).S := ((made, nonces made 0), 0, 1)
def Later (T : Tools G₃) (t : Job trio {2} 256) : Prop := ∃ old, t = loaded old ∧ T.name old = (first T).1
/-- The moves of the relay in the engine, in key generation (`b`) or after it. -/
def engineOk (T : Tools G₃) (b : Bool) : Played.Asked T → Prop
  | .inl (.start j t) => j ≠ (2 : Fin 3) ∧ if b then t = made else Later T t
  | .inl (.begin k ns) => k < 2 → ns = nonces made 0
  | .inl (.pass k v _) => k < 2 → T.name v.sid = (first T).1
  | _ => True
def moveOk (T : Tools G₃) (b : Bool) : Move (Real (closed caps T limits 4) T.suite) → Prop
  | .ideal c (.inl (.engine y)) => c = none ∧ engineOk T b y
  | .step _ _ (.inr (_, .passed ..)) => False
  | _ => True
def starts : Move (Real (closed caps T limits 4) T.suite) → Bool | .ideal _ (.inl (.engine (.inl (.start ..)))) => true | _ => false
structure Seen (b : Bool) (m : ℕ) (w : Known T σ) : Prop where
  keyed : ∀ c, (w.keyed (first T, c)).isSome
  runs : ∀ k, ∀ y ∈ w.runs[k]?, y.1 ≠ (2 : Fin 3) ∧ (y.2 = made ∧ k < 2 ∨ Later T y.2)
  nonces : ∀ k < 2, ∀ ns ∈ w.nonces k, ns = nonces made 0
  room : b → w.runs.length + m ≤ 2
theorem Seen.ready {b m} (h : Seen b m w) (k) : w.Ready k := fun y e ns n j m o => by
  obtain ⟨i, t⟩ := y
  obtain ⟨i₂, q⟩ := h.runs k _ e
  have j₂ : j ≠ 2 := fun x => o (by rw [x]; exact Finset.mem_singleton_self _)
  have mm : min i j = 0 ∧ max i j = 1 := by
    have := (Finset.mem_erase.1 m).1
    exact (by decide : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → j ≠ i → min i j = 0 ∧ max i j = 1) i j i₂ j₂ this
  refine ⟨(first T, decide (i = 1)), h.keyed _, ?_⟩
  rw [mm.1, mm.2]
  rcases q with ⟨rfl, l⟩ | ⟨old, rfl, name⟩
  · cases h.nonces k l ns n; exact ⟨_, rfl, rfl⟩
  · exact ⟨((T.name old, 0, 1), true), rfl, by rw [name]⟩
theorem Seen.serves {b m} (h : Seen b m w) {k} {v : Entry} (o : k < 2 → T.name v.sid = (first T).1) : ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) := by
  intro y e i hi j hj ci cj ne
  have key {t : Task} (sub : members t ⊆ {0, 1, 2}) (hi : i ∈ members t) (hj : j ∈ members t)
      {d} (root : (keys T).root (keyFor T ((v.sid, t), min 0 1, max 0 1)) = some (first T, d)) :
      ∃ s, (w.keyed s).isSome ∧ later s i ((v.sid, t), min i j, max i j) := by
    have : min i j = 0 ∧ max i j = 1 := by
      have a := sub hi; have b := sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b ci cj; omega
    rw [this.1, this.2]; exact ⟨_, h.keyed _, _, root, rfl⟩
  have all (S : Finset (Fin 3)) : S.image trio.card ⊆ {0, 1, 2} := fun x m => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
    exact (by decide : ∀ z : Fin 3, z.val ∈ ({0, 1, 2} : Finset ℕ)) z
  obtain ⟨y, t⟩ := y
  obtain ⟨-, ⟨rfl, l⟩ | ⟨old, rfl, name⟩⟩ := h.runs k _ e
  · refine key (d := false) (Finset.union_subset (all _) (all _)) hi hj ?_
    rw [keyFor_of (T := T) (t := taskOf v.key made) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name v.sid, _), false) = _
    rw [o l]; rfl
  · refine key (d := true) (Finset.union_subset (all _) (Finset.empty_subset _)) hi hj ?_
    rw [keyFor_of (T := T) (t := taskOf v.key (loaded old)) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name old, _), true) = _
    rw [name]; rfl
section
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} {party : Fin σ.U → Fin Z.n}
  {w : Known T σ} {g : Cfg G Q T L n}
theorem lost_stays (p : Read' T κ σ X β) (t : Table T κ σ × Prop) (h : t.2) : Leaves (·.2.2) (p.serve (Crossed.gate party) t) := by
  refine leaves_state (B := fun t : Table T κ σ × Prop => t.2) ?_ p h
  rintro ((y | y | ⟨s, a, u, c⟩) | ⟨b, x⟩) t h
  · exact fun _ => h
  · exact fun _ => h
  · simp only [Crossed.gate]; split_ifs; exacts [fun _ => h, h]
  · rw [Crossed.gate]; split; exacts [fun _ => h, trivial]
theorem played_lost (p : Prog (Asked Q T L n κ σ X) Asked.Ans β) (t : Table T κ σ × Prop) (h : t.2) : Leaves (·.2.2) (played party p g t) := lost_stays _ t h
theorem gate_keeps {p : Heard Q T κ σ X β} {P} (h : Fine (fun | .inl (.inr _) => False | _ => True) any P p) (t : Table T κ σ × Prop) :
    Leaves (fun r => P r.1 ∧ r.2.1 = t.1) ((sided p).serve (Crossed.gate party) t) := by
  refine Fine.ends (ok := fun _ => True) (Fine.serve (ok := fun | .inl (.inr (.inr _)) => False | _ => True) (may := any)
    (I := fun u : Table T κ σ × Prop => u.1 = t.1) ?_ (Fine.via ?_ h) rfl)
  · rintro ((y | y | y) | ⟨b, x⟩) t o h
    · exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
    · exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
    · exact o.elim
    · rw [Crossed.gate]; split; exacts [⟨trivial, fun _ _ => ⟨trivial, h⟩⟩, ⟨trivial, h⟩]
  · rintro (((z | (_ | _) | _) | _) | _) o <;> first | exact o.elim | exact ⟨trivial, fun _ _ => trivial⟩ | trivial
theorem read_fine {x : Move (Real (heard G Q T L n) T.suite)} {P} (h : Fine (fun _ => True) any P ((carry x).serve (wired (board G Q T L n)).answer g)) :
    Fine (fun | .inl (.inr _) => False | _ => True) any P (reading (RX := Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) (board G Q T L n) (.inl x) g) :=
  Fine.via (fun y o => by cases y <;> exact ⟨o, fun _ _ => trivial⟩) h
theorem ideal_keeps {c x P} (h : Fine (fun _ => True) any P (answer (.ideal c x) g)) (t : Table T κ σ × Prop) :
    Leaves (fun r => P r.1 ∧ r.2.1 = t.1) (played (X := X) party (call (.inl (.ideal c x))) g t) := by
  rw [played, raised, via_call]
  simp only [up, Prog.via, Prog.bind, Prog.serve]
  exact gate_keeps (Fine.bind (read_fine (P := P) (x := .ideal c x) (Fine.bind h fun _ => id)) fun _ => id) t
theorem engine_reads (c : Option ℕ) (hc : ∀ i ∈ c, g.log.Corrupt i) (y) (hy : isBase Q T.engine y = false) {a}
    (h : Fine (·.isRight) any (· = (a, g.shared.1.1.2)) (EngineWire.Named.lines T.wider (rules n) L g.shared.1.1.1 y g.shared.1.1.2)) :
    Fine (fun _ => True) any (fun r => r.1 = some (some a) ∧ r.2 = g) (answer (.ideal c (.inl (.engine y))) g) := by
  have op {γ : Type} {P : γ → Prop} {p : Prog (Ora (Z.setup C R)) (Active.Ora.Ans _) γ} (h : Fine (fun _ => True) any P p) :
      Fine (fun _ => True) any P (p.via (oraL (τ := τ') (Γ := T.suite))) := Fine.via (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) h
  refine .ite (fun _ => Fine.map (Fine.map (op (.ite (fun b => ?_) fun _ => Fine.map ?_)))) fun c => absurd hc c
  · rw [hy] at b; cases b
  refine (Fine.serve (I := (· = g.shared.1.2)) ?_ h rfl).mono ?_
  · rintro (_ | y) _ o rfl
    · cases o
    · exact ⟨trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  · rintro ⟨_, _⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
attribute [local irreducible] EngineWire.Named.lines played in
theorem idle_leaves (I : Inv w g) {k} (m : k ∉ w.moved) (v tags) (t : Table T κ σ × Prop) :
    Leaves (fun r => (r.1.1 = some (some none) ∧ r.1.2 = g) ∧ r.2.1 = t.1)
      (played (X := X) party (call (R := Asked.Ans) (Sum.inl (.ideal none (.inl (.engine (.inl (.pass k v tags))))))) g t) :=
  ideal_keeps (engine_reads none (fun _ e => by cases e) (.inl (.pass k v tags)) rfl (a := none) (EngineWire.Keyed.lines_idle I.eng m v tags)) t
end
theorem played_ret (a : β) (t) : played (X := X) (κ := κ) party (.ret a) g t = .ret ((a, g), t) := rfl
theorem played_draw {γ : Type} (d : PMF γ) (k : γ → Prog (Asked caps T limits 4 κ σ X) Asked.Ans β) (t) :
    played party (.draw d k) g t = .draw d fun b => played party (k b) g t := rfl
attribute [local irreducible] Known.Ready Known.Serves played in
theorem lift {B : Host _ Unit} {b : Bool} (p : Moves T β) {m} (ok : Fine (moveOk T b) any (fun _ => True) p) (few : b → p.Calls starts m) {t : Table T κ σ}
    (I : Inv w g) (A : Agree w t) (S : Seen b m w) {a g' t'} (l : ¬ t'.2)
    (r : Walk B (played (X := X) party (p.via fun y => .ask (.inl y) .ret) g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played (X := X) party ((p.via fun y => .ask (.inl y) .ret).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () ∧
      Inv w' g' ∧ Agree w' t'.1 ∧ t'.2 = False ∧ Seen b 0 w' := by
  induction p generalizing w g t m with
  | ret x =>
    erw [played_ret] at r
    cases r; exact ⟨w, by erw [played_ret]; exact .ret _ _, I, A, rfl, S.keyed, S.runs, S.nonces, fun h => (Nat.le_add_right _ m).trans (S.room h)⟩
  | draw d k ih =>
    erw [played_draw] at r
    cases r with | draw c hc r => exact (ih c (ok c) (fun h => few h c) I A S r).imp fun _ q => ⟨by erw [played_draw]; exact .draw c hc q.1, q.2⟩
  | ask x k ih =>
    rw [Prog.ask_eq, via_bind, via_call, played_bind, show (Prog.ask (.inl x) .ret : Prog (Asked caps T limits 4 κ σ X) Asked.Ans _) =
      call (R := Asked.Ans) (Sum.inl x) from rfl] at r
    rw [Prog.ask_eq, via_bind, via_call, serve_seq, played_bind, show (Prog.ask (.inl x) .ret : Prog (Asked caps T limits 4 κ σ X) Asked.Ans _) = call (R := Asked.Ans) (Sum.inl x) from rfl,
      serve_call]
    obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
    have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
    suffices ∃ w₁, Walk B (played (X := X) party (screen party (.inl x) w) g (t, False)) () (((y, w₁), g₁), t₁, l₁) () ∧
        Seen b (m - (starts x).toNat) w₁ by
      obtain ⟨w₁, q, S₁⟩ := this
      obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A _)
      exact (ih y (ok.2 y trivial) (fun h => (few h).2 y) I₁ A₁ S₁ r₂).imp fun _ u => ⟨q.bind u.1, u.2⟩
    have pass (f : x.Reply → Known T σ) : Walk B (played (X := X) party (.ask (.inl x) fun r => .ret (r, f r)) g (t, False)) () (((y, f y), g₁), t₁, l₁) () := by
      rw [Prog.ask_eq, played_bind]; exact r₁.bind (by erw [played_ret]; exact .ret _ _)
    have o := ok.1
    rcases x with z | ⟨i, n, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | (_ | ⟨j, u⟩ | ⟨n, ns⟩ | ⟨n, r, held, sum, tags⟩ | ⟨n, v, tags⟩ | _ | _) | _) | _⟩
    any_goals first | exact ⟨w, pass fun _ => w, S⟩ | exact o.elim
    · refine ⟨_, pass _, ?_⟩
      have room (h : b) : w.runs.length + (m - 1) + 1 ≤ 2 := by have := S.room h; have := (few h).1; simp only [starts, Bool.toNat_true] at this; omega
      split_ifs
      swap; · exact ⟨S.keyed, S.runs, S.nonces, fun h => (Nat.le_succ _).trans (room h)⟩
      refine ⟨S.keyed, fun k y e => ?_, S.nonces, fun h => by have := room h; simp only [List.length_append, List.length_singleton, starts, Bool.toNat_true]; omega⟩
      rcases lt_or_ge k w.runs.length with q | q
      · exact S.runs k y ((List.getElem?_append_left q).symm.trans e)
      · replace e := (List.getElem?_append_right q).symm.trans e
        rw [List.getElem?_singleton] at e
        split_ifs at e; cases e
        refine ⟨o.2.1, ?_⟩
        cases b
        exacts [.inr o.2.2, .inl ⟨o.2.2, by have := room rfl; omega⟩]
    · refine ⟨_, pass _, ?_⟩
      split_ifs
      swap; · exact S
      refine ⟨S.keyed, S.runs, fun k q ns' e => ?_, S.room⟩
      by_cases x : k = n
      · subst x; cases (update_self ..).symm.trans e; exact o.2 q
      · exact S.nonces k q ns' ((update_of_ne x ..).symm.trans e)
    · simp only [screen, if_pos (S.ready n)]
      refine ⟨_, pass _, ?_⟩
      split_ifs; exacts [⟨S.keyed, S.runs, S.nonces, S.room⟩, S]
    · have sv := S.serves (k := n) (v := v) o.2
      have rd := S.ready n
      by_cases nm : n ∈ w.moved
      · simp only [screen]
        rw [if_pos ⟨rd, nm, sv⟩]
        exact ⟨_, pass _, S.keyed, S.runs, S.nonces, S.room⟩
      simp only [screen, nm, false_and, and_false, if_false]
      obtain rfl := o.1
      obtain ⟨⟨e, e₁⟩, e₂⟩ := walk_leaves r₁ (idle_leaves I nm v tags (t, False))
      cases e; cases e₁; cases e₂; cases eq_false nl
      exact ⟨w, by erw [played_ret]; exact .ret _ _, S⟩
def tailOk (t : Job trio {2} 256) (o : ℕ) (v : Engine.Piece → Entry) : Played.Asked T → Prop
  | .inl (.start ..) => False | .inl (.begin k ns) => o ≤ k ∧ ns = nonces t o | .inl (.pass k u _) => k = o ∧ ∃ d, u = v d | _ => True
theorem session_tail (t o s n v) : ∃ f, EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider t o s (rules 4) n v =
    turn (crowd t) false (fun _ j => EngineWire.Played.move (.start j t)) >>= f ∧ ∀ x, Fine (tailOk t o v) any (fun _ => True) (f x) := by
  have toss (e d r) : Fine (tailOk t o v) any (fun _ => True) (EngineWire.Played.tossed (F := (rest caps trio {2} 256).face) (Γ := T.engine) e d r) :=
    Fine.bind (P := fun _ => True) (Fine.mapM fun _ _ => Fine.map (by exact ⟨trivial, fun _ _ => trivial⟩)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have step (z i) : Fine (tailOk t o v) any (fun _ => True) (EngineWire.Played.round T.wider t o (rest caps trio {2} 256).face ((rules 4).lay t) z i) := by
    refine (turn_fine fun _ _ _ => by exact ⟨trivial, fun _ _ => trivial⟩).bind fun _ _ => (turn_fine fun _ j _ => ?_).bind fun _ _ => trivial
    split
    · refine Fine.bind (P := fun _ => True) ?_ fun _ _ _ => trivial
      rename_i m _ _
      cases m.echo; exacts [trivial, toss ..]
    · trivial
  have loop (l : List ℕ) (z) : Fine (tailOk t o v) any (fun _ => True)
      (l.foldlM (EngineWire.Played.round T.wider t o (rest caps trio {2} 256).face ((rules 4).lay t)) z) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact (step z x).bind fun _ _ => ih _
  refine ⟨_, rfl, fun _ => (turn_fine fun c _ _ => by exact ⟨⟨Nat.le_add_right .., rfl⟩, fun _ _ => trivial⟩).bind fun _ _ =>
    (turn_fine fun _ j _ => ?_).bind fun _ _ => (loop _ _).bind fun z _ => Fine.bind (P := fun _ => True) ?_ fun _ _ => trivial⟩
  · refine fun _ => ?_
    show Fine _ _ _ (EngineWire.Played.vows _ j >>= _)
    refine Fine.bind (P := fun _ => True) (Fine.map (Fine.mapM fun e _ => ?_)) fun _ _ => trivial
    exact .ite (fun _ => Fine.map ⟨trivial, fun _ _ => trivial⟩) fun _ => trivial
  · cases (Engine.honest t.old).head?; exacts [trivial, ⟨⟨rfl, _, rfl⟩, fun _ _ => trivial⟩]
theorem session_fine {b t o} (ht : if b then t = made else Later T t) (hn : o < 2 → nonces t o = nonces made 0) (s n) {v : Engine.Piece → Entry}
    (hv : ∀ d, o < 2 → T.name (v d).sid = (first T).1) :
    Fine (engineOk T b) any (fun _ => True) (EngineWire.Played.session (F := (rest caps trio {2} 256).face) T.wider t o s (rules 4) n v) := by
  obtain ⟨f, e, h⟩ := session_tail (T := T) t o s n v
  rw [e]
  refine Fine.bind (turn_fine fun _ j m => ?_) fun _ _ => (h _).weaken ?_
  · refine ⟨⟨?_, ht⟩, fun _ _ => trivial⟩
    rintro rfl; exact (Finset.mem_sdiff.1 (EngineWire.Played.mem_crowd.1 m)).2 (by decide)
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact fun l => q.2.trans (hn (q.1.trans_lt l))
    · obtain ⟨rfl, d, rfl⟩ := q; exact hv d
/-- A relay that may stop makes moves of this kind alone. -/
def Mild (b : Bool) (p : Net T β) : Prop := Fine (moveOk T b) any (fun _ => True) p.run
theorem Mild.bind {b} {γ : Type} {p : Net T β} {f : β → Net T γ} (hp : Mild b p) (hf : ∀ x, Mild b (f x)) : Mild b (p >>= f) :=
  Fine.bind hp fun | some x, _ => hf x | none, _ => trivial
def calm : T.suite.Proof → Prop | .passed .. => False | _ => True
def Plain (e : ℕ → T.suite.Proof) : Prop := ∀ i, calm (e i)
theorem Mild.need {b} {γ : Type} {x : Option β} {f : β → Net T γ} (hf : ∀ x, Mild b (f x)) : Mild b (need x >>= f) := by cases x; exacts [trivial, hf _]
theorem mild_go {b} (i n x) {e : T.suite.Proof} (h : calm e) : Mild b (go i n x e) := by
  refine Fine.map ⟨?_, fun _ _ => trivial⟩
  rcases x with _ | _; · trivial
  cases e <;> first | trivial | exact h
theorem mild_round {b} (n x) {e} (h : Plain (T := T) e) (u) : Mild b (Played.round n x e u) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => .need fun _ => .need fun _ => trivial
theorem mild_both {b} (n x) {e} (h : Plain (T := T) e) : Mild b (Played.both n x e) :=
  (mild_go _ _ _ (h 0)).bind fun _ => (mild_go _ _ _ (h 1)).bind fun _ => trivial
def Gives (b : Bool) (P : β → Prop) (p : Net T β) : Prop := Fine (moveOk T b) any (fun r => ∀ x ∈ r, P x) p.run
theorem Mild.gives {b} {γ : Type} {p : Net T β} {f : β → Net T γ} {P} (hp : Mild b p) (hf : ∀ x, Gives b P (f x)) : Gives b P (p >>= f) :=
  Fine.bind hp fun | some x, _ => hf x | none, _ => nofun
theorem Gives.need {b} {γ : Type} {x : Option β} {f : β → Net T γ} {P} (hf : ∀ x, Gives b P (f x)) : Gives b P (need x >>= f) := by cases x; exacts [nofun, hf _]
theorem mild_vow {b} {γ : Type} (n x v u) {f : _ → Net T γ} (hf : ∀ y, Plain y.1 → Mild b (f y)) : Mild b (Played.vow n x v u >>= f) := by
  have : Gives b (Plain ·.1) (Played.vow (T := T) n x v u) :=
    Mild.gives (mild_go _ _ _ (by trivial)) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ =>
      Mild.gives (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ => Mild.gives (mild_go _ _ _ (by trivial)) fun _ =>
        Mild.gives (mild_go _ _ _ (by trivial)) fun _ => .need fun _ => .need fun _ => by rintro _ ⟨⟩ _; trivial
  exact Fine.bind this fun | some x, h => hf x (h x rfl) | none, _ => trivial
theorem mild_engine {b} {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine β} (h : Fine (engineOk T b) any (fun _ => True) p) :
    Mild b (OptionT.lift (p.via inEngine)) := Fine.bind (P := fun _ => True) (Fine.via (fun y o => by
  refine ⟨⟨rfl, o⟩, fun r _ => ?_⟩
  show Fine _ _ _ (Option.elim _ _ _)
  cases r.join; exacts [fun _ => trivial, trivial]) h) fun _ _ => trivial
theorem mild_keygen {b} (sid me) : Mild b (Played.keygen (T := T) sid me) :=
  have o (z) : Mild b (OptionT.lift (oracle (T := T) z)) := ⟨trivial, fun _ _ => trivial⟩
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => mild_vow _ _ _ _ fun _ h => (o _).bind fun _ => (o _).bind fun _ =>
    (mild_round _ _ h _).bind fun _ => mild_vow _ _ _ _ fun _ h => .need fun _ => .need fun _ => (mild_both _ _ h).bind fun _ => trivial
theorem mild_load (key old sid) : Mild false (Played.load (T := T) key old sid) :=
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => mild_vow _ _ _ _ fun _ h => mild_both _ _ h
theorem mild_sign (key sid pub msg l a) : Mild false (Played.sign (T := T) key sid pub msg l a) :=
  Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ =>
    Mild.bind (mild_round _ _ (fun _ => by trivial) _) fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => Mild.bind (mild_go _ _ _ (by trivial)) fun _ => trivial
section
variable {num} (c : Codes T num)
include c
theorem mild_opening : Mild true (opening T num) := Mild.bind (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ =>
  (mild_engine (session_fine (b := true) (t := made) (o := 0) rfl (fun _ => rfl) _ _ fun _ _ => (c ..).1)).bind fun _ => .need fun _ => (mild_keygen ..).bind fun _ => trivial
attribute [local irreducible] Played.keygen EngineWire.Played.session in
theorem opening_name : Leaves (fun r => ∀ x ∈ r, T.name x.2.1 = (first T).1) (opening T num).run := by
  have all {γ : Type} (p : Moves T γ) : Leaves (fun _ => True) p := EngineWire.Apart.leaves_all p fun _ => trivial
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | s) -; · exact nofun
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | ⟨_ | _, k, d, _⟩) -; · exact nofun
  · exact nofun
  show Leaves _ ((Played.keygen _ _).run >>= _)
  refine EngineWire.Apart.leaves_bind (all _) ?_
  rintro (_ | _) -; · exact nofun
  rintro _ ⟨⟩; exact (c ..).1
omit c in
theorem opening_few : Prog.Calls starts (opening T num).run 2 := by
  have quiet {γ : Type} {p : Moves T γ} (h : Fine (moveOk T false) any (fun _ => True) p) (h' : Fine (moveOk T true) any (fun _ => True) p) : p.Calls starts 0 := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b => ih b (h b) (h' b)
    | ask x _ ih =>
      refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r trivial) (h'.2 r trivial)⟩
      rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | (_ | ⟨_, u⟩ | _ | _ | _ | _ | _) | _) | _⟩ <;> first | exact le_rfl | skip
      obtain ⟨old, e, -⟩ : Later T u := h.1.2.2
      cases (show u = made from h'.1.2.2).symm.trans e
  refine Played.Few.bind (p := .mk (resource _)) (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun s => Played.Few.bind (p := .lift _) (a := 2) (b := 0)
    (Prog.Calls.bind (b := 0) ((Prog.Calls.via (k := 1) (m := 2) (o := fun y => starts (.ideal none (.inl (.engine y)))) (fun y =>
      Prog.Calls.bind (p := resource _) (b := 0) ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) ?_)) fun _ => trivial)
    fun _ => .need fun _ => Played.Few.bind (a := 0) (b := 0) (quiet (mild_keygen ..) (mild_keygen ..)) fun _ => by trivial
  obtain ⟨f, e, h⟩ := session_tail (T := T) made 0 s 21 fun d => ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩
  rw [e]
  refine Prog.Calls.bind (a := 2) (b := 0) (EngineWire.Played.calls_turn (k := 1) (n := 2) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) ?_) fun x => ?_
  · rw [EngineWire.Played.crowd_length]
    exact (Finset.card_le_card (t := {0, 1}) fun j m => (by decide : ∀ j : Fin 3, j ≠ 2 → j ∈ ({0, 1} : Finset (Fin 3))) j fun e =>
      (Finset.mem_sdiff.1 m).2 (by subst e; decide)).trans (by decide)
  · have := h x
    generalize f x = p at this
    induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b => ih b (this b)
    | ask y _ ih =>
      refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (this.2 r trivial)⟩
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact this.1.elim
end
theorem lift_two {B : Host _ Unit} {γ : Type} (p : Moves T β) (f : β → Moves T γ) {P : β → Prop} (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2)
    (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x)) {t : Table T κ σ} (I : Inv w g) (A : Agree w t) (S : Seen true 2 w) {a g' t'} (l : ¬ t'.2)
    (r : Walk B (played (X := X) party ((p >>= f).via fun y => .ask (.inl y) .ret) g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played (X := X) party (((p >>= f).via fun y => .ask (.inl y) .ret).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  rw [via_bind, played_bind] at r
  rw [via_bind, serve_seq, played_bind]
  obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
  obtain ⟨w₁, q, I₁, A₁, rfl, S₁⟩ := lift p (ok.mono fun _ _ => trivial) (fun _ => few) I A S nl r₁
  have py : P y := walk_leaves r₁ (EngineWire.Apart.leaves_serve (P := fun r : β × _ => P r.1) (EngineWire.Apart.leaves_via
    (EngineWire.Apart.leaves_serve (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_via (ok.weaken (ok₂ := fun _ => True) fun _ _ => trivial).ends _) _) _ _) _) _ _)
  obtain ⟨w₂, q', -⟩ := lift (m := 0) (f y) (ok' y py) nofun I₁ A₁ ⟨S₁.keyed, S₁.runs, S₁.nonces, nofun⟩ l r₂
  exact ⟨w₂, q.bind q'⟩
section
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ} (party : Fin σ.U → Fin Z.n)
abbrev Start (G : ℕ) (Q : Caps) (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) := Unit × (ℕ → (heard G Q T L n).State) × (heard G Q T L n).Shared
def start (s : Start G Q T L n) : Cfg G Q T L n := ⟨⟨s.1, C.toList.map .corrupt⟩, fun i => (s.2.1 i, .init _), s.2.2, .init _, ()⟩
def beside {γ : Type} (p : Prog (Ora (Z.setup C R)) (Active.Ora.Ans _) γ) (t : Table T κ σ × Prop) :=
  (sided (Q := Q) (X := X) (p.via fun y => .ask (.inl (.inl y)) .ret)).serve (Crossed.gate (O := Oracle) (RO := Oracle.Answer) (K := Octets 32) party) t
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem game_split (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) (t) : (game win A).serve (Crossed.gate party) t =
    beside (Q := Q) (X := X) party (heard G Q T L n).setup t >>= fun s =>
      played party (A (s.1.1, fun i => if i ∈ C then some (s.1.2.1 i, .init _) else none)) (start s.1) s.2 >>= fun r =>
        beside (Q := Q) (X := X) party (logged win r.1.1 (plain r.1.2.log)) r.2 := by
  show (sided (Q := Q) (named win A)).serve _ _ = _
  have sq {γ δ : Type} (p : Heard Q T κ σ X γ) (f : γ → Heard Q T κ σ X δ) : sided (p >>= f) = sided p >>= fun a => sided (f a) := via_bind ..
  unfold named readGame
  rw [sq, serve_seq]
  refine congrArg (_ >>= ·) (funext fun s => ?_)
  dsimp only
  rw [sq, serve_seq, show ∀ x, upward G A x = raised G (A x) from fun _ => congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)]; rfl
attribute [local irreducible] EngineWire.constants Engine.crs in
theorem start_inv : Leaves (fun r => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (G := G) (Q := Q) (T := T) (L := L) (n := n) r.1) ∧ r.2 = (fun _ => none, False))
    (beside (Q := Q) (X := X) (κ := κ) (T := T) party (heard G Q T L n).setup (fun _ => none, False)) := by
  unfold beside
  refine gate_fine (P := fun s => Inv (σ := σ) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ (start (G := G) (Q := Q) (T := T) (L := L) (n := n) s)) (sided_fine (w := ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩) (t := fun _ => none) (fun _ => rfl) (Fine.via (ok := fun _ => False) (may := any) nofun ?_))
  show Fine _ _ _ (EngineWire.constants >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.calls (EngineWire.Apart.constants_free fun _ => true) nofun) fun _ _ =>
    ⟨fun i => by simp [start, Log.Corrupt], ⟨rfl, nofun, rfl, rfl, nofun, fun _ h => absurd rfl h, nofun⟩, nofun,
      fun _ => ⟨⟨⟨fun _ => trivial, nofun⟩, nofun⟩, fun _ h => absurd rfl h⟩, nofun⟩
theorem played_fst {γ : Type} (p : Prog (Asked Q T L n κ σ X) Asked.Ans (α × γ)) (g : Cfg G Q T L n) (t) : played party (Prod.fst <$> p) g t =
    (fun r => ((r.1.1.1, r.1.2), r.2)) <$> played party p g t := by simp only [played, raised, sided, via_map, Common.serve_map]
variable {party}
attribute [local irreducible] played in
theorem ask_lift {B : Host _ Unit} {w : Known T σ} {g : Cfg G Q T L n} {t} {y : Asked Q T L n κ σ X} {k : y.Ans → Prog _ _ β} {f : y.Ans → Known T σ}
    (e : screen party y w = .ask y fun r => .ret (r, f r))
    (I : Inv w g) (A : Agree w t) {a g' t'} (r : Walk B (played party (.ask y k) g (t, False)) () ((a, g'), t') ())
    (next : ∀ c g₁ t₁, Inv (f c) g₁ → Agree (f c) t₁ → Walk B (played party (k c) g₁ (t₁, False)) () ((a, g'), t') () →
      ∃ w', Walk B (played party ((k c).serve (screen party) (f c)) g₁ (t₁, False)) () (((a, w'), g'), t') ()) :
    ∃ w', Walk B (played party ((Prog.ask y k).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  rw [Prog.ask_eq, played_bind] at r
  rw [Prog.ask_eq, serve_seq, serve_call, played_bind]
  obtain ⟨⟨⟨c, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  have q : Walk B (played party (screen party y w) g (t, False)) () (((c, f c), g₁), t₁, l₁) () := by
    rw [e, Prog.ask_eq, played_bind]; refine r₁.bind ?_
    unfold played; exact .ret _ _
  obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A y)
  exact (next c g₁ t₁ I₁ A₁ r₂).imp fun _ u => q.bind u
end
attribute [local irreducible] played game beside in
theorem screened_walk [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (F) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (u : KeysFirst.Drawn κ σ) (da : κ.decaps (u.1 (σ.host a)).2 (u.2 a).1 = (u.2 a).2)
    (db : κ.decaps (u.1 (σ.host b)).2 (u.2 b).1 = (u.2 b).2) (win : ∀ h : Ideal caps T limits 4, Goal (upon T limits 4 h).onBoard α) {win'}
    (e : ∀ a w, (Requests.logged (win (Requests.heard caps T limits 4).ideal) a w).via (forget T) = Bare.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : Played.Reaches MoulinUnaided.Witness.table (Bare.logged win').onWire (p >>= f)) :
    ∃ t', Walk (fun x s y s' => Walk (still MoulinUnaided.Witness.table) (Crossed.keyed (π := plan T) F (flat T) F₀ u (fun _ p => (u.2 p.slot).2) x) s y s')
      ((game (G := 1) (win (heard 1 caps T limits 4).ideal) (screened party (handing a b (p >>= f)))).serve (Crossed.gate party) (fun _ => none, False)) () (True, t') () := by
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have r := walk_unvia (Crossed.walk_at (π := plan T) (party := party) (s := first T) F₀ F ha hb ne u da db fun ct G =>
    ⟨2, (game_one win _).symm ▸ active_walk engine_forgets named_readers e h ct G⟩)
  obtain ⟨⟨v, t'⟩, _, r, q⟩ := Walk.split (f := fun r : Prop × Table T κ σ × Prop => pure (r.1 ∧ ¬ r.2.2)) r
  have q : v ∧ ¬ t'.2 := by generalize hx : True = x at q; cases q; exact hx ▸ trivial
  obtain rfl := eq_true q.1
  refine ⟨t', ?_⟩
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (G := 1) (Q := caps) (Z := trio) (T := T) (L := limits) (n := 4) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun l => q.2 (by unfold beside at r₂; exact walk_leaves r₂ (lost_stays _ _ l))
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  refine ask_lift rfl I (fun _ => rfl) r₁ fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => lift_two p f ok few ok' I A ?_ nl r
  have f₀ : (⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ : Known T σ).Free party (first T, false) a (σ.host b) := ⟨rfl, hb, ha, ne, nofun⟩
  rw [if_pos f₀, if_pos]
  · refine ⟨fun c => ?_, nofun, nofun, fun _ => le_rfl⟩
    cases c <;> simp
  · refine ⟨by simp, ha, hb, ne.symm, fun s' => ?_⟩
    by_cases x : s' = (first T, false)
    · subst x; simp only [update_self, ne_eq, Option.some.injEq]; exact fun q => ne (congrArg _ q)
    · simp [update_of_ne x]
attribute [local irreducible] game in
theorem screened_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) (win : ∀ h : Ideal caps T limits 4, Goal (upon T limits 4 h).onBoard α) {win'}
    (e : ∀ a w, (Requests.logged (win (Requests.heard caps T limits 4).ideal) a w).via (forget T) = Bare.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : Played.Reaches MoulinUnaided.Witness.table (Bare.logged win').onWire (p >>= f)) :
    0 < chance (G := 1) party F₀ Ψ (win (heard 1 caps T limits 4).ideal) (handing a b (p >>= f)) := by
  obtain ⟨u, hu, da, db⟩ := Crossed.right_of a b hf
  obtain ⟨t', r⟩ := screened_walk F₀ Ψ.prf ha hb u da db win e p f ok few ok' h
  exact unvoided_pos (fun z => by cases z <;> exact MoulinUnaided.Witness.mem_unif _) hu r
attribute [local irreducible] digest in
theorem bet_fine (key msg) : Fine (moveOk T false) any (fun _ => True) (Played.bet T key msg) := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
  exact Fine.bind (P := fun _ => True) (Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
    (Fine.all (fun _ => trivial) _)) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
attribute [local irreducible] Played.keygen Played.sign Played.load EngineWire.Played.session opening chance digest in
theorem passes : Passes := fun T num msg _ _ _ _ _ _ _ party F₀ Ψ a b c ha hb hf => by
  have ok := Fine.leaves (mild_opening c) (opening_name c)
  have path := paths EngineWire.Played.plays c (fine0 msg) Played.values origin0
  refine ⟨fun l nd blk x mem => ?_, screened_pos (party := party) F₀ Ψ ha hb hf (fun h => (rulesOn h).bearing.unanswered 4) (fun a w => unanswered_eq w a) _ _ ok opening_few
    (fun x _ => bet_fine _ msg) (path.2 rfl)⟩
  have e {γ : Type} (k : _ → Moves T γ) (hk : ∀ r, Fine (moveOk T false) any (fun _ => True) (k r)) : ∃ f, (signing T num msg l x).run >>= k = (opening T num).run >>= f ∧
      ∀ x, (True ∧ ∀ y ∈ x, T.name y.2.1 = (first T).1) → Fine (moveOk T false) any (fun _ => True) (f x) := by
    refine ⟨_, (Prog.bind_assoc ..).trans (Prog.bind_assoc ..), ?_⟩
    rintro (_ | ⟨key, old, s⟩) h
    · exact hk _
    refine Fine.bind (P := fun _ => True) (Mild.bind (mild_engine (session_fine (b := false) (o := 2) ⟨old, rfl, h.2 _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ => .need fun _ =>
      .need fun _ => (mild_load ..).bind fun _ => by trivial) ?_
    rintro (_ | _) -
    · exact hk _
    exact Fine.bind (Mild.bind (mild_sign ..) fun _ => by trivial) fun _ _ => hk _
  refine ⟨?_, fun m ne => ?_⟩
  · obtain ⟨f, e, h⟩ := e (fun r => pure (let y := r.getD (keyOf 0 0, 0); ((⟨⟨y.1, Played.crew⟩, 0, 3⟩ : Session τ'), Played.request y.1 y.2 msg l))) fun _ => trivial
    have p := (path.1 l nd blk x mem).1
    rw [show relay T num msg l x = _ from e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf (fun h x g => do
      pure ((← (rulesOn h).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Started i 2 (.sign x.2) ∧ g.log.Noted i 2 (.release []))) (fun a w => Played.taken_eq w a) _ f ok opening_few h p
  · obtain ⟨f, e, h⟩ := e (fun r => do let y := r.getD (keyOf 0 0, 0); pure (← Played.bet T y.1 m, Played.request y.1 y.2 msg l))
      fun _ => Fine.bind (bet_fine ..) fun _ _ => trivial
    have p := ((path.1 l nd blk x mem).2 rfl).1 m ne
    rw [show Played.second T num msg l x m = _ from e] at p ⊢
    exact screened_pos F₀ Ψ ha hb hf (fun h (x : Forgery τ' × Request τ') g => do
      pure ((← (rulesOn h).bearing.unanswered 4 x.1 g) ∧ g.log.Started 0 2 (.sign x.2) ∧ g.log.Noted 0 2 (.release []))) (fun a w => Played.despite_eq w a) _ f ok opening_few h p
end Screen
end MoulinUnaided.Requests.Tries
