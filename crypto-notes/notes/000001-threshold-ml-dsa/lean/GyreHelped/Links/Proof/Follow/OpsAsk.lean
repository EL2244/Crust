import GyreHelped.Links.Proof.Follow.OpsRun
/-! # The oracle, the signals, nonces and values of honest pairs on whole tables -/
noncomputable section
namespace GyreHelped.Links.OpsProof
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ}

theorem opL_ask (x : In p L) (b u) : X.opL (.inr (.inl x)) (b, u) =
    (cast (u.core.place (.inl x)).2 (X.far (u.core.place (.inl x)).1), b,
      u.step X.cap (.inl x) (cast (u.core.place (.inl x)).2 (X.far (u.core.place (.inl x)).1))) := rfl
theorem opR_ask (x : In p L) (b c I) : X.opR (.inr (.inl x)) ((b, c), I) =
    let y := exec (fun x s => eval X.g (low X.H X.E X.sl X.ω x s)) (look (κ := κ) X.cap c x) I
    (y.1.1, (b, y.1.2), y.2) := by
  simp only [Ctx.opR, hostI, respond, eval_map, eval_serve, exec_map]
theorem opL_signal (x : Signal p L) (b u) : X.opL (.inr (.inr x)) (b, u) = (x.own, b, { u with core := u.core.after x }) := rfl
theorem opR_signal (x : Signal p L) (b c I) : X.opR (.inr (.inr x)) ((b, c), I) =
    ((X.heard c x I).1, (b, c.after x), (X.heard c x I).2) := by
  simp only [Ctx.opR, hostI, respond, eval_map, eval_serve, exec_map, Ctx.heard]
theorem far_cast {x : Far p L κ} {T : Type} {a b : {w : Far p L κ // w.Out = T}} (e : a = b) :
    cast a.2 (X.far a.1) = cast b.2 (X.far b.1) := e ▸ rfl
theorem one_seen (hw : Wire X w) (T) {x : Own p L κ} (hx : Inert x) :
    let w' : St p L κ := ⟨w.b, { w.u with seen := x :: w.u.seen }, w.b', w.c, w.I⟩
    Wire X w' ∧ Calm T w w' :=
  ⟨quiet hw (l := [x]) _ (by simpa using hx) hw.ends hw.made hw.count hw.started le_rfl hw.honest fun _ => .inl,
    calm_seen w (l := [x]) _ rfl (fun _ => .inl) fun _ => id⟩

theorem hash (w : St p L κ) (y) (hw : Wire X w) : X.Sim (hash y) (hash y) w fun a b w' =>
    a = X.h y ∧ b = X.h y ∧ y ∈ w'.c.hashed ∧ Wire X w' ∧ Calm ∅ w w' := by
  have e1 : X.opL (.inr (.inl (.hash y))) (w.b, w.u) = (X.h y, w.b, w.u.step X.cap (.inl (.hash y)) (X.h y)) := rfl
  have e2 : X.opR (.inr (.inl (.hash y))) ((w.b', w.c), w.I) = (X.h y, (w.b', w.c.note X.cap y (X.h y)), w.I) := rfl
  intro hb
  simp only [Links.hash, Links.ask, exec_call, e1, e2] at hb ⊢
  by_cases hy : y ∈ w.c.hashed
  · have : w.u.step X.cap (.inl (.hash y)) (X.h y) = w.u := if_pos ((hw.seen y).1 hy)
    rw [this, Core.note, if_pos hy]
    exact ⟨trivial, trivial, hy, hw, .refl ..⟩
  · have e : w.u.step X.cap (.inl (.hash y)) (X.h y) = ⟨w.u.core.note X.cap y (X.h y), .inl (.hash y) :: w.u.seen,
        (y, X.h y) :: w.u.made, w.u.drawn, w.u.bad ∨ (∃ e ∈ w.u.made, e.2 = X.h y) ∨
          ∃ x ∈ (.inl (.hash y) : Own p L κ) :: w.u.seen, Own.names x = some (X.h y)⟩ := if_neg (mt (hw.seen y).2 hy)
    rw [e] at hb ⊢
    rw [hw.core]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wire_hash hw hy (fun e k a => hb (.inr (.inl ⟨e, k, a⟩)))
      (fun e k a => hb (.inr (.inr ⟨e, k, a⟩))) hb
    exact ⟨trivial, trivial, h3, h1, h2, h4, h5, h6, rfl, fun _ => .inl, fun _ => id, rfl⟩
theorem coin (w : St p L κ) (d t) (hw : Wire X w) : X.Sim (ask (.coin d t)) (ask (.coin d t)) w fun a b w' =>
    a = b ∧ (∀ y ∈ w.c.coin d t, a = X.g (.inr (.coin y))) ∧ Wire X w' ∧ Calm ∅ w w' := fun _ => by
  simp only [Links.ask, exec_call, opL_ask, opR_ask, look, exec_map]
  have k := one_seen hw ∅ (x := .inl (.coin d t)) ⟨fun _ e => (by cases e), fun _ _ e => by cases e⟩
  cases e : w.c.coin d t with
  | none =>
    rw [far_cast (x := .inl (.inl (.coin d t))) (b := ⟨.inl (.inl (.coin d t)), rfl⟩) (by simp only [Core.place, hw.core, e]; rfl)]
    exact ⟨rfl, fun _ e => (by cases e), k⟩
  | some y =>
    rw [far_cast (x := .inl (.inl (.coin d t))) (b := ⟨.inr (.coin y), rfl⟩) (by simp only [Core.place, hw.core, e]; rfl)]
    exact ⟨rfl, fun _ e => (by cases e; rfl), k⟩
theorem lockL (w : St p L κ) (d j v) (hw : Wire X w) : X.opL (.inr (.inl (.lock d j v))) (w.b, w.u) =
    ((w.c.lock d j v).elim (X.g (.inl (.inl (.lock d j v)))) fun y => X.g (.inr (.g y)), w.b,
      { w.u with seen := .inl (.lock d j v) :: w.u.seen }) := by
  rw [opL_ask, hw.core]
  cases e : w.c.lock d j v with
  | none => rw [far_cast (x := .inl (.inl (.lock d j v))) (b := ⟨.inl (.inl (.lock d j v)), rfl⟩) (by simp only [Core.place, e]; rfl)]; rfl
  | some y => rw [far_cast (x := .inl (.inl (.lock d j v))) (b := ⟨.inr (.g y), rfl⟩) (by simp only [Core.place, e]; rfl)]; rfl
theorem lock (w : St p L κ) (d j v) (hw : Wire X w) : X.Sim (ask (.lock d j v)) (ask (.lock d j v)) w fun a b w' =>
    a = b ∧ Wire X w' ∧ Calm ∅ w w' := fun _ => by
  simp only [Links.ask, exec_call, lockL w d j v hw, opR_ask, look, exec_map]
  have k := one_seen hw ∅ (x := .inl (.lock d j v)) ⟨fun _ e => (by cases e), fun _ _ e => by cases e⟩
  cases w.c.lock d j v <;> exact ⟨rfl, k⟩
theorem lockLeft (w : St p L κ) (d j v) (hw : Wire X w) : X.Sim (ask (.lock d j v)) (pure ()) w fun a _ w' =>
    (∀ y ∈ w.c.lock d j v, a = X.g (.inr (.g y))) ∧ Wire X w' ∧ Calm ∅ w w' := fun _ => by
  simp only [Links.ask, exec_call, lockL w d j v hw, exec_pure]
  exact ⟨fun y e => by rw [Option.mem_def.1 e]; rfl, one_seen hw ∅ (x := .inl (.lock d j v)) ⟨fun _ e => (by cases e), fun _ _ e => by cases e⟩⟩

theorem after_plain (c : Core p) {x : Signal p L} (h : x.Plain) : c.after x = c := by cases x <;> first | rfl | exact h.elim
theorem told (w : St p L κ) (x x') (hw : Wire X w) (h : x.Plain) (h' : x'.Plain) : X.Sim (signal x) (signal x') w fun a b w' =>
    a = x.own ∧ b = (X.heard w.c x' w.I).1 ∧ w' = w.at (X.heard w.c x' w.I).2 ∧ Wire X w' := fun _ => by
  simp only [Links.signal, exec_call, opL_signal, opR_signal, after_plain _ h, after_plain _ h']
  exact ⟨trivial, trivial, rfl, { hw with }⟩
theorem kid (w : St p L κ) (j r dg pk V) (hw : Wire X w) (hy : .kid r dg pk ∈ w.c.hashed) :
    X.Sim (signal (.kid j r (X.h (.kid r dg pk)) V)) (signal (.kid j r (X.h (.kid r dg pk)) V)) w fun _ _ w' =>
      Wire X w' ∧ w.c.Le w'.c ∧ w'.c = w.c.after (L := L) (.kid j r (X.h (.kid r dg pk)) V) ∧ w'.b = w.b ∧ w'.I = w.I := fun _ => by
  have e : (X.heard w.c (.kid j r (X.h (.kid r dg pk)) V) w.I).2 = w.I := rfl
  simp only [Links.signal, exec_call, opL_signal, opR_signal, hw.core, e, and_true, Core.after]
  split
  · next k => exact wire_kid hw hy k.2
  · exact ⟨{ hw with core := rfl }, .refl _⟩

theorem up_ex {r a} (up : w.Up r a) : ∃ l k, w.b.ends r (party a) = .linked l k := by
  unfold St.Up at up
  generalize w.b.ends r (party a) = e at up ⊢
  cases e <;> first | exact ⟨_, _, rfl⟩ | cases up
theorem nonceL (hw : Wire X w) {r a} (x) (up : ∃ l k, w.b.ends r a = .linked l k) :
    let v : Digest := gc X (.inr (.nonce a w.b.nonces))
    X.opL (.inl (.nonce r a x)) (w.b, w.u) = (v, { w.b with nonces := w.b.nonces + 1 },
      ⟨w.u.core, .inr (.inr (.nonce a w.b.nonces)) :: w.u.seen, w.u.made, (a, v) :: w.u.drawn,
        w.u.bad ∨ (a, v) ∈ w.u.drawn ∨ ∃ y ∈ w.u.seen, y.Nonced a v⟩) ∧
    X.opR (.inl (.nonce r a x)) ((w.b', w.c), w.I) = (v, ({ w.b' with nonces := w.b'.nonces + 1 }, w.c), w.I) := by
  intro v
  constructor
  · rw [opL_links, ideal_nonce X.z x up, exec_map]
    have : exec (cellL X) (Net.priv (.nonce a w.b.nonces)) w.u = (v, w.u.step X.cap (.inr (.inr (.nonce a w.b.nonces))) v) := rfl
    rw [this]
    have e : w.u.step X.cap (.inr (.inr (.nonce a w.b.nonces))) v = _ := if_neg fun k => lt_irrefl _ (hw.fresh _ _ k)
    rw [e]
  · rw [opR_links, ideal_nonce X.z x (by rw [hw.ends]; exact up), eval_map, hw.count]; rfl
theorem heard_move (c : Core p) (x : Signal p L) (mv : Engine.Move p L) (I) (e : HEq (hear (κ := κ) X.cap c x) (done (κ := κ) (move mv)))
    (t : x.Reply = Unit) : (X.heard c x I).2 = (X.ideal mv I).2 := by
  unfold Ctx.heard
  generalize hear (κ := κ) X.cap c x = q at e
  revert q; rw [t]; intro q e; cases e
  simp only [done, move, eval_serve, exec_map, exec_call, low, Ctx.ideal]
theorem start (w : St p L κ) (j r t x) (hw : Wire X w) (up : w.Up r (.inl j)) (hk : (w.c.kids r).isSome) :
    X.Sim (do let v : Digest ← links (.nonce r (party (.inl j)) x); signal (.start j r t v); pure v)
      (do let v : Digest ← links (.nonce r (party (.inl j)) x); signal (.start j r t v); pure v) w fun a b w' =>
      a = b ∧ Wire X w' ∧ w.c.Le w'.c ∧ w'.c = { w.c with starts := w.c.starts ++ [(j, r, a)] } ∧ w'.b.ends = w.b.ends ∧
        w'.b.made = w.b.made ∧ w'.I = (X.ideal (.start j r t) w.I).2 := fun hb => by
  obtain ⟨e1, e2⟩ := nonceL hw x (r := r) (a := party (.inl j)) (up_ex up)
  simp only [links, Links.signal, exec_bind, exec_call, exec_pure, e1, e2, opL_signal, opR_signal, Core.after, hw.core] at hb ⊢
  exact ⟨trivial, wire_start hw hk (fun k => hb (.inr (.inl k))) (fun y k a => hb (.inr (.inr ⟨y, k, a⟩))) hb rfl rfl rfl _,
    ⟨fun _ _ e => e, fun _ e => e, fun _ _ e => e, List.prefix_append .., List.prefix_rfl⟩, trivial, trivial, trivial,
    heard_move _ _ _ _ .rfl rfl⟩
theorem nonce (w : St p L κ) (i r x) (hw : Wire X w) (up : w.Up r (.inr i)) (hk : (w.c.kids r).isSome) :
    X.Sim (do let v : Digest ← links (.nonce r (party (.inr i)) x); signal (.nonce i r v); pure v)
      (do let v : Digest ← links (.nonce r (party (.inr i)) x); signal (.nonce i r v); pure v) w fun a b w' =>
      a = b ∧ Wire X w' ∧ w.c.Le w'.c ∧ w'.c = { w.c with nonces := w.c.nonces ++ [(i, r, a)] } ∧ w'.b.ends = w.b.ends ∧
        w'.b.made = w.b.made ∧ w'.I = (X.ideal (.nonce i) w.I).2 := fun hb => by
  obtain ⟨e1, e2⟩ := nonceL hw x (r := r) (a := party (.inr i)) (up_ex up)
  simp only [links, Links.signal, exec_bind, exec_call, exec_pure, e1, e2, opL_signal, opR_signal, Core.after, hw.core] at hb ⊢
  exact ⟨trivial, wire_nonce hw hk (fun k => hb (.inr (.inl k))) (fun y k a => hb (.inr (.inr ⟨y, k, a⟩))) hb rfl rfl rfl _,
    ⟨fun _ _ e => e, fun _ e => e, fun _ _ e => e, List.prefix_rfl, List.prefix_append ..⟩, trivial, trivial, trivial,
    heard_move _ _ _ _ .rfl rfl⟩
theorem useGood (w : St p L κ) (r a b) (out : Bool) (y) (hw : Wire X w) (up : w.Up r a) (hb : ¬ Role.Bad b)
    (hr : w.c.runIn (.inl y) = some r) : X.Sim (use r a b out y) (pure ()) w fun u _ w' =>
      (∀ n ∈ w.c.value r (party (if out then a else b)) (party (if out then b else a)) y, u = cast n.2 (X.far (.inr n.1))) ∧
      Wire X w' ∧ Calm ∅ w w' := fun _ => by
  have e := ideal_good X.z out y (r := r) (a := party a) (b := w.b) (up_ex up)
    (party_mem b) ((honest_iff X.ok b).2 hb)
  have e1 : (if out then party a else party b) = party (if out then a else b) := by cases out <;> rfl
  have e2 : (if out then party b else party a) = party (if out then b else a) := by cases out <;> rfl
  generalize (if out then a else b) = a' at e1 ⊢
  generalize (if out then b else a) = b' at e2 ⊢
  erw [e1, e2] at e
  have ex : exec (cellL X) (Net.priv (.use r (party a') (party b') y)) w.u =
      (cast (w.u.core.place (.inr (.inr (.use r (party a') (party b') y)))).2
        (X.far (w.u.core.place (.inr (.inr (.use r (party a') (party b') y)))).1),
        { w.u with seen := .inr (.inr (.use r (party a') (party b') y)) :: w.u.seen }) := rfl
  have el : exec X.opL (use r a b out y) (w.b, w.u) = _ := opL_links (.use r (party a) (party b) out y) w.b w.u
  erw [e, exec_map, ex] at el
  simp only [el, exec_pure]
  refine ⟨fun n hn => ?_, quiet hw (l := [_]) _ (fun x k => ?_) hw.ends hw.made hw.count hw.started le_rfl hw.honest fun x k => ?_,
    calm_seen w (l := [_]) _ rfl (fun _ => .inl) fun _ => id⟩
  · refine far_cast (x := .inl (.inl (.hash (.name r)))) (b := ⟨.inr n.1, n.2⟩) ?_
    simp only [Core.place, hw.core, Option.mem_def.1 hn, Option.filter]
    rw [if_pos (@decide_eq_true _ (_) ⟨party_mem a', party_mem b'⟩)]; rfl
  · cases List.mem_singleton.1 k; exact ⟨fun _ e => (by cases e), fun _ _ e => by cases e⟩
  · rcases List.mem_cons.1 k with rfl | k
    exacts [.inr hr, .inl k]
end GyreHelped.Links.OpsProof
