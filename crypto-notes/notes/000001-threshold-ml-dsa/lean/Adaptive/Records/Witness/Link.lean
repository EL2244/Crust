import Adaptive.Records.Witness.Fall
import Adaptive.Records.Proof.LinkTop
/-! # A small link: an honest run, a false card, and a ciphertext that shows its secret -/
noncomputable section
namespace Adaptive.Records.Witness
open Classical Common Function Tables Net Link
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open scoped ENNReal
variable {win : ZMod 3 → Bool × Option (ZMod 3) → Prop}

/-- Each string passes as a signature. -/
abbrev blank : Scheme := { PK := Unit, SK := Unit, Sig := Unit, keygen := .pure ((), ()), sign := fun _ _ => .pure (some ()), checks := fun _ _ _ => True }
def written : Text Unit (Fin 256) (Fin 256) → Bytes | .card _ k => [0, k] | .capsule _ k c => [1, k, c] | .other m => 2 :: m
def part : (z : (toy win).Cell Unit (Fin 2)) → Fin 2 × ZMod 3 → z.Val | .tag .., y => y.1 | .pad .., y => y.2
/-- One pair. The sender false is its high end. The KEM is correct, and its public key opens each ciphertext. -/
abbrev small (win) : Link (toy win) (Fin 256) Unit (Fin 2) where
  n := 2
  E := Unit
  Sd := Fin 256
  Cn := Fin 256
  EK := Fin 256
  DK := Fin 256
  CT := Fin 256
  Y := Fin 2 × ZMod 3
  Γ := blank
  who j := decide (j = 1)
  lo _ := 1
  hi _ := 0
  gen d := (d, d)
  enc k c := (c + k, c)
  dec k c := c - k
  text := written
  cut := part
  apart _ _ _ := rfl
  text_inj := by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [written]
  cut_law := by
    rintro (_ | _) <;> exact ext_mean fun g => by simp only [mean_map, mean_unif_prod, part, mean_const, Cell.law]
abbrev Plan (win) := (small win).Input → Prog (small win).Call Call.Reply (ZMod 3)
/-- A classical program as an adversary. -/
def foe (p : Plan win) : (small win).Foe := ⟨Wit.one 1, Wit.first 1, fun i => after (p i) .ret⟩
/-- It carries card, capsule and record. -/
def bearer : Plan win := fun i => .ask (.admin (.card ())) fun _ => .ask (.admin (.wrap () (i.2.1.1 ()) 0 ())) fun _ =>
  .ask (.seal () (.inl (i.2.1.1 (), 0), ()) 1 (slot false true)) fun
    | some w => .ask (.open () (.inr (i.2.1.2 ()), ()) () (slot false true) w.1 w.2) fun _ => .ret 0
    | none => .ret 0
/-- It has the message sent under the card ek, and takes the pad off with the secret that ek opens. -/
def opener (ek : Fin 256) : Prog (small win).Call Call.Reply (ZMod 3) := .ask (.admin (.wrap () ek 0 ())) fun
  | some c => .ask (.seal () (.inl (ek, 0), ()) 1 (slot false true)) fun
    | some w => .ask (.hash (c.1 - ek) c.1 (.pad (slot false true) w.1)) fun p => .ret (w.2 - p)
    | none => .ret 0
  | none => .ret 0
def stranger : Plan win := fun i => opener (i.2.1.1 () + 1)
def reader : Plan win := fun i => .ask (.admin (.card ())) fun _ => opener (i.2.1.1 ())
abbrev logged (p : Plan win) : ℝ := Box.chance Box.State.point (blank.beside 2 True .closed) (player 0 (foe p)) id
/-- The premises hold, and the message arrives, also under logged signatures. -/
def Borne : Prop := Fits .closed (foe (bearer (win := took))) (fun _ => true) 0 0 2 1 ∧ (small took).box.fails = 0 ∧
  Link.real .closed 0 (foe (bearer (win := took))) = 1 ∧ logged (bearer (win := took)) = 1
/-- A card of its own shows the message if signatures can be forged, and never if they are logged. -/
def Forged : Prop := Link.real .closed 0 (foe (stranger (win := sign))) = 1 ∧ logged (stranger (win := sign)) = 0
/-- A ciphertext that shows its secret shows the message under logged signatures too, where ideal frames show it half the
time at most. So the terms of the KEM are needed. -/
def Opened : Prop := logged (reader (win := sign)) = 1 ∧ ∀ B, Env.closed.Pr ((toy sign).ideal B) ≤ 1 / 2
def LinkClaim : Prop := Fallen ∧ Borne ∧ Forged ∧ Opened

abbrev Spot (win) := (Fin 1 → Fin 256) × Fin 256 × (toy win).Cell Unit (Fin 2)
def beside (win) (logs : Prop) : (x : (small win).Side) → blank.Book 2 × Unit → PMF (Side.Reply (small win) x × blank.Book 2 × Unit) :=
  (blank.beside 2 logs .closed).answer
def evP {β : Type} (logs : Prop) (q : (small win).Code β) (m : (small win).box.State) (Y : Tab fun _ : Spot win => Fin 2 × ZMod 3)
    (b : blank.Book 2) (F : β → (small win).box.State → (Tab fun _ : Spot win => Fin 2 × ZMod 3) → blank.Book 2 → ℝ≥0∞) : ℝ≥0∞ :=
  ev (beside win logs) (fun _ => unif _) (q.serve (Box.host Box.State.point (fun b c s => .ret (Box.decaps b c s))
    fun y => call (Sum.inl y)) m) Y (b, ()) fun r Y u => F r.1 r.2 Y u.1
section
variable {β γ : Type} {logs : Prop} {m : (small win).box.State} {Y : Tab fun _ : Spot win => Fin 2 × ZMod 3} {b : blank.Book 2}
theorem evP_pure (a : β) (F) : evP logs (pure a) m Y b F = F a m Y b := ev_pure ..
theorem evP_ret (a : β) (F) : evP logs (.ret a) m Y b F = F a m Y b := ev_pure ..
theorem evP_bind (q : (small win).Code β) (f : β → (small win).Code γ) (F) :
    evP logs (q >>= f) m Y b F = evP logs q m Y b fun a m Y b => evP logs (f a) m Y b F := by simp only [evP, serve_seq, ev_bind]
theorem evP_map (q : (small win).Code β) (f : β → γ) (F) : evP logs (f <$> q) m Y b F = evP logs q m Y b fun a => F (f a) := by
  simp only [evP, serve_map, ev_map]
theorem evP_sample (p : PMF β) (F) : evP logs (sample p) m Y b F = mean p fun a => F a m Y b := by
  simp only [evP, serve_sample, ev_map, ev_sample]
theorem evP_sig (x : blank.Call 2) (F) : evP logs (keys (aux (.sig x))) m Y b F =
    mean (lawWith Env.closed.answer (Scheme.serve logs x b) ()) fun r => F r.1.1 m Y r.1.2 := by
  simp only [keys, aux, via_call, evP, serve_call, Box.host, ev_map]
  exact (ev_up (Sum.inr x) _).trans (mean_map ..)
theorem evP_keys (F) : evP logs (keys (aux (.sig .keys))) m Y b F = F (fun _ => ()) m Y b :=
  (evP_sig .keys F).trans (mean_lawWith_pure ..)
theorem evP_sign (j t F) : evP logs (keys (aux (.sig (.sign j t)))) m Y b F = F (some ()) m Y { b with signed := (j, t) :: b.signed } :=
  (evP_sig (.sign j t) F).trans ((mean_lawWith_map ..).trans ((mean_lawWith_sample ..).trans (mean_pure ..)))
theorem evP_check (j t s F) : evP logs (keys (aux (.sig (.check j t s)))) m Y b F =
    F (logs → j ∈ b.shown ∨ (j, t) ∈ b.signed) m Y b := (evP_sig (.check j t s) F).trans ((mean_lawWith_pure ..).trans (by
  congr 1; simp only [Scheme.Book.Forged, true_and]; exact propext (by tauto)))
theorem evP_read {p ct z} (al : m.Allows (fun _ => p) (ct, z)) (F) : evP logs (Link.read p ct z) m Y b F =
    ev (beside win logs) (fun _ => unif _) (cell (fun _ => m.value p, ct, z)) Y (b, ()) fun y Y u => F (part z y) m Y u.1 := by
  simp only [Link.read, evP, serve_map, serve_call, Box.host, if_pos al, ev_map]
  exact (ev_bind (cell _) (fun y => pure (some y, m)) _).trans (by simp only [ev_pure, Option.getD_some]; rfl)
theorem evP_end (q : (small win).Code Prop) (m b) : ev (beside win logs) (fun _ => unif _) (q.serve (Box.host Box.State.point
    (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)) m >>= fun r => .ret r.1) (fun _ => none) (b, ()) (fun w _ _ => ind w) =
    evP logs q m (fun _ => none) b fun w _ _ _ => ind w := by simp only [evP, ev_bind, ev_ret]
theorem keys_bind (p : Setting (small win) β) (f : β → Setting (small win) γ) : keys (p >>= f) = keys p >>= fun a => keys (f a) := via_bind ..
theorem keys_map (p : Setting (small win) β) (f : β → γ) : keys (f <$> p) = f <$> keys p := via_map ..
theorem keys_pure (a : β) : keys (L := small win) (pure a) = pure a := rfl
theorem keys_sample (p : PMF β) : keys (L := small win) (sample p) = sample p := rfl
theorem machine_pure (a : β) : machine (L := small win) (pure a) = pure a := rfl
end
abbrev dealt (d c : Fin 256) : (small win).box.State := (small win).box.deal (fun _ => d) (fun _ => d, fun _ => c)
theorem chance_of (logs) (p : Plan win) (v : ℝ≥0∞) (h : ∀ s d c, evP logs ((p ((), (dealt d c).pub, fun _ => ())).serve (code (dealt d c).pub)
    ((s, none), fun _ => [], 0)) (dealt d c) (fun _ => none) ⟨fun _ => ((), ()), [], ∅⟩
      (fun y _ _ _ => ind (win y.1 y.2.1 ∧ y.2.2.2 ≤ 0)) = v) :
    Box.chance Box.State.point (blank.beside 2 logs .closed) (player 0 (foe p)) id = v.toReal := by
  rw [Box.chance, pr_id]
  refine congrArg _ ((pr_aside _ _).trans ((mean_congr _ fun u hu => (ev_draw ..).trans ((mean_congr _ fun z _ => ?_).trans
    (mean_const ..))).trans (mean_const ..)))
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨d, c, rfl⟩ : ∃ d c, z = (fun _ => d, fun _ => c) := ⟨z.1 (), z.2 (), rfl⟩
  obtain rfl : k = fun _ => ((), ()) := rfl
  refine (evP_end ((player 0 (foe p)).shadow (dealt d c).pub) (dealt d c) ⟨fun _ => ((), ()), [], ∅⟩).trans ?_
  simp only [player, foe, Attacker.shadow, shadow_after, ← Prog.bind_eq, evP_bind, machine, via_map, via_sample, evP_map, evP_sample]
  refine (mean_congr _ fun s _ => (evP_keys _).trans ?_).trans (mean_const ..)
  rw [← shadow_serve_eq _ (by
    generalize p _ = q
    induction q with
    | ret a => trivial
    | draw l k ih => exact ih
    | ask x k ih => exact ih), shadow_after, ← h s d c, ← Prog.bind_eq, evP_bind]
  simp only [Tree.shadow, via_pure, map_pure, evP_pure]
  exact congrArg (fun q => evP logs (Prog.serve _ q _) _ _ _ _) (bind_pure (p ((), (dealt d c).pub, fun _ => ())))
theorem allowed {d c : Fin 256} {p} (z : (toy win).Cell Unit (Fin 2)) (h : z.slot = slot false true) :
    (dealt d c).Allows (fun _ => p) (c + d, z) := fun _ _ _ => ⟨rfl, by rw [Joins, h]; exact Sym2.eq_swap⟩
theorem free {m : (small win).box.State} {k x} : m.Allows (fun _ => .str k) x := by rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
section
variable {logs : Prop} {m : (small win).box.State} {Y : Tab fun _ : Spot win => Fin 2 × ZMod 3} {b : blank.Book 2}
  {pub : (small win).box.Public} {σ : (toy win).St} {u : (toy win).Tally Unit} {v : Fin 256}
theorem at_card (F) : evP logs (code pub (.admin (.card ())) (σ, u)) m Y b F =
    F (some (), σ, u) m Y { b with signed := (1, written (.card () (pub.1 ()))) :: b.signed } := by
  simp only [code, admin, evP_map]; exact evP_sign ..
theorem at_own (h : logs → (1, written (.card () (pub.1 ()))) ∈ b.signed) (F) :
    evP logs (keys (accept (fun _ => False) pub () (.inl (pub.1 (), v), ()))) m Y b F = F (some (pub.2 (), .sent ())) m Y b := by
  simp only [accept, vouched, if_false, keys_bind, evP_bind, if_true]
  refine (evP_check ..).trans ?_
  rw [if_neg (not_not.2 fun l => .inr (h l))]; exact evP_pure ..
theorem at_other {ek} (ne : ek ≠ pub.1 ()) (F) :
    evP False (keys (accept (fun _ => False) pub () (.inl (ek, v), ()))) m Y b F = F (some (v + ek, .str v)) m Y b := by
  simp only [accept, vouched, if_false, keys_bind, evP_bind, if_neg ne]
  refine (evP_check ..).trans ?_
  rw [if_neg (not_not.2 False.elim)]; exact evP_pure ..
theorem at_refused {ek} (h : ¬ (1 ∈ b.shown ∨ (1, written (.card () ek)) ∈ b.signed)) (F) :
    evP True (keys (accept (fun _ => False) pub () (.inl (ek, v), ()))) m Y b F = F none m Y b := by
  simp only [accept, vouched, if_false, keys_bind, evP_bind]
  refine (evP_check ..).trans ?_
  rw [if_pos fun l => h (l trivial)]; exact evP_pure ..
theorem at_low (h : logs → (0, written (.capsule () (pub.1 ()) (pub.2 ()))) ∈ b.signed) (F) :
    evP logs (keys (accept (fun _ => False) pub () (.inr (pub.2 ()), ()))) m Y b F = F (some (pub.2 (), .got ())) m Y b := by
  simp only [accept, vouched, if_false, keys_bind, evP_bind, if_true]
  refine (evP_check ..).trans ?_
  rw [if_neg (not_not.2 fun l => .inr (h l))]; exact evP_pure ..
theorem at_wrap {ek} (F) : evP logs (code pub (.admin (.wrap () ek v ())) (σ, u)) m Y b F =
    evP logs (keys (accept (fun _ => False) pub () (.inl (ek, v), ()))) m Y b fun o m Y b => o.elim (F (none, σ, u) m Y b) fun y =>
      F (some (y.1, some ()), σ, u) m Y { b with signed := (0, written (.capsule () ek y.1)) :: b.signed } := by
  simp only [code, admin, keys_bind, evP_map, evP_bind]
  congr 1; funext o m Y b
  rcases o with _ | y
  · exact evP_pure ..
  · simp only [Option.elim, keys_map, evP_map]; exact evP_sign ..
theorem at_seal {ek s} (F) : evP logs (code pub (.seal () (.inl (ek, v), ()) 1 (slot false true)) ((s, none), u)) m Y b F =
    evP logs (keys (accept (fun _ => False) pub () (.inl (ek, v), ()))) m Y b fun o m Y b => o.elim (F (none, (s, none), u) m Y b) fun y =>
      evP logs (sealBy (Link.read y.2 y.1) (slot false true) (if s then 1 else -1)) m Y b fun x =>
        F (some x, (s, none), book u (slot false true) 1) := by
  have a : At (N := toy win) (s, none) (slot false true) 1 (if s then 1 else -1) := rfl
  simp only [code]
  rw [if_pos ⟨rfl, rfl⟩, evP_bind, pick_at a]
  congr 1; funext o m Y b
  rcases o with _ | y
  · exact evP_pure ..
  · simp only [Option.elim, evP_map, Slot.Bare, or_self, if_false]
/-- A record on an empty table, under the secret v. -/
theorem at_record {p ct v} {x : ZMod 3} (al : ∀ z : (toy win).Cell Unit (Fin 2), z.slot = slot false true → m.Allows (fun _ => p) (ct, z))
    (hv : m.value p = v) {F} {c : ℝ≥0∞} (h : ∀ (y y' : Fin 2 × ZMod 3) Y, Y (fun _ => v, ct, .tag (slot false true) x) = some y →
      Y (fun _ => v, ct, .pad (slot false true) y.1) = some y' → F (y.1, x + y'.2) m Y b = c) :
    evP logs (sealBy (Link.read p ct) (slot false true) x) m (fun _ => none) b F = c := by
  simp only [sealBy, evP_bind, evP_pure]
  rw [evP_read (al _ rfl), hv, ev_none rfl]
  refine (mean_congr _ fun y _ => ?_).trans (mean_const ..)
  rw [evP_read (al _ rfl), hv, ev_none (put_ne (by simp) ..)]
  refine (mean_congr _ fun y' _ => h y y' _ ?_ ?_).trans (mean_const ..)
  · exact (put_ne (by simp) ..).trans (put_self ..)
  · exact put_self ..
theorem ends {pub : (small sign).box.Public} {m Y} {s : Bool} {u : (toy sign).Tally Unit} {ek ct : Fin 256} {y y' : Fin 2 × ZMod 3}
    (hY : Y (fun _ => ct - ek, ct, .pad (slot false true) y.1) = some y') (hu : u.2 ≤ 0) :
    evP logs (Prog.serve (code pub) (.ask (.hash (ct - ek) ct (.pad (slot false true) y.1)) fun p =>
      .ret ((if s then 1 else -1) + y'.2 - p)) ((s, none), u)) m Y b (fun y _ _ _ => ind (sign y.1 y.2.1 ∧ y.2.2.2 ≤ 0)) = 1 := by
  simp only [Prog.serve, ← Prog.bind_eq, evP_bind, code, evP_map]
  refine (evP_read free _).trans ((ev_some hY _).trans ((evP_ret ..).trans (ind_pos ⟨?_, hu⟩)))
  exact add_sub_cancel_right ..
end
theorem borne : Borne := by
  have run (logs) : Box.chance Box.State.point (blank.beside 2 logs .closed) (player 0 (foe (bearer (win := took)))) id = 1 := by
    refine (chance_of logs _ 1 fun s d c => ?_).trans ENNReal.toReal_one
    simp only [bearer, Prog.serve, ← Prog.bind_eq, evP_bind]
    rw [at_card, at_wrap, at_own (by simp), Option.elim, at_seal, at_own (by simp), Option.elim]
    refine at_record allowed (v := c) rfl fun y y' Y h1 h2 => ?_
    simp only [Prog.serve, ← Prog.bind_eq, evP_bind, code]
    refine (congrArg (evP logs · _ _ _ _) (if_pos ⟨rfl, rfl, trivial⟩)).trans ?_
    rw [evP_bind, at_low (by simp)]
    have v : (dealt (win := took) d c).value (.got ()) = c := add_sub_cancel_right c d
    simp only [Option.elim, openBy, evP_bind, evP_pure]
    refine (evP_read (allowed (.pad (slot false true) y.1) rfl) _).trans ?_
    rw [v]
    refine (ev_some h2 _).trans ?_
    simp only [part, add_sub_cancel_right]
    refine (evP_read (allowed (.tag (slot false true) _) rfl) _).trans ?_
    rw [v]
    rw [← add_sub_cancel_right (if s then (1 : ZMod 3) else -1) y'.2] at h1
    refine (ev_some h1 _).trans ?_
    simp only [part, if_true, evP_map, machine_pure, evP_pure, evP_ret]
    exact ind_pos (by simp [book])
  refine ⟨⟨arrives.1, ⟨Tables.Witness.one, fun i => caps_after.2 ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨one_le_two, ?_⟩⟩⟩⟩,
    fun i => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, ?_⟩⟩⟩, fun y => y.elim, Tables.Witness.still⟩, ?_,
    run False, run True⟩
  · rintro (_ | _); exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rintro (_ | _); exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · simp [Box.fails, Textbook.pr]
theorem forged : Forged := by
  refine ⟨(chance_of False _ 1 fun s d c => ?_).trans ENNReal.toReal_one, (chance_of True _ 0 fun s d c => ?_).trans ENNReal.toReal_zero⟩
  · have ne : (dealt (win := sign) d c).pub.1 () + 1 ≠ (dealt (win := sign) d c).pub.1 () := by simp
    simp only [stranger, opener, Prog.serve, ← Prog.bind_eq, evP_bind]
    rw [at_wrap, at_other ne]
    simp only [Option.elim, Prog.serve, ← Prog.bind_eq, evP_bind]
    rw [at_seal, at_other ne]
    simp only [Option.elim]
    refine at_record (fun _ _ => free) (add_sub_cancel_right 0 ((dealt (win := sign) d c).pub.1 () + 1)).symm fun y y' Y _ h => ?_
    exact ends h (by simp [book])
  · simp only [stranger, opener, Prog.serve, ← Prog.bind_eq, evP_bind]
    rw [at_wrap, at_refused (by simp), Option.elim]
    exact (evP_ret ..).trans (ind_neg (by cases s <;> simp))
theorem opened : Opened := by
  refine ⟨(chance_of True _ 1 fun s d c => ?_).trans ENNReal.toReal_one, repeated.2⟩
  simp only [reader, opener, Prog.serve, ← Prog.bind_eq, evP_bind]
  rw [at_card, at_wrap, at_own (by simp)]
  simp only [Option.elim, Prog.serve, ← Prog.bind_eq, evP_bind]
  rw [at_seal, at_own (by simp)]
  simp only [Option.elim]
  refine at_record (p := .sent ()) (v := c + d - d) (allowed (d := d) (c := c)) (add_sub_cancel_right c d).symm fun y y' Y _ h => ?_
  exact ends (ek := d) h (by simp [book])
theorem links : LinkClaim := ⟨fallen, borne, forged, opened⟩
end Adaptive.Records.Witness
