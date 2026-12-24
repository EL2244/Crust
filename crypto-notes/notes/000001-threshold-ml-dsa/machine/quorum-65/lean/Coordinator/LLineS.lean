import Coordinator.LLineB
/-! The start of the line. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {o : Ops} {w : World Store}
  {U : Setup} {P : SP}
/-- The task of the line l. -/
structure Begun (o : Ops) (room : Setup → E2E.Head → Nat → Nat → Prop) (w : World Store) (l : Line) (c : Lot) (P : SP) : Prop where
  reads : ∀ b, c.Reads l.task.nat (((w.input c.W l.p .batch 0 l.task.nat).getD ([], [])).1.take 6636 ++ [b])
  start : Follows o c {} P ∧ Keeps o c P c.x ∧ room c.U c.hd l.a l.b
  set : c.hd = JPf.Bat.batchHead l.p.1 c.x l.task.nat ∧ c.R.f = (c.W l.p.1).f ∧ P.i.val = l.p.2 ∧ c.R.places.map (·.val) = setOf l.task.nat ∧ c.R.S.map (·.val) = holders l.task.nat
  keys : ∀ j ∈ c.R.places, j ≠ P.i → keyTo ((w.input c.W l.p .batch 0 l.task.nat).getD ([], [])).2 j = P.pk j
theorem begun_of {l : Line} {x : File} (hon : Honest W l.p) (ok : FileOk W (party l.p) x) (nm : bytesOf x.name = l.task.nat.take 64)
    (h2 : w.input W l.p .batch 0 l.task.nat = some (filePub W (party l.p) x, fileSec W (party l.p) x)) (c : JPf.Bat.BatchIs (W l.p.1) l.p.2 l.task.nat)
    (rm : room (setup W hW) (JPf.Bat.batchHead l.p.1 x l.task.nat) l.a l.b) (e : P.hd = JPf.Bat.batchHead l.p.1 x l.task.nat)
    (p : P.p = party l.p ∧ P.name = some x.name ∧ P.i = oldId (party l.p).2 ∧ P.pk = x.pk ∧ (P.i ∈ ((setup W hW).par P.hd).S → P.share = x.share))
    (q : P.cts = [] ∧ P.rid = none ∧ P.t = .init ∧ P.cs = none ∧ P.round = 1 ∧ P.unused = [] ∧ P.phases = [] ∧ P.psk = [] ∧ P.seeds = [] ∧ P.rk = [] ∧
      P.dead = false ∧ P.ω = zeroOm) : Plain (setup W hW) P ∧ ∃ f hd, Begun o room w l ⟨W, hW, l.p.1, f, hd⟩ P := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := q
  have pv := st_party_val hW hon.1
  obtain ⟨ad, a1, a2, -, a4, -, a6⟩ := JPf.Bat.batch_opening hW (d := l.p.1) (i := (party l.p).2) (bytes_nat _) (pv ▸ hon.1) ok (pv ▸ c) p1 e p2 p3 p5
  have k : P.hd.kind = .batch := by rw [e]; rfl
  have z := st_at_old (hW := hW) (hd := P.hd) (d := l.p.1) (by rw [e]; rfl) (i := (party l.p).2) (pv ▸ hon.1)
  rw [pv, ← p3] at z
  have I : SInv (setup W hW) P := ⟨ad.ok, ⟨ad.me, z.1.trans p1.symm, Bool.eq_false_iff.2 fun v => z.2.1 v hon⟩, by rw [q1, e]; rfl,
    ⟨fun v => (ad.named v).symm, by rw [k]; nofun, fun _ => by rw [e]; rfl, by rw [k]; nofun⟩, fun _ => ⟨q3, q4, q5⟩, by rw [q2]; nofun, by rw [q2]; nofun, by rw [q4]; nofun,
    fun _ => ⟨q6, q7⟩, by rw [q7]; nofun, by rw [q7, q8]; rfl⟩
  have ca := comAt_val W l.p.1
  refine ⟨⟨I, k, fun s m => (nomatch q9 ▸ m), by rw [q10]; nofun⟩, x, P.hd, fun b => ⟨ok.key, nm, ⟨b, ?_⟩, ?_⟩,
    ⟨⟨⟨rfl, p2, k, by rw [e]; rfl, ad.sorted⟩, I, ⟨q11, by rw [q3]; rfl⟩, ⟨q5, Nat.le_refl _, ⟨fun _ => q2, fun _ => rfl⟩, by rw [q4]; nofun⟩, nofun,
      fun _ _ _ _ => ⟨nofun, nofun⟩⟩, ⟨⟨p4, fun j m n => ?_⟩, by rw [q12]; exact ⟨rfl, rfl, fun _ => rfl⟩, by rw [q2]; nofun⟩, e ▸ rm⟩,
    ⟨e, a2, by rw [p3]; exact pv, a1, ?_⟩, fun j m n => ?_⟩
  · have := st_length_filePub ok
    rw [h2, Option.getD_some, filePub, List.take_left' (by rw [filePub, List.length_append] at this; exact Nat.succ.inj this)]
    exact congrArg (fun d => _ ++ head W d ++ [b]) (JPf.ofNat_val _)
  · have m : ∀ {s : List Nat}, l.p.2 ∈ s → s.headD 0 ∈ s := fun {s} m => by cases s; cases m; exact List.mem_cons_self
    rw [JPf.Bat.taskOf_batch, if_pos ⟨c.1, m c.2.1, c.2.2⟩, e]
  · obtain ⟨j', rfl, b1, b2⟩ := a6 j m n
    exact p4 ▸ ok.pk j' (ca.symm ▸ b1) b2
  · rw [holders, ← a1, ← a4, ← List.map_take]; exact congrArg _ (List.take_left' rfl).symm
  · obtain ⟨j', rfl, b1, b2⟩ := a6 j m n
    rw [h2, p4]; exact keyTo_file ok (ca.symm ▸ b1) b2
variable {E pad Ω s t b gs fs u}
theorem start_along (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (r : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (l : Line) :
    IsBytes ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1 ∧
    ∃ a w' x, Gives (oracleOf Ω E pad) (step (codeMachine code) W w (.start l.p .batch 0 l.a l.b l.task l.coins)) (a, w') ∧
      Sits (Rep W (setup W hW) (opsOf Ω E)) (setup W hW) w' w.procs.length x ∧ ansOf a = x.elim [] (bytesOf ·.nonce) ∧
      ∀ P, x = some P → ∃ f hd, Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P := by
  have no : step (codeMachine code) W w (.start l.p .batch 0 l.a l.b l.task l.coins) = .ret (.seen [], w) → ∃ a w' x, Gives (oracleOf Ω E pad)
      (step (codeMachine code) W w (.start l.p .batch 0 l.a l.b l.task l.coins)) (a, w') ∧
      Sits (Rep W (setup W hW) (opsOf Ω E)) (setup W hW) w' w.procs.length x ∧ ansOf a = x.elim [] (bytesOf ·.nonce) ∧
      ∀ P, x = some P → ∃ f hd, Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P := fun e =>
    ⟨.seen [], w, none, by rw [e]; rfl, ⟨r.flag, nofun, .inl ⟨List.getElem?_eq_none (Nat.le_refl _), rfl⟩⟩, rfl, nofun⟩
  cases h2 : w.input W l.p .batch 0 l.task.nat with
  | none => exact ⟨nofun, no (by simp only [step, h2]; split <;> first | rfl | contradiction)⟩
  | some z =>
  obtain ⟨x, hon, ok, nm, rfl, -⟩ := model_hear (L := ⟨0, 0, 0, 0⟩) r (bytes_nat _) h2
  refine ⟨JPf.bytes_app (JPf.bytes_app (JPf.bytes_app (JPf.bytes_app (Pf.bytesOf_lt _) fun v m => (JPf.keyBytes_bytes _).1 v (List.mem_append_left _ m)) (JPf.encQ_bytes _)) (JPf.head_bytes hW _))
    (JPf.bytes_cons (Nat.lt_trans (Fin.isLt _) (by decide)) nofun), ?_⟩
  cases h1 : w.ek l.p with
  | none => exact no (by simp only [step, h1])
  | some ek =>
  obtain ⟨own, rfl, sec⟩ := r.made _ ek hon h1
  have pv := st_party_val hW hon.1
  have me : ekD w (.replicate 1184 0) l.p.1 l.p.2 = (keysOf (Ω (.key (party l.p)))).1 := by unfold ekD; rw [h1, Option.getD_some]
  have st := hR.start W hW _ _ (tied Ω hE hp) l.p.1 0 (party l.p).2 .batch _ _ _ _ (some x) _ l.a l.b l.task.nat l.coins.nat (pv ▸ hon.1)
    (st_octs_y (Ω (.key (party l.p))).y) (st_octs_y (Ω (.hedge (party l.p))).y) (pv ▸ me) (fun j _ => r.octs l.p.1 j) (fun j _ => r.octs 0 j)
    (fun _ a => Option.some.inj a ▸ ⟨ok, nm⟩) rfl (bytes_nat _) (bytes_nat _)
  simp only [pv, me] at st
  rw [show Kem.keyGen (bytesOf (Ω (.key (party l.p))).y) = keysOf (Ω (.key (party l.p))) from rfl, ← sec] at st
  have fin : ∀ {v} {y : Option SP}, (∀ P, y = some P → Plain (setup W hW) P ∧ ∃ f hd, Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P) →
      marks (oracleOf Ω E pad) (code .batch) [.replicate l.a 0, .replicate l.b 0, l.task.nat, (keysOf (Ω (.key (party l.p)))).1 ++ filePub W (party l.p) x,
        w.secret l.p ++ fileSec W (party l.p) x, l.coins.nat] = v → Ev.fault ∉ v → orderly v → replies v = [(y.elim [] (bytesOf ·.nonce), [])] →
      Rep W (setup W hW) (opsOf Ω E) y ((stored v).getD (.replicate l.a 0, .replicate l.b 0)) → ∃ a w' x, Gives (oracleOf Ω E pad)
      (step (codeMachine code) W w (.start l.p .batch 0 l.a l.b l.task l.coins)) (a, w') ∧
      Sits (Rep W (setup W hW) (opsOf Ω E)) (setup W hW) w' w.procs.length x ∧ ansOf a = x.elim [] (bytesOf ·.nonce) ∧
      ∀ P, x = some P → ∃ f hd, Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P := fun {_ y} p e l1 l2 l3 l4 => by
    subst e
    simp only [step, h1, h2, if_pos hon]
    let k : Call := ⟨.batch, 0, l.task.nat, (keysOf (Ω (.key (party l.p)))).1 ++ filePub W (party l.p) x, l.coins.nat⟩
    obtain ⟨a, w', v, g1, g2, g3, g4⟩ := run_along (Q := ⟨l.p, k, [], [], .replicate l.a 0, .replicate l.b 0⟩) (k := k)
      (fun s _ => w.procs ++ [(⟨l.p, k, [], [], s⟩ : Proc Store)]) r.flag l1 l2 l3
    exact ⟨a, w', y, g1, ⟨g3, fun P e => (p P e).1, .inr ⟨_, by rw [g4]; exact List.getElem?_concat_length, by exact l4⟩⟩, g2, fun P e => (p P e).2⟩
  rw [JPf.Bat.taskOf_batch] at st
  by_cases c : JPf.Bat.BatchIs (W l.p.1) l.p.2 l.task.nat
  case neg => rw [if_neg c] at st; exact fin (y := none) nofun rfl st.fault st.order st.reply st.next
  rw [if_pos c] at st
  simp only [reduceCtorEq, if_false] at st
  split at st
  case isFalse => exact fin (y := none) nofun rfl st.fault st.order st.reply st.next
  next d =>
  refine fin (fun P e => ?_) rfl st.fault st.order (st.reply.trans (congrArg (fun v => [(v, [])]) (List.append_nil _))) st.next
  cases e
  exact begun_of hon ok nm h2 c d.2.1 rfl ⟨rfl, rfl, rfl, rfl, fun m => if_pos m⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Threshold.Moulin.Out.L
