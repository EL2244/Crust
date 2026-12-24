import GyreHelped.Links.Witness.Relay.Drive
/-! # The steps of key generation and of a signing batch on real links -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open GyreHelped.Engine.Witness (Desk Fix Off offNode offNode_ne zeroFix keyCrew keySeats signCrew signSeats keyDealOut keyEchoOut
  stream_honest signSeats_node)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S k : ℕ} {α : Type}

/-- The answers of the ideal game's oracles that give each coin as the table does at the digest of its view, if that is off the nodes. -/
def Choice.fix (C : Choice p L κ S) (r : Run p) (rid : Digest) : Fix p L :=
  let off (v : Ext Fq) := if Off v then v else offNode
  fun | .coin (.inl (_, V), t) => off (C.plain (.coin (C.chain .next rid V) t))
      | .coin (.inr (_, V), t) => off (C.plain (.coin (C.chain .keyNext (C.digest (.name r)) V) t))
      | z => zeroFix p L z
theorem fix_off (C : Choice p L κ S) (r rid z) : Off (C.fix r rid (.coin z)) := by
  rcases z with ⟨⟨_, V⟩ | ⟨_, V⟩, t⟩ <;> simp only [Choice.fix] <;> split <;> first | assumption | exact offNode_ne
theorem chain_hashed (C : Choice p L κ S) (node : Digest → Input k → Node p) (d V) : C.chain node d (Input.hashed V) = C.chain node d V := by
  induction V generalizing d with
  | nil => rfl
  | cons i V ih => cases i <;> exact ih _

theorem fix_coin (C : Choice p L κ S) (r rid t) : (∀ R V, Off (C.plain (.coin (C.chain .next rid V) t)) →
    C.fix r rid (.coin (.inl (R, Input.hashed V), t)) = C.plain (.coin (C.chain .next rid V) t)) ∧
    ∀ r' V, Off (C.plain (.coin (C.chain .keyNext (C.digest (.name r)) V) t)) →
      C.fix r rid (.coin (.inr (r', Input.hashed V), t)) = C.plain (.coin (C.chain .keyNext (C.digest (.name r)) V) t) := by
  constructor <;> intro _ V h <;> simp only [Choice.fix] <;> rw [chain_hashed] <;> exact if_pos h
theorem last_step {C : Choice p L κ S} {σ r rid B cap H E sl s n j} {x : Proc p L 1} {o} (h : Seated C σ r rid (.inr ()) B x)
    (hx : s.keys[n]? = some x) (hj : x.core.party = .inl j) (hh : x.core.halted = false) (hc : x.keyAt E sl x.core.view = .echo (.pass o)) :
    let kid := C.digest (.kid r x.dg (o.rho, o.t))
    let v := if p.settingA then [] else x.core.toHolders sl x.table o
    step C cap H E sl (.step (.inr n) .echo) (s, B) = ((v, Sum.elim (fun b => macsOf C σ r j (.kid r kid) (.inl b)) fun i =>
      if p.settingA then 0 else C.mac σ r (.inl j) (.inr i) (.toHolder r kid (o.rho, o.t) (v.headD []) (v.getD (i.val + 1) []))),
      { s with keys := s.keys.set n { x with kid := some kid, made := x.core.view.length :: x.made } }, B) := by
  intro kid v
  have e := at_echo (x := { x with kid := some kid }) (n := .inr n) (node := .keyNext) (echo := .kid r kid) (lst := v)
    (sent := fun y cnt => if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
      (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j))
    (f := (.pass o : Plan 1 Fq (KeyOut p L sl))) ⟨h.meets, h.run, h.tied, h.deal⟩ hj hh
  simp only [step, answerWith, procStep, hx, hj, hc]
  rw [if_neg (by simp [hh])]
  simp only [exec_bind, run_hash, h.run]
  erw [run_signal, e, exec_eachOf (v := Sum.elim (fun b => macsOf C σ r j (.kid r kid) (.inl b)) fun i =>
    if p.settingA then 0 else C.mac σ r (.inl j) (.inr i) (.toHolder r kid (o.rho, o.t) (v.headD []) (v.getD (i.val + 1) []))) fun b => ?_]
  · rfl
  · cases b with
    | inl _ => rfl
    | inr _ =>
      dsimp only [Sum.elim_inr]
      split
      · rfl
      · exact run_tag (hj ▸ h.tied) ..

theorem Row.Like.sends {X : Row p L κ S k α} {D kid j x} (h : X.Like D kid j x) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hj : x.core.party = .inl j) (b) :
    (Proc.read X.ω X.Cw.dealing x true).core.streams (Proc.read X.ω X.Cw.dealing x true).table (.inr ()) x.core.dealNamed.length j b =
      X.ω.streams x.core.run X.Cw.dealing x.core.dealNamed.length (.inl j) (.inl b) := by
  have := stream_out none (read_true h.alike.streams true) (good hC _) (i := x.core.dealNamed.length) (by simp [Proc.read]) (b := .inl b) (.inl rfl)
  rw [stream_honest hC X.ω, show (Proc.read X.ω X.Cw.dealing x true).core.party = .inl j from hj] at this
  exact this

variable (C : Choice p L κ S) (σ : Fin S) (r : Run p) (rid : Digest) (B : Wires p L κ) (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat)
  (sl : Key.Slots L) (w : Engine.Witness.Own p L)
/-- The helpers' processes of key generation. -/
def keyRow (ns : Fin p.M → ℕ) (hold : Fin p.N → Fin p.M → List Fq) : Row p L κ S 1 (KeyOut p L sl) where
  C := C; σ := σ; r := r; rid := rid; B := B; cap := cap; H := H; E := E; sl := sl; w := w
  Cw := keyCrew r ns hold
  F := keySeats E sl r ns hold
  O := C.fix r rid
  name := none
  node := .keyNext
  d₀ := C.digest (.name r)
  get s := s.keys
  text kid d := kid.elim (.keyEcho r d) (.kid r)
  sent j x y c := if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
    (Deal.sent (Key.geo p.M p.h) c (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)
  pub o := some (o.rho, o.t)
  Keeps s s' := s' = { s with keys := s'.keys, born := s'.born } ∧ (s'.born = s.born ∨ r ∉ s.born ∧ s'.born = s.born ++ [r])
  Born s := r ∈ s.born
  Last x j y := p.settingA = false → ∀ o, x.keyAt E sl (C.table σ r rid) x.view = .echo (.pass o) → ∀ i, y.2 (.inr i) =
    C.mac σ r (.inl j) (.inr i) (.toHolder r (C.digest (.kid r (C.chain .keyNext (C.digest (.name r)) x.view) (o.rho, o.t))) (o.rho, o.t)
      (y.1.headD []) (y.1.getD (i.val + 1) []))
/-- The helpers' processes of a signing batch. -/
def signRow (R : Rid p) (pk : Rho × Vec 6 Fq) : Row p L κ S p.κ (Fin R.task.val → Circuit.Out p.κ Fq) where
  C := C; σ := σ; r := R.run; rid := rid; B := B; cap := cap; H := H; E := E; sl := sl; w := w
  Cw := signCrew R pk
  F := signSeats E R pk
  O := C.fix R.run rid
  name := some rid
  node := .next
  d₀ := rid
  get s := s.batches
  text _ d := .echo rid d
  sent j x y c := (List.finRange p.M).map (Deal.sent p.toGeometry c (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)
  pub _ := none
  Keeps s s' := s' = { s with batches := s'.batches }
  Born _ := True
  Last _ _ _ := True

variable {C σ r rid B cap H E sl w} (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅)
include hp hC
theorem key_like {ns hold D kid j x} (h : (keyRow C σ r rid B cap H E sl w ns hold).Like D kid j x) (t : Tidy D) {V} (hV : V <+: D.V) :
    x.keyAt E sl V = ((keyCrew r ns hold).proc w D j).keyAt E sl (C.table σ r rid) V ∧
      keyBatch1 x.table x.core j V = keyBatch1 (C.table σ r rid) ((keyCrew r ns hold).proc w D j) j V :=
  (key_plan hC E sl hp h.alike h.rid (h.own h.rid) (t.counted ..) (takesIn_mono hV)).imp_right fun e => e j rfl
theorem keyRow_ok (hm : C.Meets σ r) (ht : ∀ j, C.Tied σ r B (.inl j)) {ns : Fin p.M → ℕ} (hi : Injective ns) (hold) :
    (keyRow C σ r rid B cap H E sl w ns hold).Ok := by
  have tab (j : Fin p.M) : w.tab (C.table σ r rid) (.inl j) = C.table σ r rid := Engine.Witness.Own.tab_honest (by simp [hC.1])
  have pl {D kid j x} (h : (keyRow C σ r rid B cap H E sl w ns hold).Like D kid j x) (t : Tidy D) :
      x.keyAt E sl x.core.view = (keyRow C σ r rid B cap H E sl w ns hold).spot D j := by
    rw [h.core.2.2.1, (key_like hp hC h t List.prefix_rfl).1, ← tab j]; rfl
  have sd {D kid j x} (h : (keyRow C σ r rid B cap H E sl w ns hold).Like D kid j x) : Seated C σ r rid (.inr ()) B x :=
    ⟨hm, h.core.2.1, h.core.1 ▸ ht j, .inl ⟨h.rid, rfl⟩⟩
  refine ⟨hp, hC, hm, ht, fun _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, hi, fun s => ⟨rfl, .inl rfl⟩, fun s s' s'' h h' => ⟨by rw [h'.1, h.1], ?_⟩,
    fun s s' h hb => ?_, fun V t h => ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.2 with a | ⟨a, a'⟩ <;> rcases h'.2 with b | ⟨b, b'⟩
    · exact .inl (b.trans a)
    · exact .inr ⟨a ▸ b, a ▸ b'⟩
    · exact .inr ⟨a, b.trans a'⟩
    · exact (b (by simp [a'])).elim
  · rcases h.2 with a | ⟨a, -⟩
    · show r ∈ s'.born
      rw [a]; exact hb
    · exact (a hb).elim
  · exact (fix_coin C r rid t).2 r V h
  · intro s n x D kid j st hx h t h1 h2 o y e
    refine ⟨{ s with keys := s.keys.set n y }, ?_, rfl, rfl, .inl rfl⟩
    have hr : x.core.run = r := h.core.2.1
    rw [← pl h t, ← h.kid, ← hr] at e
    rw [← pl h t] at h2
    simp only [Row.move, keyRow, keySeats, step, answerWith, procStep, show s.keys[n]? = _ from hx, show x.core.party = .inl j from h.core.1] at e ⊢
    generalize x.keyAt E sl x.core.view = c at e h2 ⊢
    cases st
    case echo => exact (h1 rfl).elim
    case send => cases c <;> first | exact (h2 rfl _ _ rfl).elim | (dsimp only; erw [exec_map, e])
    all_goals dsimp only; erw [exec_map, e]
  · intro x D kid j c h
    have hl : ((keyCrew (L := L) r ns hold).proc w D j).dealNamed.length = D.cs.length := by simp [Engine.Witness.Crew.proc]
    show (if _ then _ else _) = keyDealOut sl (w.tab (C.table σ r rid) (.inl j)) ((keyCrew r ns hold).proc w D j) j _ c
    rw [keyDealOut, hl, tab, ← h.core.2.2.2.2]
    refine if_congr List.length_eq_zero_iff.symm ?_ (congrArg (List.map · _) (sent_local _ fun b => ?_))
    · have d := h.dealt c fun _ => []
      rw [formsSent_tie sl (read_true h.alike.streams true) (good hC _) (.inl (Sum.isLeft_iff.2 ⟨j, h.core.1⟩))
        (by simp [Proc.read]) (d.own h.rid (by simp [Proc.read, Proc.took])).1 (d.own h.rid (by simp [Proc.read, Proc.took])).2]
      refine congrArg (List.map · _) (funext fun b => ?_)
      simp only [formsSent, stream_honest hC]
      rw [show (Proc.read _ _ x true).face.core.party = .inl j from h.core.1, show (Proc.read _ _ x true).face.core.run = r from h.core.2.1]
      rfl
    · rw [h.sends hC h.core.1, Engine.Proc.streams, stream_honest hC, h.core.2.1]; rfl
  · intro s n x D kid j c hx h t hc
    have e := (pl h t).trans hc
    have hv := h.core.2.2.1
    have hc' : ((keyCrew r ns hold).proc w D j).keyAt E sl (C.table σ r rid) D.V = .echo c := by rw [← tab j]; exact hc
    have out : (keySeats E sl r ns hold).echoOut (w.tab (C.table σ r rid) (.inl j)) ((keyCrew r ns hold).proc w D j) =
        match (generalizing := false) c with | .pass o => if p.settingA then [] else ((keyCrew r ns hold).proc w D j).toHolders sl (C.table σ r rid) o | _ => [] := by
      simp only [keySeats, keyEchoOut, tab]
      erw [hc']
      cases c <;> rfl
    by_cases last : ∃ o, c = .pass o
    · obtain ⟨o, rfl⟩ := last
      refine ⟨_, _, last_step (sd h) hx h.core.1 h.core.2.2.2.1 e, ⟨by rw [← hv]; rfl, rfl, .inl rfl⟩, Eq.trans ?_ out.symm, fun _ => rfl,
        fun hB o' e' i => ?_⟩
      · dsimp only
        split
        · rfl
        next hA =>
        have ne : x.core.dealNamed ≠ [] := List.length_pos_iff.1 (by
          have := (last_counts (.inl hc')).1; have := h.core.2.2.2.2; have := t.1; have := t.2.1; omega)
        refine (toHolders_tie sl o h.alike.streams h.rid (good hC _) ne (by simpa using hA)).trans ?_
        unfold Engine.Proc.toHolders Engine.Proc.maskStreams
        simp only [stream_honest hC]
        rw [show x.face.core.party = .inl j from h.core.1, show x.face.core.run = r from h.core.2.1]
        rfl
      · obtain rfl : o = o' := by cases hc'.symm.trans e'; rfl
        simp only [hB, Sum.elim_inr, Bool.false_eq_true, if_false, h.dg]
        rfl
    · have hr : x.core.run = r := h.core.2.1
      refine ⟨([], macsOf C σ r j (kid.elim (.keyEcho r x.dg) (.kid r))), { s with keys := s.keys.set n { x with made := D.V.length :: x.made } }, ?_,
        ?_⟩
      · simp only [Row.move, keyRow, keySeats, step, answerWith, procStep, show s.keys[n]? = _ from hx, show x.core.party = .inl j from h.core.1, e,
          hr, h.kid]
        cases c <;> first | exact (last ⟨_, rfl⟩).elim | (dsimp only; erw [exec_map, at_echo (sd h) h.core.1 h.core.2.2.2.1]; rw [hv, h.kid])
      · rw [← h.kid]
        cases c <;> first
          | exact (last ⟨_, rfl⟩).elim
          | exact ⟨⟨rfl, rfl, .inl rfl⟩, out.symm, fun _ => rfl, fun _ _ q => by cases hc'.symm.trans q⟩
  · intro s n x D kid j v f hx h t hc
    have e := (pl h t).trans hc
    have hr : x.core.run = r := h.core.2.1
    refine ⟨rfl, { s with
      keys := s.keys.set n { x with made := D.V.length :: x.made }, born := if r ∈ s.born then s.born else s.born ++ [r] }, ?_, ⟨rfl, rfl, ?_⟩, ?_⟩
    · simp only [Row.move, keyRow, keySeats, step, answerWith, procStep, show s.keys[n]? = _ from hx, show x.core.party = .inl j from h.core.1, e, hr]
      erw [exec_map, at_send (sd h) h.core.1 h.core.2.2.2.1 h.rid]
      by_cases b : r ∈ s.born <;> simp [b, h.core.2.2.2.1, h.core.2.2.1]
    · by_cases b : r ∈ s.born <;> simp [b]
    · show r ∈ ite ..
      by_cases b : r ∈ s.born <;> simp [b]

omit hp in
theorem sign_like {R : Rid p} {pk D kid j x} (h : (signRow C σ rid B cap H E sl w R pk).Like D kid j x) (t : Tidy D) :
    ∃ dn tn key blind ν made, x = ⟨swap ((signCrew R pk).proc w D j) dn tn, key, blind, ν, some rid, kid, C.chain .next rid D.V, made⟩ ∧
      Proc.signAt E (⟨swap ((signCrew R pk).proc w D j) dn tn, key, blind, ν, some rid, kid, C.chain .next rid D.V, made⟩ : Proc p L p.κ) D.V =
        (signRow C σ rid B cap H E sl w R pk).spot D j := by
  obtain ⟨⟨⟨dn, tn, e, h1, h2⟩, ht⟩, hr, hk, hd, -⟩ := h
  obtain ⟨_, key, blind, ν, _, _, _, made⟩ := x
  dsimp only at e hr hk hd; subst e hr hk hd
  refine ⟨dn, tn, key, blind, ν, made, rfl, (sign_plan hC E (ns := R.nonces) ht h1 h2 rfl rfl (t.counted ..)).trans ?_⟩
  refine Eq.trans ?_ (signSeats_node (ω := w.tab (C.table σ R.run rid) (.inl j)) R pk D j).symm
  rw [Engine.Witness.Own.tab_honest (by simp [hC.1])]
  rfl
theorem signRow_ok {R : Rid p} (hm : C.Meets σ R.run) (ht : ∀ j, C.Tied σ R.run B (.inl j)) (hi : Injective R.nonces) (pk) :
    (signRow C σ rid B cap H E sl w R pk).Ok := by
  have tab (j : Fin p.M) : w.tab (C.table σ R.run rid) (.inl j) = C.table σ R.run rid := Engine.Witness.Own.tab_honest (by simp [hC.1])
  have plain (s n x D kid j st) (hx : s.batches[n]? = some x) (h : (signRow C σ rid B cap H E sl w R pk).Like D kid j x) (t : Tidy D) (o y)
      (e : exec (op C) (stepProc (fun _ => True) (.inl n) j .next (.echo rid x.dg) ((signRow C σ rid B cap H E sl w R pk).sent j x) []
        ((signRow C σ rid B cap H E sl w R pk).spot D j) st x) B = ((o, y), B)) :
      step C cap H E sl (.step (.inl n) st) (s, B) = (o, { s with batches := s.batches.set n y }, B) := by
    obtain ⟨dn, tn, key, blind, ν, made, rfl, pl⟩ := sign_like hC h t
    rw [← pl] at e
    simp only [step, answerWith, procStep, hx]
    erw [exec_map, e]
  refine ⟨hp, hC, hm, ht, fun _ => ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, fun i j e => hi (Fin.ext e), fun s => rfl,
    fun s s' s'' h h' => h'.trans (by rw [h]), fun _ _ _ _ => trivial, fun V t h => ?_,
    fun s n x D kid j st hx h t _ _ o y e => ⟨_, plain s n x D kid j st hx h t o y e, rfl, rfl⟩, fun x D kid j c h => ?_,
    fun s n x D kid j c hx h t hc => ?_, fun s n x D kid j v f hx h t hc => ?_⟩
  · exact (fix_coin C R.run rid t).1 R V h
  · have hl : ((signCrew (L := L) R pk).proc w D j).dealNamed.length = D.cs.length := by simp [Engine.Witness.Crew.proc]
    refine congrArg (List.map · _) (sent_local _ fun b => ?_)
    erw [h.sends hC h.core.1, hl, Engine.Proc.streams, stream_honest hC, h.core.2.1, h.core.2.2.2.2, tab]; rfl
  · have e := plain s n x D kid j .echo hx h t _ _ (by
      rw [hc]; exact at_echo (d := .inl (R.task, R.nonces)) ⟨hm, h.core.2.1, h.core.1 ▸ ht j, .inr ⟨h.rid, rfl⟩⟩ h.core.1 h.core.2.2.2.1)
    refine ⟨_, _, e, ⟨?_, rfl⟩, rfl, fun _ => rfl, trivial⟩
    have : (signRow C σ rid B cap H E sl w R pk).named kid x.dg c = x.kid := by rw [h.kid]; cases c <;> rfl
    rw [this, h.core.2.2.1]; rfl
  · exact (Shape.batch_not_sealed _ _ _ _ _ _ _ ((signSeats_node R pk D j).symm.trans hc)).elim
end GyreHelped.Links.Witness
