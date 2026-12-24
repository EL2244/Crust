import Refine.MoulinUnaided.Guards.Statement
import Refine.MoulinUnaided.Proof.Plays
/-! # The specification keeps its tests and pads -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Guards
open Common _root_.Moulin _root_.MoulinUnaided Classical

theorem ok_bind {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem ok_check {a p} (h : check a p = .ok ()) : p := by_contra fun n => by rw [check, if_neg n] at h; cases h
theorem isOk_iff {α : Type} {x : Except Abort α} : x.isOk ↔ ∃ a, x = .ok a := by cases x <;> simp [Except.isOk, Except.toBool]
theorem hears : Hears := fun O ch r y l ch' h => by
  unfold Chan.receive at h
  split at h
  swap
  · cases h
  obtain ⟨_, a, h⟩ := ok_bind h
  obtain ⟨_, b, h⟩ := ok_bind h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨‹_›, ok_check b, ok_check a, fun t => by simp only [Chan.absorb, t, Landed.digest, Landed.restHash]; split <;> rfl⟩
theorem checked {O k sid commits l} (hk : k.rnd ≠ none) (h : Checking.settle O k sid commits l = .ok ()) : Checked O k sid commits l := by
  rw [Checking.settle, if_neg hk] at h
  obtain ⟨_, a, h⟩ := ok_bind h
  refine ⟨_, ?_, ok_check h⟩
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun x hx => ?_)
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (ok_check a x hx)
  rfl
section
variable {ε ω : Type} {O : Calls} {E : Engine ε ω} {ch : Chan} {l : Landed}
theorem tested {p : Prep ε} {c w r} (pa : ch.party) (h : p.finalCheck O E ch c l w 4 = .ok r) : EngineTested E p l := by
  simp only [Prep.finalCheck, pa, not_true, if_false, Nat.reduceEqDiff] at h
  obtain ⟨e, a, h⟩ := ok_bind h
  obtain ⟨_, b, -⟩ := ok_bind h
  refine ⟨e, ?_, b⟩
  cases hp : p.engine <;> rw [hp] at a <;> cases a
  rfl
theorem holds {a b x r} (h : Checking.start O ch a b (some x) = .ok r) : r.1.rnd ≠ none := by
  obtain ⟨_, _, h⟩ := ok_bind h
  obtain rfl := Except.ok.inj h
  nofun
theorem batch_final {s : Batching ε ω} {n x w r} (pa : ch.party) (h : s.final O E ch l n x w = .ok r) :
    (n = 5 ∧ ∃ y, r.2.phase = .load y) ∨ (r.2.phase = .final n x w ∧ (n = 4 → EngineTested E s.prep l)) := by
  unfold Batching.final at h
  split_ifs at h with e
  · simp only [Batching.load, pa, if_true] at h
    obtain ⟨_, -, h⟩ := ok_bind h
    obtain rfl := Except.ok.inj h
    exact .inl ⟨e, _, rfl⟩
  · obtain ⟨_, a, h⟩ := ok_bind h
    obtain rfl := Except.ok.inj h
    exact .inr ⟨rfl, fun e => tested pa (e ▸ a)⟩
theorem batch_proceed {s : Batching ε ω} {t r old p} (pa : ch.party) (h : s.proceed O E ch l t = .ok r) : BatchPhase.From E p l old r.2.phase := by
  cases t
  swap
  · obtain rfl := Except.ok.inj h; trivial
  · obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨e, -⟩ | ⟨e, -⟩ := batch_final pa h
    · cases e
    · rw [e]; exact .inl rfl
theorem key_final {s : Making ε ω} {n x w r} (pa : ch.party) (h : s.final O E ch l n x w = .ok r) :
    (n = 5 ∧ r.2.phase = .convert x) ∨ (r.2.phase = .final n x w ∧ (n = 4 → EngineTested E s.prep l)) := by
  unfold Making.final at h
  split_ifs at h with e
  · obtain rfl := Except.ok.inj h
    exact .inl ⟨e, rfl⟩
  · obtain ⟨_, a, h⟩ := ok_bind h
    obtain rfl := Except.ok.inj h
    exact .inr ⟨rfl, fun e => tested pa (e ▸ a)⟩
theorem key_proceed {s : Making ε ω} {t r old p sid} (pa : ch.party) (h : s.proceed O E ch l t = .ok r) : KeyPhase.From O E p sid l old r.2.phase := by
  cases t
  swap
  · obtain rfl := Except.ok.inj h; trivial
  · obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨e, -⟩ | ⟨e, -⟩ := key_final pa h
    · cases e
    · rw [e]; exact .inl rfl
end
theorem stops : Stops := fun ε ω O expand K E R run ch l pa => by
  refine ⟨fun s r h => ?_, fun s r h => ?_⟩
  · cases e : s.phase <;> simp only [batching, e] at h
    case «open» k c b =>
      obtain ⟨_, a, h⟩ := ok_bind h
      obtain rfl := Except.ok.inj h
      exact .inr ⟨rfl, k, c, b, rfl, fun n => checked n a⟩
    all_goals
      obtain ⟨y, a, h⟩ := ok_bind h
      obtain rfl := Except.ok.inj h
      refine .inl ⟨_, rfl, ?_⟩
      simp only [Batching.next, e, pa, if_true] at a
    case products => obtain ⟨_, -, a⟩ := ok_bind a; exact batch_proceed pa a
    case program => exact batch_proceed pa a
    case final =>
      obtain ⟨e, _, f⟩ | ⟨f, t⟩ := batch_final pa a <;> rw [show (y.1, y.2).2.phase = _ from f]
      exacts [⟨_, _, congrArg (BatchPhase.final · _ _) (Nat.succ.inj e)⟩, .inr ⟨⟨_, _, rfl⟩, t⟩]
    case load x =>
      simp only [Batching.checkKey, pa, if_true] at a
      obtain ⟨_, b, a⟩ := ok_bind a
      obtain rfl := Except.ok.inj a
      exact ⟨⟨_, rfl⟩, holds b⟩
    case commit => obtain rfl := Except.ok.inj a; exact ⟨rfl, rfl⟩
    all_goals ((repeat obtain ⟨_, _, a⟩ := ok_bind a); cases Except.ok.inj a); trivial
  · cases e : s.phase <;> simp only [making, Making.step, e] at h
    case upload => simp only [Making.keys, pa, if_true] at h; ((repeat obtain ⟨_, _, h⟩ := ok_bind h); cases Except.ok.inj h); trivial
    case products =>
      iterate 5 obtain ⟨_, -, h⟩ := ok_bind h
      split_ifs at h <;> ((repeat obtain ⟨_, _, h⟩ := ok_bind h); cases Except.ok.inj h) <;> trivial
    case seed =>
      obtain ⟨_, b, h⟩ := ok_bind h
      obtain rfl := Except.ok.inj h
      exact ⟨rfl, holds ((congrArg (Checking.start _ _ _ _ · = _) (if_pos pa)).mp b)⟩
    case claimsOpen =>
      unfold Making.close at h
      obtain ⟨_, a, h⟩ := ok_bind h
      dsimp only at h
      split_ifs at h <;> ((repeat obtain ⟨_, _, h⟩ := ok_bind h); cases Except.ok.inj h) <;> exact .inr ⟨_, _, _, _, _, _, rfl, fun n => checked n a⟩
    case handed => ((repeat obtain ⟨_, _, h⟩ := ok_bind h); cases Except.ok.inj h); exact .inl rfl
    case stored => obtain rfl := Except.ok.inj h; rw [e]; exact .inl rfl
    all_goals
      obtain ⟨y, a, h⟩ := ok_bind h
      obtain rfl := Except.ok.inj h
      simp only [Making.next, e, pa, if_true] at a
    case dealTest => obtain ⟨_, -, a⟩ := ok_bind a; exact key_proceed pa a
    case program => exact key_proceed pa a
    case final =>
      obtain ⟨e, f⟩ | ⟨f, t⟩ := key_final pa a <;> rw [show (y.1, y.2).2.phase = _ from f]
      exacts [⟨_, _, congrArg (KeyPhase.final · _ _) (Nat.succ.inj e)⟩, .inr ⟨⟨_, _, rfl⟩, t⟩]
    case convert => obtain rfl := Except.ok.inj a; rfl
    case seedCommit => obtain rfl := Except.ok.inj a; exact ⟨rfl, rfl⟩
    case seedOpen =>
      obtain ⟨_, b, a⟩ := ok_bind a
      split_ifs at a <;> obtain rfl := Except.ok.inj a <;> exact ⟨_, _, rfl, fun n => checked n b⟩
    case claims =>
      obtain ⟨_, b, a⟩ := ok_bind a
      obtain rfl := Except.ok.inj a
      exact ⟨rfl, holds (by simpa only [Making.mine, pa, if_true] using b)⟩
    case claimsCommit => obtain rfl := Except.ok.inj a; exact ⟨rfl, rfl⟩
    case nonces => ((repeat obtain ⟨_, _, a⟩ := ok_bind a); cases Except.ok.inj a); trivial
    case key => obtain ⟨_, _, a⟩ := ok_bind a; split_ifs at a <;> ((repeat obtain ⟨_, _, a⟩ := ok_bind a); cases Except.ok.inj a) <;> trivial
theorem receive_party {O} {ch : Chan} {r y l ch'} (h : ch.receive O r y = .ok (l, ch')) : ch'.party = ch.party := by
  unfold Chan.receive at h
  split at h
  swap
  · cases h
  obtain ⟨_, a, h⟩ := ok_bind h
  obtain ⟨_, b, h⟩ := ok_bind h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  unfold Chan.absorb
  split <;> rfl
theorem signing_step {O H b} {ch : Chan} {s : Request} {l x ch' s'} (pa : ch.party) (h : (signing O H b).step ch s l = .ok (x, ch', s')) :
    ch'.party ∧ (x = .done ∨ (∃ r, x = .round r ∧ s'.flight.round = s.flight.round + 1 ∧ s'.flight.round ≤ 3) ∨ ∃ r, x = .last r ∧ s.flight.round = 3) := by
  obtain ⟨msg, fl⟩ := s
  obtain ⟨_, -, h⟩ := ok_bind h
  cases fl <;> dsimp only at h
  · split_ifs at h <;> obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    exacts [⟨pa, .inl rfl⟩, ⟨pa, .inr (.inl ⟨_, rfl, rfl, Nat.le_succ 2⟩)⟩]
  · obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    exact ⟨pa, .inr (.inl ⟨_, rfl, rfl, le_rfl⟩)⟩
  · rw [if_pos pa] at h
    obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    exact ⟨pa, .inr (.inr ⟨_, rfl, rfl⟩)⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    exact ⟨pa, .inl rfl⟩
  · cases h
theorem inOrder : InOrder := fun O H b p y pa => by
  dsimp only [Party.round]
  cases e : p.ch.receive O p.waiting y >>= fun (l, ch) => (signing O H b).step ch p.state l with
  | error => exact ⟨nofun, nofun, fun _ => rfl⟩
  | ok z =>
    obtain ⟨x, ch', s'⟩ := z
    obtain ⟨⟨l, ch⟩, h₁, h₂⟩ := ok_bind e
    obtain ⟨q, rfl | ⟨r, rfl, u, w⟩ | ⟨r, rfl, u⟩⟩ := signing_step ((receive_party h₁).trans pa) h₂
    · exact ⟨nofun, nofun, fun _ => rfl⟩
    · refine ⟨fun p' hp => ?_, fun m hm => ?_, fun _ => rfl⟩
      · obtain rfl := Option.some.inj hp
        exact ⟨q, u, w, rfl⟩
      · dsimp only at hm
        split_ifs at hm <;> cases hm
    · exact ⟨nofun, fun _ _ => ⟨u, rfl⟩, fun _ => rfl⟩
theorem of_same (f : _root_.MoulinUnaided.Field) (x : f.T) : f.of x f = x := Pi.single_eq_same ..
theorem under {O ch ι v v'} (h : v = v') : (padded O ch ι v).data = [packMod (ch.pad O "online" [le 1 ι, ch.dg] v')] := h ▸ rfl
theorem playsRequest : PlaysRequest := by
  intro O g i n m sid b a ypub msg B ch l hb H A first t run step sums Under e h₁ h₂ h₃ pa
  obtain ⟨p₁, p₂, p₃, p₄⟩ := plays g True i n m sid b a ypub msg hb
  have go : check .OutOfTurn (B.ch.sid = ch.sid ∧ B.ch.place = ch.place ∧ B.ch.party = ch.party) = .ok () := if_pos ⟨h₁, h₂, h₃⟩
  rw [← e] at p₁ p₂ p₃ p₄
  refine ⟨fun y k hy hk => ⟨_, _, _, by simp only [run, acts, p₁]; rfl, by
      simp only [Batch.spend, hy]; rw [if_pos ⟨List.cons_ne_nil _ _, fun _ h => by rw [List.mem_singleton.1 h, hk]; rfl⟩], rfl, by rw [List.filterMap_cons, hk]; rfl,
      by clear p₁ p₂ p₃ p₄; refine under ?_; rw [List.filterMap_cons, hk, of_same]; exact List.append_nil _⟩, ?_,
    fun c W' => ⟨⟨_, _, _, by simp only [run, acts, p₃]; rfl, by simp only [step, signing, go]; rfl,
        by refine under ?_; rw [of_same]; exact List.append_nil _⟩,
      fun v' => ⟨_, _, _, by simp only [run, acts, p₄]; rfl, by simp only [step, signing, go]; exact congrArg _ (if_pos pa),
        by refine under ?_; rw [of_same]; exact List.append_nil _⟩⟩⟩
  intro W'
  have q := p₂ none W'
  clear p₁ p₂ p₃ p₄
  have one : [t].zipIdx = [(t, 0)] := rfl
  cases hv : B.fixed.shareV H msg t W' with
  | none =>
    rw [show B.fixed.shareV _ msg _ W' = none from hv] at q
    replace hv : B.fixed.shareV H msg t (chunk 768 (l.values P 0) 0) = none := hv
    exact .inl ⟨by simp only [run, acts, q]; rfl, by simp only [step, signing, go, one, List.map_cons, List.map_nil, hv]; rfl⟩
  | some x =>
    rw [show B.fixed.shareV _ msg _ W' = some x from hv] at q
    replace hv : B.fixed.shareV H msg t (chunk 768 (l.values P 0) 0) = some x := hv
    exact .inr ⟨_, _, _, _, x.1, by simp only [run, acts, q]; rfl,
      by simp only [step, signing, go, one, List.map_cons, List.map_nil, hv]; rfl, by rfl, by rw [of_same],
      by refine under ?_; rw [of_same]; rfl⟩
end Refine.MoulinUnaided.Wire.Guards
