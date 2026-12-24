import MoulinCores.Witness.Engine.Beside.Sides

/-! # The steps after the message, beside corrupt signers

The run on both sides is followed move by move by a run with no corrupt party on the merged memory, to which `signsAt` applies. -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Witness.Run Wire.Outer _root_.MoulinCores.Run.Honest
open Late (Five refusing clerk_call)
variable {p : Profile} {F : Frame p} {C C₀ : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {N : Counts} {c : p.Crew}
  {hash : (z : (F.setting C C').Hash) → Setting.Hash.Ans _ z} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key}

/-! ## The book -/
variable (H C₀) in
/-- The reply and the book after a call of `j` on the first attempt of batch 2, which has the request `q`. -/
def booked (k : Public) (q : MoulinCores.Request p) (j : p.Party) (B : Book p) : (x : Five p) → Option (x.act j).Shows × Book p
  | .top msg => if (B.phase j (2, 0)).map (·.1) = some .ready then (some (0 : High), { B.setPhase j (2, 0) (some (.topped, { msg })) with
      tops := update B.tops (2, 0) (update (B.tops (2, 0)) j (some msg))
      signed := if ∀ l ∈ p.signers q.crew \ C₀, update (B.tops (2, 0)) j (some msg) l = some msg then msg :: B.signed else B.signed }) else (none, B)
  | .hear w => match B.phase j (2, 0) with
    | some (.topped, v) => let ch := sampleInBall (H (commitment H k.pk v.msg w))
      (some (), if Admitted ch then B.setPhase j (2, 0) (some (.before 0, { v with top := w, chal := ch })) else B.close j (2, 0))
    | _ => (none, B)
  | .opens => match B.phase j (2, 0) with
    | some (.before n, v) => let v' : View := if n = p.last then { v with kit := (0, 0) } else v
      if (∀ b, p.stage b = n → B.held j (.block (q.blockAt 2 0 b)) = some (.bound (2, 0))) ∧ (n = p.last → B.Free j q.crew (.kit (0, 0))) then
        (some ((0 : Vec 6 Fq), if n = p.last ∧ ∀ l ∈ p.signers q.crew \ C₀, update (B.opens (2, 0) n) j (some v') l = some v' then
          some ((0 : Fp), False, (none : Option Dither)) else none),
        { (B.mark j (fun y => (∃ b, p.stage b = n ∧ y = .block (q.blockAt 2 0 b)) ∨ n = p.last ∧ y = .kit (0, 0)) .spent).setPhase j (2, 0) (some (.after n, v')) with
          opens := update B.opens (2, 0) (update (B.opens (2, 0)) n (update (B.opens (2, 0) n) j (some v'))) })
      else (none, B)
    | _ => (none, B)
  | .tell ψ D => match B.phase j (2, 0) with
    | some (.after n, v) => let v := { v with low := fun l => if p.stage (p.slot l) = n then ψ l else v.low l }
      (some (), if ∀ l, p.stage (p.slot l) = n → p.Inside l (ψ l) then
          B.setPhase j (2, 0) (some (if n = p.last then (.releasing, { v with mask := D }) else (.before (n + 1), v))) else B.close j (2, 0))
    | _ => (none, B)
  | .release => match B.phase j (2, 0) with
    | some (.releasing, v) => if B.held j (.nonce (q.nonce 0)) = some (.bound (2, 0)) then
        (some (if ∀ l ∈ p.signers q.crew \ C₀, update (B.releases (2, 0)) j (some v) l = some v then some False else (none : Option Prop)),
          { (B.mark j (· = .nonce (q.nonce 0)) .spent).close j (2, 0) with releases := update B.releases (2, 0) (update (B.releases (2, 0)) j (some v)) })
      else (none, B)
    | _ => (none, B)
variable {k : Public} {q : MoulinCores.Request p} {j : p.Party} {B B' : Book p}
theorem fixed_booked (hk : B.key = some k) (hq : B.requests[2]? = some q) (x : Five p) :
    fixed (refusing H) (Book.step C₀ N (.act 2 (x.act j)) B) = .pure (booked C₀ H k q j B x) := by
  cases x
  case top => simp only [Book.step, hk, hq, Five.act, Book.act, booked]; split_ifs <;> rfl
  case hear w =>
    rcases hp : B.phase j (2, 0) with _ | ⟨_ | _ | n | n | _, v⟩ <;>
      simp only [Book.step, hk, hq, Five.act, Book.act, booked, hp, digest, challengeOf, LawfulMonad.bind_assoc, pure_bind] <;> rfl
  case tell ψ D => rcases hp : B.phase j (2, 0) with _ | ⟨_ | _ | n | n | _, v⟩ <;> simp only [Book.step, hk, hq, Five.act, Book.act, booked, hp] <;> rfl
  all_goals rcases hp : B.phase j (2, 0) with _ | ⟨_ | _ | n | n | _, v⟩ <;> simp only [Book.step, hk, hq, Five.act, Book.act, booked, hp] <;>
    try exact (rfl : PMF.pure (none, B) = _)
  · generalize (if n = p.last then ({ v with kit := (0, 0) } : View) else v) = v'
    by_cases a : (∀ b, p.stage b = n → B.held j (.block (q.blockAt 2 0 b)) = some (.bound (2, 0))) ∧ (n = p.last → B.Free j q.crew (.kit (0, 0)))
    · erw [if_pos a, if_pos a]
      by_cases b : n = p.last ∧ ∀ l ∈ p.signers q.crew \ C₀, update (B.opens (2, 0) n) j (some v') l = some v'
      · simp only [if_pos b]; rfl
      · simp only [if_neg b]; rfl
    · erw [if_neg a, if_neg a]; rfl
  · split_ifs
    · rw [Threshold.Witness.fixed_map]
      refine (congrArg _ (show _ = PMF.pure _ from rfl)).trans ((PMF.pure_map ..).trans ?_)
      erw [if_neg id]; rfl
    · rfl
    · rfl
theorem booked_keeps (x : Five p) : let B₁ := (booked C₀ H k q j B x).2
    B₁.key = B.key ∧ B₁.requests = B.requests ∧ B₁.rounded = B.rounded ∧ B.signed ⊆ B₁.signed ∧
      ∀ i ≠ j, B₁.held i = B.held i ∧ B₁.phase i = B.phase i ∧ B₁.tops (2, 0) i = B.tops (2, 0) i := by
  cases x <;> simp only [booked] <;> (try split) <;> (try split_ifs) <;>
    simp +contextual [Book.setPhase, Book.close, Book.mark, update_of_ne]
/-- The desk after the call, and the label of the message that the call sends. -/
def labelOf (W : Desk F.rings) (x : Five p) (j : p.Party) (o : Option (x.act j).Shows × Book p) :=
  W.note (fun _ => default) (Frame.unmarked _) o.2 (.act 2 (x.act j)) o.1
variable (c) in
/-- Two results of one call agree on the caller, on the message that is due and on what the clerk reads. -/
def Alike (W W' : Desk F.rings) (j : p.Party) (B B' : Book p) (x : Five p) (o o' : Option (x.act j).Shows × Book p) : Prop :=
  o.2.held j = o'.2.held j ∧ o.2.phase j = o'.2.phase j ∧ (B.tops (2, 0) j = B'.tops (2, 0) j → o.2.tops (2, 0) j = o'.2.tops (2, 0) j) ∧
    (labelOf W x j o).2 = (labelOf W' x j o').2 ∧ ((labelOf W x j o).2 = none → o.1 = o'.1) ∧ ∀ i l, (labelOf W x j o).2 = some (i, l) →
      i = j ∧ l.attempt = (2, 0) ∧ ∀ (L : Tally F.rings) y, L.read c (.act 2 (x.act j)) (o.1, some ⟨l, y⟩) = L.read c (.act 2 (x.act j)) (o'.1, some ⟨l, y⟩)
theorem booked_same {C₁} (e : B.requests = B'.requests) (hd : B.held j = B'.held j) (ph : B.phase j = B'.phase j) (x : Five p) (W W' : Desk F.rings) :
    Alike c W W' j B B' x (booked C₀ H k q j B x) (booked C₁ H k q j B' x) := by
  have fr : B'.Free j q.crew (.kit (0, 0)) ↔ B.Free j q.crew (.kit (0, 0)) := by simp only [Book.Free, e, hd]
  have no (y : Five p) : (labelOf W y j (none, B)).2 = none ∧ (labelOf W' y j (none, B')).2 = none := by cases y <;> exact ⟨rfl, rfl⟩
  have stay (y : Five p) (a : booked C₀ H k q j B y = (none, B)) (b : booked C₁ H k q j B' y = (none, B')) : Alike c W W' j B B' y (booked C₀ H k q j B y) (booked C₁ H k q j B' y) := by
    rw [a, b]; exact ⟨hd, ph, id, (no y).1.trans (no y).2.symm, fun _ => rfl, fun i l h => by rw [(no y).1] at h; cases h⟩
  have cl : (B.close j (2, 0)).held j = (B'.close j (2, 0)).held j ∧ (B.close j (2, 0)).phase j = (B'.close j (2, 0)).phase j := by
    simp only [Book.close, Book.setPhase, Book.mark, update_self, hd, ph, and_true]; congr!
  cases x
  case top msg =>
    by_cases a : (B.phase j (2, 0)).map (·.1) = some .ready
    · simp only [booked, ← ph, if_pos a]
      exact ⟨hd, by simp only [Book.setPhase, update_self, ph], fun _ => by simp only [update_self], rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, fun _ _ => rfl⟩⟩
    · exact stay _ (if_neg a) (if_neg (ph ▸ a))
  all_goals rcases hp : B.phase j (2, 0) with _ | ⟨_ | _ | n | n | _, v⟩ <;> have hp' := ph ▸ hp <;>
    try (refine stay _ ?_ ?_ <;> simp only [booked, hp, hp'] <;> done)
  · simp only [booked, hp, hp']
    split_ifs
    · exact ⟨hd, by simp only [Book.setPhase, update_self, ph], id, rfl, fun _ => rfl, nofun⟩
    · exact ⟨cl.1, cl.2, id, rfl, fun _ => rfl, nofun⟩
  · simp only [booked, hp, hp', fr, ← hd]
    generalize (if n = p.last then ({ v with kit := (0, 0) } : View) else v) = v'
    by_cases a : (∀ b, p.stage b = n → B.held j (.block (q.blockAt 2 0 b)) = some (.bound (2, 0))) ∧ (n = p.last → B.Free j q.crew (.kit (0, 0)))
    · rw [if_pos a, if_pos a]
      refine ⟨by simp only [Book.setPhase, Book.mark, update_self, hd]; congr!, by simp only [Book.setPhase, Book.mark, update_self, ph], id, ?_, ?_, ?_⟩ <;>
        simp only [labelOf, Five.act, Desk.note, Book.setPhase, update_self]
      · nofun
      · rintro _ _ ⟨⟩; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · rw [if_neg a, if_neg a]; exact ⟨hd, ph, id, rfl, fun _ => rfl, nofun⟩
  · simp only [booked, hp, hp']
    split_ifs
    · exact ⟨hd, by simp only [Book.setPhase, update_self, ph], id, rfl, fun _ => rfl, nofun⟩
    · exact ⟨hd, by simp only [Book.setPhase, update_self, ph], id, rfl, fun _ => rfl, nofun⟩
    · exact ⟨cl.1, cl.2, id, rfl, fun _ => rfl, nofun⟩
  · simp only [booked, hp, hp', ← hd]
    by_cases a : B.held j (.nonce (q.nonce 0)) = some (.bound (2, 0))
    · rw [if_pos a, if_pos a]
      refine ⟨by simp only [Book.close, Book.setPhase, Book.mark, update_self, hd], by simp only [Book.close, Book.setPhase, Book.mark, update_self, ph], id, ?_, ?_, ?_⟩ <;>
        simp only [labelOf, Five.act, Desk.note, update_self, Option.getD_some]
      · nofun
      · rintro _ _ ⟨⟩; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · rw [if_neg a, if_neg a]; exact ⟨hd, ph, id, rfl, fun _ => rfl, nofun⟩
/-- The message that is handed to Top last by all honest signers is signed. -/
theorem booked_signed (x : Five p) (hj : j ∉ C₀) (hs : j ∈ p.signers q.crew) (h : ∀ m, (∀ l ∈ p.signers q.crew \ C₀, B.tops (2, 0) l = some m) → m ∈ B.signed) (m) :
    (∀ l ∈ p.signers q.crew \ C₀, (booked C₀ H k q j B x).2.tops (2, 0) l = some m) → m ∈ (booked C₀ H k q j B x).2.signed := by
  cases x
  case top msg =>
    simp only [booked]
    split_ifs with a b
    · intro z; obtain rfl : msg = m := by simpa using z j (mem_sdiff.2 ⟨hs, hj⟩)
      exact List.mem_cons_self
    · intro z; obtain rfl : msg = m := by simpa using z j (mem_sdiff.2 ⟨hs, hj⟩)
      exact (b (by simpa using z)).elim
    · exact h m
  all_goals simp only [booked]; split <;> (try split_ifs) <;> exact h m
theorem booked_new (x : Five p) (m) (h : m ∈ (booked ∅ H k q j B x).2.signed) :
    m ∈ B.signed ∨ ∀ l ∈ p.signers q.crew, (booked ∅ H k q j B x).2.tops (2, 0) l = some m := by
  revert h
  cases x
  case top msg =>
    simp only [booked]
    split_ifs with a b
    · intro z
      rcases List.mem_cons.1 z with rfl | z
      exacts [.inr (by simpa using b), .inl z]
    · exact .inl
    · exact .inl
  all_goals simp only [booked]; split <;> (try split_ifs) <;> exact .inl
/-- Only the attempt is tested, and all named marks are zero. -/
def Plain (W : Desk F.rings) : Prop := W.tested ⊆ {(2, 0)} ∧ ∀ a v, (W.marks a v).getD (Frame.unmarked _) = Frame.unmarked _
theorem Plain.note {W : Desk F.rings} (h : Plain W) (x : Five p) (o) : Plain (labelOf W x j o).1 ∧ (labelOf W x j o).1.book = o.2 := by
  obtain ⟨r, B⟩ := o
  cases x <;> rcases r with _ | r <;> try exact ⟨h, rfl⟩
  refine ⟨⟨insert_subset (mem_singleton_self _) h.1, fun a v => ?_⟩, rfl⟩
  simp only [labelOf, Five.act, Desk.note, h.2, update_apply]
  split_ifs with e
  · rw [update_apply]; split_ifs; exacts [rfl, h.2 _ _]
  · exact h.2 _ _
theorem Plain.admits {W : Desk F.rings} (h : Plain W) (hN : 1 ≤ N.tests) (x : Five p) : Frame.Late (.act 2 (x.act j)) ∧ W.Admits N (.act 2 (x.act j)) := by
  cases x <;> try exact ⟨trivial, trivial⟩
  refine ⟨trivial, or_iff_not_imp_left.2 fun z => ?_⟩
  rcases subset_singleton_iff.1 h.1 with e | e <;> rw [e] at z ⊢
  exacts [hN, (z (mem_singleton_self _)).elim]
theorem Plain.setting {W : Desk F.rings} (h : Plain W) (l : Label) (a b) : ({ W.setting q l with holds := a, lead := b } : Wire.Setting F.rings) =
    ⟨q.crew, a, Frame.unmarked _, b⟩ := by
  cases l <;> first | rfl | exact congrArg (Wire.Setting.mk _ _ · _) (h.2 _ _)

/-! ## Messages -/
section Messages
variable {R : Rings p} {U U' : (z : Wire.Table R) → z.Val} {D : Finset p.Party} {ε : ℝ}
/-- The secrets and the weights under a label. -/
def hidden (U : (z : Wire.Table R) → z.Val) : Label → R.Secrets × R.Weights
  | .release a v => (U (.secrets a v), U (.hash (.weights a v)))
  | _ => (0, Classical.arbitrary _)
/-- The oracles, with zero as each pad that has a corrupt end. -/
def quieted (C : Finset p.Party) (U : (z : Wire.Table R) → z.Val) : (z : Wire.Table R) → z.Val
  | .pads l => fun e => if ∀ i ∈ e, i ∉ C then U (.pads l) e else 0
  | z => U z
theorem send_eq (σ x y) (l : Label) : fixed (oracles H U) (ownSend C₀ D σ x y j l) = fixed (oracles H U) (Wire.cover D σ (hidden U l).1 j l
    (l.gather σ.crew j fun O => ownTerm D σ x y (hidden U l) j l O + ∑ i ∈ (O \ C₀).erase j, signed j i (U (.pads l) s(j, i)))) := by cases l <;> rfl
theorem send_bare (pads : ∀ l i, U (.pads l) s(j, i) = 0) (σ x y) (l : Label) : fixed (oracles H U) (ownSend C₀ D σ x y j l) =
    fixed (oracles H U) (Wire.cover D σ (hidden U l).1 j l (l.gather σ.crew j fun O => ownTerm D σ x y (hidden U l) j l O)) := by
  rw [send_eq]; simp [signed, pads]
theorem send_game (hj : j ∉ C) (σ x y) (l : Label) : fixed (oracles H U) (ownSend C D σ x y j l) = fixed (oracles H (quieted C U)) (ownSend ∅ D σ x y j l) := by
  have e (O : Finset p.Party) : ∑ i ∈ (O \ ∅).erase j, signed j i (quieted C U (.pads l) s(j, i)) = ∑ i ∈ (O \ C).erase j, signed j i (U (.pads l) s(j, i)) := by
    refine (sum_subset_zero_on_sdiff (erase_subset_erase _ (sdiff_subset_sdiff subset_rfl (empty_subset _))) (fun i hi => ?_) fun i hi => ?_).symm
    · have : i ∈ C := by simp only [mem_sdiff, mem_erase] at hi; tauto
      rw [show quieted C U (.pads l) s(j, i) = 0 from if_neg fun z => z i (Sym2.mem_mk_right ..) this]; simp [signed]
    · exact congrArg _ (if_pos (by simpa using ⟨hj, (mem_sdiff.1 (mem_of_mem_erase hi)).2⟩)).symm
  rw [send_eq, send_eq]
  simp only [e]
  cases l with
  | top | stage => rfl
  | release a v => rw [Wire.cover, Wire.cover]; split_ifs <;> rfl
theorem point_named (hR : R.Ok ε) (hj : j ∈ D) (t h v) : R.pointOf D j t h v = h.2 j := Points.fill_mem (hR.slots t _) _ _ hj
/-- A party in `C⁺` needs no hidden key or blind. -/
theorem send_own (hR : R.Ok ε) (pads : ∀ l i, U (.pads l) s(j, i) = 0) (pads' : ∀ l i, U' (.pads l) s(j, i) = 0) (hj : j ∈ D) (σ x y) (l : Label)
    (w : ∀ v, U' (.hash (.weights l.attempt v)) = U (.hash (.weights l.attempt v))) (w₁ : ∀ a v z, U' (.hash (wrapAt a v j z)) = U (.hash (wrapAt a v j z)))
    (w₂ : ∀ a v z, U' (.hash (.lock a v j z)) = U (.hash (.lock a v j z))) :
    fixed (oracles H U') (ownSend ∅ D σ x y j l) = fixed (oracles H U) (ownSend ∅ D σ x y j l) := by
  rw [send_bare pads, send_bare pads']
  cases l with
  | top | stage => rfl
  | release a v =>
    have cv (U : (z : Wire.Table R) → z.Val) (s) (m : Last R) : fixed (oracles H U) (Wire.cover D σ s j (.release a v) m) = .pure (if h : ∃ n, R.keeper σ.crew n = j then
        (update m.1 .pass (m.1 .pass + show Fin (p.f + 1) → R.Λ .pass from U (.hash (wrapAt a v j fun t => (σ.marks t h.choose).1))), m.2 + U (.hash (.lock a v j fun t => (σ.marks t h.choose).1))) else m) := by
      rw [Wire.cover]; split_ifs with h
      · rw [← show R.keys D σ.crew s σ.marks h.choose = fun t => (σ.marks t h.choose).1 from funext fun t => if_pos (by rw [h.choose_spec]; exact hj)]; rfl
      · rfl
    rw [cv, cv]
    simp only [hidden, ownTerm, point_named hR hj, show U' (.hash (.weights a v)) = U (.hash (.weights a v)) from w v, w₁, w₂]
end Messages
variable (H T key) in
/-- The message of a step. -/
def replyIn (s : F.Home C₀ C') (W : Desk F.rings) : Option ((p.Party × Label) × MoulinCores.Request p) → PMF (Option (Message F.rings))
  | some ((j, l), r) => (fixed (oracles H T) (ownSend C₀ C'.1 { W.setting r l with holds := s.slots r l.attempt l.kit, lead := s.lead j l.attempt }
      (s.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.noise l.attempt j) j l)).map fun m => some ⟨l, m⟩
  | none => .pure none
section Ports
variable {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type} (E : Frame.Ports F C₀ C' Q A Z β Y) (g : (z : Q) → σ → PMF (A z × σ))
theorem stepIn_late (s : F.Home C₀ C') (f) (h : Plain s.desk) (hN : 1 ≤ N.tests) (hk : s.desk.book.key = some k) (hq : s.desk.book.requests[2]? = some q) (x : Five p) :
    stepIn N H T E g key (.inr (.late (.act 2 (x.act j)) (Frame.unmarked _))) (s, f) =
      let o := booked C₀ H k q j s.desk.book x; let W := labelOf s.desk x j o
      (replyIn H T key s W.1 (target o.2 W.2)).map fun m => ((o.1, m), { s with desk := W.1 }, f) := by
  have e := fixed_booked (H := H) (C₀ := C₀) (N := N) (j := j) hk hq x
  generalize booked C₀ H k q j s.desk.book x = o at e
  obtain ⟨r, B⟩ := o
  simp only [stepIn, under, Frame.turn, if_pos (h.admits hN x)]
  rw [show ∀ {α β} (u : F.Code Q A α) (k : α → F.Code Q A β), plainOn H T (u >>= k) = plainOn H T u >>= fun a => plainOn H T (k a) from fun _ _ => via_bind ..,
    lawWith_seq, At.law_plain g H T _ (refusing H) (fun z => by cases z <;> rfl), e, PMF.pure_map, PMF.pure_bind]
  change PMF.map _ (lawWith _ (plainOn H T (match target B (labelOf s.desk x j (r, B)).2 with
    | some ((j, l), req) => _ | none => _)) f) = _
  rcases target B (labelOf s.desk x j (r, B)).2 with _ | ⟨⟨j, l⟩, req⟩
  · rw [replyIn, PMF.pure_map]; exact PMF.pure_map ..
  · simp only [replyIn]
    rw [show ∀ {α β} (u : F.Code Q A α) (k : α → F.Code Q A β), plainOn H T (u >>= k) = plainOn H T u >>= fun a => plainOn H T (k a) from fun _ _ => via_bind ..,
      lawWith_seq, At.law_plain g H T _ (oracles H T) (fun z => by cases z <;> rfl), PMF.bind_map, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun _ => PMF.pure_map ..)
end Ports

/-! ## The two runs -/
variable (c) in
/-- What ties the two sides to the memory `e` of a run with no corrupt party. -/
structure Tie (k : Public) (q : MoulinCores.Request p) (M : F.Home ∅ C') (s : F.Home C C') (e : F.Home ∅ C') : Prop where
  key : e.desk.book.key = some k ∧ s.desk.book.key = some k ∧ M.desk.book.key = some k
  requests : e.desk.book.requests[2]? = some q ∧ q.crew = c ∧ s.desk.book.requests = e.desk.book.requests ∧
    ((p.signers c ∩ C).Nonempty → M.desk.book.requests = e.desk.book.requests)
  game : ∀ j ∉ C, s.desk.book.held j = e.desk.book.held j ∧ s.desk.book.phase j = e.desk.book.phase j ∧ s.desk.book.tops (2, 0) j = e.desk.book.tops (2, 0) j
  own : ∀ j ∈ C, M.desk.book.held j = e.desk.book.held j ∧ M.desk.book.phase j = e.desk.book.phase j
  settled : ∀ m, (∀ l ∈ p.signers q.crew \ C, s.desk.book.tops (2, 0) l = some m) → m ∈ s.desk.book.signed
  signed : e.desk.book.signed ⊆ s.desk.book.signed
  plain : Plain e.desk ∧ Plain s.desk ∧ Plain M.desk
  rounded : (2, 0) ∈ s.desk.book.rounded
  named : s.named = e.named ∧ M.named = e.named
  results : e.results = (merged M s).results ∧ e.noise = (merged M s).noise
variable {M e : F.Home ∅ C'} {s : F.Home C C'} {a u f : (F.setting C C').Real} {ε : ℝ}
theorem Tie.sends_game (h : Tie c k q M s e) (hj : j ∉ C) {W W' : Desk F.rings} (w : Plain W) (w' : Plain W') (l r) :
    replyIn H T key s W (some ((j, l), r)) = replyIn H (quieted C T) key e W' (some ((j, l), r)) := by
  have re (n) : e.results j n = (s.results j n).map stripped := by rw [h.results.1]; exact congrFun (if_neg hj) n
  have pt (n κ o) : s.point j n κ o = e.point j n κ o := by
    simp only [Frame.Home.point, re]; split_ifs
    · cases s.results j n.1 with
      | none => rfl
      | some r => simp only [Option.map_some, Option.bind_some, stripped, Option.map_map]; rfl
    · rfl
  have ld (n) : s.lead j n = e.lead j n := by
    funext i; simp only [Frame.Home.lead, re]; cases s.results j n.1 <;> rfl
  have no (n) : s.noise n j = e.noise n j := by rw [h.results.2]; exact (if_neg hj).symm
  simp only [replyIn, w.setting, w'.setting, send_game hj, ld, no, Frame.Home.points, Frame.Home.slots, pt, h.named.1]
theorem Tie.sends_own (h : Tie c k q M s e) (hR : F.rings.Ok ε) (hC : C ⊆ C'.1) (hj : j ∈ C) {W W' : Desk F.rings} (w : Plain W) (w' : Plain W')
    {l : Label} (hl : l.attempt = (2, 0)) (r) : replyIn H (seen T s.desk) (key.1, 0) M W (some ((j, l), r)) = replyIn H (quieted C T) key e W' (some ((j, l), r)) := by
  have re : M.results j = e.results j := by rw [h.results.1]; exact (if_pos hj).symm
  have no (n) : M.noise n j = e.noise n j := by rw [h.results.2]; exact (if_pos hj).symm
  have pt (a n κ) : M.points (key.1, 0) j a n κ = e.points key j a n κ := by
    simp only [Frame.Home.points, Frame.Home.point, re, h.named.2]
    congr 1 <;> funext i <;> exact (point_named hR (hC hj) ..).trans (point_named hR (hC hj) ..).symm
  have ld (n) : M.lead j n = e.lead j n := by funext i; simp only [Frame.Home.lead, re]
  simp only [replyIn, w.setting, w'.setting, ld, no, pt, Frame.Home.slots, h.named.2]
  rw [send_own (U := quieted C T) hR (fun _ i => if_neg fun z => z j (Sym2.mem_mk_left ..) hj) (fun _ _ => rfl) (hC hj) _ _ _ l (fun _ => if_pos (hl ▸ h.rounded)) (fun _ _ _ => if_pos trivial) fun _ _ _ => if_pos trivial]
theorem joint_reply {α β : Type} {S : α → β → Prop} {t : Option (p.Party × Label)} {B B' : Book p} (hq : B.requests[2]? = some q) (hq' : B'.requests[2]? = some q)
    {g g' : Option ((p.Party × Label) × MoulinCores.Request p) → PMF (Option (Message F.rings))} (n : g none = .pure none) (n' : g' none = .pure none)
    {φ : _ → α} {φ' : _ → β} (h₀ : t = none → S (φ none) (φ' none)) (h₁ : ∀ i l, t = some (i, l) → l.attempt = (2, 0) ∧ g (some ((i, l), q)) = g' (some ((i, l), q)) ∧
      ∃ μ : PMF (l.Msg F.rings), g' (some ((i, l), q)) = μ.map (fun m => some ⟨l, m⟩) ∧ ∀ m, S (φ (some ⟨l, m⟩)) (φ' (some ⟨l, m⟩))) :
    Joint S ((g (target B t)).map φ) ((g' (target B' t)).map φ') := by
  rcases t with _ | ⟨i, l⟩
  · rw [show target B none = none from rfl, show target B' none = none from rfl, n, n', PMF.pure_map, PMF.pure_map]; exact .pure (h₀ rfl)
  · obtain ⟨a, b, μ, d, z⟩ := h₁ i l rfl
    rw [show target B (some (i, l)) = some ((i, l), q) by simp [target, a, hq], show target B' (some (i, l)) = some ((i, l), q) by simp [target, a, hq'], b, d,
      PMF.map_comp, PMF.map_comp]
    exact .map _ _ (.diag fun m _ => z m)
variable (X N hash H T key) in
/-- A move after the message, on either side. -/
def left (x : Bytes ⊕ Move F.rings) (t) := lawWith (both X N hash H T key) (lateOn _ _ x) t
theorem Tie.step (h : Tie c key.pub q M s e) (hR : F.rings.Ok ε) (hC : C ⊆ C'.1) (hN : 1 ≤ N.tests) (hj : j ∈ p.signers c) (x : Five p)
    (named) (L : Tally F.rings) : Joint (fun r r' => L.read c (.act 2 (x.act j)) r.1 = L.read c (.act 2 (x.act j)) r'.1 ∧ Tie c key.pub q r.2.1.1 r.2.2.1 r'.2.1)
      (left X N hash H T key (.inr (.call (.act 2 (x.act j)) named (Frame.unmarked _))) ((M, a), s, u))
      (At.onHome (ownPorts F C C') (owned X hash) N H (quieted C T) key (.inr (.call (.act 2 (x.act j)) named (Frame.unmarked _))) (e, f)) := by
  have mv : mover (C := C) (C' := C') (.inr (Frame.Turn.late (F := F) (.act 2 (x.act j)) (Frame.unmarked _))) = some j := by cases x <;> rfl
  obtain ⟨q₁, q₂, q₃, q₄⟩ := h.requests
  rw [left, At.onHome, lateOn, askOn, lawWith_call, lawWith_call, show stepOn N H (quieted C T) (ownPorts F C C') (owned X hash) key = stepIn N H (quieted C T) (ownPorts F C C') (owned X hash) key from rfl,
    stepIn_late _ _ e f h.plain.1 hN h.key.1 q₁]
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := booked_keeps (C₀ := ∅) (H := H) (k := key.pub) (q := q) (j := j) (B := e.desk.book) x
  obtain ⟨n₁, n₂⟩ := h.plain.1.note (j := j) x (booked ∅ H key.pub q j e.desk.book x)
  by_cases z : j ∈ C
  · replace q₄ := q₄ ⟨j, mem_inter.2 ⟨hj, z⟩⟩
    rw [both_own z mv, onOwn, stepIn_late _ _ M a h.plain.2.2 hN h.key.2.2 (q₄ ▸ q₁), PMF.map_comp]
    obtain ⟨b₁, b₂, -, b₄, b₅, b₆⟩ := booked_same (c := c) (C₀ := ∅) (C₁ := ∅) (H := H) (k := key.pub) (q := q) q₄ (h.own j z).1 (h.own j z).2 x M.desk e.desk
    obtain ⟨l₁, l₂, -, -, l₅⟩ := booked_keeps (C₀ := ∅) (H := H) (k := key.pub) (q := q) (j := j) (B := M.desk.book) x
    obtain ⟨m₁, m₂⟩ := h.plain.2.2.note (j := j) x (booked ∅ H key.pub q j M.desk.book x)
    have tie : Tie c key.pub q { M with desk := (labelOf M.desk x j (booked ∅ H key.pub q j M.desk.book x)).1 } s
        { e with desk := (labelOf e.desk x j (booked ∅ H key.pub q j e.desk.book x)).1 } := by
      refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, h.settled, fun m hm => ?_, ⟨n₁, h.plain.2.1, m₁⟩, h.rounded, h.named, h.results⟩ <;> simp only [n₂, m₂] at *
      · exact ⟨k₁ ▸ h.key.1, h.key.2.1, l₁ ▸ h.key.2.2⟩
      · exact ⟨k₂ ▸ q₁, q₂, k₂ ▸ q₃, fun _ => by rw [l₂, k₂, q₄]⟩
      · have := k₅ i fun y => hi (y ▸ z); rw [this.1, this.2.1, this.2.2]; exact h.game i hi
      · by_cases y : i = j
        · subst y; exact ⟨b₁, b₂⟩
        · rw [(k₅ i y).1, (k₅ i y).2.1, (l₅ i y).1, (l₅ i y).2.1]; exact h.own i hi
      · refine (booked_new x m hm).elim (fun y => h.signed y) fun y => h.settled m fun l hl => ?_
        obtain ⟨u₁, u₂⟩ := mem_sdiff.1 hl
        rw [(h.game l u₂).2.2, ← (k₅ l fun w => u₂ (w ▸ z)).2.2]; exact y l u₁
    dsimp only; rw [← b₄]
    refine joint_reply (l₂ ▸ q₄ ▸ q₁) (k₂ ▸ q₁) rfl rfl (fun y => ⟨by rw [← b₅ y]; rfl, tie⟩) fun i l y => ?_
    obtain ⟨rfl, y₂, y₃⟩ := b₆ i l y
    exact ⟨y₂, h.sends_own hR hC z m₁ n₁ y₂ q, _, rfl, fun m => ⟨y₃ L m, tie⟩⟩
  · rw [both_game (fun i hi y => z (Option.some.inj (mv.symm.trans y) ▸ hi)), onMail, stepIn_late _ _ s u h.plain.2.1 hN h.key.2.1 (q₃ ▸ q₁), PMF.map_comp]
    obtain ⟨g₁, g₂, g₃⟩ := h.game j z
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := booked_same (c := c) (C₀ := C) (C₁ := ∅) (H := H) (k := key.pub) (q := q) q₃ g₁ g₂ x s.desk e.desk
    obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := booked_keeps (C₀ := C) (H := H) (k := key.pub) (q := q) (j := j) (B := s.desk.book) x
    obtain ⟨m₁, m₂⟩ := h.plain.2.1.note (j := j) x (booked C H key.pub q j s.desk.book x)
    have st := booked_signed (H := H) (k := key.pub) x z (q₂ ▸ hj) h.settled
    have gm (i) (hi : i ∉ C) : (booked C H key.pub q j s.desk.book x).2.held i = (booked ∅ H key.pub q j e.desk.book x).2.held i ∧
        (booked C H key.pub q j s.desk.book x).2.phase i = (booked ∅ H key.pub q j e.desk.book x).2.phase i ∧
        (booked C H key.pub q j s.desk.book x).2.tops (2, 0) i = (booked ∅ H key.pub q j e.desk.book x).2.tops (2, 0) i := by
      by_cases y : i = j
      · subst y; exact ⟨b₁, b₂, b₃ g₃⟩
      · rw [(k₅ i y).1, (k₅ i y).2.1, (k₅ i y).2.2, (l₅ i y).1, (l₅ i y).2.1, (l₅ i y).2.2]; exact h.game i hi
    have tie : Tie c key.pub q M { s with desk := (labelOf s.desk x j (booked C H key.pub q j s.desk.book x)).1 }
        { e with desk := (labelOf e.desk x j (booked ∅ H key.pub q j e.desk.book x)).1 } := by
      refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun m hm => ?_, ⟨n₁, m₁, h.plain.2.2⟩, ?_, h.named, h.results⟩ <;> simp only [n₂, m₂] at *
      · exact ⟨k₁ ▸ h.key.1, l₁ ▸ h.key.2.1, h.key.2.2⟩
      · exact ⟨k₂ ▸ q₁, q₂, by rw [l₂, k₂, q₃], k₂ ▸ q₄⟩
      · exact gm i hi
      · have := k₅ i fun y => z (y ▸ hi); rw [this.1, this.2.1]; exact h.own i hi
      · exact st
      · refine (booked_new x m hm).elim (fun y => l₄ (h.signed y)) fun y => st m fun l hl => ?_
        rw [(gm l (mem_sdiff.1 hl).2).2.2]; exact y l (mem_sdiff.1 hl).1
      · exact l₃ ▸ h.rounded
    dsimp only; rw [← b₄]
    refine joint_reply (l₂ ▸ q₃ ▸ q₁) (k₂ ▸ q₁) rfl rfl (fun y => ⟨by rw [← b₅ y]; rfl, tie⟩) fun i l y => ?_
    obtain ⟨rfl, y₂, y₃⟩ := b₆ i l y
    exact ⟨y₂, h.sends_game z m₁ n₁ l q, _, rfl, fun m => ⟨y₃ L m, tie⟩⟩
theorem left_hash (z t) : left X N hash H T key (.inl z) t = .pure (H z, t) := by
  obtain ⟨m, s, u⟩ := t
  rw [left, lateOn, askOn, lawWith_call, both_game (fun _ _ y => by cases y), game_hash, PMF.pure_map]
theorem left_ask (named marks n i) (L : Tally F.rings) (t) : under (left X N hash H T key) (clerk c named marks) (.inr (.act n (.ask i))) (L, t) =
    .pure (some (some (unlocked (fun z => T (.hash z)) c univ (n, i) (L.last (n, i)) (L.sum (.release (n, i) (L.last (n, i)))))), L, t) := by
  obtain ⟨m, s, u⟩ := t
  have look (z : Wire.Hash F.rings) (hz : s.desk.Answers z) : lawWith (left X N hash H T key) (play (.inr (.hash z))) (m, s, u) = .pure (some (T (.hash z)), m, s, u) := by
    rw [play, lawWith_call, left, lateOn, askOn, lawWith_call, both_game (fun _ _ y => by cases y), game_look, if_pos hz, PMF.pure_map]
  have wrap (a v j k) : lawWith (left X N hash H T key) ((fun o : Option (Fin (p.f + 1) → F.rings.Λ .pass) => o.getD 0) <$>
      play (.inr (.hash (wrapAt a v j k)))) (m, s, u) = .pure (T (.hash (wrapAt a v j k)), m, s, u) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (wrapAt a v j k) trivial)).trans (PMF.pure_map ..))
  have lock (a v j k) : lawWith (left X N hash H T key) ((fun o : Option (Vec 5 Fq) => o.getD 0) <$>
      play (.inr (.hash (.lock a v j k)))) (m, s, u) = .pure (T (.hash (.lock a v j k)), m, s, u) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (.lock a v j k) trivial)).trans (PMF.pure_map ..))
  simp only [under, clerk, takeOff, lawWith_map, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun _ => wrap .., PMF.pure_bind, lawWith_each_pure _ _ _ _ fun _ => lock .., PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl

/-- **After the message, beside corrupt signers.** If the merged memory is ready, the message is signed in the game, and if the tests pass the output is
the signature of the values. -/
theorem signs_after {h : F.rings.Holds} {V : Vault p} {lead : High} {msg : Bytes}
    (ok : p.Ok) (hR : F.rings.Ok ε) (hC : C ⊆ C'.1) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (ht : KeyTest key.2.1)
    (same : M.desk.book.key = s.desk.book.key ∧ ((p.signers c ∩ C).Nonempty → M.desk.book.requests = s.desk.book.requests) ∧ M.named = s.named)
    (cm : Mixed.Calm M.desk) (cs : Mixed.Calm s.desk)
    (rd : ReadyAt c key 2 none h (merged M s) V lead) :
    ∀ r ∈ (lawWith (both X N hash H T key) ((afterAt c 2 key.pub msg lead).via (lateOn _ _)) ((M, a), s, u)).support,
      msg ∈ r.2.2.1.desk.book.signed ∧ (MoulinCores.Honest.Pass H key msg V 2 → r.1 = some (MoulinCores.Honest.sigOf H key msg V 2)) := by
  intro r hr
  obtain ⟨q, q₁, q₂, -⟩ := rd.requests.1
  have pl {W : Desk F.rings} (w : Mixed.Calm W) : Plain W := ⟨by rw [w.2.2.2.2.1]; exact empty_subset _, fun _ _ => by rw [w.2.2.2.1]; rfl⟩
  have tie : Tie c key.pub q M s (merged M s) := by
    refine ⟨⟨rd.key', rd.key', same.1.trans rd.key'⟩, ⟨q₁, q₂, rfl, same.2.1⟩, fun j hj => ⟨(if_neg hj).symm, (if_neg hj).symm, rfl⟩,
      fun j hj => ⟨(if_pos hj).symm, (if_pos hj).symm⟩, fun m hm => ?_, List.Subset.refl _, ⟨(pl cs :), pl cs, pl cm⟩, rd.quiet.2.2.2.2.2, ⟨rfl, same.2.2⟩, rfl, rfl⟩
    obtain ⟨l, hl⟩ : (p.signers q.crew \ C).Nonempty := by
      refine sdiff_nonempty.2 fun z => ?_
      have := card_le_card (z.trans hC); have := hR.majority; have := ok.sizes.2.2 q.crew; have := C'.2; omega
    have := hm l hl
    rw [cs.1] at this; cases this
  have J := At.mirror_only (H := H) (I := under (left X N hash H T key) (clerk c (fun _ => default) (Frame.unmarked _)))
    (K := under (At.onHome (ownPorts F C C') (owned X hash) N H (quieted C T) key) (clerk c (fun _ => default) (Frame.unmarked _)))
    (Rel := fun s t => s.1 = t.1 ∧ Tie c key.pub q s.2.1.1 s.2.2.1 t.2.1) (fun z s => by
      simp only [under, clerk, lawWith_map, play, lawWith_call]; rw [left_hash, PMF.pure_map, PMF.pure_map]) (fun z s => by
      simp only [under, clerk, lawWith_map, play, lawWith_call]; rw [At.onHome_hash, PMF.pure_map, PMF.pure_map])
    (fun x ⟨L, ⟨M, a⟩, s, u⟩ ⟨L', e, f⟩ hx ⟨y, t⟩ => by
      obtain rfl : L = L' := y
      rcases hx with ⟨j, hj, y, rfl⟩ | hx
      · have no : ¬ Asks (.act 2 (y.act j)) := by cases y <;> exact not_false
        rw [clerk_call _ _ _ no, clerk_call _ _ _ no]
        exact .map _ _ ((t.step hR hC hN' hj y _ L).mono fun _ _ ⟨a, b⟩ => ⟨by rw [a], by rw [a], b⟩)
      · cases x with
        | act n x =>
          cases x with
          | ask i => rw [left_ask, At.clerk_ask]; exact .pure ⟨rfl, rfl, t⟩
          | _ => exact hx.elim
        | _ => exact hx.elim) (At.only_second (c := c) (m := 2) key.pub msg)
    (s := ({ lead := update 0 (2, 0) lead }, (M, a), s, u)) (t := ({ lead := update 0 (2, 0) lead }, merged M s, a)) ⟨rfl, tie⟩
  have all := signsAt p F C' c N H (quieted C T) _ _ _ _ _ _ (ownPorts F C C') (owned X hash) key msg ε 2 none h (merged M s) a V lead ok hR (.inl ⟨rfl, rfl, hN⟩) hN' ht rd
  rw [afterAt, lawWith_via] at hr all
  change r ∈ (lawWith (left X N hash H T key) _ _).support at hr
  change ∀ r ∈ (lawWith (At.onHome (ownPorts F C C') (owned X hash) N H (quieted C T) key) _ _).support, _ at all
  rw [lawWith_map, lawWith_serve, PMF.map_comp] at hr all
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨μ, m₁, m₂, rel⟩ := J
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (m₁ ▸ hw :)
  obtain ⟨e₁, -, tw⟩ := rel x hx
  obtain ⟨s₁, -, s₂⟩ := all _ ((PMF.mem_support_map_iff ..).2 ⟨x.2, m₂ ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩, rfl⟩)
  exact ⟨tw.signed s₁, fun z => e₁.trans (s₂ z)⟩

end MoulinCores.Run.Mixed
