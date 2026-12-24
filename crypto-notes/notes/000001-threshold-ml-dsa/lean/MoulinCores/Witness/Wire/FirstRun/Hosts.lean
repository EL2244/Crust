import MoulinCores.Witness.Wire.FirstCoordinator
import MoulinCores.Witness.Wire.FirstOpens
import MoulinCores.Witness.Wire.Run.Tally
import MoulinCores.Proof.Wire.FirstBoard.Algebra
import MoulinCores.Proof.Wire.Ends.Real

/-! # The first kind: sums of messages, and the hosts under fixed oracles -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Run
open Common Common.KeyOnly SeedEngine Finset Function Classical Ends
open Relay (withG half blank Plain)
open Outer (early noiseAfter Sent)
open Wire.Witness (topOf)
open Wire.Witness.Run (lawWith_each_pure Asks)
variable {p : Profile} {R : Rings p} {α : Type}

/-! ## Entries whose senders have all sent -/
section Parts
variable {panel : p.Crew → Finset p.Party} {g : (z : Table R) → z.Val} {C' S : Finset p.Party} {J : Job R} {ε : ℝ}
theorem Fits.fine (h : Fits panel ∅ C' R ε) : Mid.Fine (R := R) panel ∅ C' ε := ⟨h.profile, h.rings, h.within, h.size⟩
/-- The entries of `j` among the senders `O`. -/
def entry (panel : p.Crew → Finset p.Party) (g : (z : Table R) → z.Val) (C' : Finset p.Party) (J : Job R) (l : Label R) (j : p.Party)
    (O : Finset p.Party) : l.Msg :=
  term panel C' J.crew J.named (drawn g l.kit) J.base.values (J.noise j)
    (Places.join (∑ i ∈ (panel J.crew \ p.signers J.crew) \ ∅, pads g l.kit J.nonce i j)) (own g j l) j l O +
  ∑ i ∈ (O \ ∅).erase j, signed j i (g (.pads l) s(j, i))
theorem sum_entry (l : Label R) (O : Finset p.Party) : ∑ j ∈ O, entry panel g C' J l j O =
    Mid.Algebra.honest panel ∅ C' J (drawn g l.kit) (fun j => ∑ i ∈ (panel J.crew \ p.signers J.crew) \ ∅, pads g l.kit J.nonce i j)
      (own g · l) l O + First.known panel ∅ C' J.crew J.named l O := by
  have z := SeedEngine.Proof.Pad.sum_signed O (g (.pads l))
  simp only [entry, sum_add_distrib, sdiff_empty, z, Mid.Algebra.honest, First.known, inter_empty, sum_empty]
  rfl
theorem openers_lt (h : Fits panel ∅ C' R ε) (c b) : p.f < #(p.openers c b) := (h.profile.openers c b).2
theorem part_top (h : Fits panel ∅ C' R ε) (a m) {i : Place} (hi : p.openers J.crew (p.slot i) ⊆ S) :
    topOf J.fixed.lead (∑ j ∈ S, (Label.top a m).shown j (sent panel g ∅ C' J j (.top a m))) i = J.fixed.arc i := by
  have : ∀ k, (∑ j ∈ S, (Label.top a m).shown j (sent panel g ∅ C' J j (.top a m))) (i, k) = R.split (J.fixed.arc i - J.fixed.lead i) k := fun k => by
    have e := congrFun ((sum_entry (g := g) (J := J) (.top a m) (p.openers J.crew (p.slot i))).trans
      (Mid.Algebra.sum_top (Fits.fine h) J _ _ _ (openers_lt h _ _) a m)) (i, k)
    refine Eq.trans ?_ e
    rw [Finset.sum_apply, Finset.sum_apply]
    exact (sum_subset hi fun j _ hj => if_neg hj).symm.trans (sum_congr rfl fun j hj => if_pos hj)
  simp only [topOf, this]
  rw [leftInverse_invFun h.rings.split, add_sub_cancel]
theorem part_low (h : Fits panel ∅ C' R ε) (a s v) {i : Place} (hs : p.stage (p.slot i) = s) (hi : p.openers J.crew (p.slot i) ⊆ S) :
    (∑ j ∈ S, (Label.stage a s v).shown j (sent panel g ∅ C' J j (.stage a s v))).1 i = J.base.low v.chal i := by
  have e := congrArg (·.1 i) ((sum_entry (g := g) (J := J) (.stage a s v) (p.openers J.crew (p.slot i))).trans
    (Mid.Algebra.sum_stage (Fits.fine h) J _ _ _ (openers_lt h _ _) a s v))
  refine Eq.trans ?_ e
  rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
  exact (sum_subset hi fun j _ hj => if_neg fun x => hj x.2).symm.trans (sum_congr rfl fun j hj => if_pos ⟨hs, hj⟩)
theorem part_mask (h : Fits panel ∅ C' R ε) (a v) :
    (∑ j ∈ p.signers J.crew, (Label.stage a p.last v).shown j (sent panel g ∅ C' J j (.stage a p.last v))).2.1 = J.base.masked v.chal := by
  have e := congrArg (·.2.1) ((sum_entry (g := g) (J := J) (.stage a p.last v) (p.signers J.crew)).trans
    (Mid.Algebra.sum_stage (Fits.fine h) J _ _ _ (Mid.Algebra.signers_lt (Fits.fine h) _) a p.last v))
  refine Eq.trans ?_ e
  simp only [Prod.fst_sum, Prod.snd_sum]
  exact sum_congr rfl fun j _ => by simp only [Label.shown, sent, inner, Label.gather, if_true]; rfl
theorem known_empty (l : Label R) : Witness.known panel ∅ C' J l = 0 := by simp [Witness.known]
end Parts

/-! ## The hosts -/
variable (panel : p.Crew → Finset p.Party) (H : Bytes → Out) (g : (z : Table R) → z.Val) (C' : Finset p.Party) (N : Counts) (key : Key)
  (c : p.Crew) (ν : Name) (named : ℕ → Named R)
/-- The game on messages. -/
def onWire (x : Bytes ⊕ Move R) (s : State R) := fixed (oracles H g) (gameHost panel ∅ C' N key x s)
/-- The clerk beside it. -/
def onClerk := under (onWire panel H g C' N key) (clerk panel c ν named)

theorem fixed_early (m : MoulinCores.Code p α) (V : Vault p) :
    fixed (oracles H g) (m.serve (early Ends.hashWith key) V) = lawWith (withG H (half key)) m V := by
  rw [Wire.Witness.Run.fixed_serve]; congr 1; funext x V
  rcases x with x | x
  · rfl
  · simp only [early, withG, half]; split_ifs
    exacts [PMF.bind_pure _, rfl]
theorem played_eq (A : Adversary p α) : fixed (oracles H g) (played panel C' N key (Prod.fst <$> A.serve (clerk panel c ν named) {})) =
    (lawWith (onClerk panel H g C' N key c ν named) A ({}, {})).map fun r => (r.1, r.2.2) := by
  rw [show played panel C' N key (Prod.fst <$> A.serve (clerk panel c ν named) {}) =
    (Prod.fst <$> A.serve (clerk panel c ν named) {}).serve (gameHost panel ∅ C' N key) {} by
      unfold played; congr 1, Wire.Witness.Run.fixed_serve, lawWith_map, lawWith_serve, PMF.map_comp]; rfl
theorem onClerk_hash (z s) : onClerk panel H g C' N key c ν named (.inl z) s = .pure (H z, s) := by
  simp only [onClerk, under, clerk, lawWith_map, play, lawWith_call]
  rw [show onWire panel H g C' N key (.inl z) s.2 = .pure (H z, s.2) from rfl, PMF.pure_map, PMF.pure_map]

theorem fixed_sends (s : State R) (q j l) : fixed (oracles H g) (s.send panel ∅ C' key q j l) =
    .pure (sent panel g ∅ C' (Ends.jobOf key s.desk s.vault s.noise q l) j l) := by
  rw [← send_job]; exact (fixed_send panel g ∅ C' _ H j l 0 (.pool 0)).1
/-- The test of Check. -/
def Passes (s : State R) (reply : Tag R) (a : Name) (j : p.Party) (v : View) : Prop := reply + s.kept a j =
  tagOf (tagKey C' (s.desk.at' none 0).tagKey (g .tagKeys) j) (fun e => R.upTop (R.digitsOf (s.desk.lead a) v.top e)) fun i => R.upLow (v.low i)
/-- The message or the test of a step. -/
def outcome {β : Type} (r : β) (s : State R) (reply : Tag R) : Option ((p.Party × Label R) × Request p) → Option (Name × p.Party × View) →
    (β × Option ((l : Label R) × l.Msg) × Prop) × State R
  | some ((j, l), q), _ => let m := sent panel g ∅ C' (Ends.jobOf key s.desk s.vault s.noise q l) j l
    ((r, some ⟨l, l.shown j m⟩, False), { s with kept := keep s.kept j l m })
  | none, some (a, j, v) => ((r, none, Passes g C' s reply a j v), { s with desk := check s.desk a j (Passes g C' s reply a j v) })
  | none, none => ((r, none, False), s)
theorem fixed_sending {β : Type} (r : β) (s : State R) (reply t u) :
    fixed (oracles H g) (sending panel ∅ C' key r s reply t u) = .pure (outcome panel g C' key r s reply t u) := by
  rcases t with _ | ⟨⟨j, l⟩, q⟩
  · rcases u with _ | ⟨a, j, v⟩ <;> rfl
  · simp only [sending, Threshold.Witness.fixed_map, fixed_sends, PMF.pure_map]; rfl
theorem clerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) : clerk panel c ν named (.inr x) T =
    T.read c x <$> play (.inr (.call x named 0 (T.reply x))) := by
  cases x with
  | act n y => cases y <;> first | rfl | exact (hx trivial).elim
  | _ => rfl
/-- The result of a call beside the clerk, from the result of the book's step. -/
def after (T : Tally R) (s : State R) (x : Call p) (o : (x.Reply × Book p) × Vault p) : x.Reply × Tally R × State R :=
  let W' := s.desk.note named 0 o.1.2 x o.1.1
  let u := outcome panel g C' key o.1.1 ⟨W'.1, o.2, noiseAfter s.vault o.2 s.noise x, s.kept⟩ (T.reply x) (toSend o.1.2 W'.2) (testing o.1.2 x o.1.1)
  ((T.read c x u.1).1, (T.read c x u.1).2, u.2)
theorem onClerk_call {x : Call p} (hx : ¬ Asks x) (T : Tally R) {s : State R} (ad : s.desk.Admits N x) :
    onClerk panel H g C' N key c ν named (.inr x) (T, s) =
      (lawWith (withG H (half key)) (Book.step ∅ N x s.desk.book) s.vault).map (after panel g C' key c named T s x) := by
  simp only [onClerk, under, clerk_call _ _ _ _ hx, lawWith_map, play, lawWith_call, PMF.map_comp]
  rw [onWire, gameHost, move_call, if_pos ad, Threshold.Witness.fixed_bind, fixed_early, PMF.map_bind]
  simp only [fixed_sending, PMF.pure_map]
  rfl
theorem onClerk_refused {x : Call p} (hx : ¬ Asks x) (T : Tally R) {s : State R} (ad : ¬ s.desk.Admits N x) :
    onClerk panel H g C' N key c ν named (.inr x) (T, s) = .pure ((T.read c x (Call.refuse x, none, False)).1,
      (T.read c x (Call.refuse x, none, False)).2, s) := by
  simp only [onClerk, under, clerk_call _ _ _ _ hx, lawWith_map, play, lawWith_call, PMF.map_comp]
  rw [onWire, gameHost, move_call, if_neg ad]
  exact PMF.pure_map ..

/-! ## Moves that leave the book and the vault -/
def Aside : Bytes ⊕ Move R → Prop | .inr (.call ..) => False | _ => True
def Same (s s' : State R) : Prop := s'.vault = s.vault ∧ s'.desk.book = s.desk.book
theorem aside_step {x : Bytes ⊕ Move R} (hx : Aside x) (s : State R) : ∀ r ∈ (onWire panel H g C' N key x s).support, Same s r.2 := by
  have ends {β : Type} {m : Code R (β × State R)} (h : Outer.Ends (fun r => Same s r.2) m) : ∀ r ∈ (fixed (oracles H g) m).support, Same s r.2 := by
    intro r hr
    have := h.support (σ := Unit) (fun z u => .pure (oracles H g z, u)) () (r, ())
    rw [Threshold.Witness.lawWith_fixed] at this
    exact this ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  refine ends ?_
  rcases x with z | z | _ | ⟨j, y, n⟩ | ⟨a, j, e⟩
  · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
  · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
  · exact hx.elim
  · simp only [gameHost, move]; split_ifs
    · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
  · simp only [gameHost, move]; split
    · split_ifs
      · exact ⟨rfl, rfl⟩
      · exact (Outer.Ends.seq_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
theorem aside_run {m : Player R α} (hm : Only Aside m) (s : State R) : ∀ r ∈ (lawWith (onWire panel H g C' N key) m s).support, Same s r.2 := by
  induction m generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hm b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have e := aside_step panel H g C' N key hm.1 s b hb
    have e' := ih b.1 (hm.2 b.1) b.2 r hr
    exact ⟨e'.1.trans e.1, e'.2.trans e.2⟩

end MoulinCores.Wire.First.Witness.Run
